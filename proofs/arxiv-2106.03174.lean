import OMAStatements.S_arxiv_2106_03174

/-
Return probabilities on transient vertex-transitive graphs

This proves the bound in Conjecture 1.1 of Pengfei Tang, arXiv:2106.03174.
The preliminary walk lemmas and reduction to three cases are from
KishanBagaria, open-math-agents PR #327207, reduction R3 (Apache-2.0).
Both estimates below work for every positive degree.

For spectral radius one, Cubic derives a cubic volume lower bound and
then proves the even-time estimate by spatial comparison of walk kernels.
For spectral radius below one, ReturnBound uses signed determinants of
local Green kernels. That argument covers both trees and graphs with cycles.
The two parts share Cubic.Net, its walk identities and the preliminary lemmas.
-/

namespace OMA.R_arxiv_2106_03174_R3

open OMA.S_arxiv_2106_03174

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.Connected → (∀ u, (G.neighborSet u).Finite) →
    (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
    ∀ v : V, 1 ≤ (G.neighborSet v).ncard → Summable (retProb G v) →
      specRad G v = 1 → Antitone (fun k : ℕ => retProb G v (2 * k)) →
      Asymptotics.IsBigO Filter.atTop (fun k : ℕ => retProb G v (2 * k))
        (fun k : ℕ => (k : ℝ) ^ ((-3 : ℝ) / 2))

section Helpers

open Classical

lemma deg_eq_const {V : Type} (G : SimpleGraph V)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v x : V) :
    (G.neighborSet x).ncard = (G.neighborSet v).ncard := by
  obtain ⟨φ, hφ⟩ := htrans v x
  have himg : φ '' G.neighborSet v = G.neighborSet x := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [SimpleGraph.mem_neighborSet] at hz ⊢
      rw [← hφ]
      exact φ.map_rel_iff.mpr hz
    · intro hy
      refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
      rw [SimpleGraph.mem_neighborSet] at hy ⊢
      have : G.Adj (φ v) (φ (φ.symm y)) := by rwa [hφ, φ.apply_symm_apply]
      exact φ.map_rel_iff.mp this
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

lemma reachable_set_finite {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) :
    ∀ (n : ℕ) (u : V), {x : V | ∃ p : G.Walk u x, p.length = n}.Finite
  | 0, u => by
    refine (Set.finite_singleton u).subset ?_
    rintro x ⟨p, hp⟩
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  | n + 1, u => by
    have hsub : {x : V | ∃ p : G.Walk u x, p.length = n + 1} ⊆
        ⋃ y ∈ G.neighborSet u, {x : V | ∃ q : G.Walk y x, q.length = n} := by
      rintro x ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | cons h q =>
        refine Set.mem_iUnion₂.mpr ⟨_, h, q, ?_⟩
        simpa using hp
    exact ((hfin u).biUnion fun y _ => reachable_set_finite G hfin n y).subset hsub

lemma walk_set_finite {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) :
    ∀ (n : ℕ) (u w : V), {p : G.Walk u w | p.length = n}.Finite
  | 0, u, w => by
    refine Set.Subsingleton.finite ?_
    intro p hp q hq
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons _ _ => simp at hq
    | cons _ _ => simp at hp
  | n + 1, u, w => by
    have hsub : {p : G.Walk u w | p.length = n + 1} ⊆
        ⋃ y : {y : V // G.Adj u y},
          (fun q : G.Walk y.1 w => SimpleGraph.Walk.cons y.2 q) ''
            {q : G.Walk y.1 w | q.length = n} := by
      rintro p hp
      cases p with
      | nil => simp at hp
      | cons h q =>
        refine Set.mem_iUnion.mpr ⟨⟨_, h⟩, q, ?_, rfl⟩
        simpa using hp
    have : Finite {y : V // G.Adj u y} := (hfin u).to_subtype
    exact (Set.finite_iUnion fun y : {y : V // G.Adj u y} =>
      (walk_set_finite G hfin n y.1 w).image _).subset hsub

private lemma ncard_biUnion_finset {α β : Type*} (s : Finset α) (f : α → Set β)
    (hfin : ∀ a ∈ s, (f a).Finite) (hdisj : Set.PairwiseDisjoint (s : Set α) f) :
    (⋃ a ∈ (s : Set α), f a).ncard = ∑ a ∈ s, (f a).ncard := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (f a) (⋃ b ∈ (s : Set α), f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h => ha (h ▸ hb))
    have hfin_a : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfin_s : (⋃ b ∈ (s : Set α), f b).Finite :=
      s.finite_toSet.biUnion fun b hb => hfin b (Finset.mem_insert_of_mem hb)
    rw [Set.ncard_union_eq hdisj_a hfin_a hfin_s]
    rw [ih (fun b hb => hfin b (Finset.mem_insert_of_mem hb))
      (hdisj.subset (by simp))]

lemma walk_ncard_zero {V : Type} (G : SimpleGraph V) (u w : V) :
    {p : G.Walk u w | p.length = 0}.ncard = if u = w then 1 else 0 := by
  split_ifs with h
  · subst h
    have hset : {p : G.Walk u u | p.length = 0} = {SimpleGraph.Walk.nil} := by
      ext p
      cases p with
      | nil => simp
      | cons _ _ => simp
    rw [hset, Set.ncard_singleton]
  · have hset : {p : G.Walk u w | p.length = 0} = ∅ := by
      ext p
      cases p with
      | nil => exact absurd rfl h
      | cons _ _ => simp
    rw [hset, Set.ncard_empty]

lemma walk_ncard_succ {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (m : ℕ) (u w : V) :
    {p : G.Walk u w | p.length = m + 1}.ncard =
      ∑ y ∈ (hfin u).toFinset, {q : G.Walk y w | q.length = m}.ncard := by
  let piece (y : V) : Set (G.Walk u w) :=
    {p : G.Walk u w | ∃ (h : G.Adj u y) (q : G.Walk y w),
      q.length = m ∧ p = SimpleGraph.Walk.cons h q}
  have heq : {p : G.Walk u w | p.length = m + 1} =
      ⋃ y ∈ ((hfin u).toFinset : Set V), piece y := by
    ext p
    constructor
    · intro hp
      cases p with
      | nil => simp at hp
      | cons h q =>
        refine Set.mem_iUnion₂.mpr ⟨_, ?_, h, q, ?_, rfl⟩
        · exact (hfin u).mem_toFinset.mpr h
        · simpa using hp
    · intro hp
      rcases Set.mem_iUnion₂.mp hp with ⟨y, _, h, q, hq, rfl⟩
      simp [hq]
  have hdisj : Set.PairwiseDisjoint ((hfin u).toFinset : Set V) piece := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro p ⟨h₁, q₁, _, rfl⟩ ⟨h₂, q₂, _, hEq⟩
    cases hEq
    exact hne rfl
  have hpiece_eq : ∀ y (hy : y ∈ (hfin u).toFinset),
      piece y = (fun q : G.Walk y w =>
        SimpleGraph.Walk.cons ((SimpleGraph.mem_neighborSet G u y).mp ((hfin u).mem_toFinset.mp hy)) q) ''
          {q : G.Walk y w | q.length = m} := by
    intro y hy
    ext p
    constructor
    · rintro ⟨_, q, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(SimpleGraph.mem_neighborSet G u y).mp ((hfin u).mem_toFinset.mp hy), q, hq, rfl⟩
  have hpiece_fin : ∀ y ∈ (hfin u).toFinset, (piece y).Finite := by
    intro y hy
    rw [hpiece_eq y hy]
    exact (walk_set_finite G hfin m y w).image _
  have hpiece_card : ∀ y ∈ (hfin u).toFinset,
      (piece y).ncard = {q : G.Walk y w | q.length = m}.ncard := by
    intro y hy
    rw [hpiece_eq y hy]
    refine Set.ncard_image_of_injective _ ?_
    intro q₁ q₂ hq
    cases hq
    rfl
  rw [heq, ncard_biUnion_finset _ _ hpiece_fin hdisj]
  exact Finset.sum_congr rfl hpiece_card

lemma walk_ncard_reverse {V : Type} (G : SimpleGraph V) (n : ℕ) (u w : V) :
    {p : G.Walk u w | p.length = n}.ncard = {p : G.Walk w u | p.length = n}.ncard := by
  have himg : SimpleGraph.Walk.reverse '' {p : G.Walk u w | p.length = n} =
      {p : G.Walk w u | p.length = n} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
    · intro hq
      refine ⟨q.reverse, ?_, SimpleGraph.Walk.reverse_reverse q⟩
      simpa using hq
  rw [← himg]
  refine (Set.ncard_image_of_injective _ ?_).symm
  intro p₁ p₂ h
  have := congrArg SimpleGraph.Walk.reverse h
  simpa using this

lemma walk_ncard_add {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) :
    ∀ (k₁ k₂ : ℕ) (u w : V) (S : Finset V),
      (∀ x : V, (∃ p : G.Walk u x, p.length = k₁) → x ∈ S) →
      {p : G.Walk u w | p.length = k₁ + k₂}.ncard =
        ∑ x ∈ S, {p : G.Walk u x | p.length = k₁}.ncard *
          {q : G.Walk x w | q.length = k₂}.ncard
  | 0, k₂, u, w, S, hS => by
    have hu : u ∈ S := hS u ⟨SimpleGraph.Walk.nil, rfl⟩
    rw [zero_add, Finset.sum_eq_single u]
    · rw [walk_ncard_zero, if_pos rfl, one_mul]
    · intro x _ hxu
      rw [walk_ncard_zero, if_neg (Ne.symm hxu), zero_mul]
    · intro hu'
      exact absurd hu hu'
  | k₁ + 1, k₂, u, w, S, hS => by
    rw [Nat.succ_add, walk_ncard_succ G hfin (k₁ + k₂) u w]
    have hinner : ∀ y ∈ (hfin u).toFinset,
        {q : G.Walk y w | q.length = k₁ + k₂}.ncard =
          ∑ x ∈ S, {p : G.Walk y x | p.length = k₁}.ncard *
            {q : G.Walk x w | q.length = k₂}.ncard := by
      intro y hy
      refine walk_ncard_add G hfin k₁ k₂ y w S ?_
      rintro x ⟨p, hp⟩
      exact hS x ⟨SimpleGraph.Walk.cons
        ((SimpleGraph.mem_neighborSet G u y).mp ((hfin u).mem_toFinset.mp hy)) p, by simp [hp]⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul, ← walk_ncard_succ G hfin k₁ u x]

lemma walk_ncard_closed_add_symm {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (k₁ k₂ : ℕ) (v : V) (S : Finset V)
    (hS : ∀ x : V, (∃ p : G.Walk v x, p.length = k₁) → x ∈ S) :
    {p : G.Walk v v | p.length = k₁ + k₂}.ncard =
      ∑ x ∈ S, {p : G.Walk v x | p.length = k₁}.ncard *
        {q : G.Walk v x | q.length = k₂}.ncard := by
  rw [walk_ncard_add G hfin k₁ k₂ v v S hS]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [walk_ncard_reverse G k₂ x v]

lemma walk_ncard_cauchy_schwarz {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (k₁ k₂ : ℕ) (v : V) :
    (({p : G.Walk v v | p.length = k₁ + k₂}.ncard : ℝ)) ^ 2 ≤
      ({p : G.Walk v v | p.length = 2 * k₁}.ncard : ℝ) *
        ({p : G.Walk v v | p.length = 2 * k₂}.ncard : ℝ) := by
  let S : Finset V :=
    (reachable_set_finite G hfin k₁ v).toFinset ∪ (reachable_set_finite G hfin k₂ v).toFinset
  have hS1 : ∀ x : V, (∃ p : G.Walk v x, p.length = k₁) → x ∈ S := fun x hx =>
    Finset.mem_union_left _ ((reachable_set_finite G hfin k₁ v).mem_toFinset.mpr hx)
  have hS2 : ∀ x : V, (∃ p : G.Walk v x, p.length = k₂) → x ∈ S := fun x hx =>
    Finset.mem_union_right _ ((reachable_set_finite G hfin k₂ v).mem_toFinset.mpr hx)
  have h12 : ({p : G.Walk v v | p.length = k₁ + k₂}.ncard : ℝ) =
      ∑ x ∈ S, ({p : G.Walk v x | p.length = k₁}.ncard : ℝ) *
        ({p : G.Walk v x | p.length = k₂}.ncard : ℝ) := by
    exact_mod_cast walk_ncard_closed_add_symm G hfin k₁ k₂ v S hS1
  have h11 : ({p : G.Walk v v | p.length = 2 * k₁}.ncard : ℝ) =
      ∑ x ∈ S, ({p : G.Walk v x | p.length = k₁}.ncard : ℝ) ^ 2 := by
    have hnat := walk_ncard_closed_add_symm G hfin k₁ k₁ v S hS1
    rw [← two_mul] at hnat
    have hcast : ({p : G.Walk v v | p.length = 2 * k₁}.ncard : ℝ) =
        ∑ x ∈ S, ({p : G.Walk v x | p.length = k₁}.ncard : ℝ) *
          ({p : G.Walk v x | p.length = k₁}.ncard : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    refine Finset.sum_congr rfl fun x _ => (sq _).symm
  have h22 : ({p : G.Walk v v | p.length = 2 * k₂}.ncard : ℝ) =
      ∑ x ∈ S, ({p : G.Walk v x | p.length = k₂}.ncard : ℝ) ^ 2 := by
    have hnat := walk_ncard_closed_add_symm G hfin k₂ k₂ v S hS2
    rw [← two_mul] at hnat
    have hcast : ({p : G.Walk v v | p.length = 2 * k₂}.ncard : ℝ) =
        ∑ x ∈ S, ({p : G.Walk v x | p.length = k₂}.ncard : ℝ) *
          ({p : G.Walk v x | p.length = k₂}.ncard : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    refine Finset.sum_congr rfl fun x _ => (sq _).symm
  rw [h12, h11, h22]
  exact Finset.sum_mul_sq_le_sq_mul_sq S _ _

lemma retProb_cauchy_schwarz {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (k₁ k₂ : ℕ) (v : V) :
    retProb G v (k₁ + k₂) ^ 2 ≤ retProb G v (2 * k₁) * retProb G v (2 * k₂) := by
  simp only [retProb]
  rw [div_pow, div_mul_div_comm]
  have hpow : (((G.neighborSet v).ncard : ℝ) ^ (k₁ + k₂)) ^ 2 =
      ((G.neighborSet v).ncard : ℝ) ^ (2 * k₁) * ((G.neighborSet v).ncard : ℝ) ^ (2 * k₂) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hpow]
  have hden : (0 : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) ^ (2 * k₁) *
      ((G.neighborSet v).ncard : ℝ) ^ (2 * k₂) := by positivity
  exact div_le_div_of_nonneg_right (walk_ncard_cauchy_schwarz G hfin k₁ k₂ v) hden

lemma sum_walk_ncard_eq_pow {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (d : ℕ)
    (hdeg : ∀ u, (G.neighborSet u).ncard = d) :
    ∀ (n : ℕ) (u : V) (S : Finset V),
      (∀ x : V, (∃ p : G.Walk u x, p.length = n) → x ∈ S) →
      ∑ x ∈ S, {p : G.Walk u x | p.length = n}.ncard = d ^ n
  | 0, u, S, hS => by
    have hu : u ∈ S := hS u ⟨SimpleGraph.Walk.nil, rfl⟩
    rw [pow_zero, Finset.sum_eq_single u]
    · rw [walk_ncard_zero, if_pos rfl]
    · intro x _ hxu
      rw [walk_ncard_zero, if_neg (Ne.symm hxu)]
    · intro hu'
      exact absurd hu hu'
  | n + 1, u, S, hS => by
    have hstep : ∀ x ∈ S, {p : G.Walk u x | p.length = n + 1}.ncard =
        ∑ y ∈ (hfin u).toFinset, {q : G.Walk y x | q.length = n}.ncard := fun x _ =>
      walk_ncard_succ G hfin n u x
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hinner : ∀ y ∈ (hfin u).toFinset,
        ∑ x ∈ S, {q : G.Walk y x | q.length = n}.ncard = d ^ n := by
      intro y hy
      refine sum_walk_ncard_eq_pow G hfin d hdeg n y S ?_
      rintro x ⟨q, hq⟩
      exact hS x ⟨SimpleGraph.Walk.cons
        ((SimpleGraph.mem_neighborSet G u y).mp ((hfin u).mem_toFinset.mp hy)) q, by simp [hq]⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    have hcard : (hfin u).toFinset.card = d := by
      rw [← hdeg u, Set.ncard_eq_toFinset_card _ (hfin u)]
    rw [hcard, pow_succ']

lemma retProb_nonneg {V : Type} (G : SimpleGraph V) (v : V) (n : ℕ) :
    0 ≤ retProb G v n := by
  unfold retProb
  positivity

lemma retProb_le_one {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V) (n : ℕ) :
    retProb G v n ≤ 1 := by
  let d := (G.neighborSet v).ncard
  let S : Finset V := (reachable_set_finite G hfin n v).toFinset ∪ {v}
  have hS : ∀ x : V, (∃ p : G.Walk v x, p.length = n) → x ∈ S := fun x hx =>
    Finset.mem_union_left _ ((reachable_set_finite G hfin n v).mem_toFinset.mpr hx)
  have hsum : ∑ x ∈ S, {p : G.Walk v x | p.length = n}.ncard = d ^ n :=
    sum_walk_ncard_eq_pow G hfin d (deg_eq_const G htrans v) n v S hS
  have hle : {p : G.Walk v v | p.length = n}.ncard ≤ d ^ n := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun x => {p : G.Walk v x | p.length = n}.ncard)
      (fun _ _ => Nat.zero_le _) (Finset.mem_union_right _ (Finset.mem_singleton_self v))
  have hleR : ({p : G.Walk v v | p.length = n}.ncard : ℝ) ≤ (d : ℝ) ^ n := by
    exact_mod_cast hle
  unfold retProb
  by_cases hden : (d : ℝ) ^ n = 0
  · simp [d, hden]
  · have hpos : (0 : ℝ) < (d : ℝ) ^ n := lt_of_le_of_ne (by positivity) (Ne.symm hden)
    exact (div_le_one hpos).mpr hleR

lemma walk_ncard_two_self {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V) :
    {p : G.Walk v v | p.length = 2}.ncard = (G.neighborSet v).ncard := by
  rw [walk_ncard_succ G hfin 1 v v]
  have hinner : ∀ y ∈ (hfin v).toFinset, {q : G.Walk y v | q.length = 1}.ncard = 1 := by
    intro y hy
    rw [walk_ncard_succ G hfin 0 y v]
    have hv_mem : v ∈ (hfin y).toFinset :=
      (hfin y).mem_toFinset.mpr ((SimpleGraph.mem_neighborSet G y v).mpr
        ((SimpleGraph.mem_neighborSet G v y).mp ((hfin v).mem_toFinset.mp hy)).symm)
    rw [Finset.sum_eq_single v]
    · rw [walk_ncard_zero, if_pos rfl]
    · intro z _ hzv
      rw [walk_ncard_zero, if_neg hzv]
    · intro hv'
      exact absurd hv_mem hv'
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card _ (hfin v)]

lemma pow_deg_le_walk_ncard_even {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V) :
    ∀ k : ℕ, (G.neighborSet v).ncard ^ k ≤ {p : G.Walk v v | p.length = 2 * k}.ncard
  | 0 => by
    rw [pow_zero, mul_zero, walk_ncard_zero, if_pos rfl]
  | k + 1 => by
    let S : Finset V := (reachable_set_finite G hfin (2 * k) v).toFinset ∪ {v}
    have hS : ∀ x : V, (∃ p : G.Walk v x, p.length = 2 * k) → x ∈ S := fun x hx =>
      Finset.mem_union_left _ ((reachable_set_finite G hfin (2 * k) v).mem_toFinset.mpr hx)
    have hadd := walk_ncard_add G hfin (2 * k) 2 v v S hS
    have hsingle : {p : G.Walk v v | p.length = 2 * k}.ncard *
        {q : G.Walk v v | q.length = 2}.ncard ≤
        ∑ x ∈ S, {p : G.Walk v x | p.length = 2 * k}.ncard *
          {q : G.Walk x v | q.length = 2}.ncard :=
      Finset.single_le_sum (f := fun x => {p : G.Walk v x | p.length = 2 * k}.ncard *
        {q : G.Walk x v | q.length = 2}.ncard)
        (fun _ _ => Nat.zero_le _) (Finset.mem_union_right _ (Finset.mem_singleton_self v))
    rw [← hadd, show 2 * k + 2 = 2 * (k + 1) by ring] at hsingle
    rw [walk_ncard_two_self G hfin v] at hsingle
    calc (G.neighborSet v).ncard ^ (k + 1)
        = (G.neighborSet v).ncard ^ k * (G.neighborSet v).ncard := by rw [pow_succ]
      _ ≤ {p : G.Walk v v | p.length = 2 * k}.ncard * (G.neighborSet v).ncard :=
          Nat.mul_le_mul_right _ (pow_deg_le_walk_ncard_even G hfin v k)
      _ ≤ {p : G.Walk v v | p.length = 2 * (k + 1)}.ncard := hsingle

lemma inv_deg_pow_le_retProb_even {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V) (hd : 1 ≤ (G.neighborSet v).ncard) (k : ℕ) :
    (1 / ((G.neighborSet v).ncard : ℝ)) ^ k ≤ retProb G v (2 * k) := by
  have hdpos : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) := by exact_mod_cast hd
  have hnat : ((G.neighborSet v).ncard : ℝ) ^ k ≤
      ({p : G.Walk v v | p.length = 2 * k}.ncard : ℝ) := by
    exact_mod_cast pow_deg_le_walk_ncard_even G hfin v k
  unfold retProb
  rw [one_div, inv_pow, le_div_iff₀ (by positivity)]
  have hmul : (((G.neighborSet v).ncard : ℝ) ^ k)⁻¹ * ((G.neighborSet v).ncard : ℝ) ^ (2 * k) =
      ((G.neighborSet v).ncard : ℝ) ^ k := by
    rw [show 2 * k = k + k by ring, pow_add, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  rw [hmul]
  exact hnat

lemma retProb_even_pos {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V) (hd : 1 ≤ (G.neighborSet v).ncard) (k : ℕ) :
    0 < retProb G v (2 * k) := by
  have hdpos : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) := by exact_mod_cast hd
  exact lt_of_lt_of_le (by positivity) (inv_deg_pow_le_retProb_even G hfin v hd k)

private lemma retProb_root_bounds {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V) (n : ℕ) :
    0 ≤ retProb G v n ^ ((1 : ℝ) / n) ∧ retProb G v n ^ ((1 : ℝ) / n) ≤ 1 := by
  have h0 : 0 ≤ retProb G v n := retProb_nonneg G v n
  have h1 : retProb G v n ≤ 1 := retProb_le_one G hfin htrans v n
  refine ⟨Real.rpow_nonneg h0 _, ?_⟩
  exact Real.rpow_le_one h0 h1 (by positivity)

lemma specRad_le_one {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V) :
    specRad G v ≤ 1 := by
  unfold specRad
  refine Filter.limsup_le_of_le ?_ (Filter.Eventually.of_forall fun n =>
    (retProb_root_bounds G hfin htrans v n).2)
  exact Filter.isCoboundedUnder_le_of_le Filter.atTop (fun n =>
    (retProb_root_bounds G hfin htrans v n).1)

private lemma le_specRad_of_even_subseq {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (k : ℕ) (g : ℕ → ℝ) (c : ℝ) (hg : Filter.Tendsto g Filter.atTop (nhds c))
    (hle : ∀ᶠ m : ℕ in Filter.atTop,
      g m ≤ retProb G v (2 * (k + m)) ^ ((1 : ℝ) / (2 * (k + m) : ℕ))) :
    c ≤ specRad G v := by
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ => retProb G v n ^ ((1 : ℝ) / n)) :=
    Filter.isBoundedUnder_of ⟨1, fun n => (retProb_root_bounds G hfin htrans v n).2⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hlt : ∀ᶠ m : ℕ in Filter.atTop, c - ε < g m :=
    hg.eventually (Ioi_mem_nhds (by linarith))
  have hev : ∀ᶠ m : ℕ in Filter.atTop,
      c - ε ≤ retProb G v (2 * (k + m)) ^ ((1 : ℝ) / (2 * (k + m) : ℕ)) := by
    filter_upwards [hlt, hle] with m h1 h2
    exact le_trans h1.le h2
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  have hfreq : ∃ᶠ n : ℕ in Filter.atTop, c - ε ≤ retProb G v n ^ ((1 : ℝ) / n) := by
    rw [Filter.frequently_atTop]
    intro N
    let m := max M N
    refine ⟨2 * (k + m), by omega, ?_⟩
    exact hM m (le_max_left M N)
  have hlim : c - ε ≤ specRad G v :=
    Filter.le_limsup_of_frequently_le hfreq hbdd
  linarith

lemma inv_sqrt_deg_le_specRad {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (hd : 1 ≤ (G.neighborSet v).ncard) :
    1 / Real.sqrt ((G.neighborSet v).ncard : ℝ) ≤ specRad G v := by
  let d : ℝ := ((G.neighborSet v).ncard : ℝ)
  have hdpos : 0 < d := Nat.cast_pos.mpr (by omega)
  refine le_specRad_of_even_subseq G hfin htrans v 0 (fun _ => 1 / Real.sqrt d)
    (1 / Real.sqrt d) tendsto_const_nhds ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
  simp only [zero_add]
  have hpow : (1 / Real.sqrt d) ^ (2 * m) ≤ retProb G v (2 * m) := by
    have hsq : (1 / Real.sqrt d) ^ 2 = 1 / d := by
      rw [div_pow, one_pow, Real.sq_sqrt hdpos.le]
    rw [pow_mul, hsq]
    exact inv_deg_pow_le_retProb_even G hfin v hd m
  have h2mpos : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (show 0 < 2 * m by omega)
  calc 1 / Real.sqrt d
      = ((1 / Real.sqrt d) ^ (2 * m)) ^ ((1 : ℝ) / (2 * m : ℕ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          have hmul : ((2 * m : ℕ) : ℝ) * (1 / ((2 * m : ℕ) : ℝ)) = 1 :=
            mul_one_div_cancel h2mpos.ne'
          rw [hmul, Real.rpow_one]
    _ ≤ retProb G v (2 * m) ^ ((1 : ℝ) / (2 * m : ℕ)) :=
          Real.rpow_le_rpow (by positivity) hpow (by positivity)

lemma specRad_pos {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (hd : 1 ≤ (G.neighborSet v).ncard) :
    0 < specRad G v := by
  have hdpos : (0 : ℝ) < ((G.neighborSet v).ncard : ℝ) := Nat.cast_pos.mpr (by omega)
  exact lt_of_lt_of_le (by positivity) (inv_sqrt_deg_le_specRad G hfin htrans v hd)

lemma retProb_even_ratio_mono {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V) (hd : 1 ≤ (G.neighborSet v).ncard) :
    Monotone (fun k : ℕ => retProb G v (2 * (k + 1)) / retProb G v (2 * k)) := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h0 : 0 < retProb G v (2 * k) := retProb_even_pos G hfin v hd k
  have h1 : 0 < retProb G v (2 * (k + 1)) := retProb_even_pos G hfin v hd (k + 1)
  rw [div_le_div_iff₀ h0 h1]
  have hcs := retProb_cauchy_schwarz G hfin k (k + 2) v
  rw [show k + (k + 2) = 2 * (k + 1) by ring] at hcs
  have h2 : 2 * (k + 1 + 1) = 2 * (k + 2) := by ring
  rw [h2]
  simpa [sq, mul_comm] using hcs

private lemma retProb_even_lower_geom {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite) (v : V) (hd : 1 ≤ (G.neighborSet v).ncard)
    (k : ℕ) :
    ∀ m : ℕ,
      retProb G v (2 * k) * (retProb G v (2 * (k + 1)) / retProb G v (2 * k)) ^ m ≤
        retProb G v (2 * (k + m))
  | 0 => by simp
  | m + 1 => by
    let r := retProb G v (2 * (k + 1)) / retProb G v (2 * k)
    have hr : 0 ≤ r := by
      have := retProb_even_pos G hfin v hd k
      have := retProb_even_pos G hfin v hd (k + 1)
      positivity
    have hstep : r ≤ retProb G v (2 * (k + m + 1)) / retProb G v (2 * (k + m)) :=
      retProb_even_ratio_mono G hfin v hd (Nat.le_add_right k m)
    have hpos : 0 < retProb G v (2 * (k + m)) := retProb_even_pos G hfin v hd (k + m)
    have hmul : r * retProb G v (2 * (k + m)) ≤ retProb G v (2 * (k + m + 1)) := by
      rwa [le_div_iff₀ hpos] at hstep
    have ih := retProb_even_lower_geom G hfin v hd k m
    calc retProb G v (2 * k) * r ^ (m + 1)
        = r * (retProb G v (2 * k) * r ^ m) := by rw [pow_succ]; ring
      _ ≤ r * retProb G v (2 * (k + m)) := mul_le_mul_of_nonneg_left ih hr
      _ ≤ retProb G v (2 * (k + (m + 1))) := by
          simpa [Nat.add_assoc] using hmul

lemma retProb_even_step_le {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (hd : 1 ≤ (G.neighborSet v).ncard) (k : ℕ) :
    retProb G v (2 * (k + 1)) ≤ specRad G v ^ 2 * retProb G v (2 * k) := by
  let r := retProb G v (2 * (k + 1)) / retProb G v (2 * k)
  have hpos_k : 0 < retProb G v (2 * k) := retProb_even_pos G hfin v hd k
  have hpos_k1 : 0 < retProb G v (2 * (k + 1)) := retProb_even_pos G hfin v hd (k + 1)
  have hrpos : 0 < r := div_pos hpos_k1 hpos_k
  let A := retProb G v (2 * k) / r ^ k
  have hApos : 0 < A := div_pos hpos_k (pow_pos hrpos k)
  have hsqrt_le : Real.sqrt r ≤ specRad G v := by
    have htend_inv : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((2 * (k + m) : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have hnat : Filter.Tendsto (fun m : ℕ => (2 * (k + m) : ℕ)) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        exact ⟨b, fun m hm => by omega⟩
      exact tendsto_one_div_atTop_nhds_zero_nat.comp hnat
    have htend_A : Filter.Tendsto
        (fun m : ℕ => A ^ ((1 : ℝ) / ((2 * (k + m) : ℕ) : ℝ)))
        Filter.atTop (nhds 1) := by
      have hcont : ContinuousAt (fun x : ℝ => A ^ x) 0 :=
        Real.continuousAt_const_rpow hApos.ne'
      have hcomp := hcont.tendsto.comp htend_inv
      simpa [Function.comp_def, Real.rpow_zero] using hcomp
    have hg : Filter.Tendsto
        (fun m : ℕ => A ^ ((1 : ℝ) / ((2 * (k + m) : ℕ) : ℝ)) * Real.sqrt r)
        Filter.atTop (nhds (Real.sqrt r)) := by
      simpa [one_mul] using htend_A.mul_const (Real.sqrt r)
    refine le_specRad_of_even_subseq G hfin htrans v k
      (fun m => A ^ ((1 : ℝ) / ((2 * (k + m) : ℕ) : ℝ)) * Real.sqrt r) (Real.sqrt r) hg ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
    have h2pos : (0 : ℝ) < ((2 * (k + m) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * (k + m) by omega)
    have hprod : A * (Real.sqrt r) ^ (2 * (k + m)) ≤ retProb G v (2 * (k + m)) := by
      have hsq : (Real.sqrt r) ^ (2 * (k + m)) = r ^ (k + m) := by
        rw [pow_mul, Real.sq_sqrt hrpos.le]
      rw [hsq, pow_add]
      have hsimp : A * (r ^ k * r ^ m) = retProb G v (2 * k) * r ^ m := by
        dsimp [A]
        field_simp
      rw [hsimp]
      exact retProb_even_lower_geom G hfin v hd k m
    have hpow_eq : (A * (Real.sqrt r) ^ (2 * (k + m))) ^ ((1 : ℝ) / ((2 * (k + m) : ℕ) : ℝ)) =
        A ^ ((1 : ℝ) / ((2 * (k + m) : ℕ) : ℝ)) * Real.sqrt r := by
      rw [Real.mul_rpow hApos.le (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (Real.sqrt_nonneg r)]
      have hmul : ((2 * (k + m) : ℕ) : ℝ) * (1 / ((2 * (k + m) : ℕ) : ℝ)) = 1 :=
        mul_one_div_cancel h2pos.ne'
      rw [hmul, Real.rpow_one]
    rw [← hpow_eq]
    exact Real.rpow_le_rpow (by positivity) hprod (by positivity)
  have hr_le : r ≤ specRad G v ^ 2 := by
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg r) hsqrt_le
    rwa [Real.mul_self_sqrt hrpos.le, ← sq] at hsq
  rwa [div_le_iff₀ hpos_k] at hr_le

lemma antitone_norm_retProb_even {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (hd : 1 ≤ (G.neighborSet v).ncard) :
    Antitone (fun k : ℕ => retProb G v (2 * k) / specRad G v ^ (2 * k)) := by
  have hρ : 0 < specRad G v := specRad_pos G hfin htrans v hd
  refine antitone_nat_of_succ_le fun k => ?_
  have hstep := retProb_even_step_le G hfin htrans v hd k
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc retProb G v (2 * (k + 1)) * specRad G v ^ (2 * k)
      ≤ (specRad G v ^ 2 * retProb G v (2 * k)) * specRad G v ^ (2 * k) :=
        mul_le_mul_of_nonneg_right hstep (by positivity)
    _ = retProb G v (2 * k) * specRad G v ^ (2 * (k + 1)) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
        ring

lemma retProb_odd_le_specRad_mul_even {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (hd : 1 ≤ (G.neighborSet v).ncard) (k : ℕ) :
    retProb G v (2 * k + 1) ≤ specRad G v * retProb G v (2 * k) := by
  have hρ : 0 < specRad G v := specRad_pos G hfin htrans v hd
  have hcs := retProb_cauchy_schwarz G hfin k (k + 1) v
  rw [show k + (k + 1) = 2 * k + 1 by ring] at hcs
  have hstep := retProb_even_step_le G hfin htrans v hd k
  have hsq : retProb G v (2 * k + 1) ^ 2 ≤ (specRad G v * retProb G v (2 * k)) ^ 2 := by
    calc retProb G v (2 * k + 1) ^ 2
        ≤ retProb G v (2 * k) * retProb G v (2 * (k + 1)) := hcs
      _ ≤ retProb G v (2 * k) * (specRad G v ^ 2 * retProb G v (2 * k)) :=
          mul_le_mul_of_nonneg_left hstep (retProb_nonneg G v (2 * k))
      _ = (specRad G v * retProb G v (2 * k)) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hρ.le (retProb_nonneg G v (2 * k)))

lemma isBigO_of_even {V : Type} (G : SimpleGraph V)
    (hfin : ∀ u, (G.neighborSet u).Finite)
    (htrans : ∀ x y : V, ∃ φ : G ≃g G, φ x = y) (v : V)
    (hd : 1 ≤ (G.neighborSet v).ncard)
    (heven : Asymptotics.IsBigO Filter.atTop (fun k : ℕ => retProb G v (2 * k))
      (fun k : ℕ => specRad G v ^ (2 * k) * (k : ℝ) ^ ((-3 : ℝ) / 2))) :
    Asymptotics.IsBigO Filter.atTop (retProb G v)
      (fun n : ℕ => specRad G v ^ n * (n : ℝ) ^ ((-3 : ℝ) / 2)) := by
  have hρ : 0 < specRad G v := specRad_pos G hfin htrans v hd
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp heven
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hC
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hrpow : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → n ≤ 4 * m →
      (m : ℝ) ^ ((-3 : ℝ) / 2) ≤ 8 * (n : ℝ) ^ ((-3 : ℝ) / 2) := by
    intro m n hm1 hn1 hle
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hleR : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hle
    have hmono : (4 * (m : ℝ)) ^ ((-3 : ℝ) / 2) ≤ (n : ℝ) ^ ((-3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hnpos hleR (by norm_num)
    have h4 : (4 : ℝ) ^ ((-3 : ℝ) / 2) = 1 / 8 := by
      have h2 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [h2, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [Real.mul_rpow (by norm_num) hmpos.le, h4] at hmono
    linarith
  have hbound : ∀ m : ℕ, K ≤ m →
      retProb G v (2 * m) ≤ C' * (specRad G v ^ (2 * m) * (m : ℝ) ^ ((-3 : ℝ) / 2)) := by
    intro m hmK
    have h := hK m hmK
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (retProb_nonneg G v (2 * m)),
      abs_of_nonneg (by positivity)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  rw [Asymptotics.isBigO_iff]
  refine ⟨8 * C', Filter.eventually_atTop.mpr ⟨2 * max K 1, fun n hn => ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (retProb_nonneg G v n),
    abs_of_nonneg (by positivity)]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm_bound := hbound m (by omega)
    have hscale := hrpow (m := m) (n := 2 * m) (by omega) (by omega) (by omega)
    calc retProb G v (2 * m)
        ≤ C' * (specRad G v ^ (2 * m) * (m : ℝ) ^ ((-3 : ℝ) / 2)) := hm_bound
      _ ≤ C' * (specRad G v ^ (2 * m) * (8 * ((2 * m : ℕ) : ℝ) ^ ((-3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hscale (by positivity)) hC'_nonneg
      _ = 8 * C' * (specRad G v ^ (2 * m) * ((2 * m : ℕ) : ℝ) ^ ((-3 : ℝ) / 2)) := by ring
  · have hm_bound := hbound m (by omega)
    have hscale := hrpow (m := m) (n := 2 * m + 1) (by omega) (by omega) (by omega)
    have hodd := retProb_odd_le_specRad_mul_even G hfin htrans v hd m
    calc retProb G v (2 * m + 1)
        ≤ specRad G v * retProb G v (2 * m) := hodd
      _ ≤ specRad G v * (C' * (specRad G v ^ (2 * m) * (m : ℝ) ^ ((-3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hm_bound hρ.le
      _ = C' * (specRad G v ^ (2 * m + 1) * (m : ℝ) ^ ((-3 : ℝ) / 2)) := by
          rw [pow_succ]; ring
      _ ≤ C' * (specRad G v ^ (2 * m + 1) * (8 * ((2 * m + 1 : ℕ) : ℝ) ^ ((-3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hscale (by positivity)) hC'_nonneg
      _ = 8 * C' * (specRad G v ^ (2 * m + 1) * ((2 * m + 1 : ℕ) : ℝ) ^ ((-3 : ℝ) / 2)) := by ring

private lemma case_deg_zero {V : Type} (G : SimpleGraph V) (v : V)
    (hd : (G.neighborSet v).ncard = 0) :
    Asymptotics.IsBigO Filter.atTop (retProb G v)
      (fun n : ℕ => specRad G v ^ n * (n : ℝ) ^ ((-3 : ℝ) / 2)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨0, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hzero : retProb G v n = 0 := by
    unfold retProb
    rw [hd, Nat.cast_zero, zero_pow (by omega), div_zero]
  simp [hzero]

end Helpers

end OMA.R_arxiv_2106_03174_R3

/-
The spectral-radius-one argument

Write u(n) for the return probability at time 2n. The squared distance
between consecutive walk distributions from adjacent starting points is
controlled by u(n) - u(n+1). Summing along short paths and using mass one
gives decay when balls have volume at least a constant times radius cubed.

To prove this volume bound, suppose that the ratios of ball volumes to
radius cubed have infimum zero. The construction below works with Gram
kernels of maps on vertices. It constructs a nonconstant harmonic map with
invariant distances and forces finite dimension by a local energy estimate,
a covering argument and a trace bound. The use of finite dimensional
harmonic functions to study growth goes back to B. Kleiner,
A new proof of Gromov's theorem on groups of polynomial growth.

The resulting affine action has an orbit coarsely covering large Euclidean
balls. Counting a grid in those balls bounds the dimension by two.
-/

noncomputable section
namespace Cubic
open Classical Finset SimpleGraph OMA.S_arxiv_2106_03174 OMA.R_arxiv_2106_03174_R3

structure Net (V : Type) where
  G : SimpleGraph V
  o : V
  conn : G.Connected
  lf : ∀ x, (G.neighborSet x).Finite
  tr : ∀ x y : V, ∃ φ : G ≃g G, φ x = y
  pos : 0 < (G.neighborSet o).ncard

namespace Net
variable {V : Type} (X : Net V)

def N (x : V) := (X.lf x).toFinset
def d : ℝ := (X.G.neighborSet X.o).ncard

@[simp] lemma memN {x y : V} : y ∈ X.N x ↔ X.G.Adj x y := by
  simp [N]
lemma deg (x : V) : ((X.N x).card : ℝ) = X.d := by
  rw [N, ← Set.ncard_eq_toFinset_card _ (X.lf x), deg_eq_const X.G X.tr X.o x]; rfl
lemma dp : 0 < X.d := by exact Nat.cast_pos.mpr X.pos

lemma bf (x : V) (n : ℕ) : {y | X.G.dist x y ≤ n}.Finite := by
  apply ((Set.finite_range (fun i : Fin (n+1) => i.val)).biUnion
    (fun i _ => reachable_set_finite X.G X.lf i x)).subset
  intro y hy
  exact Set.mem_iUnion₂.mpr ⟨X.G.dist x y, ⟨⟨_,Nat.lt_succ_of_le hy⟩,rfl⟩,
    X.conn.exists_walk_length_eq_dist x y⟩

def B (x : V) (n : ℕ) := (X.bf x n).toFinset
@[simp] lemma memB {x y : V} {n : ℕ} : y ∈ X.B x n ↔ X.G.dist x y ≤ n :=
  (X.bf x n).mem_toFinset
def vol (n : ℕ) : ℝ := (X.B X.o n).card
def Lower (k : ℕ) := ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * n ^ k ≤ X.vol n

def p (n : ℕ) (x y : V) :=
  ({w : X.G.Walk x y | w.length = n}.ncard : ℝ) / X.d ^ n
def u (n : ℕ) := X.p (2*n) X.o X.o
lemma pn (n : ℕ) (x y : V) : 0 ≤ X.p n x y := by
  have := X.dp; unfold p; positivity
lemma sym (n : ℕ) (x y : V) : X.p n x y = X.p n y x := by
  rw [p, p, walk_ncard_reverse]
lemma step (n : ℕ) (x y : V) :
    ∑ z ∈ X.N x, X.p n z y = X.d * X.p (n+1) x y := by
  unfold p N
  rw [← sum_div, walk_ncard_succ X.G X.lf, Nat.cast_sum, pow_succ]
  have := X.dp
  field_simp

lemma inv (φ : X.G ≃g X.G) (n : ℕ) (x y : V) :
    X.p n (φ x) (φ y) = X.p n x y := by
  induction n generalizing x with
  | zero =>
    rw [p,p,walk_ncard_zero,walk_ncard_zero, φ.injective.eq_iff]
  | succ n ih =>
    apply mul_left_cancel₀ X.dp.ne'
    rw [← X.step, ← X.step]
    symm
    apply sum_equiv φ.toEquiv
    · intro i; exact X.memN.trans (φ.map_rel_iff.symm.trans X.memN.symm)
    · exact fun i _ => (ih i).symm

lemma diag (n : ℕ) (x : V) : X.p (2*n) x x = X.u n := by
  obtain ⟨φ,h⟩ := X.tr X.o x
  rw [← h, X.inv]; rfl

lemma mass (n : ℕ) (x : V) (S : Finset V) :
    ∑ y ∈ S, X.p n x y ≤ 1 := by
  have hd := X.dp
  refine (sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := X.B x n))
    (fun i _ _ => X.pn n x i)).trans ?_
  unfold p
  rw [← sum_div, ← Nat.cast_sum, sum_walk_ncard_eq_pow X.G X.lf _
    (deg_eq_const X.G X.tr X.o), Nat.cast_pow]
  · change X.d ^ n / X.d ^ n ≤ 1
    rw [div_self (by positivity)]
  · rintro y ⟨w,rfl⟩
    exact mem_union_right _ (X.memB.mpr (X.G.dist_le w))

lemma dot (n m : ℕ) (x y : V) (S : Finset V) (h : X.B x n ⊆ S) :
    ∑ z ∈ S, X.p n x z * X.p m y z = X.p (n+m) x y := by
  simp_rw [fun z => X.sym m y z]
  unfold p
  rw [walk_ncard_add X.G X.lf n m x y S, Nat.cast_sum, pow_add, sum_div]
  · exact sum_congr rfl fun i _ => by rw [Nat.cast_mul, div_mul_div_comm]
  · rintro z ⟨w,rfl⟩; exact h (X.memB.mpr (X.G.dist_le w))

def err (n : ℕ) (x y : V) := X.u n - 2 * X.p (2*n+1) x y + X.u (n+1)

lemma dot_self (n : ℕ) (x : V) (S : Finset V) (h : X.B x n ⊆ S) :
    ∑ z ∈ S, X.p n x z ^ 2 = X.u n := by
  simp_rw [sq]; rw [X.dot _ _ _ _ _ h, ← two_mul, X.diag]

lemma err_eq (n : ℕ) (x y : V) (S : Finset V)
    (hx : X.B x n ⊆ S) (hy : X.B y (n+1) ⊆ S) :
    ∑ z ∈ S, (X.p n x z - X.p (n+1) y z)^2 = X.err n x y := by
  simp_rw [sub_sq, mul_assoc]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, X.dot_self _ _ _ hx,
    X.dot_self _ _ _ hy, X.dot _ _ _ _ _ hx, ← add_assoc, ← two_mul]; rfl

lemma err_nn (n : ℕ) (x y : V) : 0 ≤ X.err n x y := by
  rw [← X.err_eq n x y (X.B x n ∪ X.B y (n+1)) subset_union_left subset_union_right]
  exact sum_nonneg fun i _ => sq_nonneg _

lemma err_sum (n : ℕ) (y : V) :
    ∑ x ∈ X.N y, X.err n x y = X.d * (X.u n - X.u (n+1)) := by
  unfold err
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, X.step, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, X.deg, show 2*n+1+1=2*(n+1) by omega, X.diag]
  ring

lemma err_le (n : ℕ) {x y : V} (h : X.G.Adj x y) :
    X.err n x y ≤ X.d * (X.u n - X.u (n+1)) := by
  rw [← X.err_sum n y]
  exact single_le_sum (f := fun x => X.err n x y) (fun i _ => X.err_nn _ _ _)
    (X.memN.mpr h.symm)

lemma u_nn (n : ℕ) : 0 ≤ X.u n := X.pn _ _ _
lemma dec (n : ℕ) : X.u (n+1) ≤ X.u n := by
  have : 0 ≤ X.d * (X.u n - X.u (n+1)) := by
    rw [← X.err_sum n X.o]; exact sum_nonneg fun i _ => X.err_nn _ _ _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right this X.dp)

lemma cross (n : ℕ) {x y : V} (h : X.G.Adj x y) (v : V) :
    |X.p (2*n) x v - X.p (2*n+1) y v| ≤
      Real.sqrt (X.d * (X.u n - X.u (n+1)) * X.u n) := by
  let S := X.B x n ∪ X.B y (n+1) ∪ X.B v n
  have hx : X.B x n ⊆ S := subset_union_left.trans subset_union_left
  have hy : X.B y (n+1) ⊆ S := subset_union_right.trans subset_union_left
  have hv : X.B v n ⊆ S := subset_union_right
  have aux := sum_mul_sq_le_sq_mul_sq S (fun i => X.p n x i - X.p (n+1) y i) (X.p n v)
  simp only [sub_mul] at aux
  rw [sum_sub_distrib, X.err_eq _ _ _ _ hx hy, X.dot_self _ _ _ hv,
    X.dot _ _ _ _ _ hx, X.dot _ _ _ _ _ hy, ← two_mul,
    show n+1+n = 2*n+1 by omega] at aux
  exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact aux.trans (mul_le_mul_of_nonneg_right (X.err_le n h) (X.u_nn n)))

lemma chain {f : V → ℝ} {a : ℝ} (h : ∀ x y, X.G.Adj x y → |f x - f y| ≤ a)
    (x y : V) : |f x - f y| ≤ X.G.dist x y * a := by
  obtain ⟨p,hp⟩ := X.conn.exists_walk_length_eq_dist x y
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | cons he p ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add (h _ _ he) ih)

lemma scale (n r : ℕ)
    (h : 16 * X.d * (r:ℝ)^2 * (X.u n - X.u (n+1)) < X.u n) :
    X.vol r * X.u n ≤ 4 := by
  let a := Real.sqrt (X.d * (X.u n - X.u (n+1)) * X.u n)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hn := X.u_nn n
  have hd := X.dp
  have hu := sub_nonneg.mpr (X.dec n)
  have hr : (r:ℝ) * (a+a) ≤ X.u n/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    have he : a^2 = X.d * (X.u n - X.u (n+1)) * X.u n :=
      Real.sq_sqrt (by positivity)
    rw [mul_pow, show (a+a)^2 = 4*a^2 by ring, he]
    linarith only [mul_le_mul_of_nonneg_right h.le hn]
  let f (x : V) := X.p (2*n) x X.o + X.p (2*n+1) x X.o
  have hL (x y : V) (e : X.G.Adj x y) : |f x - f y| ≤ a+a := by
    unfold f
    rw [show ∀ x y z t : ℝ, x+y-(z+t)=(x-t)+(y-z) by intros;ring]
    exact (abs_add_le _ _).trans (add_le_add (X.cross n e X.o)
      (by rw [abs_sub_comm]; exact X.cross n e.symm X.o))
  have hlo (y : V) (hy : y ∈ X.B X.o r) : X.u n/2 ≤ f y := by
    have ht := (X.chain hL X.o y).trans ((mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (X.memB.mp hy)) (add_nonneg ha ha)).trans hr)
    have hz : X.u n ≤ f X.o := le_add_of_nonneg_right (X.pn _ _ _)
    linarith only [hz, (le_abs_self _).trans ht]
  have hb := sum_le_sum hlo
  simp only [f, sum_const, nsmul_eq_mul, sum_add_distrib, fun n x => X.sym n x X.o] at hb
  unfold vol
  linarith only [hb, X.mass (2*n) X.o (X.B X.o r), X.mass (2*n+1) X.o (X.B X.o r)]

end Net
end Cubic
end

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph
variable {V : Type} (X : Net V)

lemma dist_map (g : X.G ≃g X.G) (x y : V) :
    X.G.dist (g x) (g y) = X.G.dist x y := by
  have h (g : X.G ≃g X.G) (x y : V) : X.G.dist (g x) (g y) ≤ X.G.dist x y := by
    obtain ⟨p,hp⟩ := X.conn.exists_walk_length_eq_dist x y
    simpa [hp] using X.G.dist_le (p.map g.toHom)
  exact le_antisymm (h g x y) (by simpa using h g.symm (g x) (g y))

lemma cardB (x : V) (n : ℕ) : ((X.B x n).card : ℝ) = X.vol n := by
  obtain ⟨g,hg⟩ := X.tr x X.o
  unfold vol
  rw [← hg]
  congr 1
  apply card_equiv g.toEquiv
  intro y
  change y ∈ X.B x n ↔ g y ∈ X.B (g x) n
  rw [X.memB,X.memB,X.dist_map]
lemma subB {x y : V} {m n : ℕ} (h : X.G.dist y x + m ≤ n) : X.B x m ⊆ X.B y n :=
  fun _ he => X.memB.mpr (X.conn.dist_triangle.trans
    ((Nat.add_le_add_left (X.memB.mp he) _).trans h))

lemma monoB (x : V) {m n : ℕ} (h : m ≤ n) : X.B x m ⊆ X.B x n :=
  fun _ he => X.memB.mpr ((X.memB.mp he).trans h)

lemma monoV : Monotone X.vol := fun _ _ h =>
  Nat.cast_le.mpr (card_le_card (X.monoB _ h))

lemma vp (n : ℕ) : 0 < X.vol n :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨X.o,X.memB.mpr (by simp)⟩)

lemma far [Infinite V] (x : V) (r : ℕ) : ∃ y : V, X.G.dist x y = r := by
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset (X.B x r)
  rw [X.memB] at hz
  have aux (v : V) (p : X.G.Walk v z) (hv : X.G.dist x v ≤ r) :
      ∃ y : V, X.G.dist x y = r := by
    induction p with
    | nil => exact False.elim (hz hv)
    | @cons a b c hab p ih =>
      rcases hv.eq_or_lt with he | hl
      · exact ⟨_,he⟩
      have h : X.G.dist x b ≤ X.G.dist x a + 1 := by
        simpa [dist_eq_one_iff_adj.mpr hab] using
          (X.conn.dist_triangle (u:=x) (v:=a) (w:=b))
      exact ih hz (h.trans hl)
  obtain ⟨p⟩ := X.conn x z
  exact aux x p (by simp)

lemma record (hw : ¬ X.Lower 3) (m : ℕ) :
    ∃ n : ℕ, m < n ∧ ∀ i : ℕ, i ≤ n → X.vol n * i^3 ≤ X.vol i * n^3 := by
  have h : ∃ n : ℕ, X.vol n * ((m:ℝ)+1)^3 < X.vol 0 * n^3 := by
    by_contra! h
    exact hw ⟨X.vol 0 / ((m:ℝ)+1)^3, div_pos (X.vp _) (by positivity), fun n => by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; exact h n⟩
  let n := Nat.find h
  have hn : X.vol n * ((m:ℝ)+1)^3 < X.vol 0 * n^3 := Nat.find_spec h
  refine ⟨n,?_,?_⟩
  · by_contra! he
    have h1 : (n:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast he.trans (Nat.le_succ m)
    exact hn.not_ge (mul_le_mul (X.monoV (Nat.zero_le n))
      (pow_le_pow_left₀ (by positivity) h1 _) (by positivity) (X.vp _).le)
  · intro i hi
    rcases hi.eq_or_lt with rfl|hil
    · exact le_rfl
    have hl := le_of_not_gt (Nat.find_min h hil)
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((m:ℝ)+1)^3 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hn.le (show (0:ℝ) ≤ i^3 by positivity),
      mul_le_mul_of_nonneg_right hl (show (0:ℝ) ≤ n^3 by positivity)]

lemma doubling (hw : ¬ X.Lower 3) (k m : ℕ) (hk : 0 < k) :
    ∃ r : ℕ, m < r ∧ X.vol (10*(k*r)) ≤ 20^3 * X.vol (k*r) ∧
      X.vol (10*(k*r)) ≤ (20*(k:ℝ))^3 * X.vol r := by
  obtain ⟨n,hn,hrec⟩ := X.record hw (10*k*(m+1))
  let r := n/(10*k)
  have hp : 0 < 10*k := by positivity
  have hr : m < r := (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; exact hn.le)
  have hu : 10*(k*r) ≤ n := by rw [← mul_assoc, mul_comm]; exact Nat.div_mul_le_self _ _
  have hh : n ≤ 20*k*r := by
    have hh := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (n/(10*k)))
    change n < (r+1)*(10*k) at hh
    nlinarith [Nat.mul_le_mul_left k (show 1 ≤ r by omega)]
  have aux (a i : ℕ) (hi : 0 < i) (hin : i ≤ n) (hai : n ≤ a*i) :
      X.vol (10*(k*r)) ≤ (a:ℝ)^3 * X.vol i := by
    refine (X.monoV hu).trans ?_
    apply le_of_mul_le_mul_right _ (show 0 < (i:ℝ)^3 by positivity)
    refine (hrec i hin).trans ?_
    have ha : (n:ℝ) ≤ a*(i:ℝ) := by exact_mod_cast hai
    rw [mul_right_comm, ← mul_pow, mul_comm _ (X.vol i)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha _) (X.vp _).le
  have hkr := Nat.le_mul_of_pos_left r hk
  refine ⟨r,hr,?_,?_⟩
  · simpa using aux 20 (k*r) (by omega) (by omega) (by rwa [← mul_assoc])
  · simpa using aux (20*k) r (by omega) (by omega) hh

lemma fol (hw : ¬ X.Lower 3) {a : ℝ} (ha : 1 < a) (k : ℕ) :
    ∃ n : ℕ, X.vol (n+k) ≤ a * X.vol n := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((20:ℝ)^3) ha
  obtain ⟨r,hr,h,_⟩ := X.doubling hw 1 (j*k) (by decide)
  rw [one_mul] at h
  by_contra! hh
  have hi (i : ℕ) : a^i * X.vol r ≤ X.vol (r+i*k) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_assoc, Nat.succ_mul, ← add_assoc]
      exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (hh _).le
  exact (mul_lt_mul_of_pos_right hj (X.vp r)).not_ge
    ((hi j).trans ((X.monoV (by omega : r+j*k ≤ 10*r)).trans h))

lemma swap (S : Finset V) (f : V → V → ℝ) :
    ∑ x ∈ S, ∑ y ∈ X.N x, (if y ∈ S then f x y else 0) =
    ∑ y ∈ S, ∑ x ∈ X.N y, (if x ∈ S then f x y else 0) := by
  simp_rw [← sum_filter, filter_mem_eq_inter, inter_comm _ S, ← filter_mem_eq_inter,
    sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    simp only [X.memN, adj_comm (u:=x) (v:=y)]

lemma transport_le (hw : ¬ X.Lower 3) (f : V → V → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) (a b : ℝ)
    (ho : ∀ x, ∑ y ∈ X.N x, f x y = a)
    (hi : ∀ x, ∑ y ∈ X.N x, f y x = b) : a ≤ b := by
  have hb : 0 ≤ b := by rw [← hi X.o]; exact sum_nonneg (fun _ _ => hf _ _)
  by_contra! h
  obtain ⟨n,hn⟩ := X.fol hw (show 1 < 1+(a-b)/(b+1) by
    exact lt_add_of_pos_right _ (div_pos (by linarith) (by linarith))) 1
  let S := X.B X.o (n+1)
  have ha : X.vol n * a ≤ X.vol (n+1) * b := by
    have aux : X.vol n * a = ∑ x ∈ X.B X.o n, ∑ y ∈ X.N x,
        (if y ∈ S then f x y else 0) := by
      rw [show X.vol n * a = ∑ _ ∈ X.B X.o n, a by simp [vol]]
      apply sum_congr rfl
      intro x hx
      rw [← ho x]
      refine sum_congr rfl fun y hy => (if_pos ?_).symm
      exact X.memB.mpr (X.conn.dist_triangle.trans (Nat.add_le_add
        (X.memB.mp hx) (dist_eq_one_iff_adj.mpr (X.memN.mp hy)).le))
    rw [aux]
    refine (sum_le_sum_of_subset_of_nonneg (X.monoB X.o (Nat.le_succ n))
      (fun x _ _ => sum_nonneg (fun y _ => by split; exact hf _ _; exact le_rfl))).trans ?_
    rw [X.swap S, show X.vol (n+1) * b = ∑ _ ∈ S, b by simp [S,vol]]
    refine sum_le_sum fun y _ => ?_
    rw [← hi y]
    exact sum_le_sum fun x _ => by split; exact le_rfl; exact hf _ _
  have hh : (1+(a-b)/(b+1))*b < a := by
    field_simp
    linarith
  exact (mul_lt_mul_of_pos_left hh (X.vp n)).not_ge (ha.trans
    ((mul_le_mul_of_nonneg_right hn hb).trans_eq (by ring)))

end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph RealInnerProductSpace
open scoped InnerProductSpace
variable {V : Type} (X : Net V)

lemma sumN {A : Type} [AddCommMonoid A] (g : X.G ≃g X.G) (x : V)
    (f : V → A) : ∑ y ∈ X.N (g x), f y = ∑ y ∈ X.N x, f (g y) := by
  symm
  exact sum_equiv g.toEquiv (fun _ => X.memN.trans (g.map_rel_iff.symm.trans X.memN.symm))
    (fun _ _ => rfl)

lemma stat {f : V → V → ℝ} (hf : ∀ (g : X.G ≃g X.G) x y, f (g x) (g y) = f x y)
    (x : V) : ∑ y ∈ X.N x, f x y = ∑ y ∈ X.N X.o, f X.o y := by
  obtain ⟨g,rfl⟩ := X.tr X.o x
  rw [X.sumN]
  exact sum_congr rfl fun i _ => hf _ _ _

lemma transport (hw : ¬ X.Lower 3) (f : V → V → ℝ)
    (hf : ∀ (g : X.G ≃g X.G) x y, f (g x) (g y) = f x y) :
    ∑ y ∈ X.N X.o, f X.o y = ∑ y ∈ X.N X.o, f y X.o := by
  have pos (q : V → V → ℝ) (h : ∀ (g : X.G ≃g X.G) x y, q (g x) (g y) = q x y)
      (hp : ∀ x y, 0 ≤ q x y) :
      ∑ y ∈ X.N X.o, q X.o y = ∑ y ∈ X.N X.o, q y X.o := by
    have h' : ∀ (g : X.G ≃g X.G) x y, q (g y) (g x) = q y x := fun g x y => h g y x
    exact le_antisymm (X.transport_le hw q hp _ _ (X.stat h) (X.stat (f:=fun x y => q y x) h'))
      (X.transport_le hw (fun x y => q y x) (fun _ _ => hp _ _) _ _
        (X.stat (f:=fun x y => q y x) h') (X.stat h))
  have p := pos (fun x y => |f x y|) (by intros; simp [hf]) (fun _ _ => abs_nonneg _)
  have q := pos (fun x y => |f x y| - f x y) (by intros; simp [hf])
    (fun _ _ => sub_nonneg.mpr (le_abs_self _))
  simp only [sum_sub_distrib] at q
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def en (f : V → E) (x : V) := ∑ y ∈ X.N x, ‖f x - f y‖^2
def lap (f : V → E) (x : V) := ∑ y ∈ X.N x, (f x - f y)
def invG (f : V → E) := ∀ (g : X.G ≃g X.G) x y, ⟪f (g x), f (g y)⟫_ℝ = ⟪f x, f y⟫_ℝ
def sm (t : ℝ) (f : V → E) (x : V) := f x - t • X.lap f x
variable {X}

lemma invG.norm {f : V → E} (h : X.invG f) (x : V) : ‖f x‖^2 = ‖f X.o‖^2 := by
  obtain ⟨g,rfl⟩ := X.tr X.o x
  rw [← real_inner_self_eq_norm_sq, h, real_inner_self_eq_norm_sq]

lemma invG.cross {f : V → E} (h : X.invG f) (g : X.G ≃g X.G) (x y : V) :
    ⟪X.lap f (g x), f (g y)⟫_ℝ = ⟪X.lap f x, f y⟫_ℝ := by
  rw [lap, X.sumN, lap, sum_inner, sum_inner]
  exact sum_congr rfl fun i _ => by rw [inner_sub_left,inner_sub_left,h,h]

lemma invG.laps {f : V → E} (h : X.invG f) : X.invG (X.lap f) := by
  intro g x y
  conv_lhs => rhs; unfold lap; rw [X.sumN]
  conv_rhs => rhs; unfold lap
  rw [inner_sum, inner_sum]
  exact sum_congr rfl fun i _ => by rw [inner_sub_right, inner_sub_right, h.cross, h.cross]

lemma invG.smooth {f : V → E} (h : X.invG f) (t : ℝ) : X.invG (X.sm t f) := by
  intro g x y
  simp only [sm, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    h _ _ _, h.cross, h.laps _ _ _, real_inner_comm (X.lap f _) (f _)]

lemma invG.energy {f : V → E} (h : X.invG f) (x : V) :
    X.en f x = 2 * ⟪X.lap f x, f x⟫_ℝ := by
  rw [en,lap,sum_inner,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [norm_sub_sq_real,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm (f i),
    h.norm i,h.norm x]
  ring

lemma invG.decrease {f : V → E} (h : X.invG f) (hw : ¬ X.Lower 3)
    (t : ℝ) (ht : 2 * X.d * t = 1) :
    X.en (X.sm t f) X.o ≤ X.en f X.o - 2*t*‖X.lap f X.o‖^2 := by
  let L := X.lap f
  have H := X.transport hw (fun x y => ⟪L x, f x - f y⟫_ℝ)
    (fun g x y => by unfold L; rw [inner_sub_right, inner_sub_right, h.cross,h.cross])
  simp only [inner_sub_right, sum_sub_distrib] at H
  have H' : (∑ y ∈ X.N X.o, ⟪L X.o - L y, f X.o - f y⟫_ℝ) = 2*‖L X.o‖^2 := by
    have H1 : ‖L X.o‖^2 = ∑ y ∈ X.N X.o, ⟪L X.o, f X.o - f y⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sum]; rfl
    rw [H1]; simp only [inner_sub_left, inner_sub_right, sum_sub_distrib]
    linarith
  have H2 : X.en L X.o ≤ 4 * X.d * ‖L X.o‖^2 := by
    refine (sum_le_sum (s := X.N X.o) (g := fun _ => 4 * ‖L X.o‖^2)
      (f := fun y => ‖L X.o - L y‖^2) (fun y _ => ?_)).trans ?_
    · have hn : ‖L y‖^2 = ‖L X.o‖^2 := h.laps.norm y
      nlinarith [norm_sub_le (L X.o) (L y),norm_nonneg (L X.o - L y),
        sq_nonneg (‖L X.o‖ - ‖L y‖)]
    · rw [sum_const,nsmul_eq_mul,X.deg]; exact le_of_eq (by ring)
  have eq : X.en (X.sm t f) X.o = X.en f X.o - 2*t*(2*‖L X.o‖^2) + t^2 * X.en L X.o := by
    rw [← H']
    unfold en
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    change ‖(f X.o - t • L X.o) - (f y - t • L y)‖^2 = _
    rw [sub_sub_sub_comm, ← smul_sub, norm_sub_sq_real, real_inner_smul_right,
      real_inner_comm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [eq]
  change _ ≤ _ - _ * ‖L X.o‖^2
  linarith only [mul_le_mul_of_nonneg_left H2 (sq_nonneg t),
    congrArg (fun z : ℝ => z * t * ‖L X.o‖^2) ht]

lemma invG.mass {f : V → E} (h : X.invG f) (t : ℝ) :
    ‖f X.o‖^2 - t * X.en f X.o ≤ ‖X.sm t f X.o‖^2 := by
  rw [sm, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, h.energy]
  linarith [sq_nonneg ‖t • X.lap f X.o‖]

lemma invG.eneq {f : V → E} (h : X.invG f) (x : V) : X.en f x = X.en f X.o := by
  obtain ⟨g,rfl⟩ := X.tr X.o x
  rw [h.energy, h.energy X.o, h.cross]

lemma invG.lip {f : V → E} (h : X.invG f) (x y : V) :
    ‖f x - f y‖^2 ≤ (X.G.dist x y : ℝ)^2 * X.en f X.o := by
  have hL (v w : V) (e : X.G.Adj v w) :
      |‖f v - f y‖ - ‖f w - f y‖| ≤ Real.sqrt (X.en f X.o) := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, ← h.eneq v]
    exact Real.le_sqrt_of_sq_le (single_le_sum (f:= fun i => ‖f v - f i‖^2)
      (fun _ _ => sq_nonneg _) (X.memN.mpr e))
  have hh := X.chain hL x y
  rw [sub_self, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hh
  have hp : 0 ≤ X.en f X.o := sum_nonneg fun _ _ => sq_nonneg _
  simpa only [mul_pow, Real.sq_sqrt hp] using pow_le_pow_left₀ (norm_nonneg _) hh 2

def short (X : Net V) (f : V → E) (r : ℕ) :=
  ∀ x y, r < X.G.dist x y → ⟪f x, f y⟫_ℝ = 0

lemma short.sm {f : V → E} {r : ℕ} (h : X.short f r) (t : ℝ) :
    X.short (X.sm t f) (r+2) := by
  have aux {x : V} {w : E} (hw : ⟪f x, w⟫_ℝ = 0)
      (hn : ∀ y ∈ X.N x, ⟪f y,w⟫_ℝ = 0) : ⟪X.sm t f x,w⟫_ℝ = 0 := by
    rw [Net.sm,inner_sub_left,real_inner_smul_left,lap,sum_inner]
    rw [sum_eq_zero (fun y hy => by rw [inner_sub_left,hw,hn y hy, sub_self])]
    simp [hw]
  have aux' (x y : V) (hxy : r+1 < X.G.dist x y) : ⟪X.sm t f x, f y⟫_ℝ = 0 := by
    apply aux (h x y (by omega))
    intro z hz
    apply h
    have hh := X.conn.dist_triangle (u:=x) (v:=z) (w:=y)
    rw [dist_eq_one_iff_adj.mpr (X.memN.mp hz)] at hh
    omega
  intro x y hxy
  rw [real_inner_comm]
  apply aux (by rw [real_inner_comm]; exact aux' x y (by omega))
  intro z hz
  rw [real_inner_comm]
  apply aux'
  have hh := X.conn.dist_triangle (u:=x) (v:=z) (w:=y)
  rw [dist_eq_one_iff_adj.mpr (X.memN.mp hz).symm] at hh
  omega

end Cubic.Net
end

noncomputable section
namespace Cubic
open Classical Finset RealInnerProductSpace
open scoped InnerProductSpace
variable {V : Type}
abbrev K (V : Type) := V → V → ℝ
abbrev W (V : Type) := V →₀ ℝ

def form (k : K V) : W V →ₗ[ℝ] W V →ₗ[ℝ] ℝ :=
  Finsupp.lift _ ℝ _ (fun i => Finsupp.lift _ ℝ _ (k i))
def point (i : V) : W V := Finsupp.single i 1

lemma form_eq (k : K V) (a b : W V) :
    form k a b = ∑ i ∈ a.support, ∑ j ∈ b.support, a i * (b j * k i j) := by
  simp [form,Finsupp.lift_apply,Finsupp.sum,LinearMap.sum_apply,mul_sum]

lemma form_pt (k : K V) (i j : V) : form k (point i) (point j) = k i j := by
  simp [form,point,Finsupp.lift_apply]

lemma form_cont (a b : W V) : Continuous (fun k : K V => form k a b) := by
  simp_rw [form_eq]
  fun_prop

structure Good (k : K V) : Prop where
  symm : ∀ i j, k i j = k j i
  pos : ∀ a : W V, 0 ≤ form k a a

lemma closed_all {A I : Type} [TopologicalSpace A] {p : A → I → Prop}
    (h : ∀ i, IsClosed {a | p a i}) : IsClosed {a | ∀ i, p a i} := by
  rw [Set.ofPred_forall]; exact isClosed_iInter h

lemma closed_good : IsClosed {k : K V | Good k} := by
  have he : {k : K V | Good k} = {k : K V | ∀ i j, k i j = k j i} ∩
      {k : K V | ∀ a : W V, 0 ≤ form k a a} :=
    Set.ext fun k => ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.1,h.2⟩⟩
  rw [he]
  exact (closed_all (fun _ => closed_all fun _ =>
    isClosed_eq (by fun_prop) (by fun_prop))).inter
    (closed_all fun _ => isClosed_le continuous_const (form_cont _ _))

abbrev Good.core {k : K V} (h : Good k) : PreInnerProductSpace.Core ℝ (W V) where
  inner x y := form k x y
  conj_inner_symm x y := by
    simp only [conj_trivial,form_eq]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.symm j i]; ring
  re_inner_nonneg := h.pos
  add_left x y z := by rw [map_add, LinearMap.add_apply]
  smul_left x y r := by simp

def Gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : V → E) :
    K V := fun x y => ⟪f x, f y⟫_ℝ
def lin {E : Type} [AddCommGroup E] [Module ℝ E] (f : V → E) := Finsupp.lift _ ℝ _ f

lemma form_gram {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : V → E) (a b : W V) :
    form (Gram f) a b = ⟪lin f a, lin f b⟫_ℝ := by
  simp [form_eq,lin,Finsupp.lift_apply,Finsupp.sum,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,Gram]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma gram_good {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : V → E) : Good (Gram f) := by
  refine ⟨fun _ _ => real_inner_comm _ _,fun a => ?_⟩
  rw [form_gram,real_inner_self_eq_norm_sq]; positivity

lemma Good.rep {k : K V} (h : Good k) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (f : V → E), Gram f = k ∧ Function.Surjective (lin f) := by
  let co := h.core
  let := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (W V) _ _ _ co
  let := InnerProductSpace.ofCore co
  let E := SeparationQuotient (W V)
  let f (i : V) : E := SeparationQuotient.mk (point i)
  refine ⟨E, inferInstance, inferInstance, f, ?_, ?_⟩
  · funext i j
    exact (SeparationQuotient.inner_mk_mk (𝕜:=ℝ) (point i) (point j)).trans (form_pt k i j)
  · have hl : lin f = (SeparationQuotient.mkCLM ℝ (W V)).toLinearMap := by
      ext i
      simp [lin,Finsupp.lift_apply, f, point]
    rw [hl]
    exact SeparationQuotient.surjective_mk

end Cubic
end

noncomputable section
namespace Cubic
open Classical Finset SimpleGraph RealInnerProductSpace
open scoped InnerProductSpace
variable {V : Type}
def four (k : K V) (x y z w : V) := k x z - k x w - (k y z - k y w)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma gram4 (f : V → E) (x y z w : V) :
    four (Gram f) x y z w = ⟪f x - f y, f z - f w⟫_ℝ := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right]; rfl
lemma gram2 (f : V → E) (x y : V) :
    four (Gram f) x y x y = ‖f x - f y‖^2 := by rw [gram4,real_inner_self_eq_norm_sq]

namespace Net
variable (X : Net V)

def weight (k : K V) := ∑ y ∈ X.N X.o, k y y
def defect (k : K V) := ∑ y ∈ X.N X.o, ∑ z ∈ X.N X.o, k y z
def inv4 (k : K V) := ∀ (g : X.G ≃g X.G) x y z w, four k (g x) (g y) (g z) (g w) = four k x y z w
def fam : Set (K V) :=
  {k | Good k ∧ k X.o X.o = 0 ∧ X.inv4 k ∧ X.weight k = 1}
def fam0 : Set (K V) := {k | k ∈ X.fam ∧ X.defect k = 0}

lemma weight_cont : Continuous X.weight := by unfold weight; fun_prop
lemma defect_cont : Continuous X.defect := by unfold defect; fun_prop

lemma closed_fam : IsClosed X.fam := by
  refine closed_good.inter (IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
    (IsClosed.inter ?_ (isClosed_eq X.weight_cont continuous_const)))
  unfold four
  exact closed_all fun _ => closed_all fun _ => closed_all fun _ => closed_all fun _ =>
    closed_all fun _ => isClosed_eq (by fun_prop) (by fun_prop)

omit [InnerProductSpace ℝ E] in
lemma lap_zero (f : V → E) (hf : f X.o = 0) :
    X.lap f X.o = -(∑ y ∈ X.N X.o, f y) := by simp [lap,hf,sum_neg_distrib]

lemma defect_gram (f : V → E) (hf : f X.o = 0) :
    X.defect (Gram f) = ‖X.lap f X.o‖^2 := by
  rw [X.lap_zero f hf, norm_neg, ← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum,defect,Gram]

lemma weight_gram (f : V → E) (hf : f X.o = 0) :
    X.weight (Gram f) = X.en f X.o := by
  simp [weight,en,hf,Gram]

lemma centered {f : V → E} (h : Gram f ∈ X.fam) : f X.o = 0 := by
  have hh := h.2.1
  simpa [Gram,real_inner_self_eq_norm_sq] using hh

lemma inv_energy {f : V → E} (hi : X.inv4 (Gram f)) (x : V) :
    X.en f x = X.en f X.o := by
  obtain ⟨g,rfl⟩ := X.tr X.o x
  rw [en,X.sumN,en]
  exact sum_congr rfl fun y _ => by rw [← gram2,← gram2,hi]

lemma unit_energy {f : V → E} (h : Gram f ∈ X.fam) (x : V) : X.en f x = 1 := by
  rw [X.inv_energy h.2.2.1, ← X.weight_gram f (X.centered h)]
  exact h.2.2.2

lemma harmonic {f : V → E} (h : Gram f ∈ X.fam0) (x : V) : X.lap f x = 0 := by
  have hh : ‖X.lap f X.o‖^2 = 0 := by
    rw [← X.defect_gram f (X.centered h.1)]; exact h.2
  obtain ⟨g,rfl⟩ := X.tr X.o x
  have he : ‖X.lap f (g X.o)‖^2 = ‖X.lap f X.o‖^2 := by
    simp only [← real_inner_self_eq_norm_sq,lap,X.sumN,sum_inner,inner_sum,← gram4,
      h.1.2.2.1 _ _ _ _ _]
  simpa using he.trans hh

lemma lip {f : V → E} (h : Gram f ∈ X.fam) (x y : V) :
    ‖f x - f y‖ ≤ X.G.dist x y := by
  have hL (v w : V) (e : X.G.Adj v w) : |‖f v - f y‖ - ‖f w - f y‖| ≤ 1 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right]
    apply le_of_sq_le_sq _ zero_le_one
    rw [one_pow, ← X.unit_energy h v]
    exact single_le_sum (f:=fun i => ‖f v - f i‖^2) (fun _ _ => sq_nonneg _) (X.memN.mpr e)
  simpa using X.chain hL x y

lemma compact_fam : IsCompact X.fam := by
  let d (i j : V) := (X.G.dist i X.o : ℝ) * X.G.dist j X.o
  have hp : IsCompact {k : K V | ∀ i j, k i j ∈ Set.Icc (-d i j) (d i j)} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_Icc
  apply hp.of_isClosed_subset X.closed_fam
  intro k hk
  obtain ⟨E,N,I,f,rfl,_⟩ := Good.rep hk.1
  intro i j
  have he (i : V) : ‖f i‖ ≤ X.G.dist i X.o := by
    simpa [X.centered hk] using X.lip hk i X.o
  exact abs_le.mp ((abs_real_inner_le_norm (f i) (f j)).trans
    (mul_le_mul (he i) (he j) (norm_nonneg _) (by positivity)))

lemma compact_fam0 : IsCompact X.fam0 :=
  X.compact_fam.inter_right (isClosed_eq X.defect_cont continuous_const)

end Net
end Cubic
end

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph RealInnerProductSpace Filter
open scoped InnerProductSpace Topology
variable {V : Type} (X : Net V)

abbrev Vec (V : Type) := ↥(lp (fun _ : V => ℝ) 2)
def seed (r : ℕ) (x : V) : Vec V := ∑ i ∈ X.B x r, lp.single 2 i (1:ℝ)

lemma seed_dot (r : ℕ) (x y : V) :
    ⟪X.seed r x, X.seed r y⟫_ℝ = ↑(X.B x r ∩ X.B y r).card := by
  have h (i : V) : ⟪lp.single (E:=fun _ : V => ℝ) 2 i 1, X.seed r y⟫_ℝ =
      if i ∈ X.B y r then (1:ℝ) else 0 := by
    rw [seed, inner_sum]
    simp [lp.inner_single_left,lp.single_apply,Pi.single_apply]
  rw [seed, sum_inner]
  simp_rw [h]
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul,mul_one]

lemma seed_inv (r : ℕ) : X.invG (X.seed r) := by
  intro g x y
  rw [X.seed_dot, X.seed_dot]
  symm
  congr 1
  apply card_equiv g.toEquiv
  intro z
  simp only [mem_inter, X.memB]
  change _ ↔ X.G.dist (g x) (g z) ≤ r ∧ X.G.dist (g y) (g z) ≤ r
  rw [X.dist_map,X.dist_map]

lemma seed_short (r : ℕ) : X.short (X.seed r) (2*r) := by
  intro x y h
  rw [X.seed_dot]
  have he : X.B x r ∩ X.B y r = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    simp only [mem_inter,X.memB] at hz
    have ht := X.conn.dist_triangle (u:=x) (v:=z) (w:=y)
    rw [X.G.dist_comm (u:=z) (v:=y)] at ht
    omega
  simp [he]

lemma seed_good (hw : ¬ X.Lower 3) {a : ℝ} (ha : 0 < a) :
    ∃ r : ℕ, X.en (X.seed r) X.o < a * ‖X.seed r X.o‖^2 := by
  have hd := X.dp
  obtain ⟨n,hn⟩ := X.fol hw (show 1 < 1 + a/(4*X.d) by
    exact lt_add_of_pos_right _ (by positivity)) 1
  have hp := X.vp n
  have hv := X.monoV (Nat.le_succ n)
  have he (x : V) : ‖X.seed (n+1) x‖^2 = X.vol (n+1) := by
    rw [← real_inner_self_eq_norm_sq, X.seed_dot, inter_self, X.cardB]
  refine ⟨n+1,?_⟩
  rw [he]
  have hi (y : V) (hy : y ∈ X.N X.o) :
      ‖X.seed (n+1) X.o - X.seed (n+1) y‖^2 ≤ 2*(X.vol (n+1)-X.vol n) := by
    rw [norm_sub_sq_real,he,he,X.seed_dot]
    have hk : X.B X.o n ⊆ X.B X.o (n+1) ∩ X.B y (n+1) := by
      apply subset_inter (X.monoB _ (Nat.le_succ n))
      exact X.subB (by rw [dist_eq_one_iff_adj.mpr (X.memN.mp hy).symm]; omega)
    have hb := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hk)
    rw [X.cardB] at hb
    linarith
  refine (sum_le_sum hi).trans_lt ?_
  rw [sum_const,nsmul_eq_mul,X.deg]
  field_simp at hn
  nlinarith

lemma late (b c q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (a : ℝ) (ha : 0 < a) :
    ∃ n : ℕ, (b+2*(n:ℝ)+1)^2 * (q^n*c) < a := by
  have h (m : ℕ) := tendsto_pow_const_mul_const_pow_of_lt_one m hq hq'
  have t : Tendsto (fun n : ℕ => (b+2*(n:ℝ)+1)^2 * (q^n*c)) atTop (𝓝 0) := by
    have h0 := (((h 2).mul_const (4*c)).add ((h 1).mul_const (4*(b+1)*c))).add
      ((h 0).mul_const ((b+1)^2*c))
    simp only [zero_mul,zero_add] at h0
    exact h0.congr (fun n => by ring)
  exact (t.eventually (gt_mem_nhds ha)).exists

lemma approx [Infinite V] (hw : ¬ X.Lower 3) {a : ℝ} (ha : 0 < a) :
    ∃ f : V → Vec V, X.invG f ∧ 0 < X.en f X.o ∧ ‖X.lap f X.o‖^2 ≤ a * X.en f X.o := by
  by_contra! bad
  have hd := X.dp
  let t := (2*X.d)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have he : 2*X.d*t = 1 := mul_inv_cancel₀ (by positivity)
  let q := max (1-2*t*a) 0
  have hq : 0 ≤ q := le_max_right _ _
  have hq' : q < 1 := max_lt (by nlinarith) zero_lt_one
  obtain ⟨r,hr⟩ := X.seed_good hw ha
  let b := a * ‖X.seed r X.o‖^2 - X.en (X.seed r) X.o
  have hb : 0 < b := sub_pos.mpr hr
  have nn (f : V → Vec V) : 0 ≤ X.en f X.o := sum_nonneg fun _ _ => sq_nonneg _
  have lo (f : V → Vec V) (s : ℕ) (hi : X.invG f) (hs : X.short f s)
      (hm : b ≤ a * ‖f X.o‖^2 - X.en f X.o) :
      b ≤ a * ((s:ℝ)+1)^2 * X.en f X.o := by
    obtain ⟨y,hy⟩ := X.far X.o (s+1)
    have hu := hi.lip X.o y
    rw [norm_sub_sq_real, hs X.o y (by omega), hy, Nat.cast_add,Nat.cast_one] at hu
    nlinarith only [hm, nn f, mul_le_mul_of_nonneg_left hu ha.le,
      mul_nonneg ha.le (sq_nonneg ‖f y‖)]
  have iter (n : ℕ) : ∃ f : V → Vec V, X.invG f ∧ X.short f (2*r+2*n) ∧
      b ≤ a * ‖f X.o‖^2 - X.en f X.o ∧ X.en f X.o ≤ q^n * X.en (X.seed r) X.o := by
    induction n with
    | zero => exact ⟨X.seed r,X.seed_inv _,by simpa using X.seed_short r,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨f, hi, hs, hm, hu⟩ := ih
      have hp : 0 < X.en f X.o := by
        by_contra! hn
        exact hb.not_ge ((lo _ _ hi hs hm).trans (mul_nonpos_of_nonneg_of_nonpos
          (by positivity) hn))
      have hbad := bad f hi hp
      have hdec := hi.decrease hw t he
      refine ⟨X.sm t f, hi.smooth _, by convert hs.sm t using 1; omega, ?_, ?_⟩
      · linarith only [hm,hdec,mul_le_mul_of_nonneg_left (hi.mass t) ha.le,
          mul_lt_mul_of_pos_left hbad ht, mul_pos (mul_pos ht ha) hp]
      · rw [pow_succ', mul_assoc]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hq)
        have hq1 : 1-2*t*a ≤ q := le_max_left _ _
        linarith only [hdec,mul_lt_mul_of_pos_left hbad ht, mul_le_mul_of_nonneg_right hq1 hp.le]
  obtain ⟨n,hn⟩ := late (2*r) (X.en (X.seed r) X.o) q hq hq' (b/a) (by positivity)
  obtain ⟨f,hi,hs,hm,hu⟩ := iter n
  have hl := lo _ _ hi hs hm
  push_cast at hl
  rw [lt_div_iff₀ ha] at hn
  linarith only [hl,hn,mul_le_mul_of_nonneg_left hu
    (show 0 ≤ a * (2*(r:ℝ)+2*n+1)^2 by positivity)]

end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph RealInnerProductSpace
open scoped InnerProductSpace
variable {V : Type} (X : Net V)
lemma near [Infinite V] (hw : ¬ X.Lower 3) {a : ℝ} (ha : 0 < a) :
    ∃ k ∈ X.fam, X.defect k ≤ a := by
  obtain ⟨f,hi,hp,hl⟩ := X.approx hw ha
  let t := (Real.sqrt (X.en f X.o))⁻¹
  have ht : t^2 = (X.en f X.o)⁻¹ := by unfold t; rw [inv_pow,Real.sq_sqrt hp.le]
  let g (i : V) := t • (f i - f X.o)
  have hg : g X.o = 0 := by simp [g]
  have he (i j : V) : g i - g j = t • (f i - f j) := by
    simp [g, ← smul_sub]
  refine ⟨Gram g,⟨gram_good g,by simp [Gram,hg],?_,?_⟩,?_⟩
  · intro φ x y z w
    simp only [gram4,he,real_inner_smul_left,real_inner_smul_right,
      inner_sub_left,inner_sub_right,hi _ _ _]
  · rw [X.weight_gram g hg]
    unfold en
    simp only [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs, ← mul_sum,ht]
    exact inv_mul_cancel₀ hp.ne'
  · rw [X.defect_gram g hg]
    have heq : X.lap g X.o = t • X.lap f X.o := by simp only [lap,he,smul_sum]
    rw [heq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs, ht, inv_mul_le_iff₀ hp, mul_comm]
    exact hl

lemma extreme [Infinite V] (hw : ¬ X.Lower 3) : (X.fam0.extremePoints ℝ).Nonempty := by
  obtain ⟨k,hk,_⟩ := X.near hw zero_lt_one
  obtain ⟨b,hb,hmin⟩ := X.compact_fam.exists_isMinOn ⟨k,hk⟩ X.defect_cont.continuousOn
  apply X.compact_fam0.extremePoints_nonempty
  refine ⟨b,hb,le_antisymm ?_ ?_⟩
  · by_contra! ht
    obtain ⟨l,hl,hlt⟩ := X.near hw (half_pos ht)
    linarith [show X.defect b ≤ X.defect l from hmin hl]
  · obtain ⟨E,N,I,f,rfl,_⟩ := Good.rep hb.1
    rw [X.defect_gram f (X.centered hb)]
    positivity

end Cubic.Net
end

noncomputable section
namespace Cubic
open Classical Finset
variable {V : Type}
lemma form_mix (k l : K V) (a b : ℝ) (x : W V) :
    form (a • k + b • l) x x = a * form k x x + b * form l x x := by
  simp only [form_eq, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

namespace Net
variable (X : Net V)

lemma mix {k l : K V} (hk : k ∈ X.fam0) (hl : Good l)
    (hc : l X.o X.o = 0) (hi : X.inv4 l) (hd : X.defect l = 0)
    (a b : ℝ) (hw : a + b * X.weight l = 1)
    (hp : ∀ x, 0 ≤ a * form k x x + b * form l x x) :
    a • k + b • l ∈ X.fam0 := by
  obtain ⟨⟨g,h0,hv,hm⟩,he⟩ := hk
  refine ⟨⟨⟨?_,fun x => by rw [form_mix]; exact hp x⟩,?_,?_,?_⟩,?_⟩
  · intro i j
    simp only [Pi.add_apply, Pi.smul_apply, g.symm i j, hl.symm i j]
  · simp [h0,hc]
  · intro φ x y z w
    have hu (x y z w : V) : four (a • k + b • l) x y z w =
        a * four k x y z w + b * four l x y z w := by
      simp [four]; ring
    rw [hu,hu,hv,hi]
  · have hu : X.weight (a • k + b • l) = a * X.weight k + b * X.weight l := by
      simp [weight,sum_add_distrib,mul_sum]
    rw [hu,hm,mul_one,hw]
  · have hu : X.defect (a • k + b • l) = a * X.defect k + b * X.defect l := by
      simp [defect,sum_add_distrib,mul_sum]
    rw [hu,he,hd]; ring

lemma ray {k l : K V} (hk : k ∈ X.fam0.extremePoints ℝ) (hl : Good l)
    (hc : l X.o X.o = 0) (hi : X.inv4 l) (hd : X.defect l = 0)
    (hw : 0 ≤ X.weight l) (hw' : X.weight l ≤ 1)
    (hp : ∀ x, form l x x ≤ form k x x) : l = X.weight l • k := by
  have hs := hk.1.1.1.pos
  have h1 := X.mix hk.1 hl hc hi hd (1-X.weight l) 1 (by ring)
    (fun x => add_nonneg (mul_nonneg (by linarith) (hs x)) (by simpa using hl.pos x))
  have h2 := X.mix hk.1 hl hc hi hd (1+X.weight l) (-1) (by ring)
    (fun x => by linarith only [hp x,mul_nonneg hw (hs x)])
  have he := hk.2 h1 h2 (by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext i j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)
  funext i j
  have he' := congrFun (congrFun he i) j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he' ⊢
  linarith

end Net
end Cubic
end

noncomputable section
namespace Cubic
open Classical Finset RealInnerProductSpace
open scoped InnerProductSpace
variable {V : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma form_sum {ι : Type} (s : Finset ι) (g : ι → K V) (a : W V) :
    form (∑ i ∈ s, g i) a a = ∑ i ∈ s, form (g i) a a := by
  simp only [form_eq,Finset.sum_apply,mul_sum]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => sum_comm

def look (f : V → E) (e : E) : K V := fun i j => ⟪f i,e⟫_ℝ * ⟪f j,e⟫_ℝ

lemma look_form (f : V → E) (e : E) (a : W V) :
    form (look f e) a a = ⟪lin f a,e⟫_ℝ^2 := by
  simp only [form_eq,lin,Finsupp.lift_apply,Finsupp.sum,sum_inner,real_inner_smul_left,
    sq,sum_mul_sum,look]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

namespace Net
variable (X : Net V) (f : V → E)
def lens (x : V) : K V := ∑ y ∈ X.N x, look f (f x - f y)
lemma lens_apply (x i j : V) : X.lens f x i j =
    ∑ y ∈ X.N x, ⟪f i,f x-f y⟫_ℝ * ⟪f j,f x-f y⟫_ℝ := by
  simp [lens,Finset.sum_apply,look]

def dir (x : V) (e : E) := ∑ y ∈ X.N x, ⟪e,f x-f y⟫_ℝ^2

lemma dir_nn (x : V) (e : E) : 0 ≤ X.dir f x e := sum_nonneg fun _ _ => sq_nonneg _

lemma dir_bound (h : Gram f ∈ X.fam) (x : V) (e : E) :
    X.dir f x e ≤ ‖e‖^2 := by
  calc
    _ ≤ ∑ y ∈ X.N x, ‖e‖^2 * ‖f x - f y‖^2 := by
      apply sum_le_sum
      intro y _
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = _ := by rw [← mul_sum]; exact (congrArg (‖e‖^2 * ·) (X.unit_energy h x)).trans (mul_one _)

lemma lens_form (x : V) (a : W V) : form (X.lens f x) a a = X.dir f x (lin f a) := by
  simp only [lens,form_sum,look_form,dir]
lemma lens_good (x : V) : Good (X.lens f x) := by
  refine ⟨fun i j => ?_,fun a => by rw [X.lens_form]; exact X.dir_nn _ _ _⟩
  rw [X.lens_apply,X.lens_apply]; exact sum_congr rfl fun _ _ => mul_comm _ _

lemma lens_def (h : Gram f ∈ X.fam0) (x : V) :
    X.defect (X.lens f x) = 0 := by
  have hl : ∑ y ∈ X.N X.o, f y = 0 := by
    simpa [X.lap_zero f (X.centered h.1)] using X.harmonic h X.o
  unfold defect
  simp_rw [X.lens_apply]
  apply sum_eq_zero
  intro i _
  rw [sum_comm]
  simp [← mul_sum, ← sum_inner, hl]

lemma lens_wt (x : V) : X.weight (X.lens f x) =
    ∑ i ∈ X.N X.o, X.dir f x (f i) := by
  simp only [weight,X.lens_apply,dir,sq]

lemma lens_le (h : Gram f ∈ X.fam) (x : V) : X.weight (X.lens f x) ≤ 1 := by
  rw [X.lens_wt]
  refine (sum_le_sum fun i _ => X.dir_bound f h x (f i)).trans_eq ?_
  simpa [Gram,weight,real_inner_self_eq_norm_sq] using h.2.2.2

lemma lens_zero (h : Gram f ∈ X.fam) (x : V) : X.lens f x X.o X.o = 0 := by
  simp [X.lens_apply,X.centered h]

lemma lens_cov (h : Gram f ∈ X.fam) (g : X.G ≃g X.G) (x i j z w : V) :
    four (X.lens f (g x)) (g i) (g j) (g z) (g w) =
      four (X.lens f x) i j z w := by
  have he (x i j z w : V) : four (X.lens f x) i j z w =
      ∑ y ∈ X.N x, four (Gram f) i j x y * four (Gram f) z w x y := by
    simp only [four,X.lens_apply,← sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    simp only [Gram,inner_sub_right]; ring
  rw [he,he,X.sumN]
  exact sum_congr rfl fun y _ => by rw [h.2.2.1,h.2.2.1]

lemma lens_trace (h : Gram f ∈ X.fam) (x : V) {m : ℕ} (a : Fin m → W V)
    (ha : Orthonormal ℝ (fun i => lin f (a i))) :
    ∑ i, form (X.lens f x) (a i) (a i) ≤ 1 := by
  simp_rw [X.lens_form,dir]
  rw [sum_comm, ← X.unit_energy h x]
  apply sum_le_sum
  intro y _
  simpa only [Real.norm_eq_abs,sq_abs] using
    ha.sum_inner_products_le (s:=univ) (f x - f y)

end Net
end Cubic
end

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph RealInnerProductSpace
open scoped InnerProductSpace
variable {V : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (X : Net V)

lemma ibp {f : V → E} (hf : ∀ x, X.lap f x = 0) (S : Finset V) (g : V → E)
    (h : ∀ x ∈ S, ∀ y ∈ X.N x, y ∉ S → g x = 0) :
    ∑ x ∈ S, ∑ y ∈ X.N x, (if y ∈ S then ⟪g x - g y, f x - f y⟫_ℝ else 0) = 0 := by
  let q (x y : V) := ⟪g x,f x - f y⟫_ℝ
  have he : (∑ x ∈ S, ∑ y ∈ X.N x, if y ∈ S then q x y else 0) = 0 := by
    apply sum_eq_zero
    intro x hx
    have ho : ∑ y ∈ X.N x, q x y = 0 := by
      unfold q; rw [← inner_sum,show ∑ y ∈ X.N x, (f x - f y) = 0 from hf x,inner_zero_right]
    refine Eq.trans (sum_congr rfl ?_) ho
    intro y hy
    split
    · rfl
    · rename_i hh; simp [q,h x hx y hy hh]
  have hr := (X.swap S q).symm.trans he
  refine Eq.trans ?_ ((congrArg₂ (· + ·) he hr).trans (zero_add _))
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  split
  · simp [q,inner_sub_left,inner_sub_right]; ring
  · simp

lemma edge_id (x y : E) (u v : ℝ) :
    ‖u • x - v • y‖^2 =
      ⟪u^2 • x - v^2 • y,x-y⟫_ℝ + (u-v)^2 * ⟪x,y⟫_ℝ := by
  rw [norm_sub_sq_real]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_self_eq_norm_sq]
  rw [real_inner_comm x y]
  ring

lemma cacc {f : V → E} (hf : ∀ x, X.lap f x = 0) (r : ℕ) (hr : 0 < r)
    (M : ℝ) (hm : ∀ x ∈ X.B X.o (3*r), ‖f x‖ ≤ M) :
    (r:ℝ)^2 * (∑ x ∈ X.B X.o r, X.en f x) ≤ X.vol (3*r) * X.d * M^2 := by
  let S := X.B X.o (3*r)
  let u (x : V) : ℕ := min r (3*r - X.G.dist X.o x)
  let g (x : V) := (u x:ℝ)^2 • f x
  let q (x y : V) := if y ∈ S then ⟪g x - g y, f x - f y⟫_ℝ else 0
  let w (x y : V) := if x ∈ X.B X.o r then (r:ℝ)^2 * ‖f x - f y‖^2 else 0
  have dist (x y : V) (hy : y ∈ X.N x) :
      X.G.dist X.o y ≤ X.G.dist X.o x + 1 := by
    simpa [dist_eq_one_iff_adj.mpr (X.memN.mp hy)] using
      (X.conn.dist_triangle (u:=X.o) (v:=x) (w:=y))
  have hn (x y : V) (hy : y ∈ X.N x) (he : y ∉ S) : u x = 0 ∧ x ∉ X.B X.o r := by
    have hd := dist x y hy
    simp only [S,X.memB] at he
    unfold u; rw [X.memB]; omega
  have hq : (∑ x ∈ S, ∑ y ∈ X.N x, q x y) = 0 := by
    exact X.ibp hf S g (fun x _ y hy he => by simp [g,(hn x y hy he).1])
  have hle (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ X.N x) :
      w x y ≤ q x y + M^2 := by
    by_cases he : y ∈ S
    · have hd := dist x y hy
      have hd' := dist y x (X.memN.mpr (X.memN.mp hy).symm)
      have hu : |(u x:ℝ) - u y| ≤ 1 := by
        rw [abs_sub_le_iff, sub_le_iff_le_add,sub_le_iff_le_add]
        exact_mod_cast (show u x ≤ 1 + u y ∧ u y ≤ 1 + u x by unfold u; omega)
      have hxy : ⟪f x, f y⟫_ℝ ≤ M^2 :=
        (real_inner_le_norm _ _).trans (by rw [sq]; exact mul_le_mul (hm x hx) (hm y he) (norm_nonneg _) ((norm_nonneg _).trans (hm x hx)))
      have hi : ((u x:ℝ)-u y)^2 * ⟪f x, f y⟫_ℝ ≤ M^2 :=
        (mul_le_mul_of_nonneg_left hxy (sq_nonneg _)).trans
          (mul_le_of_le_one_left (sq_nonneg _) (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hu))
      have hww : w x y ≤ ‖(u x:ℝ) • f x - (u y:ℝ) • f y‖^2 := by
        unfold w
        split
        · rename_i ht; rw [X.memB] at ht
          rw [show u x = r by unfold u;omega, show u y = r by unfold u;omega,
            ← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
        · exact sq_nonneg _
      rw [edge_id] at hww
      rw [show q x y = _ from if_pos he]
      exact hww.trans (add_le_add_right hi _)
    · simp only [w,q,if_neg he,if_neg (hn x y hy he).2,zero_add]; exact sq_nonneg _
  have hu := sum_le_sum fun x hx => sum_le_sum fun y hy => hle x hx y hy
  simp only [sum_add_distrib,hq,zero_add,sum_const,nsmul_eq_mul,X.deg] at hu
  have hl : (r:ℝ)^2 * (∑ x ∈ X.B X.o r, X.en f x) =
      ∑ x ∈ S, ∑ y ∈ X.N x, w x y := by
    rw [mul_sum]
    refine (sum_congr rfl ?_).trans (sum_subset (X.monoB _ (by omega : r ≤ 3*r)) ?_)
    · intro x hx; simp only [w,if_pos hx,en,mul_sum]
    · intro x _ hx; simp only [w,if_neg hx,sum_const_zero]
  rw [hl, mul_assoc (X.vol _)]
  exact hu

end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph RealInnerProductSpace
open scoped InnerProductSpace
variable {V : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (X : Net V)

lemma mesh {r R : ℕ} (hr : r ≤ R) :
    ∃ s : Finset V, (s.card:ℝ) * X.vol r ≤ X.vol (10*R) ∧
      ∀ y ∈ X.B X.o (3*R), ∃ x ∈ s, X.G.dist y x ≤ 2*r := by
  let S := X.B X.o (3*R)
  let good (s : Finset V) := ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2*r < X.G.dist x y
  obtain ⟨s,hs,hmax⟩ := (S.powerset.filter good).exists_max_image Finset.card
    ⟨∅,by simp [good]⟩
  rw [mem_filter,mem_powerset] at hs
  refine ⟨s,?_,?_⟩
  · have hd : Set.PairwiseDisjoint (s : Set V) (fun x => X.B x r) := by
      intro x hx y hy hxy
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      have ht := X.conn.dist_triangle (u:=x) (v:=z) (w:=y)
      rw [X.G.dist_comm (u:=z) (v:=y)] at ht
      have := hs.2 x hx y hy hxy
      simp only [X.memB] at hz hz'
      omega
    have hsub : s.biUnion (fun x => X.B x r) ⊆ X.B X.o (10*R) := by
      intro z hz
      obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
      have h := X.memB.mp (hs.1 hx)
      exact X.subB (by omega) hz
    have h := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)
    rwa [card_biUnion hd,Nat.cast_sum, sum_congr rfl (fun x _ => X.cardB x r),
      sum_const,nsmul_eq_mul,X.cardB] at h
  · intro y hy
    by_contra! hh
    have hy' : y ∉ s := fun h => by simpa using hh y h
    have hi : good (insert y s) := by
      intro a haa b hbb hab
      rcases mem_insert.mp haa with rfl|ha <;> rcases mem_insert.mp hbb with rfl|hb
      · exact False.elim (hab rfl)
      · exact hh _ hb
      · rw [X.G.dist_comm]; exact hh _ ha
      · exact hs.2 _ ha _ hb hab
    have hm := hmax (insert y s) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hy hs.1),hi⟩)
    rw [card_insert_of_notMem hy'] at hm
    omega

lemma proj_sum (U : Submodule ℝ E) [FiniteDimensional ℝ U] (v : E) :
    ‖v‖^2 = ‖Uᗮ.starProjection v‖^2 +
      ∑ i, ⟪(stdOrthonormalBasis ℝ U i : E),v⟫_ℝ^2 := by
  have he := (stdOrthonormalBasis ℝ U).sum_inner_mul_inner (U.orthogonalProjectionOnto v)
    (U.orthogonalProjectionOnto v)
  rw [real_inner_self_eq_norm_sq] at he
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,real_inner_comm _ v] at he
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection v U, add_comm]
  exact congrArg (_ + ·) (by simpa only [sq,Submodule.starProjection_apply,Submodule.coe_norm] using he.symm)

lemma project (f : V → E) (h : Gram f ∈ X.fam0) {r R : ℕ} (hr : r ≤ R) (hR : 0 < R) :
    ∃ U : Submodule ℝ E, ∃ _ : FiniteDimensional ℝ U,
      (Module.finrank ℝ U:ℝ) * X.vol r ≤ X.vol (10*R) ∧
      (R:ℝ)^2 * (∑ x ∈ X.B X.o R, X.en (fun i => Uᗮ.starProjection (f i)) x)
        ≤ X.vol (3*R) * X.d * (2*(r:ℝ))^2 := by
  obtain ⟨s,hs,hcov⟩ := X.mesh hr
  let U := Submodule.span ℝ (↑(s.image f) : Set E)
  have hu : Module.finrank ℝ U ≤ s.card :=
    (finrank_span_finset_le_card (R:=ℝ) (s.image f)).trans card_image_le
  let : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (finite_toSet _)
  refine ⟨U,inferInstance,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (X.vp r).le).trans hs,
    X.cacc ?_ _ hR _ ?_⟩
  · intro x
    simp only [lap,← map_sub,← map_sum,show ∑ y ∈ X.N x, (f x - f y) = 0 from
      X.harmonic h x,map_zero]
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hcov y hy
    have hu : f x ∈ U := Submodule.subset_span (mem_image_of_mem f hx)
    have hz : Uᗮ.starProjection (f x) = 0 := by
      simp [Submodule.starProjection_eq_self_iff.mpr hu]
    have he := Uᗮ.norm_starProjection_apply_le (f y - f x)
    rw [map_sub,hz, sub_zero] at he
    exact he.trans ((X.lip h.1 y x).trans (by exact_mod_cast hxy))

end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset RealInnerProductSpace
open scoped InnerProductSpace
variable {V : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (X : Net V)

lemma capture (f : V → E) (h : Gram f ∈ X.fam0) {k r : ℕ} (hk : 0 < k)
    (hbig : 8 * 20^3 * X.d ≤ (k:ℝ)^2) (hr : 0 < r)
    (h1 : X.vol (10*(k*r)) ≤ 20^3 * X.vol (k*r))
    (h2 : X.vol (10*(k*r)) ≤ (20*(k:ℝ))^3 * X.vol r) :
    ∃ e : E, ‖e‖ = 1 ∧ (1/(4*(20*(k:ℝ))^3)) * X.vol (k*r) ≤
      ∑ x ∈ X.B X.o (k*r), X.dir f x e := by
  let R := k*r
  let M := (20*(k:ℝ))^3
  obtain ⟨U,hU,hu,hp⟩ := X.project f h (Nat.le_mul_of_pos_left r hk) (Nat.mul_pos hk hr)
  let m := Module.finrank ℝ U
  have hm : (m:ℝ) ≤ M := le_of_mul_le_mul_right (hu.trans h2) (X.vp r)
  let e (i : Fin m) : E := stdOrthonormalBasis ℝ U i
  let g (x : V) := Uᗮ.starProjection (f x)
  have hl (x : V) : X.en g x + ∑ i, X.dir f x (e i) = 1 := by
    rw [← X.unit_energy h.1 x]
    unfold dir en g
    rw [sum_comm (s:=univ), ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by rw [← map_sub]; exact (proj_sum U (f x - f y)).symm
  have hd := X.dp
  have hv := X.vp R
  have hh : 2 * (∑ x ∈ X.B X.o R, X.en g x) ≤ X.vol R := by
    have hs : X.vol (3*R) ≤ 20^3 * X.vol R := (X.monoV (by omega : 3*R ≤ 10*R)).trans h1
    have he : 8 * X.vol (3*R) * X.d ≤ (k:ℝ)^2 * X.vol R := by
      linarith only [mul_le_mul_of_nonneg_right hs hd.le,mul_le_mul_of_nonneg_right hbig hv.le]
    apply le_of_mul_le_mul_left _ (show 0 < (R:ℝ)^2 by unfold R; positivity)
    change (R:ℝ)^2 * (∑ x ∈ X.B X.o R, X.en g x) ≤ X.vol (3*R) * X.d * (2*(r:ℝ))^2 at hp
    have he' : (R:ℝ)^2 = (k:ℝ)^2*r^2 := by simp [R,mul_pow]
    rw [he'] at hp ⊢
    linarith only [hp,mul_le_mul_of_nonneg_right he (sq_nonneg (r:ℝ))]
  by_contra! hn
  have he (i : Fin m) : ‖e i‖ = 1 := (stdOrthonormalBasis ℝ U).orthonormal.1 i
  have hl' := sum_congr (s₁:=X.B X.o R) rfl (fun x _ => hl x)
  rw [sum_add_distrib,sum_comm (t:=univ),sum_const,nsmul_eq_mul,mul_one,X.cardB] at hl'
  have hb := sum_le_sum (s:=univ) (fun i _ => (hn (e i) (he i)).le)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  have hm' : 0 < M := by unfold M; positivity
  have hc : (m:ℝ) * (1/(4*M) * X.vol R) ≤ X.vol R/4 := by
    field_simp
    nlinarith
  linarith only [hl',hh,hb,hc,hv]

lemma focus_aux {ι : Type} (s : Finset ι) (v : ι → E) (e : E) (he : ‖e‖ = 1)
    {b : ℝ} (hb : 0 < b) (hs : b ≤ ∑ i ∈ s, ⟪e,v i⟫_ℝ^2) :
    b^2 ≤ ∑ i ∈ s, ∑ j ∈ s, ⟪v i,v j⟫_ℝ^2 := by
  let u := ∑ i ∈ s, ⟪e,v i⟫_ℝ • v i
  let A := ∑ i ∈ s, ⟪e,v i⟫_ℝ^2
  have hp : 0 < A := hb.trans_le hs
  have hu : A ≤ ‖u‖ := by
    have heq : A = ⟪e,u⟫_ℝ := by simp [A,u,inner_sum,real_inner_smul_right,sq]
    rw [heq]
    simpa only [he,one_mul] using real_inner_le_norm e u
  have hi (i : ι) : ⟪v i,u⟫_ℝ^2 ≤ A * ∑ j ∈ s, ⟪v i,v j⟫_ℝ^2 := by
    unfold u; rw [inner_sum]; simp_rw [real_inner_smul_right]
    exact sum_mul_sq_le_sq_mul_sq s (fun j => ⟪e,v j⟫_ℝ) (fun j => ⟪v i,v j⟫_ℝ)
  have hq : ‖u‖^2 = ∑ i ∈ s, ⟪e,v i⟫_ℝ * ⟪v i,u⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; unfold u
    simp only [sum_inner,real_inner_smul_left]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  calc
    _ ≤ A^2 * A^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hs _) (sq_nonneg _)
    _ ≤ (‖u‖^2)^2 := by rw [← sq]; exact pow_le_pow_left₀ (sq_nonneg _)
                              (pow_le_pow_left₀ hp.le hu _) _
    _ ≤ A * ∑ i ∈ s, ⟪v i,u⟫_ℝ^2 := by
      rw [hq]
      exact sum_mul_sq_le_sq_mul_sq s (fun i => ⟪e,v i⟫_ℝ) (fun i => ⟪v i,u⟫_ℝ)
    _ ≤ _ := by
      rw [sq A,mul_assoc, mul_sum s (fun i => ∑ j ∈ s, ⟪v i,v j⟫_ℝ^2) A]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hi i) hp.le

end Cubic.Net
end

noncomputable section
namespace Cubic
open Classical Finset RealInnerProductSpace Filter
open scoped InnerProductSpace Topology
variable {V : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Net
variable (X : Net V) (f : V → E)

def avg (n : ℕ) (i j : V) := (∑ x ∈ X.B X.o n, X.lens f x i j) / X.vol n

lemma avg_form (n : ℕ) (a : W V) : form (X.avg f n) a a =
    (∑ x ∈ X.B X.o n, form (X.lens f x) a a) / X.vol n := by
  rw [← form_sum]
  simp only [form_eq,avg,Finset.sum_apply,sum_div,mul_div_assoc]

lemma avg_good (n : ℕ) : Good (X.avg f n) := by
  refine ⟨fun i j => ?_,fun a => ?_⟩
  · simp only [avg,fun x => (X.lens_good f x).symm i j]
  · rw [X.avg_form]
    exact div_nonneg (sum_nonneg fun x _ => (X.lens_good f x).pos a) (X.vp n).le

lemma avg_le (h : Gram f ∈ X.fam) (n : ℕ) (a : W V) :
    form (X.avg f n) a a ≤ form (Gram f) a a := by
  rw [X.avg_form,form_gram,real_inner_self_eq_norm_sq,div_le_iff₀ (X.vp _)]
  simp_rw [X.lens_form]
  refine (sum_le_sum (fun x _ => X.dir_bound f h x (lin f a))).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]; rfl

lemma avg_wt (n : ℕ) : X.weight (X.avg f n) =
    (∑ x ∈ X.B X.o n, X.weight (X.lens f x)) / X.vol n := by
  simp only [weight,avg, ← sum_div]
  rw [sum_comm]

lemma avg_def (h : Gram f ∈ X.fam0) (n : ℕ) : X.defect (X.avg f n) = 0 := by
  calc
    _ = (∑ x ∈ X.B X.o n, X.defect (X.lens f x)) / X.vol n := by
      simp only [defect,avg, ← sum_div]
      rw [sum_comm (s:=X.B X.o n)]
      congr 1
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp [X.lens_def f h]

lemma avg_trace (h : Gram f ∈ X.fam) (n : ℕ) {m : ℕ} (a : Fin m → W V)
    (ha : Orthonormal ℝ (fun i => lin f (a i))) :
    ∑ i, form (X.avg f n) (a i) (a i) ≤ 1 := by
  simp_rw [X.avg_form, ← sum_div]
  rw [sum_comm,div_le_iff₀ (X.vp _),one_mul]
  exact (sum_le_sum (fun x _ => X.lens_trace f h x a ha)).trans_eq (by simp [vol])

lemma lens_abs (h : Gram f ∈ X.fam) (x i j : V) : |X.lens f x i j| ≤ ‖f i‖ * ‖f j‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,X.lens_apply,mul_pow]
  refine (sum_mul_sq_le_sq_mul_sq _ (fun y => ⟪f i,f x-f y⟫_ℝ)
    (fun y => ⟪f j,f x-f y⟫_ℝ)).trans ?_
  exact mul_le_mul (X.dir_bound f h x _) (X.dir_bound f h x _) (X.dir_nn _ _ _) (sq_nonneg _)

lemma avg_abs (h : Gram f ∈ X.fam) (n : ℕ) (i j : V) :
    |X.avg f n i j| ≤ ‖f i‖ * ‖f j‖ := by
  rw [avg,abs_div,abs_of_pos (X.vp _),div_le_iff₀ (X.vp _)]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun x _ => X.lens_abs f h x i j)).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_comm]; rfl))

lemma avg_lim (h : Gram f ∈ X.fam) (r : ℕ → ℕ) :
    ∃ (k : K V) (l : Filter ℕ), NeBot l ∧ l ≤ atTop ∧
      Tendsto (fun n => X.avg f (r n)) l (𝓝 k) := by
  let a (i j : V) := ‖f i‖ * ‖f j‖
  let S := {k : K V | ∀ i j, k i j ∈ Set.Icc (-a i j) (a i j)}
  have hp : IsCompact S := isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ =>
    isCompact_Icc
  let F := Ultrafilter.of (atTop : Filter ℕ)
  let g (n : ℕ) := X.avg f (r n)
  obtain ⟨k,_,hk⟩ := hp.ultrafilter_le_nhds (F.map g) (by
    change Filter.map g (F : Filter ℕ) ≤ 𝓟 S
    rw [le_principal_iff]
    change ∀ᶠ n in (F : Filter ℕ), g n ∈ S
    exact Eventually.of_forall fun n i j =>
      abs_le.mp (X.avg_abs f h (r n) i j))
  exact ⟨k,F,inferInstance,Ultrafilter.of_le _,hk⟩

end Net
end Cubic
end

noncomputable section
namespace Cubic.Net
open Classical Finset RealInnerProductSpace Filter
open scoped InnerProductSpace Topology
variable {V : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (X : Net V) (f : V → E)

lemma avg_four (n : ℕ) (i j z w : V) :
    four (X.avg f n) i j z w =
      (∑ x ∈ X.B X.o n, four (X.lens f x) i j z w) / X.vol n := by
  simp only [four,avg,sum_sub_distrib,sub_div]

lemma excess (S T : Finset V) (h : S ⊆ T) (F : V → ℝ) (a : ℝ) (ha : ∀ x, |F x| ≤ a) :
    |(∑ x ∈ T, F x) - ∑ x ∈ S, F x| ≤ ((T.card:ℝ) - S.card) * a := by
  rw [← sum_sdiff_eq_sub h]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => ha x)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

def thin (r : ℕ → ℕ) := ∀ n : ℕ, X.vol (r n + n) ≤ (1 + 1/((n:ℝ)+1)) * X.vol (r n)

lemma shifted (r : ℕ → ℕ) (hr : X.thin r) (g : X.G ≃g X.G)
    (F : V → ℝ) (a : ℝ) (ha : ∀ x, |F x| ≤ a) (n : ℕ)
    (hn : X.G.dist X.o (g X.o) ≤ n) :
    |(∑ x ∈ X.B X.o (r n), F x) / X.vol (r n) -
      (∑ x ∈ X.B X.o (r n), F (g x)) / X.vol (r n)| ≤
      (1/((n:ℝ)+1)) * (a+a) := by
  have he : ∑ x ∈ X.B X.o (r n), F (g x) = ∑ x ∈ X.B (g X.o) (r n), F x := by
    apply sum_equiv g.toEquiv _ (fun _ _ => rfl)
    intro x
    simp only [X.memB]
    change _ ↔ X.G.dist (g X.o) (g x) ≤ _
    rw [X.dist_map]
  let T := X.B X.o (r n + n)
  have hb (y : V) (hy : X.G.dist X.o y ≤ n) : X.B y (r n) ⊆ T :=
    X.subB (by omega)
  have hh (y : V) (hy : X.G.dist X.o y ≤ n) :
      |(∑ x ∈ T, F x) - ∑ x ∈ X.B y (r n), F x| ≤
        1/((n:ℝ)+1) * X.vol (r n) * a := by
    refine (excess _ _ (hb y hy) F a ha).trans ?_
    unfold T
    rw [X.cardB, X.cardB]
    exact mul_le_mul_of_nonneg_right (by linarith only [hr n]) ((abs_nonneg _).trans (ha X.o))
  rw [he, ← sub_div, abs_div, abs_of_pos (X.vp _),div_le_iff₀ (X.vp _)]
  have h1 := hh X.o (by simp)
  rw [abs_sub_comm] at h1
  exact (abs_sub_le _ (∑ x ∈ T, F x) _).trans ((add_le_add h1 (hh _ hn)).trans_eq (by ring))

lemma limit_inv (h : Gram f ∈ X.fam) (r : ℕ → ℕ) (hr : X.thin r)
    (l : Filter ℕ) [NeBot l] (hl : l ≤ atTop) (k : K V)
    (hk : Tendsto (fun n => X.avg f (r n)) l (𝓝 k)) : X.inv4 k := by
  intro g i j z w
  let F (x : V) := four (X.lens f x) (g i) (g j) (g z) (g w)
  have hb : ∃ a, ∀ x, |F x| ≤ a := by
    refine ⟨_,fun x => (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (X.lens_abs f h x (g i) (g z))
        (X.lens_abs f h x (g i) (g w))))
      ((abs_sub _ _).trans (add_le_add (X.lens_abs f h x (g j) (g z))
        (X.lens_abs f h x (g j) (g w)))))⟩
  obtain ⟨a,ha⟩ := hb
  let D (u : K V) := |four u (g i) (g j) (g z) (g w) - four u i j z w|
  have hc : Continuous D := by unfold D four; fun_prop
  have he : ∀ᶠ n in l, D (X.avg f (r n)) ≤ (1/((n:ℝ)+1)) * (a+a) := by
    filter_upwards [(eventually_ge_atTop (X.G.dist X.o (g X.o))).filter_mono hl] with n hn
    have hu := X.shifted r hr g F a ha n hn
    unfold F at hu
    simp_rw [X.lens_cov f h] at hu
    unfold D
    rw [X.avg_four,X.avg_four]
    exact hu
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mono_left hl
  have hh := le_of_tendsto_of_tendsto ((hc.tendsto k).comp hk) (ht.mul_const (a+a)) he
  simpa [D,abs_nonpos_iff,sub_eq_zero] using hh

end Cubic.Net
end

noncomputable section
namespace Cubic
open Classical Finset RealInnerProductSpace Filter
open scoped InnerProductSpace Topology
variable {V : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma finite_of_trace {c : ℝ} (hc : 0 < c)
    (h : ∀ (m : ℕ) (v : Fin m → E), Orthonormal ℝ v → (m:ℝ)*c ≤ 1) :
    FiniteDimensional ℝ E := by
  let ι := ↥(Module.Basis.ofVectorSpaceIndex ℝ E)
  let b : Module.Basis ι ℝ E := Module.Basis.ofVectorSpace ℝ E
  cases finite_or_infinite ι with
  | inl hf => exact b.finiteDimensional_of_finite
  | inr hi =>
    obtain ⟨n,hn⟩ := exists_nat_gt (1/c)
    let g (i : Fin n) := Infinite.natEmbedding ι i.val
    let U := Submodule.span ℝ (Set.range (b ∘ g))
    have hu : Module.finrank ℝ U = n :=
      (finrank_span_eq_card (b.linearIndependent.comp g
        ((Infinite.natEmbedding ι).injective.comp Fin.val_injective))).trans (Fintype.card_fin _)
    let : FiniteDimensional ℝ U := Module.finite_of_finrank_pos (hu.symm ▸ (show 0 < n by exact_mod_cast (div_pos zero_lt_one hc).trans hn))
    let e := stdOrthonormalBasis ℝ U
    have hh := h _ (fun i => (e i : E)) e.orthonormal
    rw [hu] at hh
    exact False.elim ((div_lt_iff₀ hc |>.mp hn).not_ge hh)

namespace Net
variable (X : Net V) (f : V → E)
lemma trace_dim (h : Gram f ∈ X.fam0.extremePoints ℝ)
    (hs : Function.Surjective (lin f)) (r : ℕ → ℕ) (hr : X.thin r) {c : ℝ}
    (hc : 0 < c) (hw : ∀ n, c ≤ X.weight (X.avg f (r n))) :
    FiniteDimensional ℝ E := by
  obtain ⟨k,l,hl,hl',hk⟩ := X.avg_lim f h.1.1 r
  have hg : Good k := closed_good.mem_of_tendsto hk
    (Eventually.of_forall (fun n => X.avg_good f _))
  have hz : k X.o X.o = 0 := by
    apply tendsto_nhds_unique (((show Continuous (fun k : K V => k X.o X.o) by
      fun_prop).tendsto k).comp hk)
    simp [Function.comp_def,avg,X.lens_zero f h.1.1]
  have hd : X.defect k = 0 := by
    apply tendsto_nhds_unique ((X.defect_cont.tendsto k).comp hk)
    simp [Function.comp_def,X.avg_def f h.1]
  have hu := (X.weight_cont.tendsto k).comp hk
  have hp := hc.trans_le (ge_of_tendsto hu (Eventually.of_forall hw))
  have hw' : X.weight k ≤ 1 := by
    apply le_of_tendsto hu
    apply Eventually.of_forall
    intro n
    change X.weight (X.avg f (r n)) ≤ 1
    rw [X.avg_wt,div_le_iff₀ (X.vp _),one_mul]
    exact (sum_le_sum (fun x _ => X.lens_le f h.1.1 x)).trans_eq (by simp [vol])
  have hd' (a : W V) : form k a a ≤ form (Gram f) a a :=
    le_of_tendsto (((form_cont a a).tendsto k).comp hk)
      (Eventually.of_forall fun n => X.avg_le f h.1.1 _ a)
  have he := X.ray h hg hz (X.limit_inv f h.1.1 r hr l hl' k hk) hd hp.le hw' hd'
  apply finite_of_trace hp
  intro m v hv
  choose a ha using fun i => hs (v i)
  have hn : Orthonormal ℝ (fun i => lin f (a i)) := by simpa only [ha] using hv
  have ht : ∑ i, form k (a i) (a i) ≤ 1 := by
    have hu' : Continuous (fun k : K V => ∑ i, form k (a i) (a i)) :=
      continuous_finsetSum _ fun i _ => form_cont _ _
    exact le_of_tendsto ((hu'.tendsto k).comp hk)
      (Eventually.of_forall fun n => X.avg_trace f h.1.1 _ a hn)
  have hh (i : Fin m) : form k (a i) (a i) = X.weight k := by
    have hm := form_mix (Gram f) (Gram f) (X.weight k) 0 (a i)
    simp only [zero_smul,add_zero,form_gram,real_inner_self_eq_norm_sq,ha,
      hv.1 i,one_pow,mul_one] at hm
    exact (congrArg (fun z => form z (a i) (a i)) he).trans hm
  simpa only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using ht

end Net
end Cubic
end

noncomputable section
namespace Cubic.Net
open Classical Finset RealInnerProductSpace
open scoped InnerProductSpace
variable {V : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (X : Net V) (f : V → E)

lemma lens_nonneg (x : V) : 0 ≤ X.weight (X.lens f x) := by
  rw [X.lens_wt]
  exact sum_nonneg fun _ _ => X.dir_nn _ _ _

lemma move (h : Gram f ∈ X.fam) {R n : ℕ} (hn : 2*R ≤ n) {x : V} (hx : x ∈ X.B X.o R) :
    (∑ y ∈ X.N x, ∑ z ∈ X.B X.o R, X.dir f z (f x - f y)) ≤
      ∑ z ∈ X.B X.o n, X.weight (X.lens f z) := by
  obtain ⟨g,hg⟩ := X.tr X.o x
  subst x
  rw [sum_comm]
  have he (z : V) : X.weight (X.lens f z) =
      ∑ y ∈ X.N (g X.o), X.dir f (g z) (f (g X.o) - f y) := by
    rw [X.lens_wt,X.sumN g X.o]
    apply sum_congr rfl
    intro y _
    rw [dir,dir,X.sumN g z]
    apply sum_congr rfl
    intro w _
    rw [← gram4,h.2.2.1,gram4,X.centered h,zero_sub,inner_neg_left,neg_sq]
  have hs : X.B (g.symm X.o) R ⊆ X.B X.o n := by
    apply X.subB
    have ht := X.dist_map g X.o (g.symm X.o)
    rw [g.apply_symm_apply,X.G.dist_comm] at ht
    rw [X.memB] at hx
    omega
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := fun z => X.weight (X.lens f z))
    hs (fun z _ _ => X.lens_nonneg f z))
  apply le_of_eq
  symm
  apply sum_equiv g.toEquiv _ (fun z _ => he z)
  intro i
  simp only [X.memB]
  have ht := X.dist_map g (g.symm X.o) i
  rw [g.apply_symm_apply] at ht
  exact (congrArg (· ≤ R) ht).symm.to_iff

lemma focus (h : Gram f ∈ X.fam) {R n : ℕ} (hn : 2*R ≤ n)
    (e : E) (he : ‖e‖ = 1) {b : ℝ} (hb : 0 < b)
    (hf : b * X.vol R ≤ ∑ x ∈ X.B X.o R, X.dir f x e) :
    b^2 * X.vol R ≤ ∑ z ∈ X.B X.o n, X.weight (X.lens f z) := by
  let S := (X.B X.o R).sigma (fun x => X.N x)
  let v (i : Σ _ : V, V) := f i.1 - f i.2
  have hu := focus_aux S v e he (mul_pos hb (X.vp R)) (by
    simp only [S,v,sum_sigma]; exact hf)
  simp only [S,v,sum_sigma] at hu
  have hh := sum_le_sum (s:=X.B X.o R) (fun x hx => X.move f h hn hx)
  rw [sum_const,nsmul_eq_mul,X.cardB] at hh
  have ht := hu.trans hh
  apply le_of_mul_le_mul_left _ (X.vp R)
  linarith only [ht]

lemma good_radius (hw : ¬ X.Lower 3) (h : Gram f ∈ X.fam0)
    {k : ℕ} (hk : 0 < k) (hbig : 8 * 20^3 * X.d ≤ (k:ℝ)^2) (n : ℕ) :
    ∃ R : ℕ, X.vol (R+n) ≤ (1+1/((n:ℝ)+1))*X.vol R ∧
      (1/(4*(20*(k:ℝ))^3))^2 / 20^3 ≤ X.weight (X.avg f R) := by
  let a := 1+1/((n:ℝ)+1)
  have ha : 1 < a := by unfold a; exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((20:ℝ)^3) ha
  obtain ⟨r,hr,h1,h2⟩ := X.doubling hw k (j*n) hk
  let R := k*r
  have hR : j*n < R := hr.trans_le (Nat.le_mul_of_pos_left r hk)
  have hex : ∃ i ≤ j, X.vol (2*R+i*n+n) ≤ a*X.vol (2*R+i*n) := by
    by_contra! bad
    have hi (i : ℕ) (hi : i ≤ j) : a^i * X.vol R ≤ X.vol (2*R+i*n) := by
      induction i with
      | zero => rw [pow_zero,one_mul]; exact X.monoV (by omega)
      | succ i ih =>
        rw [pow_succ',mul_assoc,Nat.succ_mul i n,← add_assoc]
        exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)).trans (bad i (by omega)).le
    exact (mul_lt_mul_of_pos_right hj (X.vp R)).not_ge
      ((hi j le_rfl).trans ((X.monoV (by omega : 2*R+j*n ≤ 10*R)).trans h1))
  obtain ⟨i,hi,he⟩ := hex
  refine ⟨2*R+i*n,he,?_⟩
  obtain ⟨e,he,hf⟩ := X.capture f h hk hbig (by omega) h1 h2
  have hb := X.focus f h.1 (by omega : 2*R ≤ 2*R+i*n) e he (by positivity) hf
  have hin := Nat.mul_le_mul_right n hi
  have ht := (X.monoV (by omega : 2*R+i*n ≤ 10*R)).trans h1
  rw [X.avg_wt,le_div_iff₀ (X.vp _)]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (1/(4*(20*(k:ℝ))^3))^2 / 20^3)).trans ?_
  refine le_trans ?_ hb
  unfold R; exact le_of_eq (by ring)

end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset
variable {V : Type} (X : Net V)
lemma harmonic_model [Infinite V] (hw : ¬ X.Lower 3) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (f : V → E),
      Gram f ∈ X.fam0 ∧ Function.Surjective (lin f) := by
  obtain ⟨k,hk⟩ := X.extreme hw
  obtain ⟨E,N,I,f,rfl,hs⟩ := Good.rep hk.1.1.1
  obtain ⟨m,hm⟩ := exists_nat_gt (8 * 20^3 * X.d + 1)
  have hd := X.dp
  have hm' : 0 < m := by exact_mod_cast (show (0:ℝ) < m by linarith)
  have hh : 8 * 20^3 * X.d ≤ (m:ℝ)^2 := by nlinarith [sq_nonneg ((m:ℝ)-1)]
  choose r hr hw' using X.good_radius f hw hk.1 hm' hh
  exact ⟨E,N,I,X.trace_dim f hk hs r hr (by positivity) hw',f,hk.1,hs⟩
end Cubic.Net
end

noncomputable section
namespace Cubic
open Classical Finset SimpleGraph OMA.S_arxiv_2106_03174 OMA.R_arxiv_2106_03174_R3

lemma chooseScale {k m : ℝ} (hk : 0 < k) (hm : k ≤ m) :
    ∃ r : ℕ, k * r ^ 2 ≤ m ∧ m ≤ 4*k*r^2 := by
  have h := (one_le_div hk).mpr hm
  let t := Real.sqrt (m/k)
  have ht : 1 ≤ t := by simpa [t] using Real.sqrt_le_sqrt h
  have ht' : t^2 = m/k := Real.sq_sqrt (by linarith)
  refine ⟨⌊t⌋₊,?_,?_⟩
  · rw [mul_comm, ← le_div_iff₀ hk, ← ht']
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by linarith)) _
  · have hr : 1 ≤ (⌊t⌋₊:ℝ) := by
      have hi : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
      exact_mod_cast hi
    have hh : t ≤ 2 * (⌊t⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one t]
    have he := pow_le_pow_left₀ (by linarith : 0 ≤ t) hh 2
    rw [ht', div_le_iff₀ hk] at he
    linarith

lemma slow {x y t : ℝ} (hy : 0 ≤ y) (h : y ≤ x) (ht : 1 ≤ t)
    (rec : (t-1)^3 * x^2 < t^3 * y^2) :
    4 * ((t/4) * (x-y)) < 4*x := by
  by_contra! hn
  have hx := hy.trans h
  have h1 : 4*x ≤ t*(x-y) := by linarith
  have h2 : 4*x^2 ≤ t*(x^2-y^2) := by
    nlinarith only [mul_le_mul_of_nonneg_right h1 hx,
      mul_nonneg (by linarith : 0 ≤ t) (mul_nonneg hy (sub_nonneg.mpr h))]
  linarith only [rec, mul_le_mul_of_nonneg_left h2 (sq_nonneg t),
    mul_nonneg (by nlinarith : 0 ≤ t^2+3*t-1) (sq_nonneg x)]

namespace Net
variable {V : Type} (X : Net V)

lemma record_bound {c : ℝ} (hc : 0 < c) (hl : ∀ n : ℕ, c * n ^ 3 ≤ X.vol n)
    (n : ℕ) (hn : 64*X.d ≤ (n:ℝ)+1)
    (hr : (n:ℝ)^3 * X.u n ^ 2 < ((n:ℝ)+1)^3 * X.u (n+1)^2) :
    ((n:ℝ)+1)^3 * X.u (n+1)^2 ≤ (4*(64*X.d))^3 * (4/c)^2 := by
  have hd := X.dp
  obtain ⟨r,h1,h2⟩ := chooseScale (by positivity) hn
  have h3 := slow (t := (n:ℝ)+1) (X.u_nn _) (X.dec n) (by simp) (by simpa using hr)
  have h4 := X.scale n r (by
    linarith only [h3, mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (X.dec n))])
  have h5 : (r:ℝ)^3 * X.u (n+1) ≤ 4/c := by
    rw [le_div_iff₀ hc]
    linarith only [h4, mul_le_mul_of_nonneg_right (hl r) (X.u_nn n),
      mul_le_mul_of_nonneg_left (X.dec n) (show 0 ≤ c * r ^ 3 by positivity)]
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h2 3) (sq_nonneg (X.u (n+1)))
  refine hh.trans ?_
  have h6 := X.u_nn (n+1)
  have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h5 2)
    (show 0 ≤ (4*(64*X.d))^3 by positivity)
  linarith only [h7]

lemma decay (hl : X.Lower 3) : Asymptotics.IsBigO Filter.atTop X.u
    (fun k : ℕ => (k : ℝ) ^ ((-3 : ℝ) / 2)) := by
  obtain ⟨c,hc,hl⟩ := hl
  let A := max ((64*X.d)^3) ((4*(64*X.d))^3 * (4/c)^2)
  have hd := X.dp
  have ha : 0 ≤ A := by unfold A; positivity
  have h (n : ℕ) : (n:ℝ)^3 * X.u n ^ 2 ≤ A := by
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [Nat.cast_succ]
      by_cases hr : (n:ℝ)^3 * X.u n ^ 2 < ((n:ℝ)+1)^3 * X.u (n+1)^2
      · by_cases hn : 64*X.d ≤ (n:ℝ)+1
        · exact (X.record_bound hc hl n hn hr).trans (le_max_right _ _)
        have hu : X.u (n+1) ≤ 1 := by
          simpa [u] using X.mass (2*(n+1)) X.o {X.o}
        refine le_trans ?_ (le_max_left _ _)
        exact (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (X.u_nn _) hu)).trans
          (pow_le_pow_left₀ (by positivity) (le_of_not_ge hn) _)
      · exact (le_of_not_gt hr).trans ih
  refine Asymptotics.IsBigO.of_bound (Real.sqrt A) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  rw [Real.norm_of_nonneg (X.u_nn n), Real.norm_of_nonneg (by positivity :
    0 ≤ (n : ℝ) ^ ((-3 : ℝ) / 2)), neg_div, Real.rpow_neg hn'.le,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, ← Real.rpow_mul_natCast hn'.le]
  norm_num
  linarith only [h n]

end Net
end Cubic
end

noncomputable section
namespace Cubic
open Classical Finset RealInnerProductSpace SimpleGraph
open scoped InnerProductSpace
variable {V : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Aut (X : Net V) := X.G ≃g X.G

structure Model (X : Net V) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  f : V → E
  h : Gram f ∈ X.fam0
  sur : Function.Surjective (lin f)

namespace Model
variable {X : Net V} (A : Model X E)

lemma base : A.f X.o = 0 := X.centered A.h.1
lemma lip (x y : V) : ‖A.f x - A.f y‖ ≤ X.G.dist x y := X.lip A.h.1 _ _
lemma linpt (x : V) : lin A.f (point x) = A.f x := by simp [lin,point,Finsupp.lift_apply]

lemma extLin {p q : E →ₗ[ℝ] E} (h : ∀ x, p (A.f x) = q (A.f x)) : p = q := by
  apply LinearMap.ext
  intro z
  obtain ⟨u,rfl⟩ := A.sur z
  simp only [lin, Finsupp.lift_apply,Finsupp.sum,map_sum,map_smul,h]

lemma rot_exists (g : Aut X) : ∃ p : E →ₗ[ℝ] E,
    (∀ v, ‖p v‖ = ‖v‖) ∧ ∀ x, p (A.f x) = A.f (g x) - A.f (g X.o) := by
  let F (x : V) := A.f (g x) - A.f (g X.o)
  have hg : Gram F = Gram A.f := by
    funext i j
    change ⟪_ - _, _ - _⟫_ℝ = _
    rw [← gram4, A.h.1.2.2.1, gram4,A.base,sub_zero,sub_zero];rfl
  have hn (a : W V) : ‖lin F a‖ = ‖lin A.f a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← form_gram, ← form_gram,hg]
  obtain ⟨s,hs⟩ := (lin A.f).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr A.sur)
  have hr (v : E) : lin A.f (s v) = v := LinearMap.congr_fun hs v
  refine ⟨(lin F).comp s,fun v => (hn _).trans (congrArg _ (hr v)),fun x => ?_⟩
  change lin F (s (A.f x)) = F x
  have he : lin F (point x) = F x := by simp [lin,point,Finsupp.lift_apply]
  have hu := hn (s (A.f x) - point x)
  rw [map_sub,map_sub,he,hr,A.linpt,sub_self,norm_zero,norm_eq_zero,sub_eq_zero] at hu
  exact hu

def rotL (g : Aut X) : E →ₗ[ℝ] E := (A.rot_exists g).choose
lemma rotF (g : Aut X) (x : V) :
    A.rotL g (A.f x) = A.f (g x) - A.f (g X.o) := (A.rot_exists g).choose_spec.2 x

lemma rot_id : A.rotL 1 = LinearMap.id := by
  apply A.extLin; intro x
  rw [A.rotF]
  change A.f x - A.f X.o = A.f x
  rw [A.base,sub_zero]

lemma rot_mul (g h : Aut X) : A.rotL (g*h) = (A.rotL g).comp (A.rotL h) := by
  apply A.extLin; intro x
  rw [A.rotF,LinearMap.comp_apply,A.rotF,map_sub,A.rotF,A.rotF,sub_sub_sub_cancel_right]
  rfl

def rot (g : Aut X) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.ofSurjective
    (⟨A.rotL g,(A.rot_exists g).choose_spec.1⟩ : E →ₗᵢ[ℝ] E) (by
      intro y; refine ⟨A.rotL g⁻¹ y,?_⟩
      change ((A.rotL g).comp (A.rotL g⁻¹)) y = y
      rw [← A.rot_mul,mul_inv_cancel,A.rot_id]; rfl)

def ρ : Aut X →* (E ≃ₗᵢ[ℝ] E) where
  toFun := A.rot
  map_one' := by
    ext y
    exact LinearMap.congr_fun A.rot_id y
  map_mul' g h := by
    ext y
    exact LinearMap.congr_fun (A.rot_mul g h) y

lemma act (g : Aut X) (x : V) :
    A.ρ g (A.f x) = A.f (g x) - A.f (g X.o) := A.rotF _ _
lemma aff (g : Aut X) (x : V) :
    A.f (g x) = A.ρ g (A.f x) + A.f (g X.o) := by rw [A.act,sub_add_cancel]

lemma plus (v : E) (hv : ‖v‖ = 1) : ∃ x, 0 < ⟪A.f x,v⟫_ℝ := by
  by_contra! hn
  have step (x : V) (hx : ⟪A.f x,v⟫_ℝ = 0) (y : V) (he : X.G.Adj x y) :
      ⟪A.f y,v⟫_ℝ = 0 := by
    have h0 := congrArg (fun w => ⟪w,v⟫_ℝ) (X.harmonic A.h x)
    simp only [Net.lap,sum_inner,inner_sub_left,hx,zero_sub,sum_neg_distrib,
      inner_zero_left,neg_eq_zero] at h0
    exact (sum_eq_zero_iff_of_nonpos (fun i _ => hn i)).mp h0 y (X.memN.mpr he)
  have he (x : V) : ⟪A.f x,v⟫_ℝ = 0 := by
    obtain ⟨p⟩ := X.conn x X.o
    generalize heq : X.o = y at p
    induction p with
    | nil => subst_vars; simp [A.base]
    | cons h p ih => exact step _ (ih heq) _ h.symm
  obtain ⟨w,hw⟩ := A.sur v
  have hz : ⟪lin A.f w,v⟫_ℝ = 0 := by
    simp [lin,Finsupp.lift_apply,Finsupp.sum,sum_inner,real_inner_smul_left,he]
  rw [hw,real_inner_self_eq_norm_sq,hv] at hz
  norm_num at hz

end Model
end Cubic
end

noncomputable section
namespace Cubic.Model
open Classical Finset RealInnerProductSpace SimpleGraph
open scoped InnerProductSpace
variable {V : Type} {X : Net V} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (A : Model X E)

lemma uniform_dir : ∃ n : ℕ, 0 < n ∧ ∀ v : E, ‖v‖ = 1 →
    ∃ x ∈ X.B X.o n, 1/(n:ℝ) < ⟪A.f x,v⟫_ℝ := by
  let U (n : ℕ) := {v : E | ∃ x ∈ X.B X.o n, 1/(n:ℝ) < ⟪A.f x,v⟫_ℝ}
  have ho (n : ℕ) : IsOpen (U n) := by
    unfold U
    simp only [Set.ofPred_exists,Set.ofPred_and]
    apply isOpen_iUnion; intro x
    by_cases h : x ∈ X.B X.o n
    · simp only [h,Set.ofPred_true,Set.univ_inter]
      exact isOpen_lt continuous_const (by fun_prop)
    · simp [h]
  have hu : Metric.sphere (0:E) 1 ⊆ ⋃ n : ℕ, U (n+1) := by
    intro v hv
    obtain ⟨x,hx⟩ := A.plus v (by simpa using hv)
    obtain ⟨n,hn⟩ := exists_nat_gt (1/⟪A.f x,v⟫_ℝ)
    let m := max n (X.G.dist X.o x)
    refine Set.mem_iUnion.mpr ⟨m,x,X.memB.mpr (by unfold m; omega),?_⟩
    rw [div_lt_iff₀ (by positivity),mul_comm,← div_lt_iff₀ hx]
    exact hn.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans (Nat.le_succ _)))
  obtain ⟨s,hs⟩ := (isCompact_sphere (0:E) 1).elim_finite_subcover _ (fun n => ho (n+1)) hu
  refine ⟨s.sup id + 1, Nat.succ_pos _,?_⟩
  intro v hv
  obtain ⟨n,hn,x,hx,ht⟩ := Set.mem_iUnion₂.mp (hs (show v ∈ Metric.sphere (0:E) 1 by simpa))
  have hle : n+1 ≤ s.sup id + 1 := Nat.succ_le_succ (le_sup (f:=id) hn)
  exact ⟨x, X.monoB _ hle hx,(one_div_le_one_div_of_le (by positivity)
    (Nat.cast_le.mpr hle)).trans_lt ht⟩

lemma directed : ∃ n : ℕ, 0 < n ∧ ∀ x : V, ∀ v : E, 0 < ‖v‖ →
    ∃ y ∈ X.B x n, ‖v‖/(n:ℝ) ≤ ⟪A.f y-A.f x,v⟫_ℝ := by
  obtain ⟨n,hn,ha⟩ := A.uniform_dir
  refine ⟨n,hn,?_⟩
  intro x v hv
  obtain ⟨g,rfl⟩ := X.tr X.o x
  obtain ⟨z,hz,ht⟩ := ha (‖v‖⁻¹ • (A.ρ g).symm v) (by
    rw [norm_smul, LinearIsometryEquiv.norm_map,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_mul_cancel₀ hv.ne')
  refine ⟨g z, X.memB.mpr (by rw [X.dist_map]; exact X.memB.mp hz),?_⟩
  rw [← A.act,LinearIsometryEquiv.inner_map_eq_flip]
  rw [real_inner_smul_right,inv_mul_eq_div, lt_div_iff₀ hv] at ht
  simpa [div_eq_mul_inv,mul_comm] using ht.le

lemma net : ∃ (D : ℝ) (n : ℕ), 0 < D ∧ 0 < n ∧ ∀ (m : ℕ) (v : E),
    ‖v‖ ≤ D + m/(2*(n:ℝ)) → ∃ y ∈ X.B X.o (n*m), ‖v - A.f y‖ ≤ D := by
  obtain ⟨n,hn,h⟩ := A.directed
  let D := (n:ℝ)^3
  have hd : 0 < D := by unfold D; positivity
  let δ := 1/(2*(n:ℝ))
  have hp : 0 < δ := by unfold δ; positivity
  have hl : δ ≤ D := by
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    refine le_trans ?_ (one_le_pow₀ h1)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have step (x : V) (v : E) (hv : D < ‖v - A.f x‖) :
      ∃ y ∈ X.B x n, ‖v - A.f y‖ ≤ ‖v - A.f x‖ - δ := by
    obtain ⟨y,hy,hp⟩ := h x (v-A.f x) (hd.trans hv)
    refine ⟨y,hy,le_of_sq_le_sq ?_ (sub_nonneg.mpr (hl.trans hv.le))⟩
    have hb := A.lip y x
    rw [X.G.dist_comm] at hb
    have hb := hb.trans (Nat.cast_le.mpr (X.memB.mp hy))
    have hu : (n:ℝ)^2 ≤ ‖v-A.f x‖ / n := by
      rw [le_div_iff₀ (by positivity)]; unfold D at hv; linarith
    have ht : v - A.f y = (v-A.f x) - (A.f y-A.f x) := by abel
    rw [ht, norm_sub_sq_real, real_inner_comm]
    have he : 2 * ‖v-A.f x‖ * δ = ‖v-A.f x‖ / n := by unfold δ; field_simp
    linarith only [he,hu,hp,pow_le_pow_left₀ (norm_nonneg _) hb 2,sq_nonneg δ]
  refine ⟨D,n,hd,hn,?_⟩
  intro m v hv
  have aux (i : ℕ) (x : V) (hx : ‖v-A.f x‖ ≤ D + (i:ℝ)*δ) :
      ∃ y ∈ X.B x (n*i), ‖v-A.f y‖ ≤ D := by
    induction i generalizing x with
    | zero => exact ⟨x,X.memB.mpr (by simp),by simpa using hx⟩
    | succ i ih =>
      by_cases ht : ‖v-A.f x‖ ≤ D
      · exact ⟨x,X.memB.mpr (by simp),ht⟩
      obtain ⟨y,hy,hr⟩ := step x v (lt_of_not_ge ht)
      rw [Nat.cast_succ] at hx
      obtain ⟨z,hz,he⟩ := ih y (by linarith)
      have hh := X.memB.mp hy
      exact ⟨z,X.subB (by rw [Nat.mul_succ]; omega) hz,he⟩
  exact aux m X.o (by rw [A.base,sub_zero]; unfold δ; simpa [div_eq_mul_inv] using hv)
end Cubic.Model
end

noncomputable section
namespace Cubic
open Classical Finset RealInnerProductSpace
open scoped InnerProductSpace
variable {V : Type}

lemma Net.lower_of (X : Net V) (k a : ℕ) (h : ∀ n : ℕ,
    ((n:ℝ)+1)^k ≤ X.vol (a*n)) : X.Lower k := by
  have hp : 0 < (a:ℝ)+1 := by positivity
  refine ⟨1/((a:ℝ)+1)^k,by positivity,fun n => ?_⟩
  let m := n / (a+1)
  have hm : a*m ≤ n := (Nat.mul_le_mul_right m (Nat.le_succ _)).trans
    (by rw [mul_comm];exact Nat.div_mul_le_self _ _)
  have hn : n < (m+1)*(a+1) := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self _)
  refine le_trans ?_ ((h m).trans (X.monoV hm))
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity),← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn.le) _

lemma Net.lower_inj (X : Net V) (k a : ℕ) (h : ∀ n : ℕ, ∃ f : (Fin k → Fin (n+1)) → V,
    Function.Injective f ∧ ∀ i, f i ∈ X.B X.o (a*n)) : X.Lower k := by
  apply X.lower_of k a
  intro n
  obtain ⟨f,hf,hm⟩ := h n
  let g (i : Fin k → Fin (n+1)) : ↥(X.B X.o (a*n)) := ⟨f i,hm i⟩
  have he := Fintype.card_le_of_injective g (fun i j hij => hf (congrArg Subtype.val hij))
  simpa [Net.vol,Fintype.card_fun] using (Nat.cast_le (α:=ℝ)).mpr he

namespace Model
variable {X : Net V} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (A : Model X E)

include A in
lemma grid : X.Lower (Module.finrank ℝ E) := by
  let d := Module.finrank ℝ E
  let e := stdOrthonormalBasis ℝ E
  obtain ⟨D,L,hD,hL,hnet⟩ := A.net
  obtain ⟨M,hM⟩ := exists_nat_gt ((d:ℝ)*(3*D)*(2*L))
  apply X.lower_inj _ (L*M)
  intro n
  let P (i : Fin d → Fin (n+1)) := ∑ j : Fin d, (3*D*(i j).val) • e j
  have hp (i : Fin d → Fin (n+1)) : ‖P i‖ ≤ D + (↑(M*n):ℝ)/(2*L) := by
    have ht (j : Fin d) : ‖(3*D*(i j).val) • e j‖ ≤ 3*D*n := by
      rw [norm_smul, e.orthonormal.1 j, mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt_succ (i j).isLt)) (by positivity)
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => ht j).trans ?_)
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_mul]
    apply le_add_of_nonneg_of_le hD.le
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hM.le (Nat.cast_nonneg (α:=ℝ) n)]
  choose f hf hg using fun i => hnet (M*n) (P i) (hp i)
  refine ⟨f,?_,fun i => by rw [Nat.mul_assoc]; exact hf i⟩
  have hc (i : Fin d → Fin (n+1)) (j : Fin d) :
      ⟪P i,e j⟫_ℝ = 3*D*(i j).val := by
    unfold P
    rw [sum_inner,sum_eq_single j]
    · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,e.orthonormal.1]; ring
    · intro i _ hi; rw [real_inner_smul_left,e.orthonormal.2 hi,mul_zero]
    · simp
  intro i i' h
  have hsub : ‖P i - P i'‖ ≤ D+D := by
    have hb := hg i
    rw [h] at hb
    rw [show P i - P i' = (P i - A.f (f i')) - (P i' - A.f (f i')) by abel]
    exact (norm_sub_le _ _).trans (add_le_add hb (hg i'))
  funext j
  have ht := abs_real_inner_le_norm (P i - P i') (e j)
  rw [inner_sub_left,hc,hc,e.orthonormal.1,mul_one] at ht
  have hu := abs_le.mp (ht.trans hsub)
  apply Fin.ext
  rcases lt_trichotomy (i j).val (i' j).val with hlt|he|hlt
  · have hh : ((i j).val:ℝ)+1 ≤ (i' j).val := by exact_mod_cast hlt
    nlinarith
  · exact he
  · have hh : ((i' j).val:ℝ)+1 ≤ (i j).val := by exact_mod_cast hlt
    nlinarith

end Model
end Cubic
end

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph
variable {V : Type} (X : Net V) {G : Type} [Group G] (σ : G →* Cubic.Aut X)

def disp (g : G) := X.G.dist X.o (σ g X.o)
@[simp] lemma disp_one : X.disp σ 1 = 0 := by
  rw [disp,map_one]; exact X.G.dist_self

lemma disp_left (a b : G) :
    X.disp σ (a⁻¹*b) = X.G.dist (σ a X.o) (σ b X.o) := by
  rw [disp,← X.dist_map (σ a), ← RelIso.mul_apply, ← map_mul, mul_inv_cancel_left]

lemma disp_mul (a b : G) : X.disp σ (a*b) ≤ X.disp σ a + X.disp σ b := by
  unfold disp
  rw [map_mul,RelIso.mul_apply]
  exact X.conn.dist_triangle.trans (Nat.add_le_add_left (X.dist_map (σ a) X.o (σ b X.o)).le _)

@[simp] lemma disp_inv (a : G) : X.disp σ a⁻¹ = X.disp σ a := by
  have he := X.disp_left σ a 1
  rw [mul_one,map_one] at he
  exact he.trans (X.G.dist_comm (v:=X.o))

lemma disp_pow (a : G) (n : ℕ) : X.disp σ (a^n) ≤ n * X.disp σ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (X.disp_mul σ _ _).trans (Nat.add_le_add_right ih _)

lemma disp_zpow (a : G) (n : ℤ) : X.disp σ (a^n) ≤ n.natAbs * X.disp σ a := by
  cases n with
  | ofNat n => simpa using X.disp_pow σ a n
  | negSucc n => rw [zpow_negSucc,X.disp_inv]; exact X.disp_pow σ a (n+1)

lemma disp_zero {g : G} : X.disp σ g = 0 ↔ σ g X.o = X.o :=
  X.conn.dist_eq_zero_iff.trans eq_comm

lemma coset_bound (H : Subgroup G) [H.FiniteIndex] :
    ∃ R : ℕ, ∀ g : G, ∃ h : H, X.disp σ (h.val⁻¹ * g) ≤ R := by
  choose s hs using (QuotientGroup.mk_surjective (s:=H))
  obtain ⟨R,hR⟩ := Finite.bddAbove_range (fun i => X.disp σ (s i))
  refine ⟨R,fun g => ?_⟩
  let i : G ⧸ H := (g⁻¹ : G)
  have hm : g * s i ∈ H := by
    have he : (↑(g⁻¹) : G ⧸ H) = ↑(s i) := (hs i).symm
    simpa using QuotientGroup.eq.mp he
  refine ⟨⟨g*s i,hm⟩,?_⟩
  change X.disp σ ((g*s i)⁻¹*g) ≤ R
  rw [mul_inv_rev,inv_mul_cancel_right,X.disp_inv]
  exact hR (Set.mem_range_self i)

lemma coarse_induction (ht : ∀ x, ∃ g : G, σ g X.o = x) (H : Subgroup G) [H.FiniteIndex] :
    ∃ R : ℕ, ∀ P : H → ℕ → Prop, P 1 0 →
      (∀ a b : H, ∀ i, X.disp σ b.val ≤ R → P a i → P (a*b) (i+1)) →
      ∀ h : H, P h (X.disp σ h.val + 1) := by
  obtain ⟨R,hR⟩ := X.coset_bound σ H
  have net (x : V) : ∃ a : H, X.G.dist (σ a.val X.o) x ≤ R := by
    obtain ⟨g,rfl⟩ := ht x
    obtain ⟨a,ha⟩ := hR g
    exact ⟨a,by rwa [X.disp_left] at ha⟩
  refine ⟨R+1+R, fun P hp hstep h => ?_⟩
  have aux {x y : V} (p : X.G.Walk x y) (he : y = X.o) (a : H)
      (ha : X.G.dist (σ a.val X.o) x ≤ R) : P a (p.length+1) := by
    induction p generalizing a with
    | nil =>
      subst_vars
      have hd : X.disp σ a.val ≤ R := by rwa [disp,X.G.dist_comm]
      simpa using hstep 1 a 0 (by omega) hp
    | @cons x y z e p ih =>
      obtain ⟨b,hb⟩ := net y
      have hd : X.disp σ (b⁻¹*a).val ≤ R+1+R := by
        rw [Subgroup.coe_mul,Subgroup.coe_inv,X.disp_left]
        have hy := X.conn.dist_triangle (u:=σ b.val X.o) (v:=y) (w:=x)
        rw [dist_eq_one_iff_adj.mpr e.symm] at hy
        exact X.conn.dist_triangle.trans (Nat.add_le_add
          (hy.trans (by omega)) (X.G.dist_comm.le.trans ha))
      simpa using hstep b (b⁻¹*a) _ hd (ih he b hb)
  obtain ⟨p,hp'⟩ := X.conn.exists_walk_length_eq_dist (σ h.val X.o) X.o
  rw [disp,X.G.dist_comm,← hp']
  exact aux p rfl h (by simp)

end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph
variable {V : Type} (X : Net V) {G : Type} [Group G] (σ : G →* Cubic.Aut X)

def Steps := ∃ R : ℕ, ∀ P : G → ℕ → Prop, P 1 0 →
    (∀ a b : G, ∀ i, X.disp σ b ≤ R → P a i → P (a*b) (i+1)) →
    ∀ h : G, P h (X.disp σ h + 1)

def level (χ : G →* Multiplicative ℤ) (a : G) : ℤ := (χ a).toAdd
@[simp] lemma lev1 (χ : G →* Multiplicative ℤ) : level χ 1 = 0 := by simp [level]
@[simp] lemma lev_mul (χ : G →* Multiplicative ℤ) (a b : G) :
    level χ (a*b) = level χ a + level χ b := by simp [level]
@[simp] lemma lev_inv (χ : G →* Multiplicative ℤ) (a : G) :
    level χ a⁻¹ = -level χ a := by simp [level]
@[simp] lemma lev_zpow (χ : G →* Multiplicative ℤ) (a : G) (i : ℤ) :
    level χ (a^i) = i * level χ a := by simp [level]
lemma memK (χ : G →* Multiplicative ℤ) (a : G) :
    a ∈ χ.ker ↔ level χ a = 0 := by simp [level,MonoidHom.mem_ker]

def kills (χ : G →* Multiplicative ℤ) :=
  ∀ g, σ g X.o = X.o → χ g = 1

lemma levels_eq {χ : G →* Multiplicative ℤ} (hh : X.kills σ χ)
    {a b : G} (h : σ a X.o = σ b X.o) : level χ a = level χ b := by
  have he := hh (a⁻¹*b) ((X.disp_zero σ).mp (by rw [X.disp_left,h];simp))
  have h0 := (memK χ _).mp he
  rw [lev_mul,lev_inv] at h0; omega

lemma lev_bound {χ : G →* Multiplicative ℤ} (hh : X.kills σ χ) (R : ℕ) :
    ∃ m : ℕ, ∀ g, X.disp σ g ≤ R → (level χ g).natAbs ≤ m := by
  let f (x : V) := if h : ∃ a, σ a X.o = x then (level χ h.choose).natAbs else 0
  refine ⟨(X.B X.o R).sup f,fun g hg => ?_⟩
  have hm := le_sup (f:=f) (X.memB.mpr (show X.G.dist X.o (σ g X.o) ≤ R from hg))
  have he : ∃ a, σ a X.o = σ g X.o := ⟨_,rfl⟩
  have hf : f (σ g X.o) = (level χ g).natAbs := by
    rw [show f (σ g X.o) = _ from dif_pos he,X.levels_eq σ hh he.choose_spec]
  rw [← hf]
  exact hm

def low (R : ℕ) := Subgroup.closure {g | X.disp σ g ≤ R}

lemma low_mono : Monotone (X.low σ) := fun _ _ h =>
  Subgroup.closure_mono (fun _ he => le_trans he h)

lemma in_low {R : ℕ} {g : G} (h : X.disp σ g ≤ R) : g ∈ X.low σ R :=
  Subgroup.subset_closure h

def kernelAct (χ : G →* Multiplicative ℤ) := σ.comp χ.ker.subtype

lemma shift_low {χ : G →* Multiplicative ℤ} {R : ℕ} {t : G}
    (h : X.low (X.kernelAct σ χ) (R + 2 * X.disp σ t) ≤ X.low (X.kernelAct σ χ) R)
    (a : G) (ha : X.disp σ a ≤ X.disp σ t)
    (x : χ.ker) (hx : x ∈ X.low (X.kernelAct σ χ) R)
    (y : χ.ker) (hy : y.val = a * x.val * a⁻¹) :
    y ∈ X.low (X.kernelAct σ χ) R := by
  let e : χ.ker →* χ.ker := {
    toFun := fun b => ⟨a * b.val * a⁻¹,(memK _ _).mpr (by
      have hb := (memK χ _).mp b.property
      rw [lev_mul,lev_mul,lev_inv,hb]; omega)⟩
    map_one' := by ext; simp
    map_mul' := by
      intro i j
      apply Subtype.ext
      change a * (i.val * j.val) * a⁻¹ = a * i.val * a⁻¹ * (a * j.val * a⁻¹)
      group }
  have he : X.low (X.kernelAct σ χ) R ≤ (X.low (X.kernelAct σ χ) R).comap e := by
    apply (Subgroup.closure_le _).mpr
    intro b hb
    change X.disp σ b.val ≤ R at hb
    apply h
    apply X.in_low
    change X.disp σ (a * b.val * a⁻¹) ≤ R + 2 * X.disp σ t
    have h1 := X.disp_mul σ a b.val
    have h2 := X.disp_mul σ (a*b.val) a⁻¹
    rw [X.disp_inv] at h2; omega
  rw [show y = e x from Subtype.ext hy]
  exact he hx

def strip (χ : G →* Multiplicative ℤ) (t : G) (ht : level χ t = 1) (g : G) :
    χ.ker := ⟨g*t^(-level χ g), (memK _ _).mpr (by simp [ht])⟩

lemma conjugate_low {χ : G →* Multiplicative ℤ} {R : ℕ} {t : G}
    (h : X.low (X.kernelAct σ χ) (R + 2 * X.disp σ t) ≤ X.low (X.kernelAct σ χ) R)
    (x : χ.ker) (hx : x ∈ X.low (X.kernelAct σ χ) R) (n : ℤ)
    (y : χ.ker) (hy : y.val = t^n * x.val * (t^n)⁻¹) :
    y ∈ X.low (X.kernelAct σ χ) R := by
  let c (m : ℤ) : χ.ker := ⟨t^m * x.val * (t^m)⁻¹,(memK _ _).mpr (by
    have he := (memK χ _).mp x.property; simp [he])⟩
  rw [show y = c n from Subtype.ext hy]
  clear hy
  induction n using Int.induction_on with
  | zero => rwa [show c 0 = x by ext; simp [c]]
  | succ i ih =>
    apply X.shift_low σ h t le_rfl _ ih
    simp only [c]; group
  | pred i ih =>
    apply X.shift_low σ h t⁻¹ (X.disp_inv σ t).le _ ih
    simp only [c]; group

lemma stable {χ : G →* Multiplicative ℤ} (hs : X.Steps σ) (hh : X.kills σ χ)
    {t : G} (ht : level χ t = 1) :
    ∃ m : ℕ, ∀ R ≥ m, X.low (X.kernelAct σ χ) (R + 2 * X.disp σ t) ≤ X.low (X.kernelAct σ χ) R →
      X.low (X.kernelAct σ χ) R = ⊤ := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨c,hc⟩ := X.lev_bound σ hh r
  refine ⟨r+c*X.disp σ t,fun R hR he => ?_⟩
  let L := X.low (X.kernelAct σ χ) R
  have aux := hr (fun a _ => strip χ t ht a ∈ L) (by
    rw [show strip χ t ht 1 = 1 by ext; simp [strip]]
    exact L.one_mem) (by
    intro a b i hb ha
    have hm : strip χ t ht b ∈ L := by
      apply X.in_low
      change X.disp σ (b * t^(-level χ b)) ≤ R
      have h1 := X.disp_zpow σ t (-level χ b)
      rw [Int.natAbs_neg] at h1
      exact (X.disp_mul σ _ _).trans ((Nat.add_le_add hb (h1.trans
        (Nat.mul_le_mul_right _ (hc b hb)))).trans hR)
    have hy : (strip χ t ht a)⁻¹ * strip χ t ht (a*b) ∈ L := by
      apply X.conjugate_low σ he _ hm (level χ a)
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,strip,lev_mul]
      group
    simpa using L.mul_mem ha hy)
  apply top_unique
  intro x _
  have heq : strip χ t ht x.val = x := by
    ext; simp [strip,(memK χ _).mp x.property]
  exact heq ▸ aux x.val

end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset Filter Topology
variable {V : Type} (X : Net V) {G : Type} [Group G] (σ : G →* Cubic.Aut X)

lemma noexp (hw : ¬ X.Lower 3) (c : ℕ)
    (h : ∀ i : ℕ, (2:ℝ)^i ≤ X.vol (c*i^2)) : False := by
  have hu := tendsto_pow_const_mul_const_pow_of_lt_one 6
    (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  have ht := hu.const_mul (X.vol 1 * (4*(c:ℝ))^3)
  rw [mul_zero] at ht
  obtain ⟨b,hb⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨n,hn,hrec⟩ := X.record hw (c*(b+1)^2+1)
  by_cases hc : c = 0
  · subst c
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (X.vol 0) (by norm_num : (1:ℝ) < 2)
    exact hi.not_ge (by simpa using h i)
  have hc' : 0 < c := by omega
  have hex : ∃ i : ℕ, n < c*(i+1)^2 := ⟨n,lt_of_lt_of_le (by nlinarith)
    (Nat.le_mul_of_pos_left _ hc')⟩
  let i := Nat.find hex
  have hi : n < c*(i+1)^2 := Nat.find_spec hex
  have hil : b < i := by
    by_contra! he
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ he) 2)
    exact ((hi.trans_le this).not_ge (by omega : c*(b+1)^2 ≤ n))
  have hle : c*i^2 ≤ n := by
    have hn' : i-1 < Nat.find hex := by change i-1 < i; omega
    have he := le_of_not_gt (Nat.find_min hex hn')
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at he
  have hh := hb i hil.le
  change X.vol 1 * (4*(c:ℝ))^3 * ((i:ℝ)^6 * (2⁻¹:ℝ)^i) < 1 at hh
  rw [inv_pow,← mul_assoc, ← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul] at hh
  have hli : n ≤ 4*c*i^2 := by
    have h4 : (i+1)^2 ≤ 4*i^2 := by nlinarith [show 1 ≤ i by omega]
    exact hi.le.trans ((Nat.mul_le_mul_left _ h4).trans_eq (by ring))
  have hli' : (n:ℝ) ≤ 4*c*(i:ℝ)^2 := by exact_mod_cast hli
  have hm := hrec 1 (by omega)
  rw [Nat.cast_one,one_pow,mul_one] at hm
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hli' 3) (X.vp 1).le
  exact hh.not_ge (((h i).trans ((X.monoV hle).trans (hm.trans hq))).trans_eq (by ring))

lemma plate (hw : ¬ X.Lower 3) (m d : ℕ) :
    ∃ R ≥ m, X.low σ (R+d) ≤ X.low σ R := by
  by_contra! bad
  let r (i : ℕ) := m + i*d
  let c := m+d
  have aux (i : ℕ) : ∃ S : Finset V, S.card = 2^i ∧
      ∀ x ∈ S, ∃ g ∈ X.low σ (r i), σ g X.o = x ∧ X.disp σ g ≤ c*i^2 := by
    induction i with
    | zero =>
      refine ⟨{X.o},by simp,?_⟩
      intro x hx
      rw [mem_singleton] at hx; subst x
      exact ⟨1,Subgroup.one_mem _,by rw [map_one]; rfl,by simp⟩
    | succ i ih =>
      obtain ⟨S,hS,hg⟩ := ih
      have hi : r (i+1) = r i + d := by simp [r,Nat.succ_mul,add_assoc]
      have hex : ∃ t, X.disp σ t ≤ r (i+1) ∧ t ∉ X.low σ (r i) := by
        by_contra! ht
        apply bad (r i) (by unfold r;omega)
        rw [← hi]
        exact (Subgroup.closure_le _).mpr ht
      obtain ⟨t,ht,ht'⟩ := hex
      have hd : Disjoint S (S.image (σ t)) := by
        apply Finset.disjoint_left.mpr
        intro x hx h
        obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        obtain ⟨a,ha,ha',_⟩ := hg _ hx
        obtain ⟨b,hb,hb',_⟩ := hg y hy
        have he : a⁻¹ * (t*b) ∈ X.low σ (r i) := by
          apply X.in_low
          rw [X.disp_left,map_mul,RelIso.mul_apply,hb',ha',X.G.dist_self]
          exact Nat.zero_le _
        have hh := (X.low σ (r i)).mul_mem ((X.low σ (r i)).mul_mem ha he)
          ((X.low σ (r i)).inv_mem hb)
        exact ht' (by simpa using hh)
      refine ⟨S ∪ S.image (σ t),?_,?_⟩
      · rw [card_union_of_disjoint hd,card_image_of_injective _ (σ t).injective,hS,pow_succ]; ring
      have hm := X.low_mono σ (show r i ≤ r (i+1) by omega)
      intro x hx
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨a,ha,he,hh⟩ := hg _ hx
        exact ⟨a,hm ha,he,hh.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) _))⟩
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        obtain ⟨a,ha,he,hh⟩ := hg _ hy
        refine ⟨t*a,Subgroup.mul_mem _ (X.in_low σ ht) (hm ha),by rw [map_mul,RelIso.mul_apply,he],
          (X.disp_mul σ _ _).trans ((Nat.add_le_add ht hh).trans ?_)⟩
        unfold r c; nlinarith
  apply X.noexp hw c
  intro i
  obtain ⟨S,hS,hs⟩ := aux i
  have he : S ⊆ X.B X.o (c*i^2) := by
    intro x hx
    obtain ⟨a,_,ha,hd⟩ := hs x hx
    exact ha ▸ X.memB.mpr hd
  have := card_le_card he
  rw [hS] at this
  unfold vol; exact_mod_cast this

lemma kernel_generated (hw : ¬ X.Lower 3) {χ : G →* Multiplicative ℤ} (hs : X.Steps σ)
    (hh : X.kills σ χ) {t : G} (ht : level χ t = 1) :
    ∃ R, X.low (X.kernelAct σ χ) R = ⊤ := by
  obtain ⟨m,hm⟩ := X.stable σ hs hh ht
  obtain ⟨R,hR,he⟩ := X.plate (X.kernelAct σ χ) hw m (2*X.disp σ t)
  exact ⟨R,hm _ hR he⟩
end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph
variable {V : Type} (X : Net V) {G : Type} [Group G] (σ : G →* Cubic.Aut X)

abbrev Orb := ↥(Set.range (fun g => σ g X.o))
def origin : X.Orb σ := ⟨X.o,1,by dsimp only; rw [map_one];rfl⟩
def pt (g : G) : X.Orb σ := ⟨σ g X.o,g,rfl⟩
def push (g : G) (x : X.Orb σ) : X.Orb σ :=
  ⟨σ g x.val, by
    obtain ⟨a,ha⟩ := x.property
    dsimp only at ha
    exact ⟨g*a,by dsimp only; rw [map_mul,RelIso.mul_apply,ha]⟩⟩
lemma push_mul (g h : G) (x : X.Orb σ) :
    X.push σ (g*h) x = X.push σ g (X.push σ h x) := by
  apply Subtype.ext; change σ (g*h) x.val = _; rw [map_mul];rfl
lemma push_one (x : X.Orb σ) : X.push σ 1 x = x := by
  apply Subtype.ext; change σ 1 x.val = _; rw [map_one];rfl
lemma onto_pt (x : X.Orb σ) : ∃ a, X.pt σ a = x := by
  obtain ⟨a,ha⟩ := x.property
  dsimp only at ha
  exact ⟨a,Subtype.ext ha⟩

def link (R : ℕ) : SimpleGraph (X.Orb σ) where
  Adj x y := x ≠ y ∧ X.G.dist x.val y.val ≤ R
  symm := ⟨fun _ _ h => ⟨h.1.symm,X.G.dist_comm.le.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def induced (R : ℕ) : G →* ((X.link σ R) ≃g (X.link σ R)) where
  toFun g := {
    toFun := X.push σ g
    invFun := X.push σ g⁻¹
    left_inv := fun x => by rw [← X.push_mul,inv_mul_cancel,X.push_one]
    right_inv := fun x => by rw [← X.push_mul,mul_inv_cancel,X.push_one]
    map_rel_iff' := by
      intro x y
      change (X.push σ g x ≠ X.push σ g y ∧ X.G.dist (σ g x.val) (σ g y.val) ≤ R) ↔
        x ≠ y ∧ X.G.dist x.val y.val ≤ R
      have hi : Function.Injective (X.push σ g) := fun x y he =>
        Subtype.ext ((σ g).injective (congrArg Subtype.val he))
      rw [X.dist_map,hi.ne_iff] }
  map_one' := by ext x; exact congrArg Subtype.val (X.push_one σ x)
  map_mul' := by intro g h; ext x; exact congrArg Subtype.val (X.push_mul σ g h x)

lemma link_fin (R : ℕ) (x : X.Orb σ) : ((X.link σ R).neighborSet x).Finite := by
  exact ((X.bf x.val R).preimage (Subtype.val_injective.injOn)).subset (fun y hy =>
    (show (X.link σ R).Adj x y from hy).2)

lemma link_conn (R : ℕ) (hr : X.low σ R = ⊤) : (X.link σ R).Connected := by
  let Y := X.link σ R
  have aux (g : G) : Y.Reachable (X.origin σ) (X.pt σ g) := by
    have hg : g ∈ Subgroup.closure {a | X.disp σ a ≤ R} := by
      change g ∈ X.low σ R; rw [hr]; trivial
    have step (a b : G) (hb : X.disp σ b ≤ R) : Y.Reachable (X.pt σ a) (X.pt σ (a*b)) := by
      by_cases he : X.pt σ a = X.pt σ (a*b)
      · rw [he]
      apply Adj.reachable
      refine ⟨he,?_⟩
      change X.G.dist (σ a X.o) (σ (a*b) X.o) ≤ R
      rw [← X.disp_left,inv_mul_cancel_left]; exact hb
    induction hg using Subgroup.closure_induction_right with
    | one =>
      rw [show X.pt σ 1 = X.origin σ by apply Subtype.ext; change σ 1 X.o = X.o; rw [map_one];rfl]
    | mul_right a _ b hb ih => exact ih.trans (step _ _ hb)
    | mul_inv_cancel a _ b hb ih => exact ih.trans (step _ _ (by rw [X.disp_inv]; exact hb))
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨X.origin σ⟩
  intro x y
  obtain ⟨a,rfl⟩ := X.onto_pt σ x
  obtain ⟨b,rfl⟩ := X.onto_pt σ y
  exact (aux a).symm.trans (aux b)

def subNet [Infinite (X.Orb σ)] (R : ℕ) (hr : X.low σ R = ⊤) : Net (X.Orb σ) where
  G := X.link σ R
  o := X.origin σ
  conn := X.link_conn σ R hr
  lf := X.link_fin σ R
  tr := by
    intro x y
    obtain ⟨a,rfl⟩ := X.onto_pt σ x
    obtain ⟨b,rfl⟩ := X.onto_pt σ y
    refine ⟨X.induced σ R (b*a⁻¹),?_⟩
    change X.push σ (b*a⁻¹) (X.push σ a (X.origin σ)) = X.pt σ b
    rw [← X.push_mul,inv_mul_cancel_right];rfl
  pos := Set.ncard_pos (X.link_fin σ R _) |>.mpr
    ((X.link_conn σ R hr).preconnected.exists_adj_of_nontrivial _)

lemma sub_dist [Infinite (X.Orb σ)] (R : ℕ) (hr : X.low σ R = ⊤)
    (x y : X.Orb σ) : X.G.dist x.val y.val ≤ R*(X.subNet σ R hr).G.dist x y := by
  obtain ⟨p,hp⟩ := (X.subNet σ R hr).conn.exists_walk_length_eq_dist x y
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons x y z e p ih =>
    have ht : X.G.dist x.val y.val ≤ R := e.2
    rw [Walk.length_cons,Nat.mul_succ,add_comm]
    exact X.conn.dist_triangle.trans (Nat.add_le_add ht ih)

end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph
variable {V : Type} (X : Net V)

lemma lower_scale {k : ℕ} (hk : 0 < k) (h : X.Lower k) :
    ∃ a : ℕ, ∀ n : ℕ, ((n:ℝ) + 1)^k ≤ X.vol (a*n) := by
  obtain ⟨c,hc,hh⟩ := h
  obtain ⟨b,hb⟩ := exists_nat_gt (1+1/c)
  have hp : 1 ≤ (b:ℝ) := by linarith [one_div_pos.mpr hc]
  have h1 : 1 ≤ c * (b:ℝ)^k := by
    have hu : 1 ≤ c*(b:ℝ) := by
      rw [mul_comm,← div_le_iff₀ hc]; linarith
    exact hu.trans (mul_le_mul_of_nonneg_left (by simpa using
      (pow_le_pow_right₀ hp hk)) hc.le)
  refine ⟨b*2, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have : 0 < (X.B X.o 0).card := Nat.cast_pos.mp (X.vp _)
    simpa [vol] using this
  · refine le_trans ?_ (hh (b*2*n))
    rw [Nat.mul_assoc,Nat.cast_mul,mul_pow,← mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) h1)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show n+1 ≤ 2*n by omega)

lemma lower_down {k j : ℕ} (hkj : k ≤ j) (hj : X.Lower j) : X.Lower k := by
  rcases Nat.eq_zero_or_pos j with rfl|hp
  · simpa [show k = 0 by omega] using hj
  obtain ⟨a,ha⟩ := X.lower_scale hp hj
  exact X.lower_of _ a fun n => (pow_le_pow_right₀ (by simp : 1 ≤ (n:ℝ)+1) hkj).trans (ha n)

lemma lower_one [Infinite V] : X.Lower 1 := by
  apply X.lower_of 1 1
  intro n
  choose f hf using X.far X.o
  let g (i : Fin (n+1)) : ↥(X.B X.o (1*n)) :=
    ⟨f i,X.memB.mpr (by rw [hf,one_mul];exact Nat.le_of_lt_succ i.isLt)⟩
  have hg : Function.Injective g := by
    intro i j he
    apply Fin.ext
    rw [← hf i,← hf j]
    exact congrArg (X.G.dist X.o) (congrArg Subtype.val he)
  simpa [vol] using (Nat.cast_le (α:=ℝ)).mpr (Fintype.card_le_of_injective g hg)

variable {G : Type} [Group G] (σ : G →* Cubic.Aut X)
lemma lift_lower {χ : G →* Multiplicative ℤ} (hh : X.kills σ χ)
    {t : G} (ht : level χ t = 1)
    [Infinite (X.Orb (X.kernelAct σ χ))]
    {R : ℕ} (hr : X.low (X.kernelAct σ χ) R = ⊤) {k : ℕ} (hk : 0 < k)
    (hl : (X.subNet (X.kernelAct σ χ) R hr).Lower k) : X.Lower (k+1) := by
  let τ := X.kernelAct σ χ
  let Y := X.subNet τ R hr
  obtain ⟨a,ha⟩ := Y.lower_scale hk hl
  apply X.lower_of _ (X.disp σ t + R*a)
  intro n
  let Z := Y.B Y.o (a*n)
  let f (i : Fin (n+1) × ↥Z) : V := σ (t^i.1.val) i.2.val.val
  have hf (i : Fin (n+1) × ↥Z) : f i ∈ X.B X.o ((X.disp σ t + R*a)*n) := by
    apply X.memB.mpr
    have he := X.sub_dist τ R hr Y.o i.2.val
    have h0 : X.G.dist X.o i.2.val.val ≤ R*(a*n) :=
      he.trans (Nat.mul_le_mul_left _ (Y.memB.mp i.2.property))
    refine X.conn.dist_triangle (v:=σ (t^i.1.val) X.o) |>.trans ?_
    unfold f
    rw [X.dist_map]
    have hh := (X.disp_pow σ t i.1.val).trans (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.1.isLt))
    unfold disp at hh
    rw [add_mul,mul_assoc R a,mul_comm (X.disp σ t)]
    exact Nat.add_le_add hh h0
  have hi : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    change σ (t^i.val) x.val.val = σ (t^j.val) y.val.val at he
    obtain ⟨u,hu⟩ := X.onto_pt τ x.val
    obtain ⟨v,hv⟩ := X.onto_pt τ y.val
    have hz : level χ (t^i.val*u.val) = level χ (t^j.val*v.val) := by
      apply X.levels_eq σ hh
      rw [map_mul,map_mul,RelIso.mul_apply,RelIso.mul_apply]
      rw [show σ u.val X.o = x.val.val from congrArg Subtype.val hu,
          show σ v.val X.o = y.val.val from congrArg Subtype.val hv]
      exact he
    have hij : i = j := Fin.ext (by
      rw [lev_mul,lev_mul,(memK _ _).mp u.property,(memK _ _).mp v.property,
        ← zpow_natCast,← zpow_natCast,lev_zpow,lev_zpow,ht] at hz
      omega)
    subst j
    have hxy : x = y := Subtype.ext (Subtype.ext ((σ _).injective he))
    rw [hxy]
  let g (i : Fin (n+1) × ↥Z) : ↥(X.B X.o ((X.disp σ t + R*a)*n)) := ⟨f i,hf i⟩
  have hg := Fintype.card_le_of_injective g (fun _ _ e => hi (congrArg Subtype.val e))
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at hg
  rw [pow_succ']
  exact (mul_le_mul_of_nonneg_left (ha n) (by positivity : 0 ≤ (n:ℝ)+1)).trans
    (by simpa [vol,Z] using (Nat.cast_le (α:=ℝ)).mpr hg)

end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset
variable {V : Type} (X : Net V) {G : Type} [Group G] (σ : G →* Cubic.Aut X)

structure Line (H : Subgroup G) (χ : H →* Multiplicative ℤ) : Prop where
  onto : Function.Surjective χ
  zero : X.kills (σ.comp H.subtype) χ
  ker : ∃ C : ℕ, ∀ g : H, level χ g = 0 → X.disp σ g.val ≤ C

def safe (H : Subgroup G) (a : H) := ∀ φ : G ≃* G, φ a.val ∈ H
def firstAxis {H : Subgroup G} (χ : H →* Multiplicative ℤ) (a : H) :=
  safe H a ∧ level χ a ≠ 0 ∧ ∀ b : H, safe H b → level χ b ≠ 0 →
    (level χ a).natAbs ≤ (level χ b).natAbs

def ctrl (φ : G ≃* G) := ∃ C, ∀ g, X.disp σ (φ g) ≤ X.disp σ g + C

namespace Line
variable {X σ} {H : Subgroup G} {χ : H →* Multiplicative ℤ} (L : X.Line σ H χ)
include L

lemma pick [H.FiniteIndex] : ∃ a, firstAxis χ a := by
  have he : ∃ n : ℕ, ∃ a : H, safe H a ∧ level χ a ≠ 0 ∧ (level χ a).natAbs = n := by
    obtain ⟨t,ht⟩ := L.onto (Multiplicative.ofAdd 1)
    let n := Nat.factorial H.index
    have hp : 0 < n := Nat.factorial_pos _
    have ha : level χ (t^n) ≠ 0 := by
      rw [← zpow_natCast,lev_zpow,show level χ t = 1 by exact congrArg Multiplicative.toAdd ht,
        mul_one]
      omega
    refine ⟨_,t^n,?_,ha,rfl⟩
    intro φ
    rw [Subgroup.coe_pow,map_pow]
    exact Subgroup.pow_mem_of_index_ne_zero_of_dvd (Subgroup.finiteIndex_iff.mp inferInstance)
      _ (fun i hi he => Nat.dvd_factorial hi he)
  obtain ⟨a,ha,hb,hc⟩ := Nat.find_spec he
  exact ⟨a,ha,hb,fun b h h' => hc ▸ Nat.find_min' he ⟨b,h,h',rfl⟩⟩

lemma carry {φ : G ≃* G} (hp : X.ctrl σ φ) (x y : H) (he : φ x.val = y.val)
    (hx : level χ x = 0) : level χ y = 0 := by
  obtain ⟨C,hC⟩ := hp
  obtain ⟨B,hB⟩ := L.ker
  obtain ⟨m,hm⟩ := X.lev_bound _ L.zero (B+C)
  have hh := hm (y^(m+1)) (by
    change X.disp σ (y.val^(m+1)) ≤ _
    rw [← he,← map_pow]
    exact (hC _).trans (Nat.add_le_add_right (hB (x^(m+1)) (by
      rw [← zpow_natCast,lev_zpow,hx,mul_zero])) _))
  rw [← zpow_natCast,lev_zpow,Int.natAbs_mul, Int.natAbs_natCast] at hh
  by_contra h
  have := Nat.le_mul_of_pos_right (m+1) (Int.natAbs_pos.mpr h)
  omega

lemma scale_eq {φ : G ≃* G} (hp : X.ctrl σ φ)
    {a b c : H} (h1 : φ a.val = b.val) (h2 : φ c.val = a.val) :
    level χ b * level χ c = level χ a * level χ a := by
  have hu := L.carry hp (a^(level χ c)*c^(-level χ a)) (b^(level χ c)*a^(-level χ a))
    (by simp only [Subgroup.coe_mul, Subgroup.coe_zpow,map_mul,map_zpow,h1,h2])
    (by rw [lev_mul,lev_zpow,lev_zpow];ring)
  rw [lev_mul,lev_zpow,lev_zpow] at hu
  linarith

lemma unit {φ : G ≃* G} (hp : X.ctrl σ φ) {a : H} (ha : firstAxis χ a)
    (b : H) (hb : φ a.val = b.val) :
    (level χ b).natAbs ≤ (level χ a).natAbs := by
  let c : H := ⟨φ.symm a.val,ha.1 φ.symm⟩
  have he := L.scale_eq hp hb (show φ c.val = a.val by simp [c])
  have hn : level χ c ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact (mul_ne_zero ha.2.1 ha.2.1) he.symm
  have hs : safe H c := fun ψ => ha.1 (φ.symm.trans ψ)
  have hle := ha.2.2 _ hs hn
  have ht := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_mul] at ht
  exact Nat.le_of_mul_le_mul_right (by rw [ht];exact Nat.mul_le_mul_left _ hle)
    (Int.natAbs_pos.mpr hn)

end Line
end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset
variable {V : Type} (X : Net V) {G : Type} [Group G] (σ : G →* Cubic.Aut X)

def Flat := ∃ (u : G) (R : ℕ), ∀ D : ℕ, ∃ C : ℕ, ∀ (i : ℤ) (φ : G ≃* G) (b : G),
    X.ctrl σ φ → X.disp σ b ≤ D →
    ∃ j : ℤ, j.natAbs ≤ i.natAbs + C ∧
      X.disp σ ((u^j)⁻¹ * (φ (u^i) * b)) ≤ R

lemma flat_of_finite [Finite (X.Orb σ)] : X.Flat σ := by
  obtain ⟨R,hR⟩ := Finite.bddAbove_range (fun y : X.Orb σ => X.G.dist X.o y.val)
  exact ⟨1,R,fun _ => ⟨0,fun i φ b _ _ => ⟨0,by simp,by
    simp only [one_zpow,inv_one,map_one,one_mul]
    exact hR (Set.mem_range_self (X.pt σ b))⟩⟩⟩

namespace Line
variable {X σ} {H : Subgroup G} {χ : H →* Multiplicative ℤ} (L : X.Line σ H χ)
include L

lemma cover [H.FiniteIndex] {a : H} (ha : level χ a ≠ 0) :
    ∃ R, ∀ D : ℕ, ∃ C : ℕ, ∀ b, X.disp σ b ≤ D →
      ∃ j : ℤ, j.natAbs ≤ C ∧ X.disp σ ((a.val^j)⁻¹ * b) ≤ R := by
  obtain ⟨d,hd⟩ := X.coset_bound σ H
  obtain ⟨t,ht⟩ := L.onto (Multiplicative.ofAdd 1)
  have ht' : level χ t = 1 := congrArg Multiplicative.toAdd ht
  obtain ⟨B,hB⟩ := L.ker
  let m := (level χ a).natAbs
  refine ⟨B + m * X.disp σ t.val + d,fun D => ?_⟩
  obtain ⟨C,hC⟩ := X.lev_bound _ L.zero (D+d)
  refine ⟨C+m,fun b hb => ?_⟩
  obtain ⟨x,hx⟩ := hd b
  have he : X.disp σ x.val ≤ D+d := by
    have := (X.disp_mul σ b (x.val⁻¹*b)⁻¹).trans (Nat.add_le_add hb
      ((X.disp_inv _ _).le.trans hx))
    simpa using this
  let i := level χ x / level χ a
  let r := level χ x % level χ a
  have hr : r.natAbs ≤ m := by
    have h1 : 0 ≤ r := Int.emod_nonneg _ ha
    have h2 : r < |level χ a| := Int.emod_lt_abs _ ha
    rw [← Int.natCast_natAbs] at h2; unfold m; omega
  have hi : level χ x = i * level χ a + r := by
    unfold i r; rw [mul_comm,add_comm,Int.emod_add_mul_ediv]
  have hj : i.natAbs ≤ C+m := by
    have hc := hC x he
    have hm := Nat.le_mul_of_pos_right i.natAbs (Int.natAbs_pos.mpr ha)
    rw [← Int.natAbs_mul] at hm
    omega
  refine ⟨i,hj,?_⟩
  have hz := hB ((a^i)⁻¹*x*(t^r)⁻¹) (by
    simp only [lev_mul,lev_inv,lev_zpow,ht'];linarith)
  change X.disp σ ((a.val^i)⁻¹*x.val*(t.val^r)⁻¹) ≤ B at hz
  have hu := (X.disp_mul σ _ _).trans (Nat.add_le_add hz
    ((X.disp_zpow σ t.val r).trans (Nat.mul_le_mul_right _ hr)))
  rw [inv_mul_cancel_right] at hu
  have hv := (X.disp_mul σ _ _).trans (Nat.add_le_add hu hx)
  rwa [mul_assoc,mul_inv_cancel_left] at hv

lemma flat [H.FiniteIndex] : X.Flat σ := by
  obtain ⟨a,ha⟩ := L.pick
  obtain ⟨B,hB⟩ := L.ker
  obtain ⟨R,hR⟩ := L.cover ha.2.1
  refine ⟨a.val,R,fun D => ?_⟩
  obtain ⟨C,hC⟩ := hR (B+D)
  refine ⟨C,fun i φ b hp hb => ?_⟩
  let x : H := ⟨φ a.val,ha.1 φ⟩
  have hu := L.unit hp ha x rfl
  have hn : level χ x ≠ 0 := by
    let y : H := ⟨φ.symm a.val,ha.1 φ.symm⟩
    have he := L.scale_eq hp (show φ a.val = x.val from rfl)
      (show φ y.val = a.val by simp [y])
    intro hz; rw [hz,zero_mul] at he
    exact mul_ne_zero ha.2.1 ha.2.1 he.symm
  have hlo := ha.2.2 x (fun ψ => ha.1 (φ.trans ψ)) hn
  have hx : level χ x = level χ a ∨ level χ x = -level χ a := by omega
  have hex : ∃ j : ℤ, j.natAbs = i.natAbs ∧ level χ ((a^j)⁻¹*x^i) = 0 := by
    rcases hx with hx|hx
    · exact ⟨i,rfl,by simp [hx]⟩
    · exact ⟨-i,by simp,by simp [hx]⟩
  obtain ⟨j,hj,hj'⟩ := hex
  have hz : X.disp σ ((a.val^j)⁻¹*φ (a.val^i)) ≤ B := by
    rw [map_zpow]; exact hB _ hj'
  obtain ⟨l,hl,hk⟩ := hC _ ((X.disp_mul σ _ _).trans (Nat.add_le_add hz hb))
  refine ⟨j+l,(Int.natAbs_add_le _ _).trans (by omega),?_⟩
  rw [zpow_add,mul_inv_rev,mul_assoc]
  simpa only [mul_assoc] using hk

end Line
end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph
variable {V : Type} (X : Net V) {G : Type} [Group G] (σ : G →* Cubic.Aut X)

def turn (χ : G →* Multiplicative ℤ) (z : G) : χ.ker ≃* χ.ker where
  toFun x := ⟨z⁻¹ * x.val * z,(memK _ _).mpr (by
    rw [lev_mul,lev_mul,lev_inv,(memK _ _).mp x.property]; omega)⟩
  invFun x := ⟨z * x.val * z⁻¹,(memK _ _).mpr (by
    rw [lev_mul,lev_mul,lev_inv,(memK _ _).mp x.property]; omega)⟩
  left_inv x := by apply Subtype.ext; change z * (z⁻¹*x.val*z) * z⁻¹ = _; group
  right_inv x := by apply Subtype.ext; change z⁻¹ * (z*x.val*z⁻¹) * z = _; group
  map_mul' x y := by
    apply Subtype.ext
    change z⁻¹ * (x.val * y.val) * z = (z⁻¹*x.val*z)*(z⁻¹*y.val*z)
    group

lemma turn_ctrl (χ : G →* Multiplicative ℤ) (z : G) :
    X.ctrl (X.kernelAct σ χ) (turn χ z) := by
  refine ⟨2*X.disp σ z,fun x => ?_⟩
  change X.disp σ (z⁻¹ * x.val * z) ≤ X.disp σ x.val + 2*X.disp σ z
  have he := X.disp_mul σ z⁻¹ x.val
  rw [X.disp_inv] at he
  exact (X.disp_mul σ _ _).trans (by omega)

lemma rect {χ : G →* Multiplicative ℤ} (hs : X.Steps σ) (hh : X.kills σ χ)
    (t : G) (ht : level χ t = 1) (hf : X.Flat (X.kernelAct σ χ)) :
    ∃ (u : G) (R C : ℕ), ∀ a : G, ∃ i j : ℤ,
      i.natAbs ≤ C * (X.disp σ a + 1) ∧ j.natAbs ≤ C * (X.disp σ a + 1) ∧
      X.disp σ ((t^i*u^j)⁻¹*a) ≤ R := by
  obtain ⟨r,hr⟩ := hs
  obtain ⟨u,R,hu⟩ := hf
  obtain ⟨m,hm⟩ := X.lev_bound σ hh (R+r)
  obtain ⟨d,hd⟩ := hu (m * X.disp σ t + (R+r))
  let C := m+d
  refine ⟨u.val,R,C,hr (fun a n => ∃ i j : ℤ, i.natAbs ≤ C*n ∧ j.natAbs ≤ C*n ∧
    X.disp σ ((t^i*u.val^j)⁻¹*a) ≤ R) ⟨0,0,by simp,by simp,by simp⟩ ?_⟩
  rintro a b n hb ⟨i,j,hi,hj,ha⟩
  let e := ((t^i*u.val^j)⁻¹*a)*b
  have he : X.disp σ e ≤ R+r := (X.disp_mul σ _ _).trans (Nat.add_le_add ha hb)
  let w := level χ e
  have hw : w.natAbs ≤ m := hm e he
  let c : χ.ker := ⟨(t^w)⁻¹*e,(memK _ _).mpr (by simp [w,ht])⟩
  have hc : X.disp (X.kernelAct σ χ) c ≤ m * X.disp σ t + (R+r) := by
    change X.disp σ ((t^w)⁻¹*e) ≤ _
    apply (X.disp_mul σ _ _).trans
    rw [X.disp_inv]
    exact Nat.add_le_add ((X.disp_zpow σ t w).trans (Nat.mul_le_mul_right _ hw)) he
  obtain ⟨l,hl,hk⟩ := hd j (turn χ (t^w)) c (X.turn_ctrl σ _ _) hc
  refine ⟨i+w,l,?_,?_,?_⟩
  · rw [Nat.mul_succ]; exact (Int.natAbs_add_le i w).trans
      (Nat.add_le_add hi (hw.trans (Nat.le_add_right _ _)))
  · rw [Nat.mul_succ]; exact hl.trans (Nat.add_le_add hj (Nat.le_add_left _ _))
  · change X.disp σ ((u.val^l)⁻¹ * (((t^w)⁻¹ * u.val^j * t^w) * ((t^w)⁻¹ * e))) ≤ R at hk
    convert hk using 2
    unfold e
    rw [zpow_add]
    group

lemma quad (ht : ∃ d, ∀ x : V, ∃ a : G, X.G.dist (σ a X.o) x ≤ d)
    {χ : G →* Multiplicative ℤ} (hs : X.Steps σ) (hh : X.kills σ χ)
    {t : G} (ht' : level χ t = 1) (hf : X.Flat (X.kernelAct σ χ)) :
    ∃ A : ℝ, ∀ n : ℕ, X.vol n ≤ A * ((n:ℝ)+1)^2 := by
  obtain ⟨d,hd⟩ := ht
  obtain ⟨u,R,C,h⟩ := X.rect σ hs hh t ht' hf
  let M := C*(d+1)
  refine ⟨((2*(M:ℝ)+1)^2 * X.vol (R+d)),fun n => ?_⟩
  let q := M*(n+1)
  let S := Icc (-(q:ℤ)) (q:ℤ)
  let F (p : ℤ × ℤ) := X.B (σ (t^p.1*u^p.2) X.o) (R+d)
  have hsub : X.B X.o n ⊆ (S ×ˢ S).biUnion F := by
    intro x hx
    obtain ⟨a,ha⟩ := hd x
    obtain ⟨i,j,hi,hj,he⟩ := h a
    have hle : X.disp σ a ≤ n+d :=
      X.conn.dist_triangle.trans (Nat.add_le_add (X.memB.mp hx) (X.G.dist_comm.le.trans ha))
    have hq : C * (X.disp σ a + 1) ≤ q := by
      unfold q M; rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left C (by nlinarith)
    have hi' := hi.trans hq
    have hj' := hj.trans hq
    rw [X.disp_left] at he
    exact mem_biUnion.mpr ⟨(i,j),mem_product.mpr
      ⟨mem_Icc.mpr ⟨by dsimp;omega,by dsimp;omega⟩,
       mem_Icc.mpr ⟨by dsimp;omega,by dsimp;omega⟩⟩,
       X.memB.mpr (X.conn.dist_triangle.trans (Nat.add_le_add he ha))⟩
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hsub).trans card_biUnion_le)
  have he : S.card = 2*q+1 := by unfold S;rw [Int.card_Icc]; omega
  have hw (p : ℤ × ℤ) : ((F p).card:ℝ) = X.vol (R+d) := X.cardB _ _
  rw [Nat.cast_sum,sum_congr rfl (fun p _ => hw p),sum_const,nsmul_eq_mul,card_product,he] at hh
  refine hh.trans ?_
  unfold q
  push_cast
  have hv := X.vp (R+d)
  have hl : 2*((M:ℝ)*(n+1))+1 ≤ (2*(M:ℝ)+1)*(n+1) := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hl' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 2) hv.le
  linarith only [hl']

end Cubic.Net
end

/-
Transience excludes quadratic volume

For a long partial Green sum, the discrete Laplacian is degree times the
difference between a point mass and a late walk distribution. The latter
puts arbitrarily little mass in any prescribed ball. Thus every smaller
ball has outward flux at least half the degree. Cauchy-Schwarz and the
quadratic volume bound now force a fixed positive amount of energy on
each dyadic annulus. The total energy is bounded by the sum of return
probabilities, by summation by parts.
-/

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph OMA.S_arxiv_2106_03174 OMA.R_arxiv_2106_03174_R3 Filter Topology
variable {V : Type} (X : Net V)

def partialG (n : ℕ) (x : V) := ∑ i ∈ range n, X.p i x X.o

lemma partial_nn (n : ℕ) (x : V) : 0 ≤ X.partialG n x := sum_nonneg fun _ _ => X.pn _ _ _

lemma partial_zero {x : V} {n : ℕ} (h : x ∉ X.B X.o n) : X.partialG n x = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rw [X.sym, p]
  have he : {w : X.G.Walk X.o x | w.length = i} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro w hw
    apply h
    rw [X.memB]
    exact (X.G.dist_le w).trans ((show w.length = i from hw).le.trans (mem_range.mp hi).le)
  rw [he,Set.ncard_empty,Nat.cast_zero,zero_div]

lemma partial_lap (n : ℕ) (x : V) :
    X.lap (X.partialG n) x = X.d * ((if x = X.o then 1 else 0) - X.p n x X.o) := by
  have he : X.p 0 x X.o = if x = X.o then 1 else 0 := by rw [p,walk_ncard_zero]; simp
  unfold lap partialG
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,X.deg,sum_comm (s := X.N x)]
  simp_rw [X.step,← mul_sum,← mul_sub]
  have hh := sum_range_sub' (fun i => X.p i x X.o) n
  rw [sum_sub_distrib,he] at hh
  congr 1

lemma energy_bdy (S : Finset V) (f : V → ℝ) (hz : ∀ x ∉ S, f x = 0) :
    ∑ x ∈ S, X.en f x ≤ 2 * ∑ x ∈ S, f x * X.lap f x := by
  let F (x y : V) := f x * (f x - f y)
  have he (x y : V) : ‖f x - f y‖^2 = F x y + (if y ∈ S then F y x else 0) := by
    rw [Real.norm_eq_abs, sq_abs]
    unfold F
    split
    · ring
    · rename_i hy
      rw [hz y hy]
      ring
  have ht : ∀ x y, (if y ∈ S then F x y else 0) ≤ F x y := by
    intro x y
    split
    · exact le_rfl
    · rename_i hy
      unfold F
      rw [hz y hy,sub_zero]
      exact mul_self_nonneg _
  simp only [en,he,sum_add_distrib,← X.swap S F]
  have heq : (∑ x ∈ S, f x * X.lap f x) = ∑ x ∈ S, ∑ y ∈ X.N x, F x y := by
    simp only [lap,mul_sum,F]
  rw [heq,two_mul]
  exact add_le_add le_rfl (sum_le_sum fun x _ => sum_le_sum fun y _ => ht x y)

lemma energy_le (hs : Summable (retProb X.G X.o)) (n : ℕ) (U : Finset V) :
    ∑ x ∈ U, X.en (X.partialG n) x ≤ 2 * (X.d * ∑' i, retProb X.G X.o i) := by
  let S := U ∪ X.B X.o n
  have ho : X.o ∈ S := mem_union_right _ (X.memB.mpr (by simp))
  refine (sum_le_sum_of_subset_of_nonneg (show U ⊆ S from subset_union_left)
    (fun x _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  refine (X.energy_bdy S _ (fun _ hx => X.partial_zero (fun he => hx (mem_union_right _ he)))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans (b := ∑ x ∈ S, if x = X.o then X.d * X.partialG n x else 0) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    rw [X.partial_lap]
    have ht := mul_nonneg (X.partial_nn n x) (mul_nonneg X.dp.le (X.pn n x X.o))
    split <;> linarith only [ht]
  rw [sum_ite_eq',if_pos ho]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum (range n)
    (fun i _ => X.pn i X.o X.o)) X.dp.le

end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph OMA.S_arxiv_2106_03174 Filter Topology
variable {V : Type} (X : Net V)

lemma prob_zero (hs : Summable (retProb X.G X.o)) (x : V) :
    Tendsto (fun n => X.p n x X.o) atTop (𝓝 0) := by
  have hu : Tendsto X.u atTop (𝓝 0) :=
    hs.tendsto_atTop_zero.comp (tendsto_atTop_mono (f := id)
      (show ∀ i : ℕ, i ≤ 2*i by intro i;omega) tendsto_id)
  have hh := hu.sqrt
  rw [Real.sqrt_zero] at hh
  apply squeeze_zero (fun n => X.pn _ _ _) _ hh
  intro n
  apply Real.le_sqrt_of_sq_le
  rw [← X.dot_self n x (insert X.o (X.B x n)) (subset_insert _ _)]
  exact single_le_sum (f := fun z => X.p n x z ^ 2) (fun _ _ => sq_nonneg _)
    (mem_insert_self _ _)

def FlowOut (f : V → ℝ) (r : ℕ) := X.d / 2 ≤ ∑ x ∈ X.B X.o r, X.lap f x

lemma large_flux (hs : Summable (retProb X.G X.o)) (R : ℕ) :
    ∃ n, ∀ r ≤ R, X.FlowOut (X.partialG n) r := by
  have ht := tendsto_finsetSum (X.B X.o R) (fun x _ => X.prob_zero hs x)
  simp only [sum_const_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)).exists
  refine ⟨n,fun r hr => ?_⟩
  have hm : (∑ x ∈ X.B X.o r, X.p n x X.o) ≤ 1/2 :=
    (sum_le_sum_of_subset_of_nonneg (X.monoB _ hr) (fun x _ _ => X.pn _ _ _)).trans hn.le
  unfold FlowOut
  simp_rw [X.partial_lap,← mul_sum,sum_sub_distrib, sum_ite_eq', if_pos (X.memB.mpr (by simp : X.G.dist X.o X.o ≤ r))]
  linarith only [mul_le_mul_of_nonneg_left hm X.dp.le]

def grad1 (f : V → ℝ) (x : V) := ∑ y ∈ X.N x, |f x - f y|
def variation (f : V → ℝ) (r : ℕ) := ∑ x ∈ X.B X.o r, X.grad1 f x

lemma boundary_sum (S : Finset V) (f : V → ℝ) :
    ∑ x ∈ S, X.lap f x = ∑ x ∈ S, ∑ y ∈ X.N x, if y ∈ S then 0 else f x - f y := by
  have he (x y : V) : f x - f y =
      (if y ∈ S then f x - f y else 0) + (if y ∈ S then 0 else f x - f y) := by
    split <;> simp
  have hswap := X.swap S (fun x y => f x - f y)
  simp_rw [show ∀ x y, (if y ∈ S then f y - f x else 0) =
    -(if y ∈ S then f x - f y else 0) from fun x y => by split <;> ring, sum_neg_distrib] at hswap
  unfold lap
  conv_lhs =>
    enter [2,x,2,y]
    rw [he x y]
  simp only [sum_add_distrib]
  linarith only [hswap]

lemma variation_step (f : V → ℝ) (r : ℕ) (h : X.FlowOut f (r+1)) :
    X.variation f r + X.d / 2 ≤ X.variation f (r+1) := by
  unfold FlowOut at h
  rw [X.boundary_sum] at h
  let S := X.B X.o r
  let T := X.B X.o (r+1)
  have hst : S ⊆ T := X.monoB _ (Nat.le_succ r)
  have he : X.variation f r = ∑ x ∈ T, if x ∈ S then X.grad1 f x else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hst]
    rfl
  rw [he]
  refine (add_le_add le_rfl h).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ S
  · rw [if_pos hx,add_le_iff_nonpos_right]
    refine sum_nonpos fun y hy => ?_
    rw [if_pos (X.memB.mpr (X.conn.dist_triangle.trans (Nat.add_le_add
      (X.memB.mp hx) (dist_eq_one_iff_adj.mpr (X.memN.mp hy)).le)))]
  rw [if_neg hx,zero_add]
  refine sum_le_sum fun y _ => ?_
  split
  · exact abs_nonneg _
  · exact le_abs_self _

end Cubic.Net
end

noncomputable section
namespace Cubic.Net
open Classical Finset SimpleGraph OMA.S_arxiv_2106_03174
variable {V : Type} (X : Net V)

lemma sum_square (S : Finset V) (f : V → ℝ) :
    (∑ x ∈ S, f x)^2 ≤ (S.card:ℝ) * ∑ x ∈ S, (f x)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) f

lemma variation_sq (f : V → ℝ) (S : Finset V) :
    (∑ x ∈ S, X.grad1 f x)^2 ≤ (S.card:ℝ) * (X.d * ∑ x ∈ S, X.en f x) := by
  refine (sum_square S (X.grad1 f)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h := sum_square (X.N x) (fun y => |f x-f y|)
  rw [X.deg] at h
  simpa only [en,grad1,Real.norm_eq_abs] using h

lemma variation_dist (f : V → ℝ) (r k : ℕ) (h : ∀ n ≤ r+k, X.FlowOut f n) :
    X.variation f r + (k:ℝ)*(X.d/2) ≤ X.variation f (r+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := ih (fun n hn => h n (by omega))
    rw [Nat.cast_succ, Nat.add_succ]
    linarith only [ht, X.variation_step f (r+k) (h (r+k+1) le_rfl)]

lemma en_nonneg (f : V → ℝ) (x : V) : 0 ≤ X.en f x := sum_nonneg fun _ _ => sq_nonneg _

lemma annulus (f : V → ℝ) (r : ℕ) (hr : 0 < r) (h : ∀ n ≤ r+r, X.FlowOut f n)
    {C : ℝ} (hc : 0 ≤ C) (hv : ∀ n : ℕ, X.vol n ≤ C * ((n:ℝ)+1)^2) :
    X.d ≤ 36*C*∑ x ∈ X.B X.o (r+r) \ X.B X.o r, X.en f x := by
  let S := X.B X.o (r+r) \ X.B X.o r
  have hs : ((S.card):ℝ) ≤ 9*C*(r:ℝ)^2 := by
    have h1 : (S.card:ℝ) ≤ X.vol (r+r) := Nat.cast_le.mpr (card_le_card sdiff_subset)
    have h2 : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    refine h1.trans ((hv (r+r)).trans ?_)
    rw [Nat.cast_add]
    have ht : ((r:ℝ)+r+1)^2 ≤ 9*(r:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left ht hc]
  have hl : (r:ℝ)*(X.d/2) ≤ ∑ x ∈ S, X.grad1 f x := by
    have he := X.variation_dist f r r h
    unfold S
    rw [sum_sdiff_eq_sub (X.monoB X.o (by omega : r ≤ r+r))]
    unfold variation at he
    linarith only [he]
  have hd := X.dp
  have hu := (pow_le_pow_left₀ (by positivity) hl 2).trans ((X.variation_sq f S).trans
    (mul_le_mul_of_nonneg_right hs (mul_nonneg hd.le (sum_nonneg fun _ _ => X.en_nonneg f _))))
  apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ)^2*X.d by positivity)
  change _ ≤ _ * (36*C*∑ x ∈ S, X.en f x)
  linarith only [hu]

lemma annuli (f : V → ℝ) (m : ℕ) (h : ∀ n ≤ 2^m, X.FlowOut f n)
    {C : ℝ} (hc : 0 ≤ C) (hv : ∀ n : ℕ, X.vol n ≤ C * ((n:ℝ)+1)^2) :
    (m:ℝ)*X.d ≤ 36*C*∑ x ∈ X.B X.o (2^m), X.en f x := by
  induction m with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => X.en_nonneg f _)
  | succ m ih =>
    rw [pow_succ',two_mul] at h ⊢
    have h1 := ih (fun n hn => h n (by omega))
    have h2 := X.annulus f (2^m) (by positivity) h hc hv
    rw [sum_sdiff_eq_sub (X.monoB _ (Nat.le_add_right (2^m) (2^m)))] at h2
    rw [Nat.cast_succ]
    linarith only [h1,h2]

lemma noQuad (hs : Summable (retProb X.G X.o)) {C : ℝ}
    (h : ∀ n : ℕ, X.vol n ≤ C * ((n:ℝ)+1)^2) : False := by
  have hc : 0 ≤ C := by simpa using (X.vp 0).le.trans (h 0)
  obtain ⟨m,hm⟩ := exists_nat_gt (72*C*(∑' i, retProb X.G X.o i))
  obtain ⟨n,hn⟩ := X.large_flux hs (2^m)
  have he := (X.annuli (X.partialG n) m hn hc h).trans
    (mul_le_mul_of_nonneg_left (X.energy_le hs n _) (by positivity))
  linarith only [he,mul_lt_mul_of_pos_right hm X.dp]

end Cubic.Net
end

/-
Extracting a virtual character

An infinite linear image in the plane would give a nonidentity rotation
arbitrarily close to the identity. Commutation with a translation would
then multiply its vector by a similarity of ratio less than 1/128.
At each scale we add one of 27 multiples of a fixed translation. The
smaller terms cannot cancel a change of digit, and the displacement
cost grows by at most a factor of two plus a fixed constant. This gives
cubic growth. Consequently the linear kernel has finite index. Its
translation image is a nonzero finitely generated subgroup of a real
vector space, so projection onto a basis coordinate gives a surjection
to the integers which vanishes on the vertex stabilizer.
-/

noncomputable section
namespace Cubic
open Classical Finset
variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure OrbitData (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  R : G →* (E ≃ₗᵢ[ℝ] E)
  b : G → E
  act : ∀ g h, b (g*h) = R g (b h) + b g
  large : ∀ k : ℝ, ∃ g, k < ‖b g‖
  L : G → ℕ
  id : L 1 = 0
  mul : ∀ g h, L (g*h) ≤ L g + L h
  inv : ∀ g, L g⁻¹ = L g
  pow : ∀ g n, L (g^n) ≤ n * L g

def Spin (R : G →* (E ≃ₗᵢ[ℝ] E)) (r : G) (α : ℝ) : Prop :=
  (∀ x, ‖R r x - x‖ = α*‖x‖) ∧ ∀ g, R r * R g = R g * R r ∨ R r * R g = R g * (R r)⁻¹

namespace OrbitData
variable (O : OrbitData G E)

lemma base : O.b 1 = 0 := by
  have ht := O.act 1 1
  simpa using ht.symm

lemma neg (g : G) : O.R g (O.b g⁻¹) = -O.b g := by
  apply eq_neg_of_add_eq_zero_left
  rw [← O.act,mul_inv_cancel,O.base]

lemma neg_norm (g : G) : ‖O.b g⁻¹‖ = ‖O.b g‖ := by
  rw [← (O.R g).norm_map (O.b g⁻¹),O.neg,norm_neg]

lemma same (g h : G) (he : O.R g = O.R h) : O.b (g*h⁻¹) = O.b g - O.b h := by
  rw [O.act,he,O.neg,sub_eq_add_neg,add_comm]

lemma move {r : G} {α : ℝ} (h : Spin O.R r α) (hp : 0 < α) :
    ∃ u, O.R u = 1 ∧ O.b u ≠ 0 := by
  obtain ⟨g,hg⟩ := O.large (2*‖O.b r‖/α)
  have he : ∃ s, O.R r * O.R g = O.R g * O.R s ∧ ‖O.b s‖ = ‖O.b r‖ := by
    rcases h.2 g with h1 | h1
    · exact ⟨r,h1,rfl⟩
    · exact ⟨r⁻¹,by rw [map_inv]; exact h1,O.neg_norm r⟩
  obtain ⟨s,hs,hn⟩ := he
  have he' : O.R (r*g) = O.R (g*s) := by rw [map_mul,map_mul,hs]
  refine ⟨r*g*(g*s)⁻¹,by rw [map_mul,map_inv,he',mul_inv_cancel],?_⟩
  rw [O.same _ _ he',sub_ne_zero]
  intro hb
  rw [O.act,O.act] at hb
  have heq : O.R r (O.b g) - O.b g = O.R g (O.b s) - O.b r := by
    exact sub_eq_sub_iff_add_eq_add.mpr hb
  have ht := norm_sub_le (O.R g (O.b s)) (O.b r)
  rw [← heq,h.1,(O.R g).norm_map,hn] at ht
  linarith only [ht,(div_lt_iff₀ hp).mp hg]

lemma trans_pow {u : G} (hu : O.R u = 1) (n : ℕ) : O.b (u^n) = n • O.b u := by
  induction n with
  | zero => simp [O.base]
  | succ n ih =>
    rw [pow_succ',O.act,hu,ih,succ_nsmul]
    rfl

def commStep (r t : G) := r*t*r⁻¹*t⁻¹

lemma comm_rot {t : G} (ht : O.R t = 1) (r : G) : O.R (commStep r t) = 1 := by
  simp [commStep,ht]

lemma comm_shift {t : G} (ht : O.R t = 1) (r : G) :
    O.b (commStep r t) = O.R r (O.b t) - O.b t := by
  have ht' : O.R (r*t*r⁻¹) = O.R t := by simp [ht]
  unfold commStep
  rw [O.same _ _ ht',O.act,O.act,map_mul,ht,mul_one,O.neg]
  abel

def digit (u r t : G) (j : Fin 27) := u^j.val * commStep r t

lemma digit_shift {u t : G} (hu : O.R u = 1) (r : G) (ht : O.R t = 1) (j : Fin 27) :
    O.b (digit u r t j) = O.R r (O.b t) - O.b t + j.val • O.b u := by
  rw [digit,O.act,map_pow,hu,one_pow,O.comm_shift ht,O.trans_pow hu]
  rfl

lemma digit_cost (u r t : G) (j : Fin 27) :
    O.L (digit u r t j) ≤ 27*O.L u + 2*O.L r + 2*O.L t := by
  have h1 := O.mul (u^j.val) (commStep r t)
  have h2 := O.mul (r*t*r⁻¹) t⁻¹
  have h3 := O.mul (r*t) r⁻¹
  rw [O.inv] at h2 h3
  have h4 := (O.pow u j.val).trans (Nat.mul_le_mul_right _ j.isLt.le)
  unfold digit
  unfold commStep at h1 ⊢
  have := O.mul r t
  omega

end OrbitData
end Cubic
end

noncomputable section
namespace Cubic.OrbitData
open Classical Finset
variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma digit_norm (x : E) (n : ℕ) : ‖n • x‖ = (n:ℝ) * ‖x‖ := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]

lemma separate {x y v : E} (hv : 0 < ‖v‖) (hx : ‖x‖ ≤ ‖v‖ / 4)
    (hy : ‖y‖ ≤ ‖v‖ / 4) {i j : ℕ} (he : x + i • v = y + j • v) :
    i = j := by
  have ht : ‖i • v - j • v‖ ≤ ‖y‖+‖x‖ := by
    rw [show i • v - j • v = y - x by
      rw [sub_eq_sub_iff_add_eq_add,add_comm (i • v)]; exact he]
    exact norm_sub_le _ _
  have hs := abs_norm_sub_norm_le (i • v) (j • v)
  rw [digit_norm,digit_norm] at hs
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have hn : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast h
    linarith only [(abs_le.mp hs).1,ht,hx,hy,hv,mul_le_mul_of_nonneg_right hn hv.le]
  · have hn : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast h
    linarith only [(abs_le.mp hs).2,ht,hx,hy,hv,mul_le_mul_of_nonneg_right hn hv.le]

variable {O : OrbitData G E} {r u : G} {α : ℝ}

lemma tiny (hs : Spin O.R r α) (hp : 0 < α) (ha : α < 1/128) {t : G}
    (ht : ‖O.b t‖ ≤ 32*‖O.b u‖) : ‖O.R r (O.b t) - O.b t‖ ≤ ‖O.b u‖/4 := by
  rw [hs.1]
  linarith only [
    mul_le_mul_of_nonneg_left ht hp.le,mul_le_mul_of_nonneg_right ha.le (norm_nonneg (O.b u))]

lemma digit_unique (hs : Spin O.R r α) (hp : 0 < α) (ha : α < 1/128)
    (hu : O.R u = 1) (hv : O.b u ≠ 0) {t w : G} {i j : Fin 27}
    (ht : O.R t = 1) (hw : O.R w = 1)
    (ht' : ‖O.b t‖ ≤ 32*‖O.b u‖) (hw' : ‖O.b w‖ ≤ 32*‖O.b u‖)
    (e : O.b (digit u r t i) = O.b (digit u r w j)) : i = j ∧ O.b t = O.b w := by
  rw [O.digit_shift hu r ht,O.digit_shift hu r hw] at e
  have hij : i = j := Fin.ext (separate (norm_pos_iff.mpr hv)
    (tiny hs hp ha ht') (tiny hs hp ha hw') e)
  subst j
  have h1 := add_right_cancel e
  have h0 : O.R r (O.b t - O.b w) - (O.b t - O.b w) = 0 := by
    rw [map_sub,show O.R r (O.b t) - O.R r (O.b w) - (O.b t - O.b w) =
      (O.R r (O.b t)-O.b t) - (O.R r (O.b w)-O.b w) by abel,h1,sub_self]
  have hn := hs.1 (O.b t-O.b w)
  rw [h0,norm_zero] at hn
  exact ⟨rfl,sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hn.symm).resolve_left hp.ne'))⟩

def Packed (O : OrbitData G E) (m n : ℕ) (D : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (t : I → G), (n+1)^3 ≤ Fintype.card I ∧
    (∀ i, O.R (t i) = 1) ∧ (∀ i, O.L (t i) ≤ m*n) ∧
    (∀ i, ‖O.b (t i)‖ ≤ D) ∧ Function.Injective (fun i => O.b (t i))

lemma packing (hs : Spin O.R r α) (hp : 0 < α) (ha : α < 1/128)
    (hu : O.R u = 1) (hv : O.b u ≠ 0) (n : ℕ) :
    O.Packed (27*O.L u + 2*O.L r) n (32*‖O.b u‖) := by
  let m := 27*O.L u + 2*O.L r
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨Unit,inferInstance,fun _ => 1,by simp,fun _ => map_one _,fun _ => by simp [O.id],
        fun _ => by rw [O.base,norm_zero]; positivity,Function.injective_of_subsingleton _⟩
    let k := (n-1)/2
    obtain ⟨I,hI,t,hc,ht,hL,hv',hi⟩ := ih k (by unfold k;omega)
    let f (p : Fin 27 × I) := digit u r (t p.2) p.1
    refine ⟨Fin 27 × I,inferInstance,f,?_,?_,?_,?_,?_⟩
    · rw [Fintype.card_prod,Fintype.card_fin]
      have hk : n+1 ≤ 3*(k+1) := by unfold k;omega
      exact (Nat.pow_le_pow_left hk 3).trans (by rw [mul_pow];exact Nat.mul_le_mul_left 27 hc)
    · rintro ⟨j,i⟩
      simp only [f,digit,map_mul,map_pow,hu,one_pow,O.comm_rot (ht i),mul_one]
    · rintro ⟨j,i⟩
      refine (O.digit_cost u r (t i) j).trans ?_
      change m+2*O.L (t i) ≤ m*n
      have hl : O.L (t i) ≤ m*k := hL i
      have hnk : 1+2*k ≤ n := by unfold k;omega
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hl) _).trans
        (by rw [show m + 2*(m*k) = m*(1+2*k) by ring]; exact Nat.mul_le_mul_left _ hnk)
    · rintro ⟨j,i⟩
      unfold f
      rw [O.digit_shift hu r (ht i)]
      refine (norm_add_le _ _).trans ?_
      rw [digit_norm]
      have hj : (j.val : ℝ) ≤ 27 := by exact_mod_cast j.isLt.le
      linarith only [tiny hs hp ha (hv' i),mul_le_mul_of_nonneg_right hj (norm_nonneg (O.b u)),
        norm_nonneg (O.b u)]
    · rintro ⟨j,i⟩ ⟨l,k⟩ e
      obtain ⟨hj,hi'⟩ := digit_unique hs hp ha hu hv (ht i) (ht k) (hv' i) (hv' k) e
      exact Prod.ext hj (hi hi')

end Cubic.OrbitData
end

noncomputable section
namespace Cubic
open Classical Complex Module
open scoped ComplexConjugate

lemma nearby_units {S : Set ℂ} (hi : S.Infinite) (hn : ∀ a ∈ S, ‖a‖ = 1) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ‖a-b‖ < 1/128 := by
  obtain ⟨T,hT,ht⟩ := Metric.totallyBounded_iff.mp
    (isCompact_sphere (0:ℂ) 1).totallyBounded (1/256) (by norm_num)
  by_contra! he
  apply hi
  apply Set.Finite.subset (s := ⋃ y ∈ T, (S ∩ Metric.ball y (1/256))) ?_ ?_
  · apply hT.biUnion
    intro y _
    apply Set.Subsingleton.finite
    rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩
    by_contra h
    have h1 := he a ha b hb h
    rw [← dist_eq_norm] at h1
    have h2 := Metric.mem_ball.mp ha'
    have h3 := Metric.mem_ball.mp hb'
    linarith only [h1,h2,h3,dist_triangle_right a b y]
  · intro a ha
    have hs : a ∈ Metric.sphere (0:ℂ) 1 := by simpa using hn a ha
    obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp (ht hs)
    exact Set.mem_iUnion₂.mpr ⟨y,hy,ha,he⟩

variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (R : G →* (E ≃ₗᵢ[ℝ] E)) (e : E ≃ₗᵢ[ℝ] ℂ)

def planeSet (f : ℂ → ℂ) : Set ℂ :=
  {a | ‖a‖ = 1 ∧ ∃ g, ∀ x, e (R g x) = a * f (e x)}

lemma forms (g : G) : ∃ a : ℂ, ‖a‖ = 1 ∧
    ((∀ x, e (R g x) = a * e x) ∨ (∀ x, e (R g x) = a * conj (e x))) := by
  let L := (e.symm.trans (R g)).trans e
  have ht (x : E) : e (R g x) = L (e x) := by simp [L]
  obtain ⟨a,ha⟩ := linear_isometry_complex L
  refine ⟨a,Circle.norm_coe a,?_⟩
  rcases ha with ha|ha
  · exact Or.inl fun x => by rw [ht x,ha,rotation_apply]
  · exact Or.inr fun x => by rw [ht x,ha]; simp

lemma forms_infinite (hi : (Set.range R).Infinite) :
    ∃ f, (planeSet R e f).Infinite := by
  by_contra! hall
  have fin (f : ℂ → ℂ) :
      {L : E ≃ₗᵢ[ℝ] E | ∃ a ∈ planeSet R e f, ∀ x, e (L x) = a * f (e x)}.Finite := by
    let S (a : ℂ) := {L : E ≃ₗᵢ[ℝ] E | ∀ x, e (L x) = a * f (e x)}
    have hS (a : ℂ) : (S a).Subsingleton := by
      intro L hL M hM
      exact LinearIsometryEquiv.ext fun x => e.injective ((hL x).trans (hM x).symm)
    exact ((hall f).biUnion fun a _ => (hS a).finite).subset fun L h =>
      by obtain ⟨a,ha,hL⟩ := h; exact Set.mem_iUnion₂.mpr ⟨a,ha,hL⟩
  apply hi
  apply ((fin id).union (fin (fun z => conj z))).subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨a,ha,hg|hg⟩ := forms R e g
  · exact Or.inl ⟨a,⟨ha,g,hg⟩,hg⟩
  · exact Or.inr ⟨a,⟨ha,g,hg⟩,hg⟩

lemma close_rotation (hi : (Set.range R).Infinite) :
    ∃ r a, ‖a‖ = 1 ∧ 0 < ‖a-1‖ ∧ ‖a-1‖ < 1/128 ∧ ∀ x, e (R r x) = a * e x := by
  obtain ⟨f,hf⟩ := forms_infinite R e hi
  obtain ⟨a,⟨ha,g,hg⟩,b,⟨hb,h,hh⟩,hne,hlt⟩ := nearby_units hf (fun _ hu => hu.1)
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb];norm_num)
  have hn : ‖a/b-1‖ = ‖a-b‖ := by rw [div_sub_one hb0,norm_div,hb,div_one]
  refine ⟨g*h⁻¹,a/b,by rw [norm_div,ha,hb,div_one],
    by rw [hn]; exact norm_pos_iff.mpr (sub_ne_zero.mpr hne),by rwa [hn],?_⟩
  intro x
  obtain ⟨y,rfl⟩ := (R h).surjective x
  change e ((R (g*h⁻¹) * R h) y) = _
  rw [← map_mul, inv_mul_cancel_right,hg,hh]
  field_simp

end Cubic
end

noncomputable section
namespace Cubic
open Classical Complex Module
open scoped ComplexConjugate
variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (R : G →* (E ≃ₗᵢ[ℝ] E))

lemma line_finite (h : finrank ℝ E = 1) : (Set.range R).Finite := by
  obtain ⟨v,hv,hspan⟩ := finrank_eq_one_iff'.mp h
  apply Set.Finite.of_injOn (f := fun A : E ≃ₗᵢ[ℝ] E => A v) (t := {v,-v}) _ _
    (Set.finite_singleton _ |>.insert _)
  · intro A _
    obtain ⟨a,ha⟩ := hspan (A v)
    have he : ‖a‖ * ‖v‖ = 1 * ‖v‖ := by rw [← norm_smul,ha,A.norm_map,one_mul]
    have hh := mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) he
    change A v ∈ ({v,-v} : Set E)
    rw [← ha]
    rw [Real.norm_eq_abs] at hh
    rcases eq_or_eq_neg_of_abs_eq (show |a| = |(1:ℝ)| by simpa using hh) with h|h
    · simp [h]
    · simp [h]
  · intro A _ B _ e
    apply LinearIsometryEquiv.ext
    intro x
    obtain ⟨a,rfl⟩ := hspan x
    rw [map_smul,map_smul,show A v = B v from e]

lemma small_spin [FiniteDimensional ℝ E] (hd : finrank ℝ E ≤ 2)
    (hi : (Set.range R).Infinite) :
    ∃ r α, 0 < α ∧ α < 1/128 ∧ Spin R r α := by
  have hd' : finrank ℝ E = 2 := by
    by_cases h0 : finrank ℝ E = 0
    · have := finrank_zero_iff.mp h0
      exact False.elim (hi (Set.Subsingleton.finite (fun _ _ _ _ =>
        LinearIsometryEquiv.ext fun _ => Subsingleton.elim _ _)))
    by_cases h1 : finrank ℝ E = 1
    · exact False.elim (hi (line_finite R h1))
    omega
  let e := (stdOrthonormalBasis ℝ E).equiv (stdOrthonormalBasis ℝ ℂ)
    (finCongr (hd'.trans finrank_real_complex.symm))
  obtain ⟨r,a,ha,hp,ha',he⟩ := close_rotation R e hi
  refine ⟨r,‖a-1‖,hp,ha',?_,?_⟩
  · intro x
    rw [← e.norm_map (R r x - x),map_sub,he,← sub_one_mul,norm_mul,e.norm_map]
  intro g
  obtain ⟨b,_,hg|hg⟩ := forms R e g
  · left
    apply LinearIsometryEquiv.ext
    intro x
    apply e.injective
    change e (R r (R g x)) = e (R g (R r x))
    rw [he,hg,hg,he,mul_left_comm]
  · right
    apply eq_mul_inv_of_mul_eq
    apply LinearIsometryEquiv.ext
    intro x
    apply e.injective
    change e (R r (R g (R r x))) = e (R g x)
    have hh : conj a * a = 1 := by rw [Complex.conj_mul',ha]; norm_num
    rw [he,hg,he,hg,map_mul,show a*(b*(conj a * conj (e x))) =
      (conj a * a) * (b*conj (e x)) by ring, hh,one_mul]

end Cubic
end

noncomputable section
namespace Cubic.Model
open Classical Finset Module
variable {V E G : Type} {X : Net V} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] (A : Model X E)

lemma large_image (k : ℝ) : ∃ x, k < ‖A.f x‖ := by
  obtain ⟨D,n,hd,hn,h⟩ := A.net
  have hex : ∃ x, A.f x ≠ 0 := by
    by_contra! he
    have heq := X.unit_energy A.h.1 X.o
    simp [Net.en,he] at heq
  obtain ⟨x,hx⟩ := hex
  obtain ⟨j,hj⟩ := exists_nat_gt ((k+D)/‖A.f x‖)
  let v := j • A.f x
  have hv : k+D < ‖v‖ := by
    rw [OrbitData.digit_norm]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hx)).mp hj
  obtain ⟨m,hm⟩ := exists_nat_gt (‖v‖*(2*n))
  have hm' := (lt_div_iff₀ (by positivity : 0 < 2*(n:ℝ))).mpr hm
  obtain ⟨y,_,hy⟩ := h m v (by linarith)
  exact ⟨y,by linarith only [hv,hy,norm_sub_norm_le v (A.f y)]⟩

variable (σ : G →* Aut X) (ht : ∀ x, ∃ g, σ g X.o = x)

def orbitData (ht : ∀ x, ∃ g, σ g X.o = x) : OrbitData G E where
  R := A.ρ.comp σ
  b g := A.f (σ g X.o)
  act g h := by rw [map_mul,RelIso.mul_apply,A.aff]; rfl
  large k := by
    obtain ⟨x,hx⟩ := A.large_image k
    obtain ⟨g,rfl⟩ := ht x
    exact ⟨g,hx⟩
  L := X.disp σ
  id := X.disp_one σ
  mul := X.disp_mul σ
  inv := X.disp_inv σ
  pow := X.disp_pow σ

include ht in
lemma finite_rotation (hw : ¬ X.Lower 3) (hdim : finrank ℝ E ≤ 2) :
    (Set.range (A.ρ.comp σ)).Finite := by
  let O := A.orbitData σ ht
  by_contra hi
  obtain ⟨r,α,hp,ha,hs⟩ := small_spin O.R hdim hi
  obtain ⟨u,hu,hv⟩ := O.move hs hp
  apply hw
  apply X.lower_of 3 (27*O.L u + 2*O.L r)
  intro n
  obtain ⟨I,hi,t,hc,_,hl,_,hin⟩ := OrbitData.packing hs hp ha hu hv n
  let S := X.B X.o ((27*O.L u + 2*O.L r)*n)
  let f (i : I) : S := ⟨σ (t i) X.o,X.memB.mpr (hl i)⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact hin (congrArg (fun y : S => A.f y) hij)
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at hcard
  unfold Net.vol
  exact_mod_cast hc.trans hcard

end Cubic.Model
end

noncomputable section
namespace Cubic
open Classical Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma int_image (M : AddSubgroup E) (h : M.FG) (hn : ∃ x ∈ M, x ≠ 0) :
    ∃ f : M →+ ℤ, Function.Surjective f := by
  obtain ⟨x,hx,h0⟩ := hn
  have : Nontrivial M := ⟨⟨⟨x,hx⟩,0,fun e => h0 (congrArg Subtype.val e)⟩⟩
  have : AddGroup.FG M := (AddGroup.fg_iff_addSubgroup_fg M).mpr h
  have : Module.Finite ℤ M := inferInstance
  have : IsTorsionFree ℤ M := by
    apply IsTorsionFree.of_smul_eq_zero
    intro n y he
    have ht : (n:ℝ) • (y:E) = 0 := by
      rw [Int.cast_smul_eq_zsmul]
      exact congrArg Subtype.val he
    exact (smul_eq_zero.mp ht).imp (by simp) (fun h => Subtype.ext h)
  have : Module.Free ℤ M := inferInstance
  let B := Free.chooseBasis ℤ M
  let i := Classical.arbitrary (Free.ChooseBasisIndex ℤ M)
  refine ⟨(B.coord i).toAddMonoidHom, fun n => ⟨n • B i, ?_⟩⟩
  simp [Basis.coord_apply]

end Cubic
end

noncomputable section
namespace Cubic
open Classical Finset Module
variable {V E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {X : Net V} (A : Model X E) (σ : G →* Aut X) (ht : ∀ x, ∃ g, σ g X.o = x)
    (H : Subgroup G) [H.FiniteIndex]
    (f : Additive H →+ E) (hf : ∀ h : H, f (Additive.ofMul h) = A.f (σ h.val X.o))

include ht hf in
lemma transl_fg : f.range.FG := by
  obtain ⟨R,hR⟩ := X.coarse_induction σ ht H
  let S := (f.range : Set E) ∩ (A.f '' (X.B X.o R : Set V))
  have hfin : S.Finite := ((X.B X.o R).finite_toSet.image A.f).subset Set.inter_subset_right
  refine (AddSubgroup.fg_iff _).mpr ⟨S,le_antisymm (by rw [AddSubgroup.closure_le]; exact
    (show S ⊆ (f.range : Set E) from Set.inter_subset_left)) ?_,hfin⟩
  let P (h : H) (_ : ℕ) := f (Additive.ofMul h) ∈ AddSubgroup.closure S
  have he : P 1 0 := by
    change f 0 ∈ _
    rw [map_zero]
    exact AddSubgroup.zero_mem _
  have step (a b : H) (i : ℕ) (hb : X.disp σ b.val ≤ R) (ha : P a i) :
      P (a*b) (i+1) := by
    change f (Additive.ofMul a + Additive.ofMul b) ∈ _
    rw [map_add]
    apply AddSubgroup.add_mem _ ha
    apply AddSubgroup.subset_closure
    exact ⟨⟨_,rfl⟩,σ b.val X.o,X.memB.mpr hb,(hf b).symm⟩
  rintro _ ⟨g,rfl⟩
  exact hR P he step g.toMul

variable [FiniteDimensional ℝ E]

include ht hf in
lemma transl_nontriv : ∃ x ∈ f.range, x ≠ 0 := by
  obtain ⟨R,hR⟩ := X.coset_bound σ H
  obtain ⟨x,hx⟩ := A.large_image R
  obtain ⟨g,rfl⟩ := ht x
  obtain ⟨h,hh⟩ := hR g
  refine ⟨f (Additive.ofMul h),⟨_,rfl⟩,?_⟩
  rw [hf h]
  intro he
  rw [X.disp_left] at hh
  have hle := (A.lip _ _).trans (Nat.cast_le.mpr hh)
  rw [he,zero_sub,norm_neg] at hle
  exact hx.not_ge hle

lemma Net.virtualChar (X : Net V) (A : Model X E) (hw : ¬ X.Lower 3)
    (hdim : Module.finrank ℝ E ≤ 2) (σ : G →* Cubic.Aut X)
    (ht : ∀ x, ∃ g : G, σ g X.o = x) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ χ : H →* Multiplicative ℤ,
      Function.Surjective χ ∧ ∀ h : H, σ h.val X.o = X.o → χ h = 1 := by
  let R := A.ρ.comp σ
  have : Finite R.range := (A.finite_rotation σ ht hw hdim).to_subtype
  let K := R.ker
  have hk : K.FiniteIndex := Subgroup.finiteIndex_ker R
  let f : Additive K →+ E := {
    toFun h := A.f (σ h.toMul.val X.o)
    map_zero' := by
      change A.f (σ 1 X.o) = 0
      rw [map_one]
      exact A.base
    map_add' := by
      intro a b
      change A.f (σ (a.toMul.val * b.toMul.val) X.o) = _
      rw [map_mul,RelIso.mul_apply,A.aff]
      have he : A.ρ (σ a.toMul.val) = 1 := a.toMul.property
      rw [he,add_comm]
      rfl }
  have hf (h : K) : f (Additive.ofMul h) = A.f (σ h.val X.o) := rfl
  obtain ⟨p,hp⟩ := int_image f.range (transl_fg A σ ht K f hf)
    (transl_nontriv A σ ht K f hf)
  let q := p.comp f.rangeRestrict
  refine ⟨K,hk,AddMonoidHom.toMultiplicativeRight q,?_,?_⟩
  · intro z
    obtain ⟨a,ha⟩ := (hp.comp f.rangeRestrict_surjective) z.toAdd
    exact ⟨a.toMul,congrArg Multiplicative.ofAdd ha⟩
  · intro h he
    have h0 : f.rangeRestrict (Additive.ofMul h) = 0 := by
      apply Subtype.ext
      change f (Additive.ofMul h) = 0
      rw [hf h,he,A.base]
    exact congrArg Multiplicative.ofAdd ((congrArg p h0).trans (map_zero p))

end Cubic
end

noncomputable section
namespace Cubic
open Classical Finset SimpleGraph OMA.S_arxiv_2106_03174

namespace Net
variable {V : Type} (X : Net V) {G : Type} [Group G] (σ : G →* Cubic.Aut X)

lemma character [Infinite V] (hw : ¬ X.Lower 3) (ht : ∀ x, ∃ g, σ g X.o = x) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ (χ : H →* Multiplicative ℤ) (t : H),
      Function.Surjective χ ∧ level χ t = 1 ∧ X.kills (σ.comp H.subtype) χ := by
  obtain ⟨E,N,I,F,f,hf,hs⟩ := X.harmonic_model hw
  let A : Model X E := ⟨f,hf,hs⟩
  have hd : Module.finrank ℝ E ≤ 2 := by
    by_contra! hl
    exact hw (X.lower_down hl A.grid)
  obtain ⟨H,hH,χ,hχ,hk⟩ := X.virtualChar A hw hd σ ht
  obtain ⟨t,ht⟩ := hχ (Multiplicative.ofAdd 1)
  exact ⟨H,hH,χ,t,hχ,congrArg Multiplicative.toAdd ht,hk⟩

lemma finite_kernel (hw : ¬ X.Lower 2) (hs : X.Steps σ)
    {χ : G →* Multiplicative ℤ} (hh : X.kills σ χ) {t : G} (ht : level χ t = 1) :
    Finite (X.Orb (X.kernelAct σ χ)) := by
  by_contra! hinf
  obtain ⟨R,hR⟩ := X.kernel_generated σ (fun h => hw (X.lower_down (by decide) h)) hs hh ht
  exact hw (X.lift_lower σ hh ht hR (by decide : 0 < 1) ((X.subNet _ R hR).lower_one))

lemma kernel_flat (hw : ¬ X.Lower 3) (hs : X.Steps σ)
    {χ : G →* Multiplicative ℤ} (hh : X.kills σ χ) {t : G} (ht : level χ t = 1) :
    X.Flat (X.kernelAct σ χ) := by
  let τ := X.kernelAct σ χ
  cases finite_or_infinite (X.Orb τ) with
  | inl hf => exact X.flat_of_finite τ
  | inr hi =>
    obtain ⟨R,hR⟩ := X.kernel_generated σ hw hs hh ht
    let Y := X.subNet τ R hR
    let π : χ.ker →* Cubic.Aut Y := X.induced τ R
    have h2 : ¬ Y.Lower 2 := fun h => hw (X.lift_lower σ hh ht hR (by decide : 0 < 2) h)
    have htr (x : X.Orb τ) : ∃ a, π a Y.o = x := X.onto_pt τ x
    obtain ⟨H,hH,ψ,u,hψ,hu,hk⟩ := Y.character π
      (fun h => h2 (Y.lower_down (by decide) h)) htr
    have hf := Y.finite_kernel (π.comp H.subtype) h2 (Y.coarse_induction π htr H) hk hu
    let κ := Y.kernelAct (π.comp H.subtype) ψ
    obtain ⟨d,hd⟩ := Finite.bddAbove_range (fun x : Y.Orb κ => Y.G.dist Y.o x.val)
    apply Line.flat (H:=H) (χ:=ψ)
    refine ⟨hψ,?_,R*d,?_⟩
    · intro g he
      apply hk
      exact Subtype.ext he
    · intro g hg
      let k : ψ.ker := ⟨g,(memK _ _).mpr hg⟩
      exact (X.sub_dist τ R hR Y.o (π g.val Y.o)).trans
        (Nat.mul_le_mul_left R (hd (Set.mem_range_self (Y.pt κ k))))

lemma cubic (hs : Summable (retProb X.G X.o)) : X.Lower 3 := by
  by_contra hw
  cases finite_or_infinite V with
  | inl hf =>
    letI := Fintype.ofFinite V
    apply X.noQuad hs (C:=(Fintype.card V:ℝ))
    intro n
    exact (Nat.cast_le.mpr (card_le_univ (X.B X.o n))).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
  | inr hi =>
    let τ := MonoidHom.id (Cubic.Aut X)
    have htr (x : V) : ∃ a, τ a X.o = x := X.tr X.o x
    obtain ⟨H,hH,χ,t,_,ht,hk⟩ := X.character τ hw htr
    let π := τ.comp H.subtype
    have hstep : X.Steps π := X.coarse_induction τ htr H
    have hnear : ∃ d, ∀ x : V, ∃ a, X.G.dist (π a X.o) x ≤ d := by
      obtain ⟨d,hd⟩ := X.coset_bound τ H
      refine ⟨d,fun x => ?_⟩
      obtain ⟨a,rfl⟩ := htr x
      obtain ⟨g,hg⟩ := hd a
      rw [X.disp_left] at hg
      exact ⟨g,hg⟩
    obtain ⟨c,hc⟩ := X.quad π hnear hstep hk ht (X.kernel_flat π hw hstep hk ht)
    exact X.noQuad hs hc

end Net

theorem amenable : OMA.R_arxiv_2106_03174_R3.H1 := by
  intro V G conn lf tr v hd hs _ _
  let X : Net V := ⟨G,v,conn,lf,tr,by omega⟩
  exact X.decay (X.cubic hs)

end Cubic
end

/-
The spectral-radius-below-one argument

Let H be the Green kernel at parameter s/rho, for s approaching 1 from
below. Put Q = H squared as a kernel, R = Q(o,o), and let T bound the
diagonal of the third kernel power. Write M for a bound on the fourth
norm of each row of H. All constants may depend on the graph.

The key inequality is R^3 ≤ const * T * M^2 (Green.bound). Each center z
has three sites in its closed one-ball, with a local Q determinant at
least a fixed positive multiple of R^3. A tag specifies a center and an
ordered pair of its sites. The matrix aug has scalar entry H(x,y),
scalar-to-tag entry H(x,u)H(y,v), and tag-to-tag entries link, built
from two orders of traversal with a diagonal correction.

For a triangle of endpoints take the entrywise product of three copies
of aug after pulling back to a common index set. Test it on the scalar
index and on signed sums over permutations of the three entrances and
exits. The scalar-to-signed term involves the adjugate of the local Gram
matrix. In the signed-to-signed term, exact rank-one connections between
two triples give zero by alternation. For general connections the cost
is controlled by the variation of ratios of Green functions.

The ratio energy identity proves both positivity of aug and summability
of that error. All tests first use finite sets. In particular the row
and column estimates use the same symmetric charge, so changing roots
in an infinite sum is unnecessary. A weighted estimate gives
T ≤ 2R/(1-s). Finally a discrete fourth-norm estimate along a geometric
sequence of parameters bounds M uniformly. This yields R of order at
most (1-s)^(-1/2) and the required bound by monotonicity at even times.
-/

noncomputable section
namespace ReturnBound
open Matrix Equiv Finset

abbrev Ix := Fin 3
abbrev Perm3 := Equiv.Perm Ix
abbrev R3 := Ix → ℝ
abbrev Mat3 := Matrix Ix Ix ℝ

def sgn (π : Perm3) : ℝ := ((Equiv.Perm.sign π : ℤ) : ℝ)

lemma sgn_sq (π : Perm3) : sgn π * sgn π = 1 := by
  unfold sgn
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h <;> rw [h] <;> norm_num

lemma sgn_abs (π : Perm3) : |sgn π| = 1 := by
  unfold sgn
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h|h <;> rw [h] <;> norm_num

def first (Q : Mat3) (v : R3) : ℝ :=
  ∑ τ : Perm3, ∑ σ : Perm3,
    sgn τ * sgn σ * (v (σ 0) * v (τ 0)) * Q (σ 1) (τ 1) * Q (σ 2) (τ 2)

lemma first_inner (Q : Mat3) (v : R3) (τ : Perm3) :
    (∑ σ : Perm3,
      sgn τ * sgn σ * (v (σ 0) * v (τ 0)) * Q (σ 1) (τ 1) * Q (σ 2) (τ 2)) =
      v (τ 0) * (Q.updateCol (τ 0) v).det := by
  let A := Q.updateCol (τ 0) v
  calc
    _ = sgn τ * v (τ 0) * (A.submatrix id τ).det := by
      rw [Matrix.det_apply', Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Fin.prod_univ_three]
      have h1 : τ 1 ≠ τ 0 := τ.injective.ne (by decide)
      have h2 : τ 2 ≠ τ 0 := τ.injective.ne (by decide)
      simp [Matrix.submatrix_apply, A, h1, h2, sgn]
      ring
    _ = _ := by
      rw [Matrix.det_permute']
      change sgn τ * v (τ 0) * (sgn τ * A.det) = v (τ 0) * A.det
      linear_combination v (τ 0) * A.det * sgn_sq τ

lemma perm_sum_zero (f : Ix → ℝ) : (∑ τ : Perm3, f (τ 0)) = 2 * ∑ i, f i := by
  have eq (i : Ix) : (∑ τ : Perm3, f (τ i)) = ∑ τ : Perm3, f (τ 0) := by
    simpa using (Equiv.sum_comp (Equiv.mulRight (Equiv.swap (0 : Ix) i)) (fun τ : Perm3 => f (τ 0)))
  have h : (∑ i : Ix, ∑ τ : Perm3, f (τ i)) = ∑ τ : Perm3, ∑ i : Ix, f (τ i) :=
    Finset.sum_comm
  simp_rw [eq, fun τ : Perm3 => Equiv.sum_comp τ f] at h
  norm_num [Fintype.card_perm, Nat.factorial, Ix, Perm3] at h
  linarith

lemma first_det (Q : Mat3) (v : R3) :
    first Q v = 2 * ∑ i, v i * (Q.updateCol i v).det := by
  unfold first
  simp_rw [first_inner]
  exact perm_sum_zero (fun i => v i * (Q.updateCol i v).det)

lemma first_lower (Q : Mat3) (v : R3) (symm : ∀ i j, Q i j = Q j i)
    (pos : ∀ w : R3, 0 ≤ ∑ i, ∑ j, w i * Q i j * w j) :
    2 * v 0 ^ 2 * Q.det ≤ Q 0 0 * first Q v := by
  let w : R3 := ![Q 0 1 * v 2 - Q 0 2 * v 1, Q 0 2 * v 0 - Q 0 0 * v 2,
      Q 0 0 * v 1 - Q 0 1 * v 0]
  have h := pos w
  rw [first_det]
  simp [Ix, Fin.sum_univ_three, w, Matrix.det_fin_three, Matrix.updateCol_apply,
    symm 1 0, symm 2 0, symm 2 1] at h ⊢
  linear_combination 2 * h

end ReturnBound
end

noncomputable section
namespace ReturnBound
open Matrix Equiv Finset

def alt (f g h : R3) : ℝ :=
  ∑ π : Perm3, sgn π * f (π 0) * g (π 1) * h (π 2)

lemma alt_expand (f g h : R3) :
    alt f g h =
      f 0 * g 1 * h 2 - f 0 * h 1 * g 2 - g 0 * f 1 * h 2 + g 0 * h 1 * f 2 +
      h 0 * f 1 * g 2 - h 0 * g 1 * f 2 := by
  let A : Mat3 := Matrix.of fun i => ![f i, g i, h i]
  have he : alt f g h = A.det := by
    rw [alt, Matrix.det_apply']
    refine sum_congr rfl fun π _ => ?_
    simp [Fin.prod_univ_three, Ix, A, sgn, mul_assoc]
  rw [he, Matrix.det_fin_three]
  simp [A]

lemma alt112 (f g : R3) : alt f f g = 0 := by rw [alt_expand]; ring
lemma alt121 (f g : R3) : alt f g f = 0 := by rw [alt_expand]; ring
lemma alt122 (f g : R3) : alt f g g = 0 := by rw [alt_expand]; ring

def signed3 (A B C : Ix → Ix → ℝ) : ℝ :=
  ∑ τ : Perm3, ∑ σ : Perm3, sgn τ * sgn σ *
    A (σ 0) (τ 1) * B (σ 1) (τ 2) * C (σ 2) (τ 0)

def box (a b : R3) : Ix → Ix → ℝ := fun i j => a i * b j

lemma signed3_box (a b c d e f : R3) :
    signed3 (box a b) (box c d) (box e f) = alt f b d * alt a c e := by
  unfold signed3 alt box
  rw [sum_mul]
  refine sum_congr rfl fun τ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  ring

lemma signed3_add1 (A B C D : Ix → Ix → ℝ) :
    signed3 (A+B) C D = signed3 A C D + signed3 B C D := by
  simp [signed3, mul_add, add_mul, sum_add_distrib]
lemma signed3_add2 (A B C D : Ix → Ix → ℝ) :
    signed3 A (B+C) D = signed3 A B D + signed3 A C D := by
  simp [signed3, mul_add, add_mul, sum_add_distrib]
lemma signed3_add3 (A B C D : Ix → Ix → ℝ) :
    signed3 A B (C+D) = signed3 A B C + signed3 A B D := by
  simp [signed3, mul_add, sum_add_distrib]

lemma signed3_cancel (a b c d e f u v : R3) :
    signed3 (box a v + box u b) (box c v + box u d) (box e v + box u f) = 0 := by
  simp only [signed3_add1, signed3_add2, signed3_add3, signed3_box]
  simp [alt112, alt121, alt122]

lemma prod3_diff {a b c x y z A B C ε : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hc : |c| ≤ C) (hx : |x| ≤ A) (hy : |y| ≤ B)
    (hax : |a-x| ≤ ε*A) (hby : |b-y| ≤ ε*B) (hcz : |c-z| ≤ ε*C) :
    |a*b*c-x*y*z| ≤ 3*ε*A*B*C := by
  have a0 := (abs_nonneg a).trans ha
  have b0 := (abs_nonneg b).trans hb
  have c0 := (abs_nonneg c).trans hc
  rw [show a*b*c-x*y*z = (a-x)*b*c + x*(b-y)*c + x*y*(c-z) by ring]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  simp only [abs_mul]
  have t1 := mul_le_mul (mul_le_mul hax hb (abs_nonneg _) ((abs_nonneg _).trans hax)) hc
    (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hax) b0)
  have t2 := mul_le_mul (mul_le_mul hx hby (abs_nonneg _) a0) hc
    (abs_nonneg _) (mul_nonneg a0 ((abs_nonneg _).trans hby))
  have t3 := mul_le_mul (mul_le_mul hx hy (abs_nonneg _) a0) hcz (abs_nonneg _) (mul_nonneg a0 b0)
  linarith only [t1,t2,t3]

lemma perm_bound {f : Perm3 → ℝ} {b : ℝ} (h : ∀ i, |f i| ≤ b) :
    |∑ i, f i| ≤ 6*b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  norm_num [Fintype.card_perm, Nat.factorial, Perm3, Ix]

def Approx (f g : Ix → Ix → ℝ) (a ε : ℝ) : Prop :=
  ∀ i j, |f i j| ≤ a ∧ |g i j| ≤ a ∧ |f i j - g i j| ≤ ε*a

lemma signed3_bound {A B C D E F : Ix → Ix → ℝ} {a b c ε : ℝ}
    (ha : Approx A D a ε) (hb : Approx B E b ε) (hc : Approx C F c ε)
    (hcanc : signed3 D E F = 0) :
    |signed3 A B C| ≤ 6*(6*(3*ε*a*b*c)) := by
  rw [← sub_zero (signed3 A B C), ← hcanc]
  unfold signed3
  rw [← sum_sub_distrib]
  apply perm_bound
  intro τ
  rw [← sum_sub_distrib]
  apply perm_bound
  intro σ
  obtain ⟨h1,h2,h3⟩ := ha (σ 0) (τ 1)
  obtain ⟨h4,h5,h6⟩ := hb (σ 1) (τ 2)
  obtain ⟨h7,_,h8⟩ := hc (σ 2) (τ 0)
  simp only [mul_assoc, ← mul_sub, abs_mul, sgn_abs, one_mul]
  simpa only [mul_assoc] using prod3_diff h1 h4 h7 h2 h5 h3 h6 h8

end ReturnBound
end

noncomputable section
namespace ReturnBound
open Matrix Equiv Finset
variable {ι κ : Type}

def aug (t : ℝ) (v : ι → ℝ) (B : ι → ι → ℝ) :
    Matrix (Option ι) (Option ι) ℝ := Matrix.of fun i j =>
  match i, j with
  | none, none => t
  | some i, none => v i
  | none, some j => v j
  | some i, some j => B i j

lemma aug_eval [Fintype ι] (t : ℝ) (v : ι → ℝ) (B : ι → ι → ℝ) (x : Option ι → ℝ) :
    star x ⬝ᵥ (aug t v B).mulVec x =
      x none ^ 2 * t + 2 * x none * (∑ i, x (some i) * v i) +
        ∑ i, ∑ j, x (some i) * B i j * x (some j) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, Pi.star_apply, star_trivial,
    aug, Matrix.of_apply, mul_add, sum_add_distrib, mul_sum]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  ring_nf
  simp only [← Finset.sum_mul]
  ring

lemma aug_of [Fintype ι] {t : ℝ} {v : ι → ℝ} {B : ι → ι → ℝ}
    (hs : ∀ i j, B i j = B j i)
    (h : ∀ (r : ℝ) (u : ι → ℝ),
      0 ≤ r^2*t + 2*r*(∑ i, u i * v i) + ∑ i, ∑ j, u i * B i j * u j) :
    (aug t v B).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    rintro (_|i) (_|j) <;> simp [aug, hs]
  · intro x
    rw [aug_eval]
    exact h (x none) (fun i => x (some i))

lemma aug_nonneg [Fintype ι] {t : ℝ} {v : ι → ℝ} {B : ι → ι → ℝ}
    (h : (aug t v B).PosSemidef) (r : ℝ) (u : ι → ℝ) :
    0 ≤ r^2*t + 2*r*(∑ i, u i * v i) + ∑ i, ∑ j, u i * B i j * u j := by
  have hp := h.dotProduct_mulVec_nonneg (fun i => Option.elim i r u)
  rw [aug_eval] at hp
  exact hp

lemma aug_map {t : ℝ} {v : ι → ℝ} {B : ι → ι → ℝ} (h : (aug t v B).PosSemidef)
    (f : κ → ι) :
    (aug t (fun i => v (f i)) (fun i j => B (f i) (f j))).PosSemidef := by
  have he : aug t (fun i => v (f i)) (fun i j => B (f i) (f j)) =
      (aug t v B).submatrix (Option.map f) (Option.map f) := by
    ext (_|i) (_|j) <;> rfl
  rw [he]
  exact h.submatrix _

lemma aug_mul {t s : ℝ} {v w : ι → ℝ} {A B : ι → ι → ℝ}
    (h : (aug t v A).PosSemidef) (k : (aug s w B).PosSemidef) :
    (aug (t*s) (fun i => v i*w i) (fun i j => A i j * B i j)).PosSemidef := by
  have he : aug (t*s) (fun i => v i*w i) (fun i j => A i j * B i j) =
      (aug t v A).hadamard (aug s w B) := by
    ext (_|i) (_|j) <;> rfl
  rw [he]
  exact h.hadamard k

abbrev Tag (ι : Type) := ι × Ix × Ix
abbrev Mark (ι : Type) := ι × Perm3 × Perm3

def signMark (x : Mark ι) : ℝ := sgn x.2.2 * sgn x.2.1

def tag (x : Mark ι) (i j : Ix) : Tag ι :=
  (x.1, x.2.1 i, x.2.2 j)

def mean3 [Fintype ι] (U V W : Tag ι → ℝ) : ℝ :=
   ∑ x : Mark ι, signMark x * (U (tag x 0 1) * V (tag x 1 2) * W (tag x 2 0))

def cross3 (A B C : Tag ι → Tag ι → ℝ) (x y : Mark ι) : ℝ :=
  A (tag x 0 1) (tag y 0 1) * B (tag x 1 2) (tag y 1 2) *
    C (tag x 2 0) (tag y 2 0)

def pair3 (A B C : Tag ι → Tag ι → ℝ) (z w : ι) : ℝ :=
  ∑ φ : Perm3, ∑ ψ : Perm3, sgn ψ * sgn φ *
    signed3 (fun i j => A (z,i,j) (w,φ 0,ψ 1))
      (fun i j => B (z,i,j) (w,φ 1,ψ 2))
      (fun i j => C (z,i,j) (w,φ 2,ψ 0))

lemma pair3_sum [Fintype ι] (A B C : Tag ι → Tag ι → ℝ) :
    (∑ x : Mark ι, ∑ y : Mark ι, signMark x * cross3 A B C x y * signMark y) =
    ∑ z, ∑ w, pair3 A B C z w := by
  unfold Mark
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun φ _ => sum_congr rfl fun ψ _ => ?_
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [signed3, mul_sum]
  refine sum_congr rfl fun τ _ => sum_congr rfl fun σ _ => ?_
  simp only [signMark, cross3, tag]
  ring

lemma three_pos [Fintype ι] {t s u : ℝ} {U V W : Tag ι → ℝ}
    {A B C : Tag ι → Tag ι → ℝ}
    (h : (aug t U A).PosSemidef) (k : (aug s V B).PosSemidef)
    (l : (aug u W C).PosSemidef) (r : ℝ) :
    0 ≤ r^2*(t*s*u) + 2*r*mean3 U V W + ∑ z, ∑ w, pair3 A B C z w := by
  rw [← pair3_sum]
  apply aug_nonneg (u := signMark)
  exact aug_mul (aug_mul (aug_map h (fun x => tag x 0 1)) (aug_map k (fun x => tag x 1 2)))
    (aug_map l (fun x => tag x 2 0))

end ReturnBound
end

noncomputable section
namespace ReturnBound
open Matrix Equiv Finset

variable {V ι : Type}

def resp (H : V → V → ℝ) (a : ι → Ix → V) (x y : V) (t : Tag ι) : ℝ :=
  H x (a t.1 t.2.1) * H y (a t.1 t.2.2)

def gram (H : V → V → ℝ) (a : Ix → V) (X : Finset V) : Mat3 :=
  Matrix.of fun i j => ∑ x ∈ X, H x (a i) * H x (a j)

lemma gram_symm (H : V → V → ℝ) (a : Ix → V) (X : Finset V) (i j : Ix) :
    gram H a X i j = gram H a X j i := by
  simp [gram, mul_comm]

lemma gram_pos (H : V → V → ℝ) (a : Ix → V) (X : Finset V) (w : R3) :
    0 ≤ ∑ i, ∑ j, w i * gram H a X i j * w j := by
  have he : (∑ i, ∑ j, w i * gram H a X i j * w j) =
      ∑ x ∈ X, (∑ i, w i * H x (a i))^2 := by
    simp only [gram, Matrix.of_apply, sq, mul_sum, sum_mul]
    rw [sum_comm (s := X)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s := X)]
    refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => ?_
    ring
  rw [he]
  exact sum_nonneg fun x _ => sq_nonneg _

lemma mean3_sum [Fintype ι] (H : V → V → ℝ) (a : ι → Ix → V) (o : V) (X : Finset V) :
    (∑ x ∈ X, ∑ y ∈ X, mean3 (resp H a o x) (resp H a x y) (resp H a y o)) =
      ∑ z, first (gram H (a z) X) (fun i => H o (a z i)) := by
  unfold mean3 Mark
  simp only [Fintype.sum_prod_type]
  simp_rw [sum_comm (s := X) (t := univ)]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  unfold first
  refine sum_congr rfl fun τ _ => sum_congr rfl fun σ _ => ?_
  simp only [gram, Matrix.of_apply, signMark, resp, tag, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  ring

end ReturnBound
end

noncomputable section
namespace ReturnBound
open Matrix Equiv Finset

variable {V ι : Type}

def link [DecidableEq ι] (H : V → V → ℝ) (a : ι → Ix → V) (C : ℝ)
    (x y : V) (e f : Tag ι) : ℝ :=
  H x (a e.1 e.2.1) * H (a e.1 e.2.2) (a f.1 f.2.1) * H y (a f.1 f.2.2) +
  H x (a f.1 f.2.1) * H (a e.1 e.2.1) (a f.1 f.2.2) * H y (a e.1 e.2.2) +
  (if e = f then C else 0) * H x (a e.1 e.2.1) * H y (a e.1 e.2.2)

lemma link_est {x y X Y p q m n d a b c ε : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b)
    (hX : |X| ≤ a) (hY : |Y| ≤ b) (hp : |p| ≤ c) (hq : |q| ≤ c)
    (hm : |m| ≤ c) (hn : |n| ≤ c) (hd : |d| ≤ c)
    (hpm : |p-m| ≤ ε*c) (hqn : |q-n| ≤ ε*c) (hde : |d| ≤ ε*c) :
    |x*p*Y+X*q*y+d*x*y| ≤ 3*a*b*c ∧ |x*m*Y+X*n*y| ≤ 3*a*b*c ∧
      |x*p*Y+X*q*y+d*x*y - (x*m*Y+X*n*y)| ≤ ε*(3*a*b*c) := by
  have ap := (abs_nonneg _).trans hx
  have bp := (abs_nonneg _).trans hy
  have cp := (abs_nonneg _).trans hp
  have mul3 {u v w A B D : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ B) (hw : |w| ≤ D) :
      |u*v*w| ≤ A*B*D := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)) hw
      (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hu) ((abs_nonneg _).trans hv))
  refine ⟨(abs_add_le _ _).trans ?_, (abs_add_le _ _).trans ?_, ?_⟩
  · linarith only [abs_add_le (x*p*Y) (X*q*y), mul3 hx hp hY, mul3 hX hq hy, mul3 hd hx hy]
  · linarith only [mul3 hx hm hY, mul3 hX hn hy, mul_nonneg (mul_nonneg ap bp) cp]
  · rw [show x*p*Y+X*q*y+d*x*y - (x*m*Y+X*n*y) =
        x*(p-m)*Y + X*(q-n)*y + d*x*y by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [abs_add_le (x*(p-m)*Y) (X*(q-n)*y), mul3 hx hpm hY, mul3 hX hqn hy, mul3 hde hx hy]

structure Comparison (H : V → V → ℝ) (a : ι → Ix → V) (C : ℝ)
    (z w : ι) (p : V → ℝ) (b ε : ℝ) (u v : R3) : Prop where
  left : ∀ x i, |H x (a z i)| ≤ p x
  right : ∀ x i, |H x (a w i)| ≤ p x
  mid : ∀ i j, |H (a z i) (a w j)| ≤ b
  model : ∀ i j, |u i * v j| ≤ b
  error : ∀ i j, |H (a z i) (a w j) - u i * v j| ≤ ε * b
  diag : z = w → |C| ≤ b ∧ |C| ≤ ε*b

lemma Comparison.approx [DecidableEq ι] {H : V → V → ℝ} {a : ι → Ix → V} {C : ℝ}
    {z w : ι} {p : V → ℝ} {b ε : ℝ} {u v : R3}
    (h : Comparison H a C z w p b ε u v) (x y : V) (k l : Ix) :
    ∃ f g : R3, Approx (fun i j => link H a C x y (z,i,j) (w,k,l))
      (box f u + box u g) (3*p x*p y*b) ε := by
  refine ⟨fun i => H x (a z i) * v k * H y (a w l),
    fun j => H x (a w k) * v l * H y (a z j), ?_⟩
  intro i j
  let d := if (z,i,j) = (w,k,l) then C else 0
  have hd : |d| ≤ b ∧ |d| ≤ ε*b := by
    dsimp [d]
    split
    · rename_i he
      exact h.diag (congrArg Prod.fst he)
    · rw [abs_zero]
      exact ⟨(abs_nonneg _).trans (h.mid i j), (abs_nonneg _).trans (h.error i j)⟩
  have ht := link_est (h.left x i) (h.left y j) (h.right x k) (h.right y l)
    (h.mid j k) (h.mid i l) (h.model j k) (h.model i l) hd.1
    (h.error j k) (h.error i l) hd.2
  simp only [Pi.add_apply, box]
  rw [show H x (a z i) * v k * H y (a w l) * u j + u i * (H x (a w k) * v l * H y (a z j)) =
      H x (a z i) * (u j*v k) * H y (a w l) + H x (a w k) * (u i*v l) * H y (a z j) by ring]
  exact ht

lemma Comparison.pair [DecidableEq ι] {H : V → V → ℝ} {a : ι → Ix → V} {C : ℝ}
    {z w : ι} {p : V → ℝ} {b ε : ℝ} {u v : R3}
    (h : Comparison H a C z w p b ε u v) (o x y : V) :
    |pair3 (link H a C o x) (link H a C x y) (link H a C y o) z w| ≤
      (6^4*3^4) * (ε*b^3) * p o^2 * p x^2 * p y^2 := by
  unfold pair3
  rw [show (6^4*3^4) * (ε*b^3) * p o^2 * p x^2 * p y^2 =
      6*(6*(6*(6*(3*ε*(3*p o*p x*b)*(3*p x*p y*b)*(3*p y*p o*b))))) by ring]
  apply perm_bound
  intro φ
  apply perm_bound
  intro ψ
  rw [abs_mul, abs_mul, sgn_abs, sgn_abs, one_mul, one_mul]
  obtain ⟨f,g,h1⟩ := h.approx o x (φ 0) (ψ 1)
  obtain ⟨i,j,h2⟩ := h.approx x y (φ 1) (ψ 2)
  obtain ⟨k,l,h3⟩ := h.approx y o (φ 2) (ψ 0)
  exact signed3_bound h1 h2 h3 (signed3_cancel f g i j k l u u)

end ReturnBound
end

noncomputable section
namespace ReturnBound
open Matrix Equiv Finset
variable {V ι : Type}

def envelope (H : V → V → ℝ) (K : ℝ) (z w x : V) : ℝ :=
  K * (H x z + H x w)

def price (K : ℝ) : ℝ := 6^4*3^4*32*K^6

lemma envelope_sq (H : V → V → ℝ) (K : ℝ) (z w x : V) :
    envelope H K z w x ^ 2 ≤ 2*K^2*(H x z^2 + H x w^2) := by
  unfold envelope
  nlinarith only [sq_nonneg (K * (H x z - H x w))]

lemma envelope_sum {H : V → V → ℝ} {R : ℝ} (K : ℝ) (z w : V) (X : Finset V)
    (h : ∀ v, ∑ x ∈ X, H x v ^ 2 ≤ R) :
    ∑ x ∈ X, envelope H K z w x ^ 2 ≤ 4*K^2*R := by
  refine (sum_le_sum (fun x _ => envelope_sq H K z w x)).trans ?_
  rw [← mul_sum, sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (h z) (h w)) (by positivity : 0 ≤ 2*K^2)).trans
    (le_of_eq (by ring))

lemma pair_sum_le [Fintype ι] (f : ι → ι → ℝ) (p : ι → ℝ) (C D : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hc : 0 ≤ C) (hr : ∀ i, ∑ j, f i j ≤ D)
    (hl : ∀ j, ∑ i, f i j ≤ D) :
    ∑ i, ∑ j, C * f i j * (p i + p j) ≤ 2*C*D*∑ i, p i := by
  simp_rw [mul_add, sum_add_distrib]
  apply le_trans (b := (C*D*∑ i, p i) + (C*D*∑ i, p i))
  · apply add_le_add
    · rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr i) hc) (hp i)
    · rw [sum_comm, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hl j) hc) (hp j)
  · exact le_of_eq (by ring)

def part [DecidableEq ι] (H : V → V → ℝ) (a : ι → Ix → V) (C : ℝ)
    (o x y : V) (z w : ι) : ℝ :=
  pair3 (link H a C o x) (link H a C x y) (link H a C y o) z w

lemma Comparison.total [DecidableEq ι] {H : V → V → ℝ} {a : ι → Ix → V} {C : ℝ}
    {z w : ι} {b ε K R : ℝ} {u v : R3} {Z W : V}
    (h : Comparison H a C z w (envelope H K Z W) b ε u v)
    (hpay : 0 ≤ ε * b^3) (o : V) (X : Finset V) (hX : ∀ v, ∑ x ∈ X, H x v ^ 2 ≤ R) :
    ∑ x ∈ X, ∑ y ∈ X, part H a C o x y z w ≤
      price K * R^2 * (ε*b^3) * (H o Z ^ 2 + H o W ^ 2) := by
  let p := envelope H K Z W
  have he : ∑ x ∈ X, p x ^ 2 ≤ 4*K^2*R := envelope_sum K Z W X hX
  have hl : (∑ x ∈ X, p x ^ 2)^2 ≤ (4*K^2*R)^2 :=
    pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) he _
  have bound : (∑ x ∈ X, ∑ y ∈ X, part H a C o x y z w) ≤
      ∑ x ∈ X, ∑ y ∈ X, (6^4*3^4) * (ε*b^3) * p o^2 * p x^2 * p y^2 :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => (le_abs_self _).trans (h.pair o x y)
  refine bound.trans ?_
  simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
  have main := mul_le_mul_of_nonneg_left
    (mul_le_mul (envelope_sq H K Z W o) hl (sq_nonneg _) (by positivity))
    (by positivity : (0:ℝ) ≤ (6^4*3^4)*(ε*b^3))
  dsimp [p, price] at main ⊢
  linarith only [main]

lemma gram_lower {H : V → V → ℝ} {a : Ix → V} {c R : ℝ} {X : Finset V} (o : V)
    (hR : 0 < R) (hc : 0 ≤ c) (hX : ∀ v, ∑ x ∈ X, H x v ^ 2 ≤ R)
    (hd : c * R^3 ≤ (gram H a X).det) (hX0 : 0 < gram H a X 0 0) :
    2 * c * R^2 * H o (a 0)^2 ≤ first (gram H a X) (fun i => H o (a i)) := by
  have hu : gram H a X 0 0 ≤ R := by simpa [gram, sq] using hX (a 0)
  apply le_of_mul_le_mul_left _ hX0
  refine le_trans ?_ (first_lower _ _ (gram_symm H a X) (gram_pos H a X))
  refine (mul_le_mul_of_nonneg_right hu (by positivity :
    0 ≤ 2 * c * R^2 * H o (a 0)^2)).trans ?_
  convert mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * H o (a 0)^2) using 1
  ring

end ReturnBound
end

noncomputable section
namespace ReturnBound
open Matrix Equiv Finset
variable {V ι : Type} [Fintype ι] [DecidableEq ι]

def Admissible (H : V → V → ℝ) (a : ι → Ix → V) (C K : ℝ) (E : ι → ι → ℝ) : Prop :=
  ∀ z w, ∃ b ε u v, Comparison H a C z w (envelope H K (a z 0) (a w 0)) b ε u v ∧
    ε*b^3 = E z w ∧ 0 ≤ E z w

lemma total_pair {H : V → V → ℝ} {a : ι → Ix → V} {C K R D : ℝ} {E : ι → ι → ℝ}
    (o : V) (X : Finset V) (hX : ∀ v, ∑ x ∈ X, H x v ^ 2 ≤ R)
    (h : Admissible H a C K E) (hr : ∀ z, ∑ w, E z w ≤ D)
    (hl : ∀ w, ∑ z, E z w ≤ D) :
    (∑ x ∈ X, ∑ y ∈ X, ∑ z, ∑ w, part H a C o x y z w) ≤
      2 * (price K * R^2) * D * ∑ z, H o (a z 0)^2 := by
  simp_rw [sum_comm (s := X) (t := univ)]
  refine le_trans ?_ (pair_sum_le E (fun z => H o (a z 0)^2) (price K * R^2) D
    (fun _ => sq_nonneg _) (by unfold price; positivity) hr hl)
  refine sum_le_sum fun z _ => sum_le_sum fun w _ => ?_
  obtain ⟨b,ε,u,v,had,eq,hp⟩ := h z w
  rw [← eq] at hp ⊢
  exact had.total hp o X hX

def brMean (H : V → V → ℝ) (a : ι → Ix → V) (o x y : V) :=
  mean3 (resp H a o x) (resp H a x y) (resp H a y o)

omit [DecidableEq ι] in
lemma total_mean {H : V → V → ℝ} {a : ι → Ix → V} {c R : ℝ}
    (o : V) (X : Finset V) (hR : 0 < R) (hc : 0 ≤ c)
    (hX : ∀ v, ∑ x ∈ X, H x v ^ 2 ≤ R)
    (hd : ∀ z, c * R^3 ≤ (gram H (a z) X).det)
    (hX0 : ∀ z, 0 < gram H (a z) X 0 0) :
    2*c*R^2*(∑ z, H o (a z 0)^2) ≤ ∑ x ∈ X, ∑ y ∈ X, brMean H a o x y := by
  unfold brMean
  rw [mean3_sum, mul_sum]
  exact sum_le_sum fun z _ => gram_lower o hR hc hX (hd z) (hX0 z)

lemma scalar_bound {T U M L F : ℝ} (hT : 0 < T) (hF : 0 ≤ F)
    (hU : U ≤ T) (hM : F ≤ M)
    (h : ∀ r : ℝ, 0 ≤ r^2*U + 2*r*M + L) :
    F^2 ≤ T*L := by
  have h1 := h (-M/T)
  field_simp at h1
  have hu := mul_le_mul_of_nonneg_left hU (sq_nonneg M)
  apply le_trans (pow_le_pow_left₀ hF hM 2)
  apply le_of_mul_le_mul_right _ hT
  nlinarith only [h1,hu]

lemma finite_three {H : V → V → ℝ} {a : ι → Ix → V} {c R C K T D : ℝ} {E : ι → ι → ℝ}
    (o : V) (X : Finset V) (hR : 0 < R) (hc : 0 ≤ c) (hT : 0 < T)
    (hX : ∀ v, ∑ x ∈ X, H x v ^ 2 ≤ R)
    (hd : ∀ z, c * R^3 ≤ (gram H (a z) X).det)
    (hX0 : ∀ z, 0 < gram H (a z) X 0 0)
    (ht : (∑ x ∈ X, ∑ y ∈ X, H o x * H x y * H y o) ≤ T)
    (h : Admissible H a C K E) (hr : ∀ z, ∑ w, E z w ≤ D)
    (hl : ∀ w, ∑ z, E z w ≤ D)
    (hp : ∀ x y, (aug (H x y) (resp H a x y) (link H a C x y)).PosSemidef) :
    (2*c*R^2*(∑ z, H o (a z 0)^2))^2 ≤
      T * (2 * (price K * R^2) * D * ∑ z, H o (a z 0)^2) := by
  refine scalar_bound hT (by positivity) ht (total_mean o X hR hc hX hd hX0) ?_
  intro r
  have hpos : 0 ≤ ∑ x ∈ X, ∑ y ∈ X, (r^2 * (H o x * H x y * H y o) +
      2*r*brMean H a o x y + ∑ z, ∑ w, part H a C o x y z w) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => three_pos (hp o x) (hp x y) (hp y o) r
  simp only [sum_add_distrib] at hpos
  simp_rw [← mul_sum] at hpos
  exact hpos.trans (add_le_add le_rfl (total_pair o X hX h hr hl))

end ReturnBound
end

noncomputable section
namespace ReturnBound
open Finset Classical

variable {V : Type}

def point (x y : V) : ℝ := if y = x then 1 else 0

structure Green (V : Type) where
  H : V → V → ℝ
  N : V → Finset V
  c : ℝ
  cp : 0 < c
  pos : ∀ x y, 0 < H x y
  symm : ∀ x y, H x y = H y x
  adj : ∀ x y, y ∈ N x ↔ x ∈ N y
  sqsum : ∀ x, Summable fun y => H x y ^ 2
  dom : ∀ x y, ∃ K : ℝ, ∀ z, H x z ≤ K * H y z
  eqn : ∀ x y, H x y - c * ∑ z ∈ N y, H x z = point x y

namespace Green
variable (G : Green V)

def step (f : V → ℝ) (x : V) := G.c * ∑ y ∈ G.N x, f y
def lap (f : V → ℝ) (x : V) := f x - G.step f x

lemma lap_H (x y : V) : G.lap (G.H x) y = point x y := G.eqn x y

lemma hs (x y : V) : Summable fun z => G.H x z * G.H y z := by
  refine Summable.of_nonneg_of_le (fun z => mul_nonneg (G.pos x z).le (G.pos y z).le)
    (fun z => ?_) ((G.sqsum x).add (G.sqsum y))
  nlinarith [sq_nonneg (G.H x z - G.H y z), sq_nonneg (G.H x z),sq_nonneg (G.H y z)]

lemma step_nonneg {f : V → ℝ} (hf : ∀ i, 0 ≤ f i) (x : V) : 0 ≤ G.step f x :=
  mul_nonneg G.cp.le (sum_nonneg fun i _ => hf i)

lemma hstep (x y : V) : G.step (G.H x) y ≤ G.H x y := by
  have h : 0 ≤ point x y := by unfold point; split <;> norm_num
  exact sub_nonneg.mp ((G.lap_H x y).symm ▸ h : 0 ≤ G.lap (G.H x) y)

lemma diag (x : V) : 1 ≤ G.H x x := by
  have h := G.lap_H x x
  simp [point, lap] at h
  linarith only [h, G.step_nonneg (fun i => (G.pos x i).le) x]

lemma near {x y : V} (h : y ∈ G.N x) (v : V) : G.c * G.H v y ≤ G.H v x := by
  refine le_trans ?_ (G.hstep v x)
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := G.H v) (fun i _ => (G.pos v i).le) h) G.cp.le

lemma step_dual (x : V) {f : V → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hs : Summable fun i => G.H x i * f i) :
    HasSum (fun i => G.H x i * G.lap f i) (f x) := by
  let M (i j : V) := if j ∈ G.N i then f i * (G.c * G.H x j) else 0
  have hrows (i : V) : Summable (M i) :=
    summable_of_ne_finset_zero (s := G.N i) fun j hj => if_neg hj
  have hr (i : V) : (∑' j, M i j) = f i * G.step (G.H x) i := by
    rw [tsum_eq_sum (s := G.N i) (fun j hj => if_neg hj), step, mul_sum, mul_sum]
    exact sum_congr rfl fun j hj => if_pos hj
  have hc (j : V) : (∑' i, M i j) = G.H x j * G.step f j := by
    rw [tsum_eq_sum (s := G.N j) (fun i hi => if_neg (mt (G.adj i j).mp hi)), step, mul_sum, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [if_pos ((G.adj i j).mpr hi)]
    ring
  have hm : Summable (Function.uncurry M) := by
    apply (summable_prod_of_nonneg ?_).mpr
    · refine ⟨hrows, ?_⟩
      simp_rw [Function.uncurry_apply_pair, hr]
      refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hf i)
        (G.step_nonneg (fun j => (G.pos x j).le) i)) (fun i => ?_) hs
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (G.hstep x i) (hf i)
    · rintro ⟨i,j⟩
      change 0 ≤ M i j
      unfold M
      split
      · exact mul_nonneg (hf i) (mul_nonneg G.cp.le (G.pos _ _).le)
      · exact le_rfl
  have hc' : Summable fun i => G.H x i * G.step f i := by
    have h := (summable_prod_of_nonneg (f := fun p : V × V => M p.2 p.1) (by
      rintro ⟨j,i⟩
      change 0 ≤ M i j
      unfold M
      split
      · exact mul_nonneg (hf i) (mul_nonneg G.cp.le (G.pos _ _).le)
      · exact le_rfl)).mp hm.prod_symm
    simpa only [hc] using h.2
  have he := hm.tsum_comm
  simp_rw [hc, hr] at he
  have hx : Summable fun i => f i * G.step (G.H x) i := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hf i)
      (G.step_nonneg (fun j => (G.pos x j).le) i)) (fun i => ?_) hs
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (G.hstep x i) (hf i)
  simp only [lap, mul_sub]
  apply (hs.sub hc').hasSum_iff.mpr
  rw [hs.tsum_sub hc', he, ← hs.tsum_sub hx]
  have hpt (i : V) : G.H x i * f i - f i * G.step (G.H x) i =
      if i = x then f i else 0 := by
    rw [mul_comm (G.H x i), ← mul_sub]
    change f i * G.lap (G.H x) i = _
    rw [G.lap_H]
    simp [point]
  simp_rw [hpt]
  exact tsum_ite_eq x f

end Green
end ReturnBound
end

noncomputable section
namespace ReturnBound.Green
open Finset Classical
variable {V J : Type}
variable (G : Green V)

def cost (x y : V) (r : V → ℝ) (i : V) :=
  G.H x i * G.c * ∑ j ∈ G.N i, G.H y j * (r j - r i)^2

lemma cost_nn (x y : V) (r : V → ℝ) (i : V) : 0 ≤ G.cost x y r i := by
  unfold cost
  exact mul_nonneg (mul_nonneg (G.pos _ _).le G.cp.le)
    (sum_nonneg fun _ _ => mul_nonneg (G.pos _ _).le (sq_nonneg _))

lemma cost_formula (x y : V) (r : V → ℝ) (i : V) :
    G.cost x y r i + G.H x i * G.lap (fun j => G.H y j * r j ^ 2) i +
      (if i = y then G.H x i * r i ^ 2 else 0) =
    2 * G.H x i * r i * G.lap (fun j => G.H y j * r j) i := by
  have aux : (if i = y then G.H x i * r i ^ 2 else 0) =
      G.H x i * r i ^ 2 * G.lap (G.H y) i := by
    rw [G.lap_H]
    simp [point]
  rw [aux]
  have h1 (j : V) : G.H y j * (r j - r i)^2 =
      G.H y j * r j ^ 2 - (G.H y j * r j) * (2*r i) + G.H y j * r i ^ 2 := by ring
  simp only [cost, lap, step, h1, sum_add_distrib, sum_sub_distrib, ← sum_mul]
  ring

lemma hasSingle (y : V) (f : V → ℝ) : HasSum (fun i => if i = y then f i else 0) (f y) := by
  rw [← tsum_ite_eq y f]
  exact (summable_of_ne_finset_zero (s := {y}) (fun i hi => if_neg (by simpa using hi))).hasSum

lemma energy {x y : V} (r : V → ℝ) {B : ℝ} (hb : ∀ i, |r i| ≤ B)
    {m : ℝ} (hm : HasSum (fun i => 2 * G.H x i * r i *
        G.lap (fun j => G.H y j * r j) i) m) (S : Finset V) :
    (∑ i ∈ S, G.cost x y r i) + G.H y x * r x ^ 2 + G.H x y * r y ^ 2 ≤ m := by
  have hd := G.step_dual x (f := fun j => G.H y j * r j ^ 2)
    (fun _ => mul_nonneg (G.pos _ _).le (sq_nonneg _)) (by
      refine Summable.of_nonneg_of_le
        (fun i => mul_nonneg (G.pos _ _).le (mul_nonneg (G.pos _ _).le (sq_nonneg _)))
        (fun i => ?_) ((G.hs x y).mul_right (B^2))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hb i).trans (le_abs_self B)))
        (mul_nonneg (G.pos _ _).le (G.pos _ _).le))
  have ht : HasSum (fun i => if i = y then G.H x i * r i ^ 2 else 0)
      (G.H x y * r y ^ 2) := by
    simpa using hasSingle y (fun i => G.H x i * r i ^ 2)
  have h : HasSum (G.cost x y r) (m - G.H x y * r y ^ 2 - G.H y x * r x ^ 2) := by
    apply ((hm.sub ht).sub hd).congr_fun
    intro i
    linarith only [G.cost_formula x y r i]
  linarith only [h.summable.sum_le_tsum S (fun i _ => G.cost_nn x y r i), h.tsum_eq]

variable [Fintype J]

def source (u : J → V) (b : J → ℝ) (i : V) := ∑ j, b j * G.H (u j) i

lemma lap_source (u : J → V) (b : J → ℝ) (i : V) :
    G.lap (G.source u b) i = ∑ j, b j * point (u j) i := by
  simp only [lap, source, step]
  rw [sum_comm (s := G.N i), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, ← G.eqn]
  ring

lemma source_energy (x y : V) (u : J → V) (b : J → ℝ) (r : V → ℝ)
    (hr : ∀ i, G.H y i * r i = G.source u b i) (S : Finset V) :
    (∑ i ∈ S, G.cost x y r i) + G.H y x * r x ^ 2 + G.H x y * r y ^ 2 ≤
      ∑ j, 2 * G.H x (u j) * r (u j) * b j := by
  have hK (j : J) := G.dom (u j) y
  choose K hK using hK
  refine G.energy r (B := ∑ j, |b j| * K j) (fun i => ?_) ?_ S
  · apply le_of_mul_le_mul_left _ (G.pos y i)
    rw [← abs_of_pos (G.pos y i), ← abs_mul, hr, abs_of_pos (G.pos y i), mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_pos (G.pos _ _)]
    exact (mul_le_mul_of_nonneg_left (hK j i) (abs_nonneg _)).trans (le_of_eq (by ring))
  · have he : (fun j => G.H y j * r j) = G.source u b := funext hr
    simp only [he, lap_source, mul_sum]
    apply hasSum_sum
    intro j _
    simpa [point] using hasSingle (u j) (fun i => 2 * G.H x i * r i * b j)

end ReturnBound.Green
end

noncomputable section
namespace ReturnBound.Green
open Finset Classical
variable {V : Type} (G : Green V)

def Close (z u : V) := u = z ∨ u ∈ G.N z

lemma close_symm {z u : V} (h : G.Close z u) : G.Close u z :=
  h.imp Eq.symm (G.adj z u).mp

variable {G} {K : ℝ}

structure Scale (G : Green V) (K : ℝ) : Prop where
  one : 1 ≤ K
  large : 1 ≤ G.c * K

namespace Scale

lemma pos (h : G.Scale K) : 0 < K := lt_of_lt_of_le zero_lt_one h.one
include G in
lemma up (h : G.Scale K) (a : ℝ) (ha : 0 ≤ a) : a ≤ K*a :=
  le_mul_of_one_le_left ha h.one

lemma compare (h : G.Scale K) {z u : V} (hu : G.Close z u) (x : V) :
    G.H x u ≤ K * G.H x z := by
  rcases hu with rfl|h'
  · exact h.up _ (G.pos _ _).le
  · refine (le_mul_of_one_le_left (G.pos _ _).le h.large).trans ?_
    rw [mul_comm G.c, mul_assoc]
    exact mul_le_mul_of_nonneg_left (G.near h' x) h.pos.le

lemma edge (h : G.Scale K) {z u : V} (hu : G.Close z u) (x y : V) (r : V → ℝ) :
    G.H x z * G.H y z * (r u-r z)^2 ≤ K^2 * G.cost x y r z := by
  rcases hu with rfl|hn
  · simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg (sq_nonneg _) (G.cost_nn _ _ _ _)
  have h1 := h.compare (G.close_symm (.inr hn)) y
  have h2 := h1.trans (le_mul_of_one_le_left
    (mul_nonneg h.pos.le (G.pos _ _).le) h.large)
  have h3 := single_le_sum (s := G.N z) (f := fun j => G.H y j * (r j-r z)^2)
    (fun j _ => mul_nonneg (G.pos _ _).le (sq_nonneg _)) hn
  unfold cost
  have h4 := mul_le_mul_of_nonneg_left h3
    (mul_nonneg (sq_nonneg K) (mul_nonneg (G.pos x z).le G.cp.le))
  linarith only [h4, mul_le_mul_of_nonneg_left h2
    (mul_nonneg (G.pos x z).le (sq_nonneg (r u-r z)))]

lemma pair (h : G.Scale K) {z u v : V} (hu : G.Close z u) (hv : G.Close z v)
    (x y : V) (r : V → ℝ) :
    G.H x u * G.H y v * (r v-r u)^2 ≤ 4*K^4 * G.cost x y r z := by
  have h1 := mul_le_mul (h.compare hu x) (h.compare hv y) (G.pos _ _).le
    (mul_nonneg h.pos.le (G.pos _ _).le)
  refine (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans ?_
  have h2 : (r v-r u)^2 ≤ 2*((r v-r z)^2 + (r u-r z)^2) := by
    nlinarith only [sq_nonneg (r v+r u-2*r z)]
  have hp := mul_nonneg (G.pos x z).le (G.pos y z).le
  have h3 := mul_le_mul_of_nonneg_left h2 hp
  have h4 : G.H x z * G.H y z * (r v-r u)^2 ≤ 4*K^2 * G.cost x y r z := by
    linarith only [h3, h.edge hu x y r, h.edge hv x y r]
  linarith only [mul_le_mul_of_nonneg_left h4 (sq_nonneg K)]

end Scale

def quotH (G : Green V) (z u i : V) := G.H u i / G.H z i

lemma quotH_mul (G : Green V) (z u i : V) : G.H z i * G.quotH z u i = G.H u i :=
  mul_div_cancel₀ _ (G.pos _ _).ne'

lemma quotH_pos (G : Green V) (z u i : V) : 0 < G.quotH z u i :=
  div_pos (G.pos _ _) (G.pos _ _)

lemma quotH_le (h : G.Scale K) {z u : V} (hu : G.Close z u) (i : V) : G.quotH z u i ≤ K := by
  apply (div_le_iff₀ (G.pos _ _)).mpr
  rw [G.symm u i, G.symm z i]
  exact h.compare hu i

lemma quotH_energy (G : Green V) (z u : V) (S : Finset V) :
    ∑ i ∈ S, G.cost z z (G.quotH z u) i ≤ 2 * G.H u u := by
  have h := G.source_energy z z (fun _ : Unit => u) (fun _ => 1) (G.quotH z u)
    (by intro i; simp [source, G.quotH_mul]) S
  simp only [Fintype.sum_unique, mul_one, mul_assoc, G.quotH_mul] at h
  linarith only [h, mul_nonneg (G.pos z z).le (sq_nonneg (G.quotH z u z))]

end ReturnBound.Green
end

noncomputable section
namespace ReturnBound.Green
open Finset Classical
variable {V : Type} {G : Green V} {K : ℝ}

lemma Scale.diag_le (h : G.Scale K) {z u : V} (hu : G.Close z u)
    (he : G.H u u = G.H z z) {p : ℝ} (hp : p < 1) (hs : G.H z u ≤ p * G.H z z) :
    G.H z z ≤ 2 * K^2 / (1-p)^2 := by
  have hm : G.H z u ≤ G.H z z := hs.trans (mul_le_of_le_one_left (G.pos _ _).le hp.le)
  have hu' : 1 ≤ G.quotH z u u := (one_le_div (G.pos z u)).mpr (he.symm ▸ hm)
  have hz' : G.quotH z u z ≤ p := (div_le_iff₀ (G.pos z z)).mpr (by rw [G.symm]; exact hs)
  have h0 := G.quotH_energy z u {z}
  rw [sum_singleton, he] at h0
  have h1 := (h.edge hu z z (G.quotH z u)).trans (mul_le_mul_of_nonneg_left h0 (sq_nonneg _))
  have h2 := pow_le_pow_left₀ (sub_nonneg.mpr hp.le)
    (sub_le_sub hu' hz' : 1-p ≤ G.quotH z u u - G.quotH z u z) 2
  apply (le_div_iff₀ (pow_pos (sub_pos.mpr hp) 2)).mpr
  apply le_of_mul_le_mul_left _ (G.pos z z)
  linarith only [h1, mul_le_mul_of_nonneg_left h2 (sq_nonneg (G.H z z))]

end ReturnBound.Green
end

noncomputable section
namespace ReturnBound.Green
open Matrix Finset
variable {V ι : Type} (G : Green V)

def tagL (a : ι → Ix → V) (t : Tag ι) := a t.1 t.2.1
def tagR (a : ι → Ix → V) (t : Tag ι) := a t.1 t.2.2

variable (a : ι → Ix → V) (C : ℝ) (x y : V)
variable [DecidableEq ι]

lemma link_symm (i j : Tag ι) : link G.H a C x y i j = link G.H a C x y j i := by
  unfold link
  rw [G.symm (a i.1 i.2.2) (a j.1 j.2.1), G.symm (a i.1 i.2.1) (a j.1 j.2.2)]
  by_cases hij : i = j
  · subst j; ring
  · rw [if_neg hij, if_neg (Ne.symm hij)]
    ring

variable [Fintype ι] (d : Tag ι → ℝ)

def coeff (t : Tag ι) := d t * G.H y (tagR a t)

omit [DecidableEq ι] in
lemma resp_source :
    (∑ i, d i * resp G.H a x y i) = G.source (tagL a) (G.coeff a y d) x := by
  refine sum_congr rfl fun i _ => ?_
  rw [G.symm (tagL a i)]
  simp only [resp, coeff, tagL, tagR]
  ring

lemma link_eval (r : V → ℝ)
    (hr : ∀ i, G.H y i * r i = G.source (tagL a) (G.coeff a y d) i) :
    (∑ i, ∑ j, d i * link G.H a C x y i j * d j) =
    ∑ i, resp G.H a x y i * (2*d i*r (tagR a i) + C*d i^2) := by
  let f (i j : Tag ι) := d i * G.H x (tagL a i) *
    (G.coeff a y d j * G.H (tagL a j) (tagR a i))
  have h1 (i j : Tag ι) : d i * link G.H a C x y i j * d j =
      f i j + f j i + (if i = j then resp G.H a x y i * (C*d i^2) else 0) := by
    change d i * (G.H x (tagL a i) * G.H (tagR a i) (tagL a j) * G.H y (tagR a j) +
        G.H x (tagL a j) * G.H (tagL a i) (tagR a j) * G.H y (tagR a i) +
        (if i = j then C else 0) * G.H x (tagL a i) * G.H y (tagR a i)) * d j = _
    rw [G.symm (tagR a i) (tagL a j)]
    simp only [f, coeff, resp, tagL, tagR]
    split
    · subst j; ring
    · ring
  have h2 (i : Tag ι) : ∑ j, f i j = d i * resp G.H a x y i * r (tagR a i) := by
    unfold f
    rw [← mul_sum, ← show G.H y (tagR a i) * r (tagR a i) =
      (∑ j, G.coeff a y d j * G.H (tagL a j) (tagR a i)) from hr _]
    simp only [resp, tagL, tagR]
    ring
  have h3 : (∑ i, ∑ j, f j i) = ∑ j, ∑ i, f j i := sum_comm
  simp only [h1, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rw [h3]
  simp_rw [h2, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  ring

end ReturnBound.Green
end

noncomputable section
namespace ReturnBound.Green
open Matrix Finset Classical
variable {V ι : Type} {G : Green V} {a : ι → Ix → V} {K : ℝ}

structure Frame (G : Green V) (a : ι → Ix → V) : Prop where
  inj : Function.Injective (fun i => a i 0)
  close : ∀ i j, G.Close (a i 0) (a i j)

def fee (K : ℝ) := 36*K^4

variable [Fintype ι]

lemma Frame.penalty (h : G.Frame a) (hk : G.Scale K) (x y : V) (r : V → ℝ) :
    (∑ i, resp G.H a x y i * (r (tagR a i) - r (tagL a i))^2) ≤
      fee K * ∑ v ∈ univ.image (fun z => a z 0), G.cost x y r v := by
  rw [sum_image (fun _ _ _ _ e => h.inj e), mul_sum, Fintype.sum_prod_type]
  refine sum_le_sum fun z _ => ?_
  rw [Fintype.sum_prod_type]
  refine le_trans (b := ∑ _ : Ix, ∑ _ : Ix, 4*K^4 * G.cost x y r (a z 0)) ?_ ?_
  · exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      hk.pair (h.close z i) (h.close z j) x y r
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, fee]
    exact le_of_eq (by ring)

lemma young_fee {C d u v m : ℝ} (hp : 0 ≤ m) :
    C * (2*m*d*u) ≤ C * (m * (2*d*v+C*d^2)) + m*(v-u)^2 := by
  linarith only [mul_nonneg hp (sq_nonneg (C*d+v-u))]

variable [DecidableEq ι]

lemma Frame.psd (h : G.Frame a) (hk : G.Scale K) (x y : V) :
    (aug (G.H x y) (resp G.H a x y) (link G.H a (fee K) x y)).PosSemidef := by
  apply aug_of (G.link_symm a (fee K) x y)
  intro t d
  let r (i : V) := G.source (tagL a) (G.coeff a y d) i / G.H y i
  have hr (i : V) : G.H y i * r i = G.source (tagL a) (G.coeff a y d) i :=
    mul_div_cancel₀ _ (G.pos _ _).ne'
  rw [G.resp_source a x y d, ← hr, G.link_eval a (fee K) x y d r hr]
  let S := univ.image (fun z => a z 0)
  have he := G.source_energy x y (tagL a) (G.coeff a y d) r hr S
  have hq : (∑ i, 2 * G.H x (tagL a i) * r (tagL a i) * G.coeff a y d i)
      = ∑ i, 2 * resp G.H a x y i * d i * r (tagL a i) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [coeff, resp, tagL, tagR]
    ring
  rw [hq] at he
  have hm (i : Tag ι) : 0 ≤ resp G.H a x y i :=
    mul_nonneg (G.pos _ _).le (G.pos _ _).le
  have hu := sum_le_sum (s := univ) fun i _ =>
    young_fee (C := fee K) (d := d i) (u := r (tagL a i)) (v := r (tagR a i)) (hm i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hu
  have hc : 0 < fee K := by have := hk.pos; unfold fee; positivity
  have hl : G.H y x * r x ^ 2 ≤
      ∑ i, resp G.H a x y i * (2*d i*r (tagR a i) + fee K*d i^2) := by
    apply le_of_mul_le_mul_left _ hc
    have ht := h.penalty hk x y r
    change _ ≤ fee K * ∑ v ∈ S, G.cost x y r v at ht
    linarith only [mul_le_mul_of_nonneg_left he hc.le, ht, hu,
      mul_nonneg hc.le (mul_nonneg (G.pos x y).le (sq_nonneg (r y)))]
  rw [G.symm x y]
  linarith only [hl, mul_nonneg (G.pos y x).le (sq_nonneg (t+r x))]

end ReturnBound.Green
end

noncomputable section
namespace ReturnBound.Green
open Finset Classical
variable {V ι : Type} (G : Green V) (a : ι → Ix → V)

def jump (z w : ι) (i j : Ix) :=
  |G.quotH (a z 0) (a z i) (a w j) - G.quotH (a z 0) (a z i) (a w 0)|

def fluct (z w : ι) :=
  (if w = z then (1:ℝ) else 0) + ∑ i, ∑ j, G.jump a z w i j

def eps (z w : ι) := min (G.fluct a z w) (G.fluct a w z)

def factor (K : ℝ) := K^2 + fee K

def charge (K : ℝ) (z w : ι) := G.eps a z w * (factor K * G.H (a z 0) (a w 0))^3

lemma charge_symm (K : ℝ) (z w : ι) : G.charge a K z w = G.charge a K w z := by
  unfold charge eps
  rw [min_comm, G.symm]

lemma fluct_nn (z w : ι) : 0 ≤ G.fluct a z w := by
  unfold fluct
  exact add_nonneg (by split <;> norm_num)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

lemma jump_le (z w : ι) (i j : Ix) : G.jump a z w i j ≤ G.fluct a z w := by
  have hp (k l : Ix) : 0 ≤ G.jump a z w k l := abs_nonneg _
  apply le_trans (b := ∑ k, ∑ l, G.jump a z w k l)
  · exact (single_le_sum (f := G.jump a z w i) (fun l _ => hp i l) (mem_univ j)).trans
      (single_le_sum (f := fun k => ∑ l, G.jump a z w k l)
        (fun k _ => sum_nonneg fun l _ => hp k l) (mem_univ i))
  exact le_add_of_nonneg_left (by split <;> norm_num)

variable {G a} {K : ℝ}

lemma factor_big (K : ℝ) : K^2 ≤ factor K :=
  le_add_of_nonneg_right (by unfold fee; positivity)

lemma approx_entry (h : G.Frame a) (hk : G.Scale K) (z w : ι) (i j : Ix) :
    |G.H (a z i) (a w j) - G.quotH (a z 0) (a z i) (a w 0) * G.H (a z 0) (a w j)| ≤
      G.fluct a z w * (factor K * G.H (a z 0) (a w 0)) := by
  have he : G.H (a z i) (a w j) - G.quotH (a z 0) (a z i) (a w 0) * G.H (a z 0) (a w j) =
      (G.quotH (a z 0) (a z i) (a w j) - G.quotH (a z 0) (a z i) (a w 0)) * G.H (a z 0) (a w j) := by
    rw [sub_mul, mul_comm (G.quotH _ _ (a w j)), G.quotH_mul]
  rw [he, abs_mul, abs_of_pos (G.pos _ _)]
  refine mul_le_mul (G.jump_le a z w i j) ?_ (G.pos _ _).le (G.fluct_nn a z w)
  refine (hk.compare (h.close w j) _).trans (mul_le_mul_of_nonneg_right ?_ (G.pos _ _).le)
  exact (by nlinarith only [hk.one, factor_big K])

lemma approx_both (h : G.Frame a) (hk : G.Scale K) (z w : ι) (i j : Ix) :
    |G.H (a z i) (a w j) - G.quotH (a z 0) (a z i) (a w 0) * G.H (a z 0) (a w j)| ≤
      G.eps a z w * (factor K * G.H (a z 0) (a w 0)) := by
  unfold eps
  rcases le_total (G.fluct a z w) (G.fluct a w z) with he|he
  · rw [min_eq_left he]; exact approx_entry h hk z w i j
  rw [min_eq_right he]
  have ht := approx_entry h hk w z j i
  unfold quotH at ht ⊢
  rw [G.symm (a w j) (a z i), G.symm (a w j) (a z 0), G.symm (a w 0) (a z 0),
    G.symm (a w 0) (a z i)] at ht
  refine le_trans (le_of_eq ?_) ht
  congr 2
  ring

lemma Frame.admissible (h : G.Frame a) (hk : G.Scale K) :
    Admissible G.H a (fee K) K (G.charge a K) := by
  intro z w
  have hε := le_min (G.fluct_nn a z w) (G.fluct_nn a w z)
  have hb := mul_nonneg ((sq_nonneg _).trans (factor_big K)) (G.pos (a z 0) (a w 0)).le
  refine ⟨factor K * G.H (a z 0) (a w 0), G.eps a z w, fun i => G.quotH (a z 0) (a z i) (a w 0),
    fun j => G.H (a z 0) (a w j), ?_, rfl, mul_nonneg hε (pow_nonneg hb _)⟩
  constructor
  · intro x i
    rw [abs_of_pos (G.pos _ _)]
    exact (hk.compare (h.close z i) x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (G.pos _ _).le) hk.pos.le)
  · intro x i
    rw [abs_of_pos (G.pos _ _)]
    exact (hk.compare (h.close w i) x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (G.pos _ _).le) hk.pos.le)
  · intro i j
    rw [abs_of_pos (G.pos _ _)]
    refine (hk.compare (h.close w j) _).trans ?_
    rw [G.symm (a z i) (a w 0)]
    refine (mul_le_mul_of_nonneg_left (hk.compare (h.close z i) _) hk.pos.le).trans ?_
    rw [G.symm (a w 0) (a z 0), ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (factor_big K) (G.pos _ _).le
  · intro i j
    rw [abs_of_pos (mul_pos (G.quotH_pos _ _ _) (G.pos _ _))]
    refine (mul_le_mul (quotH_le hk (h.close z i) _) (hk.compare (h.close w j) _)
      (G.pos _ _).le hk.pos.le).trans ?_
    rw [← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (factor_big K) (G.pos _ _).le
  · exact approx_both h hk z w
  · rintro rfl
    have he : 1 ≤ G.eps a z z := by
      simp only [eps, min_self, fluct, if_true]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
    have hf : |fee K| ≤ factor K * G.H (a z 0) (a z 0) := by
      rw [abs_of_nonneg (by unfold fee; positivity : 0 ≤ fee K)]
      exact (le_add_of_nonneg_left (sq_nonneg K)).trans
        (le_mul_of_one_le_right ((sq_nonneg _).trans (factor_big K)) (G.diag _))
    exact ⟨hf, hf.trans (le_mul_of_one_le_left hb he)⟩

end ReturnBound.Green
end

noncomputable section
namespace ReturnBound.Green
open Finset Classical
variable {V ι : Type} {G : Green V} {a : ι → Ix → V} {K B M : ℝ}
variable [Fintype ι]

def FourthBound (G : Green V) (M : ℝ) : Prop :=
  ∀ x (s : Finset V), ∑ y ∈ s, G.H x y ^ 4 ≤ M^4

lemma Frame.jump_sum (h : G.Frame a) (hk : G.Scale K)
    (hb : 1 ≤ B) (hd : ∀ x, G.H x x ≤ B) (hm : G.FourthBound M) (z : ι) (i j : Ix) :
    ∑ w, G.jump a z w i j * G.H (a z 0) (a w 0)^3 ≤ 2*K*B*M^2 := by
  let H (w : ι) := G.H (a z 0) (a w 0)
  let r := G.quotH (a z 0) (a z i)
  let S := univ.image (fun w => a w 0)
  have hs : ∑ w, G.cost (a z 0) (a z 0) r (a w 0) ≤ 2 * B := by
    have ht := G.quotH_energy (a z 0) (a z i) S
    unfold S at ht
    rw [sum_image (fun _ _ _ _ e => h.inj e)] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (hd _) (by norm_num))
  have h1 : ∑ w, (G.jump a z w i j * H w)^2 ≤ (2*K*B)^2 := by
    apply le_trans (b := ∑ w, K^2 * G.cost (a z 0) (a z 0) r (a w 0))
    · refine sum_le_sum fun w _ => ?_
      rw [mul_pow, jump, sq_abs, mul_comm, sq (H w)]
      exact hk.edge (h.close w j) _ _ _
    · rw [← mul_sum]
      have hb' : 2 * B ≤ 4 * B^2 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left (hs.trans hb') (sq_nonneg K)]
  have h2 : ∑ w, (H w ^ 2)^2 ≤ M^4 := by
    have ht := hm (a z 0) S
    unfold S at ht
    rw [sum_image (fun _ _ _ _ e => h.inj e)] at ht
    simp_rw [← pow_mul]
    exact ht
  have he (w : ι) : G.jump a z w i j * G.H (a z 0) (a w 0)^3 =
      G.jump a z w i j * H w * H w^2 := by unfold H; ring
  simp_rw [he]
  have hk' := hk.pos
  have hp : 0 < B := by linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow (2*K*B), ← pow_mul]
  exact (sum_mul_sq_le_sq_mul_sq univ (fun w => G.jump a z w i j * H w)
    (fun w => H w^2)).trans (mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

def chargeC (K B : ℝ) := (B^3 + 9*(2*K*B)) * (factor K)^3

lemma Frame.charge_sum (h : G.Frame a) (hk : G.Scale K)
    (hb : 1 ≤ B) (hd : ∀ x, G.H x x ≤ B) (hm : G.FourthBound M) (hm' : 1 ≤ M)
    (z : ι) : ∑ w, G.charge a K z w ≤ chargeC K B * M^2 := by
  let H (w : ι) := G.H (a z 0) (a w 0)
  have hh : (∑ w, (if w = z then (1:ℝ) else 0) * H w^3) ≤ B^3 * M^2 := by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    exact (pow_le_pow_left₀ (G.pos _ _).le (hd _) _).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm'))
  have hf : ∑ w, (∑ i, ∑ j, G.jump a z w i j) * H w^3 ≤ 9*(2*K*B)*M^2 := by
    simp_rw [sum_mul]
    rw [sum_comm]
    apply le_trans (b := ∑ _ : Ix, ∑ _ : Ix, 2*K*B*M^2)
    · refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun j _ => h.jump_sum hk hb hd hm z i j
    · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
  apply le_trans (b := (∑ w, G.fluct a z w * H w^3) * (factor K)^3)
  · rw [sum_mul]
    refine sum_le_sum fun w _ => ?_
    unfold charge H
    rw [mul_pow, mul_comm ((factor K)^3), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (G.pos _ _).le _))
      (pow_nonneg ((sq_nonneg _).trans (factor_big _)) _)
  · simp only [fluct, add_mul, sum_add_distrib]
    unfold chargeC
    linarith only [mul_le_mul_of_nonneg_right (add_le_add hh hf)
      (pow_nonneg ((sq_nonneg _).trans (factor_big K)) 3)]

end ReturnBound.Green
end

noncomputable section
namespace ReturnBound
open Finset Classical Filter Topology Matrix
variable {V : Type}

def block (Q : V → V → ℝ) (a : Ix → V) : Mat3 := Matrix.of fun i j => Q (a i) (a j)

lemma tend_det {α : Type} {l : Filter α} {A : α → Mat3} {B : Mat3}
    (h : ∀ i j, Tendsto (fun x => A x i j) l (𝓝 (B i j))) :
    Tendsto (fun x => (A x).det) l (𝓝 B.det) := by
  have ht : Tendsto A l (𝓝 B) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)
  exact (continuous_id.matrix_det (n := Ix) (R := ℝ)).continuousAt.tendsto.comp ht

namespace Green
variable (G : Green V)

def Q (x y : V) := ∑' i, G.H x i * G.H y i

lemma Qsym (x y : V) : G.Q x y = G.Q y x := by
  exact tsum_congr fun i => mul_comm _ _

lemma Qhas (x y : V) : HasSum (fun i => G.H x i * G.H y i) (G.Q x y) :=
  (G.hs x y).hasSum

lemma Qsq (x : V) : HasSum (fun i => G.H x i ^ 2) (G.Q x x) := by
  simp_rw [sq]
  exact G.Qhas x x

lemma Qone (x : V) : 1 ≤ G.Q x x := by
  have ht := (G.sqsum x).sum_le_tsum {x} (fun _ _ => sq_nonneg _)
  rw [sum_singleton, (G.Qsq x).tsum_eq] at ht
  exact (one_le_pow₀ (G.diag x)).trans ht

lemma Qpartial (x : V) (S : Finset V) : ∑ i ∈ S, G.H i x ^ 2 ≤ G.Q x x := by
  simp_rw [show ∀ i, G.H i x = G.H x i from fun i => G.symm i x]
  exact ((G.sqsum x).sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq (G.Qsq x).tsum_eq

lemma gram_limit (a : Ix → V) (i j : Ix) :
    Tendsto (fun X => gram G.H a X i j) atTop (𝓝 (block G.Q a i j)) := by
  simp only [gram, block, Matrix.of_apply]
  simp_rw [show ∀ x, G.H x (a i) = G.H (a i) x from fun x => G.symm _ _,
    show ∀ x, G.H x (a j) = G.H (a j) x from fun x => G.symm _ _]
  exact G.Qhas _ _

def RankBound (c R : ℝ) : Prop :=
  ∀ z, ∃ a : Ix → V, a 0 = z ∧ (∀ i, G.Close z (a i)) ∧
     c*R^3 < (block G.Q a).det

def ThirdBound (o : V) (T : ℝ) : Prop :=
  ∀ X : Finset V, (∑ x ∈ X, ∑ y ∈ X, G.H o x * G.H x y * G.H y o) ≤ T

variable {G} {K B M R c T : ℝ}

lemma cubic_algebra {P D μ : ℝ} (hR : 0 < R) (hμ : R/2 < μ)
    (h : (2*c*R^2*μ)^2 ≤ T * (2*(P*R^2)*D*μ)) :
    c^2*R^3 ≤ T*P*D := by
  have hp : 0 < μ := by linarith
  apply le_of_mul_le_mul_right _ (show 0 < 2*R^2*μ by positivity)
  have ht := mul_le_mul_of_nonneg_left hμ.le
    (show 0 ≤ 4*c^2*R^4*μ by positivity)
  linarith only [ht,h]

lemma bound (hk : G.Scale K) (hb : 1 ≤ B) (hd : ∀ x, G.H x x ≤ B)
    (hm : G.FourthBound M) (hm' : 1 ≤ M) (o : V) (hq : ∀ x, G.Q x x = R)
    (hc : 0 ≤ c) (hr : G.RankBound c R) (ht : 0 < T) (hu : G.ThirdBound o T) :
    c^2 * R^3 ≤ T * price K * (chargeC K B * M^2) := by
  have hR : 0 < R := (zero_lt_one.trans_le (G.Qone o)).trans_eq (hq o)
  have hh : Tendsto (fun S : Finset V => ∑ i ∈ S, G.H o i ^ 2) atTop (𝓝 R) :=
    hq o ▸ G.Qsq o
  obtain ⟨S,hS⟩ := (hh.eventually_const_lt (half_lt_self hR)).exists
  choose a ha ha' ha'' using hr
  let A (z : S) := a z
  have hz (z : S) : A z 0 = z := ha _
  have hf : G.Frame A := by
    constructor
    · exact fun z w e => Subtype.ext ((hz z).symm.trans (e.trans (hz w)))
    · intro z i
      rw [hz]
      exact ha' _ _
  have hdet : ∀ᶠ X in atTop, ∀ z : S, c*R^3 < (gram G.H (A z) X).det :=
    eventually_all.mpr fun z => (tend_det (G.gram_limit (A z))).eventually_const_lt (ha'' z)
  have hpos : ∀ᶠ X in atTop, ∀ z : S, 0 < gram G.H (A z) X 0 0 :=
    eventually_all.mpr fun z => (G.gram_limit (A z) 0 0).eventually_const_lt
      (zero_lt_one.trans_le (G.Qone _))
  obtain ⟨X,hX,hp⟩ := (hdet.and hpos).exists
  have hmS : R/2 < ∑ z : S, G.H o (A z 0)^2 := by
    simp_rw [hz]
    rw [sum_coe_sort S (fun x => G.H o x ^ 2)]
    exact hS
  refine cubic_algebra hR hmS (finite_three o X hR hc ht
    (fun v => (G.Qpartial v X).trans_eq (hq v)) (fun z => (hX z).le)
    hp (hu X) (hf.admissible hk) (hf.charge_sum hk hb hd hm hm') ?_ (hf.psd hk))
  intro w
  simp_rw [show ∀ z, G.charge A K z w = G.charge A K w z from fun z => G.charge_symm _ _ _ _]
  exact hf.charge_sum hk hb hd hm hm' w

end Green
end ReturnBound
end

noncomputable section
namespace ReturnBound
open Finset Classical Filter Topology

variable {V : Type}

def tri (a b c : ℝ) := 1 + 2*a*b*c - a^2 - b^2 - c^2

def Projects (B : V → V → ℝ) : Prop :=
  ∀ (x y z t : V) (a b c : ℝ),
    (a*B x t + b*B y t + c*B z t)^2 ≤
      a^2 + b^2 + c^2 + 2*a*b*B x y + 2*a*c*B x z + 2*b*c*B y z

structure Sphere (B : V → V → ℝ) : Prop where
  one : ∀ x, B x x = 1
  sym : ∀ x y, B x y = B y x
  nn : ∀ x y, 0 ≤ B x y
  le : ∀ x y, B x y ≤ 1
  proj : Projects B

variable {B : V → V → ℝ}

lemma Sphere.sep (h : Sphere B) {o y z : V} (hlt : B o z < B o y) :
    0 < 1 - B y z ^ 2 := by
  have ht := h.proj y z o o 1 (-1) 0
  rw [h.sym y o, h.sym z o] at ht
  have hm : B y z < 1 := by nlinarith only [ht, sq_pos_of_pos (sub_pos.mpr hlt)]
  nlinarith only [mul_pos (sub_pos.mpr hm) (add_pos_of_pos_of_nonneg zero_lt_one (h.nn y z))]

lemma Sphere.relation (h : Sphere B) (x y z t : V)
    (hp : 0 < 1 - B y z ^ 2) (hd : tri (B x y) (B x z) (B y z) ≤ 0) :
    (1-B y z^2) * B x t =
      (B x y - B x z*B y z) * B y t + (B x z - B x y*B y z) * B z t := by
  let a := 1-B y z^2
  let b := B x z*B y z-B x y
  let c := B x y*B y z-B x z
  have ht := h.proj x y z t a b c
  have he : a^2 + b^2 + c^2 + 2*a*b*B x y + 2*a*c*B x z + 2*b*c*B y z =
      a * tri (B x y) (B x z) (B y z) := by unfold a b c tri; ring
  rw [he] at ht
  have hx := sq_eq_zero_iff.mp (le_antisymm (ht.trans (mul_nonpos_of_nonneg_of_nonpos hp.le hd)) (sq_nonneg _))
  unfold a b c at hx
  linarith only [hx]

def Spans (B : V → V → ℝ) (o x y : V) :=
  ∃ a b : ℝ, ∀ t, B o t = a * B x t + b * B y t

lemma Sphere.advance (h : Sphere B) {o x y z : V} (hs : Spans B o x y)
    (hlt : B o z < B o y) (hd : tri (B x y) (B x z) (B y z) ≤ 0) :
    Spans B o y z := by
  obtain ⟨a,b,hab⟩ := hs
  have hp := h.sep hlt
  refine ⟨a*(B x y-B x z*B y z)/(1-B y z^2) + b,
    a*(B x z-B x y*B y z)/(1-B y z^2), fun t => ?_⟩
  rw [hab]
  field_simp
  linarith only [congrArg (fun r => a*r) (h.relation x y z t hp hd)]

lemma Sphere.large (h : Sphere B) {o x y : V} (hs : Spans B o x y) :
    1-B x y^2 ≤ B o x^2 + B o y^2 := by
  obtain ⟨a,b,hab⟩ := hs
  have he : 1 = a * B o x + b * B o y := by
    simpa only [h.one, h.sym x o, h.sym y o] using hab o
  have hx : B o x = a+b*B x y := by simpa only [h.one, mul_one, h.sym y x] using hab x
  have hy : B o y = a*B x y+b := by simpa only [h.one, mul_one] using hab y
  have h0 : 1-B x y^2 = B o x^2 + B o y^2 - 2*B o x*B o y*B x y := by
    calc
      _ = (a * B o x + b * B o y) * (1-B x y^2) := by rw [← he, one_mul]
      _ = _ := by rw [hx,hy]; ring
  linarith only [h0, mul_nonneg (mul_nonneg (h.nn o x) (h.nn o y)) (h.nn x y)]

lemma Sphere.rank (h : Sphere B) {N : V → Finset V} (o : V)
    (hadj : ∀ x y, y ∈ N x → x ∈ N y)
    (htr : ∀ x y, y ∈ N x → ∃ u ∈ N o, B x y = B o u)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hd : ∀ x, ∃ y ∈ N x, 0 < B o y ∧ B o y ≤ p * B o x) :
    ∃ y x z, x ∈ N y ∧ z ∈ N y ∧ 0 < tri (B x y) (B x z) (B y z) := by
  by_contra! hbad
  have walk (n : ℕ) : ∃ x y, y ∈ N x ∧ Spans B o x y ∧ B o x ≤ p^n ∧ B o y < B o x ∧
      0 < B o y ∧ B o y ≤ p * B o x := by
    induction n with
    | zero =>
      obtain ⟨y,hy,h1,h2⟩ := hd o
      refine ⟨o,y,hy,⟨1,0,fun t => by ring⟩,by rw [pow_zero, h.one], h2.trans_lt ?_, h1,h2⟩
      rw [h.one,mul_one]
      exact hp'
    | succ n ih =>
      obtain ⟨x,y,hxy,hs,hx,_,hy,hy'⟩ := ih
      obtain ⟨z,hz,h1,h2⟩ := hd y
      have ht := h2.trans_lt (mul_lt_of_lt_one_left hy hp')
      have hs' := h.advance hs ht (hbad y x z (hadj x y hxy) hz)
      exact ⟨y,z,hz,hs',by rw [pow_succ']; exact hy'.trans (mul_le_mul_of_nonneg_left hx hp.le),
        ht,h1,h2⟩
  have ht : Tendsto (fun n : ℕ => (p^n)^2 + (p^n)^2) atTop (𝓝 0) := by
    have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp').pow 2
    simpa using hs.add hs
  have he : ∀ᶠ n : ℕ in atTop, ∀ u : N o, 0 < 1 - B o u^2 →
      (p^n)^2 + (p^n)^2 < 1 - B o u^2 := by
    apply eventually_all.mpr
    intro u
    by_cases hu : 0 < 1-B o u^2
    · exact (ht.eventually_lt_const hu).mono fun n hn _ => hn
    · exact Eventually.of_forall fun n h0 => False.elim (hu h0)
  obtain ⟨n,hn⟩ := he.exists
  obtain ⟨x,y,hxy,hs,hx,hlt,_⟩ := walk n
  obtain ⟨u,hu,heq⟩ := htr x y hxy
  have h0 := h.sep hlt
  have h1 := (h.large hs).trans (add_le_add (pow_le_pow_left₀ (h.nn _ _) hx 2)
    (pow_le_pow_left₀ (h.nn _ _) (hlt.le.trans hx) 2))
  rw [heq] at h0 h1
  exact (hn ⟨u,hu⟩ h0).not_ge h1

end ReturnBound
end

noncomputable section
namespace ReturnBound
open Finset Classical Filter Topology

variable {V : Type} {B : V → V → ℝ}

lemma Sphere.limit {A : ℕ → V → V → ℝ} {l : Filter ℕ} [l.NeBot]
    (ha : ∀ n, Sphere (A n))
    (ht : ∀ x y, Tendsto (fun n => A n x y) l (𝓝 (B x y))) : Sphere B := by
  constructor
  · intro x
    exact tendsto_nhds_unique (ht x x) (by simp_rw [fun n => (ha n).one x]; exact tendsto_const_nhds)
  · intro x y
    exact tendsto_nhds_unique (ht x y) (by simp_rw [fun n => (ha n).sym x y]; exact ht y x)
  · exact fun x y => ge_of_tendsto (ht x y) (Eventually.of_forall fun n => (ha n).nn x y)
  · exact fun x y => le_of_tendsto (ht x y) (Eventually.of_forall fun n => (ha n).le x y)
  · intro x y z t a b c
    have h1 := ((((ht x t).const_mul a).add ((ht y t).const_mul b)).add
      ((ht z t).const_mul c)).pow 2
    have h2 := ((((ht x y).const_mul (2*a*b)).const_add (a^2+b^2+c^2)).add
      ((ht x z).const_mul (2*a*c))).add ((ht y z).const_mul (2*b*c))
    exact le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun n => (ha n).proj x y z t a b c)

lemma tend_tri {l : Filter ℕ} {A : ℕ → V → V → ℝ}
    (ht : ∀ x y, Tendsto (fun n => A n x y) l (𝓝 (B x y))) (x y z : V) :
    Tendsto (fun n => tri (A n x y) (A n x z) (A n y z)) l
      (𝓝 (tri (B x y) (B x z) (B y z))) := by
  exact (((((((ht x y).const_mul 2).mul (ht x z)).mul (ht y z)).const_add 1).sub
    ((ht x y).pow 2)).sub ((ht x z).pow 2)).sub ((ht y z).pow 2)

lemma uniform_rank (P : (V → V → ℝ) → Prop)
    (hs : ∀ B, P B → Sphere B)
    (hl : ∀ (l : Filter ℕ) [l.NeBot] (A : ℕ → V → V → ℝ) (B : V → V → ℝ),
      (∀ n, P (A n)) → (∀ x y, Tendsto (fun n => A n x y) l (𝓝 (B x y))) → P B)
    (N : V → Finset V)
    (hr : ∀ B, P B → ∃ y x z, x ∈ N y ∧ z ∈ N y ∧ 0 < tri (B x y) (B x z) (B y z)) :
    ∃ c : ℝ, 0 < c ∧ ∀ B, P B →
      ∃ y x z, x ∈ N y ∧ z ∈ N y ∧ c < tri (B x y) (B x z) (B y z) := by
  by_contra! bad
  choose A ha hbad using fun n : ℕ => bad (1/((n:ℝ)+1)) (by positivity)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hlim (x y : V) : ∃ r : ℝ, Tendsto (fun n => A n x y) l (𝓝 r) := by
    let u := l.map (fun n => A n x y)
    have hu : (u : Filter ℝ) ≤ 𝓟 (Set.Icc 0 1) := by
      apply le_principal_iff.mpr
      change ∀ᶠ n in (l : Filter ℕ), A n x y ∈ Set.Icc (0:ℝ) 1
      exact Eventually.of_forall fun n => ⟨(hs _ (ha n)).nn x y,(hs _ (ha n)).le x y⟩
    obtain ⟨r,_,h⟩ := isCompact_Icc.ultrafilter_le_nhds u hu
    exact ⟨r,h⟩
  choose B hb using hlim
  obtain ⟨y,x,z,hx,hz,ht⟩ := hr B (hl l A B ha hb)
  have ht' : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  exact ht.not_ge (le_of_tendsto_of_tendsto (tend_tri hb x y z) ht'
    (Eventually.of_forall fun n => hbad n y x z hx hz))

end ReturnBound
end

noncomputable section
namespace ReturnBound
open Finset Classical Filter Topology SimpleGraph Cubic
variable {V : Type} (X : Net V)

def Invar (B : V → V → ℝ) := ∀ (φ : X.G ≃g X.G) x y, B (φ x) (φ y) = B x y

lemma invar_diag {B : V → V → ℝ} (h : Invar X B) (x : V) : B x x = B X.o X.o := by
  obtain ⟨φ,e⟩ := X.tr X.o x
  simpa only [e] using h φ X.o X.o

lemma small_neighbor (x : V) (f : V → ℝ) {m : ℝ}
    (h : ∑ y ∈ X.N x, f y ≤ X.d * m) : ∃ y ∈ X.N x, f y ≤ m := by
  have hn : (X.N x).Nonempty := by
    rw [← card_pos]
    exact Nat.cast_pos (α := ℝ) |>.mp (by rw [X.deg]; exact X.dp)
  by_contra! he
  have ht := sum_lt_sum_of_nonempty hn he
  rw [sum_const, nsmul_eq_mul, X.deg] at ht
  exact ht.not_ge h

def Profile (p : ℝ) (B : V → V → ℝ) := Sphere B ∧ Invar X B ∧
  ∀ x, ∑ y ∈ X.N x, B X.o y ≤ X.d * (p * B X.o x)

variable {X} {p : ℝ} {B : V → V → ℝ}

lemma Profile.pos (h : Profile X p B) (x : V) : 0 < B X.o x := by
  have aux (u v : V) (he : X.G.Adj u v) (hv : 0 < B X.o v) : 0 < B X.o u := by
    by_contra! hu
    have ht := (single_le_sum (f := B X.o) (fun y _ => h.1.nn _ _) (X.memN.mpr he)).trans (h.2.2 u)
    rw [le_antisymm hu (h.1.nn _ _), mul_zero, mul_zero] at ht
    exact hv.not_ge ht
  have path {u v : V} (w : X.G.Walk u v) (hv : 0 < B X.o v) : 0 < B X.o u := by
    induction w with
    | nil => exact hv
    | cons he w ih => exact aux _ _ he (ih hv)
  exact path (X.conn x X.o).some (by rw [h.1.one]; norm_num)

lemma Profile.rank (h : Profile X p B) (hp : 0 < p) (hp' : p < 1) :
    ∃ y x z, x ∈ X.N y ∧ z ∈ X.N y ∧ 0 < tri (B x y) (B x z) (B y z) := by
  apply h.1.rank X.o (fun _ _ he => X.memN.mpr (X.memN.mp he).symm) _ hp hp'
  · intro x
    obtain ⟨y,hy,ht⟩ := small_neighbor X x _ (h.2.2 x)
    exact ⟨y,hy,h.pos y,ht⟩
  · intro x y he
    obtain ⟨φ,e⟩ := X.tr x X.o
    refine ⟨φ y,X.memN.mpr ?_,?_⟩
    · rw [← e]
      exact φ.map_rel_iff.mpr (X.memN.mp he)
    · rw [← e,h.2.1]

lemma profile_limit (X : Net V) (p : ℝ) (l : Filter ℕ) [l.NeBot]
    (A : ℕ → V → V → ℝ) (B : V → V → ℝ) (ha : ∀ n, Profile X p (A n))
    (ht : ∀ x y, Tendsto (fun n => A n x y) l (𝓝 (B x y))) : Profile X p B := by
  refine ⟨Sphere.limit (fun n => (ha n).1) ht, ?_, ?_⟩
  · intro φ x y
    exact tendsto_nhds_unique (ht (φ x) (φ y)) (by
      simp_rw [fun n => (ha n).2.1 φ x y]; exact ht x y)
  · intro x
    exact le_of_tendsto_of_tendsto (tendsto_finsetSum (X.N x) (fun y _ => ht X.o y))
      (((ht X.o x).const_mul p).const_mul X.d) (Eventually.of_forall fun n => (ha n).2.2 x)

def RankConstant (X : Net V) (p c : ℝ) : Prop :=
  ∀ B, Profile X p B →
    ∃ y x z, x ∈ X.N y ∧ z ∈ X.N y ∧ c < tri (B x y) (B x z) (B y z)

lemma rank_constant (X : Net V) (hp : 0 < p) (hp' : p < 1) :
    ∃ c, 0 < c ∧ RankConstant X p c :=
  uniform_rank (Profile X p) (fun _ h => h.1) (profile_limit X p) X.N
    (fun _ h => h.rank hp hp')

end ReturnBound
end

noncomputable section
namespace ReturnBound.Green
open Finset Classical Matrix Filter Topology

variable {V : Type} (G : Green V)

def normal (R : ℝ) (x y : V) := G.Q x y / R

lemma Qnn (x y : V) : 0 ≤ G.Q x y :=
  tsum_nonneg fun _ => mul_nonneg (G.pos _ _).le (G.pos _ _).le

lemma Q4 (x y z t : V) (a b c d : ℝ) :
    0 ≤ a^2 * G.Q x x + b^2 * G.Q y y + c^2 * G.Q z z + d^2 * G.Q t t +
      2*a*b * G.Q x y + 2*a*c * G.Q x z + 2*b*c * G.Q y z +
      2*a*d * G.Q x t + 2*b*d * G.Q y t + 2*c*d * G.Q z t := by
  have h1 := (((G.Qsq x).mul_left (a^2)).add ((G.Qsq y).mul_left (b^2))).add
    ((G.Qsq z).mul_left (c^2))
  have h2 := ((h1.add ((G.Qsq t).mul_left (d^2))).add ((G.Qhas x y).mul_left (2*a*b))).add
    ((G.Qhas x z).mul_left (2*a*c))
  have h3 := (((h2.add ((G.Qhas y z).mul_left (2*b*c))).add ((G.Qhas x t).mul_left
    (2*a*d))).add ((G.Qhas y t).mul_left (2*b*d))).add ((G.Qhas z t).mul_left (2*c*d))
  rw [← h3.tsum_eq]
  refine tsum_nonneg fun i => ?_
  linarith only [sq_nonneg (a * G.H x i + b * G.H y i + c * G.H z i + d * G.H t i)]

variable {G} {R : ℝ}

lemma norm_identity (hR : 0 < R) (G : Green V) (x y : V) :
    G.Q x y = R * G.normal R x y := (mul_div_cancel₀ _ hR.ne').symm

lemma norm_projects (hR : 0 < R) (hq : ∀ x, G.Q x x = R) : Projects (G.normal R) := by
  intro x y z t a b c
  let d := a*G.normal R x t + b*G.normal R y t + c*G.normal R z t
  have ht := G.Q4 x y z t a b c (-d)
  rw [hq,hq,hq,hq,norm_identity hR G x y,norm_identity hR G x z,norm_identity hR G y z,
    norm_identity hR G x t,norm_identity hR G y t,norm_identity hR G z t] at ht
  unfold d at ht
  apply le_of_mul_le_mul_left _ hR
  linarith only [ht]

lemma norm_sphere (hR : 0 < R) (hq : ∀ x, G.Q x x = R) : Sphere (G.normal R) := by
  have hp := norm_projects hR hq
  refine ⟨fun x => by rw [normal,hq,div_self hR.ne'], fun x y => by
    rw [normal,normal,G.Qsym], fun x y => div_nonneg (G.Qnn x y) hR.le, ?_, hp⟩
  intro x y
  nlinarith only [hp x x x y 1 0 0, sq_nonneg (G.normal R x y-1)]

lemma tri_block (hR : 0 < R) (hq : ∀ x, G.Q x x = R) (x y z : V) :
    (block G.Q ![y,x,z]).det =
      tri (G.normal R x y) (G.normal R x z) (G.normal R y z) * R^3 := by
  simp [block, Ix, Matrix.det_fin_three, hq]
  rw [G.Qsym y x, G.Qsym z x, G.Qsym z y]
  simp only [norm_identity hR G x y,norm_identity hR G x z,norm_identity hR G y z,tri]
  ring

end ReturnBound.Green
end

noncomputable section
namespace ReturnBound
open Finset Classical Filter Topology SimpleGraph Cubic
variable {V : Type} {X : Net V} {G : Green V} {p c R : ℝ}

structure Fits (X : Net V) (p : ℝ) (G : Green V) : Prop where
  nb : G.N = X.N
  inv : Invar X G.H
  avg : 1 ≤ G.c * (X.d * p)

def localK (X : Net V) (p : ℝ) := max 1 (X.d * p)
def localB (X : Net V) (p : ℝ) := max 1 (2 * localK X p ^ 2 / (1-p)^2)

lemma Green.Qstep (G : Green V) (o x : V) :
    G.c * ∑ y ∈ G.N x, G.Q o y ≤ G.Q o x := by
  have hh : HasSum (fun i => G.c * ∑ y ∈ G.N x, G.H o i * G.H y i)
      (G.c * ∑ y ∈ G.N x, G.Q o y) := by
    apply HasSum.mul_left
    exact hasSum_sum fun y _ => G.Qhas o y
  refine hasSum_le ?_ hh (G.Qhas o x)
  intro i
  rw [← mul_sum,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (G.pos _ _).le
  simp_rw [show ∀ y, G.H y i = G.H i y from fun y => G.symm y i]
  exact G.hstep i x

namespace Fits

lemma kin (h : Fits X p G) : G.Scale (localK X p) :=
  ⟨le_max_left _ _, h.avg.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) G.cp.le)⟩

lemma invQ (h : Fits X p G) : Invar X G.Q := by
  intro φ x y
  unfold Green.Q
  rw [← Equiv.tsum_eq φ.toEquiv (fun i => G.H (φ x) i * G.H (φ y) i)]
  refine tsum_congr fun i => ?_
  exact congrArg₂ (· * ·) (h.inv φ x i) (h.inv φ y i)

lemma av (h : Fits X p G) (x : V) (f : V → ℝ) (hp : 0 ≤ f x)
    (hf : G.c * ∑ y ∈ G.N x, f y ≤ f x) :
    ∑ y ∈ X.N x, f y ≤ X.d * (p * f x) := by
  apply le_of_mul_le_mul_left _ G.cp
  rw [← h.nb, ← mul_assoc X.d, ← mul_assoc G.c]
  exact hf.trans (le_mul_of_one_le_left hp h.avg)

lemma diag_le (h : Fits X p G) (hp : p < 1) (z : V) : G.H z z ≤ localB X p := by
  have ha := h.av z (G.H z) (G.pos z z).le (G.hstep z z)
  obtain ⟨u,hu,ht⟩ := small_neighbor X z _ ha
  have he : G.H u u = G.H z z :=
    (invar_diag X h.inv u).trans (invar_diag X h.inv z).symm
  rw [← h.nb] at hu
  exact (h.kin.diag_le (.inr hu) he hp ht).trans (le_max_right _ _)

lemma profile (h : Fits X p G) (hr : 0 < R) (hq : ∀ x, G.Q x x = R) :
    Profile X p (G.normal R) := by
  refine ⟨Green.norm_sphere hr hq, fun φ x y => by
    rw [Green.normal,Green.normal,h.invQ φ], ?_⟩
  intro x
  unfold Green.normal
  rw [← sum_div, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h.av x (G.Q X.o) (G.Qnn _ _) (G.Qstep _ x)) hr.le

lemma rank (h : Fits X p G) (hc : RankConstant X p c) (hr : 0 < R)
    (hq : ∀ x, G.Q x x = R) : G.RankBound c R := by
  obtain ⟨y,x,z,hx,hz,ht⟩ := hc _ (h.profile hr hq)
  intro w
  obtain ⟨φ,he⟩ := X.tr y w
  subst w
  refine ⟨![φ y,φ x,φ z],rfl,?_,?_⟩
  · intro i
    have hadj (v : V) (hv : v ∈ X.N y) : G.Close (φ y) (φ v) :=
      .inr (by rw [h.nb]; exact X.memN.mpr (φ.map_rel_iff.mpr (X.memN.mp hv)))
    fin_cases i
    · exact .inl rfl
    · exact hadj x hx
    · exact hadj z hz
  · rw [Green.tri_block hr hq]
    simp only [Green.normal,h.invQ φ]
    exact mul_lt_mul_of_pos_right ht (pow_pos hr _)

end Fits
end ReturnBound
end

noncomputable section
namespace ReturnBound
open Finset Classical SimpleGraph Cubic OMA.R_arxiv_2106_03174_R3

structure WalkData {V : Type} (X : Net V) where
  ρ : ℝ
  pos : 0 < ρ
  lt : ρ < 1
  mono : Antitone (fun k : ℕ => X.p (2*k) X.o X.o / ρ^(2*k))

namespace WalkData
variable {V : Type} {X : Net V} (W : WalkData X)

def A (n : ℕ) (x y : V) := X.p n x y / W.ρ^n

lemma ann (n : ℕ) (x y : V) : 0 ≤ W.A n x y :=
  div_nonneg (X.pn _ _ _) (pow_pos W.pos _).le

lemma azero (x y : V) : W.A 0 x y = if x = y then 1 else 0 := by
  rw [A, Net.p,walk_ncard_zero]; simp

lemma asymm (n : ℕ) (x y : V) : W.A n x y = W.A n y x := by
  rw [A,A,X.sym]

lemma ainv (φ : X.G ≃g X.G) (n : ℕ) (x y : V) : W.A n (φ x) (φ y) = W.A n x y := by
  rw [A,A,X.inv]

def k := (W.ρ * X.d)⁻¹

lemma kp : 0 < W.k := inv_pos.mpr (mul_pos W.pos X.dp)

lemma astep (n : ℕ) (x y : V) :
    W.A (n+1) x y = W.k * ∑ z ∈ X.N x, W.A n z y := by
  unfold A k
  rw [← sum_div,X.step,pow_succ]
  have := W.pos
  have := X.dp
  field_simp

lemma adot (n m : ℕ) (x y : V) (S : Finset V) (h : X.B x n ⊆ S) :
    ∑ z ∈ S, W.A n x z * W.A m y z = W.A (n+m) x y := by
  simp only [A, div_mul_div_comm, ← sum_div, X.dot n m x y S h, pow_add]

lemma ale (n : ℕ) (x y : V) : W.A n x y ≤ 1 := by
  have h1 : W.A n x y ^ 2 ≤ W.A (n+n) x x := by
    rw [← W.adot n n x x (insert y (X.B x n)) (subset_insert _ _),sq]
    exact single_le_sum (f := fun z => W.A n x z * W.A n x z)
      (fun z _ => mul_self_nonneg _) (mem_insert_self _ _)
  have h2 : W.A (n+n) x x = W.A (2*n) X.o X.o := by
    rw [← two_mul]
    obtain ⟨φ,hφ⟩ := X.tr X.o x
    rw [← hφ,W.ainv]
  have h3 : W.A (2*n) X.o X.o ≤ W.A (2*0) X.o X.o := W.mono (Nat.zero_le _)
  rw [mul_zero,W.azero,if_pos rfl] at h3
  nlinarith only [h1,h2,h3,sq_nonneg (W.A n x y-1)]

def H (s : ℝ) (x y : V) := ∑' n : ℕ, s^n * W.A n x y

variable {s t : ℝ}

lemma hs (h0 : 0 ≤ s) (h1 : s < 1) (x y : V) :
    HasSum (fun n : ℕ => s^n * W.A n x y) (W.H s x y) := by
  apply Summable.hasSum
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg h0 _) (W.ann _ _ _))
    (fun n => mul_le_of_le_one_right (pow_nonneg h0 _) (W.ale _ _ _))
    (summable_geometric_of_lt_one h0 h1)

lemma hsym (s : ℝ) (x y : V) : W.H s x y = W.H s y x :=
  tsum_congr fun n => congrArg (s^n * ·) (W.asymm n x y)

lemma hinv (s : ℝ) (φ : X.G ≃g X.G) (x y : V) : W.H s (φ x) (φ y) = W.H s x y :=
  tsum_congr fun n => congrArg (s^n * ·) (W.ainv φ n x y)

lemma hnn (h0 : 0 ≤ s) (x y : V) : 0 ≤ W.H s x y :=
  tsum_nonneg fun _ => mul_nonneg (pow_nonneg h0 _) (W.ann _ _ _)

lemma hmono (h0 : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) (x y : V) : W.H s x y ≤ W.H t x y :=
  hasSum_le (fun n => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hst n) (W.ann n x y))
    (W.hs h0 (hst.trans_lt ht) x y) (W.hs (h0.trans hst) ht x y)

lemma heqn (h0 : 0 ≤ s) (h1 : s < 1) (x y : V) :
    W.H s x y - s*W.k * ∑ z ∈ X.N x, W.H s z y = if x = y then 1 else 0 := by
  have ht : HasSum (fun n : ℕ => s^(n+1) * W.A (n+1) x y)
      (s*W.k * ∑ z ∈ X.N x, W.H s z y) := by
    apply HasSum.congr_fun ((hasSum_sum (s := X.N x) (fun z _ => W.hs h0 h1 z y)).mul_left (s*W.k))
    intro n
    rw [W.astep,← mul_sum,pow_succ]
    ring
  have h := (W.hs h0 h1 x y).summable.tsum_eq_zero_add
  rw [ht.tsum_eq,pow_zero,one_mul,W.azero] at h
  unfold H at h ⊢
  linarith only [h]

end WalkData
end ReturnBound
end

noncomputable section
namespace ReturnBound.WalkData
open Finset Classical SimpleGraph Cubic
variable {V : Type} {X : Net V} (W : WalkData X) {s t : ℝ}

lemma hstep (h0 : 0 ≤ s) (h1 : s < 1) (x y : V) :
    s*W.k * ∑ z ∈ X.N x, W.H s z y ≤ W.H s x y := by
  apply sub_nonneg.mp
  rw [W.heqn h0 h1]
  split <;> norm_num

lemma close (h0 : 0 ≤ s) (h1 : s < 1) {x u : V} (e : X.G.Adj x u) (y : V) :
    s*W.k * W.H s u y ≤ W.H s x y :=
  (mul_le_mul_of_nonneg_left (single_le_sum (f := fun z => W.H s z y)
    (fun _ _ => W.hnn h0 _ _) (X.memN.mpr e)) (mul_nonneg h0 W.kp.le)).trans (W.hstep h0 h1 x y)

lemma route (h0 : 0 < s) (h1 : s < 1) {x u : V} (w : X.G.Walk x u) (y : V) :
    (s*W.k)^w.length * W.H s u y ≤ W.H s x y := by
  induction w with
  | nil => simp
  | cons e w ih =>
    rw [Walk.length_cons, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (mul_pos h0 W.kp).le).trans (W.close h0.le h1 e y)

lemma hdom (h0 : 0 < s) (h1 : s < 1) (x y : V) :
    ∃ K : ℝ, ∀ z, W.H s x z ≤ K * W.H s y z := by
  let w := (X.conn y x).some
  refine ⟨((s*W.k)^w.length)⁻¹,fun z => ?_⟩
  exact (le_inv_mul_iff₀ (pow_pos (mul_pos h0 W.kp) _)).mpr (W.route h0 h1 w z)

lemma hpos (h0 : 0 < s) (h1 : s < 1) (x y : V) : 0 < W.H s x y := by
  have he := W.heqn h0.le h1 y y
  rw [if_pos rfl] at he
  have ht : 0 ≤ s*W.k * ∑ z ∈ X.N y, W.H s z y :=
    mul_nonneg (mul_pos h0 W.kp).le (sum_nonneg fun z _ => W.hnn h0.le _ _)
  exact lt_of_lt_of_le (mul_pos (pow_pos (mul_pos h0 W.kp) _) (show 0 < W.H s y y by linarith))
    (W.route h0 h1 (X.conn x y).some y)

lemma wgt (h0 : 0 ≤ t) (h1 : t < 1) (S : Finset V) (o x : V) (n : ℕ) :
    ∑ y ∈ S, (t^n * W.A n x y) * W.H t y o ≤ W.H t x o := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, one_mul, W.azero, ite_mul, zero_mul, sum_ite_eq]
    split
    · exact le_rfl
    · exact W.hnn h0 _ _
  | succ n ih =>
    refine le_trans ?_ (W.hstep h0 h1 x o)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ih z) (mul_nonneg h0 W.kp.le))
    rw [sum_comm (s := X.N x),mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [W.astep,← sum_mul,← mul_sum,pow_succ]
    exact le_of_eq (by ring)

lemma schur (h0 : 0 < s) (hst : s < t) (h1 : t < 1) (S : Finset V) (o x : V) :
    ∑ y ∈ S, W.H s x y * W.H t y o ≤ (1-s/t)⁻¹ * W.H t x o := by
  have ht := h0.trans hst
  have hh := hasSum_sum (s := S) fun y _ =>
    (W.hs h0.le (hst.trans h1) x y).mul_right (W.H t y o)
  have hg := (hasSum_geometric_of_lt_one (div_nonneg h0.le ht.le)
    ((div_lt_one ht).mpr hst)).mul_right (W.H t x o)
  refine hasSum_le ?_ hh hg
  intro n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (W.wgt ht.le h1 S o x n)
    (pow_nonneg (div_nonneg h0.le ht.le) n))
  rw [mul_sum]
  refine sum_le_sum fun y _ => le_of_eq ?_
  rw [div_pow]
  field_simp

def middle (s : ℝ) := (1+s)/2

lemma schur_mid (h0 : 0 < s) (h1 : s < 1) (S : Finset V) (o x : V) :
    ∑ y ∈ S, W.H s x y * W.H (middle s) y o ≤ 2/(1-s) * W.H (middle s) x o := by
  have ha : s < middle s := by unfold middle; linarith
  have hb : middle s < 1 := by unfold middle; linarith
  refine (W.schur h0 ha hb S o x).trans (mul_le_mul_of_nonneg_right ?_
    (W.hnn (h0.trans ha).le _ _))
  have hc := sub_pos.mpr ((div_lt_one (h0.trans ha)).mpr ha)
  rw [inv_le_iff_one_le_mul₀ hc]
  have := sub_pos.mpr h1
  have := h0.trans ha
  field_simp
  unfold middle
  nlinarith

lemma hsq (h0 : 0 < s) (h1 : s < 1) (x : V) : Summable fun y => W.H s x y ^ 2 := by
  have ha : s < middle s := by unfold middle; linarith
  have hb : middle s < 1 := by unfold middle; linarith
  apply summable_of_sum_le (fun y => sq_nonneg _)
  intro S
  refine le_trans ?_ (W.schur_mid h0 h1 S x x)
  refine sum_le_sum fun y _ => ?_
  rw [sq, W.hsym (middle s)]
  exact mul_le_mul_of_nonneg_left (W.hmono h0.le ha.le hb _ _) (W.hnn h0.le _ _)

end ReturnBound.WalkData
end

noncomputable section
namespace ReturnBound.WalkData
open Finset Classical SimpleGraph Cubic
variable {V : Type} {X : Net V} (W : WalkData X) {s t : ℝ}

def model (h0 : 0 < s) (h1 : s < 1) : Green V where
  H := W.H s
  N := X.N
  c := s*W.k
  cp := mul_pos h0 W.kp
  pos := W.hpos h0 h1
  symm := W.hsym _
  adj := fun x y => ⟨fun h => X.memN.mpr (X.memN.mp h).symm,fun h => X.memN.mpr (X.memN.mp h).symm⟩
  sqsum := W.hsq h0 h1
  dom := W.hdom h0 h1
  eqn := by
    intro x y
    simp_rw [show ∀ z, W.H s x z = W.H s z x from fun z => W.hsym s x z]
    exact W.heqn h0.le h1 y x

def R (s : ℝ) := ∑' y, W.H s X.o y ^ 2

lemma Rone (h0 : 0 < s) (h1 : s < 1) : 1 ≤ W.R s :=
  ((W.model h0 h1).Qone X.o).trans_eq ((W.model h0 h1).Qsq X.o).tsum_eq.symm

lemma Rpos (h0 : 0 < s) (h1 : s < 1) : 0 < W.R s := zero_lt_one.trans_le (W.Rone h0 h1)

lemma Rdiag (h0 : 0 < s) (h1 : s < 1) (x : V) :
    (W.model h0 h1).Q x x = W.R s := by
  rw [← ((W.model h0 h1).Qsq x).tsum_eq]
  obtain ⟨φ,hφ⟩ := X.tr X.o x
  change (∑' y, W.H s x y ^ 2) = _
  rw [← Equiv.tsum_eq φ.toEquiv (fun y => W.H s x y ^ 2),← hφ]
  exact tsum_congr fun y => congrArg (· ^ 2) (W.hinv s φ X.o y)

lemma Rsq (h0 : 0 < s) (h1 : s < 1) (x : V) (S : Finset V) :
    ∑ y ∈ S, W.H s x y ^ 2 ≤ W.R s := by
  rw [← W.Rdiag h0 h1 x, ← ((W.model h0 h1).Qsq x).tsum_eq]
  exact (W.hsq h0 h1 x).sum_le_tsum S (fun _ _ => sq_nonneg _)

lemma fits (h0 : 0 < s) (h1 : s < 1) {p : ℝ} (hp : W.ρ ≤ s*p) :
    Fits X p (W.model h0 h1) := by
  refine ⟨rfl, W.hinv s, ?_⟩
  change 1 ≤ s*W.k*(X.d*p)
  have := W.pos
  have := X.dp
  unfold k
  field_simp
  exact hp

lemma midpoint_ineq (a b m u v : ℝ) (hm : 0 ≤ m) (hu : 0 < u) (hv : 0 < v) :
    a*m*b ≤ (a^2/u*(m*v) + b^2/v*(m*u))/2 := by
  field_simp
  linarith only [mul_nonneg hm (sq_nonneg (a*v-b*u))]

lemma third (h0 : 0 < s) (h1 : s < 1) :
    (W.model h0 h1).ThirdBound X.o (2/(1-s)*W.R s) := by
  intro S
  let f (x : V) := W.H s X.o x
  let u (x : V) := W.H (middle s) x X.o
  have hu (x : V) : 0 < u x :=
    W.hpos (by unfold middle; linarith) (by unfold middle; linarith) _ _
  let g (x y : V) := f x^2 / u x * (W.H s x y * u y)
  have hsum : ∑ x ∈ S, ∑ y ∈ S, g x y ≤ 2/(1-s)*W.R s := by
    have hl := sub_pos.mpr h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (W.Rsq h0 h1 X.o S) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    unfold g
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (W.schur_mid h0 h1 S X.o x)
      (div_nonneg (sq_nonneg (f x)) (hu x).le)).trans_eq ?_
    change f x ^ 2 / u x * (2 / (1-s) * u x) = 2/(1-s)*f x^2
    have := hu x
    field_simp
  refine le_trans (b := ∑ x ∈ S, ∑ y ∈ S, (g x y + g y x)/2) ?_ ?_
  · refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    change f x * W.H s x y * W.H s y X.o ≤ _
    unfold g
    rw [W.hsym s y X.o, W.hsym s y x]
    exact midpoint_ineq (f x) (f y) _ _ _ (W.hnn h0.le _ _) (hu x) (hu y)
  · simp_rw [← sum_div,sum_add_distrib]
    have he : (∑ x ∈ S, ∑ y ∈ S, g y x) = (∑ y ∈ S, ∑ x ∈ S, g y x) := sum_comm
    linarith only [hsum,he]

end ReturnBound.WalkData
end

noncomputable section
namespace ReturnBound.WalkData
open Finset Classical SimpleGraph Cubic
variable {V : Type} {X : Net V} (W : WalkData X) {s t : ℝ}

lemma lap_mixed (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) (ht' : 1/2 ≤ t) (y i : V) :
    (W.model hs (hst.trans_lt ht)).lap (W.H t y) i ≤
      point y i + (2*(t-s)) * W.H t y i := by
  let a := W.k * ∑ z ∈ X.N i, W.H t y z
  have h0 := hs.trans_le hst
  have he : W.H t y i - t*a = point y i := by
    unfold a
    rw [← mul_assoc]
    exact (W.model h0 ht).eqn y i
  have ha : 0 ≤ a := mul_nonneg W.kp.le (sum_nonneg fun z _ => W.hnn h0.le _ _)
  have hp : 0 ≤ point y i := by unfold point; split <;> norm_num
  have hb : a ≤ 2*W.H t y i := by
    linarith only [mul_le_mul_of_nonneg_right ht' ha, he, hp]
  change W.H t y i - s*W.k * ∑ z ∈ X.N i, W.H t y z ≤ _
  rw [mul_assoc]
  change W.H t y i - s*a ≤ _
  linarith only [he,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hst)]

lemma diff (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) (ht' : 1/2 ≤ t) (x y : V) :
    W.H t x y - W.H s x y ≤ 2*(t-s)*W.R t := by
  have h0 := hs.trans_le hst
  let U := W.model hs (hst.trans_lt ht)
  let T := W.model h0 ht
  have hsumm : Summable fun i => U.H x i * W.H t y i := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (U.pos _ _).le (W.hnn h0.le _ _))
      (fun i => mul_le_mul_of_nonneg_right (W.hmono hs.le hst ht _ _) (W.hnn h0.le _ _)) (T.hs x y)
  have he := U.step_dual x (W.hnn h0.le y) hsumm
  have hp : HasSum (fun i => U.H x i * point y i) (W.H s x y) := by
    simpa [point] using! Green.hasSingle y (U.H x)
  have hm := hp.add ((T.Qhas x y).mul_left (2*(t-s)))
  have hh : W.H t y x ≤ W.H s x y + 2*(t-s)*T.Q x y := by
    refine hasSum_le ?_ he hm
    intro i
    refine (mul_le_mul_of_nonneg_left (W.lap_mixed hs hst ht ht' y i) (U.pos _ _).le).trans ?_
    rw [mul_add,mul_left_comm (U.H x i) (2*(t-s))]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (W.hmono hs.le hst ht _ _) (T.pos y i).le)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hst)))
  have hq : T.Q x y ≤ W.R t := by
    have hl := (Green.norm_sphere (W.Rpos h0 ht) (W.Rdiag h0 ht)).le x y
    exact (div_le_one (W.Rpos h0 ht)).mp hl
  rw [W.hsym t y x] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*(t-s) by linarith)]

end ReturnBound.WalkData
end

noncomputable section
namespace ReturnBound
open Finset Classical
variable {V : Type} {A B : ℝ} {f g : V → ℝ} {S : Finset V}

lemma cs_bound (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∑ i ∈ S, f i ^ 2 ≤ A^2) (hg : ∑ i ∈ S, g i ^ 2 ≤ B^2) :
    ∑ i ∈ S, f i * g i ≤ A*B := by
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq S f g).trans
    (mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

lemma mink2 (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∑ i ∈ S, f i ^ 2 ≤ A^2) (hg : ∑ i ∈ S, g i ^ 2 ≤ B^2) :
    ∑ i ∈ S, (f i + g i)^2 ≤ (A+B)^2 := by
  simp_rw [add_sq, sum_add_distrib, mul_assoc, ← mul_sum]
  linarith only [hf, hg, cs_bound ha hb hf hg]

lemma mink4 (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∑ i ∈ S, f i ^ 4 ≤ A^4) (hg : ∑ i ∈ S, g i ^ 4 ≤ B^4) :
    ∑ i ∈ S, (f i + g i)^4 ≤ (A+B)^4 := by
  have hf' : ∑ i ∈ S, (f i ^ 2)^2 ≤ (A^2)^2 := by simp_rw [← pow_mul]; exact hf
  have hg' : ∑ i ∈ S, (g i ^ 2)^2 ≤ (B^2)^2 := by simp_rw [← pow_mul]; exact hg
  have hab : ∑ i ∈ S, (2*f i*g i)^2 ≤ (2*A*B)^2 := by
    simp_rw [mul_assoc,mul_pow,← mul_sum]
    exact mul_le_mul_of_nonneg_left (cs_bound (sq_nonneg A) (sq_nonneg B) hf' hg')
      (sq_nonneg _)
  have h1 := mink2 (sq_nonneg A) (sq_nonneg B) hf' hg'
  have h2 := mink2 (by positivity : 0 ≤ A^2+B^2) (by positivity : 0 ≤ 2*A*B) h1 hab
  have he (x y : ℝ) : (x+y)^4 = (x^2+y^2+2*x*y)^2 := by ring
  simp_rw [he]
  exact h2

lemma fourth_from_sq (ha : 1 ≤ A) (hf : ∑ i ∈ S, f i ^ 2 ≤ A) :
    ∑ i ∈ S, f i ^ 4 ≤ A ^ 4 := by
  refine le_trans (b := ∑ i ∈ S, A * f i^2) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    rw [show f i ^ 4 = f i ^ 2 * f i ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right ((single_le_sum (f := fun i => f i^2)
      (fun _ _ => sq_nonneg _) hi).trans hf) (sq_nonneg _)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
  rw [← sq]
  exact pow_le_pow_right₀ ha (by decide)

end ReturnBound
end

noncomputable section
namespace ReturnBound
open Finset Classical
variable {V : Type}

structure Flow (V : Type) where
  H : ℕ → V → V → ℝ
  R : ℕ → ℝ
  C : ℝ
  one : 1 ≤ C
  nn : ∀ n x y, 0 ≤ H n x y
  mono : ∀ x y, Monotone fun n => H n x y
  growth : ∀ n x y, H (n+1) x y - H n x y ≤ 2 / ((2:ℝ)^n)^8 * R (n+1)
  base : ∀ n, 1 ≤ R n
  sq : ∀ n x (S : Finset V), ∑ y ∈ S, H n x y ^ 2 ≤ R n
  lift : ∀ n (L : ℝ), 1 ≤ L → (∀ x (S : Finset V), ∑ y ∈ S, H n x y ^ 4 ≤ (L^4)^4) →
    R n ≤ C * ((2:ℝ)^n)^4 * L^4

namespace Flow
variable (F : Flow V)

def A := max (F.R 0) (16*F.C)

lemma A_one : 1 ≤ F.A := (F.base 0).trans (le_max_left _ _)

def Held (N : ℕ) (L : ℝ) := ∀ x (S : Finset V), ∑ y ∈ S, F.H N x y ^ 4 ≤ (L^4)^4

variable {F} {N n : ℕ} {L : ℝ}

lemma Held.down (h : F.Held N L) (hn : n ≤ N) : F.Held n L := by
  intro x S
  exact (sum_le_sum fun y _ => pow_le_pow_left₀ (F.nn n x y) (F.mono x y hn) 4).trans (h x S)

lemma delta_algebra {C t : ℝ} (ht : 0 < t) (hc : 1 ≤ C) (hl : 1 ≤ L) :
    (2/t^8 * (C*(t*2)^4*L^4))^2 * (C*(t*2)^4*L^4) ≤ (16*C*L^3/t)^4 := by
  have hp : 0 < C := by linarith
  field_simp
  nlinarith

lemma Held.delta (h : F.Held N L) (hl : 1 ≤ L) (hn : n+1 ≤ N) (x : V) (S : Finset V) :
    ∑ y ∈ S, (F.H (n+1) x y - F.H n x y)^4 ≤ (F.A * L^3/2^n)^4 := by
  let U := F.C * ((2:ℝ)^n*2)^4 * L^4
  let D := 2 / ((2:ℝ)^n)^8 * U
  have hu : F.R (n+1) ≤ U := by
    unfold U
    rw [← pow_succ]
    exact F.lift _ L hl (h.down hn)
  have ht (y : V) : 0 ≤ F.H (n+1) x y - F.H n x y := sub_nonneg.mpr (F.mono x y (Nat.le_succ _))
  refine le_trans (b := ∑ y ∈ S, D^2 * F.H (n+1) x y ^ 2) ?_ ?_
  · refine sum_le_sum fun y _ => ?_
    have hb := (F.growth n x y).trans (mul_le_mul_of_nonneg_left hu (by positivity))
    rw [show ∀ r : ℝ, r^4 = r^2 * r^2 from fun r => by ring]
    exact mul_le_mul (pow_le_pow_left₀ (ht y) hb _) (pow_le_pow_left₀ (ht y)
      (sub_le_self _ (F.nn _ _ _)) _) (sq_nonneg _) (sq_nonneg _)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((F.sq _ x S).trans hu) (sq_nonneg D)).trans ?_
  refine (delta_algebra (by positivity : 0 < (2:ℝ)^n) F.one hl).trans ?_
  have := F.one
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (by positivity)) _

lemma Held.improve (h : F.Held N L) (hl : 1 ≤ L) (hn : n ≤ N) (x : V) (S : Finset V) :
    ∑ y ∈ S, F.H n x y ^ 4 ≤ (F.A * L^3 * (3-2/2^n))^4 := by
  have ha := F.A_one
  induction n with
  | zero =>
    norm_num
    refine (fourth_from_sq (F.base 0) (F.sq 0 x S)).trans (pow_le_pow_left₀ ?_ ?_ _)
    · exact zero_le_one.trans (F.base 0)
    · exact (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  | succ n ih =>
    have he : 0 ≤ 3 - 2 / (2:ℝ)^n := by
      have : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      linarith
    have hm := mink4 (by positivity : 0 ≤ F.A*L^3*(3-2/2^n)) (by positivity)
      (ih ((Nat.le_succ _).trans hn)) (h.delta hl hn x S)
    simp_rw [add_sub_cancel] at hm
    have heq : F.A*L^3*(3-2/2^n) + F.A*L^3/2^n = F.A*L^3*(3-2/2^(n+1)) := by
      rw [pow_succ]
      ring
    rwa [heq] at hm

end Flow
end ReturnBound
end

noncomputable section
namespace ReturnBound.Flow
open Finset Classical
variable {V : Type} {F : Flow V} {N : ℕ} {L : ℝ}

lemma Held.reduce (h : F.Held N L) (hl : 64*F.A < L) : F.Held N (L-1) := by
  have ha := F.A_one
  have hl' : 1 ≤ L := by linarith
  intro x S
  refine (h.improve hl' le_rfl x S).trans (pow_le_pow_left₀ ?_ ?_ _)
  · have he : 0 ≤ 3 - 2 / (2:ℝ)^N := by
      have : 1 ≤ (2:ℝ)^N := one_le_pow₀ (by norm_num)
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      linarith
    positivity
  · refine le_trans (b := (L/2)^4) ?_ (pow_le_pow_left₀ (by positivity) (by linarith) _)
    have h1 : 3 - 2 / (2:ℝ)^N ≤ 3 := sub_le_self _ (by positivity)
    refine (mul_le_mul_of_nonneg_left h1 (show 0 ≤ F.A * L^3 by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hl.le (show 0 ≤ L^3 by positivity),
      show 0 ≤ F.A * L^3 by positivity]

lemma Held.up (h : F.Held N L) (hl : 0 ≤ L) {M : ℝ} (hm : L ≤ M) : F.Held N M :=
  fun x S => (h x S).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hl hm _) _)

lemma exact_bound (F : Flow V) (N : ℕ) : F.Held N (64*F.A) := by
  have ha := F.A_one
  have hex : ∃ k : ℕ, 1 ≤ (k : ℝ) ∧ F.Held N k := by
    obtain ⟨k,hk⟩ := exists_nat_gt (F.R N)
    have hk' := (F.base N).trans hk.le
    refine ⟨k,hk',fun x S => ?_⟩
    have ht := (F.sq N x S).trans (hk.le.trans (le_self_pow₀ hk' (by decide : 4 ≠ 0)))
    exact fourth_from_sq (one_le_pow₀ hk') ht
  let k := Nat.find hex
  obtain ⟨hk,hb⟩ := Nat.find_spec hex
  change 1 ≤ (k : ℝ) at hk
  change F.Held N k at hb
  refine hb.up (by positivity) (le_of_not_gt fun h => ?_)
  have hp : 1 ≤ k := by exact_mod_cast hk
  apply Nat.find_min hex (show k-1 < k by omega)
  rw [Nat.cast_sub hp,Nat.cast_one]
  exact ⟨by linarith,hb.reduce h⟩

lemma finish (F : Flow V) : ∃ D : ℝ, 0 < D ∧ ∀ n, F.R n ≤ D * ((2:ℝ)^n)^4 := by
  have ha := F.A_one
  have hc := F.one
  refine ⟨F.C * (64*F.A)^4,by positivity, fun n => ?_⟩
  exact (F.lift n _ (by linarith) (F.exact_bound n)).trans_eq (by ring)

end ReturnBound.Flow
end

noncomputable section
namespace ReturnBound
open Classical Finset

structure Grid where
  δ : ℝ
  pos : 0 < δ
  small : δ ≤ 1/2

namespace Grid
variable (D : Grid)

def s (n : ℕ) := 1 - D.δ / ((2:ℝ)^n)^8

lemma gap (n : ℕ) : 1 - D.s n = D.δ / ((2:ℝ)^n)^8 := by unfold s; ring

lemma lt (n : ℕ) : D.s n < 1 := by
  have := D.pos
  unfold s
  exact sub_lt_self _ (by positivity)

lemma mono : Monotone D.s := by
  intro n m h
  have := D.pos
  exact sub_le_sub_left (div_le_div_of_nonneg_left D.pos.le (by positivity)
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) _)) _

lemma start (n : ℕ) : 1-D.δ ≤ D.s n := by simpa [s] using D.mono (Nat.zero_le n)

lemma half (n : ℕ) : 1/2 ≤ D.s n := by linarith only [D.start n,D.small]

lemma sp (n : ℕ) : 0 < D.s n := by linarith only [D.half n]

lemma diff (n : ℕ) : 2*(D.s (n+1)-D.s n) ≤ 2 / ((2:ℝ)^n)^8 := by
  have ht := div_le_div_of_nonneg_right (show D.δ ≤ 1 by linarith [D.small])
    (show 0 ≤ ((2:ℝ)^n)^8 by positivity)
  rw [show (2:ℝ) / ((2:ℝ)^n)^8 = 2*(1 / ((2:ℝ)^n)^8) by ring]
  linarith only [ht,D.gap n,D.lt (n+1)]

def constant (c P J : ℝ) := max 1 (2/D.δ * P * J / c^2)

lemma solve {c P J R L : ℝ} (hc : 0 < c) (hr : 0 < R) (n : ℕ)
    (h : c^2*R^3 ≤ (2/(1-D.s n)*R) * P * (J * (L^4)^2)) :
    R ≤ D.constant c P J * ((2:ℝ)^n)^4 * L^4 := by
  let t := (2:ℝ)^n
  have he : R^2 ≤ (2/D.δ * P * J / c^2) * (t^4)^2 * (L^4)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < c^2*R by positivity)
    rw [D.gap] at h
    rw [show c^2 * R * R^2 = c^2*R^3 by ring]
    refine h.trans_eq ?_
    have := D.pos
    unfold t
    field_simp
  have hC : 1 ≤ D.constant c P J := le_max_left _ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  refine he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    (sq_nonneg _))
  exact (le_max_right _ _).trans (le_self_pow₀ hC (by decide))

end Grid
end ReturnBound
end

noncomputable section
namespace ReturnBound.WalkData
open Finset Classical Cubic
variable {V : Type} {X : Net V} (W : WalkData X)

def grid : Grid where
  δ := (1-W.ρ)/2
  pos := by linarith [W.lt]
  small := by linarith [W.pos]

lemma grid_fit (n : ℕ) :
    Fits X (1-W.grid.δ) (W.model (W.grid.sp n) (W.grid.lt n)) := by
  apply W.fits
  have hp : W.ρ ≤ (1-W.grid.δ)*(1-W.grid.δ) := by
    simp only [grid]
    nlinarith [sq_nonneg (1-W.ρ)]
  exact hp.trans (mul_le_mul_of_nonneg_right (W.grid.start n) (by linarith [W.grid.small]))

def P := price (localK X (1-W.grid.δ))
def J := Green.chargeC (localK X (1-W.grid.δ)) (localB X (1-W.grid.δ))

lemma grid_lift {c : ℝ} (hc : 0 < c) (hr : RankConstant X (1-W.grid.δ) c)
    (n : ℕ) (L : ℝ) (hl : 1 ≤ L)
    (hh : ∀ x (S : Finset V), ∑ y ∈ S, W.H (W.grid.s n) x y ^ 4 ≤ (L^4)^4) :
    W.R (W.grid.s n) ≤ W.grid.constant c W.P W.J * ((2:ℝ)^n)^4 * L^4 := by
  have h0 := W.grid.sp n
  have h1 := W.grid.lt n
  have hR := W.Rpos h0 h1
  have hd := W.grid_fit n
  have ht : 0 < 2 / (1-W.grid.s n) * W.R (W.grid.s n) :=
    mul_pos (div_pos (by norm_num) (sub_pos.mpr h1)) hR
  apply W.grid.solve hc hR n
  exact Green.bound hd.kin (le_max_left _ _) (hd.diag_le (by linarith [W.grid.pos]))
    (M := L^4) hh (one_le_pow₀ hl) X.o (W.Rdiag h0 h1) hc.le
    (hd.rank hr hR (W.Rdiag h0 h1)) ht (W.third h0 h1)

lemma growth : ∃ D : ℝ, 0 < D ∧ ∀ n, W.R (W.grid.s n) ≤ D * ((2:ℝ)^n)^4 := by
  obtain ⟨c,hc,hr⟩ := rank_constant X (p := 1-W.grid.δ)
    (by linarith [W.grid.small]) (by linarith [W.grid.pos])
  let F : Flow V := {
    H := fun n => W.H (W.grid.s n)
    R := fun n => W.R (W.grid.s n)
    C := W.grid.constant c W.P W.J
    one := le_max_left _ _
    nn := fun n => W.hnn (W.grid.sp n).le
    mono := fun x y n m h => W.hmono (W.grid.sp n).le (W.grid.mono h) (W.grid.lt m) x y
    growth := fun n x y =>
      (W.diff (W.grid.sp n) (W.grid.mono (Nat.le_succ n)) (W.grid.lt _) (W.grid.half _) x y).trans
      (mul_le_mul_of_nonneg_right (W.grid.diff n) (W.Rpos (W.grid.sp _) (W.grid.lt _)).le)
    base := fun n => W.Rone (W.grid.sp n) (W.grid.lt n)
    sq := fun n => W.Rsq (W.grid.sp n) (W.grid.lt n)
    lift := W.grid_lift hc hr }
  exact F.finish

end ReturnBound.WalkData
end

noncomputable section
namespace ReturnBound
open Finset Classical Cubic

lemma Grid.choose (k : ℕ) (hk : 0 < k) :
    ∃ n : ℕ, 4 * (k:ℝ) ≤ ((2:ℝ)^n)^8 ∧ ((2:ℝ)^n)^8 ≤ 1024 * (k:ℝ) := by
  have hex : ∃ n : ℕ, 4 * (k:ℝ) ≤ ((2:ℝ)^n)^8 := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (4*(k:ℝ)) (by norm_num : (1:ℝ) < 2)
    exact ⟨n,hn.le.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))⟩
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  cases h : Nat.find hex with
  | zero => norm_num; linarith
  | succ n =>
    have h1 := lt_of_not_ge (Nat.find_min hex (show n < Nat.find hex by omega))
    rw [pow_succ (2:ℝ) n,mul_pow]
    linarith only [h1]

lemma Grid.power (D : Grid) {k n : ℕ} (hn : 4 * (k:ℝ) ≤ ((2:ℝ)^n)^8) :
    1/2 ≤ D.s n ^ (2*k) := by
  have h1 := one_add_mul_le_pow (by linarith [D.sp n] : -2 ≤ D.s n - 1) (2*k)
  rw [show 1+(D.s n - 1) = D.s n by ring] at h1
  push_cast at h1
  have h2 : (k:ℝ)*(1-D.s n) ≤ 1/4 := by
    rw [D.gap, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hn, mul_le_mul_of_nonneg_left (show D.δ ≤ 1 by linarith [D.small])
      (Nat.cast_nonneg (α := ℝ) k)]
  linarith only [h1,h2]

namespace WalkData
variable {V : Type} {X : Net V} (W : WalkData X) {s : ℝ}

def shortRow (s : ℝ) (m : ℕ) (x : V) :=
  ∑ i ∈ range m, s^(2*i) * W.A (2*i) X.o x

lemma short_le (h0 : 0 < s) (h1 : s < 1) (m : ℕ) (x : V) :
    W.shortRow s m x ≤ W.H s X.o x := by
  have hh := W.hs h0.le h1 X.o x
  rw [← hh.tsum_eq]
  have he := hh.summable.sum_le_tsum ((range m).image (fun n => 2*n))
    (fun n _ => mul_nonneg (pow_nonneg h0.le n) (W.ann _ _ _))
  rw [sum_image (by intro i _ j _ e; dsimp at e; omega)] at he
  exact he

lemma short_sq (h0 : 0 < s) (h1 : s < 1) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range m,
      s^(2*(i+j)) * W.A (2*(i+j)) X.o X.o) ≤ W.R s := by
  let S := (range m).biUnion (fun i => X.B X.o (2*i))
  have he : (∑ x ∈ S, W.shortRow s m x ^ 2) ≤ W.R s := by
    refine (sum_le_sum ?_).trans (W.Rsq h0 h1 X.o S)
    exact fun x _ => pow_le_pow_left₀
      (sum_nonneg fun _ _ => mul_nonneg (pow_nonneg h0.le _) (W.ann _ _ _))
      (W.short_le h0 h1 m x) _
  refine le_trans (le_of_eq ?_) he
  simp only [shortRow,sq,sum_mul,mul_sum]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_add, pow_add, ← W.adot _ _ _ _ S (fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩),mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma lower (h0 : 0 < s) (h1 : s < 1) (k : ℕ) (hs : 1/2 ≤ s^(2*k)) :
    (k:ℝ)^2 / 8 * W.A (2*k) X.o X.o ≤ W.R s := by
  let m := k/2+1
  have hm : (k:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (show k ≤ 2*m by unfold m; omega)
  refine le_trans ?_ (W.short_sq h0 h1 m)
  apply le_trans (b := ∑ _ ∈ range m, ∑ _ ∈ range m, 1/2 * W.A (2*k) X.o X.o)
  · simp only [sum_const,card_range,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2) (W.ann (2*k) X.o X.o)]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have hij : i+j ≤ k := by
    rw [mem_range] at hi hj
    unfold m at hi hj
    omega
  exact mul_le_mul (hs.trans (pow_le_pow_of_le_one h0.le h1.le (by omega)))
    (W.mono hij) (W.ann _ _ _) (pow_nonneg h0.le _)

end WalkData
end ReturnBound
end

noncomputable section
namespace ReturnBound
open Finset Classical Cubic OMA.S_arxiv_2106_03174 OMA.R_arxiv_2106_03174_R3

lemma even_calc {k a t D : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hd : 0 < D)
    (ht : t^8 ≤ 1024*k) (hu : k^2 / 8 * a ≤ D*t^4) :
    a ≤ 256*D*k^((-3:ℝ)/2) := by
  rw [neg_div,Real.rpow_neg hk.le,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hk.le]
  norm_num
  apply le_of_mul_le_mul_right _ hk
  linarith only [pow_le_pow_left₀ (by positivity) hu 2,
    mul_le_mul_of_nonneg_left ht (sq_nonneg D)]

lemma WalkData.even {V : Type} {X : Net V} (W : WalkData X) :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ => X.p (2*k) X.o X.o)
      (fun k : ℕ => W.ρ^(2*k) * (k:ℝ)^((-3:ℝ)/2)) := by
  obtain ⟨D,hd,hD⟩ := W.growth
  apply Asymptotics.IsBigO.of_bound (256*D)
  filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with k hk
  obtain ⟨n,hn,ht⟩ := Grid.choose k hk
  have h1 := (W.lower (W.grid.sp n) (W.grid.lt n) k (W.grid.power hn)).trans (hD n)
  have h2 := even_calc (Nat.cast_pos.mpr hk) (W.ann _ _ _) hd ht h1
  have hρ := W.pos
  rw [Real.norm_of_nonneg (X.pn _ _ _), Real.norm_of_nonneg (by positivity :
    0 ≤ W.ρ^(2*k) * (k:ℝ)^((-3:ℝ)/2))]
  exact ((div_le_iff₀ (pow_pos hρ _)).mp h2).trans_eq (by ring)

lemma below (V : Type) (G : SimpleGraph V) (hconn : G.Connected)
    (hf : ∀ x, (G.neighborSet x).Finite) (htr : ∀ x y, ∃ φ : G ≃g G, φ x = y)
    (o : V) (hd : 1 ≤ (G.neighborSet o).ncard)
    (hp : 0 < specRad G o) (hl : specRad G o < 1)
    (hm : Antitone fun k : ℕ => retProb G o (2*k) / specRad G o^(2*k)) :
    Asymptotics.IsBigO Filter.atTop (fun k : ℕ => retProb G o (2*k))
      (fun k : ℕ => specRad G o^(2*k) * (k:ℝ)^((-3:ℝ)/2)) := by
  let X : Net V := ⟨G,o,hconn,hf,htr,by omega⟩
  let W : WalkData X := ⟨specRad G o,hp,hl,hm⟩
  exact W.even

end ReturnBound
end

open OMA.S_arxiv_2106_03174 OMA.R_arxiv_2106_03174_R3

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_03174.main := by
  have h1 := Cubic.amenable
  intro V G hconn hfin htrans v hsumm
  rcases Nat.eq_zero_or_pos (G.neighborSet v).ncard with hzero | hd1
  · exact case_deg_zero G v hzero
  · have hge : 1 ≤ (G.neighborSet v).ncard := hd1
    have hρ_pos : 0 < specRad G v := specRad_pos G hfin htrans v hd1
    have hρ_le : specRad G v ≤ 1 := specRad_le_one G hfin htrans v
    have hanti : Antitone (fun k : ℕ => retProb G v (2 * k) / specRad G v ^ (2 * k)) :=
      antitone_norm_retProb_even G hfin htrans v hd1
    refine isBigO_of_even G hfin htrans v hd1 ?_
    rcases hρ_le.eq_or_lt with hρ_eq | hρ_lt
    · have hanti1 : Antitone (fun k : ℕ => retProb G v (2 * k)) := by
        simpa [hρ_eq] using hanti
      have heven1 := h1 V G hconn hfin htrans v hge hsumm hρ_eq hanti1
      simpa [hρ_eq] using heven1
    · exact ReturnBound.below V G hconn hfin htrans v hd1 hρ_pos hρ_lt hanti
