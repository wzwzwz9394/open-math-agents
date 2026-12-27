import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset

-- Credit: @lfzax
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8ea7b1ad51853f1dadfb8a090b6324e4ce1f151/proofs/RamseyNumbers.ramsey_number_three_eight.R3.H2.R1.H2.lean
/- The weighted triple count is adapted from @OrcaWhisper's 43-incidence proof.
The construction restoring the first vertex follows the parent reduction
by @OrcaWhisper (#205352). At least 14 vertices have pair supports. If
there are at least 18 such vertices their supports are distinct, so the
dense case reduces to any 19 of them. -/

open Finset SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H3_R1

private theorem fold
    (impossible : ∀ (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7)),
      G.CliqueFree 3 → (∀ i, 2 ≤ (P i).card) →
      (∀ i j, G.Adj i j → Disjoint (P i) (P j)) →
      44 ≤ (∑ i, (P i).card) → (∑ i, (P i).card) ≤ 49 →
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) → False) :
    OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1.H3 := by
  intro F A B D dsize tri bfree apart bd asize total low
  classical
  let G : SimpleGraph (Fin 21) :=
    { Adj := Fin.cases (Fin.cases False (· ∈ B)) (fun u => Fin.cases (u ∈ B) (F.Adj u))
      symm := ⟨by
        intro i j h
        refine Fin.cases ?_ (fun i => ?_) i j h
        · exact Fin.cases (fun h => h) (fun _ h => h)
        · exact Fin.cases (fun h => h) (fun _ h => h.symm)⟩
      loopless := ⟨by
        intro i
        cases i using Fin.cases with
        | zero => exact fun h => h
        | succ i => exact F.loopless.irrefl i⟩ }
  let P : Fin 21 → Finset (Fin 7) := Fin.cases D A
  have gt : G.CliqueFree 3 := by
    intro C hc
    obtain ⟨x, y, z, xy, xz, yz, _⟩ := SimpleGraph.is3Clique_iff.mp hc
    have fCycle (x y z : Fin 20) (xy : F.Adj x y) (yz : F.Adj y z) (zx : F.Adj z x) :
        False := tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨xy, zx.symm, yz⟩)
    refine Fin.cases (motive := fun x => ∀ y z, G.Adj x y → G.Adj y z → G.Adj z x → False)
      ?_ (fun x => ?_) x y z xy yz xz.symm
    · refine Fin.cases ?_ (fun y => ?_)
      · intro z h _ _
        exact h
      · intro z
        refine Fin.cases (fun _ _ h => h) (fun z hy e hz => ?_) z
        exact (bfree hy hz (show F.Adj y z from e).ne).2 e
    · refine Fin.cases ?_ (fun y => ?_)
      · intro z
        refine Fin.cases (fun _ h _ => h) (fun z hx hz e => ?_) z
        exact (bfree hz hx (show F.Adj z x from e).ne).2 e
      · intro z
        refine Fin.cases (fun e hy hx => ?_) (fun z => fCycle x y z) z
        exact (bfree hx hy (show F.Adj x y from e).ne).2 e
  have sizes : ∀ i, 2 ≤ (P i).card := Fin.cases dsize.ge asize
  have disjoint : ∀ i j, G.Adj i j → Disjoint (P i) (P j) :=
    Fin.cases (Fin.cases False.elim (fun j e => (bd j e).symm))
      (fun i => Fin.cases (bd i) (apart i))
  have sum : (∑ i, (P i).card) = D.card + ∑ i, (A i).card :=
    Fin.sum_univ_succ (fun i => (P i).card)
  by_contra noJ
  apply impossible G P gt sizes disjoint (sum.symm ▸ low) (sum.symm ▸ total)
  intro I iFree
  let J := univ.filter (fun j : Fin 20 => j.succ ∈ I)
  have memJ (j : Fin 20) : j ∈ J ↔ j.succ ∈ I := by simp [J]
  have jFree : Fᶜ.IsClique J := by
    intro x hx y hy ne
    exact ⟨ne, (iFree ((memJ x).mp hx) ((memJ y).mp hy) (fun e => ne (Fin.succ_inj.mp e))).2⟩
  let s : Fin 20 ↪ Fin 21 := ⟨Fin.succ, fun _ _ eq => Fin.succ_inj.mp eq⟩
  have memMap (j : Fin 20) : j.succ ∈ J.map s ↔ j.succ ∈ I := by
    change s j ∈ J.map s ↔ _
    rw [mem_map']
    exact memJ j
  have zeroNotMem : (0 : Fin 21) ∉ J.map s := by
    intro h
    obtain ⟨j, _, eq⟩ := mem_map.mp h
    exact Fin.succ_ne_zero j eq
  have merged : (J.map s).biUnion P = J.biUnion A := by
    ext a
    simp only [mem_biUnion, mem_map]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, ha⟩
      exact ⟨j, hj, ha⟩
    · rintro ⟨j, hj, ha⟩
      exact ⟨s j, ⟨j, hj, rfl⟩, ha⟩
  by_cases hzero : (0 : Fin 21) ∈ I
  · have eq : I = insert 0 (J.map s) := by
      ext i
      refine Fin.cases (by simp [hzero]) (fun j => ?_) i
      simpa only [mem_insert, Fin.succ_ne_zero, false_or] using (memMap j).symm
    have dj : Disjoint J B := by
      apply Finset.disjoint_left.mpr
      intro j hj b
      exact (iFree hzero ((memJ j).mp hj) (Ne.symm (Fin.succ_ne_zero j))).2 b
    rw [eq, card_insert_of_notMem zeroNotMem, card_map, biUnion_insert, merged, union_comm]
    exact Nat.le_of_not_gt (fun lt => noJ ⟨J, jFree, Or.inr ⟨dj, lt⟩⟩)
  · have eq : I = J.map s := by
      ext i
      exact Fin.cases (iff_of_false hzero zeroNotMem) (fun j => (memMap j).symm) i
    rw [eq, card_map, merged]
    exact Nat.le_of_not_gt (fun lt => noJ ⟨J, jFree, Or.inl lt⟩)

-- Weight a triple by six if it contains p, two if it misses p, zero otherwise.
set_option maxRecDepth 10000 in
private theorem weight_total :
    ∀ p : Finset (Fin 7), p.card = 2 →
      ∑ t ∈ (univ : Finset (Fin 7)).powersetCard 3,
        (if p ⊆ t then 6 else if Disjoint p t then 2 else 0 : ℕ) = 50 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem weight_pair :
    ∀ p q : Finset (Fin 7), p.card = 2 → q.card = 2 →
      ∑ t ∈ (univ : Finset (Fin 7)).powersetCard 3,
        (if q ⊆ t then (if p ⊆ t then 6 else if Disjoint p t then 2 else 0 : ℕ)
         else 0) = (if p = q then 30 else 6) := by
  decide +kernel

-- Hall bounds every triple by three. Summing with the chosen weights
-- gives a base contribution of six per pair and 24 extra per copy of p.
private theorem multiplicity
    (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (p : Finset (Fin 7)) (sizeI : p.card = 2) :
    6 * (univ.filter (fun i => (P i).card = 2)).card +
      24 * (univ.filter (fun i => P i = p)).card ≤ 150 := by
  classical
  let triples := (univ : Finset (Fin 7)).powersetCard 3
  let weight (q t : Finset (Fin 7)) : ℕ :=
    if q ⊆ t then 6 else if Disjoint q t then 2 else 0
  have total : ∑ t ∈ triples, weight p t = 50 := weight_total p sizeI
  have each (q : Finset (Fin 7)) (hq : q.card = 2) :
      ∑ t ∈ triples, (if q ⊆ t then weight p t else 0) = (if p = q then 30 else 6) :=
    weight_pair p q sizeI hq
  let pairs := univ.filter (fun i : Fin 21 => (P i).card = 2)
  let inside (t : Finset (Fin 7)) := pairs.filter (fun i => P i ⊆ t)
  have cap (t : Finset (Fin 7)) (ht : t ∈ triples) : (inside t).card ≤ 3 := by
    have ht3 : t.card = 3 := (mem_powersetCard.mp ht).2
    have clique : Gᶜ.IsClique (inside t) := by
      intro i hi j hj ne
      refine ⟨ne, fun adj => ?_⟩
      have hsubset : P i ∪ P j ⊆ t :=
        union_subset (mem_filter.mp hi).2 (mem_filter.mp hj).2
      have count := card_le_card hsubset
      have si : (P i).card = 2 := (mem_filter.mp (mem_filter.mp hi).1).2
      have sj : (P j).card = 2 := (mem_filter.mp (mem_filter.mp hj).1).2
      rw [card_union_of_disjoint (apart i j adj), si, sj, ht3] at count
      omega
    have cover : (inside t).biUnion P ⊆ t := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hi).2 hxi
    exact (hall _ clique).trans (ht3 ▸ card_le_card cover)
  let copies := univ.filter (fun k : Fin 21 => P k = p)
  have bound : ∑ t ∈ triples, (inside t).card * weight p t ≤ 150 := by
    calc
      _ ≤ ∑ t ∈ triples, 3 * weight p t :=
        sum_le_sum fun t ht => Nat.mul_le_mul_right _ (cap t ht)
      _ = 150 := by rw [← Finset.mul_sum, total]
                    decide
  have count : ∑ t ∈ triples, (inside t).card * weight p t = 6 * pairs.card + 24 * copies.card := by
    calc
      _ = ∑ t ∈ triples, ∑ k ∈ pairs, if P k ⊆ t then weight p t else 0 := by
        apply sum_congr rfl
        intro t _
        rw [← sum_filter]
        simp [inside]
      _ = ∑ k ∈ pairs, ∑ t ∈ triples, if P k ⊆ t then weight p t else 0 :=
        sum_comm
      _ = ∑ k ∈ pairs, (6 + if P k = p then 24 else 0) := by
        apply sum_congr rfl
        intro k hk
        rw [each (P k) (mem_filter.mp hk).2]
        by_cases h : P k = p
        · simp [h]
        · have hr : p ≠ P k := Ne.symm h
          simp [h, hr]
      _ = 6 * pairs.card + 24 * copies.card := by
        have hf : pairs.filter (fun k => P k = p) = copies := by
          ext k
          simp only [pairs, copies, mem_filter, mem_univ, true_and]
          exact and_iff_right_of_imp (fun eq => eq.symm ▸ (show p.card = 2 from sizeI))
        rw [sum_add_distrib, ← sum_filter]
        simp [hf, Nat.mul_comm]
  rw [count] at bound
  exact bound

-- Pull the graph and the supports back along an arbitrary embedding
-- of nineteen pair vertices. Every independent set maps to one of equal size.
private theorem restrict_pairs
    (impossible : ∀ (G : SimpleGraph (Fin 19)) (P : Fin 19 → Finset (Fin 7)),
      G.CliqueFree 3 → (∀ i, (P i).card = 2) → Function.Injective P →
      (∀ i j, G.Adj i j → Disjoint (P i) (P j)) →
      (∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) → False)
    (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7))
    (tri : G.CliqueFree 3)
    (apart : ∀ i j, G.Adj i j → Disjoint (P i) (P j))
    (hall : ∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card)
    (many : 19 ≤ (univ.filter (fun i => (P i).card = 2)).card)
    (inj : Set.InjOn P {i | (P i).card = 2}) : False := by
  let pairs := univ.filter (fun i => (P i).card = 2)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 19) (β := ↥pairs)
    (by rw [Fintype.card_fin, Fintype.card_coe]; exact many)
  let f : Fin 19 ↪ Fin 21 := ⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩
  have size (i : Fin 19) : (P (f i)).card = 2 := (mem_filter.mp (e i).property).2
  apply impossible (G.comap f) (P ∘ f)
    (CliqueFree.comap (SimpleGraph.Embedding.comap f G).isContained tri) size
  · exact fun i j h => f.injective (inj (size i) (size j) h)
  · exact fun i j h => apart (f i) (f j) h
  · intro I free
    have independent : Gᶜ.IsClique (I.map f) := by
      intro x hx y hy ne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact ⟨ne, (free hi hj (fun eq => ne (congrArg f eq))).2⟩
    have covered : (I.map f).biUnion P = I.biUnion (P ∘ f) := by
      ext a
      simp only [mem_biUnion, mem_map]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, ha⟩
        exact ⟨i, hi, ha⟩
      · rintro ⟨i, hi, ha⟩
        exact ⟨f i, ⟨i, hi, rfl⟩, ha⟩
    simpa only [card_map, covered] using hall _ independent

def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 19)) (P : Fin 19 → Finset (Fin 7)),
    G.CliqueFree 3 → (∀ i, (P i).card = 2) → Function.Injective P →
    (∀ i j, G.Adj i j → Disjoint (P i) (P j)) →
    (∀ I : Finset (Fin 19), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) → False

def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7)),
    G.CliqueFree 3 → (∀ i, 2 ≤ (P i).card) →
    (∀ i j, G.Adj i j → Disjoint (P i) (P j)) →
    (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) →
    (univ.filter (fun i => (P i).card = 2)).card = 18 →
    Set.InjOn P {i | (P i).card = 2} →
    45 ≤ (∑ i, (P i).card) → (∑ i, (P i).card) ≤ 49 → False

def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 21)) (P : Fin 21 → Finset (Fin 7)),
    G.CliqueFree 3 → (∀ i, 2 ≤ (P i).card) →
    (∀ i j, G.Adj i j → Disjoint (P i) (P j)) →
    (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion P).card) →
    14 ≤ (univ.filter (fun i => (P i).card = 2)).card →
    (univ.filter (fun i => (P i).card = 2)).card ≤ 17 →
    (∀ p : Finset (Fin 7), p.card = 2 → (univ.filter (fun i => P i = p)).card ≤ 2) →
    46 ≤ (∑ i, (P i).card) → (∑ i, (P i).card) ≤ 49 → False

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1.H3 := by
  rintro dense eighteen sparse
  apply fold
  intro G P tri size apart _low high hall
  let n := (univ.filter (fun i => (P i).card = 2)).card
  have budget : 63 ≤ (∑ i, (P i).card) + n := by
    have h : (∑ _ : Fin 21, (3 : ℕ)) ≤
        ∑ i, ((P i).card + if (P i).card = 2 then 1 else 0) := by
      apply sum_le_sum
      intro i _
      have := size i
      split <;> omega
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
      sum_boole, Nat.cast_id] at h
    exact h
  have bound (p : Finset (Fin 7)) (hp : p.card = 2) :
      6 * n + 24 * (univ.filter (fun i => P i = p)).card ≤ 150 :=
    multiplicity G P apart hall p hp
  by_cases many : 18 ≤ n
  · have inj : Set.InjOn P {i | (P i).card = 2} := by
      intro i hi j _ eq
      have h := bound (P i) hi
      have one : (univ.filter (fun k => P k = P i)).card ≤ 1 := by omega
      exact card_le_one.mp one i (mem_filter.mpr ⟨mem_univ _, rfl⟩)
        j (mem_filter.mpr ⟨mem_univ _, eq.symm⟩)
    rcases many.eq_or_lt with same | more
    · exact eighteen G P tri size apart hall same.symm inj (by omega) high
    · exact restrict_pairs dense G P tri apart hall more inj
  · have copies (p : Finset (Fin 7)) (hp : p.card = 2) :
        (univ.filter (fun i => P i = p)).card ≤ 2 := by
      have := bound p hp
      omega
    exact sparse G P tri size apart hall (show 14 ≤ n by omega)
      (show n ≤ 17 by omega) copies (by omega) high

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H2_R1_H3_R1
