import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
A perfect matching leaves a disjoint union of cycles. The remaining
hypothesis assigns eight roles along the oriented cycles and across
matching edges. These roles give two distinct slots per center.

The absence of a small improving circulation bounds the count of each
nonzero value by the count of zero values on every oriented cycle.
-/

namespace OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators

private theorem cycleCounts {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : Equiv.Perm V)
    (adj : ∀ v, G.Adj v (n v)) (noBack : ∀ v, n (n v) ≠ v)
    (f : V → V → ZMod 3) (skew : ∀ u v, f v u = -f u v)
    (noGain : ¬ ∃ k : V → V → ZMod 3,
      (Finset.univ.filter fun v => (Finset.univ.filter fun u => k v u ≠ 0).card = 3).card ≤ 2 ∧
      (∀ u v, k u v ≠ 0 → G.Adj u v) ∧
      (∀ u v, k v u = -k u v) ∧ (∀ v, ∑ u, k u v = 0) ∧
      (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = 0 then (1 : ℕ) else 0) <
        (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = k v u then (1 : ℕ) else 0))
    (S : Finset V) (closed : ∀ v, n v ∈ S ↔ v ∈ S) (t : ZMod 3) (ht : t ≠ 0) :
    (S.filter fun v => f v (n v) = t).card ≤ (S.filter fun v => f v (n v) = 0).card := by
  classical
  let step (u v : V) := u ∈ S ∧ n u = v
  let k (u v : V) : ZMod 3 := (if step u v then t else 0) - (if step v u then t else 0)
  have exclusive (u v : V) (hu : step u v) (hv : step v u) : False :=
    noBack u (hu.2.symm ▸ hv.2)
  have kAdj (u v : V) (h : k u v ≠ 0) : G.Adj u v := by
    by_cases hu : step u v
    · exact hu.2 ▸ adj u
    · by_cases hv : step v u
      · exact (hv.2 ▸ adj v : G.Adj v u).symm
      · exact False.elim (h (by simp [k, hu, hv]))
  have kSkew (u v : V) : k v u = -k u v := by simp [k, neg_sub]
  have kSum (v : V) : ∑ u, k u v = 0 := by
    dsimp only [k]
    rw [Finset.sum_sub_distrib]
    have inc : (∑ u, if step u v then t else 0) = if v ∈ S then t else 0 := by
      rw [Finset.sum_eq_single (n.symm v)]
      · simp only [step, Equiv.apply_symm_apply, and_true]
        have hmem : n.symm v ∈ S ↔ v ∈ S :=
          (closed (n.symm v)).symm.trans (by rw [n.apply_symm_apply])
        simp [hmem]
      · intro u _ hu
        have ne : n u ≠ v := fun eq => hu (n.injective (eq.trans (n.apply_symm_apply v).symm))
        simp [step, ne]
      · simp
    have out : (∑ u, if step v u then t else 0) = if v ∈ S then t else 0 := by
      rw [Finset.sum_eq_single (n v)]
      · simp [step]
      · intro u _ hu
        simp [step, Ne.symm hu]
      · simp
    rw [inc, out, sub_self]
  have lowDegree (v : V) : (Finset.univ.filter fun u => k v u ≠ 0).card ≤ 2 := by
    have sub : (Finset.univ.filter fun u => k v u ≠ 0) ⊆ {n v, n.symm v} := by
      intro u hu
      by_cases h : step v u
      · exact Finset.mem_insert.mpr (Or.inl h.2.symm)
      · by_cases h' : step u v
        · exact Finset.mem_insert.mpr
            (Or.inr (Finset.mem_singleton.mpr (n.injective (h'.2.trans (n.apply_symm_apply v).symm))))
        · exact False.elim ((Finset.mem_filter.mp hu).2 (by simp [k, h, h']))
    exact (Finset.card_le_card sub).trans Finset.card_le_two
  have noBranch : (Finset.univ.filter fun v => (Finset.univ.filter fun u => k v u ≠ 0).card = 3).card ≤ 2 := by
    have absent (v : V) : (Finset.univ.filter fun u => k v u ≠ 0).card ≠ 3 := by
      have := lowDegree v
      omega
    simp [absent]
  have twice (P : V → V → Prop) [DecidableRel P] :
      (∑ v, ∑ u, ((if step v u ∧ P v u then (1 : ℕ) else 0) +
        (if step u v ∧ P u v then 1 else 0))) = 2 * (S.filter fun v => P v (n v)).card := by
    have one (v : V) : (∑ u, if step v u ∧ P v u then (1 : ℕ) else 0) =
        if v ∈ S ∧ P v (n v) then 1 else 0 := by
      rw [Finset.sum_eq_single (n v)]
      · simp [step]
      · intro u _ hu
        simp [step, Ne.symm hu]
      · simp
    have swap : (∑ v, ∑ u, if step u v ∧ P u v then (1 : ℕ) else 0) =
        ∑ v, ∑ u, if step v u ∧ P v u then (1 : ℕ) else 0 := Finset.sum_comm
    simp only [Finset.sum_add_distrib, swap, one, Finset.sum_boole, Nat.cast_id, two_mul]
    congr 1 <;> congr 1 <;> ext v <;> simp
  have cancel (v u : V) :
      (if k v u ≠ 0 ∧ f v u = k v u then (1 : ℕ) else 0) =
        (if step v u ∧ f v u = t then 1 else 0) + (if step u v ∧ f u v = t then 1 else 0) := by
    by_cases h : step v u
    · have h' : ¬ step u v := exclusive v u h
      simp [k, h, h', ht]
    · by_cases h' : step u v
      · simp [k, h, h', ht, skew u v]
      · simp [k, h, h']
  have add (v u : V) :
      (if k v u ≠ 0 ∧ f v u = 0 then (1 : ℕ) else 0) =
        (if step v u ∧ f v u = 0 then 1 else 0) + (if step u v ∧ f u v = 0 then 1 else 0) := by
    by_cases h : step v u
    · have h' : ¬ step u v := exclusive v u h
      simp [k, h, h', ht]
    · by_cases h' : step u v
      · simp [k, h, h', ht, skew u v]
      · simp [k, h, h']
  have added : (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = 0 then (1 : ℕ) else 0) =
      2 * (S.filter fun v => f v (n v) = 0).card := by
    simp only [add, twice]
  have canceled : (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = k v u then (1 : ℕ) else 0) =
      2 * (S.filter fun v => f v (n v) = t).card := by
    simp only [cancel, twice]
  have h : ¬ (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = 0 then (1 : ℕ) else 0) <
      (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = k v u then (1 : ℕ) else 0) :=
    fun gain => noGain ⟨k, noBranch, kAdj, kSkew, kSum, gain⟩
  rw [added, canceled] at h
  omega


private theorem hallOfCode {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V → V) (mm : Function.Involutive m) (mateAdj : ∀ v, G.Adj v (m v))
    (n : Equiv.Perm V) (adj : ∀ v, G.Adj v (n v))
    (r : V → Fin 8)
    (firstRule : ∀ v, r v = 0 ↔ r (n v) = 1)
    (lastRule : ∀ v, r v = 1 ↔ r (n v) = 2)
    (forwardRule : ∀ v, r v = 3 ↔ r (n v) = 4)
    (backwardRule : ∀ v, r v = 6 ↔ r (n v) = 5)
    (matchingRule : ∀ v, r v = 7 ↔ r (m v) = 3 ∨ r (m v) = 5) :
    ∃ C : Finset V, 3 * C.card = Fintype.card V ∧
      ∀ S : Finset (↥C × Fin 2), S.card ≤
        (S.biUnion fun i => (Finset.univ : Finset {u : V // u ∉ C}).filter
          fun u => G.Adj u.val i.1.val).card := by
  classical
  let p := n.symm
  let isCenter (v : V) := r v = 1 ∨ r v = 3 ∨ r v = 5
  have np (v : V) : n (p v) = v := n.apply_symm_apply v
  have pn (v : V) : p (n v) = v := n.symm_apply_apply v
  have first (v : V) : r (p v) = 0 ↔ r v = 1 := by
    simpa only [np] using firstRule (p v)
  have back (v : V) : r (p v) = 6 ↔ r v = 5 := by
    simpa only [np] using backwardRule (p v)
  have matched (v : V) : r (m v) = 7 ↔
      r v = 3 ∨ r v = 5 := by
    simpa only [mm v] using matchingRule (m v)
  let left (v : V) := if r v = 1 then p v else m v
  let right (v : V) := if r v = 5 then p v else n v
  let vertex (v : V) (i : Fin 3) :=
    if i = 0 then v else if i = 1 then left v else right v
  let key (v : V) : V × Fin 3 :=
    if r v = 0 then (n v, 1)
    else if r v = 2 then (p v, 2)
    else if r v = 4 then (p v, 2)
    else if r v = 6 then (n v, 2)
    else if r v = 7 then (m v, 1)
    else (v, 0)
  have keyVertex (v : V) (hc : isCenter v) (i : Fin 3) :
      key (vertex v i) = (v, i) := by
    rcases hc with h | h | h
    · have hl := (first v).mpr h
      have hr : r (n v) = 2 := (lastRule v).mp h
      fin_cases i <;> simp [vertex, left, right, key, h, hl, hr, np, pn]
    · have hl := (matched v).mpr (Or.inl h)
      have hr : r (n v) = 4 := (forwardRule v).mp h
      fin_cases i <;> simp [vertex, left, right, key, h, hl, hr, mm v, pn]
    · have hl := (matched v).mpr (Or.inr h)
      have hr := (back v).mpr h
      fin_cases i <;> simp [vertex, left, right, key, h, hl, hr, mm v, np]
  let C : Finset V := Finset.univ.filter fun v => isCenter v
  have memC (v : V) : v ∈ C ↔ isCenter v := by simp [C]
  let toVertex (q : ↥C × Fin 3) := vertex q.1.val q.2
  have inj : Function.Injective toVertex := by
    intro a b h
    have he := congrArg key h
    change key (vertex a.1.val a.2) = key (vertex b.1.val b.2) at he
    rw [keyVertex _ ((memC _).mp a.1.property), keyVertex _ ((memC _).mp b.1.property)] at he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun q : V × Fin 3 => q.2) he)
  have cover (w : V) : ∃ v, isCenter v ∧ ∃ i : Fin 3, vertex v i = w := by
    have roles : ∀ t : Fin 8,
        t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by
      decide +kernel
    rcases roles (r w) with h | h | h | h | h | h | h | h
    · have hc : r (n w) = 1 := (firstRule w).mp h
      exact ⟨n w, Or.inl hc, 1, by simp [vertex, left, hc, pn]⟩
    · exact ⟨w, Or.inl h, 0, by simp [vertex]⟩
    · have hc : r (p w) = 1 := (lastRule (p w)).mpr (by simpa only [np] using h)
      exact ⟨p w, Or.inl hc, 2, by simp [vertex, right, hc, np]⟩
    · exact ⟨w, Or.inr (Or.inl h), 0, by simp [vertex]⟩
    · have hc : r (p w) = 3 := (forwardRule (p w)).mpr (by simpa only [np] using h)
      exact ⟨p w, Or.inr (Or.inl hc), 2, by simp [vertex, right, hc, np]⟩
    · exact ⟨w, Or.inr (Or.inr h), 0, by simp [vertex]⟩
    · have hc : r (n w) = 5 := (backwardRule w).mp h
      exact ⟨n w, Or.inr (Or.inr hc), 2, by simp [vertex, right, hc, pn]⟩
    · rcases (matchingRule w).mp h with hc | hc
      · exact ⟨m w, Or.inr (Or.inl hc), 1, by simp [vertex, left, hc, mm w]⟩
      · exact ⟨m w, Or.inr (Or.inr hc), 1, by simp [vertex, left, hc, mm w]⟩
  have surj : Function.Surjective toVertex := by
    intro v
    obtain ⟨c, hc, i, hi⟩ := cover v
    exact ⟨(⟨c, (memC c).mpr hc⟩, i), hi⟩
  have count := Fintype.card_congr (Equiv.ofBijective toVertex ⟨inj, surj⟩)
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.mul_comm] at count
  refine ⟨C, count, ?_⟩
  let slot (i : Fin 2) : Fin 3 := ⟨i.val + 1, by omega⟩
  have nonzero (i : Fin 2) : slot i ≠ 0 := by
    intro he
    have hv := congrArg Fin.val he
    change i.val + 1 = 0 at hv
    omega
  let leaf (q : ↥C × Fin 2) : {u : V // u ∉ C} :=
    ⟨toVertex (q.1, slot q.2), by
      intro h
      have he : toVertex (q.1, slot q.2) = toVertex (⟨_, h⟩, 0) := by
        simp [toVertex, vertex]
      exact nonzero q.2 (congrArg Prod.snd (inj he))⟩
  have leafInj : Function.Injective leaf := by
    intro a b h
    have he : (a.1, slot a.2) = (b.1, slot b.2) := inj (congrArg Subtype.val h)
    refine Prod.ext (congrArg (fun q : ↥C × Fin 3 => q.1) he) ?_
    apply Fin.ext
    have hs := congrArg (fun q : ↥C × Fin 3 => q.2.val) he
    change a.2.val + 1 = b.2.val + 1 at hs
    omega
  have adjLeft (v : V) : G.Adj (left v) v := by
    by_cases h : r v = 1
    · simpa only [left, if_pos h, np] using adj (p v)
    · simpa only [left, if_neg h] using (mateAdj v).symm
  have adjRight (v : V) : G.Adj (right v) v := by
    by_cases h : r v = 5
    · simpa only [right, if_pos h, np] using adj (p v)
    · simpa only [right, if_neg h] using (adj v).symm
  have adjLeaf (v : ↥C) (i : Fin 2) : G.Adj (leaf (v, i)).val v.val := by
    fin_cases i
    · exact adjLeft v.val
    · exact adjRight v.val
  intro S
  rw [← Finset.card_image_of_injective S leafInj]
  apply Finset.card_le_card
  intro u hu
  obtain ⟨⟨v, i⟩, hvi, rfl⟩ := Finset.mem_image.mp hu
  exact Finset.mem_biUnion.mpr ⟨(v, i), hvi, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, adjLeaf v i⟩⟩

open OMA.S_mo_210576

/-- Choose a perfect matching by its mate map. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G →
    ∃ m : V → V, Function.Involutive m ∧ ∀ v, G.Adj v (m v)

/-- Orient each cycle in the complement of a perfect matching. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ∀ m : V → V, Function.Involutive m →
    (∀ v, G.Adj v (m v)) → ∃ n : Equiv.Perm V,
      ∀ v, G.Adj v (n v) ∧ n v ≠ m v ∧ n (n v) ≠ v

-- Roles zero to two give three consecutive cycle vertices.
-- Roles three and four give a center and its successor.
-- Roles five and six give a center and its predecessor.
-- Role seven marks a leaf paired to a mixed center by the matching.
/-- For a balance with no small improving circulation, assign roles along the
    oriented cycles and across the matching edges. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G → 3 ∣ Fintype.card V →
    (¬ ∃ p : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ p i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (p i) (p (i + 1))) →
    ∀ f : V → V → ZMod 3,
      (((∀ u v, f u v ≠ 0 → G.Adj u v) ∧ (∀ u v, f v u = -f u v)) ∧
        ∀ v, ∑ u, f u v = 2) →
      (SimpleGraph.fromRel (fun u v => f u v ≠ 0)).IsAcyclic →
      (∃ v, (Finset.univ.filter fun u => f v u ≠ 0).card = 3) →
      (¬ ∃ k : V → V → ZMod 3,
        (Finset.univ.filter fun v => (Finset.univ.filter fun u => k v u ≠ 0).card = 3).card ≤ 2 ∧
        (∀ u v, k u v ≠ 0 → G.Adj u v) ∧
        (∀ u v, k v u = -k u v) ∧ (∀ v, ∑ u, k u v = 0) ∧
        (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = 0 then (1 : ℕ) else 0) <
          (∑ v, ∑ u, if k v u ≠ 0 ∧ f v u = k v u then (1 : ℕ) else 0)) →
      ∀ m : V → V, Function.Involutive m → (∀ v, G.Adj v (m v)) →
      ∀ n : Equiv.Perm V, (∀ v, G.Adj v (n v) ∧ n v ≠ m v ∧ n (n v) ≠ v) →
      (∀ S : Finset V, (∀ v, n v ∈ S ↔ v ∈ S) → ∀ t : ZMod 3, t ≠ 0 →
        (S.filter fun v => f v (n v) = t).card ≤ (S.filter fun v => f v (n v) = 0).card) →
      ∃ r : V → Fin 8, ∀ v,
        (r v = 0 ↔ r (n v) = 1) ∧ (r v = 1 ↔ r (n v) = 2) ∧
        (r v = 3 ↔ r (n v) = 4) ∧ (r v = 6 ↔ r (n v) = 5) ∧
        (r v = 7 ↔ r (m v) = 3 ∨ r (m v) = 5)

theorem main : H1 → H2 → H3 → OMA.R_mo_210576_R1_H2_R1_H2_R1.H2 := by
  intro matching orientation labeling V _ _ G _ cubic connected div noPath
    f balanced forest branch noGain
  obtain ⟨m, hm, madj⟩ := matching V G cubic connected
  obtain ⟨n, hn⟩ := orientation V G cubic m hm madj
  have counts := cycleCounts G n (fun v => (hn v).1) (fun v => (hn v).2.2)
    f balanced.1.2 noGain
  obtain ⟨r, rules⟩ :=
    labeling V G cubic connected div noPath f balanced forest branch noGain m hm madj n hn counts
  exact hallOfCode G m hm madj n (fun v => (hn v).1) r
    (fun v => (rules v).1) (fun v => (rules v).2.1) (fun v => (rules v).2.2.1)
    (fun v => (rules v).2.2.2.1) (fun v => (rules v).2.2.2.2)

end OMA.R_mo_210576_R1_H2_R1_H2_R1_H2_R1
