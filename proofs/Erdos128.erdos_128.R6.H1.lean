import OMAReductions.R_Erdos128_erdos_128_R6
import Mathlib

/-!
# Sparse halves after deleting at most one fortieth of the vertices

This proves the R6.H1 conclusion without the additional exclusion of a
homomorphism. Assign every outsider a pentagon label compatible with its
neighbours in the core. The trial at i starts with the two neighbouring
labels. An outsider may also join a further trial when its degree into the
unique contact class is at most n/8. Each edge within a base trial joins
two outsiders with disjoint neighbourhoods in the corresponding class.
The resulting degree deficits pay for these edges in the five-trial sum.

Source: https://www.erdosproblems.com/128 and FormalConjectures/ErdosProblems/128.lean.
We use the merged parent R6 by @damred, including its seed and rounding
lemmas, and retain its credits to @ashnewmanjones for induced-edge counts
and @bigdegenenergy (#260573) for finite rounding. See the LTS Wiki source
https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean
and the independent-set estimate in Razborov, arXiv:2104.09406, Theorem 3.6.
-/

-- Step Erdos128.erdos_128.R6.H1: hypothesis H1 of reduction Erdos128.erdos_128.R6
-- Credit: @mattdax
-- H1 := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →  (∃(C:V→Option (Fin 5))(O:Finset V),40*O.card ≤ Fintype.card V ∧ (∀v,v∈O ↔ C v=none) ∧ (∀u v i j,C u=some i → C v=some j → (G.Adj u v ↔ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) i j=true))) → ¬ (∃(W:Type)(H:SimpleGraph W)(f:G →g H)(core:Fin 5→W)(O:Finset V),H.CliqueFree 3 ∧ (∀i j,H.Adj (core i) (core j) ↔ (fun i j:Fin 5=>((i.val+1)%5==j.val || (j.val+1)%5==i.val)) i j=true) ∧ 20*O.card ≤ 3*Fintype.card V ∧ (∀v,v∉O → ∃j,f v=core j)) →  ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

namespace SparseCore40
open Finset
open scoped Classical
open OMA.R_Erdos128_erdos_128_R6

def near (i j : Fin 5) : Prop :=
  (((i.val+1)%5 == j.val || (j.val+1)%5 == i.val) = true)

variable {V : Type} [Fintype V]

noncomputable def cls (f : V → Fin 5) (O : Finset V) (i : Fin 5) : Finset V :=
  univ.filter fun v => v ∉ O ∧ f v = i

def goal (G : SimpleGraph V) : Prop :=
  ∃ T : Finset V, T.card = Fintype.card V / 2 ∧
    50 * (G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L951-L970 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L1104-L1123 (via LTS Wiki)
-- Uses the merged Erdos128.erdos_128.R6 lemmas independentFloor, slope15,
-- and two_mul_induce (the induced-edge count credited there to @ashnewmanjones).
theorem clsBound (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (O : Finset V) (f : V → Fin 5) (small : 40 * O.card ≤ Fintype.card V)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v))
    (bad : ¬ goal G) (i : Fin 5) :
    40 * (cls f O i).card ≤ 9 * Fintype.card V := by
  classical
  -- The three nonadjacent pairs below cover all five classes, counting i twice.
  let J (x y : Fin 5) := univ.filter fun v : V => v ∉ O ∧ (f v = x ∨ f v = y)
  have pair (x y : Fin 5)
      (sep : ∀ a b : Fin 5, (a = x ∨ a = y) → (b = x ∨ b = y) → ¬ near a b) :
      5 * (J x y).card ≤ 2 * Fintype.card V := by
    have ind : ∀ u ∈ J x y, ∀ v ∈ J x y, ¬ G.Adj u v := by
      intro u hu v hv huv
      obtain ⟨ho, hx⟩ := (mem_filter.mp hu).2
      exact sep (f u) (f v) hx (mem_filter.mp hv).2.2 (ok u v ho huv)
    by_contra! h
    apply bad
    by_cases hb : Fintype.card V / 2 ≤ (J x y).card
    · exact independentFloor G _ ind hb
    have hz : (G.induce (J x y : Set V)).edgeSet.ncard = 0 := by
      have hc := two_mul_induce G (J x y)
      have he : (∑ u ∈ J x y, ((J x y).filter (G.Adj u)).card) = 0 := by
        refine sum_eq_zero fun u hu => card_eq_zero.mpr ?_
        exact filter_eq_empty_iff.mpr fun _ hv => ind u hu _ hv
      omega
    apply slope15 G tri (J x y) (by omega)
    rw [hz, Nat.cast_zero]
    have rat : 2 * (Fintype.card V : ℚ) < 5 * ((J x y).card : ℚ) := by
      exact_mod_cast h
    nlinarith only [mul_le_mul_of_nonneg_left rat.le (show (0 : ℚ) ≤ Fintype.card V by positivity)]
  have sep1 : ∀ i a b : Fin 5, (a = i ∨ a = i + 2) → (b = i ∨ b = i + 2) → ¬ near a b := by
    unfold near
    decide +kernel
  have sep2 : ∀ i a b : Fin 5, (a = i ∨ a = i + 3) → (b = i ∨ b = i + 3) → ¬ near a b := by
    unfold near
    decide +kernel
  have sep3 : ∀ i a b : Fin 5, (a = i + 1 ∨ a = i + 4) → (b = i + 1 ∨ b = i + 4) → ¬ near a b := by
    unfold near
    decide +kernel
  have h1 := pair _ _ (sep1 i)
  have h2 := pair _ _ (sep2 i)
  have h3 := pair _ _ (sep3 i)
  have cv : ∀ i j : Fin 5,
      1 + (if j = i then 1 else 0 : ℕ) =
        (if j = i ∨ j = i + 2 then 1 else 0) +
        (if j = i ∨ j = i + 3 then 1 else 0) +
        (if j = i + 1 ∨ j = i + 4 then 1 else 0) := by
    decide +kernel
  have point (v : V) :
      1 + (if v ∈ cls f O i then 1 else 0 : ℕ) =
        (if v ∈ O then 1 else 0) +
        (if v ∈ J i (i + 2) then 1 else 0) +
        (if v ∈ J i (i + 3) then 1 else 0) +
        (if v ∈ J (i + 1) (i + 4) then 1 else 0) := by
    by_cases hv : v ∈ O
    · simp [J, cls, hv]
    · simpa [J, cls, hv] using cv i (f v)
  have card (S : Finset V) : (∑ v : V, if v ∈ S then 1 else 0 : ℕ) = S.card := by simp
  have hsum := Finset.sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => point v)
  simp only [sum_add_distrib, card, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, mul_one] at hsum
  omega

namespace TrialCount

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L28-L48 (via LTS Wiki)
-- The imported two_mul_induce is from @damred's PR #379378, crediting @ashnewmanjones.
/-- If the two directions together pay at least n on each edge, the total
payment on ordered pairs is at least n times the number of edges. -/
private lemma edgeCharge (G : SimpleGraph V) (S : Finset V) (n : ℕ) (F : V → V → ℕ)
    (pay : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → n ≤ F u v + F v u) :
    (G.induce (S : Set V)).edgeSet.ncard * n ≤ ∑ u ∈ S, ∑ v ∈ S, F u v := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  calc
    _ = (∑ u ∈ S, (S.filter (G.Adj u)).card) * n := by
      rw [← mul_assoc, two_mul_induce]
    _ = ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then n else 0 := by
      rw [sum_mul]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
    _ ≤ ∑ u ∈ S, ∑ v ∈ S, (F u v + F v u) := by
      refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      split
      · exact pay u hu v hv ‹_›
      · exact Nat.zero_le _
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun u v => F v u), two_mul]

omit [Fintype V] in
/-- A constant payment from each selected row can touch at most its
prescribed number of columns, even if the column set extends beyond S. -/
private lemma rowCharge (S A : Finset V) (T : V → Finset V) (P : V → ℕ) (ha : A ⊆ S) :
    (∑ u ∈ S, ∑ v ∈ S, if u ∈ A ∧ v ∈ T u then P u else 0) ≤
      ∑ u ∈ A, (T u).card * P u := by
  calc
    _ ≤ ∑ u ∈ S, if u ∈ A then (T u).card * P u else 0 := by
      refine sum_le_sum fun u _ => ?_
      by_cases hu : u ∈ A
      · simp only [hu, true_and, if_true, ← sum_filter, filter_mem_eq_inter, sum_const,
          smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
      · simp [hu]
    _ = _ := by rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr ha]

end TrialCount

/-- Each end of a base edge pays its deficit. An extra vertex pays in
full for edges to outsiders and to its eligible core neighbors. -/
theorem trialBound (G : SimpleGraph V) (B E O : Finset V) (P D : V → ℕ)
    (small : 40 * O.card ≤ Fintype.card V) (sub : E ⊆ O)
    (base : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v →
      u ∈ O ∧ v ∈ O ∧ Fintype.card V ≤ P u + P v)
    (extra : ∀ u ∈ E, ((B \ O).filter fun v => G.Adj u v).card ≤ D u) :
    40 * (G.induce ((B ∪ E : Finset V) : Set V)).edgeSet.ncard ≤
      (∑ u ∈ B ∩ O, P u) + ∑ u ∈ E, (40 * D u + Fintype.card V) := by
  rcases isEmpty_or_nonempty V with hv | hv
  · have h0 : B ∪ E = ∅ := by ext v; exact (hv.false v).elim
    have hz := two_mul_induce G (B ∪ E)
    rw [h0, sum_empty] at hz
    rw [h0]
    omega
  let n := Fintype.card V
  let S := B ∪ E
  let N (u : V) := ((B \ O).filter fun v => G.Adj u v) ∪ O
  let F (u v : V) := if u ∈ B ∩ O ∧ v ∈ O then P u else 0
  let R (u v : V) := if u ∈ E ∧ v ∈ N u then n else 0
  have cover (u v : V) (hu : u ∈ E) (hv : v ∈ S) (e : G.Adj u v) : R u v = n := by
    have hin : v ∈ N u := by
      by_cases h : v ∈ O
      · exact mem_union_right _ h
      · have hb := (mem_union.mp hv).resolve_right (fun he => h (sub he))
        exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hb, h⟩, e⟩)
    exact if_pos ⟨hu, hin⟩
  have charged := TrialCount.edgeCharge G S n (fun u v => F u v + R u v) (by
    intro u hu v hv e
    rcases mem_union.mp hu with ub | ue
    · rcases mem_union.mp hv with vb | ve
      · obtain ⟨uo, vo, h⟩ := base u ub v vb e
        have h₁ : F u v = P u := if_pos ⟨mem_inter.mpr ⟨ub, uo⟩, vo⟩
        have h₂ : F v u = P v := if_pos ⟨mem_inter.mpr ⟨vb, vo⟩, uo⟩
        change n ≤ P u + P v at h
        omega
      · rw [cover v u ve hu e.symm]
        omega
    · rw [cover u v ue hv e]
      omega)
  simp only [sum_add_distrib] at charged
  have first : (∑ u ∈ S, ∑ v ∈ S, F u v) ≤ ∑ u ∈ B ∩ O, O.card * P u :=
    TrialCount.rowCharge S (B ∩ O) (fun _ => O) P
      (fun _ h => mem_union_left _ (mem_inter.mp h).1)
  have second : (∑ u ∈ S, ∑ v ∈ S, R u v) ≤ ∑ u ∈ E, (N u).card * n :=
    TrialCount.rowCharge S E N (fun _ => n) (fun _ h => mem_union_right _ h)
  have hb : 40 * (∑ u ∈ B ∩ O, O.card * P u) ≤ (∑ u ∈ B ∩ O, P u) * n := by
    rw [← mul_sum, ← mul_assoc, mul_comm _ n]
    exact Nat.mul_le_mul_right _ small
  have he : 40 * (∑ u ∈ E, (N u).card * n) ≤ (∑ u ∈ E, (40 * D u + n)) * n := by
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun u hu => ?_
    have hc : (N u).card ≤ D u + O.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (extra u hu) _)
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    change 40 * O.card ≤ n at small
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n from Fintype.card_pos_iff.mpr hv)
  rw [mul_assoc, add_mul]
  exact (Nat.mul_le_mul_left 40 (charged.trans (Nat.add_le_add first second))).trans
    (by rw [mul_add]; exact Nat.add_le_add hb he)

/-- Every independent set of labels in the pentagon has a common neighbour. -/
private theorem mask_has_neighbour :
    ∀ m : Fin 5 → Bool, (∀ i j, m i = true → m j = true → ¬ near i j) →
      ∃ k, ∀ i, m i = true → near i k := by
  unfold near
  decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L1258-L1301 (via LTS Wiki)
/-- Extend the labels so that each edge with an endpoint in the core respects the pentagon.
The mask records which classes contain a neighbour, adapting the triangle test in
`hostPentagonFifteen` from reduction R6. There can be empty classes. -/
theorem extendCore (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (C : V → Option (Fin 5)) (O : Finset V)
    (out : ∀ v, v ∈ O ↔ C v = none)
    (edge : ∀ u v i j, C u = some i → C v = some j → (G.Adj u v ↔ near i j)) :
    ∃ f : V → Fin 5, (∀ u i, C u = some i → f u = i) ∧
      ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v) := by
  have labels : ∀ v : V, ∃ k : Fin 5, (∀ i, C v = some i → k = i) ∧
      ∀ u i, C u = some i → G.Adj u v → near i k := by
    intro v
    by_cases core : ∃ j, C v = some j
    · obtain ⟨j, hj⟩ := core
      exact ⟨j, fun i hi ↦ Option.some.inj (hj.symm.trans hi),
        fun u i hi huv ↦ (edge u v i j hi hj).mp huv⟩
    let m : Fin 5 → Bool := fun i ↦ decide (∃ u, C u = some i ∧ G.Adj u v)
    have independent : ∀ i j, m i = true → m j = true → ¬ near i j := by
      intro i j hi hj hij
      obtain ⟨u, hu, huv⟩ := of_decide_eq_true hi
      obtain ⟨w, hw, hwv⟩ := of_decide_eq_true hj
      exact tri {u, w, v} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨(edge u w i j hu hw).mpr hij, huv, hwv⟩)
    obtain ⟨k, hk⟩ := mask_has_neighbour m independent
    refine ⟨k, fun i hi ↦ (core ⟨i, hi⟩).elim, ?_⟩
    intro u i hi huv
    exact hk i (decide_eq_true ⟨u, hi, huv⟩)
  choose f hf using labels
  refine ⟨f, fun u i hi ↦ (hf u).1 i hi, ?_⟩
  intro u v hu huv
  cases he : C u with
  | none => exact (hu ((out u).mpr he)).elim
  | some i =>
    rw [(hf u).1 i he]
    exact (hf v).2 u i he huv

namespace Trials

/-- Common neighbour of nonadjacent distinct pentagon vertices. -/
def middle (i x : Fin 5) : Fin 5 := ⟨(3 * (i.val + x.val)) % 5, by omega⟩

def spare (i x : Fin 5) : Prop := i ≠ x ∧ ¬ near i x

local instance (i j : Fin 5) : Decidable (near i j) := by unfold near; infer_instance
local instance (i j : Fin 5) : Decidable (spare i j) := by unfold spare; infer_instance

lemma triangle : ∀ i j k : Fin 5, near i j → near i k → ¬near j k := by decide +kernel

lemma uniqueMiddle : ∀ i x j : Fin 5, spare i x → near i j → near j x →
    j = middle i x := by decide +kernel

lemma twice : ∀ x : Fin 5, (univ.filter (fun i : Fin 5 => near i x)).card = 2 := by
  decide +kernel

/-- Index the extra trials by the base slots whose degree deficits fund them. -/
lemma remap (x : Fin 5) (g : Fin 5 → ℕ) :
    (∑ i : Fin 5, if spare i x then g (middle i x) else 0) =
      ∑ j : Fin 5, if near j x then g j else 0 := by
  rw [← sum_filter, ← sum_filter]
  apply sum_bij (fun i _ => middle i x)
  · have h : ∀ i x, spare i x → near (middle i x) x := by decide +kernel
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, h i x (mem_filter.mp hi).2⟩
  · have h : ∀ i j x, spare i x → spare j x → middle i x = middle j x → i = j := by
      decide +kernel
    exact fun i hi j hj => h i j x (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · have h : ∀ j x, near j x → ∃ i, spare i x ∧ middle i x = j := by decide +kernel
    intro j hj
    obtain ⟨i, hi, hij⟩ := h j x (mem_filter.mp hj).2
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, hij⟩
  · exact fun _ _ => rfl

noncomputable def start (f : V → Fin 5) (i : Fin 5) : Finset V :=
  univ.filter fun v => near i (f v)

noncomputable def deg (G : SimpleGraph V) (O : Finset V) (f : V → Fin 5)
    (i : Fin 5) (v : V) : ℕ :=
  ((cls f O i).filter (G.Adj v)).card

/-- Forty times the positive part of n/8 minus the degree into the specified class. -/
def charge (n : ℕ) (d : Fin 5 → V → ℕ) (i : Fin 5) (v : V) : ℕ :=
  5*n - 40*d i v

noncomputable def bonuses (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ)
    (i : Fin 5) : Finset V :=
  O.filter fun v => spare i (f v) ∧ 40*d (middle i (f v)) v ≤ 5*Fintype.card V

lemma addSub (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) (i : Fin 5) :
    bonuses O f d i ⊆ O := filter_subset _ _

lemma noOverlap (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) (i : Fin 5) :
    Disjoint (start f i) (bonuses O f d i) := by
  exact disjoint_left.mpr fun _ h k => (mem_filter.mp k).2.1.2 (mem_filter.mp h).2

lemma countBase (f : V → Fin 5) :
    ∑ i : Fin 5, (start f i).card = 2 * Fintype.card V := by
  calc
    _ = ∑ i : Fin 5, ∑ v : V, if near i (f v) then 1 else (0:ℕ) := by
      simp [start]
    _ = ∑ v : V, (univ.filter fun i => near i (f v)).card := by
      rw [sum_comm]
      simp
    _ = _ := by simp [twice, mul_comm]

lemma chargeAggregate (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) :
    (∑ i : Fin 5, ∑ v ∈ start f i ∩ O, charge (Fintype.card V) d i v) =
      ∑ i : Fin 5, ∑ v ∈ bonuses O f d i,
        charge (Fintype.card V) d (middle i (f v)) v := by
  have split (i : Fin 5) : start f i ∩ O = O.filter fun v => near i (f v) := by
    ext v
    simp [start, and_comm]
  simp only [split, bonuses, sum_filter]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← remap (f v) (fun j => charge (Fintype.card V) d j v)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hs : spare i (f v)
  · by_cases he : 40*d (middle i (f v)) v ≤ 5*Fintype.card V
    · simp [hs, he]
    · simp [hs, he, charge, Nat.sub_eq_zero_of_le (le_of_not_ge he)]
  · simp [hs]

lemma payExtras (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) (i : Fin 5) :
    (∑ v ∈ bonuses O f d i, charge (Fintype.card V) d (middle i (f v)) v) +
      (∑ v ∈ bonuses O f d i, (40 * d (middle i (f v)) v + Fintype.card V)) =
        6 * Fintype.card V * (bonuses O f d i).card := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ _v ∈ bonuses O f d i, 6 * Fintype.card V := by
      refine sum_congr rfl fun v hv => ?_
      have h : 40*d (middle i (f v)) v ≤ 5*Fintype.card V := (mem_filter.mp hv).2.2
      unfold charge
      omega
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Any edge in the base trial must be wholly outside the core. Neighbourhoods
of adjacent vertices are disjoint, so that their joint degree into class i is
at most 9n/40, leaving a total deficit of at least n/40. -/
lemma basePair (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (O : Finset V) (f : V → Fin 5)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v))
    (i : Fin 5) (bound : 40*(cls f O i).card ≤ 9*Fintype.card V)
    (u : V) (hu : u ∈ start f i) (v : V) (hv : v ∈ start f i) (adj : G.Adj u v) :
    u ∈ O ∧ v ∈ O ∧ Fintype.card V ≤ charge (Fintype.card V) (deg G O f) i u +
      charge (Fintype.card V) (deg G O f) i v := by
  have hn := (mem_filter.mp hu).2
  have hm := (mem_filter.mp hv).2
  refine ⟨by_contra fun h => triangle i _ _ hn hm (ok u v h adj),
    by_contra fun h => triangle i _ _ hm hn (ok v u h adj.symm), ?_⟩
  have dis : Disjoint ((cls f O i).filter (G.Adj u)) ((cls f O i).filter (G.Adj v)) := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    exact tri {u,v,z} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨adj, (mem_filter.mp hz).2, (mem_filter.mp hz').2⟩)
  have h : deg G O f i u + deg G O f i v ≤ (cls f O i).card := by
    unfold deg
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  unfold charge
  omega

/-- A bonus vertex has at most one potential neighbouring core class. -/
lemma bonusDegree (G : SimpleGraph V) (O : Finset V) (f : V → Fin 5)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v))
    (i : Fin 5) (u : V) (hu : u ∈ bonuses O f (deg G O f) i) :
    ((start f i \ O).filter (G.Adj u)).card ≤ deg G O f (middle i (f u)) u := by
  apply card_le_card
  intro v hv
  obtain ⟨hvb, huv⟩ := mem_filter.mp hv
  obtain ⟨hs, hvo⟩ := mem_sdiff.mp hvb
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvo, uniqueMiddle i _ _
    (mem_filter.mp hu).2.1 (mem_filter.mp hs).2 (ok v u hvo huv.symm)⟩, huv⟩

noncomputable def trial (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ)
    (i : Fin 5) : Finset V :=
  start f i ∪ bonuses O f d i

noncomputable def fee (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ)
    (i : Fin 5) : ℕ :=
  (∑ v ∈ start f i ∩ O, charge (Fintype.card V) d i v) +
    ∑ v ∈ bonuses O f d i, (40 * d (middle i (f v)) v + Fintype.card V)

lemma feeBound (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ)
    (i : Fin 5) : fee O f d i ≤ O.card * (11 * Fintype.card V) := by
  rw [show 11 * Fintype.card V = 5 * Fintype.card V + 6 * Fintype.card V by omega, mul_add]
  refine Nat.add_le_add ?_ ?_
  · calc
      _ ≤ ∑ _v ∈ start f i ∩ O, 5 * Fintype.card V :=
        sum_le_sum fun _ _ => Nat.sub_le _ _
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
  · calc
      _ ≤ ∑ _v ∈ bonuses O f d i, 6 * Fintype.card V := by
        refine sum_le_sum fun v hv => ?_
        have h : 40*d (middle i (f v)) v ≤ 5*Fintype.card V := (mem_filter.mp hv).2.2
        omega
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_le_card (addSub O f d i))

lemma feeTotal (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) :
    (∑ i : Fin 5, fee O f d i) =
      6 * Fintype.card V * ∑ i : Fin 5, (bonuses O f d i).card := by
  unfold fee
  rw [sum_add_distrib, chargeAggregate, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun i _ => payExtras O f d i

lemma trialTotal (O : Finset V) (f : V → Fin 5) (d : Fin 5 → V → ℕ) :
    ∑ i : Fin 5, (trial O f d i).card =
      2 * Fintype.card V + ∑ i : Fin 5, (bonuses O f d i).card := by
  simp only [trial, card_union_of_disjoint (noOverlap O f d _), sum_add_distrib, countBase]

lemma cost (G : SimpleGraph V) (tri : G.CliqueFree 3) (O : Finset V) (f : V → Fin 5)
    (small : 40 * O.card ≤ Fintype.card V)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v))
    (bad : ¬ goal G) (i : Fin 5) :
    40 * (G.induce (trial O f (deg G O f) i : Set V)).edgeSet.ncard ≤
      fee O f (deg G O f) i := by
  exact trialBound G (start f i) (bonuses O f (deg G O f) i) O
    (charge (Fintype.card V) (deg G O f) i) (fun v => deg G O f (middle i (f v)) v)
    small (addSub _ _ _ _) (basePair G tri O f ok i (clsBound G tri O f small ok bad i))
    (bonusDegree G O f ok i)

end Trials

open Trials

-- We use @damred's chooseOfTrial (LTS Wiki, R6, lines 1125–1152).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/reductions/Erdos128.erdos_128.R6.lean#L1125-L1152 (via LTS Wiki)
/-- Five weighted trials give a sparse half whenever all edges touching a
core vertex respect pentagon labels and each core class has size ≤ 9n/40,
or the independent set estimate already supplies the sparse half. -/
theorem sparseFromLabels (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (O : Finset V) (f : V → Fin 5) (small : 40 * O.card ≤ Fintype.card V)
    (ok : ∀ u v : V, u ∉ O → G.Adj u v → near (f u) (f v)) : goal G := by
  by_contra bad
  let d := deg G O f
  let n := Fintype.card V
  let S := trial O f d
  let e (i : Fin 5) := (G.induce (S i : Set V)).edgeSet.ncard
  have point (i : Fin 5) : 40 * e i ≤ fee O f d i := cost G tri O f small ok bad i
  apply bad
  refine chooseOfTrial G tri S ?_ ?_
  · intro i _
    change 50 * e i ≤ n^2
    have he : 40 * e i ≤ O.card * (11*n) := (point i).trans (feeBound O f d i)
    have hs : 40 * O.card ≤ n := small
    nlinarith [Nat.mul_le_mul_right (11*n) hs]
  · let b (i : Fin 5) := (bonuses O f d i).card
    have total : 40 * (∑ i : Fin 5, e i) ≤ 6 * n * (∑ i : Fin 5, b i) := by
      rw [mul_sum]
      exact (sum_le_sum (fun i _ => point i)).trans_eq (feeTotal O f d)
    have size : ∑ i : Fin 5, (S i).card = 2 * n + ∑ i : Fin 5, b i :=
      trialTotal O f d
    have totalQ : (40:ℚ) * (∑ i : Fin 5, (e i : ℚ)) ≤
        6 * (n:ℚ) * (∑ i : Fin 5, (b i : ℚ)) := by exact_mod_cast total
    have sizeQ : (∑ i : Fin 5, ((S i).card : ℚ)) =
        2 * (n:ℚ) + ∑ i : Fin 5, (b i : ℚ) := by exact_mod_cast size
    change 100 * (∑ i : Fin 5, (e i : ℚ)) + 30 * (n:ℚ)^2 ≤
      15 * (n:ℚ) * (∑ i : Fin 5, ((S i).card : ℚ))
    rw [sizeQ]
    linarith

/-- Deleting at most n/40 vertices to leave any blow-up of a pentagon suffices. -/
theorem sparseAfterDeletion (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (C : V → Option (Fin 5)) (O : Finset V) (small : 40 * O.card ≤ Fintype.card V)
    (out : ∀ v, v ∈ O ↔ C v = none)
    (edge : ∀ u v i j, C u = some i → C v = some j → (G.Adj u v ↔ near i j)) :
    goal G := by
  obtain ⟨f, _, ok⟩ := extendCore G tri C O out edge
  exact sparseFromLabels G tri O f small ok

end SparseCore40

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R6.H1 := by
  rintro V inst G tri ⟨C, O, small, out, edge⟩ _
  exact SparseCore40.sparseAfterDeletion G tri C O small out edge
