import OMAReductions.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1

open SimpleGraph

private theorem sameTail {V : Type} {G : SimpleGraph V} [Finite G.Dart]
    {rotation : Equiv.Perm G.Dart} (hrotation : ∀ d, (rotation d).fst = d.fst)
    {d e : G.Dart} (h : rotation.SameCycle d e) : d.fst = e.fst := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have tailPow (k : ℕ) : ((rotation ^ k) d).fst = d.fst := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hrotation, ih]
  rw [← hn, tailPow]

/-- The excluded minors give a genus-zero rotation system.
The cycle count includes fixed points. The component count uses only darts. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    ¬ OMA.S_arxiv_1809_05975.HasCompleteMinor G 5 →
    (¬ ∃ (A B : Fin 3 → Set V),
      (∀ i, (A i).Nonempty ∧ (G.induce (A i)).Connected) ∧
      (∀ j, (B j).Nonempty ∧ (G.induce (B j)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, Disjoint (A i) (B j)) ∧
      (∀ i j, ∃ u ∈ A i, ∃ v ∈ B j, G.Adj u v)) →
    ∃ rotation : Equiv.Perm G.Dart,
      (∀ d, (rotation d).fst = d.fst) ∧
      (∀ d e : G.Dart, d.fst = e.fst → rotation.SameCycle d e) ∧
      (let reversal : Equiv.Perm G.Dart := Function.Involutive.toPerm _ Dart.symm_involutive
       let cycles (p : Equiv.Perm G.Dart) := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p))
       let components : Setoid G.Dart :=
         ⟨Relation.EqvGen (fun d e => e = rotation d ∨ e = reversal d),
           Relation.EqvGen.is_equivalence _⟩
       Nat.card G.Dart + 2 * Nat.card (Quotient components) =
         cycles rotation + cycles reversal + cycles (rotation * reversal))

/-- The hypermap form of the Four Color Theorem, with the rotation cycles colored as faces.
Use reversal as the edge permutation, rotation as the face permutation, and the inverse
of rotation composed with reversal as the node permutation.
Reference: FourColor.four_color_hypermap in
https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4. -/
def H2 : Prop :=
  ∀ (D : Type) [Finite D] (rotation reversal : Equiv.Perm D),
    Function.Involutive reversal →
    (∀ d, ¬ rotation.SameCycle d (reversal d)) →
    (let cycles (p : Equiv.Perm D) := Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p))
     let components : Setoid D :=
       ⟨Relation.EqvGen (fun d e => e = rotation d ∨ e = reversal d),
         Relation.EqvGen.is_equivalence _⟩
     Nat.card D + 2 * Nat.card (Quotient components) =
       cycles rotation + cycles reversal + cycles (rotation * reversal)) →
    ∃ label : D → Fin 4,
      (∀ d, label (rotation d) = label d) ∧
      (∀ d, label d ≠ label (reversal d))

/-- A dart coloring gives a vertex coloring if all darts at each tail lie in one rotation cycle. -/
def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Finite G.Dart] (rotation : Equiv.Perm G.Dart),
    (∀ d e : G.Dart, d.fst = e.fst → rotation.SameCycle d e) →
    ∀ label : G.Dart → Fin 4,
      (∀ d, label (rotation d) = label d) →
      (∀ d, label d ≠ label d.symm) → G.Colorable 4

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro planar mapColor descend V _ G _ maximal _ _ _ _ count _ _ _
  obtain ⟨rotation, preservesTail, cyclicAtTail, euler⟩ :=
    planar V G maximal.prop.1 maximal.prop.2
  let reversal : Equiv.Perm G.Dart := Function.Involutive.toPerm _ Dart.symm_involutive
  have involutive : Function.Involutive reversal := Dart.symm_involutive
  have separate (d : G.Dart) : ¬ rotation.SameCycle d (reversal d) :=
    fun h => d.fst_ne_snd (sameTail preservesTail h)
  obtain ⟨label, invariant, different⟩ :=
    mapColor G.Dart rotation reversal involutive separate euler
  obtain ⟨color⟩ := descend V G rotation cyclicAtTail label invariant different
  have nonempty : (Finset.univ.filter (fun x => G.degree x = 5)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := nonempty
  let exterior := Coloring.mk (G := G.induce {u | u ≠ v})
    (fun u => color u.val) (fun h => color.valid h)
  refine ⟨v, exterior, (Finset.mem_filter.mp hv).2, Or.inl ⟨color v, ?_⟩⟩
  intro u adjacent
  exact (color.valid adjacent).symm

end OMA.R_arxiv_1809_05975_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
