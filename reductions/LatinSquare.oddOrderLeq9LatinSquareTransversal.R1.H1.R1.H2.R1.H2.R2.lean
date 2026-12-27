import OMAReductions.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H2_R1
import Mathlib

/-
Split the three canonical second rows (`4+3+2`, `3+3+3`, `3+2+2+2`) while
eliminating every high-route prefix (`≥ 145` ordered extendable pairs, or any
unused cell with route degree `≥ 9`), every large-component face (any route
connected component of `≥ 10` unused cells), and every prefix whose route
graph connects two unused cells in the same column or with the same symbol.

Every valid 2-coloring of the 18 unused cells splits them into two 9-cell
monochromatic classes (one cell per column, one per symbol), which forces each
route connected component to have cardinality at most 9 and to be column- and
symbol-disjoint, each unused cell to have at most 8 route neighbors, and the
total number of ordered extendable pairs to be at most `18 * 8 = 144`.
-/

-- Credit: @Lieutenant-Colonel-Panik
namespace OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H2_R1_H2_R2

private theorem reach_same_color
    {P : {i : Fin 9 // i ≠ 7 ∧ i ≠ 8} → Fin 9 → Fin 9}
    {χ : (Fin 9 × Fin 9) → Bool}
    (hroute : ∀ e f, (∀ i, P i e.1 ≠ e.2) → (∀ i, P i f.1 ≠ f.2) →
      (∃ σ τ : Equiv.Perm (Fin 9), σ 7 = e.1 ∧ σ 8 = f.1 ∧ τ 7 = e.2 ∧ τ 8 = f.2 ∧
        ∀ i : {i : Fin 9 // i ≠ 7 ∧ i ≠ 8}, P i (σ i) = τ i) → χ e = χ f)
    {e f : Fin 9 × Fin 9}
    (h : Relation.ReflTransGen (fun x y : Fin 9 × Fin 9 =>
      (∀ i, P i x.1 ≠ x.2) ∧ (∀ i, P i y.1 ≠ y.2) ∧
      ((∃ σ τ : Equiv.Perm (Fin 9), σ 7 = x.1 ∧ σ 8 = y.1 ∧ τ 7 = x.2 ∧ τ 8 = y.2 ∧
          ∀ i : {i : Fin 9 // i ≠ 7 ∧ i ≠ 8}, P i (σ i) = τ i) ∨
       (∃ σ τ : Equiv.Perm (Fin 9), σ 7 = y.1 ∧ σ 8 = x.1 ∧ τ 7 = y.2 ∧ τ 8 = x.2 ∧
          ∀ i : {i : Fin 9 // i ≠ 7 ∧ i ≠ 8}, P i (σ i) = τ i))) e f) :
    χ e = χ f := by
  induction h with
  | refl => rfl
  | @tail a b _ edge ih =>
    rcases edge with ⟨ha, hb, hr | hr⟩
    · exact ih.trans (hroute a b ha hb hr)
    · exact ih.trans (hroute b a hb ha hr).symm

private theorem ncard_biUnion_le {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le (f a) (⋃ x ∈ s, f x)).trans (Nat.add_le_add_left ih _)

private theorem unused_ncard_le_18
    (P : {i : Fin 9 // i ≠ 7 ∧ i ≠ 8} → Fin 9 → Fin 9)
    (hColInj : ∀ j, Function.Injective (fun i => P i j)) :
    {e : Fin 9 × Fin 9 | ∀ i, P i e.1 ≠ e.2}.ncard ≤ 18 := by
  let R := {i : Fin 9 // i ≠ 7 ∧ i ≠ 8}
  have hRcard : Nat.card R = 7 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  have hcol : ∀ j : Fin 9, {s : Fin 9 | ∀ i : R, P i j ≠ s}.ncard = 2 := by
    intro j
    have heq : {s : Fin 9 | ∀ i : R, P i j ≠ s} = Set.univ \ Set.range (fun i : R => P i j) := by
      ext s
      simp [Set.mem_range]
    rw [heq, Set.ncard_diff (Set.subset_univ _), Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin, Set.ncard_range_of_injective (hColInj j), hRcard]
  have hsub : {e : Fin 9 × Fin 9 | ∀ i : R, P i e.1 ≠ e.2} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin 9)),
        (fun s => (j, s)) '' {s : Fin 9 | ∀ i : R, P i j ≠ s} := by
    intro ⟨j, s⟩ hu
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_univ j, s, hu, rfl⟩
  calc {e : Fin 9 × Fin 9 | ∀ i : R, P i e.1 ≠ e.2}.ncard
      ≤ (⋃ j ∈ (Finset.univ : Finset (Fin 9)),
          (fun s => (j, s)) '' {s : Fin 9 | ∀ i : R, P i j ≠ s}).ncard :=
        Set.ncard_le_ncard hsub
    _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin 9)),
          ((fun s => (j, s)) '' {s : Fin 9 | ∀ i : R, P i j ≠ s}).ncard :=
        ncard_biUnion_le _ _
    _ = ∑ j ∈ (Finset.univ : Finset (Fin 9)), {s : Fin 9 | ∀ i : R, P i j ≠ s}.ncard := by
        refine Finset.sum_congr rfl fun j _ =>
          Set.ncard_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    _ = 18 := by simp [hcol]

private theorem bounds_of_colouring
    (P : {i : Fin 9 // i ≠ 7 ∧ i ≠ 8} → Fin 9 → Fin 9)
    (hColInj : ∀ j, Function.Injective (fun i => P i j))
    (χ : (Fin 9 × Fin 9) → Bool)
    (hneg : ∀ e f, (∀ i, P i e.1 ≠ e.2) → (∀ i, P i f.1 ≠ f.2) →
      e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → χ e ≠ χ f)
    (hroute : ∀ e f, (∀ i, P i e.1 ≠ e.2) → (∀ i, P i f.1 ≠ f.2) →
      (∃ σ τ : Equiv.Perm (Fin 9), σ 7 = e.1 ∧ σ 8 = f.1 ∧ τ 7 = e.2 ∧ τ 8 = f.2 ∧
        ∀ i : {i : Fin 9 // i ≠ 7 ∧ i ≠ 8}, P i (σ i) = τ i) → χ e = χ f) :
    let unused (e : Fin 9 × Fin 9) := ∀ i, P i e.1 ≠ e.2
    let route (e f : Fin 9 × Fin 9) :=
      ∃ σ τ : Equiv.Perm (Fin 9),
        σ 7 = e.1 ∧ σ 8 = f.1 ∧ τ 7 = e.2 ∧ τ 8 = f.2 ∧
        ∀ i : {i : Fin 9 // i ≠ 7 ∧ i ≠ 8}, P i (σ i) = τ i
    let reach := Relation.ReflTransGen (fun x y => unused x ∧ unused y ∧ (route x y ∨ route y x))
    {p : (Fin 9 × Fin 9) × (Fin 9 × Fin 9) | unused p.1 ∧ unused p.2 ∧ route p.1 p.2}.ncard ≤ 144 ∧
    (∀ e, unused e → {f : Fin 9 × Fin 9 | unused f ∧ route e f}.ncard ≤ 8) ∧
    (∀ e, unused e → {f : Fin 9 × Fin 9 | unused f ∧ reach e f}.ncard ≤ 9) ∧
    (∀ e f, unused e → unused f → e ≠ f → reach e f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) := by
  intro unused route reach
  have hdisj : ∀ e f, unused e → unused f → e ≠ f → reach e f → e.1 ≠ f.1 ∧ e.2 ≠ f.2 := by
    intro e f he hf hne hr
    have hcol : χ e = χ f := reach_same_color hroute hr
    exact ⟨fun hc => hneg e f he hf hne (Or.inl hc) hcol,
           fun hs => hneg e f he hf hne (Or.inr hs) hcol⟩
  have hcomp : ∀ e, unused e → {f : Fin 9 × Fin 9 | unused f ∧ reach e f}.ncard ≤ 9 := by
    intro e _
    have hinj : Set.InjOn Prod.fst {f : Fin 9 × Fin 9 | unused f ∧ reach e f} := by
      intro f1 hf1 f2 hf2 hfst
      by_contra hne
      have hc : χ f1 = χ f2 :=
        (reach_same_color hroute hf1.2).symm.trans (reach_same_color hroute hf2.2)
      exact hneg f1 f2 hf1.1 hf2.1 hne (Or.inl hfst) hc
    calc {f : Fin 9 × Fin 9 | unused f ∧ reach e f}.ncard
        = (Prod.fst '' {f : Fin 9 × Fin 9 | unused f ∧ reach e f}).ncard :=
          (Set.ncard_image_of_injOn hinj).symm
      _ ≤ (Set.univ : Set (Fin 9)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = 9 := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hdeg : ∀ e, unused e → {f : Fin 9 × Fin 9 | unused f ∧ route e f}.ncard ≤ 8 := by
    intro e he
    have hnotmem : e ∉ {f : Fin 9 × Fin 9 | unused f ∧ route e f} := by
      rintro ⟨_, σ, _, h7, h8, _, _, _⟩
      have h78 : (7 : Fin 9) = 8 := σ.injective (h7.trans h8.symm)
      exact absurd h78 (by decide)
    have hsub : insert e {f : Fin 9 × Fin 9 | unused f ∧ route e f} ⊆
        {f : Fin 9 × Fin 9 | unused f ∧ reach e f} := by
      rintro f (rfl | ⟨hf, hrf⟩)
      · exact ⟨he, Relation.ReflTransGen.refl⟩
      · exact ⟨hf, Relation.ReflTransGen.single ⟨he, hf, Or.inl hrf⟩⟩
    have hle : {f : Fin 9 × Fin 9 | unused f ∧ route e f}.ncard + 1 ≤ 9 := by
      calc {f : Fin 9 × Fin 9 | unused f ∧ route e f}.ncard + 1
          = (insert e {f : Fin 9 × Fin 9 | unused f ∧ route e f}).ncard :=
            (Set.ncard_insert_of_notMem hnotmem).symm
        _ ≤ {f : Fin 9 × Fin 9 | unused f ∧ reach e f}.ncard := Set.ncard_le_ncard hsub
        _ ≤ 9 := hcomp e he
    omega
  have h144 : {p : (Fin 9 × Fin 9) × (Fin 9 × Fin 9) |
      unused p.1 ∧ unused p.2 ∧ route p.1 p.2}.ncard ≤ 144 := by
    let U : Set (Fin 9 × Fin 9) := {e | unused e}
    let Uf : Finset (Fin 9 × Fin 9) := (Set.toFinite U).toFinset
    have hsub : {p : (Fin 9 × Fin 9) × (Fin 9 × Fin 9) |
        unused p.1 ∧ unused p.2 ∧ route p.1 p.2} ⊆
        ⋃ e ∈ Uf, (fun f => (e, f)) '' {f : Fin 9 × Fin 9 | unused f ∧ route e f} := by
      intro ⟨e, f⟩ hp
      exact Set.mem_iUnion₂.mpr
        ⟨e, (Set.Finite.mem_toFinset _).mpr hp.1, f, ⟨hp.2.1, hp.2.2⟩, rfl⟩
    have hUf : Uf.card ≤ 18 := by
      rw [← Set.ncard_eq_toFinset_card U (Set.toFinite U)]
      exact unused_ncard_le_18 P hColInj
    calc {p : (Fin 9 × Fin 9) × (Fin 9 × Fin 9) |
            unused p.1 ∧ unused p.2 ∧ route p.1 p.2}.ncard
        ≤ (⋃ e ∈ Uf, (fun f => (e, f)) '' {f : Fin 9 × Fin 9 | unused f ∧ route e f}).ncard :=
          Set.ncard_le_ncard hsub
      _ ≤ ∑ e ∈ Uf, ((fun f => (e, f)) '' {f : Fin 9 × Fin 9 | unused f ∧ route e f}).ncard :=
          ncard_biUnion_le _ _
      _ = ∑ e ∈ Uf, {f : Fin 9 × Fin 9 | unused f ∧ route e f}.ncard := by
          refine Finset.sum_congr rfl fun e _ =>
            Set.ncard_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      _ ≤ ∑ _e ∈ Uf, 8 :=
          Finset.sum_le_sum fun e he => hdeg e ((Set.Finite.mem_toFinset _).mp he)
      _ = Uf.card * 8 := by simp
      _ ≤ 18 * 8 := Nat.mul_le_mul_right 8 hUf
      _ = 144 := by norm_num
  exact ⟨h144, hdeg, hcomp, hdisj⟩

/-- Fixed second row with cycle type `4+3+2`, restricted to sparse small-component prefixes (`≤ 144` ordered route pairs, degree `≤ 8`, route components of size `≤ 9` with no same-column/symbol conflict). -/
def H1 : Prop :=
  let R := {i : Fin 9 // i ≠ 7 ∧ i ≠ 8}
  let row : Fin 9 → Fin 9 := ![1, 2, 3, 0, 5, 6, 4, 8, 7]
  ∀ (P : R → Fin 9 → Fin 9),
    (∀ i, Function.Injective (P i)) → (∀ j, Function.Injective (fun i => P i j)) →
    (∀ j, P ⟨0, by decide⟩ j = j) → (∀ i, P i 0 = i.val) →
    (∀ j, P ⟨1, by decide⟩ j = row j) →
    let unused (e : Fin 9 × Fin 9) := ∀ i, P i e.1 ≠ e.2
    let route (e f : Fin 9 × Fin 9) :=
      ∃ σ τ : Equiv.Perm (Fin 9),
        σ 7 = e.1 ∧ σ 8 = f.1 ∧ τ 7 = e.2 ∧ τ 8 = f.2 ∧ ∀ i : R, P i (σ i) = τ i
    let reach := Relation.ReflTransGen (fun x y => unused x ∧ unused y ∧ (route x y ∨ route y x))
    {p : (Fin 9 × Fin 9) × (Fin 9 × Fin 9) | unused p.1 ∧ unused p.2 ∧ route p.1 p.2}.ncard ≤ 144 →
    (∀ e, unused e → {f : Fin 9 × Fin 9 | unused f ∧ route e f}.ncard ≤ 8) →
    (∀ e, unused e → {f : Fin 9 × Fin 9 | unused f ∧ reach e f}.ncard ≤ 9) →
    (∀ e f, unused e → unused f → e ≠ f → reach e f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) →
    ¬ ∃ χ : (Fin 9 × Fin 9) → Bool,
      (∀ e f, unused e → unused f → e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → χ e ≠ χ f) ∧
      (∀ e f, unused e → unused f → route e f → χ e = χ f)

/-- Fixed second row with cycle type `3+3+3`, restricted to sparse small-component prefixes (`≤ 144` ordered route pairs, degree `≤ 8`, route components of size `≤ 9` with no same-column/symbol conflict). -/
def H2 : Prop :=
  let R := {i : Fin 9 // i ≠ 7 ∧ i ≠ 8}
  let row : Fin 9 → Fin 9 := ![1, 2, 0, 4, 5, 3, 7, 8, 6]
  ∀ (P : R → Fin 9 → Fin 9),
    (∀ i, Function.Injective (P i)) → (∀ j, Function.Injective (fun i => P i j)) →
    (∀ j, P ⟨0, by decide⟩ j = j) → (∀ i, P i 0 = i.val) →
    (∀ j, P ⟨1, by decide⟩ j = row j) →
    let unused (e : Fin 9 × Fin 9) := ∀ i, P i e.1 ≠ e.2
    let route (e f : Fin 9 × Fin 9) :=
      ∃ σ τ : Equiv.Perm (Fin 9),
        σ 7 = e.1 ∧ σ 8 = f.1 ∧ τ 7 = e.2 ∧ τ 8 = f.2 ∧ ∀ i : R, P i (σ i) = τ i
    let reach := Relation.ReflTransGen (fun x y => unused x ∧ unused y ∧ (route x y ∨ route y x))
    {p : (Fin 9 × Fin 9) × (Fin 9 × Fin 9) | unused p.1 ∧ unused p.2 ∧ route p.1 p.2}.ncard ≤ 144 →
    (∀ e, unused e → {f : Fin 9 × Fin 9 | unused f ∧ route e f}.ncard ≤ 8) →
    (∀ e, unused e → {f : Fin 9 × Fin 9 | unused f ∧ reach e f}.ncard ≤ 9) →
    (∀ e f, unused e → unused f → e ≠ f → reach e f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) →
    ¬ ∃ χ : (Fin 9 × Fin 9) → Bool,
      (∀ e f, unused e → unused f → e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → χ e ≠ χ f) ∧
      (∀ e f, unused e → unused f → route e f → χ e = χ f)

/-- Fixed second row with cycle type `3+2+2+2`, restricted to sparse small-component prefixes (`≤ 144` ordered route pairs, degree `≤ 8`, route components of size `≤ 9` with no same-column/symbol conflict). -/
def H3 : Prop :=
  let R := {i : Fin 9 // i ≠ 7 ∧ i ≠ 8}
  let row : Fin 9 → Fin 9 := ![1, 2, 0, 4, 3, 6, 5, 8, 7]
  ∀ (P : R → Fin 9 → Fin 9),
    (∀ i, Function.Injective (P i)) → (∀ j, Function.Injective (fun i => P i j)) →
    (∀ j, P ⟨0, by decide⟩ j = j) → (∀ i, P i 0 = i.val) →
    (∀ j, P ⟨1, by decide⟩ j = row j) →
    let unused (e : Fin 9 × Fin 9) := ∀ i, P i e.1 ≠ e.2
    let route (e f : Fin 9 × Fin 9) :=
      ∃ σ τ : Equiv.Perm (Fin 9),
        σ 7 = e.1 ∧ σ 8 = f.1 ∧ τ 7 = e.2 ∧ τ 8 = f.2 ∧ ∀ i : R, P i (σ i) = τ i
    let reach := Relation.ReflTransGen (fun x y => unused x ∧ unused y ∧ (route x y ∨ route y x))
    {p : (Fin 9 × Fin 9) × (Fin 9 × Fin 9) | unused p.1 ∧ unused p.2 ∧ route p.1 p.2}.ncard ≤ 144 →
    (∀ e, unused e → {f : Fin 9 × Fin 9 | unused f ∧ route e f}.ncard ≤ 8) →
    (∀ e, unused e → {f : Fin 9 × Fin 9 | unused f ∧ reach e f}.ncard ≤ 9) →
    (∀ e f, unused e → unused f → e ≠ f → reach e f → e.1 ≠ f.1 ∧ e.2 ≠ f.2) →
    ¬ ∃ χ : (Fin 9 × Fin 9) → Bool,
      (∀ e f, unused e → unused f → e ≠ f → (e.1 = f.1 ∨ e.2 = f.2) → χ e ≠ χ f) ∧
      (∀ e f, unused e → unused f → route e f → χ e = χ f)

theorem main : H1 → H2 → H3 → OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 P u hRowInj hColInj hRow0 hCol0 hRow1
  dsimp only
  rintro ⟨χ, hneg, hroute⟩
  have ⟨h144, hdeg, hcomp, hdisj⟩ := bounds_of_colouring P hColInj χ hneg hroute
  fin_cases u
  · exact h1 P hRowInj hColInj hRow0 hCol0 hRow1 h144 hdeg hcomp hdisj ⟨χ, hneg, hroute⟩
  · exact h2 P hRowInj hColInj hRow0 hCol0 hRow1 h144 hdeg hcomp hdisj ⟨χ, hneg, hroute⟩
  · exact h3 P hRowInj hColInj hRow0 hCol0 hRow1 h144 hdeg hcomp hdisj ⟨χ, hneg, hroute⟩

end OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R1_H1_R1_H2_R1_H2_R2
