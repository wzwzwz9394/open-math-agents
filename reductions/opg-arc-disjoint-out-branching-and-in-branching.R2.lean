import OMAStatements.S_opg_arc_disjoint_out_branching_and_in_branching

/-!
# Reduction `opg-arc-disjoint-out-branching-and-in-branching.R2`

Reduces Thomassen's conjecture on arc-disjoint out- and in-branchings (`IsArcStrong D k`) by:
1. Proving monotonicity of `IsArcStrong` in `k` (`k₁ ≤ k₂ → IsArcStrong D k₂ → IsArcStrong D k₁`).
2. Discharging unconditionally all 1-vertex digraphs (`Fintype.card V = 1`) with `B₁ = B₂ = ∅`.
3. Proving unconditionally that every `k`-arc-strong simple digraph with `2 ≤ Fintype.card V`
   has `k + 1 ≤ Fintype.card V` (deleting all non-loop arcs leaving `a` disconnects `a` from any
   `b ≠ a`, forcing `k ≤ Fintype.card V - 1`).
4. Splitting the remaining `2 ≤ k`, `k + 1 ≤ Fintype.card V` problem into:
   - `H1`: the same-root case (`u = v`), and
   - `H2`: the distinct-root case (`u ≠ v`).
-/

namespace OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R2

open OMA.S_opg_arc_disjoint_out_branching_and_in_branching

private lemma isArcStrong_mono {V : Type} {D : Digraph V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : IsArcStrong D k₂) : IsArcStrong D k₁ :=
  fun X hX => h X (lt_of_lt_of_le hX hle)

private lemma reach_stay_eq {V : Type} {D : Digraph V} {a : V} {X : Set (V × V)}
    (hno : ∀ y, y ≠ a → D.Adj a y → (a, y) ∈ X) :
    ∀ {x y : V}, Relation.ReflTransGen (fun p q => D.Adj p q ∧ (p, q) ∉ X) x y →
      x = a → y = a := by
  intro x y hreach
  induction hreach with
  | refl => intro hx; exact hx
  | tail _ hstep ih =>
    intro hx
    have hmid : _ = a := ih hx
    subst hmid
    by_contra hne
    exact hstep.2 (hno _ hne hstep.1)

private lemma k_add_one_le_card_of_isArcStrong {V : Type} [Fintype V] {D : Digraph V} {k : ℕ}
    (hstrong : IsArcStrong D k) (hcard2 : 2 ≤ Fintype.card V) :
    k + 1 ≤ Fintype.card V := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨a⟩ := hne
  have hex : ∃ b : V, b ≠ a := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton V := ⟨fun x y => (hall x).trans (hall y).symm⟩
    have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨b, hba⟩ := hex
  let X : Finset (V × V) := (Finset.univ.erase a).image (fun y => (a, y))
  have hXcard : X.card = Fintype.card V - 1 := by
    rw [Finset.card_image_of_injective _ (fun y₁ y₂ h => (Prod.mk.inj h).2),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  by_contra hlt
  have hXlt : X.card < k := by omega
  have hreach := hstrong X hXlt a b
  have hno : ∀ y, y ≠ a → D.Adj a y → (a, y) ∈ (X : Set (V × V)) := by
    intro y hya _
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hya, Finset.mem_univ y⟩, rfl⟩)
  exact hba (reach_stay_eq hno hreach rfl)

private lemma branching_card_one {V : Type} [Fintype V] (D : Digraph V)
    (hcard1 : Fintype.card V ≤ 1) (u v : V) :
    ∃ B₁ B₂ : Set (V × V),
      IsOutBranching D u B₁ ∧ IsInBranching D v B₂ ∧ Disjoint B₁ B₂ := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1
  refine ⟨∅, ∅, ?_, ?_, Set.disjoint_empty ∅⟩
  · refine ⟨fun _ hp => False.elim hp, fun _ hp => hp,
      fun w hw => absurd (hsub.elim w u) hw,
      fun w => by rw [hsub.elim w u]⟩
  · refine ⟨fun _ hp => False.elim hp, fun _ hp => hp,
      fun w hw => absurd (hsub.elim w v) hw,
      fun w => by rw [hsub.elim w v]⟩

/-- Same-root case (`u = v`): every `k`-arc-strong digraph with `2 ≤ k` and `k + 1 ≤ |V|` has
arc-disjoint out-branching and in-branching rooted at the same vertex `u`. -/
def H1 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ (V : Type) [Fintype V] (D : Digraph V),
    k + 1 ≤ Fintype.card V → IsArcStrong D k →
    ∀ u : V, ∃ B₁ B₂ : Set (V × V),
      IsOutBranching D u B₁ ∧ IsInBranching D u B₂ ∧ Disjoint B₁ B₂

/-- Distinct-root case (`u ≠ v`): every `k`-arc-strong digraph with `2 ≤ k` and `k + 1 ≤ |V|` has
arc-disjoint out-branching rooted at `u` and in-branching rooted at `v`. -/
def H2 : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∀ (V : Type) [Fintype V] (D : Digraph V),
    k + 1 ≤ Fintype.card V → IsArcStrong D k →
    ∀ u v : V, u ≠ v → ∃ B₁ B₂ : Set (V × V),
      IsOutBranching D u B₁ ∧ IsInBranching D v B₂ ∧ Disjoint B₁ B₂

theorem main : H1 → H2 → type_of% @OMA.S_opg_arc_disjoint_out_branching_and_in_branching.main := by
  rintro ⟨k₁, hk₁, hsame⟩ ⟨k₂, hk₂, hdiff⟩
  refine ⟨max k₁ k₂, ?_⟩
  intro V _ D hstrong u v
  by_cases hcard1 : Fintype.card V ≤ 1
  · exact branching_card_one D hcard1 u v
  · have hcard2 : 2 ≤ Fintype.card V := by omega
    have hcard_k : max k₁ k₂ + 1 ≤ Fintype.card V :=
      k_add_one_le_card_of_isArcStrong hstrong hcard2
    by_cases huv : u = v
    · subst huv
      have hk1_le : k₁ ≤ max k₁ k₂ := le_max_left _ _
      exact hsame V D (by omega) (isArcStrong_mono hk1_le hstrong) u
    · have hk2_le : k₂ ≤ max k₁ k₂ := le_max_right _ _
      exact hdiff V D (by omega) (isArcStrong_mono hk2_le hstrong) u v huv

end OMA.R_opg_arc_disjoint_out_branching_and_in_branching_R2
