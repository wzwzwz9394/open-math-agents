import FormalConjectures.GreensOpenProblems.«36»

/-!
# Green 36 by alteration of a family with sparse conflicts

Work with m labels at the group and set sizes required for n labels.
Record a conflict (i,j,k) when a diagonal sumset at i meets a mixed
one at j,k with j different from k. A triple counts once regardless
of the number of additive representations in the intersection.
Conflicts using only two labels have a higher sampling cost.

H1 is a finite averaging lemma independent of additive combinatorics.
Retain each label independently with probability 1/d. A conflict
in P survives with probability 1/d² and a remaining conflict with
probability 1/d³. The inequality says that the expected number of
retained labels minus surviving conflicts is at least n.

H2 is the relaxed construction. For example, m = 2nd allows
d |P| + |E minus P| up to n d³. The deduction below deletes only
first coordinates of surviving conflicts. It allows overlaps
between distinct diagonal sumsets, as required for Green's version.
-/

namespace OMA.R_Green36_green_36_R3

open Filter
open scoped Classical Pointwise

def H1 : Prop :=
  ∀ m n d : ℕ, 2 ≤ d → ∀ E : Finset (Fin m × Fin m × Fin m),
    (∀ t ∈ E, t.2.1 ≠ t.2.2) →
    let P := E.filter (fun t => t.1 = t.2.1 ∨ t.1 = t.2.2)
    n*d^3 + P.card*d + (E \ P).card ≤ m*d^2 →
    ∃ S : Finset (Fin m),
      n + (E.filter (fun t => t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S)).card ≤ S.card

def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
    ∃ (m d : ℕ) (H : Type) (_ : AddCommGroup H) (_ : Finite H)
      (A B : Fin m → Finset H) (E : Finset (Fin m × Fin m × Fin m)),
      2 ≤ d ∧ (n : ℝ) ^ (2 - ε) ≤ Nat.card H ∧ Nat.card H ≤ (n : ℝ) ^ (2 + ε) ∧
      (∀ i, (n : ℝ) ^ (2 - ε) ≤ (A i).card * (B i).card) ∧
      (∀ i, (A i + B i).card = (A i).card * (B i).card) ∧
      (∀ i j k, j ≠ k → ¬ Disjoint (A i + B i) (A j + B k) → (i,j,k) ∈ E) ∧
      (∀ t ∈ E, t.2.1 ≠ t.2.2) ∧
      let P := E.filter (fun t => t.1 = t.2.1 ∨ t.1 = t.2.2)
      n*d^3 + P.card*d + (E \ P).card ≤ m*d^2

theorem main : H1 → H2 → type_of% @Green36.green_36 := by
  intro sample build ε hε
  apply (build ε hε).mono
  intro n hn
  obtain ⟨m, d, H, grp, finH, A, B, E, hd, lo, hi, size, diag, covers, mixed, cost⟩ := hn
  obtain ⟨S, enough⟩ := sample m n d hd E mixed cost
  let F := E.filter (fun t => t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S)
  let T := S \ F.image Prod.fst
  change n + F.card ≤ S.card at enough
  have loss : (F.image Prod.fst).card ≤ F.card := Finset.card_image_le
  have keep : S.card ≤ T.card + (F.image Prod.fst).card :=
    Finset.card_le_card_sdiff_add_card
  have count : n ≤ T.card := by omega
  let e : Fin n ↪ ↥T := (Fin.castLEEmb count).trans T.equivFin.symm.toEmbedding
  let f := fun i : Fin n => (e i).val
  have ok (i : Fin n) : f i ∈ S ∧ f i ∉ F.image Prod.fst :=
    Finset.mem_sdiff.mp (e i).property
  refine ⟨H, grp, finH, A ∘ f, B ∘ f, lo, hi, fun i => size (f i),
    fun i => diag (f i), ?_⟩
  intro i j k hjk
  have ne : f j ≠ f k := fun h => hjk (e.injective (Subtype.ext h))
  by_contra hit
  have bad : (f i, f j, f k) ∈ F :=
    Finset.mem_filter.mpr ⟨covers _ _ _ ne hit, (ok i).1, (ok j).1, (ok k).1⟩
  exact (ok i).2 (Finset.mem_image.mpr ⟨_, bad, rfl⟩)

end OMA.R_Green36_green_36_R3
