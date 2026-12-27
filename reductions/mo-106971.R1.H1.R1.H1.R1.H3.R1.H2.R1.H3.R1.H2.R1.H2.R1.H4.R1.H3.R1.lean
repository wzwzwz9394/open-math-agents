import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1

noncomputable section

namespace CubeModel

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Chains
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.totalDiff
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.totalDeg
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerateChains
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.normalizedCycles
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.normalizedBoundaries
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.NormalizedH
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

private abbrev Cell := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell
private abbrev Chains := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Chains
private abbrev totalDiff := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.totalDiff
private abbrev totalDeg := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.totalDeg
private abbrev degenerateChains := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.degenerateChains
private abbrev normalizedCycles := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.normalizedCycles
private abbrev normalizedBoundaries := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.normalizedBoundaries
private abbrev NormalizedH := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.NormalizedH

end CubeModel

namespace TripleModel

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.TripleBar
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupWeight₃
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.tripleDiff
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.tripleDeg
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.tripleCycles
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.tripleBoundaries
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.TripleH
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

private abbrev TripleBar := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.TripleBar
private abbrev shuffle {A : Type} (weight : A → ℕ) (l r : List A) := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle weight l r
private abbrev groupDifferential₁ := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupDifferential₁
private abbrev groupWeight₃ := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.groupWeight₃
private abbrev tripleDiff := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.tripleDiff
private abbrev tripleDeg := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.tripleDeg
private abbrev tripleCycles := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.tripleCycles
private abbrev tripleBoundaries := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.tripleBoundaries
private abbrev TripleH := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.TripleH

private theorem shuffle_perm {A : Type} (l r : List A) (term : List A × ℤ)
    (hm : term ∈ shuffle (fun _ : A => 0) l r) :
    term.1.Perm (l ++ r) := by
  generalize hn : l.length + r.length = n
  induction n using Nat.strong_induction_on generalizing l r term with
  | h n ih =>
    cases l with
    | nil =>
      rw [shuffle, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle] at hm
      have ht := List.mem_singleton.mp hm
      simp [ht]
    | cons a as =>
      cases r with
      | nil =>
        rw [shuffle, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle] at hm
        have ht := List.mem_singleton.mp hm
        simp [ht]
      | cons b bs =>
        rw [shuffle, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle] at hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨⟨w, c⟩, hw, rfl⟩ := List.mem_map.mp hm
          exact (ih (as.length + (b :: bs).length) (by simp_all; omega) _ _ _ hw rfl).cons a
        · obtain ⟨⟨w, c⟩, hw, rfl⟩ := List.mem_map.mp hm
          exact ((ih ((a :: as).length + bs.length) (by simp_all; omega) _ _ _ hw rfl).cons b).trans
            List.perm_middle.symm

end TripleModel

private abbrev Word := List ℤ
private abbrev Row := List Word
private abbrev Grid := List Row

private def sign (n : ℕ) : ℤ := (-1) ^ n

private def rowLength (row : Row) : ℕ := (row.map List.length).sum

private def width (grid : Grid) : ℕ := grid.head!.length

private def degree (grid : Grid) : ℕ :=
  grid.length + width grid + (grid.map rowLength).sum

private def valid (grid : Grid) : Prop :=
  (∀ row ∈ grid, row.length = width grid ∧ (∃ w ∈ row, w ≠ []) ∧
    ∀ w ∈ row, ∀ a ∈ w, a ≠ 0) ∧
  ∀ j < width grid, ∃ row ∈ grid, row[j]! ≠ []

private abbrev wordStep := TripleModel.groupDifferential₁

private abbrev shuffle := TripleModel.shuffle (fun _ : ℤ => 0)

private def signedChoices {A : Type} : List (List (A × ℤ)) → List (List A × ℤ)
  | [] => [([], 1)]
  | choices :: tail => choices.flatMap fun (a, c) =>
    (signedChoices tail).map fun (l, d) => (a :: l, c * d)

private def rowStep : Row → List (Row × ℤ)
  | [] => []
  | w :: tail =>
    ((wordStep w).map fun (v, c) => (v :: tail, c)) ++
    ((rowStep tail).map fun (row, c) => (w :: row, sign w.length * c))

private def innerStep : Grid → List (Grid × ℤ)
  | [] => []
  | row :: tail =>
    ((rowStep row).map fun (next, c) => (next :: tail, c)) ++
    ((innerStep tail).map fun (grid, c) => (row :: grid, sign (rowLength row) * c))

private def middleStep (grid : Grid) : List (Grid × ℤ) :=
  (List.range (width grid - 1)).flatMap fun j =>
    (signedChoices (grid.map fun row =>
      (shuffle row[j]! row[j + 1]!).map fun (w, c) =>
        (row.take j ++ w :: row.drop (j + 2), c))).map fun (next, c) =>
      (next, sign (grid.length + j + 1) * c)

private def interchange : Row → Row → ℕ
  | _ :: tail, b :: bs => b.length * rowLength tail + interchange tail bs
  | _, _ => 0

private def outerStep (grid : Grid) : List (Grid × ℤ) :=
  (List.range (grid.length - 1)).flatMap fun i =>
    let a := grid[i]!
    let b := grid[i + 1]!
    (signedChoices (List.zipWith shuffle a b)).map fun (row, c) =>
      (grid.take i ++ row :: grid.drop (i + 2), sign (i + 1 + interchange a b) * c)

private def step (grid : Grid) : List (Grid × ℤ) :=
  ((innerStep grid).map fun (next, c) => (next, sign (grid.length + width grid) * c)) ++
    middleStep grid ++ outerStep grid

private abbrev Chains := Grid →₀ ℤ

private def differential : Chains →ₗ[ℤ] Chains :=
  Finsupp.linearCombination ℤ fun grid =>
    ((step grid).map fun (next, c) => Finsupp.single next c).sum

private def graded (k : ℕ) : Submodule ℤ Chains :=
  Finsupp.supported ℤ ℤ {grid | valid grid ∧ degree grid = k}

private def cycles (k : ℕ) : Submodule ℤ Chains :=
  LinearMap.ker differential ⊓ graded k

private def boundaries (k : ℕ) : Submodule ℤ ↥(cycles k) :=
  ((graded (k + 1)).map differential).comap (cycles k).subtype

private abbrev GridHomology (k : ℕ) := ↥(cycles k) ⧸ boundaries k

private def interleave {A : Type} : List (List A) → List (List A × ℤ)
  | [] => [([], 1)]
  | first :: rest => (interleave rest).flatMap fun (tail, c) =>
    (TripleModel.shuffle (fun _ : A => 0) first tail).map fun (output, d) =>
      (output, d * c)

private abbrev Event := ℕ × ℕ × ℤ

private theorem interleave_perm {A : Type} (streams : List (List A)) (term : List A × ℤ)
    (hm : term ∈ interleave streams) : term.1.Perm streams.flatten := by
  induction streams generalizing term with
  | nil =>
    have ht := List.mem_singleton.mp hm
    simp [ht]
  | cons head rest ih =>
    rw [interleave] at hm
    obtain ⟨⟨tail, c⟩, htail, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨w, d⟩, hs, rfl⟩ := List.mem_map.mp hm
    exact (TripleModel.shuffle_perm _ _ _ hs).trans ((ih (tail, c) htail).append_left head)

private def rowStreams (i j : ℕ) : Row → List (List Event)
  | [] => []
  | w :: row => (w.map fun a => (i, j, a)) :: rowStreams i (j + 1) row

private def gridStreams (i : ℕ) : Grid → List (List Event)
  | [] => []
  | row :: rest => rowStreams i 0 row ++ gridStreams (i + 1) rest

private theorem rowStreams_length (i j : ℕ) (row : Row) :
    (rowStreams i j row).flatten.length = rowLength row := by
  induction row generalizing j with
  | nil => rfl
  | cons w row ih => simp only [rowStreams, List.flatten_cons, List.length_append, List.length_map, rowLength, List.map_cons, List.sum_cons, ih]

private theorem gridStreams_length (i : ℕ) (grid : Grid) :
    (gridStreams i grid).flatten.length = (grid.map rowLength).sum := by
  induction grid generalizing i with
  | nil => rfl
  | cons row rest ih => simp only [gridStreams, List.flatten_append, List.length_append, rowStreams_length, ih,
      List.map_cons, List.sum_cons]


private def eventCell (p q : ℕ) (events : List Event) : CubeModel.Cell :=
  ⟨p, q, events.length, ⟨fun i j k =>
    ((events.take k.val).filterMap fun (row, col, a) =>
      if row < i.val ∧ col < j.val then some a else none).sum,
    fun j k => by simp,
    fun i k => by simp,
    fun i j => by simp⟩⟩

/-- Shuffle the inner events of the tensor factors. Each event has a nonzero
increment at precisely one matrix entry. The word boundary has the
opposite sign to the nerve boundary. -/
private def innerShuffle : Chains →ₗ[ℤ] CubeModel.Chains :=
  Finsupp.linearCombination ℤ fun grid =>
    let streams := gridStreams 0 grid
    ((interleave streams).map fun (events, c) =>
      Finsupp.single (eventCell grid.length (width grid) events)
        (sign events.length * c)).sum

private theorem innerShuffle_degree (k : ℕ) :
    (graded k).map innerShuffle ≤ CubeModel.totalDeg k := by
  rw [Submodule.map_le_iff_le_comap, graded, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨grid, hgrid, rfl⟩
  change innerShuffle (Finsupp.single grid 1) ∈ CubeModel.totalDeg k
  rw [innerShuffle, Finsupp.linearCombination_single, one_smul]
  apply (CubeModel.totalDeg k).list_sum_mem
  intro _ he
  obtain ⟨⟨events, c⟩, hm, rfl⟩ := List.mem_map.mp he
  apply Finsupp.single_mem_supported
  have hlen := (interleave_perm (gridStreams 0 grid) (events, c) hm).length_eq
  rw [gridStreams_length] at hlen
  change grid.length + width grid + events.length = k
  have hk : degree grid = k := hgrid.2
  simpa only [hlen, degree] using hk

private def middleExponent (p q i k : ℕ) : TripleModel.TripleBar → ℕ
  | [] => 0
  | row :: tail =>
    (p + i) * row.length +
      ((row.zipIdx k).map fun (word, j) => (p + q + i + j) * word.length).sum +
      middleExponent p q (i + 1) (k + row.length) tail

/-- Shuffle the middle events across rows. Suspend each word according to
its original position in the iterated bar. -/
private def middleShuffle : (TripleModel.TripleBar →₀ ℤ) →ₗ[ℤ] Chains :=
  Finsupp.linearCombination ℤ fun rows =>
    let p := rows.length
    let q := (rows.map List.length).sum
    let orientation := sign (p + middleExponent p q 0 0 rows)
    let streams := rows.zipIdx.map fun (row, i) => row.map fun word => (i, word)
    ((interleave streams).map fun (events, c) =>
      let grid : Grid := (List.range p).map fun i =>
        events.map fun (j, word) => if i = j then word else []
      Finsupp.single grid (orientation * c)).sum

section QuotientComparison

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

private def Compatible (f : A →ₗ[ℤ] B) (Z : Submodule ℤ A) (W : Submodule ℤ B)
    (D : Submodule ℤ Z) (E : Submodule ℤ W) : Prop :=
  ∀ x : Z, ∃ hx : f x.val ∈ W, x ∈ D → (⟨f x.val, hx⟩ : W) ∈ E

private def DetectsAndLifts (f : A →ₗ[ℤ] B) (Z : Submodule ℤ A) (W : Submodule ℤ B)
    (D : Submodule ℤ Z) (E : Submodule ℤ W) : Prop :=
  (∀ (x : Z) (hx : f x.val ∈ W), (⟨f x.val, hx⟩ : W) ∈ E → x ∈ D) ∧
  ∀ y : W, ∃ (x : Z) (hx : f x.val ∈ W), (⟨f x.val, hx⟩ : W) - y ∈ E

private theorem quotientEquiv {f : A →ₗ[ℤ] B} {Z : Submodule ℤ A} {W : Submodule ℤ B}
    {D : Submodule ℤ Z} {E : Submodule ℤ W} (compat : Compatible f Z W D E)
    (compare : DetectsAndLifts f Z W D E) : Nonempty ((Z ⧸ D) ≃+ (W ⧸ E)) := by
  have mapsCycles (x : Z) : f x.val ∈ W := by
    obtain ⟨hx, _⟩ := compat x
    exact hx
  let g := (f.comp Z.subtype).codRestrict W mapsCycles
  have mapsBoundaries : D ≤ E.comap g := by
    intro x hx
    obtain ⟨hg, h⟩ := compat x
    exact h hx
  let q := D.mapQ E g mapsBoundaries
  refine ⟨(LinearEquiv.ofBijective q ⟨?_, ?_⟩).toAddEquiv⟩
  · apply (injective_iff_map_eq_zero q).2
    intro z hz
    obtain ⟨x, rfl⟩ := D.mkQ_surjective z
    change E.mkQ (g x) = 0 at hz
    apply (Submodule.Quotient.mk_eq_zero D).mpr
    exact compare.1 x (mapsCycles x) ((Submodule.Quotient.mk_eq_zero E).mp hz)
  · intro z
    obtain ⟨y, rfl⟩ := E.mkQ_surjective z
    obtain ⟨x, _, h⟩ := compare.2 y
    refine ⟨D.mkQ x, ?_⟩
    change E.mkQ (g x) = E.mkQ y
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero E).mpr h

end QuotientComparison

private def InnerChainLaw : Prop := ∀ k : ℕ, 4 ≤ k →
  ∀ x ∈ graded k, CubeModel.totalDiff (innerShuffle x) - innerShuffle (differential x) ∈
    CubeModel.degenerateChains (k - 1)

private theorem innerCompatible (law : InnerChainLaw) {k : ℕ} (hk : 4 ≤ k) :
    Compatible innerShuffle (cycles k) (CubeModel.normalizedCycles k)
      (boundaries k) (CubeModel.normalizedBoundaries k) := by
  intro x
  have hz : differential x.val = 0 := LinearMap.mem_ker.mp x.property.1
  have hd := law k hk x.val x.property.2
  rw [hz, map_zero, sub_zero] at hd
  have hdeg := innerShuffle_degree k ⟨x.val, x.property.2, rfl⟩
  refine ⟨⟨hd, hdeg⟩, ?_⟩
  intro hx
  change x.val ∈ (graded (k + 1)).map differential at hx
  obtain ⟨y, hy, hyx⟩ := hx
  have hdeg' := innerShuffle_degree (k + 1) ⟨y, hy, rfl⟩
  have hdiff' := law (k + 1) (by omega) y hy
  rw [hyx, Nat.add_sub_cancel] at hdiff'
  change innerShuffle x.val ∈
    (CubeModel.totalDeg (k + 1)).map CubeModel.totalDiff ⊔ CubeModel.degenerateChains k
  refine Submodule.mem_sup.mpr ⟨_, ⟨innerShuffle y, hdeg', rfl⟩, _,
    (CubeModel.degenerateChains k).neg_mem hdiff', ?_⟩
  abel

private def MiddleChainLaw : Prop := ∀ k : ℕ, 4 ≤ k →
  ((TripleModel.tripleDeg k).map middleShuffle ≤ graded k) ∧
  ∀ x ∈ TripleModel.tripleDeg k,
    differential (middleShuffle x) = middleShuffle (TripleModel.tripleDiff x)

private theorem middleCompatible (law : MiddleChainLaw) {k : ℕ} (hk : 4 ≤ k) :
    Compatible middleShuffle (TripleModel.tripleCycles k) (cycles k)
      (TripleModel.tripleBoundaries k) (boundaries k) := by
  intro x
  have hdeg := (law k hk).1 ⟨x.val, x.property.2, rfl⟩
  refine ⟨⟨LinearMap.mem_ker.mpr ?_, hdeg⟩, ?_⟩
  · rw [(law k hk).2 x.val x.property.2, LinearMap.mem_ker.mp x.property.1, map_zero]
  · intro hx
    change x.val ∈ (TripleModel.tripleDeg (k + 1)).map TripleModel.tripleDiff at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hdeg' := (law (k + 1) (by omega)).1 ⟨y, hy, rfl⟩
    change middleShuffle x.val ∈ (graded (k + 1)).map differential
    exact ⟨middleShuffle y, hdeg', ((law (k + 1) (by omega)).2 y hy).trans
      (congrArg middleShuffle hyx)⟩

private def InnerGenerators : Prop := ∀ (grid : Grid), valid grid → 4 ≤ degree grid →
  let x : Chains := Finsupp.single grid 1
  CubeModel.totalDiff (innerShuffle x) - innerShuffle (differential x) ∈
    CubeModel.degenerateChains (degree grid - 1)

private theorem innerChainLaw (checked : InnerGenerators) : InnerChainLaw := by
  intro k hk x hx
  let defect := CubeModel.totalDiff.comp innerShuffle - innerShuffle.comp differential
  have hmap : (graded k).map defect ≤ CubeModel.degenerateChains (k - 1) := by
    rw [Submodule.map_le_iff_le_comap, graded, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨grid, hgrid, rfl⟩
    obtain ⟨hv, hd⟩ := hgrid
    have he := checked grid hv (by omega)
    dsimp only at he
    rw [hd] at he
    exact he
  exact hmap ⟨x, hx, rfl⟩

private def tripleWords (k : ℕ) : Set TripleModel.TripleBar :=
  {rows | TripleModel.groupWeight₃ rows = k ∧
    ∀ row ∈ rows, row ≠ [] ∧ ∀ word ∈ row, word ≠ [] ∧ ∀ a ∈ word, a ≠ 0}

private def MiddleGenerators : Prop := ∀ k : ℕ, 4 ≤ k → ∀ rows ∈ tripleWords k,
  let x : TripleModel.TripleBar →₀ ℤ := Finsupp.single rows 1
  middleShuffle x ∈ graded k ∧
    differential (middleShuffle x) = middleShuffle (TripleModel.tripleDiff x)

private theorem middleChainLaw (checked : MiddleGenerators) : MiddleChainLaw := by
  intro k hk
  have hdef : TripleModel.tripleDeg k = Finsupp.supported ℤ ℤ (tripleWords k) := rfl
  constructor
  · rw [hdef, Submodule.map_le_iff_le_comap, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨rows, hrows, rfl⟩
    exact (checked k hk rows hrows).1
  · intro x hx
    let defect := differential.comp middleShuffle - middleShuffle.comp TripleModel.tripleDiff
    have hker : TripleModel.tripleDeg k ≤ LinearMap.ker defect := by
      rw [hdef, Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨rows, hrows, rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (checked k hk rows hrows).2)
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker hx))

/-- The inner shuffle commutes with the boundary modulo degenerate cubes. -/
def H1 : Prop := InnerGenerators

/-- Filter by the sum of the row and column counts. At fixed row and
column counts, use the product comparison for the group nerves, then
restrict to the summands that hit every row and column. The row and
column erasures are commuting idempotents on the two inner complexes.
The product of their complements gives the relevant summand. -/
def H2 : Prop := ∀ k : ℕ, 4 ≤ k →
  DetectsAndLifts innerShuffle (cycles k) (CubeModel.normalizedCycles k)
    (boundaries k) (CubeModel.normalizedBoundaries k)

/-- The middle shuffle preserves degree and commutes with the boundary. -/
def H3 : Prop := MiddleGenerators

/-- Filter by the number of outer letters. For fixed outer length, the
middle shuffle compares the tensor product of the middle bars with the
middle bar of the tensor product. Filter that comparison by total
inner word length to apply the simplicial shuffle in each inner degree. -/
def H4 : Prop := ∀ k : ℕ, 4 ≤ k →
  DetectsAndLifts middleShuffle (TripleModel.tripleCycles k) (cycles k)
    (TripleModel.tripleBoundaries k) (boundaries k)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro h₁ h₂ h₃ h₄ n hn
  have hk : 4 ≤ n + 1 := by omega
  obtain ⟨e⟩ := quotientEquiv (innerCompatible (innerChainLaw h₁) hk) (h₂ (n + 1) hk)
  obtain ⟨f⟩ := quotientEquiv (middleCompatible (middleChainLaw h₃) hk) (h₄ (n + 1) hk)
  have result : Nonempty (CubeModel.NormalizedH (n + 1) ≃+ TripleModel.TripleH (n + 1)) :=
    ⟨e.symm.trans f.symm⟩
  with_unfolding_all exact result

end

end OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1
