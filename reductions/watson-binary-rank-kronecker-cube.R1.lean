import OMAStatements.S_watson_binary_rank_kronecker_cube

/-!
# Watson's cube via a strict Hall condition on row supports

Start from any partition using fewer rectangles than rows. Take a smallest
set S of rows meeting fewer rectangles than its size. Exactly |S| - 1
rectangles meet S, and every nonempty subfamily of them occupies strictly
more rows in S than its size (H1). In particular all supports have size
at least two. This works for arbitrary rectangles, even if some are empty.

H2 asks for a column obstruction to such a family of row supports.
Each column of the cube has 27 ones, hence its restriction to S uses at
most 13 supports. There is no global choice of column sets to search for.
Conversely, independent exact covers of the columns glue into rectangles.
One rectangle per omitted row then gives a partition of size 124.
-/

namespace OMA.R_watson_binary_rank_kronecker_cube_R1

open Finset OMA.S_watson_binary_rank_kronecker_cube

/-- A minimal deficiency of the incidence graph gives strict expansion
on the rectangle side after restriction to the deficient rows. -/
def H1 : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (n : ℕ) (R : Fin n → Finset X),
    n < Fintype.card X →
    ∃ (S : Finset X) (J : Finset (Fin n)),
      (∀ i, i ∈ J ↔ (S ∩ R i).Nonempty) ∧
      J.card + 1 = S.card ∧
      ∀ K ⊆ J, K.Nonempty → K.card < (S ∩ K.biUnion R).card

/-- Any strictly expanding candidate family must fail the exact-cover
test on at least one of the 216 columns. -/
def H2 : Prop :=
  let T := Matrix.kronecker (Matrix.kronecker M M) M
  ∀ (S : Finset ((Fin 5 × Fin 5) × Fin 5)) (r : ℕ)
    (A : Fin r → Finset ((Fin 5 × Fin 5) × Fin 5)),
    r + 1 = S.card →
    (∀ i, A i ⊆ S ∧ ∃ c, ∀ x ∈ A i, T x c = 1) →
    (∀ I : Finset (Fin r), I.Nonempty → I.card < (I.biUnion A).card) →
    ∃ c, ¬ ∃ D : Finset (Fin r), D.card ≤ 13 ∧
      (D : Set (Fin r)).PairwiseDisjoint A ∧
      D.biUnion A = S.filter (fun x => T x c = 1)

/-- Singleton rows give a feasible size, including for matrices with
empty rows. In particular the infimum in the statement is attained. -/
lemma by_rows {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (T : Matrix X Y ℕ) :
    ∃ (R : Fin (Fintype.card X) → Finset X) (C : Fin (Fintype.card X) → Finset Y),
      PartitionsOnes T R C := by
  let e := Fintype.equivFin X
  refine ⟨fun i => {e.symm i}, fun i => univ.filter (fun y => T (e.symm i) y = 1), ?_, ?_⟩
  · intro i x hx y hy
    rw [mem_singleton.mp hx]
    exact (mem_filter.mp hy).2
  · intro x y h
    refine ⟨e x, by simp [h], ?_⟩
    intro i hi
    exact e.symm_apply_eq.mp (mem_singleton.mp hi.1).symm

/-- All six columns of M have three ones, so each column of its cube
has exactly 27 ones. -/
lemma column_size (c : (Fin 6 × Fin 6) × Fin 6) :
    (univ.filter (fun x => Matrix.kronecker (Matrix.kronecker M M) M x c = 1)).card = 27 := by
  let U := fun j : Fin 6 => univ.filter (fun i => M i j = 1)
  have size (j : Fin 6) : (U j).card = 3 := by
    fin_cases j <;> decide
  have h : univ.filter (fun x => Matrix.kronecker (Matrix.kronecker M M) M x c = 1) =
      ((U c.1.1) ×ˢ (U c.1.2)) ×ˢ (U c.2) := by
    ext x
    simp [U]
  rw [h, card_product, card_product, size, size, size]

/-- Restrict to the rows from H1 and reindex just the touching rectangles.
A rectangle with an empty column set contributes no rows. -/
lemma extract {X Y : Type} [Fintype X] [DecidableEq X] (h1 : H1)
    (T : Matrix X Y ℕ) (size : ∀ c, (univ.filter (fun x => T x c = 1)).card ≤ 27)
    {n : ℕ} (R : Fin n → Finset X) (C : Fin n → Finset Y)
    (p : PartitionsOnes T R C) (hlt : n < Fintype.card X) :
    ∃ (S : Finset X) (r : ℕ) (A : Fin r → Finset X),
      r + 1 = S.card ∧
      (∀ i, A i ⊆ S ∧ ∃ c, ∀ x ∈ A i, T x c = 1) ∧
      (∀ I : Finset (Fin r), I.Nonempty → I.card < (I.biUnion A).card) ∧
      ∀ c, ∃ D : Finset (Fin r), D.card ≤ 13 ∧
        (D : Set (Fin r)).PairwiseDisjoint A ∧
        D.biUnion A = S.filter (fun x => T x c = 1) := by
  classical
  let B := fun i => if (C i).Nonempty then R i else ∅
  obtain ⟨S, J, memJ, hcard, hall⟩ := h1 X n B hlt
  let e := J.equivFin.symm
  let f := fun i => (e i).val
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  let A := fun i => S ∩ B (f i)
  have active (i) : (C (f i)).Nonempty := by
    by_contra hn
    have := (memJ (f i)).mp (e i).property
    simp [B, hn] at this
  have memA (x i) : x ∈ A i ↔ x ∈ S ∧ x ∈ R (f i) := by
    simp only [A, B, if_pos (active i), mem_inter]
  have strict (I : Finset (Fin J.card)) (hi : I.Nonempty) :
      I.card < (I.biUnion A).card := by
    have sub : I.image f ⊆ J := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      exact (e i).property
    have h := hall (I.image f) sub (hi.image f)
    rw [card_image_of_injective I inj] at h
    refine lt_of_lt_of_le h (card_le_card ?_)
    intro x hx
    obtain ⟨hs, hu⟩ := mem_inter.mp hx
    obtain ⟨j, hj, hjx⟩ := mem_biUnion.mp hu
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hj
    exact mem_biUnion.mpr ⟨i, hi', mem_inter.mpr ⟨hs, hjx⟩⟩
  refine ⟨S, J.card, A, hcard, ?_, strict, ?_⟩
  · intro i
    obtain ⟨c, hc⟩ := active i
    exact ⟨fun x hx => ((memA x i).mp hx).1, c,
      fun x hx => p.1 (f i) x ((memA x i).mp hx).2 c hc⟩
  intro c
  let D := univ.filter (fun i => c ∈ C (f i))
  have memD (i) : i ∈ D ↔ c ∈ C (f i) := by simp [D]
  have dis : (D : Set (Fin J.card)).PairwiseDisjoint A := by
    intro i hi j hj hne
    refine disjoint_left.mpr ?_
    intro x hxi hxj
    have hri := ((memA x i).mp hxi).2
    have hrj := ((memA x j).mp hxj).2
    have hci := (memD i).mp hi
    have hcj := (memD j).mp hj
    have hx := p.1 (f i) x hri c hci
    exact hne (inj ((p.2 x c hx).unique ⟨hri, hci⟩ ⟨hrj, hcj⟩))
  have cover : D.biUnion A = S.filter (fun x => T x c = 1) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hs, hr⟩ := (memA x i).mp hxi
      exact mem_filter.mpr ⟨hs, p.1 (f i) x hr c ((memD i).mp hi)⟩
    · intro hx
      obtain ⟨hs, hx'⟩ := mem_filter.mp hx
      obtain ⟨j, ⟨hr, hc⟩, _⟩ := p.2 x c hx'
      have hj : j ∈ J := by
        apply (memJ j).mpr
        exact ⟨x, mem_inter.mpr ⟨hs, by simpa [B, show (C j).Nonempty from ⟨c, hc⟩] using hr⟩⟩
      obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
      have hf : f i = j := congrArg Subtype.val hi
      refine mem_biUnion.mpr ⟨i, (memD i).mpr ?_, (memA x i).mpr ⟨hs, ?_⟩⟩
      · rwa [hf]
      · rwa [hf]
  refine ⟨D, ?_, dis, cover⟩
  have bound : 2 * D.card ≤ (D.biUnion A).card := by
    rw [card_biUnion dis, Nat.mul_comm]
    calc
      _ = ∑ _i ∈ D, 2 := by simp
      _ ≤ _ := sum_le_sum fun i _ => by
        have h := strict {i} (singleton_nonempty i)
        simpa using (Nat.succ_le_of_lt h)
  have cap : (D.biUnion A).card ≤ 27 := by
    rw [cover]
    exact le_trans (card_le_card (filter_subset_filter _ (subset_univ S))) (size c)
  omega

/-- Glue one exact cover per column. The supports have shared indices,
so columns can be chosen independently. Outside S use singleton rows. -/
lemma glue {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (T : Matrix X Y ℕ) (S : Finset X) {r : ℕ} (A : Fin r → Finset X)
    (hs : r + 1 = S.card)
    (D : Y → Finset (Fin r))
    (dis : ∀ c, (D c : Set (Fin r)).PairwiseDisjoint A)
    (cover : ∀ c, (D c).biUnion A = S.filter (fun x => T x c = 1)) :
    binaryRank T < Fintype.card X := by
  classical
  let Z := Fin r ⊕ ↥(Sᶜ : Finset X)
  let R : Z → Finset X := Sum.elim A (fun x => {x.val})
  let C : Z → Finset Y := Sum.elim
    (fun i => univ.filter (fun c => i ∈ D c))
    (fun x => univ.filter (fun c => T x.val c = 1))
  have in_cover (c : Y) (i : Fin r) (x : X) (hi : i ∈ D c) (hx : x ∈ A i) :
      x ∈ S ∧ T x c = 1 := by
    exact mem_filter.mp ((cover c) ▸ (show x ∈ (D c).biUnion A from
      mem_biUnion.mpr ⟨i, hi, hx⟩))
  have ones (j : Z) (x : X) (hx : x ∈ R j) (c : Y) (hc : c ∈ C j) : T x c = 1 := by
    cases j with
    | inl i => exact (in_cover c i x (mem_filter.mp hc).2 hx).2
    | inr y =>
      have he : x = y.val := mem_singleton.mp hx
      rw [he]
      exact (mem_filter.mp hc).2
  have unique (x : X) (c : Y) (hx : T x c = 1) : ∃! j : Z, x ∈ R j ∧ c ∈ C j := by
    by_cases h : x ∈ S
    · have hcov : x ∈ (D c).biUnion A := by rw [cover]; exact mem_filter.mpr ⟨h, hx⟩
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hcov
      refine ⟨Sum.inl i, ⟨hxi, mem_filter.mpr ⟨mem_univ _, hi⟩⟩, ?_⟩
      rintro (j | y) ⟨hr, hc⟩
      · have hj : j ∈ D c := (mem_filter.mp hc).2
        by_cases he : j = i
        · exact congrArg Sum.inl he
        · exact (disjoint_left.mp (dis c hj hi he) hr hxi).elim
      · have he : x = y.val := mem_singleton.mp hr
        exact (mem_compl.mp y.property (he ▸ h)).elim
    · let y : ↥(Sᶜ : Finset X) := ⟨x, mem_compl.mpr h⟩
      refine ⟨Sum.inr y, ⟨mem_singleton_self _, mem_filter.mpr ⟨mem_univ _, hx⟩⟩, ?_⟩
      rintro (i | z) ⟨hr, hc⟩
      · exact (h (in_cover c i x (mem_filter.mp hc).2 hr).1).elim
      · have he : x = z.val := mem_singleton.mp hr
        exact congrArg Sum.inr (show z = y from Subtype.ext he.symm)
  let e := Fintype.equivFin Z
  have feasible : PartitionsOnes T (fun i => R (e.symm i)) (fun i => C (e.symm i)) := by
    refine ⟨fun i => ones (e.symm i), ?_⟩
    intro x c hx
    obtain ⟨j, hj, hj'⟩ := unique x c hx
    exact ⟨e j, by simpa using hj, fun i hi => e.symm_apply_eq.mp (hj' _ hi)⟩
  have le : binaryRank T ≤ Fintype.card Z :=
    Nat.sInf_le (s := {n : ℕ | ∃ (R : Fin n → Finset X) (C : Fin n → Finset Y),
      PartitionsOnes T R C}) ⟨_, _, feasible⟩
  refine lt_of_le_of_lt le ?_
  unfold Z
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_compl]
  have := S.card_le_univ
  omega

/-- The column obstruction is necessary as well as sufficient. -/
lemma necessary (h : binaryRank (Matrix.kronecker (Matrix.kronecker M M) M) = 125) :
    H2 := by
  classical
  intro S r A hs _ _
  by_contra! hfail
  choose D _ dis cover using hfail
  have hlt := glue (Matrix.kronecker (Matrix.kronecker M M) M) S A hs D dis cover
  rw [h] at hlt
  exact (by simp : ¬125 < Fintype.card ((Fin 5 × Fin 5) × Fin 5)) hlt

/-- A sub-125 partition attaining the minimum would contradict H2. -/
theorem main : H1 → H2 → type_of% @OMA.S_watson_binary_rank_kronecker_cube.main := by
  intro h1 h2
  let T := Matrix.kronecker (Matrix.kronecker M M) M
  let sizes := {n : ℕ | ∃ (R : Fin n → Finset ((Fin 5 × Fin 5) × Fin 5))
    (C : Fin n → Finset ((Fin 6 × Fin 6) × Fin 6)), PartitionsOnes T R C}
  have feasible : 125 ∈ sizes := by
    have hc : Fintype.card ((Fin 5 × Fin 5) × Fin 5) = 125 := by simp
    rw [← hc]
    exact by_rows T
  change sInf sizes = 125
  refine le_antisymm (Nat.sInf_le feasible) ?_
  by_contra! hlt
  obtain ⟨R, C, hp⟩ := Nat.sInf_mem (s := sizes) ⟨125, feasible⟩
  have hn : sInf sizes < Fintype.card ((Fin 5 × Fin 5) × Fin 5) := by
    simpa using hlt
  obtain ⟨S, r, A, hs, adm, strict, covers⟩ :=
    extract h1 T (fun c => (column_size c).le) R C hp hn
  obtain ⟨c, hc⟩ := h2 S r A hs adm strict
  exact hc (covers c)

end OMA.R_watson_binary_rank_kronecker_cube_R1
