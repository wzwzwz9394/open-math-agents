import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Source: OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
/-!
The pencil at 2 gives a restriction independent of the orientation of 14 and 15.
Without one of the four indicated triples, the lines joining 2 to 3, 6, 13, 14
would require four distinct third points in a three-element set.
The private incidence vocabulary and basic incidence lemmas below are
reproduced from the imported parent reduction (PR #268563).
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def layout (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1],[0,2],[1,2],[0,3],[1,3],[2,3],[0,4],[1,4],[2,5],[3,4,5],
     [0],[1],[2],[3],[4],[4],[5],[5],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private def B (M : Model) (p : Points) : Finset (Fin 37) :=
  univ.filter fun b => M (.inr (.inl b)) p = true

private def Valid (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, (B M (.inl p)).card + 2 * (A M (.inl p)).card = 9) ∧
  (∀ p : Fin 92, (B M (.inr p)).card + 2 * (A M (.inr p)).card = 4)

private abbrev L (M : Model) (c : Fin 68) : Points → Bool := M (.inr (.inr c))
private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr (.inl b))

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma triple_symm23 {M : Model} {p q r : Fin 19} (h : Triple M p q r) :
    Triple M p r q := by
  rcases h with ⟨b, hp, hq, hr⟩
  exact ⟨b, hp, hr, hq⟩

private lemma triple_unique {M : Model} (valid : Valid M) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h1 : Triple M p q r) (h2 : Triple M p q s) : r = s := by
  obtain ⟨b1, h1p, h1q, h1r⟩ := h1
  obtain ⟨b2, h2p, h2q, h2s⟩ := h2
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => pq (Sum.inl.inj eq))
  have hb : b1 = b2 :=
    Sum.inl.inj (Sum.inr.inj ((only (.inr (.inl b1)) ⟨h1p, h1q⟩).trans
      (only (.inr (.inl b2)) ⟨h2p, h2q⟩).symm))
  subst hb
  by_contra rs
  let S := univ.filter fun t : Fin 19 => T M b1 (.inl t) = true
  have hsub : ({p, q, r, s} : Finset (Fin 19)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have hcard : ({p, q, r, s} : Finset (Fin 19)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [rs]
    · simp [rq.symm, sq.symm]
    · simp [pq, rp.symm, sp.symm]
  have hle := card_le_card hsub
  have hS : S.card = 3 := valid.2.2.2.2.2.1 b1
  omega

private lemma triangle {D : Fin 19 → Finset (Fin 6)} (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := valid.2.2.2.2.2.1 b
    have sub : ∃ s ∈ S, s ≠ p ∧ s ≠ q := by
      by_contra! no
      have incl : S ⊆ {p, q} := by
        intro s hs
        by_cases sp : s = p
        · simp [sp]
        · simp [no s hs sp]
      have le := card_le_card incl
      simp [neq, size] at le
    obtain ⟨s, hs, sp, sq⟩ := sub
    have sh := (mem_filter.mp hs).2
    have sep (t : Fin 19) (ne : s ≠ t) (ht : T M b (.inl t) = true) :
        Disjoint (D s) (D t) := by
      apply disjoint_left.mpr
      intro d hds hdt
      obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl s) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp (fixed s ▸ hds), mem_A.mp (fixed t ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

private def Base (M : Model) : Prop :=
  Valid M ∧ (∀ p : Fin 19, A M (.inl p) = layout p) ∧
  Triple M 0 9 12 ∧ Triple M 1 9 11 ∧ Triple M 2 9 10

private def NoSmall (M : Model) : Prop :=
  ∀ b : Fin 37,
    (univ.filter fun p : Fin 9 => T M b (.inl ⟨p.val, by omega⟩) = true).card ≤ 2

private def Pattern2 (M : Model) : Prop :=
  (Triple M 8 0 14 ∧ Triple M 8 3 11 ∧ Triple M 8 4 15 ∧ Triple M 8 6 13 ∧ Triple M 8 7 10) ∨
  (Triple M 8 0 15 ∧ Triple M 8 3 11 ∧ Triple M 8 4 14 ∧ Triple M 8 6 13 ∧ Triple M 8 7 10)


private lemma pencil {M : Model} (base : Base M) (pat : Pattern2 M) :
    Triple M 2 3 14 ∨ Triple M 2 3 15 ∨ Triple M 2 13 14 ∨ Triple M 2 13 15 := by
  by_contra neg
  have h86 : Triple M 6 13 8 := by
    have h : Triple M 8 6 13 := pat.elim (fun p => p.2.2.2.1) (fun p => p.2.2.2.1)
    obtain ⟨b, a, c, d⟩ := h
    exact ⟨b, c, d, a⟩
  have no613 : ¬ Triple M 2 6 13 := by
    rintro ⟨b, a, c, d⟩
    have h : Triple M 6 13 2 := ⟨b, c, d, a⟩
    have bad : (2 : Fin 19) = 8 :=
      triple_unique base.1 (by decide) (by decide) (by decide) (by decide) (by decide) h h86
    exact (by decide : (2 : Fin 19) ≠ 8) bad
  have h210 : Triple M 2 10 9 := triple_symm23 base.2.2.2.2
  obtain ⟨a, ta, ha⟩ : ∃ r : Fin 19, Triple M 2 3 r ∧ (r = 16 ∨ r = 17 ∨ r = 18) := by
    obtain ⟨r, u, v, w, z, t⟩ := triangle M base.1 base.2.1 2 3 (by decide) (by decide)
    have options : ∀ r : Fin 19, r ≠ 2 → r ≠ 3 → Disjoint (layout r) (layout 2) →
        Disjoint (layout r) (layout 3) → r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
    rcases options r u v w z with rfl | rfl | hi
    · exact (neg (Or.inl t)).elim
    · exact (neg (Or.inr (Or.inl t))).elim
    · exact ⟨r, t, hi⟩
  obtain ⟨b, tb, hb⟩ : ∃ r : Fin 19, Triple M 2 6 r ∧ (r = 16 ∨ r = 17 ∨ r = 18) := by
    obtain ⟨r, u, v, w, z, t⟩ := triangle M base.1 base.2.1 2 6 (by decide) (by decide)
    have options : ∀ r : Fin 19, r ≠ 2 → r ≠ 6 → Disjoint (layout r) (layout 2) →
        Disjoint (layout r) (layout 6) → r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
    rcases options r u v w z with rfl | hi
    · exact (no613 t).elim
    · exact ⟨r, t, hi⟩
  obtain ⟨c, tc, hc⟩ : ∃ r : Fin 19, Triple M 2 13 r ∧ (r = 16 ∨ r = 17 ∨ r = 18) := by
    obtain ⟨r, u, v, w, z, t⟩ := triangle M base.1 base.2.1 2 13 (by decide) (by decide)
    have options : ∀ r : Fin 19, r ≠ 2 → r ≠ 13 → Disjoint (layout r) (layout 2) →
        Disjoint (layout r) (layout 13) → r = 6 ∨ r = 10 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by
      have table : ∀ t : Fin 19, t ≠ 2 → t ≠ 13 → Disjoint (layout t) (layout 2) →
          Disjoint (layout t) (layout 13) → t ∈ ({6, 10, 14, 15, 16, 17, 18} : Finset (Fin 19)) := by
        decide
      simpa only [mem_insert, mem_singleton] using table
    rcases options r u v w z with rfl | rfl | rfl | rfl | hi
    · exact (no613 (triple_symm23 t)).elim
    · have bad : (13 : Fin 19) = 9 :=
        triple_unique base.1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (triple_symm23 t) h210
      exact ((by decide : (13 : Fin 19) ≠ 9) bad).elim
    · exact (neg (Or.inr (Or.inr (Or.inl t)))).elim
    · exact (neg (Or.inr (Or.inr (Or.inr t)))).elim
    · exact ⟨r, t, hi⟩
  obtain ⟨d, td, hd⟩ : ∃ r : Fin 19, Triple M 2 14 r ∧ (r = 16 ∨ r = 17 ∨ r = 18) := by
    obtain ⟨r, u, v, w, z, t⟩ := triangle M base.1 base.2.1 2 14 (by decide) (by decide)
    have options : ∀ r : Fin 19, r ≠ 2 → r ≠ 14 → Disjoint (layout r) (layout 2) →
        Disjoint (layout r) (layout 14) → r = 3 ∨ r = 10 ∨ r = 13 ∨ r = 16 ∨ r = 17 ∨ r = 18 := by decide
    rcases options r u v w z with rfl | rfl | rfl | hi
    · exact (neg (Or.inl (triple_symm23 t))).elim
    · have bad : (14 : Fin 19) = 9 :=
        triple_unique base.1 (by decide) (by decide) (by decide) (by decide) (by decide)
          (triple_symm23 t) h210
      exact ((by decide : (14 : Fin 19) ≠ 9) bad).elim
    · exact (neg (Or.inr (Or.inr (Or.inl (triple_symm23 t))))).elim
    · exact ⟨r, t, hi⟩

  have distinct {i j x y : Fin 19} (hi : i ≠ 2) (hj : j ≠ 2) (hij : i ≠ j)
      (h2x : 2 ≠ x) (hix : i ≠ x) (hjx : j ≠ x)
      (t : Triple M 2 i x) (u : Triple M 2 j y) : x ≠ y := by
    intro eq
    subst y
    exact hij (triple_unique base.1 h2x hi hix hj hjx (triple_symm23 t) (triple_symm23 u))
  have hab : a ≠ b :=
    distinct (i := 3) (j := 6) (x := a) (y := b) (by decide) (by decide) (by decide)
      (by rcases ha with rfl | rfl | rfl <;> decide)
      (by rcases ha with rfl | rfl | rfl <;> decide)
      (by rcases ha with rfl | rfl | rfl <;> decide) ta tb
  have hac : a ≠ c :=
    distinct (i := 3) (j := 13) (x := a) (y := c) (by decide) (by decide) (by decide)
      (by rcases ha with rfl | rfl | rfl <;> decide)
      (by rcases ha with rfl | rfl | rfl <;> decide)
      (by rcases ha with rfl | rfl | rfl <;> decide) ta tc
  have had : a ≠ d :=
    distinct (i := 3) (j := 14) (x := a) (y := d) (by decide) (by decide) (by decide)
      (by rcases ha with rfl | rfl | rfl <;> decide)
      (by rcases ha with rfl | rfl | rfl <;> decide)
      (by rcases ha with rfl | rfl | rfl <;> decide) ta td
  have hbc : b ≠ c :=
    distinct (i := 6) (j := 13) (x := b) (y := c) (by decide) (by decide) (by decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide) tb tc
  have hbd : b ≠ d :=
    distinct (i := 6) (j := 14) (x := b) (y := d) (by decide) (by decide) (by decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide)
      (by rcases hb with rfl | rfl | rfl <;> decide) tb td
  have hcd : c ≠ d :=
    distinct (i := 13) (j := 14) (x := c) (y := d) (by decide) (by decide) (by decide)
      (by rcases hc with rfl | rfl | rfl <;> decide)
      (by rcases hc with rfl | rfl | rfl <;> decide)
      (by rcases hc with rfl | rfl | rfl <;> decide) tc td
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl <;>
    first | exact hab rfl | exact hac rfl | exact had rfl | exact hbc rfl | exact hbd rfl | exact hcd rfl

def H1 : Prop :=
  ∀ M : Model, Base M → NoSmall M → Pattern2 M →
    (Triple M 0 16 5 ∨ Triple M 0 16 13) → Triple M 2 3 14 → False

def H2 : Prop :=
  ∀ M : Model, Base M → NoSmall M → Pattern2 M →
    (Triple M 0 16 5 ∨ Triple M 0 16 13) → Triple M 2 3 15 → False

def H3 : Prop :=
  ∀ M : Model, Base M → NoSmall M → Pattern2 M →
    (Triple M 0 16 5 ∨ Triple M 0 16 13) → Triple M 2 13 14 → False

def H4 : Prop :=
  ∀ M : Model, Base M → NoSmall M → Pattern2 M →
    (Triple M 0 16 5 ∨ Triple M 0 16 13) → Triple M 2 13 15 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro one two three four M base small pat fixed
  rcases pencil (M := M) base pat with h | h | h | h
  · exact one M base small pat fixed h
  · exact two M base small pat fixed h
  · exact three M base small pat fixed h
  · exact four M base small pat fixed h

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
