import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1

/-! Fundamental cycle coordinates for the remaining short cycle cover case. -/

-- Credit: @bigdegenenergy

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical symmDiff

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1

variable {V : Type} [Fintype V] [DecidableEq V]

private def Eligible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
    let E := G.edgeFinset
    let ev := fun (S : Finset (Sym2 V)) => ∀ v, Even (S.filter (v ∈ ·)).card
    let K := Σ W : Set V, Σ H : SimpleGraph W, H →g G
    let m := fun (a : K) => a.2.1.edgeFinset.card
    let short := fun {n : ℕ} (S : Fin n → Finset (Sym2 V)) =>
      (∀ i, S i ⊆ E) ∧ (∀ e ∈ E, ∃ i, e ∈ S i) ∧ 5 * (∑ i, (S i).card) ≤ 7 * E.card
    G.Connected ∧ G.IsBridgeless ∧ (∀ v, G.degree v = 2 ∨ G.degree v = 3) ∧
    (¬ ∃ S : Fin 5 → Finset (Sym2 V), short S ∧ ∀ i, ev (S i)) ∧
    (¬ ∃ M : Fin 4 → Finset (Sym2 V), short M ∧
      (∀ i v, Even ((M i).filter (v ∈ ·)).card ↔ Even (G.degree v)) ∧
      (∀ e ∈ E, ∃ i, e ∉ M i)) ∧
    (¬ ∃ (S T : Finset (Sym2 V)) (c : Cycle G), S ⊆ E ∧ T ⊆ E ∧ ev S ∧ ev T ∧
      (∀ e ∈ E, e ∉ S ∪ T → e ∈ c.edges) ∧
      15 * c.length ≤ E.card + 20 * (E \ (S ∪ T)).card) ∧
    (¬ let P : Finset (Sym2 (Fin 10)) :=
      {s(0,1),s(1,2),s(2,3),s(3,4),s(0,4),s(0,5),s(1,6),s(2,7),s(3,8),s(4,9),
       s(5,7),s(7,9),s(6,9),s(6,8),s(5,8)}
      ∃ f : Sym2 V → Sym2 (Fin 10), (∀ e ∈ E, f e ∈ P) ∧
        (∀ v, G.degree v = 2 → ∀ a ∈ G.incidenceFinset v, ∀ b ∈ G.incidenceFinset v, f a = f b) ∧
        (∀ v, G.degree v = 3 → ∃ w : Fin 10, (G.incidenceFinset v).image f = P.filter (w ∈ ·))) ∧
    (¬ ∃ (L : List K) (P : Multiset (Cycle G)), L ≠ [] ∧
      (∀ a ∈ L, m a < E.card ∧ Function.Injective a.2.2 ∧ a.2.1.Connected ∧
        a.2.1.IsBridgeless ∧ ∀ w, a.2.1.degree w = 2 ∨ a.2.1.degree w = 3) ∧
      (∀ e ∈ E, (¬ ∃ a ∈ L, ∃ d ∈ a.2.1.edgeSet, Sym2.map a.2.2 d = e) →
        ∃ c ∈ P, e ∈ c.edges) ∧ 5 * totalLength P + 7 * (L.map m).sum ≤ 7 * E.card)

private def ShortCover {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
    5 * totalLength C ≤ 7 * G.edgeFinset.card

private def SingleImage {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : H →g G) (e : Sym2 V) : Prop :=
  ∃ d ∈ H.edgeSet, Sym2.map f d = e ∧
    ∀ d' ∈ H.edgeSet, Sym2.map f d' = e → d' = d

private def HasFold {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (f : H →g G) (P : Multiset (Cycle G)),
    H.edgeFinset.card < G.edgeFinset.card ∧ Eligible H ∧
    (∀ e ∈ G.edgeFinset, ¬ SingleImage f e → ∃ c ∈ P, e ∈ c.edges) ∧
    5 * totalLength P + 7 * H.edgeFinset.card ≤ 7 * G.edgeFinset.card

private def EvenAt (S : Finset (Sym2 V)) : Prop :=
  ∀ v, Even (S.filter (v ∈ ·)).card

private def Basis (E T : Finset (Sym2 V)) (B : Sym2 V → Finset (Sym2 V)) : Prop :=
  T ⊆ E ∧ T.card + 1 = Fintype.card V ∧
  (∀ S ⊆ T, EvenAt S → S = ∅) ∧
  (∀ d ∈ E \ T, B d ⊆ E ∧ EvenAt (B d) ∧ B d \ T = {d})

private theorem evenSymmDiff {A B : Finset (Sym2 V)} (hA : EvenAt A) (hB : EvenAt B) :
    EvenAt (A ∆ B) := by
  intro v
  let P : Sym2 V → Prop := (v ∈ ·)
  have hfilter :
      (A ∆ B).filter P = (A.filter P) ∆ (B.filter P) := by
    ext e
    simp only [mem_filter, mem_symmDiff]
    tauto
  change Even (((A ∆ B).filter P).card)
  rw [hfilter]
  let X := A.filter P
  let Y := B.filter P
  change Even ((X ∆ Y).card)
  have hX := card_sdiff_add_card_inter X Y
  have hY := card_sdiff_add_card_inter Y X
  rw [Finset.inter_comm Y X] at hY
  have hd : Disjoint (X \ Y) (Y \ X) :=
    disjoint_left.mpr fun e hXe hYe => (mem_sdiff.mp hXe).2 (mem_sdiff.mp hYe).1
  rw [Finset.symmDiff_def, card_union_of_disjoint hd]
  obtain ⟨a, ha⟩ : Even X.card := hA v
  obtain ⟨b, hb⟩ : Even Y.card := hB v
  exact ⟨a + b - (X ∩ Y).card, by omega⟩

private def expand (E : Finset (Sym2 V)) (B : Sym2 V → Finset (Sym2 V))
    (I : Finset (Sym2 V)) : Finset (Sym2 V) :=
  E.filter fun e => Odd (I.filter fun d => e ∈ B d).card

private def mask (B : Sym2 V → Finset (Sym2 V))
    (F : Finset (Finset (Sym2 V))) (e : Sym2 V) : Finset (Finset (Sym2 V)) :=
  F.filter fun I => Odd (I.filter fun d => e ∈ B d).card

private theorem expandInsert (E : Finset (Sym2 V)) (B : Sym2 V → Finset (Sym2 V))
    {I : Finset (Sym2 V)} {d : Sym2 V} (hd : d ∉ I) (hBd : B d ⊆ E) :
    expand E B (insert d I) = B d ∆ expand E B I := by
  ext e
  by_cases h : e ∈ B d
  · have he := hBd h
    have hd' : d ∉ I.filter (fun a => e ∈ B a) :=
      fun hm => hd (mem_filter.mp hm).1
    simp [expand, mem_symmDiff, filter_insert, h, he, card_insert_of_notMem hd',
      Nat.odd_add_one, Nat.not_odd_iff_even]
  · simp [expand, mem_symmDiff, filter_insert, h]

theorem expandEven (E T : Finset (Sym2 V)) (B : Sym2 V → Finset (Sym2 V))
    (hB : Basis E T B) (I : Finset (Sym2 V)) (hI : I ⊆ E \ T) :
    EvenAt (expand E B I) := by
  induction I using Finset.induction_on with
  | empty => simp [expand, EvenAt]
  | @insert d I hd ih =>
    have h := hB.2.2.2 d (hI (mem_insert_self _ _))
    rw [expandInsert E B hd h.1]
    exact evenSymmDiff h.2.1 (ih fun e he => hI (mem_insert_of_mem he))

theorem expandSum (E : Finset (Sym2 V)) (B : Sym2 V → Finset (Sym2 V))
    (F : Finset (Finset (Sym2 V))) :
    (∑ I ∈ F, (expand E B I).card) = ∑ e ∈ E, (mask B F e).card := by
  simp only [expand, mask, card_eq_sum_ones, sum_filter]
  exact sum_comm


/-- A certificate assigns parity coordinates to each layer. The edge mask lists the layers
that contain the edge. A singleton mask makes its layer indispensable. A two-layer mask
prevents merging its two layers by symmetric difference. -/
private def Certificate (E T : Finset (Sym2 V)) (B : Sym2 V → Finset (Sym2 V))
    (F : Finset (Finset (Sym2 V))) : Prop :=
  (∀ I ∈ F, I ⊆ E \ T) ∧
  (∀ e ∈ E, (mask B F e).Nonempty) ∧
  (∀ I ∈ F, ∃ e ∈ E, mask B F e = {I}) ∧
  (∀ I ∈ F, ∀ J ∈ F, I ≠ J → ∃ e ∈ E, mask B F e = {I, J}) ∧
  5 * (∑ e ∈ E, (mask B F e).card) ≤ 7 * E.card ∧
  5 * F.card.choose 2 ≤ 2 * E.card

/-- The edges outside a spanning tree index even sets with one prescribed edge outside the tree. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → ∃ T B, Basis G.edgeFinset T B

/-- The remaining search is for parity coordinates on the edges outside a spanning tree. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Eligible G → ¬ HasFold G →
    ∀ T B, Basis G.edgeFinset T B → ∃ F, 6 ≤ F.card ∧ Certificate G.edgeFinset T B F

/-- Even layers yield cycles with the same coverage and no increase in length. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : Type) (F : Finset α) (S : α → Finset (Sym2 V)),
    (∀ i ∈ F, S i ⊆ G.edgeFinset ∧ EvenAt (S i)) →
    (∀ e ∈ G.edgeFinset, ∃ i ∈ F, e ∈ S i) →
    5 * (∑ i ∈ F, (S i).card) ≤ 7 * G.edgeFinset.card → ShortCover G

section

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def ParityCover (F : Finset (Finset (Sym2 V))) : Prop :=
  (∀ S ∈ F, S ⊆ G.edgeFinset ∧ EvenAt S) ∧
  (∀ e ∈ G.edgeFinset, ∃ S ∈ F, e ∈ S) ∧
  5 * (∑ S ∈ F, S.card) ≤ 7 * G.edgeFinset.card

private def layers (F : Finset (Finset (Sym2 V))) (e : Sym2 V) : Finset (Finset (Sym2 V)) :=
  F.filter (e ∈ ·)

private theorem sumCardInsertLe {α : Type} [DecidableEq α]
    (F : Finset (Finset α)) (S : Finset α) :
    (∑ T ∈ insert S F, T.card) ≤ (∑ T ∈ F, T.card) + S.card := by
  by_cases h : S ∈ F
  · rw [insert_eq_of_mem h]
    omega
  · rw [sum_insert h, Nat.add_comm]

private theorem cardSymmDiffLe {α : Type} [DecidableEq α] (A B : Finset α) :
    (A ∆ B).card ≤ A.card + B.card := by
  rw [Finset.symmDiff_def, card_union_of_disjoint]
  · exact Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset)
  · exact disjoint_left.mpr fun e hA hB =>
      (mem_sdiff.mp hA).2 (mem_sdiff.mp hB).1

private def Normal (F : Finset (Finset (Sym2 V))) : Prop :=
  (∀ A ∈ F, ∃ e ∈ G.edgeFinset, layers F e = {A}) ∧
  (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ e ∈ G.edgeFinset, layers F e = {A, B})

private theorem normalize (h : ∃ F, ParityCover G F) :
    ∃ F, ParityCover G F ∧ Normal G F := by
  let P (n : ℕ) := ∃ F, ParityCover G F ∧ F.card = n
  have hp : ∃ n, P n := by
    obtain ⟨F, hF⟩ := h
    exact ⟨F.card, F, hF, rfl⟩
  obtain ⟨F, hF, hn⟩ := Nat.find_spec hp
  have minimal (K : Finset (Finset (Sym2 V))) (hK : ParityCover G K) :
      F.card ≤ K.card := hn.trans_le (Nat.find_min' hp ⟨K, hK, rfl⟩)
  obtain ⟨hsets, hcov, hbudget⟩ := hF
  refine ⟨F, ⟨hsets, hcov, hbudget⟩, ?_, ?_⟩
  · intro A hA
    by_contra hmissing
    have hK : ParityCover G (F.erase A) := by
      refine ⟨fun S hS => hsets S (mem_of_mem_erase hS), ?_, ?_⟩
      · intro e he
        by_contra hno
        obtain ⟨S, hS, hes⟩ := hcov e he
        have hsA : S = A := by
          by_contra hne
          exact hno ⟨S, mem_erase.mpr ⟨hne, hS⟩, hes⟩
        subst S
        apply hmissing
        refine ⟨e, he, ?_⟩
        ext T
        simp only [layers, mem_filter, mem_singleton]
        refine ⟨fun hT => ?_, fun hT => hT ▸ ⟨hA, hes⟩⟩
        by_contra hne
        exact hno ⟨T, mem_erase.mpr ⟨hne, hT.1⟩, hT.2⟩
      · have hsum := F.sum_erase_add Finset.card hA
        omega
    exact (card_erase_lt_of_mem hA).not_ge (minimal _ hK)
  · intro A hA B hB hAB
    by_contra hmissing
    let R := (F.erase A).erase B
    let K := insert (A ∆ B) R
    have hB' : B ∈ F.erase A := mem_erase.mpr ⟨hAB.symm, hB⟩
    have hR : R ⊆ F := (erase_subset _ _).trans (erase_subset _ _)
    have hKsets : ∀ S ∈ K, S ⊆ G.edgeFinset ∧ EvenAt S := by
      intro S hS
      rcases mem_insert.mp hS with rfl | hr
      · obtain ⟨ha, hae⟩ := hsets A hA
        obtain ⟨hb, hbe⟩ := hsets B hB
        refine ⟨fun e he => ?_, evenSymmDiff hae hbe⟩
        rcases mem_symmDiff.mp he with h | h
        · exact ha h.1
        · exact hb h.1
      · exact hsets S (hR hr)
    have hKcov : ∀ e ∈ G.edgeFinset, ∃ S ∈ K, e ∈ S := by
      intro e he
      by_cases hrest : ∃ S ∈ R, e ∈ S
      · obtain ⟨S, hS, hes⟩ := hrest
        exact ⟨S, mem_insert_of_mem hS, hes⟩
      have hab (S : Finset (Sym2 V)) (hS : S ∈ F) (hes : e ∈ S) :
          S = A ∨ S = B := by
        by_contra hn
        push Not at hn
        exact hrest ⟨S, mem_erase.mpr ⟨hn.2, mem_erase.mpr ⟨hn.1, hS⟩⟩, hes⟩
      have hsome : e ∈ A ∨ e ∈ B := by
        obtain ⟨S, hS, hes⟩ := hcov e he
        rcases hab S hS hes with rfl | rfl
        · exact Or.inl hes
        · exact Or.inr hes
      have hnotboth : ¬ (e ∈ A ∧ e ∈ B) := by
        rintro ⟨hea, heb⟩
        apply hmissing
        refine ⟨e, he, ?_⟩
        ext S
        simp only [layers, mem_filter, mem_insert, mem_singleton]
        refine ⟨fun hS => hab S hS.1 hS.2, ?_⟩
        rintro (rfl | rfl)
        · exact ⟨hA, hea⟩
        · exact ⟨hB, heb⟩
      exact ⟨A ∆ B, mem_insert_self _ _, mem_symmDiff.mpr (by tauto)⟩
    have hsum := sumCardInsertLe R (A ∆ B)
    have hdiff := cardSymmDiffLe A B
    have ha := F.sum_erase_add Finset.card hA
    have hb := (F.erase A).sum_erase_add Finset.card hB'
    have hKsum : (∑ S ∈ K, S.card) ≤ ∑ S ∈ F, S.card := by
      change (∑ S ∈ K, S.card) ≤ _ at hsum
      change (∑ S ∈ R, S.card) + _ = _ at hb
      omega
    have hK : ParityCover G K :=
      ⟨hKsets, hKcov, (Nat.mul_le_mul_left 5 hKsum).trans hbudget⟩
    have hcard := card_insert_le (A ∆ B) R
    change K.card ≤ R.card + 1 at hcard
    have ha' := card_erase_add_one hA
    have hb' := card_erase_add_one hB'
    change R.card + 1 = (F.erase A).card at hb'
    have hmin := minimal K hK
    omega

private theorem coordinatesComplete {E T : Finset (Sym2 V)}
    {B : Sym2 V → Finset (Sym2 V)} (hB : Basis E T B)
    {S : Finset (Sym2 V)} (hS : S ⊆ E) (hSe : EvenAt S) :
    expand E B (S \ T) = S := by
  have hc (e : Sym2 V) (he : e ∈ E) (hn : e ∉ T) :
      e ∈ expand E B (S \ T) ↔ e ∈ S := by
    have hf : (S \ T).filter (fun d => e ∈ B d) = (S \ T).filter (fun d => e = d) := by
      ext d
      simp only [mem_filter, and_congr_right_iff]
      intro hd
      have hsd := hB.2.2.2 d (mem_sdiff.mpr ⟨hS (mem_sdiff.mp hd).1, (mem_sdiff.mp hd).2⟩)
      have hde : e ∈ B d \ T ↔ e = d := by rw [hsd.2.2, mem_singleton]
      simpa [mem_sdiff, hn] using hde
    have hfilter : (S \ T).filter (fun d => e = d) =
        if e ∈ S then {e} else ∅ := by
      ext d
      by_cases hs : e ∈ S <;> simp [mem_sdiff, hs, eq_comm, and_assoc] <;> grind
    by_cases hs : e ∈ S <;> simp [expand, he, hf, hfilter, hs]
  have hx : expand E B (S \ T) ⊆ E := filter_subset _ _
  have hXe : EvenAt (expand E B (S \ T)) :=
    expandEven E T B hB _ (sdiff_subset_sdiff_left T hS)
  have hdiff : expand E B (S \ T) ∆ S ⊆ T := by
    intro e he
    by_contra hn
    rcases mem_symmDiff.mp he with he | he
    · exact he.2 ((hc _ (hx he.1) hn).mp he.1)
    · exact he.2 ((hc _ (hS he.1) hn).mpr he.1)
  have hempty := hB.2.2.1 _ hdiff (evenSymmDiff hXe hSe)
  exact symmDiff_eq_empty.mp hempty

private theorem pairBound {α β : Type} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (F : Finset β) (pattern : α → Finset β)
    (hne : ∀ e ∈ E, (pattern e).Nonempty)
    (hpairs : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ e ∈ E, pattern e = {A, B})
    (hlen : 5 * (∑ e ∈ E, (pattern e).card) ≤ 7 * E.card) :
    5 * F.card.choose 2 ≤ 2 * E.card := by
  let K := E.filter (fun e => 2 ≤ (pattern e).card)
  have hs : Set.SurjOn pattern (K : Set α) (F.powersetCard 2 : Set (Finset β)) := by
    intro S hS
    obtain ⟨hSF, hSc⟩ := mem_powersetCard.mp hS
    obtain ⟨A, B, hAB, rfl⟩ := card_eq_two.mp hSc
    obtain ⟨e, he, heq⟩ := hpairs A (hSF (by simp)) B (hSF (by simp)) hAB
    refine ⟨e, mem_filter.mpr ⟨he, ?_⟩, heq⟩
    rw [heq, card_insert_of_notMem (by simpa using hAB), card_singleton]
  have hbound := card_le_card_of_surjOn pattern hs
  rw [card_powersetCard] at hbound
  have hcount : E.card + K.card ≤ ∑ e ∈ E, (pattern e).card := by
    have hK : K.card = ∑ e ∈ E, if 2 ≤ (pattern e).card then 1 else 0 := by
      simp only [K, card_eq_sum_ones, sum_filter]
    rw [hK, card_eq_sum_ones (s := E), ← sum_add_distrib]
    apply sum_le_sum
    intro e he
    have hpos := card_pos.mpr (hne e he)
    split <;> omega
  omega
private theorem closedTrailEven {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (hw : w.IsTrail) : EvenAt w.edges.toFinset := by
  intro v
  have hcount := (hw.even_countP_edges_iff v).mpr (fun h => absurd rfl h)
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hw.edges_nodup.filter _),
    List.toFinset_filter] at hcount
  simpa using hcount

private theorem cycleFamily (C : Multiset (Cycle G)) :
    ∃ F : Finset (Finset (Sym2 V)),
      (∀ S ∈ F, S ⊆ G.edgeFinset ∧ EvenAt S) ∧
      (∀ c ∈ C, ∀ e ∈ c.edges, ∃ S ∈ F, e ∈ S) ∧
      (∑ S ∈ F, S.card) ≤ totalLength C := by
  induction C using Multiset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | cons c C ih =>
    obtain ⟨F, hF, hcov, hlen⟩ := ih
    let A := c.edges.toFinset
    have hA : A ⊆ G.edgeFinset := fun e he =>
      mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
    refine ⟨insert A F, ?_, ?_, ?_⟩
    · intro S hS
      rcases mem_insert.mp hS with rfl | hS
      · exact ⟨hA, closedTrailEven c.walk c.isCycle.isTrail⟩
      · exact hF S hS
    · intro x hx e he
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact ⟨A, mem_insert_self _ _, List.mem_toFinset.mpr he⟩
      · obtain ⟨S, hS, heS⟩ := hcov x hx e he
        exact ⟨S, mem_insert_of_mem hS, heS⟩
    · have hcard : A.card = c.length :=
        (List.toFinset_card_of_nodup c.isCycle.isTrail.edges_nodup).trans c.walk.length_edges
      simp only [totalLength, Multiset.map_cons, Multiset.sum_cons]
      exact (sumCardInsertLe F A).trans (by rw [hcard, Nat.add_comm]; exact Nat.add_le_add_left hlen _)

theorem certificateOfShortCover (T : Finset (Sym2 V)) (B : Sym2 V → Finset (Sym2 V))
    (hB : Basis G.edgeFinset T B) (C : Multiset (Cycle G))
    (hC : IsCycleCover G C) (hbudget : 5 * totalLength C ≤ 7 * G.edgeFinset.card) :
    ∃ F, Certificate G.edgeFinset T B F := by
  have hParity : ∃ F, ParityCover G F := by
    obtain ⟨F, hF, hcov, hlen⟩ := cycleFamily G C
    refine ⟨F, hF, ?_, (Nat.mul_le_mul_left 5 hlen).trans hbudget⟩
    intro e he
    obtain ⟨c, hc, hed⟩ := hC e he
    exact hcov c hc e hed
  obtain ⟨P, ⟨hP, hcov, hlen⟩, hsingle, hpairs⟩ := normalize G hParity
  let code (S : Finset (Sym2 V)) := S \ T
  let F := P.image code
  have expandCode (S) (hS : S ∈ P) : expand G.edgeFinset B (code S) = S :=
    coordinatesComplete hB (hP _ hS).1 (hP _ hS).2
  have codeInj : Set.InjOn code (P : Set (Finset (Sym2 V))) := by
    intro X hX Y hY h
    exact (expandCode X hX).symm.trans ((congrArg (expand G.edgeFinset B) h).trans (expandCode Y hY))
  have hF (I : Finset (Sym2 V)) (hI : I ∈ F) : I ⊆ G.edgeFinset \ T := by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hI
    exact sdiff_subset_sdiff_left T (hP S hS).1
  have hmask (e) (he : e ∈ G.edgeFinset) : mask B F e = (layers P e).image code := by
    ext I
    simp only [mask, F, mem_filter, mem_image, layers]
    constructor
    · rintro ⟨⟨S, hS, rfl⟩, hodd⟩
      have hm : e ∈ expand G.edgeFinset B (code S) := mem_filter.mpr ⟨he, hodd⟩
      exact ⟨S, ⟨hS, expandCode S hS ▸ hm⟩, rfl⟩
    · rintro ⟨S, ⟨hS, hes⟩, rfl⟩
      have hm : e ∈ expand G.edgeFinset B (code S) := (expandCode S hS).symm ▸ hes
      exact ⟨⟨S, hS, rfl⟩, (mem_filter.mp hm).2⟩
  have hne (e) (he : e ∈ G.edgeFinset) : (mask B F e).Nonempty := by
    obtain ⟨S, hS, hed⟩ := hcov e he
    rw [hmask e he]
    exact ⟨code S, mem_image_of_mem code (mem_filter.mpr ⟨hS, hed⟩)⟩
  have hsingle' (I) (hI : I ∈ F) : ∃ e ∈ G.edgeFinset, mask B F e = {I} := by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hI
    obtain ⟨e, he, h⟩ := hsingle S hS
    exact ⟨e, he, by simp [hmask e he, h]⟩
  have hpairs' (I) (hI : I ∈ F) (J) (hJ : J ∈ F) (hne : I ≠ J) :
      ∃ e ∈ G.edgeFinset, mask B F e = {I, J} := by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hI
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hJ
    obtain ⟨e, he, h⟩ := hpairs A hA D hD (fun h => hne (congrArg code h))
    exact ⟨e, he, by simp [hmask e he, h]⟩
  have hcost : 5 * (∑ e ∈ G.edgeFinset, (mask B F e).card) ≤ 7 * G.edgeFinset.card := by
    rw [← expandSum]
    have hsum :
        (∑ I ∈ F, (expand G.edgeFinset B I).card) = ∑ S ∈ P, S.card := by
      change (∑ I ∈ P.image code, (expand G.edgeFinset B I).card) = _
      rw [sum_image codeInj]
      exact sum_congr rfl fun S hS => congrArg Finset.card (expandCode S hS)
    simpa only [hsum] using hlen
  exact ⟨F, hF, hne, hsingle', hpairs', hcost, pairBound _ _ _ hne hpairs' hcost⟩
private theorem certificateWidth (G : SimpleGraph V) [DecidableRel G.Adj]
    (helig : Eligible G) {T : Finset (Sym2 V)} {B : Sym2 V → Finset (Sym2 V)}
    (hB : Basis G.edgeFinset T B) {F : Finset (Finset (Sym2 V))}
    (hF : Certificate G.edgeFinset T B F) : 6 ≤ F.card := by
  by_contra hn
  have hc : F.card ≤ 5 := by omega
  obtain ⟨j⟩ : Nonempty (F ↪ Fin 5) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  let M (i : Fin 5) : Finset (Sym2 V) :=
    if hi : ∃ I : F, j I = i then expand G.edgeFinset B hi.choose else ∅
  have hm (I : F) : M (j I) = expand G.edgeFinset B I := by
    let hi : ∃ J : F, j J = j I := ⟨I, rfl⟩
    have he : hi.choose = I := j.injective hi.choose_spec
    simp only [M, dif_pos hi, he]
  have hMempty (i : Fin 5) (hi : ¬ ∃ I : F, j I = i) : M i = ∅ := dif_neg hi
  have hsets (i : Fin 5) : M i ⊆ G.edgeFinset ∧ EvenAt (M i) := by
    by_cases hi : ∃ I : F, j I = i
    · rw [← hi.choose_spec, hm]
      exact ⟨filter_subset _ _, expandEven _ _ _ hB _ (hF.1 _ hi.choose.property)⟩
    · rw [hMempty i hi]
      simp [EvenAt]
  have hcov (e) (he : e ∈ G.edgeFinset) : ∃ i, e ∈ M i := by
    obtain ⟨I, hi⟩ := hF.2.1 e he
    obtain ⟨hIF, hi⟩ := mem_filter.mp hi
    refine ⟨j ⟨I, hIF⟩, ?_⟩
    rw [hm]
    exact mem_filter.mpr ⟨he, hi⟩
  have hsum : (∑ i : Fin 5, (M i).card) = ∑ I ∈ F, (expand G.edgeFinset B I).card := by
    let R : Finset (Fin 5) := Finset.univ.map j
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin 5)), i ∉ R → (M i).card = 0 := by
      intro i _ hi
      have hx : ¬ ∃ I : F, j I = i := by
        rintro ⟨I, rfl⟩
        exact hi (mem_map.mpr ⟨I, mem_univ _, rfl⟩)
      rw [hMempty i hx, card_empty]
    rw [← sum_subset (subset_univ R) hzero]
    change (∑ i ∈ Finset.univ.map j, (M i).card) = _
    rw [sum_map]
    simp only [hm]
    change (∑ I ∈ F.attach, (expand G.edgeFinset B (I : Finset (Sym2 V))).card) = _
    exact sum_attach F (fun I : Finset (Sym2 V) => (expand G.edgeFinset B I).card)
  apply helig.2.2.2.1
  refine ⟨M, ⟨fun i => (hsets i).1, hcov, ?_⟩, fun i => (hsets i).2⟩
  rw [hsum, expandSum]
  exact hF.2.2.2.2.1

/-- The preceding exclusion of five layers forces every certificate to use at least six. -/
theorem necessaryForEligible (helig : Eligible G)
    (T : Finset (Sym2 V)) (B : Sym2 V → Finset (Sym2 V))
    (hB : Basis G.edgeFinset T B) (hC : ShortCover G) :
    ∃ F, 6 ≤ F.card ∧ Certificate G.edgeFinset T B F := by
  obtain ⟨C, hcover, hlen⟩ := hC
  obtain ⟨F, hF⟩ := certificateOfShortCover G T B hB C hcover hlen
  exact ⟨F, certificateWidth G helig hB hF, hF⟩

end

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro htree hcoords hcover V _ _ G _ helig hfold
  have hE : Eligible G := helig
  have hF : ¬ HasFold G := hfold
  obtain ⟨T, B, hB⟩ := htree V G hE.1
  obtain ⟨F, _, hI, hmask, _, _, hcost, _⟩ := hcoords V G hE hF T B hB
  apply hcover V G (Finset (Sym2 V)) F (expand G.edgeFinset B)
  · intro I hIF
    exact ⟨filter_subset _ _, expandEven _ _ _ hB _ (hI I hIF)⟩
  · intro e he
    obtain ⟨I, hI⟩ := hmask e he
    obtain ⟨hIF, hi⟩ := mem_filter.mp hI
    exact ⟨I, hIF, mem_filter.mpr ⟨he, hi⟩⟩
  · rwa [expandSum]

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R2_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
