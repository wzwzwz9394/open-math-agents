import OMAStatements.S_campbell_hex_seven_shortest_winning_path

namespace OMA.S_campbell_hex_seven_shortest_winning_path

/-- The 16 pairwise-disjoint pairs on 7×7 Hex that hit every length-7 Blue crossing. -/
def hex7Pairs : List (Cell × Cell) :=
  [ ((0, 3), (1, 3)),
    ((0, 4), (2, 3)),
    ((0, 5), (1, 4)),
    ((0, 6), (3, 6)),
    ((1, 5), (2, 5)),
    ((1, 6), (3, 5)),
    ((2, 1), (5, 0)),
    ((2, 2), (4, 1)),
    ((2, 4), (3, 3)),
    ((3, 1), (5, 1)),
    ((3, 2), (4, 2)),
    ((3, 4), (5, 3)),
    ((4, 0), (6, 0)),
    ((4, 3), (6, 1)),
    ((4, 4), (5, 4)),
    ((5, 2), (6, 2)) ]

private lemma pair_ne_bool : hex7Pairs.all (fun p => p.1 != p.2) = true := by
  decide

private lemma pair_ne : ∀ p ∈ hex7Pairs, p.1 ≠ p.2 := by
  intro p hp
  have h := List.all_eq_true.mp pair_ne_bool p hp
  simpa [bne_iff_ne] using h

private lemma pair_disjoint_bool :
    hex7Pairs.all (fun p =>
      hex7Pairs.all (fun q =>
        !(p.1 == q.1 || p.1 == q.2 || p.2 == q.1 || p.2 == q.2) || (p == q))) = true := by
  decide

private lemma pair_disjoint {p q : Cell × Cell} (hp : p ∈ hex7Pairs) (hq : q ∈ hex7Pairs)
    (h : p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2) : p = q := by
  have h1 := List.all_eq_true.mp pair_disjoint_bool p hp
  have h2 := List.all_eq_true.mp h1 q hq
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, beq_iff_eq] at h2
  rcases h2 with hne | heq
  · rcases h with h' | h' | h' | h'
    · exact absurd h' hne.1.1.1
    · exact absurd h' hne.1.1.2
    · exact absurd h' hne.1.2
    · exact absurd h' hne.2
  · exact heq

/-- In any length-≤-7 chain step, the row increases by at most 1. -/
private lemma adj_row_step {a b : Cell} (h : adj a b) :
    (b.1.val : Int) - (a.1.val : Int) ≤ 1 := by
  unfold adj at h
  omega

/-- If a step increases the row by exactly 1, the column stays the same or drops by 1. -/
private lemma adj_col_step_of_row_inc {a b : Cell} (h : adj a b)
    (hr : b.1.val = a.1.val + 1) :
    b.2.val = a.2.val ∨ b.2.val + 1 = a.2.val := by
  unfold adj at h
  omega

/-- Bound on row increase along any `IsChain adj` list. -/
private lemma chain_row_bound : ∀ (p : List Cell) (hp : p ≠ []),
    p.IsChain adj →
    (p.getLast hp).1.val ≤ (p.head hp).1.val + (p.length - 1)
  | [], hp, _ => absurd rfl hp
  | [_], _, _ => by simp
  | a :: b :: rest, _, hc => by
    have hab : adj a b := hc.rel
    have hrest : (b :: rest).IsChain adj := hc.tail
    have h1 := adj_row_step hab
    have h2 := chain_row_bound (b :: rest) (by simp) hrest
    simp only [List.head_cons, List.getLast_cons_cons, List.length_cons] at h2 ⊢
    omega

/-- If a chain achieves maximum row increase `p.length - 1`, every step increases row by 1
    and changes column by 0 or -1. -/
private lemma chain_tight_steps : ∀ (p : List Cell) (hp : p ≠ []),
    p.IsChain adj →
    (p.getLast hp).1.val = (p.head hp).1.val + (p.length - 1) →
    p.IsChain (fun a b => b.1.val = a.1.val + 1 ∧ (b.2.val = a.2.val ∨ b.2.val + 1 = a.2.val))
  | [], hp, _, _ => absurd rfl hp
  | [_], _, _, _ => by simp
  | a :: b :: rest, _, hc, htight => by
    have hab : adj a b := hc.rel
    have hrest : (b :: rest).IsChain adj := hc.tail
    have h1 := adj_row_step hab
    have h2 := chain_row_bound (b :: rest) (by simp) hrest
    simp only [List.head_cons, List.getLast_cons_cons, List.length_cons] at h2 htight
    have hrow : b.1.val = a.1.val + 1 := by omega
    have hcol : b.2.val = a.2.val ∨ b.2.val + 1 = a.2.val := adj_col_step_of_row_inc hab hrow
    have htight_rest :
        ((b :: rest).getLast (by simp)).1.val =
          ((b :: rest).head (by simp)).1.val + ((b :: rest).length - 1) := by
      simp only [List.head_cons, List.length_cons]
      omega
    exact List.IsChain.cons_cons ⟨hrow, hcol⟩ (chain_tight_steps (b :: rest) (by simp) hrest htight_rest)

/-- Boolean checker verifying that every monotone path from `(r, c)` to row 6 (with prefix `acc`)
    contains both endpoints of at least one pair in `hex7Pairs`. -/
private def hitAnyPair (s : List Cell) : Bool :=
  hex7Pairs.any fun p => s.contains p.1 && s.contains p.2

private def checkFrom : Nat → Fin 7 → Fin 7 → List Cell → Bool
  | 0, _, _, acc => hitAnyPair acc
  | k + 1, r, c, acc =>
      let nr : Fin 7 := ⟨min (r.val + 1) 6, by omega⟩
      let same := checkFrom k nr c (⟨nr, c⟩ :: acc)
      if h : 0 < c.val then
        let nc : Fin 7 := ⟨c.val - 1, by omega⟩
        same && checkFrom k nr nc (⟨nr, nc⟩ :: acc)
      else
        same

private lemma all_monotone_paths_hit :
    (List.finRange 7).all (fun c0 => checkFrom 6 0 c0 [(0, c0)]) = true := by
  decide

private lemma checkFrom_sound :
    ∀ (k : Nat) (r c : Fin 7) (acc tail : List Cell),
      r.val + k = 6 →
      checkFrom k r c acc = true →
      tail.length = k →
      ((r, c) :: tail).IsChain
        (fun a b => b.1.val = a.1.val + 1 ∧ (b.2.val = a.2.val ∨ b.2.val + 1 = a.2.val)) →
      ∃ p ∈ hex7Pairs, p.1 ∈ tail ++ acc ∧ p.2 ∈ tail ++ acc
  | 0, _, _, _, tail, _, hchk, hlen, _ => by
    have htail : tail = [] := List.eq_nil_of_length_eq_zero hlen
    subst htail
    simp only [checkFrom, hitAnyPair, List.any_eq_true, Bool.and_eq_true,
      List.contains_iff_mem] at hchk
    exact hchk
  | k + 1, r, c, acc, tail, hrk, hchk, hlen, hchain => by
    cases tail with
    | nil => simp at hlen
    | cons nxt rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hstep : nxt.1.val = r.val + 1 ∧ (nxt.2.val = c.val ∨ nxt.2.val + 1 = c.val) :=
        hchain.rel
      have htail_chain := hchain.tail
      let nr : Fin 7 := ⟨min (r.val + 1) 6, by omega⟩
      have hnr_val : nr.val = r.val + 1 := by
        show min (r.val + 1) 6 = r.val + 1
        omega
      have hnr_eq : nr = nxt.1 := Fin.ext (by omega)
      have hrk' : nxt.1.val + k = 6 := by omega
      simp only [checkFrom] at hchk
      rcases hstep.2 with hcol_eq | hcol_dec
      · have hc_eq : c = nxt.2 := Fin.ext hcol_eq.symm
        have hchk_same : checkFrom k nr c ((nr, c) :: acc) = true := by
          split at hchk
          · exact (Bool.and_eq_true _ _ |>.mp hchk).1
          · exact hchk
        rw [hnr_eq, hc_eq, Prod.mk.eta] at hchk_same
        rcases checkFrom_sound k nxt.1 nxt.2 (nxt :: acc) rest hrk' hchk_same hlen htail_chain with
          ⟨p, hp, h1, h2⟩
        refine ⟨p, hp, ?_, ?_⟩
        · simp only [List.mem_append, List.mem_cons] at h1 ⊢; tauto
        · simp only [List.mem_append, List.mem_cons] at h2 ⊢; tauto
      · have hpos : 0 < c.val := by omega
        let nc : Fin 7 := ⟨c.val - 1, by omega⟩
        have hnc_eq : nc = nxt.2 := Fin.ext (by show c.val - 1 = nxt.2.val; omega)
        have hchk_left : checkFrom k nr nc ((nr, nc) :: acc) = true := by
          rw [dif_pos hpos] at hchk
          exact (Bool.and_eq_true _ _ |>.mp hchk).2
        rw [hnr_eq, hnc_eq, Prod.mk.eta] at hchk_left
        rcases checkFrom_sound k nxt.1 nxt.2 (nxt :: acc) rest hrk' hchk_left hlen htail_chain with
          ⟨p, hp, h1, h2⟩
        refine ⟨p, hp, ?_, ?_⟩
        · simp only [List.mem_append, List.mem_cons] at h1 ⊢; tauto
        · simp only [List.mem_append, List.mem_cons] at h2 ⊢; tauto

/-- Every Blue crossing of length at most 7 contains both endpoints of some pair in `hex7Pairs`. -/
private lemma crossing7_hits_pair {p : List Cell} (hcross : IsCrossing p) (hlen : p.length ≤ 7) :
    ∃ pair ∈ hex7Pairs, pair.1 ∈ p ∧ pair.2 ∈ p := by
  rcases hcross with ⟨_, hchain, hne, hhead, hlast⟩
  have hbound := chain_row_bound p hne hchain
  have hlen_eq : p.length = 7 := by
    rw [hhead, hlast] at hbound
    simp at hbound
    omega
  have htight : (p.getLast hne).1.val = (p.head hne).1.val + (p.length - 1) := by
    rw [hhead, hlast, hlen_eq]; simp
  have hmono := chain_tight_steps p hne hchain htight
  cases p with
  | nil => exact absurd rfl hne
  | cons hd tail =>
    simp only [List.head_cons] at hhead
    have hhd_eq : hd = (0, hd.2) := Prod.ext hhead rfl
    have htail_len : tail.length = 6 := by simp at hlen_eq; omega
    have hall := List.all_eq_true.mp all_monotone_paths_hit hd.2 (List.mem_finRange hd.2)
    have hmono' : ((0, hd.2) :: tail).IsChain
        (fun a b => b.1.val = a.1.val + 1 ∧ (b.2.val = a.2.val ∨ b.2.val + 1 = a.2.val)) := by
      rwa [← hhd_eq]
    rcases checkFrom_sound 6 0 hd.2 [(0, hd.2)] tail (by simp) hall htail_len hmono' with
      ⟨pair, hpair, h1, h2⟩
    refine ⟨pair, hpair, ?_, ?_⟩
    · rw [hhd_eq]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1 ⊢; tauto
    · rw [hhd_eq]; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h2 ⊢; tauto

/-- Pairing invariant maintained after every Red move (and at the start/end of the game). -/
private def PairInv (blue red : Finset Cell) : Prop :=
  Disjoint blue red ∧
  ∀ p ∈ hex7Pairs, (p.1 ∈ blue → p.2 ∈ red) ∧ (p.2 ∈ blue → p.1 ∈ red)

private lemma pairInv_no_crossing {blue red : Finset Cell} (hinv : PairInv blue red) :
    ¬ HasBlueCrossingAtMost blue 7 := by
  rintro ⟨q, hcross, hlen, hsub⟩
  rcases crossing7_hits_pair hcross hlen with ⟨p, hp, h1, h2⟩
  have hb1 : p.1 ∈ blue := hsub p.1 h1
  have hb2 : p.2 ∈ blue := hsub p.2 h2
  have hr2 : p.2 ∈ red := (hinv.2 p hp).1 hb1
  exact Finset.disjoint_left.mp hinv.1 hb2 hr2

private lemma disj_insert_both {blue red : Finset Cell} (hdisj : Disjoint blue red)
    {c d : Cell} (hdb : d ∉ insert c blue) (hcr : c ∉ red) :
    Disjoint (insert c blue) (insert d red) := by
  rw [Finset.disjoint_left]
  intro x hxb hxr
  rcases Finset.mem_insert.mp hxb with rfl | hxbo
  · rcases Finset.mem_insert.mp hxr with rfl | hxro
    · exact hdb (Finset.mem_insert_self _ _)
    · exact hcr hxro
  · rcases Finset.mem_insert.mp hxr with rfl | hxro
    · exact hdb (Finset.mem_insert_of_mem hxbo)
    · exact Finset.disjoint_left.mp hdisj hxbo hxro

private lemma pairInv_full_after_blue {blue red : Finset Cell} (hinv : PairInv blue red)
    {c : Cell} (hr : c ∉ red)
    (hfull : ∀ x : Cell, x ∈ insert c blue ∨ x ∈ red) :
    PairInv (insert c blue) red := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · exact hr
    · exact Finset.disjoint_left.mp hinv.1 hxb
  · intro p hp
    have hne := pair_ne p hp
    constructor
    · intro h1
      rcases Finset.mem_insert.mp h1 with hceq | hxb
      · cases hfull p.2 with
        | inl h2b =>
          rcases Finset.mem_insert.mp h2b with h2eq | h2old
          · exfalso; exact hne (hceq.trans h2eq.symm)
          · have h1r : p.1 ∈ red := (hinv.2 p hp).2 h2old
            rw [hceq] at h1r; exact absurd h1r hr
        | inr h2r => exact h2r
      · exact (hinv.2 p hp).1 hxb
    · intro h2
      rcases Finset.mem_insert.mp h2 with hceq | hxb
      · cases hfull p.1 with
        | inl h1b =>
          rcases Finset.mem_insert.mp h1b with h1eq | h1old
          · exfalso; exact hne (h1eq.trans hceq.symm)
          · have h2r : p.2 ∈ red := (hinv.2 p hp).1 h1old
            rw [hceq] at h2r; exact absurd h2r hr
        | inr h1r => exact h1r
      · exact (hinv.2 p hp).2 hxb

private lemma pairInv_blue_then_red {blue red : Finset Cell} (hinv : PairInv blue red)
    {c : Cell} (hr : c ∉ red)
    (hnotfull : ∃ e : Cell, e ∉ insert c blue ∧ e ∉ red) :
    ∃ d : Cell, d ∉ insert c blue ∧ d ∉ red ∧ PairInv (insert c blue) (insert d red) := by
  by_cases hmem : ∃ p ∈ hex7Pairs, p.1 = c ∨ p.2 = c
  · rcases hmem with ⟨p, hp, hcase⟩
    have hpne : p.1 ≠ p.2 := pair_ne p hp
    rcases hcase with h1 | h2
    · by_cases hp2r : p.2 ∈ red
      · rcases hnotfull with ⟨e, heb, her⟩
        refine ⟨e, heb, her, disj_insert_both hinv.1 heb hr, ?_⟩
        intro q hq
        constructor
        · intro hq1
          rcases Finset.mem_insert.mp hq1 with hqc | hqold
          · have heq : q = p := pair_disjoint hq hp (Or.inl (hqc.trans h1.symm))
            subst heq; exact Finset.mem_insert_of_mem hp2r
          · exact Finset.mem_insert_of_mem ((hinv.2 q hq).1 hqold)
        · intro hq2
          rcases Finset.mem_insert.mp hq2 with hqc | hqold
          · have heq : q = p := pair_disjoint hq hp (Or.inr (Or.inr (Or.inl (hqc.trans h1.symm))))
            subst heq; exact absurd (h1.trans hqc.symm) hpne
          · exact Finset.mem_insert_of_mem ((hinv.2 q hq).2 hqold)
      · have hp2b : p.2 ∉ insert c blue := by
          intro hm
          rcases Finset.mem_insert.mp hm with h2c | h2old
          · exact hpne (h1.trans h2c.symm)
          · have h1r : p.1 ∈ red := (hinv.2 p hp).2 h2old
            rw [h1] at h1r; exact hr h1r
        refine ⟨p.2, hp2b, hp2r, disj_insert_both hinv.1 hp2b hr, ?_⟩
        intro q hq
        constructor
        · intro hq1
          rcases Finset.mem_insert.mp hq1 with hqc | hqold
          · have heq : q = p := pair_disjoint hq hp (Or.inl (hqc.trans h1.symm))
            subst heq; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem ((hinv.2 q hq).1 hqold)
        · intro hq2
          rcases Finset.mem_insert.mp hq2 with hqc | hqold
          · have heq : q = p := pair_disjoint hq hp (Or.inr (Or.inr (Or.inl (hqc.trans h1.symm))))
            subst heq; exact absurd (h1.trans hqc.symm) hpne
          · exact Finset.mem_insert_of_mem ((hinv.2 q hq).2 hqold)
    · by_cases hp1r : p.1 ∈ red
      · rcases hnotfull with ⟨e, heb, her⟩
        refine ⟨e, heb, her, disj_insert_both hinv.1 heb hr, ?_⟩
        intro q hq
        constructor
        · intro hq1
          rcases Finset.mem_insert.mp hq1 with hqc | hqold
          · have heq : q = p := pair_disjoint hq hp (Or.inr (Or.inl (hqc.trans h2.symm)))
            subst heq; exact absurd (hqc.trans h2.symm) hpne
          · exact Finset.mem_insert_of_mem ((hinv.2 q hq).1 hqold)
        · intro hq2
          rcases Finset.mem_insert.mp hq2 with hqc | hqold
          · have heq : q = p := pair_disjoint hq hp (Or.inr (Or.inr (Or.inr (hqc.trans h2.symm))))
            subst heq; exact Finset.mem_insert_of_mem hp1r
          · exact Finset.mem_insert_of_mem ((hinv.2 q hq).2 hqold)
      · have hp1b : p.1 ∉ insert c blue := by
          intro hm
          rcases Finset.mem_insert.mp hm with h1c | h1old
          · exact hpne (h1c.trans h2.symm)
          · have h2r : p.2 ∈ red := (hinv.2 p hp).1 h1old
            rw [h2] at h2r; exact hr h2r
        refine ⟨p.1, hp1b, hp1r, disj_insert_both hinv.1 hp1b hr, ?_⟩
        intro q hq
        constructor
        · intro hq1
          rcases Finset.mem_insert.mp hq1 with hqc | hqold
          · have heq : q = p := pair_disjoint hq hp (Or.inr (Or.inl (hqc.trans h2.symm)))
            subst heq; exact absurd (hqc.trans h2.symm) hpne
          · exact Finset.mem_insert_of_mem ((hinv.2 q hq).1 hqold)
        · intro hq2
          rcases Finset.mem_insert.mp hq2 with hqc | hqold
          · have heq : q = p := pair_disjoint hq hp (Or.inr (Or.inr (Or.inr (hqc.trans h2.symm))))
            subst heq; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem ((hinv.2 q hq).2 hqold)
  · rcases hnotfull with ⟨e, heb, her⟩
    refine ⟨e, heb, her, disj_insert_both hinv.1 heb hr, ?_⟩
    intro q hq
    constructor
    · intro hq1
      rcases Finset.mem_insert.mp hq1 with hqc | hqold
      · exact absurd ⟨q, hq, Or.inl hqc⟩ hmem
      · exact Finset.mem_insert_of_mem ((hinv.2 q hq).1 hqold)
    · intro hq2
      rcases Finset.mem_insert.mp hq2 with hqc | hqold
      · exact absurd ⟨q, hq, Or.inr hqc⟩ hmem
      · exact Finset.mem_insert_of_mem ((hinv.2 q hq).2 hqold)

/-- Inductive proof that Red maintains `PairInv` and prevents any length-7 Blue crossing. -/
private lemma redPrevents_of_pairInv :
    ∀ (n : Nat) (blue red : Finset Cell),
      (Finset.univ \ (blue ∪ red)).card ≤ n →
      PairInv blue red →
      RedPrevents 7 blue red true
  | n, blue, red, hcard, hinv => by
    by_cases hnotfull : ∃ c : Cell, c ∉ blue ∧ c ∉ red
    · refine RedPrevents.blueTurn blue red (pairInv_no_crossing hinv) hnotfull ?_
      intro c hb hr
      by_cases hnotfull2 : ∃ e : Cell, e ∉ insert c blue ∧ e ∉ red
      · rcases pairInv_blue_then_red hinv hr hnotfull2 with ⟨d, hdb, hdr, hinv'⟩
        have hno_c : ¬ HasBlueCrossingAtMost (insert c blue) 7 :=
          pairInv_no_crossing hinv'
        have hcard_lt : (Finset.univ \ (insert c blue ∪ insert d red)).card <
            (Finset.univ \ (blue ∪ red)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨c, ?_, ?_⟩
            · simp [hb, hr]
            · simp
          · intro x hx
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
              true_and, not_or] at hx ⊢
            exact ⟨hx.1.2, hx.2.2⟩
        cases n with
        | zero => omega
        | succ m =>
          exact RedPrevents.redTurn (insert c blue) red hno_c d hdb hdr
            (redPrevents_of_pairInv m (insert c blue) (insert d red) (by omega) hinv')
      · push Not at hnotfull2
        have hfull : ∀ x : Cell, x ∈ insert c blue ∨ x ∈ red := fun x =>
          or_iff_not_imp_left.mpr (hnotfull2 x)
        have hinv_end := pairInv_full_after_blue hinv hr hfull
        exact RedPrevents.draw (insert c blue) red false hinv_end.1 hfull
          (pairInv_no_crossing hinv_end)
    · push Not at hnotfull
      have hfull : ∀ x : Cell, x ∈ blue ∨ x ∈ red := fun x =>
        or_iff_not_imp_left.mpr (hnotfull x)
      exact RedPrevents.draw blue red true hinv.1 hfull (pairInv_no_crossing hinv)

end OMA.S_campbell_hex_seven_shortest_winning_path

theorem OMA.solution : type_of% @OMA.S_campbell_hex_seven_shortest_winning_path.main := by
  apply OMA.S_campbell_hex_seven_shortest_winning_path.redPrevents_of_pairInv 49 ∅ ∅ (by decide)
  refine ⟨Finset.disjoint_empty_left _, ?_⟩
  intro _ _
  simp
