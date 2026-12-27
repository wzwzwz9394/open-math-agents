import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

namespace H12R1TT_12

open SimpleGraph Finset

private def isDfreeMask (L d mask : ℕ) : Bool :=
  (List.range L).all fun x =>
    if (mask >>> x) &&& 1 == 1 then
      (List.range d).all fun j =>
        let t := j + 2
        ((mask >>> ((x + t) % L)) &&& 1 == 0)
    else true

private def popcntL (L mask : ℕ) : ℕ :=
  (List.range L).foldl (fun acc x => acc + ((mask >>> x) &&& 1)) 0

private def exactMaxT (L d : ℕ) (forb : ℕ → Bool) (wS : ℕ) : ℕ :=
  let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
  let sMasks := allDfree.filter fun m =>
    popcntL L m == wS && (wS == 0 || (m &&& 1 == 1))
  sMasks.foldl (fun best sm =>
    let allowedT := (List.range L).foldl (fun acc t =>
      let ok := (List.range L).all fun s =>
        if (sm >>> s) &&& 1 == 1 then !forb ((s + L - t) % L) else true
      if ok then acc ||| (1 <<< t) else acc) 0
    let bestT := allDfree.foldl (fun b tm =>
      if (tm &&& allowedT) == tm then max b (popcntL L tm) else b) 0
    max best bestT) 0

private def checkSameTradeTable (m d W k l0_min l0_max : ℕ) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    (List.range (l0_max + 1 - l0_min)).all fun di =>
      let l0 := l0_min + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
      decide (min W (exactMaxT L d forb wS) ≤ tbl.getD wS 0)

private def checkOppTradeTable (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    (List.range (l0_max + 1 - l0_min)).all fun di =>
      let l0 := l0_min + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          (if hasEdge then decide (1 + r + 1 = h ∨ (0 < r ∧ 1 + (L - r) = h)) else false) ||
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ (0 < r ∧ len + (L - r) = h)))
      decide (min W (exactMaxT L d forb wS) ≤ tbl.getD wS 0 ∧
              min W (exactMaxT L d (fun r => forb ((L - r) % L)) wS) ≤ tbl.getD wS 0)

private def checkCherry3ConnTable (m d delta : ℕ) (tbl : List ℕ) : Bool :=
  let k := delta - 2
  let lmax := m - 2 - (k - 1)
  (List.range tbl.length).all fun wS =>
    (List.range lmax).all fun di =>
      let l0 := 1 + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h) ||
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
      decide (exactMaxT L d forb wS ≤ tbl.getD wS 0)

private def sameList_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  [(1, 5, 1, 1, 1, [5, 5, 5, 5, 5, 5]), (1, 5, 2, 1, 1, [5, 5, 5, 4, 4, 2]), (1, 5, 3, 1, 1, [5, 5, 4, 3, 2, 1]), (1, 5, 4, 1, 1, [5, 3, 2, 1, 0, 0]), (1, 5, 5, 1, 1, [5, 3, 2, 1, 0, 0]), (1, 5, 6, 1, 1, [5, 3, 2, 1, 0, 0]), (1, 5, 7, 1, 1, [5, 3, 2, 1, 0, 0]), (1, 5, 8, 1, 1, [5, 3, 2, 1, 0, 0]), (1, 5, 9, 1, 1, [5, 2, 2, 0, 0, 0]), (1, 5, 10, 1, 1, [5, 1, 0, 0, 0, 0]), (1, 5, 11, 1, 1, [5, 0, 0, 0, 0, 0]), (1, 5, 1, 1, 2, [5, 5, 5, 5, 5, 5]), (1, 5, 2, 1, 2, [5, 5, 5, 5, 5, 4]), (1, 5, 2, 1, 3, [5, 5, 5, 5, 5, 4]), (1, 5, 3, 1, 2, [5, 5, 4, 3, 2, 1]), (1, 5, 3, 1, 3, [5, 5, 4, 4, 3, 1]), (1, 5, 4, 1, 2, [5, 4, 4, 2, 2, 0]), (1, 5, 3, 1, 4, [5, 5, 4, 4, 3, 1]), (1, 5, 4, 1, 3, [5, 5, 4, 4, 3, 1]), (1, 5, 5, 1, 2, [5, 4, 4, 2, 2, 0]), (1, 5, 4, 1, 4, [5, 5, 4, 4, 3, 1]), (1, 5, 5, 1, 3, [5, 4, 4, 2, 2, 0]), (1, 5, 6, 1, 2, [5, 4, 4, 2, 2, 0]), (1, 5, 4, 1, 5, [5, 5, 4, 4, 3, 1]), (1, 5, 5, 1, 4, [5, 4, 4, 2, 2, 0]), (1, 5, 6, 1, 3, [5, 4, 4, 2, 2, 0]), (1, 5, 7, 1, 2, [5, 3, 2, 1, 0, 0]), (1, 5, 5, 1, 5, [5, 4, 4, 2, 2, 0]), (1, 5, 6, 1, 4, [5, 4, 4, 2, 2, 0]), (1, 5, 7, 1, 3, [5, 3, 2, 1, 0, 0]), (1, 5, 8, 1, 2, [5, 3, 2, 1, 0, 0]), (1, 5, 5, 1, 6, [5, 4, 4, 2, 2, 0]), (1, 5, 6, 1, 5, [5, 4, 4, 2, 2, 0]), (1, 5, 7, 1, 4, [5, 3, 2, 1, 0, 0]), (1, 5, 8, 1, 3, [5, 3, 2, 1, 0, 0]), (1, 5, 9, 1, 2, [5, 2, 2, 0, 0, 0]), (1, 5, 6, 1, 6, [5, 4, 4, 2, 2, 0]), (1, 5, 7, 1, 5, [5, 3, 2, 1, 0, 0]), (1, 5, 8, 1, 4, [5, 3, 2, 1, 0, 0]), (1, 5, 9, 1, 3, [5, 2, 2, 0, 0, 0]), (1, 5, 10, 1, 2, [5, 1, 0, 0, 0, 0]), (1, 5, 5, 1, 7, [5, 4, 4, 2, 2, 0]), (1, 6, 1, 1, 1, [6, 6, 6, 5, 5, 5, 2]), (1, 6, 2, 1, 1, [6, 5, 5, 4, 4, 2, 0]), (1, 6, 3, 1, 1, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 4, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 5, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 6, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 7, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 8, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 1, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 10, 1, 1, [6, 1, 0, 0, 0, 0, 0]), (1, 6, 11, 1, 1, [6, 0, 0, 0, 0, 0, 0]), (1, 6, 1, 1, 2, [6, 6, 6, 6, 6, 6, 5]), (1, 6, 2, 1, 2, [6, 6, 6, 6, 5, 4, 3]), (1, 6, 2, 1, 3, [6, 6, 6, 6, 5, 4, 3]), (1, 6, 3, 1, 2, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 3, 1, 3, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 4, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 3, 1, 4, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 4, 1, 3, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 5, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 1, 4, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 5, 1, 3, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 1, 5, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 5, 1, 4, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 1, 3, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 2, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 5, 1, 5, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 1, 4, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 3, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 8, 1, 2, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 5, 1, 6, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 1, 5, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 4, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 8, 1, 3, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 2, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 1, 6, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 5, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 8, 1, 4, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 3, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 10, 1, 2, [6, 1, 0, 0, 0, 0, 0]), (1, 6, 4, 1, 6, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 4, 1, 7, [6, 5, 4, 4, 3, 1, 0]), (1, 6, 4, 1, 8, [6, 5, 4, 4, 3, 1, 0])]

private def oppList_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ) :=
  [(1, 5, 5, 2, 2, false, [5, 4, 3, 2, 1, 0]), (1, 5, 5, 2, 2, true, [5, 2, 2, 0, 0, 0]), (1, 5, 5, 2, 3, false, [5, 4, 4, 2, 2, 0]), (1, 5, 5, 2, 3, true, [5, 4, 2, 1, 1, 0]), (1, 5, 5, 2, 4, false, [5, 4, 4, 2, 2, 0]), (1, 5, 5, 2, 4, true, [5, 4, 2, 1, 1, 0]), (1, 5, 5, 2, 5, false, [5, 4, 4, 2, 2, 0]), (1, 5, 5, 2, 5, true, [5, 4, 2, 1, 1, 0]), (1, 5, 5, 2, 6, false, [5, 4, 4, 2, 2, 0]), (1, 5, 5, 2, 6, true, [5, 4, 2, 1, 1, 0]), (1, 5, 5, 2, 7, false, [5, 4, 4, 2, 2, 0]), (1, 5, 5, 2, 7, true, [5, 4, 2, 1, 1, 0]), (1, 5, 7, 2, 2, false, [5, 4, 3, 2, 1, 0]), (1, 5, 7, 2, 2, true, [5, 2, 2, 0, 0, 0]), (1, 5, 7, 2, 3, false, [5, 4, 3, 2, 1, 0]), (1, 5, 7, 2, 3, true, [5, 2, 2, 0, 0, 0]), (1, 5, 7, 2, 4, false, [5, 4, 3, 2, 1, 0]), (1, 5, 7, 2, 4, true, [5, 2, 2, 0, 0, 0]), (1, 5, 7, 2, 5, false, [5, 4, 3, 2, 1, 0]), (1, 5, 7, 2, 5, true, [5, 2, 2, 0, 0, 0]), (1, 6, 4, 2, 2, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 4, 2, 2, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 4, 2, 3, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 2, 3, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 4, 2, 4, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 2, 4, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 4, 2, 5, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 2, 5, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 4, 2, 6, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 2, 6, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 4, 2, 7, false, [6, 4, 4, 3, 2, 0, 0]), (1, 6, 4, 2, 7, true, [6, 4, 4, 3, 2, 0, 0]), (1, 6, 4, 2, 8, false, [6, 4, 4, 3, 2, 0, 0]), (1, 6, 4, 2, 8, true, [6, 4, 4, 3, 2, 0, 0]), (1, 6, 6, 2, 2, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 6, 2, 2, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 2, 3, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 6, 2, 3, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 2, 4, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 6, 2, 4, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 2, 5, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 6, 2, 5, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 2, 6, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 6, 2, 6, true, [6, 2, 2, 0, 0, 0, 0])]

private def ch3List_12 : List (ℕ × ℕ × List ℕ) :=
  [(1, 6, [6, 4, 4, 3, 2, 0, 0]), (1, 5, [6, 5, 4, 4, 4, 1, 0])]

private def TradeTables_12 : Prop :=
  (∀ i : ℕ, i < sameList_12.length →
    let p := sameList_12.getD i (1, 0, 0, 0, 0, [])
    checkSameTradeTable 12 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = true) ∧
  (∀ i : ℕ, i < oppList_12.length →
    let p := oppList_12.getD i (1, 0, 0, 0, 0, false, [])
    checkOppTradeTable 12 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 = true) ∧
  (∀ i : ℕ, i < ch3List_12.length →
    let p := ch3List_12.getD i (1, 0, [])
    checkCherry3ConnTable 12 p.1 p.2.1 p.2.2 = true)

private def checkDfreeTree (L d : ℕ) (dfC : List (List ℕ)) : ℕ → ℕ → Bool
  | 0, hi => if isDfreeMask L d hi then dfC.any (fun c => c.contains hi) else true
  | k + 1, hi =>
    checkDfreeTree L d dfC k (2 * hi) &&
    (if (List.range d).all (fun j => if k + (j + 2) < L then (((2 * hi + 1) >>> (j + 2)) &&& 1) == 0 else true)
     then checkDfreeTree L d dfC k (2 * hi + 1)
     else true)

private lemma shiftRight_succ_eq_div2 (mk k : ℕ) : mk >>> (k + 1) = (mk >>> k) / 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]

private lemma shiftRight_add_eq (mk k t : ℕ) : (mk >>> k) >>> t = mk >>> (k + t) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add]

private lemma checkDfreeTree_sound (L d : ℕ) (dfC : List (List ℕ)) :
    ∀ (k hi : ℕ), k ≤ L → checkDfreeTree L d dfC k hi = true →
      ∀ mk : ℕ, mk >>> k = hi → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c := by
  intro k; induction k with
  | zero =>
    intro hi _ hchk mk hmk hdf
    simp only [Nat.shiftRight_zero] at hmk
    subst hmk
    unfold checkDfreeTree at hchk
    rw [if_pos hdf, List.any_eq_true] at hchk
    obtain ⟨c, hc, hmc⟩ := hchk
    exact ⟨c, hc, List.contains_iff_mem.mp hmc⟩
  | succ k ih =>
    intro hi hk hchk mk hmk hdf
    unfold checkDfreeTree at hchk
    rw [Bool.and_eq_true] at hchk
    rcases hchk with ⟨h0, h1⟩
    have hdiv : (mk >>> k) / 2 = hi := by rw [← shiftRight_succ_eq_div2, hmk]
    rcases Nat.mod_two_eq_zero_or_one (mk >>> k) with hm0 | hm1
    · have hq : mk >>> k = 2 * hi := by omega
      exact ih (2 * hi) (by omega) h0 mk hq hdf
    · have hq : mk >>> k = 2 * hi + 1 := by omega
      have hcan : (List.range d).all (fun j =>
          if k + (j + 2) < L then (((2 * hi + 1) >>> (j + 2)) &&& 1) == 0 else true) = true := by
        rw [List.all_eq_true]
        intro j hj; rw [List.mem_range] at hj
        split_ifs with hlt
        · unfold isDfreeMask at hdf
          have hx := List.all_eq_true.mp hdf k (List.mem_range.mpr (by omega))
          have hbit : ((mk >>> k) &&& 1 == 1) = true := by
            rw [Nat.and_one_is_mod, hm1]; rfl
          rw [if_pos hbit] at hx
          have hjx := List.all_eq_true.mp hx j (List.mem_range.mpr hj)
          dsimp only at hjx
          rw [Nat.mod_eq_of_lt hlt] at hjx
          rw [← hq, shiftRight_add_eq]
          exact hjx
        · rfl
      rw [if_pos hcan] at h1
      exact ih (2 * hi + 1) (by omega) h1 mk hq hdf

private lemma dfree_cover_of_tree (L d : ℕ) (dfC : List (List ℕ))
    (hchk : checkDfreeTree L d dfC L 0 = true) :
    ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c := by
  intro mk hlt hdf
  have hsh : mk >>> L = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    rw [Nat.shiftLeft_eq, one_mul] at hlt
    exact Nat.div_eq_of_lt hlt
  exact checkDfreeTree_sound L d dfC L 0 (le_refl L) hchk mk hsh hdf

/-- Constant-stack-depth kernel checker for `exactMaxT L d forb wS ≤ bound` using chunked `dfC`! -/

private lemma foldl_le_const {α : Type*} (l : List α) (f : ℕ → α → ℕ) (C : ℕ)
    (hstep : ∀ acc x, x ∈ l → acc ≤ C → f acc x ≤ C) :
    ∀ init, init ≤ C → l.foldl f init ≤ C := by
  induction l with
  | nil => intro init h; exact h
  | cons a t ih =>
    intro init h; simp only [List.foldl_cons]
    exact ih (fun acc x hx hacc => hstep acc x (List.mem_cons_of_mem a hx) hacc) (f init a)
      (hstep init a (List.mem_cons_self ..) h)

private lemma foldl_or_testBit (n : ℕ) (p : ℕ → Bool) (k : ℕ) :
    ((List.range n).foldl (fun acc r => if p r then acc ||| (1 <<< r) else acc) 0).testBit k =
      (decide (k < n) && p k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hp : p n = true
    · rw [if_pos hp, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases hkn : k = n
      · subst hkn; simp [hp]
      · have h2 : (decide (n ≤ k) && (1 : ℕ).testBit (k - n)) = false := by
          by_cases hle : n ≤ k
          · have hpos : k - n ≠ 0 := by omega
            rcases Nat.exists_eq_succ_of_ne_zero hpos with ⟨j, hj⟩
            simp [hle, hj, Nat.testBit_succ]
          · simp [hle]
        rw [h2, Bool.or_false]
        by_cases hlt : k < n
        · have hlt2 : k < n + 1 := by omega
          simp [hlt, hlt2]
        · have hlt2 : ¬ (k < n + 1) := by omega
          simp [hlt, hlt2]
    · have hpf : p n = false := Bool.eq_false_iff.mpr hp
      rw [if_neg hp, ih]
      by_cases hkn : k = n
      · subst hkn; simp [hpf]
      · by_cases hlt : k < n
        · have hlt2 : k < n + 1 := by omega
          simp [hlt, hlt2]
        · have hlt2 : ¬ (k < n + 1) := by omega
          simp [hlt, hlt2]

private def forbToMask (L : ℕ) (forb : ℕ → Bool) : ℕ :=
  (List.range L).foldl (fun acc r => if forb r then acc ||| (1 <<< r) else acc) 0

private def rotForbMask (L fMask t : ℕ) : ℕ :=
  (List.range L).foldl (fun acc s => if fMask.testBit ((s + L - t) % L) then acc ||| (1 <<< s) else acc) 0

private lemma rotForbMask_testBit (L fMask t k : ℕ) :
    (rotForbMask L fMask t).testBit k = (decide (k < L) && fMask.testBit ((k + L - t) % L)) :=
  foldl_or_testBit L (fun s => fMask.testBit ((s + L - t) % L)) k

private lemma and_rotForbMask_eq_zero_iff (L : ℕ) (hL : 0 < L) (forb : ℕ → Bool) (sm t : ℕ) :
    ((sm &&& rotForbMask L (forbToMask L forb) t) == 0) =
      ((List.range L).all fun s => if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, List.all_eq_true]
  constructor
  · intro h0 s hs
    rw [List.mem_range] at hs
    split_ifs with hbit
    · have hsb : sm.testBit s = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow]
        have h1 : (sm >>> s) &&& 1 = (sm >>> s) % 2 := Nat.and_one_is_mod (sm >>> s)
        rw [h1, beq_iff_eq] at hbit
        simp [hbit]
      have htb := congrArg (fun x => x.testBit s) h0
      simp only [Nat.testBit_and, Nat.zero_testBit, hsb, Bool.true_and, rotForbMask_testBit,
        hs, decide_true, Bool.true_and] at htb
      unfold forbToMask at htb
      rw [foldl_or_testBit, decide_eq_true (Nat.mod_lt _ hL), Bool.true_and] at htb
      simp [htb]
    · rfl
  · intro hall
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.zero_testBit, rotForbMask_testBit]
    by_cases hk : k < L
    · simp only [hk, decide_true, Bool.true_and]
      cases hsb : sm.testBit k
      · simp
      · simp only [Bool.true_and]
        have h1 := hall k (List.mem_range.mpr hk)
        have hbit : ((sm >>> k) &&& 1 == 1) = true := by
          rw [Nat.and_one_is_mod, beq_iff_eq]
          rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, decide_eq_true_eq] at hsb
          exact hsb
        rw [if_pos hbit] at h1
        have hf : forb ((k + L - t) % L) = false := by cases h : forb ((k + L - t) % L) <;> simp_all
        unfold forbToMask
        rw [foldl_or_testBit, decide_eq_true (Nat.mod_lt _ hL), Bool.true_and, hf]
    · simp [hk]

private def checkDfByW (L : ℕ) (dfC : List (List ℕ)) (dfByW dfSByW : List (List (List ℕ))) : Bool :=
  dfC.all fun c => c.all fun mk =>
    let w := popcntL L mk
    (dfByW.getD w []).any (fun ch => ch.contains mk) &&
    (if w == 0 || (mk &&& 1 == 1) then (dfSByW.getD w []).any (fun ch => ch.contains mk) else true)

private lemma covByW_of_cov (L d : ℕ) (dfC : List (List ℕ)) (dfByW dfSByW : List (List (List ℕ)))
    (hcov : ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true → ∃ c ∈ dfC, mk ∈ c)
    (hchk : checkDfByW L dfC dfByW dfSByW = true) :
    ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true →
      (∃ ch ∈ dfByW.getD (popcntL L mk) [], mk ∈ ch) ∧
      ((popcntL L mk == 0 || (mk &&& 1 == 1)) = true → ∃ ch ∈ dfSByW.getD (popcntL L mk) [], mk ∈ ch) := by
  intro mk hlt hdf
  obtain ⟨c, hc, hmk⟩ := hcov mk hlt hdf
  unfold checkDfByW at hchk
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk c hc) mk hmk
  rw [Bool.and_eq_true] at h1
  refine ⟨?_, fun hcond => ?_⟩
  · obtain ⟨ch, hch, hmem⟩ := List.any_eq_true.mp h1.1
    exact ⟨ch, hch, List.contains_iff_mem.mp hmem⟩
  · rw [if_pos hcond] at h1
    obtain ⟨ch, hch, hmem⟩ := List.any_eq_true.mp h1.2
    exact ⟨ch, hch, List.contains_iff_mem.mp hmem⟩

private lemma mem_drop_of_mem_getD {l : List (List (List ℕ))} {wt bound : ℕ} {ch : List ℕ}
    (hmem : ch ∈ l.getD wt []) (hgt : bound < wt) :
    ∃ b ∈ l.drop (bound + 1), ch ∈ b := by
  by_cases hlt : wt < l.length
  · have hget : l.getD wt [] = l[wt] := by simp [List.getD_eq_getElem?_getD, hlt]
    rw [hget] at hmem
    refine ⟨l[wt], ?_, hmem⟩
    have hidx : wt - (bound + 1) < (l.drop (bound + 1)).length := by simp; omega
    have heq : (l.drop (bound + 1))[wt - (bound + 1)] = l[wt] := by
      rw [List.getElem_drop]; congr 1; omega
    rw [← heq]
    exact List.getElem_mem hidx
  · have hget : l.getD wt [] = [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ wt)]
    rw [hget] at hmem; cases hmem

private lemma map_range_getD_nat (L : ℕ) (f : ℕ → ℕ) (r : ℕ) (hr : r < L) :
    ((List.range L).map f).getD r 0 = f r := by
  have hlen : r < ((List.range L).map f).length := by simp [hr]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp

private def checkExactMaxTByFMask (L fMask wS bound : ℕ) (dfByW dfSByW : List (List (List ℕ))) : Bool :=
  if L == 0 then true else
  let rfs := (List.range L).map fun t => rotForbMask L fMask t
  let sChunks := dfSByW.getD wS []
  let tBuckets := dfByW.drop (bound + 1)
  sChunks.all fun sc => sc.all fun sm =>
    let allowedT := (List.range L).foldl (fun acc t =>
      if (sm &&& rfs.getD t 0) == 0 then acc ||| (1 <<< t) else acc) 0
    tBuckets.all fun tb => tb.all fun tc => tc.all fun tm => (tm &&& allowedT) != tm

private lemma exactMaxT_le_of_fMask (L d : ℕ) (forb : ℕ → Bool) (wS bound : ℕ)
    (dfByW dfSByW : List (List (List ℕ)))
    (hcovW : ∀ mk : ℕ, mk < 1 <<< L → isDfreeMask L d mk = true →
      (∃ ch ∈ dfByW.getD (popcntL L mk) [], mk ∈ ch) ∧
      ((popcntL L mk == 0 || (mk &&& 1 == 1)) = true → ∃ ch ∈ dfSByW.getD (popcntL L mk) [], mk ∈ ch))
    (hchk : checkExactMaxTByFMask L (forbToMask L forb) wS bound dfByW dfSByW = true) :
    exactMaxT L d forb wS ≤ bound := by
  unfold exactMaxT
  by_cases hL0 : L = 0
  · subst hL0
    have h0 : ∀ m : ℕ, popcntL 0 m = 0 := fun _ => rfl
    refine foldl_le_const _ _ bound (fun best sm _ hbest => ?_) 0 (Nat.zero_le bound)
    refine max_le hbest (foldl_le_const _ _ bound (fun b tm _ hb => ?_) 0 (Nat.zero_le bound))
    split_ifs
    · rw [h0]; exact max_le hb (Nat.zero_le bound)
    · exact hb
  · have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
    unfold checkExactMaxTByFMask at hchk
    have hbeq : (L == 0) = false := beq_false_of_ne hL0
    rw [hbeq] at hchk; dsimp only [Bool.false_eq_true, ↓reduceIte] at hchk
    let rfs := (List.range L).map fun t => rotForbMask L (forbToMask L forb) t
    let allDfree := (List.range (1 <<< L)).filter (fun m => isDfreeMask L d m)
    refine foldl_le_const _ _ bound (fun best sm hsm hbest => ?_) 0 (Nat.zero_le bound)
    rw [List.mem_filter] at hsm
    rcases List.mem_filter.mp hsm.1 with ⟨hsm_r, hsm_df⟩
    have hsm_lt : sm < 1 <<< L := List.mem_range.mp hsm_r
    rcases Bool.and_eq_true _ _ |>.mp hsm.2 with ⟨hp_eq, hcond⟩
    have hp_val : popcntL L sm = wS := beq_iff_eq.mp hp_eq
    obtain ⟨sc, hsc, hsm_sc⟩ := (hcovW sm hsm_lt hsm_df).2 (by rw [hp_val]; exact hcond)
    rw [hp_val] at hsc
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk sc hsc) sm hsm_sc
    have hallow_eq :
        (List.range L).foldl (fun acc t =>
          if (sm &&& rfs.getD t 0) == 0 then acc ||| (1 <<< t) else acc) 0 =
        (List.range L).foldl (fun acc t =>
          let ok := (List.range L).all fun s =>
            if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
          if ok then acc ||| (1 <<< t) else acc) 0 := by
      have hfl : ∀ (l : List ℕ) (init : ℕ), (∀ t ∈ l, t < L) →
          l.foldl (fun acc t => if (sm &&& rfs.getD t 0) == 0 then acc ||| (1 <<< t) else acc) init =
          l.foldl (fun acc t =>
            let ok := (List.range L).all fun s =>
              if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true
            if ok then acc ||| (1 <<< t) else acc) init := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons t ts ih =>
          intro init hlt
          simp only [List.foldl_cons]
          have ht : t < L := hlt t (List.mem_cons_self ..)
          have hrfs : rfs.getD t 0 = rotForbMask L (forbToMask L forb) t :=
            map_range_getD_nat L _ t ht
          have heq_cond : ((sm &&& rfs.getD t 0) == 0) =
              ((List.range L).all fun s => if (sm >>> s) &&& 1 == 1 then !(forb ((s + L - t) % L)) else true) := by
            rw [hrfs]; exact and_rotForbMask_eq_zero_iff L hLpos forb sm t
          rw [heq_cond]
          exact ih _ (fun x hx => hlt x (List.mem_cons_of_mem t hx))
      exact hfl (List.range L) 0 (fun t ht => List.mem_range.mp ht)
    rw [hallow_eq] at h1
    refine max_le hbest ?_
    refine foldl_le_const allDfree _ bound (fun b tm htm hb => ?_) 0 (Nat.zero_le bound)
    split_ifs with hok
    · by_cases hle : popcntL L tm ≤ bound
      · exact max_le hb hle
      · rcases List.mem_filter.mp htm with ⟨htm_r, htm_df⟩
        obtain ⟨tc, htc, htm_tc⟩ := (hcovW tm (List.mem_range.mp htm_r) htm_df).1
        obtain ⟨tb, htb, htc_tb⟩ := mem_drop_of_mem_getD (bound := bound) htc (by omega)
        have h2 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h1 tb htb) tc htc_tb) tm htm_tc
        exact absurd (beq_iff_eq.mp hok) (bne_iff_ne.mp h2)
    · exact hb

private def qLookupOk (qTbl : List (ℕ × ℕ × ℕ)) (fm wS bnd : ℕ) : Bool :=
  qTbl.any fun q => q.1 == fm && q.2.1 == wS && decide (q.2.2 ≤ bnd)

private lemma exactMaxT_le_of_qLookup (L d : ℕ) (forb : ℕ → Bool) (wS bnd : ℕ)
    (qTbl : List (ℕ × ℕ × ℕ))
    (hqAll : ∀ q ∈ qTbl, ∀ f : ℕ → Bool, forbToMask L f = q.1 → exactMaxT L d f q.2.1 ≤ q.2.2)
    (hlook : qLookupOk qTbl (forbToMask L forb) wS bnd = true) :
    exactMaxT L d forb wS ≤ bnd := by
  unfold qLookupOk at hlook
  obtain ⟨⟨fm, w, b⟩, hmem, hcond⟩ := List.any_eq_true.mp hlook
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨rfl, rfl⟩, hle⟩
  exact le_trans (hqAll (forbToMask L forb, w, b) hmem forb rfl) hle

private def checkSameViaQ (m d W k l0_min l0_max : ℕ) (qTbl : List (ℕ × ℕ × ℕ)) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    if W ≤ tbl.getD wS 0 then true
    else
      (List.range (l0_max + 1 - l0_min)).all fun di =>
        let l0 := l0_min + di
        let L := m + d
        let forb : ℕ → Bool := fun r =>
          (List.range d).any fun dh =>
            let h := m + dh
            (List.range k).any fun j =>
              let len := l0 + j
              decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
        qLookupOk qTbl (forbToMask L forb) wS (tbl.getD wS 0)

private lemma checkSame_of_qLookup (m d W k l0_min l0_max : ℕ) (qTbl : List (ℕ × ℕ × ℕ)) (tbl : List ℕ)
    (hqAll : ∀ q ∈ qTbl, ∀ f : ℕ → Bool, forbToMask (m + d) f = q.1 → exactMaxT (m + d) d f q.2.1 ≤ q.2.2)
    (hfast : checkSameViaQ m d W k l0_min l0_max qTbl tbl = true) :
    checkSameTradeTable m d W k l0_min l0_max tbl = true := by
  unfold checkSameTradeTable; rw [List.all_eq_true]; intro wS hwS
  unfold checkSameViaQ at hfast
  have hf1 := List.all_eq_true.mp hfast wS hwS
  rw [List.all_eq_true]; intro di hdi
  by_cases hW : W ≤ tbl.getD wS 0
  · rw [decide_eq_true_eq]; exact le_trans (min_le_left _ _) hW
  · rw [if_neg hW] at hf1
    have hf2 := List.all_eq_true.mp hf1 di hdi
    rw [decide_eq_true_eq]
    exact le_trans (min_le_right _ _) (exactMaxT_le_of_qLookup (m + d) d _ wS (tbl.getD wS 0) qTbl hqAll hf2)

private def checkOppViaQ (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (qTbl : List (ℕ × ℕ × ℕ)) (tbl : List ℕ) : Bool :=
  (List.range tbl.length).all fun wS =>
    if W ≤ tbl.getD wS 0 then true
    else
      (List.range (l0_max + 1 - l0_min)).all fun di =>
        let l0 := l0_min + di
        let L := m + d
        let forb : ℕ → Bool := fun r =>
          (List.range d).any fun dh =>
            let h := m + dh
            (if hasEdge then decide (1 + r + 1 = h ∨ (0 < r ∧ 1 + (L - r) = h)) else false) ||
            (List.range k).any fun j =>
              let len := l0 + j
              decide (1 ≤ len ∧ (len + r + 1 = h ∨ (0 < r ∧ len + (L - r) = h)))
        qLookupOk qTbl (forbToMask L forb) wS (tbl.getD wS 0) &&
        qLookupOk qTbl (forbToMask L (fun r => forb ((L - r) % L))) wS (tbl.getD wS 0)

private lemma checkOpp_of_qLookup (m d W k l0_min l0_max : ℕ) (hasEdge : Bool) (qTbl : List (ℕ × ℕ × ℕ)) (tbl : List ℕ)
    (hqAll : ∀ q ∈ qTbl, ∀ f : ℕ → Bool, forbToMask (m + d) f = q.1 → exactMaxT (m + d) d f q.2.1 ≤ q.2.2)
    (hfast : checkOppViaQ m d W k l0_min l0_max hasEdge qTbl tbl = true) :
    checkOppTradeTable m d W k l0_min l0_max hasEdge tbl = true := by
  unfold checkOppTradeTable; rw [List.all_eq_true]; intro wS hwS
  unfold checkOppViaQ at hfast
  have hf1 := List.all_eq_true.mp hfast wS hwS
  rw [List.all_eq_true]; intro di hdi
  by_cases hW : W ≤ tbl.getD wS 0
  · rw [decide_eq_true_eq]; exact ⟨le_trans (min_le_left _ _) hW, le_trans (min_le_left _ _) hW⟩
  · rw [if_neg hW] at hf1
    have hf2 := List.all_eq_true.mp hf1 di hdi
    rcases Bool.and_eq_true _ _ |>.mp hf2 with ⟨hfa, hfb⟩
    rw [decide_eq_true_eq]
    exact ⟨le_trans (min_le_right _ _) (exactMaxT_le_of_qLookup (m + d) d _ wS (tbl.getD wS 0) qTbl hqAll hfa),
           le_trans (min_le_right _ _) (exactMaxT_le_of_qLookup (m + d) d _ wS (tbl.getD wS 0) qTbl hqAll hfb)⟩

private def checkCh3ViaQ (m d delta : ℕ) (qTbl : List (ℕ × ℕ × ℕ)) (tbl : List ℕ) : Bool :=
  let k := delta - 2
  let lmax := m - 2 - (k - 1)
  (List.range tbl.length).all fun wS =>
    (List.range lmax).all fun di =>
      let l0 := 1 + di
      let L := m + d
      let forb : ℕ → Bool := fun r =>
        (List.range d).any fun dh =>
          let h := m + dh
          decide (1 + r + 1 = h ∨ 1 + (L - r) + 1 = h) ||
          (List.range k).any fun j =>
            let len := l0 + j
            decide (1 ≤ len ∧ (len + r + 1 = h ∨ len + (L - r) + 1 = h))
      qLookupOk qTbl (forbToMask L forb) wS (tbl.getD wS 0)

private lemma checkCh3_of_qLookup (m d delta : ℕ) (qTbl : List (ℕ × ℕ × ℕ)) (tbl : List ℕ)
    (hqAll : ∀ q ∈ qTbl, ∀ f : ℕ → Bool, forbToMask (m + d) f = q.1 → exactMaxT (m + d) d f q.2.1 ≤ q.2.2)
    (hfast : checkCh3ViaQ m d delta qTbl tbl = true) :
    checkCherry3ConnTable m d delta tbl = true := by
  unfold checkCherry3ConnTable; rw [List.all_eq_true]; intro wS hwS
  unfold checkCh3ViaQ at hfast
  have hf1 := List.all_eq_true.mp hfast wS hwS
  rw [List.all_eq_true]; intro di hdi
  rw [decide_eq_true_eq]
  exact exactMaxT_le_of_qLookup (m + d) d _ wS (tbl.getD wS 0) qTbl hqAll (List.all_eq_true.mp hf1 di hdi)


private def df_12_1 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 19, 24, 25, 32, 33, 34, 35, 36, 38, 48, 49, 50, 51], [64, 65, 66, 67, 68, 70, 72, 73, 76, 96, 97, 98, 99, 100, 102, 128, 129, 130, 131, 132, 134, 136, 137, 140, 144], [145, 146, 147, 152, 153, 192, 193, 194, 195, 196, 198, 200, 201, 204, 256, 257, 258, 259, 260, 262, 264, 265, 268, 272, 273], [274, 275, 280, 281, 288, 289, 290, 291, 292, 294, 304, 305, 306, 307, 384, 385, 386, 387, 388, 390, 392, 393, 396, 400, 401], [402, 403, 408, 409, 512, 513, 514, 515, 516, 518, 520, 521, 524, 528, 529, 530, 531, 536, 537, 544, 545, 546, 547, 548, 550], [560, 561, 562, 563, 576, 577, 578, 579, 580, 582, 584, 585, 588, 608, 609, 610, 611, 612, 614, 768, 769, 770, 771, 772, 774], [776, 777, 780, 784, 785, 786, 787, 792, 793, 800, 801, 802, 803, 804, 806, 816, 817, 818, 819, 1024, 1025, 1026, 1027, 1028, 1030], [1032, 1033, 1036, 1040, 1041, 1042, 1043, 1048, 1049, 1056, 1057, 1058, 1059, 1060, 1062, 1072, 1073, 1074, 1075, 1088, 1089, 1090, 1091, 1092, 1094], [1096, 1097, 1100, 1120, 1121, 1122, 1123, 1124, 1126, 1152, 1153, 1154, 1155, 1156, 1158, 1160, 1161, 1164, 1168, 1169, 1170, 1171, 1176, 1177, 1216], [1217, 1218, 1219, 1220, 1222, 1224, 1225, 1228, 1536, 1537, 1538, 1539, 1540, 1542, 1544, 1545, 1548, 1552, 1553, 1554, 1555, 1560, 1561, 1568, 1569], [1570, 1571, 1572, 1574, 1584, 1585, 1586, 1587, 1600, 1601, 1602, 1603, 1604, 1606, 1608, 1609, 1612, 1632, 1633, 1634, 1635, 1636, 1638, 2048, 2050], [2052, 2054, 2056, 2060, 2064, 2066, 2072, 2080, 2082, 2084, 2086, 2096, 2098, 2112, 2114, 2116, 2118, 2120, 2124, 2144, 2146, 2148, 2150, 2176, 2178], [2180, 2182, 2184, 2188, 2192, 2194, 2200, 2240, 2242, 2244, 2246, 2248, 2252, 2304, 2306, 2308, 2310, 2312, 2316, 2320, 2322, 2328, 2336, 2338, 2340], [2342, 2352, 2354, 2432, 2434, 2436, 2438, 2440, 2444, 2448, 2450, 2456, 3072, 3074, 3076, 3078, 3080, 3084, 3088, 3090, 3096, 3104, 3106, 3108, 3110], [3120, 3122, 3136, 3138, 3140, 3142, 3144, 3148, 3168, 3170, 3172, 3174, 3200, 3202, 3204, 3206, 3208, 3212, 3216, 3218, 3224, 3264, 3266, 3268, 3270], [3272, 3276, 4096, 4097, 4100, 4104, 4105, 4108, 4112, 4113, 4120, 4121, 4128, 4129, 4132, 4144, 4145, 4160, 4161, 4164, 4168, 4169, 4172, 4192, 4193], [4196, 4224, 4225, 4228, 4232, 4233, 4236, 4240, 4241, 4248, 4249, 4288, 4289, 4292, 4296, 4297, 4300, 4352, 4353, 4356, 4360, 4361, 4364, 4368, 4369], [4376, 4377, 4384, 4385, 4388, 4400, 4401, 4480, 4481, 4484, 4488, 4489, 4492, 4496, 4497, 4504, 4505, 4608, 4609, 4612, 4616, 4617, 4620, 4624, 4625], [4632, 4633, 4640, 4641, 4644, 4656, 4657, 4672, 4673, 4676, 4680, 4681, 4684, 4704, 4705, 4708, 4864, 4865, 4868, 4872, 4873, 4876, 4880, 4881, 4888], [4889, 4896, 4897, 4900, 4912, 4913, 6144, 6148, 6152, 6156, 6160, 6168, 6176, 6180, 6192, 6208, 6212, 6216, 6220, 6240, 6244, 6272, 6276, 6280, 6284], [6288, 6296, 6336, 6340, 6344, 6348, 6400, 6404, 6408, 6412, 6416, 6424, 6432, 6436, 6448, 6528, 6532, 6536, 6540, 6544, 6552]]
private def dfByW_12_1 : List (List (List ℕ)) := [[[0]], [[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]], [[3, 6, 9, 12, 17, 18, 24, 33, 34, 36, 48, 65, 66, 68, 72, 96, 129, 130, 132, 136], [144, 192, 257, 258, 260, 264, 272, 288, 384, 513, 514, 516, 520, 528, 544, 576, 768, 1025, 1026, 1028], [1032, 1040, 1056, 1088, 1152, 1536, 2050, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 3072, 4097, 4100, 4104, 4112, 4128], [4160, 4224, 4352, 4608, 6144]], [[19, 25, 35, 38, 49, 50, 67, 70, 73, 76, 97, 98, 100, 131, 134, 137, 140, 145, 146, 152], [193, 194, 196, 200, 259, 262, 265, 268, 273, 274, 280, 289, 290, 292, 304, 385, 386, 388, 392, 400], [515, 518, 521, 524, 529, 530, 536, 545, 546, 548, 560, 577, 578, 580, 584, 608, 769, 770, 772, 776], [784, 800, 1027, 1030, 1033, 1036, 1041, 1042, 1048, 1057, 1058, 1060, 1072, 1089, 1090, 1092, 1096, 1120, 1153, 1154], [1156, 1160, 1168, 1216, 1537, 1538, 1540, 1544, 1552, 1568, 1600, 2054, 2060, 2066, 2072, 2082, 2084, 2096, 2114, 2116], [2120, 2144, 2178, 2180, 2184, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2432, 3074, 3076, 3080, 3088, 3104, 3136, 3200], [4105, 4108, 4113, 4120, 4129, 4132, 4144, 4161, 4164, 4168, 4192, 4225, 4228, 4232, 4240, 4288, 4353, 4356, 4360, 4368], [4384, 4480, 4609, 4612, 4616, 4624, 4640, 4672, 4864, 6148, 6152, 6160, 6176, 6208, 6272, 6400]], [[51, 99, 102, 147, 153, 195, 198, 201, 204, 275, 281, 291, 294, 305, 306, 387, 390, 393, 396, 401], [402, 408, 531, 537, 547, 550, 561, 562, 579, 582, 585, 588, 609, 610, 612, 771, 774, 777, 780, 785], [786, 792, 801, 802, 804, 816, 1043, 1049, 1059, 1062, 1073, 1074, 1091, 1094, 1097, 1100, 1121, 1122, 1124, 1155], [1158, 1161, 1164, 1169, 1170, 1176, 1217, 1218, 1220, 1224, 1539, 1542, 1545, 1548, 1553, 1554, 1560, 1569, 1570, 1572], [1584, 1601, 1602, 1604, 1608, 1632, 2086, 2098, 2118, 2124, 2146, 2148, 2182, 2188, 2194, 2200, 2242, 2244, 2248, 2310], [2316, 2322, 2328, 2338, 2340, 2352, 2434, 2436, 2440, 2448, 3078, 3084, 3090, 3096, 3106, 3108, 3120, 3138, 3140, 3144], [3168, 3202, 3204, 3208, 3216, 3264, 4121, 4145, 4169, 4172, 4193, 4196, 4233, 4236, 4241, 4248, 4289, 4292, 4296, 4361], [4364, 4369, 4376, 4385, 4388, 4400, 4481, 4484, 4488, 4496, 4617, 4620, 4625, 4632, 4641, 4644, 4656, 4673, 4676, 4680], [4704, 4865, 4868, 4872, 4880, 4896, 6156, 6168, 6180, 6192, 6212, 6216, 6240, 6276, 6280, 6288, 6336, 6404, 6408, 6416], [6432, 6528]], [[307, 403, 409, 563, 611, 614, 787, 793, 803, 806, 817, 818, 1075, 1123, 1126, 1171, 1177, 1219, 1222, 1225], [1228, 1555, 1561, 1571, 1574, 1585, 1586, 1603, 1606, 1609, 1612, 1633, 1634, 1636, 2150, 2246, 2252, 2342, 2354, 2438], [2444, 2450, 2456, 3110, 3122, 3142, 3148, 3170, 3172, 3206, 3212, 3218, 3224, 3266, 3268, 3272, 4249, 4297, 4300, 4377], [4401, 4489, 4492, 4497, 4504, 4633, 4657, 4681, 4684, 4705, 4708, 4873, 4876, 4881, 4888, 4897, 4900, 4912, 6220, 6244], [6284, 6296, 6340, 6344, 6412, 6424, 6436, 6448, 6532, 6536, 6544]], [[819, 1587, 1635, 1638, 3174, 3270, 3276, 4505, 4889, 4913, 6348, 6540, 6552]]]
private def dfSByW_12_1 : List (List (List ℕ)) := [[[0]], [[1]], [[3, 9, 17, 33, 65, 129, 257, 513, 1025, 4097]], [[19, 25, 35, 49, 67, 73, 97, 131, 137, 145, 193, 259, 265, 273, 289, 385, 515, 521, 529, 545], [577, 769, 1027, 1033, 1041, 1057, 1089, 1153, 1537, 4105, 4113, 4129, 4161, 4225, 4353, 4609]], [[51, 99, 147, 153, 195, 201, 275, 281, 291, 305, 387, 393, 401, 531, 537, 547, 561, 579, 585, 609], [771, 777, 785, 801, 1043, 1049, 1059, 1073, 1091, 1097, 1121, 1155, 1161, 1169, 1217, 1539, 1545, 1553, 1569, 1601], [4121, 4145, 4169, 4193, 4233, 4241, 4289, 4361, 4369, 4385, 4481, 4617, 4625, 4641, 4673, 4865]], [[307, 403, 409, 563, 611, 787, 793, 803, 817, 1075, 1123, 1171, 1177, 1219, 1225, 1555, 1561, 1571, 1585, 1603], [1609, 1633, 4249, 4297, 4377, 4401, 4489, 4497, 4633, 4657, 4681, 4705, 4873, 4881, 4897]], [[819, 1587, 1635, 4505, 4889, 4913]]]
private def qTbl_12 : List (ℕ × ℕ × ℕ) := [(480, 1, 5), (480, 2, 4), (480, 3, 4), (480, 4, 3), (480, 5, 1), (480, 6, 0), (496, 1, 4), (496, 2, 4), (496, 3, 2), (496, 4, 2), (496, 5, 0), (496, 6, 0), (528, 6, 5), (816, 4, 5), (816, 5, 4), (816, 6, 3), (992, 1, 4), (992, 2, 4), (992, 3, 2), (992, 4, 2), (992, 5, 0), (992, 6, 0), (1008, 1, 4), (1008, 2, 4), (1008, 3, 2), (1008, 4, 2), (1008, 5, 0), (1008, 6, 0), (1016, 1, 4), (1016, 2, 3), (1016, 3, 2), (1016, 4, 1), (1016, 5, 0), (1016, 6, 0), (1032, 3, 5), (1032, 4, 5), (1032, 5, 5), (1032, 6, 2), (1512, 0, 6), (1512, 1, 4), (1512, 2, 4), (1512, 3, 3), (1512, 4, 2), (1512, 5, 0), (1512, 6, 0), (1524, 1, 4), (1524, 2, 2), (1524, 3, 1), (1524, 4, 1), (1524, 5, 0), (1524, 6, 0), (1560, 1, 5), (1560, 2, 5), (1560, 3, 4), (1560, 4, 4), (1560, 5, 2), (1560, 6, 0), (1848, 0, 6), (1848, 1, 5), (1848, 2, 4), (1848, 3, 3), (1848, 4, 2), (1848, 5, 1), (1848, 6, 0), (1980, 1, 4), (1980, 2, 2), (1980, 3, 1), (1980, 4, 1), (1980, 5, 0), (1980, 6, 0), (2032, 1, 4), (2032, 2, 3), (2032, 3, 2), (2032, 4, 1), (2032, 5, 0), (2032, 6, 0), (2040, 0, 6), (2040, 1, 3), (2040, 2, 2), (2040, 3, 1), (2040, 4, 0), (2040, 5, 0), (2040, 6, 0), (2044, 1, 2), (2044, 2, 2), (2044, 3, 0), (2044, 4, 0), (2044, 5, 0), (2044, 6, 0), (3048, 1, 4), (3048, 2, 2), (3048, 3, 1), (3048, 4, 1), (3048, 5, 0), (3048, 6, 0), (3612, 0, 6), (3612, 1, 5), (3612, 2, 4), (3612, 3, 4), (3612, 4, 4), (3612, 5, 1), (3612, 6, 0), (3870, 1, 4), (3870, 2, 4), (3870, 3, 3), (3870, 4, 2), (3870, 5, 0), (3870, 6, 0), (3900, 0, 6), (3900, 1, 4), (3900, 2, 4), (3900, 3, 3), (3900, 4, 2), (3900, 5, 0), (3900, 6, 0), (3960, 1, 4), (3960, 2, 2), (3960, 3, 1), (3960, 4, 1), (3960, 5, 0), (3960, 6, 0), (4030, 1, 4), (4030, 2, 2), (4030, 3, 1), (4030, 4, 1), (4030, 5, 0), (4088, 1, 2), (4088, 2, 2), (4088, 3, 0), (4088, 4, 0), (4088, 5, 0), (4088, 6, 0), (4092, 1, 2), (4092, 2, 2), (4092, 3, 0), (4092, 4, 0), (4092, 5, 0), (4092, 6, 0), (4094, 1, 2), (4094, 2, 2), (4094, 3, 0), (4094, 4, 0), (4094, 5, 0), (4094, 6, 0), (7182, 0, 6), (7182, 1, 5), (7182, 2, 4), (7182, 3, 4), (7182, 4, 4), (7182, 5, 1), (7182, 6, 0), (7183, 1, 5), (7183, 2, 4), (7183, 3, 4), (7183, 4, 3), (7183, 5, 1), (7183, 6, 0), (7199, 1, 4), (7199, 2, 4), (7199, 3, 3), (7199, 4, 2), (7199, 5, 0), (7199, 6, 0), (7695, 1, 4), (7695, 2, 4), (7695, 3, 3), (7695, 4, 2), (7695, 5, 0), (7695, 6, 0), (7710, 0, 6), (7710, 1, 4), (7710, 2, 4), (7710, 3, 3), (7710, 4, 2), (7710, 5, 0), (7710, 6, 0), (7711, 1, 4), (7711, 2, 4), (7711, 3, 2), (7711, 4, 2), (7711, 5, 0), (7740, 1, 4), (7740, 2, 4), (7740, 3, 3), (7740, 4, 2), (7740, 5, 0), (7740, 6, 0), (7743, 1, 4), (7743, 2, 2), (7743, 3, 1), (7743, 4, 1), (7743, 5, 0), (7967, 1, 4), (7967, 2, 2), (7967, 3, 1), (7967, 4, 1), (7967, 5, 0), (7998, 1, 4), (7998, 2, 4), (7998, 3, 2), (7998, 4, 2), (7998, 5, 0), (7998, 6, 0), (7999, 1, 4), (7999, 2, 4), (7999, 3, 2), (7999, 4, 2), (7999, 5, 0), (7999, 6, 0), (8060, 1, 4), (8060, 2, 2), (8060, 3, 1), (8060, 4, 1), (8060, 5, 0), (8063, 1, 2), (8063, 2, 2), (8063, 3, 0), (8063, 4, 0), (8063, 5, 0), (8063, 6, 0), (8127, 1, 2), (8127, 2, 2), (8127, 3, 0), (8127, 4, 0), (8127, 5, 0), (8127, 6, 0), (8188, 1, 2), (8188, 2, 2), (8188, 3, 0), (8188, 4, 0), (8188, 5, 0), (8188, 6, 0), (8190, 1, 1), (8190, 2, 0), (8190, 3, 0), (8190, 4, 0), (8190, 5, 0), (8190, 6, 0), (8191, 1, 0), (8191, 2, 0), (8191, 3, 0), (8191, 4, 0), (8191, 5, 0), (8191, 6, 0)]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
private lemma cov_12_1 : ∀ mk : ℕ, mk < 1 <<< 13 → isDfreeMask 13 1 mk = true → ∃ c ∈ df_12_1, mk ∈ c :=
  dfree_cover_of_tree 13 1 df_12_1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma covW_12_1 : ∀ mk : ℕ, mk < 1 <<< 13 → isDfreeMask 13 1 mk = true →
    (∃ ch ∈ dfByW_12_1.getD (popcntL 13 mk) [], mk ∈ ch) ∧
    ((popcntL 13 mk == 0 || (mk &&& 1 == 1)) = true → ∃ ch ∈ dfSByW_12_1.getD (popcntL 13 mk) [], mk ∈ ch) :=
  covByW_of_cov 13 1 df_12_1 dfByW_12_1 dfSByW_12_1 cov_12_1 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma q_all_ok :
    ∀ q ∈ qTbl_12, ∀ f : ℕ → Bool, forbToMask 13 f = q.1 → exactMaxT 13 1 f q.2.1 ≤ q.2.2 := by
  have hall : ∀ idx < qTbl_12.length,
      let q := qTbl_12.getD idx (0, 0, 0)
      checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1 = true := by
    intro idx hidx
    have hlen : qTbl_12.length = 244 := rfl
    rw [hlen] at hidx
    have hc0 : ((List.range 20).all fun j =>
        let q := qTbl_12.getD (0 + j) (0, 0, 0)
        checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1) = true := by decide +kernel
    have hc1 : ((List.range 20).all fun j =>
        let q := qTbl_12.getD (20 + j) (0, 0, 0)
        checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1) = true := by decide +kernel
    have hc2 : ((List.range 20).all fun j =>
        let q := qTbl_12.getD (40 + j) (0, 0, 0)
        checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1) = true := by decide +kernel
    have hc3 : ((List.range 20).all fun j =>
        let q := qTbl_12.getD (60 + j) (0, 0, 0)
        checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1) = true := by decide +kernel
    have hc4 : ((List.range 20).all fun j =>
        let q := qTbl_12.getD (80 + j) (0, 0, 0)
        checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1) = true := by decide +kernel
    have hc5 : ((List.range 20).all fun j =>
        let q := qTbl_12.getD (100 + j) (0, 0, 0)
        checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1) = true := by decide +kernel
    have hc6 : ((List.range 20).all fun j =>
        let q := qTbl_12.getD (120 + j) (0, 0, 0)
        checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1) = true := by decide +kernel
    have hc7 : ((List.range 20).all fun j =>
        let q := qTbl_12.getD (140 + j) (0, 0, 0)
        checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1) = true := by decide +kernel
    have hc8 : ((List.range 20).all fun j =>
        let q := qTbl_12.getD (160 + j) (0, 0, 0)
        checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1) = true := by decide +kernel
    have hc9 : ((List.range 20).all fun j =>
        let q := qTbl_12.getD (180 + j) (0, 0, 0)
        checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1) = true := by decide +kernel
    have hc10 : ((List.range 20).all fun j =>
        let q := qTbl_12.getD (200 + j) (0, 0, 0)
        checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1) = true := by decide +kernel
    have hc11 : ((List.range 20).all fun j =>
        let q := qTbl_12.getD (220 + j) (0, 0, 0)
        checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1) = true := by decide +kernel
    have hc12 : ((List.range 4).all fun j =>
        let q := qTbl_12.getD (240 + j) (0, 0, 0)
        checkExactMaxTByFMask 13 q.1 q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1) = true := by decide +kernel
    by_cases hb0 : idx < 20
    · have h := List.all_eq_true.mp hc0 (idx - 0) (List.mem_range.mpr (by omega))
      have heq : 0 + (idx - 0) = idx := by omega
      rwa [heq] at h
    by_cases hb1 : idx < 40
    · have h := List.all_eq_true.mp hc1 (idx - 20) (List.mem_range.mpr (by omega))
      have heq : 20 + (idx - 20) = idx := by omega
      rwa [heq] at h
    by_cases hb2 : idx < 60
    · have h := List.all_eq_true.mp hc2 (idx - 40) (List.mem_range.mpr (by omega))
      have heq : 40 + (idx - 40) = idx := by omega
      rwa [heq] at h
    by_cases hb3 : idx < 80
    · have h := List.all_eq_true.mp hc3 (idx - 60) (List.mem_range.mpr (by omega))
      have heq : 60 + (idx - 60) = idx := by omega
      rwa [heq] at h
    by_cases hb4 : idx < 100
    · have h := List.all_eq_true.mp hc4 (idx - 80) (List.mem_range.mpr (by omega))
      have heq : 80 + (idx - 80) = idx := by omega
      rwa [heq] at h
    by_cases hb5 : idx < 120
    · have h := List.all_eq_true.mp hc5 (idx - 100) (List.mem_range.mpr (by omega))
      have heq : 100 + (idx - 100) = idx := by omega
      rwa [heq] at h
    by_cases hb6 : idx < 140
    · have h := List.all_eq_true.mp hc6 (idx - 120) (List.mem_range.mpr (by omega))
      have heq : 120 + (idx - 120) = idx := by omega
      rwa [heq] at h
    by_cases hb7 : idx < 160
    · have h := List.all_eq_true.mp hc7 (idx - 140) (List.mem_range.mpr (by omega))
      have heq : 140 + (idx - 140) = idx := by omega
      rwa [heq] at h
    by_cases hb8 : idx < 180
    · have h := List.all_eq_true.mp hc8 (idx - 160) (List.mem_range.mpr (by omega))
      have heq : 160 + (idx - 160) = idx := by omega
      rwa [heq] at h
    by_cases hb9 : idx < 200
    · have h := List.all_eq_true.mp hc9 (idx - 180) (List.mem_range.mpr (by omega))
      have heq : 180 + (idx - 180) = idx := by omega
      rwa [heq] at h
    by_cases hb10 : idx < 220
    · have h := List.all_eq_true.mp hc10 (idx - 200) (List.mem_range.mpr (by omega))
      have heq : 200 + (idx - 200) = idx := by omega
      rwa [heq] at h
    by_cases hb11 : idx < 240
    · have h := List.all_eq_true.mp hc11 (idx - 220) (List.mem_range.mpr (by omega))
      have heq : 220 + (idx - 220) = idx := by omega
      rwa [heq] at h
    · have h := List.all_eq_true.mp hc12 (idx - 240) (List.mem_range.mpr (by omega))
      have heq : 240 + (idx - 240) = idx := by omega
      rwa [heq] at h
  intro q hq f hf
  obtain ⟨idx, hidx, hqeq⟩ := List.mem_iff_getElem.mp hq
  have hget : qTbl_12.getD idx (0, 0, 0) = q := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; simpa using hqeq
  have h1 := hall idx hidx
  dsimp only at h1; rw [hget, ← hf] at h1
  exact exactMaxT_le_of_fMask 13 1 f q.2.1 q.2.2 dfByW_12_1 dfSByW_12_1 covW_12_1 h1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma same_all_ok :
    ∀ i : ℕ, i < sameList_12.length →
      let p := sameList_12.getD i (1, 0, 0, 0, 0, [])
      checkSameTradeTable 12 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = true := by
  have hall : sameList_12.all (fun p => p.1 == 1 && checkSameViaQ 12 1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 qTbl_12 p.2.2.2.2.2) = true := by decide +kernel
  intro i hi
  have hget : sameList_12.getD i (1, 0, 0, 0, 0, []) = sameList_12[i] := by
    simp [List.getD_eq_getElem?_getD, hi]
  dsimp only; rw [hget]
  have h1 := List.all_eq_true.mp hall sameList_12[i] (List.getElem_mem hi)
  rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨hd, hq⟩
  have hd1 : sameList_12[i].1 = 1 := beq_iff_eq.mp hd
  rw [hd1]
  exact checkSame_of_qLookup 12 1 _ _ _ _ qTbl_12 _ q_all_ok hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma opp_all_ok :
    ∀ i : ℕ, i < oppList_12.length →
      let p := oppList_12.getD i (1, 0, 0, 0, 0, false, [])
      checkOppTradeTable 12 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 = true := by
  have hall : oppList_12.all (fun p => p.1 == 1 && checkOppViaQ 12 1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 qTbl_12 p.2.2.2.2.2.2) = true := by decide +kernel
  intro i hi
  have hget : oppList_12.getD i (1, 0, 0, 0, 0, false, []) = oppList_12[i] := by
    simp [List.getD_eq_getElem?_getD, hi]
  dsimp only; rw [hget]
  have h1 := List.all_eq_true.mp hall oppList_12[i] (List.getElem_mem hi)
  rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨hd, hq⟩
  have hd1 : oppList_12[i].1 = 1 := beq_iff_eq.mp hd
  rw [hd1]
  exact checkOpp_of_qLookup 12 1 _ _ _ _ _ qTbl_12 _ q_all_ok hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma ch3_all_ok :
    ∀ i : ℕ, i < ch3List_12.length →
      let p := ch3List_12.getD i (1, 0, [])
      checkCherry3ConnTable 12 p.1 p.2.1 p.2.2 = true := by
  have hall : ch3List_12.all (fun p => p.1 == 1 && checkCh3ViaQ 12 1 p.2.1 qTbl_12 p.2.2) = true := by decide +kernel
  intro i hi
  have hget : ch3List_12.getD i (1, 0, []) = ch3List_12[i] := by
    simp [List.getD_eq_getElem?_getD, hi]
  dsimp only; rw [hget]
  have h1 := List.all_eq_true.mp hall ch3List_12[i] (List.getElem_mem hi)
  rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨hd, hq⟩
  have hd1 : ch3List_12[i].1 = 1 := beq_iff_eq.mp hd
  rw [hd1]
  exact checkCh3_of_qLookup 12 1 _ qTbl_12 _ q_all_ok hq

end H12R1TT_12

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 :=
  ⟨H12R1TT_12.same_all_ok, H12R1TT_12.opp_all_ok, H12R1TT_12.ch3_all_ok⟩
