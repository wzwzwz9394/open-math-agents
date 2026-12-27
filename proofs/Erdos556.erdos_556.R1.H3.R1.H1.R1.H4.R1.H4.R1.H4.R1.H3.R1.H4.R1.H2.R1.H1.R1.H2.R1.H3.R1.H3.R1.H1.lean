import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1

namespace H12R1TT_13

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

private def sameList_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) :=
  [(1, 6, 1, 1, 1, [6, 6, 6, 6, 6, 5, 4]), (1, 6, 2, 1, 1, [6, 6, 6, 6, 6, 4, 4]), (1, 6, 3, 1, 1, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 4, 1, 1, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 5, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 6, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 7, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 8, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 1, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 10, 1, 1, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 11, 1, 1, [6, 1, 0, 0, 0, 0, 0]), (1, 6, 12, 1, 1, [6, 0, 0, 0, 0, 0, 0]), (1, 6, 1, 1, 2, [6, 6, 6, 6, 6, 5, 4]), (1, 6, 2, 1, 2, [6, 6, 6, 6, 6, 5, 4]), (1, 6, 2, 1, 3, [6, 6, 6, 6, 6, 5, 4]), (1, 6, 3, 1, 2, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 3, 1, 3, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 4, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 3, 1, 4, [6, 6, 6, 5, 4, 3, 2]), (1, 6, 4, 1, 3, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 5, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 1, 4, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 5, 1, 3, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 6, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 1, 5, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 5, 1, 4, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 6, 1, 3, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 2, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 5, 1, 5, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 6, 1, 4, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 3, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 8, 1, 2, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 5, 1, 6, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 6, 1, 5, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 4, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 8, 1, 3, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 2, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 6, 1, 6, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 5, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 8, 1, 4, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 3, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 10, 1, 2, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 1, 7, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 7, 1, 6, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 8, 1, 5, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 9, 1, 4, [6, 3, 2, 1, 0, 0, 0]), (1, 6, 10, 1, 3, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 11, 1, 2, [6, 1, 0, 0, 0, 0, 0]), (1, 6, 4, 1, 6, [6, 5, 4, 3, 2, 1, 0]), (1, 6, 4, 1, 7, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 4, 1, 8, [6, 5, 4, 4, 4, 1, 0]), (1, 6, 4, 1, 9, [6, 5, 4, 4, 4, 1, 0])]

private def oppList_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ × Bool × List ℕ) :=
  [(1, 6, 4, 2, 2, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 4, 2, 2, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 4, 2, 3, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 4, 2, 3, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 4, 2, 4, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 4, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 5, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 5, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 6, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 6, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 7, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 7, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 8, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 8, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 4, 2, 9, false, [6, 6, 5, 4, 4, 2, 1]), (1, 6, 4, 2, 9, true, [6, 6, 4, 3, 2, 1, 1]), (1, 6, 6, 2, 2, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 6, 2, 2, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 6, 2, 3, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 3, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 6, 2, 4, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 4, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 6, 2, 5, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 5, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 6, 2, 6, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 6, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 6, 2, 7, false, [6, 4, 4, 2, 2, 0, 0]), (1, 6, 6, 2, 7, true, [6, 4, 2, 1, 1, 0, 0]), (1, 6, 8, 2, 2, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 8, 2, 2, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 8, 2, 3, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 8, 2, 3, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 8, 2, 4, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 8, 2, 4, true, [6, 2, 2, 0, 0, 0, 0]), (1, 6, 8, 2, 5, false, [6, 4, 3, 2, 1, 0, 0]), (1, 6, 8, 2, 5, true, [6, 2, 2, 0, 0, 0, 0])]

private def ch3List_13 : List (ℕ × ℕ × List ℕ) :=
  [(1, 5, [6, 6, 6, 5, 4, 3, 2]), (1, 7, [6, 4, 2, 1, 1, 0, 0])]

private def TradeTables_13 : Prop :=
  (∀ i : ℕ, i < sameList_13.length →
    let p := sameList_13.getD i (1, 0, 0, 0, 0, [])
    checkSameTradeTable 13 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = true) ∧
  (∀ i : ℕ, i < oppList_13.length →
    let p := oppList_13.getD i (1, 0, 0, 0, 0, false, [])
    checkOppTradeTable 13 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 = true) ∧
  (∀ i : ℕ, i < ch3List_13.length →
    let p := ch3List_13.getD i (1, 0, [])
    checkCherry3ConnTable 13 p.1 p.2.1 p.2.2 = true)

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


private def df_13_1 : List (List ℕ) := [[0, 1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 19, 24, 25, 32, 33, 34, 35, 36, 38, 48, 49, 50, 51], [64, 65, 66, 67, 68, 70, 72, 73, 76, 96, 97, 98, 99, 100, 102, 128, 129, 130, 131, 132, 134, 136, 137, 140, 144], [145, 146, 147, 152, 153, 192, 193, 194, 195, 196, 198, 200, 201, 204, 256, 257, 258, 259, 260, 262, 264, 265, 268, 272, 273], [274, 275, 280, 281, 288, 289, 290, 291, 292, 294, 304, 305, 306, 307, 384, 385, 386, 387, 388, 390, 392, 393, 396, 400, 401], [402, 403, 408, 409, 512, 513, 514, 515, 516, 518, 520, 521, 524, 528, 529, 530, 531, 536, 537, 544, 545, 546, 547, 548, 550], [560, 561, 562, 563, 576, 577, 578, 579, 580, 582, 584, 585, 588, 608, 609, 610, 611, 612, 614, 768, 769, 770, 771, 772, 774], [776, 777, 780, 784, 785, 786, 787, 792, 793, 800, 801, 802, 803, 804, 806, 816, 817, 818, 819, 1024, 1025, 1026, 1027, 1028, 1030], [1032, 1033, 1036, 1040, 1041, 1042, 1043, 1048, 1049, 1056, 1057, 1058, 1059, 1060, 1062, 1072, 1073, 1074, 1075, 1088, 1089, 1090, 1091, 1092, 1094], [1096, 1097, 1100, 1120, 1121, 1122, 1123, 1124, 1126, 1152, 1153, 1154, 1155, 1156, 1158, 1160, 1161, 1164, 1168, 1169, 1170, 1171, 1176, 1177, 1216], [1217, 1218, 1219, 1220, 1222, 1224, 1225, 1228, 1536, 1537, 1538, 1539, 1540, 1542, 1544, 1545, 1548, 1552, 1553, 1554, 1555, 1560, 1561, 1568, 1569], [1570, 1571, 1572, 1574, 1584, 1585, 1586, 1587, 1600, 1601, 1602, 1603, 1604, 1606, 1608, 1609, 1612, 1632, 1633, 1634, 1635, 1636, 1638, 2048, 2049], [2050, 2051, 2052, 2054, 2056, 2057, 2060, 2064, 2065, 2066, 2067, 2072, 2073, 2080, 2081, 2082, 2083, 2084, 2086, 2096, 2097, 2098, 2099, 2112, 2113], [2114, 2115, 2116, 2118, 2120, 2121, 2124, 2144, 2145, 2146, 2147, 2148, 2150, 2176, 2177, 2178, 2179, 2180, 2182, 2184, 2185, 2188, 2192, 2193, 2194], [2195, 2200, 2201, 2240, 2241, 2242, 2243, 2244, 2246, 2248, 2249, 2252, 2304, 2305, 2306, 2307, 2308, 2310, 2312, 2313, 2316, 2320, 2321, 2322, 2323], [2328, 2329, 2336, 2337, 2338, 2339, 2340, 2342, 2352, 2353, 2354, 2355, 2432, 2433, 2434, 2435, 2436, 2438, 2440, 2441, 2444, 2448, 2449, 2450, 2451], [2456, 2457, 3072, 3073, 3074, 3075, 3076, 3078, 3080, 3081, 3084, 3088, 3089, 3090, 3091, 3096, 3097, 3104, 3105, 3106, 3107, 3108, 3110, 3120, 3121], [3122, 3123, 3136, 3137, 3138, 3139, 3140, 3142, 3144, 3145, 3148, 3168, 3169, 3170, 3171, 3172, 3174, 3200, 3201, 3202, 3203, 3204, 3206, 3208, 3209], [3212, 3216, 3217, 3218, 3219, 3224, 3225, 3264, 3265, 3266, 3267, 3268, 3270, 3272, 3273, 3276, 4096, 4098, 4100, 4102, 4104, 4108, 4112, 4114, 4120], [4128, 4130, 4132, 4134, 4144, 4146, 4160, 4162, 4164, 4166, 4168, 4172, 4192, 4194, 4196, 4198, 4224, 4226, 4228, 4230, 4232, 4236, 4240, 4242, 4248], [4288, 4290, 4292, 4294, 4296, 4300, 4352, 4354, 4356, 4358, 4360, 4364, 4368, 4370, 4376, 4384, 4386, 4388, 4390, 4400, 4402, 4480, 4482, 4484, 4486], [4488, 4492, 4496, 4498, 4504, 4608, 4610, 4612, 4614, 4616, 4620, 4624, 4626, 4632, 4640, 4642, 4644, 4646, 4656, 4658, 4672, 4674, 4676, 4678, 4680], [4684, 4704, 4706, 4708, 4710, 4864, 4866, 4868, 4870, 4872, 4876, 4880, 4882, 4888, 4896, 4898, 4900, 4902, 4912, 4914, 6144, 6146, 6148, 6150, 6152], [6156, 6160, 6162, 6168, 6176, 6178, 6180, 6182, 6192, 6194, 6208, 6210, 6212, 6214, 6216, 6220, 6240, 6242, 6244, 6246, 6272, 6274, 6276, 6278, 6280], [6284, 6288, 6290, 6296, 6336, 6338, 6340, 6342, 6344, 6348, 6400, 6402, 6404, 6406, 6408, 6412, 6416, 6418, 6424, 6432, 6434, 6436, 6438, 6448, 6450], [6528, 6530, 6532, 6534, 6536, 6540, 6544, 6546, 6552, 8192, 8193, 8196, 8200, 8201, 8204, 8208, 8209, 8216, 8217, 8224, 8225, 8228, 8240, 8241, 8256], [8257, 8260, 8264, 8265, 8268, 8288, 8289, 8292, 8320, 8321, 8324, 8328, 8329, 8332, 8336, 8337, 8344, 8345, 8384, 8385, 8388, 8392, 8393, 8396, 8448], [8449, 8452, 8456, 8457, 8460, 8464, 8465, 8472, 8473, 8480, 8481, 8484, 8496, 8497, 8576, 8577, 8580, 8584, 8585, 8588, 8592, 8593, 8600, 8601, 8704], [8705, 8708, 8712, 8713, 8716, 8720, 8721, 8728, 8729, 8736, 8737, 8740, 8752, 8753, 8768, 8769, 8772, 8776, 8777, 8780, 8800, 8801, 8804, 8960, 8961], [8964, 8968, 8969, 8972, 8976, 8977, 8984, 8985, 8992, 8993, 8996, 9008, 9009, 9216, 9217, 9220, 9224, 9225, 9228, 9232, 9233, 9240, 9241, 9248, 9249], [9252, 9264, 9265, 9280, 9281, 9284, 9288, 9289, 9292, 9312, 9313, 9316, 9344, 9345, 9348, 9352, 9353, 9356, 9360, 9361, 9368, 9369, 9408, 9409, 9412], [9416, 9417, 9420, 9728, 9729, 9732, 9736, 9737, 9740, 9744, 9745, 9752, 9753, 9760, 9761, 9764, 9776, 9777, 9792, 9793, 9796, 9800, 9801, 9804, 9824], [9825, 9828, 12288, 12292, 12296, 12300, 12304, 12312, 12320, 12324, 12336, 12352, 12356, 12360, 12364, 12384, 12388, 12416, 12420, 12424, 12428, 12432, 12440, 12480, 12484], [12488, 12492, 12544, 12548, 12552, 12556, 12560, 12568, 12576, 12580, 12592, 12672, 12676, 12680, 12684, 12688, 12696, 12800, 12804, 12808, 12812, 12816, 12824, 12832, 12836], [12848, 12864, 12868, 12872, 12876, 12896, 12900, 13056, 13060, 13064, 13068, 13072, 13080, 13088, 13092, 13104]]
private def dfByW_13_1 : List (List (List ℕ)) := [[[0]], [[1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192]], [[3, 6, 9, 12, 17, 18, 24, 33, 34, 36, 48, 65, 66, 68, 72, 96, 129, 130, 132, 136], [144, 192, 257, 258, 260, 264, 272, 288, 384, 513, 514, 516, 520, 528, 544, 576, 768, 1025, 1026, 1028], [1032, 1040, 1056, 1088, 1152, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 3072, 4098, 4100, 4104, 4112], [4128, 4160, 4224, 4352, 4608, 6144, 8193, 8196, 8200, 8208, 8224, 8256, 8320, 8448, 8704, 9216, 12288]], [[19, 25, 35, 38, 49, 50, 67, 70, 73, 76, 97, 98, 100, 131, 134, 137, 140, 145, 146, 152], [193, 194, 196, 200, 259, 262, 265, 268, 273, 274, 280, 289, 290, 292, 304, 385, 386, 388, 392, 400], [515, 518, 521, 524, 529, 530, 536, 545, 546, 548, 560, 577, 578, 580, 584, 608, 769, 770, 772, 776], [784, 800, 1027, 1030, 1033, 1036, 1041, 1042, 1048, 1057, 1058, 1060, 1072, 1089, 1090, 1092, 1096, 1120, 1153, 1154], [1156, 1160, 1168, 1216, 1537, 1538, 1540, 1544, 1552, 1568, 1600, 2051, 2054, 2057, 2060, 2065, 2066, 2072, 2081, 2082], [2084, 2096, 2113, 2114, 2116, 2120, 2144, 2177, 2178, 2180, 2184, 2192, 2240, 2305, 2306, 2308, 2312, 2320, 2336, 2432], [3073, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 4102, 4108, 4114, 4120, 4130, 4132, 4144, 4162, 4164, 4168, 4192, 4226], [4228, 4232, 4240, 4288, 4354, 4356, 4360, 4368, 4384, 4480, 4610, 4612, 4616, 4624, 4640, 4672, 4864, 6146, 6148, 6152], [6160, 6176, 6208, 6272, 6400, 8201, 8204, 8209, 8216, 8225, 8228, 8240, 8257, 8260, 8264, 8288, 8321, 8324, 8328, 8336], [8384, 8449, 8452, 8456, 8464, 8480, 8576, 8705, 8708, 8712, 8720, 8736, 8768, 8960, 9217, 9220, 9224, 9232, 9248, 9280], [9344, 9728, 12292, 12296, 12304, 12320, 12352, 12416, 12544, 12800]], [[51, 99, 102, 147, 153, 195, 198, 201, 204, 275, 281, 291, 294, 305, 306, 387, 390, 393, 396, 401], [402, 408, 531, 537, 547, 550, 561, 562, 579, 582, 585, 588, 609, 610, 612, 771, 774, 777, 780, 785], [786, 792, 801, 802, 804, 816, 1043, 1049, 1059, 1062, 1073, 1074, 1091, 1094, 1097, 1100, 1121, 1122, 1124, 1155], [1158, 1161, 1164, 1169, 1170, 1176, 1217, 1218, 1220, 1224, 1539, 1542, 1545, 1548, 1553, 1554, 1560, 1569, 1570, 1572], [1584, 1601, 1602, 1604, 1608, 1632, 2067, 2073, 2083, 2086, 2097, 2098, 2115, 2118, 2121, 2124, 2145, 2146, 2148, 2179], [2182, 2185, 2188, 2193, 2194, 2200, 2241, 2242, 2244, 2248, 2307, 2310, 2313, 2316, 2321, 2322, 2328, 2337, 2338, 2340], [2352, 2433, 2434, 2436, 2440, 2448, 3075, 3078, 3081, 3084, 3089, 3090, 3096, 3105, 3106, 3108, 3120, 3137, 3138, 3140], [3144, 3168, 3201, 3202, 3204, 3208, 3216, 3264, 4134, 4146, 4166, 4172, 4194, 4196, 4230, 4236, 4242, 4248, 4290, 4292], [4296, 4358, 4364, 4370, 4376, 4386, 4388, 4400, 4482, 4484, 4488, 4496, 4614, 4620, 4626, 4632, 4642, 4644, 4656, 4674], [4676, 4680, 4704, 4866, 4868, 4872, 4880, 4896, 6150, 6156, 6162, 6168, 6178, 6180, 6192, 6210, 6212, 6216, 6240, 6274], [6276, 6280, 6288, 6336, 6402, 6404, 6408, 6416, 6432, 6528, 8217, 8241, 8265, 8268, 8289, 8292, 8329, 8332, 8337, 8344], [8385, 8388, 8392, 8457, 8460, 8465, 8472, 8481, 8484, 8496, 8577, 8580, 8584, 8592, 8713, 8716, 8721, 8728, 8737, 8740], [8752, 8769, 8772, 8776, 8800, 8961, 8964, 8968, 8976, 8992, 9225, 9228, 9233, 9240, 9249, 9252, 9264, 9281, 9284, 9288], [9312, 9345, 9348, 9352, 9360, 9408, 9729, 9732, 9736, 9744, 9760, 9792, 12300, 12312, 12324, 12336, 12356, 12360, 12384, 12420], [12424, 12432, 12480, 12548, 12552, 12560, 12576, 12672, 12804, 12808, 12816, 12832, 12864, 13056]], [[307, 403, 409, 563, 611, 614, 787, 793, 803, 806, 817, 818, 1075, 1123, 1126, 1171, 1177, 1219, 1222, 1225], [1228, 1555, 1561, 1571, 1574, 1585, 1586, 1603, 1606, 1609, 1612, 1633, 1634, 1636, 2099, 2147, 2150, 2195, 2201, 2243], [2246, 2249, 2252, 2323, 2329, 2339, 2342, 2353, 2354, 2435, 2438, 2441, 2444, 2449, 2450, 2456, 3091, 3097, 3107, 3110], [3121, 3122, 3139, 3142, 3145, 3148, 3169, 3170, 3172, 3203, 3206, 3209, 3212, 3217, 3218, 3224, 3265, 3266, 3268, 3272], [4198, 4294, 4300, 4390, 4402, 4486, 4492, 4498, 4504, 4646, 4658, 4678, 4684, 4706, 4708, 4870, 4876, 4882, 4888, 4898], [4900, 4912, 6182, 6194, 6214, 6220, 6242, 6244, 6278, 6284, 6290, 6296, 6338, 6340, 6344, 6406, 6412, 6418, 6424, 6434], [6436, 6448, 6530, 6532, 6536, 6544, 8345, 8393, 8396, 8473, 8497, 8585, 8588, 8593, 8600, 8729, 8753, 8777, 8780, 8801], [8804, 8969, 8972, 8977, 8984, 8993, 8996, 9008, 9241, 9265, 9289, 9292, 9313, 9316, 9353, 9356, 9361, 9368, 9409, 9412], [9416, 9737, 9740, 9745, 9752, 9761, 9764, 9776, 9793, 9796, 9800, 9824, 12364, 12388, 12428, 12440, 12484, 12488, 12556, 12568], [12580, 12592, 12676, 12680, 12688, 12812, 12824, 12836, 12848, 12868, 12872, 12896, 13060, 13064, 13072, 13088]], [[819, 1587, 1635, 1638, 2355, 2451, 2457, 3123, 3171, 3174, 3219, 3225, 3267, 3270, 3273, 3276, 4710, 4902, 4914, 6246], [6342, 6348, 6438, 6450, 6534, 6540, 6546, 6552, 8601, 8985, 9009, 9369, 9417, 9420, 9753, 9777, 9801, 9804, 9825, 9828], [12492, 12684, 12696, 12876, 12900, 13068, 13080, 13092, 13104]]]
private def dfSByW_13_1 : List (List (List ℕ)) := [[[0]], [[1]], [[3, 9, 17, 33, 65, 129, 257, 513, 1025, 2049, 8193]], [[19, 25, 35, 49, 67, 73, 97, 131, 137, 145, 193, 259, 265, 273, 289, 385, 515, 521, 529, 545], [577, 769, 1027, 1033, 1041, 1057, 1089, 1153, 1537, 2051, 2057, 2065, 2081, 2113, 2177, 2305, 3073, 8201, 8209, 8225], [8257, 8321, 8449, 8705, 9217]], [[51, 99, 147, 153, 195, 201, 275, 281, 291, 305, 387, 393, 401, 531, 537, 547, 561, 579, 585, 609], [771, 777, 785, 801, 1043, 1049, 1059, 1073, 1091, 1097, 1121, 1155, 1161, 1169, 1217, 1539, 1545, 1553, 1569, 1601], [2067, 2073, 2083, 2097, 2115, 2121, 2145, 2179, 2185, 2193, 2241, 2307, 2313, 2321, 2337, 2433, 3075, 3081, 3089, 3105], [3137, 3201, 8217, 8241, 8265, 8289, 8329, 8337, 8385, 8457, 8465, 8481, 8577, 8713, 8721, 8737, 8769, 8961, 9225, 9233], [9249, 9281, 9345, 9729]], [[307, 403, 409, 563, 611, 787, 793, 803, 817, 1075, 1123, 1171, 1177, 1219, 1225, 1555, 1561, 1571, 1585, 1603], [1609, 1633, 2099, 2147, 2195, 2201, 2243, 2249, 2323, 2329, 2339, 2353, 2435, 2441, 2449, 3091, 3097, 3107, 3121, 3139], [3145, 3169, 3203, 3209, 3217, 3265, 8345, 8393, 8473, 8497, 8585, 8593, 8729, 8753, 8777, 8801, 8969, 8977, 8993, 9241], [9265, 9289, 9313, 9353, 9361, 9409, 9737, 9745, 9761, 9793]], [[819, 1587, 1635, 2355, 2451, 2457, 3123, 3171, 3219, 3225, 3267, 3273, 8601, 8985, 9009, 9369, 9417, 9753, 9777, 9801], [9825]]]
private def qTbl_13 : List (ℕ × ℕ × ℕ) := [(448, 3, 5), (448, 4, 4), (448, 5, 3), (448, 6, 2), (480, 2, 5), (480, 3, 4), (480, 4, 4), (480, 5, 2), (480, 6, 1), (864, 5, 5), (864, 6, 4), (960, 2, 5), (960, 3, 4), (960, 4, 4), (960, 5, 2), (960, 6, 1), (992, 1, 5), (992, 2, 4), (992, 3, 3), (992, 4, 2), (992, 5, 1), (992, 6, 0), (1008, 1, 4), (1008, 2, 4), (1008, 3, 2), (1008, 4, 2), (1008, 5, 0), (1008, 6, 0), (1040, 5, 5), (1040, 6, 4), (1584, 5, 5), (1584, 6, 4), (1904, 1, 5), (1904, 2, 4), (1904, 3, 4), (1904, 4, 4), (1904, 5, 1), (1904, 6, 0), (2016, 1, 4), (2016, 2, 4), (2016, 3, 2), (2016, 4, 2), (2016, 5, 0), (2016, 6, 0), (2032, 1, 4), (2032, 2, 4), (2032, 3, 2), (2032, 4, 2), (2032, 5, 0), (2032, 6, 0), (2040, 1, 4), (2040, 2, 3), (2040, 3, 2), (2040, 4, 1), (2040, 5, 0), (2040, 6, 0), (2056, 5, 5), (2056, 6, 4), (2504, 0, 6), (2504, 1, 6), (2504, 2, 6), (2504, 3, 5), (2504, 4, 4), (2504, 5, 3), (2504, 6, 2), (2532, 2, 4), (2532, 3, 3), (2532, 4, 2), (2532, 5, 1), (2532, 6, 1), (3048, 0, 6), (3048, 1, 4), (3048, 2, 2), (3048, 3, 1), (3048, 4, 1), (3048, 5, 0), (3048, 6, 0), (3060, 1, 4), (3060, 2, 2), (3060, 3, 1), (3060, 4, 1), (3060, 5, 0), (3060, 6, 0), (3096, 5, 4), (3096, 6, 4), (3640, 0, 6), (3640, 1, 5), (3640, 2, 4), (3640, 3, 4), (3640, 4, 4), (3640, 5, 1), (3640, 6, 0), (3900, 2, 4), (3900, 3, 3), (3900, 4, 2), (3900, 5, 1), (3900, 6, 1), (3960, 0, 6), (3960, 1, 4), (3960, 2, 2), (3960, 3, 1), (3960, 4, 1), (3960, 5, 0), (3960, 6, 0), (4080, 1, 4), (4080, 2, 3), (4080, 3, 2), (4080, 4, 1), (4080, 5, 0), (4080, 6, 0), (4088, 0, 6), (4088, 1, 3), (4088, 2, 2), (4088, 3, 1), (4088, 4, 0), (4088, 5, 0), (4088, 6, 0), (4092, 1, 2), (4092, 2, 2), (4092, 3, 0), (4092, 4, 0), (4092, 5, 0), (4092, 6, 0), (5064, 2, 4), (5064, 3, 3), (5064, 4, 2), (5064, 5, 1), (5064, 6, 1), (6120, 1, 4), (6120, 2, 2), (6120, 3, 1), (6120, 4, 1), (6120, 5, 0), (6120, 6, 0), (7196, 0, 6), (7196, 1, 6), (7196, 2, 6), (7196, 3, 5), (7196, 4, 4), (7196, 5, 3), (7196, 6, 2), (7710, 2, 4), (7710, 3, 3), (7710, 4, 2), (7710, 5, 1), (7710, 6, 1), (7740, 1, 5), (7740, 2, 4), (7740, 3, 4), (7740, 4, 4), (7740, 5, 1), (7740, 6, 0), (7800, 2, 4), (7800, 3, 3), (7800, 4, 2), (7800, 5, 1), (7800, 6, 1), (8060, 0, 6), (8060, 1, 4), (8060, 2, 2), (8060, 3, 1), (8060, 4, 1), (8060, 5, 0), (8060, 6, 0), (8184, 1, 2), (8184, 2, 2), (8184, 3, 0), (8184, 4, 0), (8184, 5, 0), (8184, 6, 0), (8188, 1, 2), (8188, 2, 2), (8188, 3, 0), (8188, 4, 0), (8188, 5, 0), (8188, 6, 0), (8190, 1, 2), (8190, 2, 2), (8190, 3, 0), (8190, 4, 0), (8190, 5, 0), (8190, 6, 0), (14350, 0, 6), (14350, 1, 6), (14350, 2, 6), (14350, 3, 5), (14350, 4, 4), (14350, 5, 3), (14350, 6, 2), (14351, 1, 5), (14351, 2, 4), (14351, 3, 4), (14351, 4, 4), (14351, 5, 1), (14351, 6, 0), (14367, 2, 4), (14367, 3, 3), (14367, 4, 2), (14367, 5, 1), (14367, 6, 1), (15375, 2, 4), (15375, 3, 3), (15375, 4, 2), (15375, 5, 1), (15375, 6, 1), (15390, 1, 5), (15390, 2, 4), (15390, 3, 4), (15390, 4, 4), (15390, 5, 1), (15390, 6, 0), (15420, 2, 4), (15420, 3, 3), (15420, 4, 2), (15420, 5, 1), (15420, 6, 1), (15934, 0, 6), (15934, 1, 4), (15934, 2, 2), (15934, 3, 1), (15934, 4, 1), (15934, 5, 0), (15934, 6, 0), (15935, 1, 4), (15935, 2, 4), (15935, 3, 2), (15935, 4, 2), (15935, 5, 0), (15935, 6, 0), (15999, 1, 4), (15999, 2, 2), (15999, 3, 1), (15999, 4, 1), (15999, 5, 0), (15999, 6, 0), (16191, 1, 4), (16191, 2, 2), (16191, 3, 1), (16191, 4, 1), (16191, 5, 0), (16191, 6, 0), (16254, 1, 4), (16254, 2, 4), (16254, 3, 2), (16254, 4, 2), (16254, 5, 0), (16254, 6, 0), (16255, 1, 4), (16255, 2, 4), (16255, 3, 2), (16255, 4, 2), (16255, 5, 0), (16255, 6, 0), (16380, 1, 2), (16380, 2, 2), (16380, 3, 0), (16380, 4, 0), (16380, 5, 0), (16380, 6, 0), (16382, 1, 1), (16382, 2, 0), (16382, 3, 0), (16382, 4, 0), (16382, 5, 0), (16382, 6, 0), (16383, 1, 0), (16383, 2, 0), (16383, 3, 0), (16383, 4, 0), (16383, 5, 0), (16383, 6, 0)]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
private lemma cov_13_1 : ∀ mk : ℕ, mk < 1 <<< 14 → isDfreeMask 14 1 mk = true → ∃ c ∈ df_13_1, mk ∈ c :=
  dfree_cover_of_tree 14 1 df_13_1 (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma covW_13_1 : ∀ mk : ℕ, mk < 1 <<< 14 → isDfreeMask 14 1 mk = true →
    (∃ ch ∈ dfByW_13_1.getD (popcntL 14 mk) [], mk ∈ ch) ∧
    ((popcntL 14 mk == 0 || (mk &&& 1 == 1)) = true → ∃ ch ∈ dfSByW_13_1.getD (popcntL 14 mk) [], mk ∈ ch) :=
  covByW_of_cov 14 1 df_13_1 dfByW_13_1 dfSByW_13_1 cov_13_1 (by decide +kernel)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private lemma q_all_ok :
    ∀ q ∈ qTbl_13, ∀ f : ℕ → Bool, forbToMask 14 f = q.1 → exactMaxT 14 1 f q.2.1 ≤ q.2.2 := by
  have hall : ∀ idx < qTbl_13.length,
      let q := qTbl_13.getD idx (0, 0, 0)
      checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1 = true := by
    intro idx hidx
    have hlen : qTbl_13.length = 271 := rfl
    rw [hlen] at hidx
    have hc0 : ((List.range 20).all fun j =>
        let q := qTbl_13.getD (0 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
    have hc1 : ((List.range 20).all fun j =>
        let q := qTbl_13.getD (20 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
    have hc2 : ((List.range 20).all fun j =>
        let q := qTbl_13.getD (40 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
    have hc3 : ((List.range 20).all fun j =>
        let q := qTbl_13.getD (60 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
    have hc4 : ((List.range 20).all fun j =>
        let q := qTbl_13.getD (80 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
    have hc5 : ((List.range 20).all fun j =>
        let q := qTbl_13.getD (100 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
    have hc6 : ((List.range 20).all fun j =>
        let q := qTbl_13.getD (120 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
    have hc7 : ((List.range 20).all fun j =>
        let q := qTbl_13.getD (140 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
    have hc8 : ((List.range 20).all fun j =>
        let q := qTbl_13.getD (160 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
    have hc9 : ((List.range 20).all fun j =>
        let q := qTbl_13.getD (180 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
    have hc10 : ((List.range 20).all fun j =>
        let q := qTbl_13.getD (200 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
    have hc11 : ((List.range 20).all fun j =>
        let q := qTbl_13.getD (220 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
    have hc12 : ((List.range 20).all fun j =>
        let q := qTbl_13.getD (240 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
    have hc13 : ((List.range 11).all fun j =>
        let q := qTbl_13.getD (260 + j) (0, 0, 0)
        checkExactMaxTByFMask 14 q.1 q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1) = true := by decide +kernel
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
    by_cases hb12 : idx < 260
    · have h := List.all_eq_true.mp hc12 (idx - 240) (List.mem_range.mpr (by omega))
      have heq : 240 + (idx - 240) = idx := by omega
      rwa [heq] at h
    · have h := List.all_eq_true.mp hc13 (idx - 260) (List.mem_range.mpr (by omega))
      have heq : 260 + (idx - 260) = idx := by omega
      rwa [heq] at h
  intro q hq f hf
  obtain ⟨idx, hidx, hqeq⟩ := List.mem_iff_getElem.mp hq
  have hget : qTbl_13.getD idx (0, 0, 0) = q := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; simpa using hqeq
  have h1 := hall idx hidx
  dsimp only at h1; rw [hget, ← hf] at h1
  exact exactMaxT_le_of_fMask 14 1 f q.2.1 q.2.2 dfByW_13_1 dfSByW_13_1 covW_13_1 h1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma same_all_ok :
    ∀ i : ℕ, i < sameList_13.length →
      let p := sameList_13.getD i (1, 0, 0, 0, 0, [])
      checkSameTradeTable 13 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = true := by
  have hall : sameList_13.all (fun p => p.1 == 1 && checkSameViaQ 13 1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 qTbl_13 p.2.2.2.2.2) = true := by decide +kernel
  intro i hi
  have hget : sameList_13.getD i (1, 0, 0, 0, 0, []) = sameList_13[i] := by
    simp [List.getD_eq_getElem?_getD, hi]
  dsimp only; rw [hget]
  have h1 := List.all_eq_true.mp hall sameList_13[i] (List.getElem_mem hi)
  rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨hd, hq⟩
  have hd1 : sameList_13[i].1 = 1 := beq_iff_eq.mp hd
  rw [hd1]
  exact checkSame_of_qLookup 13 1 _ _ _ _ qTbl_13 _ q_all_ok hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma opp_all_ok :
    ∀ i : ℕ, i < oppList_13.length →
      let p := oppList_13.getD i (1, 0, 0, 0, 0, false, [])
      checkOppTradeTable 13 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 = true := by
  have hall : oppList_13.all (fun p => p.1 == 1 && checkOppViaQ 13 1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 qTbl_13 p.2.2.2.2.2.2) = true := by decide +kernel
  intro i hi
  have hget : oppList_13.getD i (1, 0, 0, 0, 0, false, []) = oppList_13[i] := by
    simp [List.getD_eq_getElem?_getD, hi]
  dsimp only; rw [hget]
  have h1 := List.all_eq_true.mp hall oppList_13[i] (List.getElem_mem hi)
  rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨hd, hq⟩
  have hd1 : oppList_13[i].1 = 1 := beq_iff_eq.mp hd
  rw [hd1]
  exact checkOpp_of_qLookup 13 1 _ _ _ _ _ qTbl_13 _ q_all_ok hq

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma ch3_all_ok :
    ∀ i : ℕ, i < ch3List_13.length →
      let p := ch3List_13.getD i (1, 0, [])
      checkCherry3ConnTable 13 p.1 p.2.1 p.2.2 = true := by
  have hall : ch3List_13.all (fun p => p.1 == 1 && checkCh3ViaQ 13 1 p.2.1 qTbl_13 p.2.2) = true := by decide +kernel
  intro i hi
  have hget : ch3List_13.getD i (1, 0, []) = ch3List_13[i] := by
    simp [List.getD_eq_getElem?_getD, hi]
  dsimp only; rw [hget]
  have h1 := List.all_eq_true.mp hall ch3List_13[i] (List.getElem_mem hi)
  rcases Bool.and_eq_true _ _ |>.mp h1 with ⟨hd, hq⟩
  have hd1 : ch3List_13[i].1 = 1 := beq_iff_eq.mp hd
  rw [hd1]
  exact checkCh3_of_qLookup 13 1 _ qTbl_13 _ q_all_ok hq

end H12R1TT_13

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 :=
  ⟨H12R1TT_13.same_all_ok, H12R1TT_13.opp_all_ok, H12R1TT_13.ch3_all_ok⟩
