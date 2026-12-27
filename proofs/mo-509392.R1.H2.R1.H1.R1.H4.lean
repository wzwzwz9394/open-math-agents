import OMAReductions.R_mo_509392_R1_H2_R1_H1_R1

-- Credit: @bigdegenenergy
open OMA.S_mo_509392 OMA.R_mo_509392_R1_H2_R1_H1_R1
open scoped BigOperators Classical

namespace OMA.P_mo_509392_R1_H2_R1_H1_R1_H4
private def rowMate (m : Cell → Cell) (p : Cell) : Cell :=
  if (m p).1 = p.1 then m p else p

private def RowSafe (n : ℕ) (m : Cell → Cell) (r a b : ℕ) : Prop :=
  max a b < n ∧ ∀ c : ℕ, min a b ≤ c → c ≤ max a b →
    (m (r,c)).1 = r ∧ min a b ≤ (m (r,c)).2 ∧ (m (r,c)).2 ≤ max a b

private def RowCorridor (n : ℕ) (m : Cell → Cell) : Prop :=
  ∃ (r h : ℕ) (x : ℕ → ℕ), r+h ≤ n ∧
    n^2 ≤ 16 * (∑ i ∈ Finset.range h, (max (x i) (x (i+1)) + 1 - min (x i) (x (i+1)))) ∧
    (∀ i < h, RowSafe n (rowMate m) (r+i) (x i) (x (i+1))) ∧
    ∀ i < h, ∀ c, min (x i) (x (i+1)) ≤ c → c ≤ max (x i) (x (i+1)) →
      (m (r+i,c)).1 ≠ r+i →
      (0 < i ∧ c = x i ∧ m (r+i,c) = (r+(i-1),x i)) ∨
      (i+1 < h ∧ c = x (i+1) ∧ m (r+i,c) = (r+i+1,x (i+1)))

private theorem pair_infix (r a k j : ℕ) (hj : j + 1 < k) :
    [(r,a+j), (r,a+(j+1))] <:+: (List.range' a k).map (fun c => (r,c)) := by
  apply List.infix_iff_getElem?.mpr
  refine ⟨j, by simp; omega, ?_⟩
  intro i hi
  have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
  rcases hi' with rfl | rfl
  · rw [Nat.zero_add, List.getElem?_eq_getElem (by simp; omega)]
    simp
  · rw [List.getElem?_eq_getElem (by simp; omega)]
    simp [Nat.add_comm 1 j]

private theorem rowAscending {n r a b : ℕ} {m : Cell → Cell} (hm : packing n m)
    (hr : r < n) (hab : a ≤ b) (hb : b < n)
    (hclose : ∀ c : ℕ, a ≤ c → c ≤ b →
      (m (r,c)).1 = r ∧ a ≤ (m (r,c)).2 ∧ (m (r,c)).2 ≤ b) :
    ∃ l : List Cell, respectingPath n m l ∧ l.length = b+1-a ∧
      l.head? = some (r,a) ∧ l.getLast? = some (r,b) ∧
      (∀ p ∈ l, p.1 = r ∧ a ≤ p.2 ∧ p.2 ≤ b) := by
  let k := b+1-a
  let l := (List.range' a k).map (fun c => (r,c))
  have hk : 0 < k := by dsimp [k]; omega
  have hmem : ∀ p ∈ l, p.1 = r ∧ a ≤ p.2 ∧ p.2 ≤ b := by
    intro p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    have hh := List.mem_range'_1.mp hc
    dsimp [k] at hh
    exact ⟨rfl, hh.1, by omega⟩
  have hboard : ∀ p ∈ l, onBoard n p := by
    intro p hp
    obtain ⟨hp₁, _, hp₂⟩ := hmem p hp
    exact ⟨hp₁.symm ▸ hr, hp₂.trans_lt hb⟩
  refine ⟨l, ⟨hboard, ?_, ?_, ?_⟩, by simp [l,k], ?_, ?_, ?_⟩
  · exact (List.nodup_range').map (fun _ _ he => congrArg Prod.snd he)
  · rw [List.isChain_iff_getElem]
    intro j hj
    simp [l, adjacent]
    omega
  · intro p hp hne
    obtain ⟨hp₁, hpa, hpb⟩ := hmem p hp
    obtain ⟨s,c⟩ := p
    change s = r at hp₁
    subst s
    obtain ⟨hmr, hma, hmb⟩ := hclose c hpa hpb
    have ha := (hm _ (hboard _ hp)).2.2.resolve_left hne
    generalize hq : m (r,c) = q at hmr hma hmb ha ⊢
    obtain ⟨t,d⟩ := q
    change t = r at hmr
    subst t
    simp only [adjacent, true_and] at ha
    have hc : c+1 = d ∨ d+1 = c := by omega
    rcases hc with e | e
    · left
      have hh := pair_infix r a k (c-a) (by dsimp [k]; omega)
      have e₁ : a+(c-a) = c := by omega
      have e₂ : a+(c-a+1) = d := by omega
      simpa [l, e₁, e₂] using hh
    · right
      have hh := pair_infix r a k (d-a) (by dsimp [k]; omega)
      have e₁ : a+(d-a) = d := by omega
      have e₂ : a+(d-a+1) = c := by omega
      simpa [l, e₁, e₂] using hh
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa [l] using hk)]
    simp [l]
  · rw [List.getLast?_eq_getElem?]
    have hj : l.length-1 < l.length := by simpa [l] using (show k-1 < k by omega)
    rw [List.getElem?_eq_getElem hj]
    simp [l, k]
    omega
  · exact hmem

private theorem adjSymm {p q : Cell} (ha : adjacent p q) : adjacent q p := by
  unfold adjacent at *
  omega

private theorem reverseRespect {n : ℕ} {m : Cell → Cell} {l : List Cell}
    (hl : respectingPath n m l) : respectingPath n m l.reverse := by
  rcases hl with ⟨hb, hd, hc, he⟩
  refine ⟨fun p hp => hb p (List.mem_reverse.mp hp), List.nodup_reverse.mpr hd, ?_, ?_⟩
  · exact List.isChain_reverse.mpr (hc.imp fun _ _ h => adjSymm h)
  · intro p hp hn
    rcases he p (List.mem_reverse.mp hp) hn with h | h
    · exact Or.inr (by simpa using h.reverse)
    · exact Or.inl (by simpa using h.reverse)

private theorem rowEither {n r a b : ℕ} {m : Cell → Cell} (hm : packing n m)
    (hr : r < n) (hs : RowSafe n m r a b) :
    ∃ l : List Cell, respectingPath n m l ∧ l.length = max a b + 1 - min a b ∧
      l.head? = some (r,a) ∧ l.getLast? = some (r,b) ∧
      (∀ p ∈ l, p.1 = r ∧ min a b ≤ p.2 ∧ p.2 ≤ max a b) := by
  by_cases hab : a ≤ b
  · simpa [RowSafe, min_eq_left hab, max_eq_right hab] using
      rowAscending hm hr hab (by simpa [max_eq_right hab] using hs.1)
        (by simpa [min_eq_left hab, max_eq_right hab] using hs.2)
  · have hba : b ≤ a := by omega
    obtain ⟨l, hl, hlen, hh, ht, hrow⟩ := rowAscending hm hr hba
      (by simpa [max_eq_left hba] using hs.1)
      (by simpa [min_eq_right hba, max_eq_left hba] using hs.2)
    refine ⟨l.reverse, reverseRespect hl, ?_, by simpa using ht, by simpa using hh, ?_⟩
    · simpa [min_eq_right hba, max_eq_left hba] using hlen
    · simpa [min_eq_right hba, max_eq_left hba] using (fun p hp => hrow p (List.mem_reverse.mp hp) : ∀ p ∈ l.reverse, p.1 = r ∧ b ≤ p.2 ∧ p.2 ≤ a)

private theorem appendRespect {n : ℕ} {m : Cell → Cell} {l t : List Cell}
    (hl : respectingPath n m l) (ht : respectingPath n m t)
    (hd : l.Disjoint t)
    (hc : ∀ p ∈ l.getLast?, ∀ q ∈ t.head?, adjacent p q) :
    respectingPath n m (l ++ t) := by
  rcases hl with ⟨hlb, hld, hlc, hle⟩
  rcases ht with ⟨htb, htd, htc, hte⟩
  refine ⟨?_, hld.append htd hd, hlc.append htc hc, ?_⟩
  · intro p hp
    exact (List.mem_append.mp hp).elim (hlb p) (htb p)
  · intro p hp hn
    have lift {v : List Cell} (hv : v <:+: l ++ t) (hh : usesEdge p (m p) v) :
        usesEdge p (m p) (l ++ t) :=
      hh.elim (fun h => Or.inl (h.trans hv)) (fun h => Or.inr (h.trans hv))
    rcases List.mem_append.mp hp with hp | hp
    · exact lift (List.prefix_append l t).isInfix (hle p hp hn)
    · exact lift (List.suffix_append l t).isInfix (hte p hp hn)

private theorem seam {l t : List Cell} {p q : Cell}
    (hp : l.getLast? = some p) (hq : t.head? = some q) :
    usesEdge p q (l ++ t) := by
  obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp hp
  obtain ⟨post, rfl⟩ := List.head?_eq_some_iff.mp hq
  exact Or.inl ⟨pre, post, by simp⟩

private theorem extendUses {p q : Cell} {l t : List Cell}
    (hu : usesEdge p q l) (hi : l <:+: t) : usesEdge p q t :=
  hu.elim (fun h => Or.inl (h.trans hi)) (fun h => Or.inr (h.trans hi))

private theorem corridorList {n : ℕ} {m : Cell → Cell} (hm : packing n m)
    (h : ℕ) (r : ℕ) (x : ℕ → ℕ) (hr : r+h ≤ n)
    (hs : ∀ i < h, RowSafe n m (r+i) (x i) (x (i+1))) :
    ∃ l : List Cell, respectingPath n m l ∧
      l.length = (∑ i ∈ Finset.range h, (max (x i) (x (i+1)) + 1 - min (x i) (x (i+1)))) ∧
      (0 < h → l.head? = some (r,x 0)) ∧
      (∀ p ∈ l, ∃ i < h, p.1 = r+i ∧ min (x i) (x (i+1)) ≤ p.2 ∧
        p.2 ≤ max (x i) (x (i+1))) ∧
      (∀ i, i+1 < h → usesEdge (r+i,x (i+1)) (r+i+1,x (i+1)) l) := by
  induction h generalizing r x with
  | zero => exact ⟨[], by simp [respectingPath], by simp, by simp, by simp, by simp⟩
  | succ h ih =>
    obtain ⟨l, hl, hlen, hhead, hlast, hrow⟩ :=
      rowEither hm (by omega : r < n) (by simpa using hs 0 (by omega))
    obtain ⟨t, ht, htlen, hthead, htrow, hseam⟩ :=
      ih (r+1) (fun j => x (j+1)) (by omega) (by
        intro j hj
        have hh := hs (j+1) (by omega)
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hh)
    have hd : l.Disjoint t := by
      rw [List.disjoint_left]
      intro p hp hpt
      have hs₁ := (hrow p hp).1
      obtain ⟨j, _, hs₂, _, _⟩ := htrow p hpt
      omega
    have hc : ∀ p ∈ l.getLast?, ∀ q ∈ t.head?, adjacent p q := by
      intro p hp q hq
      have hp' : p = (r,x 1) := by simpa [hlast, eq_comm] using hp
      by_cases hh : 0 < h
      · have hq' : q = (r+1,x 1) := by simpa [hthead hh, eq_comm] using hq
        simp [hp', hq', adjacent]
      · have hnil : t = [] := by
          simpa [show h = 0 by omega] using htlen
        simp [hnil] at hq
    refine ⟨l ++ t, appendRespect hl ht hd hc, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, hlen, Finset.sum_range_succ']
      rw [htlen, Nat.add_comm]
    · intro _
      simp [hhead]
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact ⟨0, by omega, by simpa using hrow p hp⟩
      · obtain ⟨i, hi, h₀, h₁, h₂⟩ := htrow p hp
        exact ⟨i+1, by omega, by omega, h₁, h₂⟩
    · intro i hi
      cases i with
      | zero => simpa using seam hlast (hthead (by omega))
      | succ i =>
        have hh := extendUses (hseam i (by omega)) (List.suffix_append l t).isInfix
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using hh

private theorem rowMate_packing {n : ℕ} {m : Cell → Cell} (hm : packing n m) :
    packing n (rowMate m) := by
  intro p hp
  obtain ⟨hq, hi, ha⟩ := hm p hp
  by_cases hr : (m p).1 = p.1
  · have hs : (m (m p)).1 = (m p).1 := by rw [hi, hr]
    refine ⟨by simpa [rowMate, hr] using hq, ?_, by simpa [rowMate, hr] using ha⟩
    conv_lhs => rw [show rowMate m p = m p by simp [rowMate, hr]]
    simpa [rowMate, hs] using hi
  · simp [rowMate, hr, hp]

theorem rowCorridorPath {n : ℕ} {m : Cell → Cell} (hm : packing n m)
    (hs : RowCorridor n m) :
    ∃ l : List Cell, respectingPath n m l ∧ n^2 ≤ 16*l.length := by
  obtain ⟨r, h, x, hr, hn, hs, hjoin⟩ := hs
  obtain ⟨l, ⟨hb, hd, hc, hu⟩, hlen, _, hw, hseam⟩ :=
    corridorList (rowMate_packing hm) h r x hr hs
  refine ⟨l, ⟨hb, hd, hc, ?_⟩, by rw [hlen]; exact hn⟩
  intro p hp hne
  obtain ⟨i, hi, hrow, hlo, hhi⟩ := hw p hp
  obtain ⟨s,c⟩ := p
  change s = r+i at hrow
  subst s
  by_cases hh : (m (r+i,c)).1 = r+i
  · simpa only [rowMate, if_pos hh] using
      hu _ hp (by simpa only [rowMate, if_pos hh] using hne)
  · rcases hjoin i hi c hlo hhi hh with ⟨hi₀, hx, hmate⟩ | ⟨hi₁, hx, hmate⟩
    · have he := hseam (i-1) (by omega)
      have hi' : i-1+1 = i := by omega
      have hr' : r+(i-1)+1 = r+i := by omega
      rw [hmate, hx]
      simpa only [usesEdge, hi', hr'] using he.symm
    · rw [hmate, hx]
      exact hseam i hi₁

private theorem boardSwap {n : ℕ} {p : Cell} (hp : onBoard n p) :
    onBoard n p.swap := ⟨hp.2,hp.1⟩

private theorem adjSwap {p q : Cell} (h : adjacent p q) : adjacent p.swap q.swap :=
  Or.symm h

theorem finish : H4 := by
  intro n m hm h
  obtain ⟨b,r,h,x,hr,hsize,hbounds,hstep⟩ := h
  let t : Cell → Cell := if b then (fun p => (m p.swap).swap) else m
  have hrow : RowCorridor n t := by
    refine ⟨r,h,x,hr,hsize,?_,?_⟩
    · intro i hi
      refine ⟨hbounds i hi,?_⟩
      intro c hlo hhi
      rcases hstep i hi c hlo hhi with hh | ⟨hi₀,_,he⟩ | ⟨_,_,he⟩
      · change (t (r+i,c)).1 = r+i ∧ _ at hh
        simpa only [rowMate, if_pos hh.1] using hh
      · have hne : (t (r+i,c)).1 ≠ r+i := by
          change t (r+i,c) = _ at he
          rw [he]
          exact (show r+(i-1) ≠ r+i by omega)
        simp [rowMate,hne,hlo,hhi]
      · have hne : (t (r+i,c)).1 ≠ r+i := by
          change t (r+i,c) = _ at he
          rw [he]
          exact (show r+i+1 ≠ r+i by omega)
        simp [rowMate,hne,hlo,hhi]
    · intro i hi c hlo hhi hne
      exact (hstep i hi c hlo hhi).resolve_left (fun hh => hne hh.1)
  cases b
  · exact rowCorridorPath hm hrow
  · have ht : packing n t := by
      intro p hp
      obtain ⟨hb,hi,ha⟩ := hm p.swap (boardSwap hp)
      refine ⟨boardSwap hb,?_ ,?_⟩
      · simpa [t] using congrArg Prod.swap hi
      · exact ha.elim
          (fun he => Or.inl (by simpa [t] using congrArg Prod.swap he))
          (fun he => Or.inr (adjSwap he))
    obtain ⟨l,⟨hb,hd,hc,hu⟩,hl⟩ := rowCorridorPath ht hrow
    refine ⟨l.map Prod.swap, ⟨?_,?_,?_,?_⟩, by simpa using hl⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact boardSwap (hb q hq)
    · exact hd.map (fun _ _ he => by simpa using congrArg Prod.swap he)
    · exact List.isChain_map_of_isChain Prod.swap (fun _ _ he => adjSwap he) hc
    · intro p hp hne
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      have htq : t q ≠ q := by
        intro he
        exact hne (by simpa [t] using congrArg Prod.swap he)
      rcases hu q hq htq with he | he
      · exact Or.inl (by simpa [t] using he.map Prod.swap)
      · exact Or.inr (by simpa [t] using he.map Prod.swap)

end OMA.P_mo_509392_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_mo_509392_R1_H2_R1_H1_R1.H4 :=
  OMA.P_mo_509392_R1_H2_R1_H1_R1_H4.finish
