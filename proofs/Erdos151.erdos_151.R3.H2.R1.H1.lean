import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1

/- A unique common neighbour of 0 and v gives a forbidden cover.
Consequently every vertex outside the closed neighbourhood of 0
must receive at least two of its at most 48 outgoing edges.
This forces order at most 33. The certified 35-vertex Ramsey example
below then contradicts the asserted jump to 9. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H1.lean#L6-L23 (via LTS Wiki)
open Finset SimpleGraph
open scoped Classical

namespace Erdos151RamseyQuarter

private def Witness (n cap : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
    ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ cap

private theorem Witness.upper {n cap : ℕ} (h : Witness n cap) : Erdos151.H n ≤ cap := by
  obtain ⟨G, hG, hcap⟩ := h
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, fun F _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  · intro k hk
    obtain ⟨s, hs⟩ := hk G hG
    simpa only [hs.card_eq] using hcap s hs.isIndepSet

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H1.lean#L29-L40 (via LTS Wiki)
private theorem Witness.restrict {m n cap : ℕ} (h : Witness n cap) (hmn : m ≤ n) :
    Witness m cap := by
  obtain ⟨G, hG, hcap⟩ := h
  let e := Fin.castLEEmb hmn
  refine ⟨G.comap e, hG.comap (SimpleGraph.Embedding.comap e G).isContained, ?_⟩
  intro s hs
  have hind : G.IsIndepSet ((s.map e : Finset (Fin n)) : Set (Fin n)) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hs hu hv (fun h => hxy (congrArg e h))
  simpa only [Finset.card_map] using hcap (s.map e) hind
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H1.lean#L78-L190 (via LTS Wiki)
private def edge (rows : Array Nat) (i j : ℕ) : Bool := (rows.getD i 0).testBit j

private def valid (rows : Array Nat) (n : ℕ) : Bool :=
  (List.range n).all fun i =>
    !edge rows i i && (List.range n).all fun j =>
      (edge rows i j == edge rows j i) &&
      (!edge rows i j || (rows.getD i 0 &&& rows.getD j 0) == 0)


private def bounded (adj : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, cap, xs => decide (xs.length ≤ cap)
  | fuel + 1, cap, xs =>
    if xs.length ≤ cap then true else
      match cap, xs with
      | k + 1, x :: tail =>
        bounded adj fuel (k + 1) tail && bounded adj fuel k (tail.filter fun y => !adj x y)
      | _, _ => false

private theorem bounded_sound (adj : ℕ → ℕ → Bool) (fuel cap : ℕ) (xs : List ℕ)
    (s : Finset ℕ) (checked : bounded adj fuel cap xs = true)
    (mem : ∀ x ∈ s, x ∈ xs) (ind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y = false) :
    s.card ≤ cap := by
  have size_bound {t : Finset ℕ} {ys : List ℕ} (incl : ∀ x ∈ t, x ∈ ys) :
      t.card ≤ ys.length := by
    exact (Finset.card_le_card (show t ⊆ ys.toFinset from fun _ hx => by simpa using incl _ hx)).trans
      ys.toFinset_card_le
  induction fuel generalizing cap xs s with
  | zero => exact (size_bound mem).trans (by simpa [bounded] using checked)
  | succ fuel ih =>
    by_cases short : xs.length ≤ cap
    · exact (size_bound mem).trans short
    cases xs with
    | nil => simp at short
    | cons x tail =>
      cases cap with
      | zero => simp [bounded] at checked
      | succ k =>
        have both : bounded adj fuel (k + 1) tail = true ∧
            bounded adj fuel k (tail.filter fun y => !adj x y) = true := by
          have long : ¬ tail.length ≤ k := by simpa using short
          simpa [bounded, long] using checked
        by_cases hx : x ∈ s
        · have hsmall : (s.erase x).card ≤ k := by
            apply ih k _ (s.erase x) both.2
            · intro y hy
              obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
              exact List.mem_filter.mpr ⟨(List.mem_cons.mp (mem y hyS)).resolve_left hyx,
                by simp [ind x hx y hyS hyx.symm]⟩
            · intro y hy z hz hyz
              exact ind y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz
          have := Finset.card_erase_add_one hx
          omega
        · apply ih (k + 1) tail s both.1 _ ind
          intro y hy
          exact (List.mem_cons.mp (mem y hy)).resolve_left (fun he => hx (he ▸ hy))

private def laterNonneighbors (rows : Array Nat) (n i : ℕ) : List ℕ :=
  (List.range n).filter fun j => decide (i < j) && !edge rows i j

private theorem of_rows (rows : Array Nat) (n cap : ℕ) (hv : valid rows n = true)
    (checks : ∀ i : Fin n, bounded (edge rows) n cap (laterNonneighbors rows n i) = true) :
    Witness n (cap + 1) := by
  have hrow (i : Fin n) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hv i.val (List.mem_range.mpr i.isLt))
  have hpair (i j : Fin n) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (hrow i).2 j.val (List.mem_range.mpr j.isLt))
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => edge rows i j = true
      symm := ⟨fun i j h => (beq_iff_eq.mp (hpair i j).1).symm.trans h⟩
      loopless := ⟨fun i h => by simpa [h] using (hrow i).1⟩ }
  refine ⟨G, ?_, ?_⟩
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    change edge rows a b = true at hab
    have hzero : rows.getD a.val 0 &&& rows.getD b.val 0 = 0 := by
      simpa [hab] using (hpair a b).2
    have hbit : (rows.getD a.val 0 &&& rows.getD b.val 0).testBit c.val = true := by
      rw [Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨hac, hbc⟩
    rw [hzero] at hbit
    simp at hbit
  · intro s hs
    let t := s.map ⟨Fin.val, Fin.val_injective⟩
    have hcards : t.card = s.card := Finset.card_map _
    by_cases ht : t.Nonempty
    · let i := t.min' ht
      have hi : i ∈ t := t.min'_mem ht
      obtain ⟨a, ha, hea⟩ := Finset.mem_map.mp hi
      change a.val = i at hea
      have hind : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → edge rows x y = false := by
        intro x hx y hy hxy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
        exact Bool.eq_false_iff.mpr (hs hu hv (fun h => hxy (congrArg Fin.val h)))
      have hsmall : (t.erase i).card ≤ cap := by
        apply bounded_sound (edge rows) n cap (laterNonneighbors rows n a)
          (t.erase i) (checks a)
        · intro j hj
          obtain ⟨hne, hjt⟩ := Finset.mem_erase.mp hj
          have hlt : i < j := lt_of_le_of_ne (t.min'_le j hjt) hne.symm
          have hnot := hind i hi j hjt hne.symm
          obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hjt
          change i < b.val at hlt
          change edge rows i b.val = false at hnot
          exact List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt, by simp [hea, hlt, hnot]⟩
        · intro x hx y hy hxy
          exact hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      have heq := Finset.card_erase_add_one hi
      omega
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp ht
      rw [hempty, Finset.card_empty] at hcards
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H1.lean#L205-L211 (via LTS Wiki)
private def rowsThirtyFive : Array Nat := #[
  17465673858, 571609349, 1143218698, 2286437396, 4572874792, 9145749584, 18291499168,
  2223259969, 4446519938, 8893039876, 17786079752, 1212421137, 2424842274, 4849684548,
  9699369096, 19398738192, 4437738017, 8875476034, 17750952068, 1142165769, 2284331538,
  4568663076, 9137326152, 18274652304, 2189566241, 4379132482, 8758264964, 17516529928,
  673321489, 1346642978, 2693285956, 5386571912, 10773143824, 21546287648, 8732836929]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/proofs/Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R3.H1.lean#L245-L250 (via LTS Wiki)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem thirtyFive : Witness 35 8 := by
  apply of_rows rowsThirtyFive 35 7 (by rfl)
  intro i
  fin_cases i <;> decide +kernel

end Erdos151RamseyQuarter

/-- In the proposed obstruction a vertex outside the closed neighbourhood
of zero is reached through at least two neighbours of zero. -/
theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1.H1 := by
  intro m G _ _ h9 _ hdiam cover deg _ links
  let N (u : Fin (m+1)) := univ.filter (G.Adj u)
  have memN (x y) : y ∈ N x ↔ G.Adj x y := by simp [N]
  have sz (u) : (N u).card = 8 := deg u
  have outside (u v x) (ux : G.Adj u x) (vx : ¬ G.Adj v x) :
      ∃ y, G.Adj v y ∧ ¬ G.Adj u y ∧ G.Adj x y := by
    by_contra! none
    let C := (N u \ N v).erase x
    have small := cover u v C (by
      intro a b ua va vb ub ab
      left
      by_cases e : a = x
      · subst a
        exact (none b vb ub ab).elim
      exact mem_erase.mpr ⟨e, mem_sdiff.mpr ⟨(memN _ _).mpr ua, fun h => va ((memN _ _).mp h)⟩⟩)
    have sub : insert x (N v) ⊆ univ.filter (fun a => (G.Adj u a ∨ G.Adj v a) ∧ a ∉ C) := by
      intro a ha
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rcases mem_insert.mp ha with rfl | hv
      · exact ⟨Or.inl ux, notMem_erase _ _⟩
      · exact ⟨Or.inr ((memN _ _).mp hv), fun q => (mem_sdiff.mp (mem_erase.mp q).2).2 hv⟩
    have big := card_le_card sub
    rw [card_insert_of_notMem (fun h => vx ((memN _ _).mp h)), sz] at big
    omega
  let B := insert 0 (N 0)
  let W := univ \ B
  have z0 : 0 ∉ N 0 := fun h => (G.loopless.irrefl 0) ((memN _ _).mp h)
  have Bsize : B.card = 9 := by rw [card_insert_of_notMem z0, sz]
  have twice (v) (hv : v ∈ W) : 2 ≤ ((N 0).filter fun x => G.Adj x v).card := by
    have out := (mem_sdiff.mp hv).2
    have nv : ¬ G.Adj 0 v := fun h => out (mem_insert_of_mem ((memN _ _).mpr h))
    obtain ⟨w, hw, vw⟩ := hdiam 0 v (fun h => out (h ▸ mem_insert_self 0 (N 0))) nv
    obtain ⟨u, hu, wu⟩ := (links 0).1 w ((memN _ _).mpr hw)
    obtain ⟨y, vy, uy, hy⟩ := outside u v 0 ((memN 0 u).mp hu).symm (fun h => nv h.symm)
    have ne : w ≠ y := fun e => uy (e ▸ wu.symm)
    have sub : ({w,y} : Finset (Fin (m+1))) ⊆ (N 0).filter fun x => G.Adj x v := by
      intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact mem_filter.mpr ⟨(memN _ _).mpr hw, vw.symm⟩
      · obtain rfl := mem_singleton.mp h
        exact mem_filter.mpr ⟨(memN _ _).mpr hy, vy.symm⟩
    exact (card_pair ne).symm.le.trans (card_le_card sub)
  have six (w) (hw : w ∈ N 0) : (W.filter (G.Adj w)).card ≤ 6 := by
    obtain ⟨y, hy, wy⟩ := (links 0).1 w hw
    have sub : ({0,y} : Finset (Fin (m+1))) ⊆ N w ∩ B := by
      intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact mem_inter.mpr ⟨(memN _ _).mpr ((memN _ _).mp hw).symm, mem_insert_self _ _⟩
      · obtain rfl := mem_singleton.mp h
        exact mem_inter.mpr ⟨(memN _ _).mpr wy, mem_insert_of_mem hy⟩
    have inter := card_le_card sub
    rw [card_pair (show 0 ≠ y from fun h => z0 (h.symm ▸ hy))] at inter
    have partition := card_sdiff_add_card_inter (N w) B
    rw [sz] at partition
    have eq : W.filter (G.Adj w) = N w \ B := by
      ext v
      simp [N, W, and_comm]
    rw [eq]
    omega
  have bound : W.card * 2 ≤ 8 * 6 := by
    calc
      W.card * 2 = ∑ _v ∈ W, (2 : ℕ) := by simp
      _ ≤ ∑ v ∈ W, ((N 0).filter (fun x => G.Adj x v)).card := sum_le_sum twice
      _ = ∑ x ∈ N 0, (W.filter (G.Adj x)).card := by
        simp only [Finset.card_filter]
        rw [sum_comm]
      _ ≤ ∑ _x ∈ N 0, (6 : ℕ) := sum_le_sum six
      _ = 8 * 6 := by simp [sz]
  have size : W.card = m + 1 - B.card := by simp [W, card_sdiff_of_subset (subset_univ _)]
  have small : m + 1 ≤ 35 := by omega
  have impossible := (Erdos151RamseyQuarter.thirtyFive.restrict small).upper
  omega
