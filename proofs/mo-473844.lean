import OMAStatements.S_mo_473844

open OMA.S_mo_473844 OMA.S_mo_473844.Mark
open scoped commutatorElement

private theorem old_nodup (n : ℕ) : (oldBoundary n).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, List.nodup_flatMap.mpr ⟨?_, ?_⟩⟩
  · simp [List.mem_flatMap, feet]
  · intro i _
    simp [feet]
  · refine List.Pairwise.imp ?_ (List.nodup_range (n := n))
    intro i j hij
    change i ≠ j at hij
    change (feet i).Disjoint (feet j)
    simp [feet, List.disjoint_left, hij]

-- 包括末尾到基点的那一步，原边界的每一段都由循环置换给出。
private theorem rotation_chain (a : Mark) (l : List Mark) (h : (a :: l).Nodup) :
    List.IsChain (fun x y => (a :: l).formPerm x = y) ((a :: l) ++ [a]) := by
  refine List.isChain_append.mpr ⟨?_, .singleton _, ?_⟩
  · exact List.isChain_iff_getElem.mpr fun i hi => List.formPerm_apply_lt_getElem _ h i hi
  · intro x hx y hy
    obtain ⟨_, rfl⟩ := List.mem_getLast?_eq_getLast hx
    have : a = y := by simpa using hy
    subst y
    exact List.formPerm_apply_getLast a l

private def crossings (i : ℕ) : List Mark := [cPos i, bPos i, cNeg i, bNeg i]

-- 允许尾段的入口 x 变化。每块的三段内部边界按相反次序使用，
-- 最后从 bNeg 越过带子到达 bPos，刚好接上原来的尾段。
private theorem cross_chain (R : Mark → Mark → Prop) (s : List ℕ) (x : Mark)
    (h : List.IsChain R (mate x :: (s.flatMap feet ++ [base]))) :
    List.IsChain (fun u v => R (mate u) v) (x :: (s.flatMap crossings ++ [base])) := by
  induction s generalizing x with
  | nil => exact List.isChain_pair.mpr (List.isChain_pair.mp h)
  | cons i s ih =>
    simp only [List.flatMap_cons, feet, crossings, List.cons_append, List.nil_append,
      List.isChain_cons_cons] at h ⊢
    obtain ⟨enter, h₁, h₂, h₃, rest⟩ := h
    exact ⟨enter, h₃, h₂, h₁, ih (bNeg i) rest⟩

private theorem read_chain (g : Mark → Mark) (l : List Mark) (x z : Mark)
    (h : List.IsChain (fun u v => g u = v) (x :: (l ++ [z]))) :
    List.iterate g x (l.length + 1) = x :: l ∧ g^[l.length + 1] x = z := by
  induction l generalizing x with
  | nil =>
    simp only [List.nil_append, List.isChain_pair] at h
    exact ⟨rfl, h⟩
  | cons y l ih =>
    rw [List.cons_append, List.isChain_cons_cons] at h
    obtain ⟨rfl, tail⟩ := h
    obtain ⟨path, last⟩ := ih _ tail
    exact ⟨congrArg (List.cons x) path, last⟩

private theorem crossings_length (s : List ℕ) : (s.flatMap crossings).length = 4 * s.length := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [crossings, ih, Nat.mul_succ]

private theorem trace_boundary (n : ℕ) :
    tour n = base :: (List.range n).flatMap crossings ∧ (step n)^[4 * n + 1] base = base := by
  have before := rotation_chain base ((List.range n).flatMap feet) (old_nodup n)
  have after := cross_chain (fun u v => (oldBoundary n).formPerm u = v)
    (List.range n) base before
  have traced := read_chain (step n) ((List.range n).flatMap crossings) base base after
  rw [crossings_length, List.length_range] at traced
  exact traced

private theorem crossing_product {G : Type} [Group G] (f : G) (c b : ℕ → G) (s : List ℕ) :
    ((s.flatMap crossings).map (label f c b)).prod = (s.map fun i => ⁅c i, b i⁆).prod := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [crossings, label, ih, commutatorElement_def, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_473844.main := by
  intro n
  obtain ⟨path, closed⟩ := trace_boundary n
  have hp : (tour n).Perm (oldBoundary n) := by
    rw [path]
    refine List.Perm.cons base (List.Perm.flatMap_left _ ?_)
    intro i _
    exact List.Perm.cons (cPos i) (List.reverse_perm [bNeg i, cNeg i, bPos i])
  refine ⟨hp.nodup_iff.mpr (old_nodup n), hp, closed, ?_, ?_⟩
  · rw [(trace_boundary (n + 1)).1, path, List.range_succ, List.flatMap_append]
    simp [crossings]
  · intro G _ f c b
    rw [path, List.map_cons, List.prod_cons, crossing_product]
    rfl
