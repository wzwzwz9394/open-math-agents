import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1

import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3


namespace SignedShuffle

private def sign (n : ℕ) : ℤ := (-1) ^ n

private theorem sign_add (m n : ℕ) : sign (m + n) = sign m * sign n :=
  pow_add _ m n

private abbrev Terms (A : Type) := List (List A × ℤ)

private def prependTerm {A : Type} (a : A) (s : ℤ) (t : List A × ℤ) : List A × ℤ :=
  (a :: t.1, s * t.2)

private def scale {A : Type} (s : ℤ) (t : List A × ℤ) : List A × ℤ :=
  (t.1, s * t.2)

private theorem scale_fun {A : Type} (s : ℤ) :
    @scale A s = fun t => (t.1, s * t.2) := rfl

@[simp] private theorem scale_one {A : Type} : @scale A 1 = id := by
  funext t
  simp [scale]

private def sh {A : Type} (x y : List A) : Terms A :=
  match x, y with
  | [], y => [(y, 1)]
  | a :: x, [] => [(a :: x, 1)]
  | a :: x, b :: y =>
    (sh x (b :: y)).map (prependTerm a 1) ++
      (sh (a :: x) y).map (prependTerm b (sign (a :: x).length))
termination_by x.length + y.length
decreasing_by all_goals simp_wf

private theorem sh_nil_right {A : Type} (x : List A) : sh x [] = [(x, 1)] := by
  cases x <;> rw [sh]

private theorem length_mem {A : Type} (x y : List A) (t : List A × ℤ) (ht : t ∈ sh x y) :
    t.1.length = x.length + y.length := by
  generalize hn : x.length + y.length = n
  induction n using Nat.strong_induction_on generalizing x y t with
  | h n ih =>
    cases x with
    | nil =>
      rw [sh] at ht
      obtain rfl := List.mem_singleton.mp ht
      simpa using hn
    | cons a x =>
      cases y with
      | nil =>
        rw [sh] at ht
        obtain rfl := List.mem_singleton.mp ht
        simpa using hn
      | cons b y =>
        rw [sh] at ht
        rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
          have h := ih _ (by simp at hn ⊢; omega) x (b :: y) v hv rfl
          simp only [prependTerm, List.length_cons] at h hn ⊢
          omega
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
          have h := ih _ (by simp at hn ⊢; omega) (a :: x) y v hv rfl
          simp only [prependTerm, List.length_cons] at h hn ⊢
          omega

private def bindL {A : Type} (l : Terms A) (z : List A) : Terms A :=
  l.flatMap fun t => (sh t.1 z).map (scale t.2)

private def bindR {A : Type} (x : List A) (l : Terms A) : Terms A :=
  l.flatMap fun t => (sh x t.1).map (scale t.2)

private theorem bindL_append {A : Type} (l r : Terms A) (x : List A) :
    bindL (l ++ r) x = bindL l x ++ bindL r x := by simp [bindL]

private theorem bindR_append {A : Type} (x : List A) (l r : Terms A) :
    bindR x (l ++ r) = bindR x l ++ bindR x r := by simp [bindR]

private theorem bindL_cons {A : Type} (l : Terms A) (a b : A) (s : ℤ) (z : List A) (n : ℕ)
    (hl : ∀ t ∈ l, t.1.length = n) :
    (bindL (l.map (prependTerm a s)) (b :: z)).Perm
      ((bindL l (b :: z)).map (prependTerm a s) ++
        (bindL (l.map (prependTerm a s)) z).map (prependTerm b (sign (n + 1)))) := by
  simp only [bindL, List.flatMap_map, List.map_flatMap]
  refine (List.Perm.flatMap_left l (fun t ht => ?_)).trans (List.flatMap_append_perm l _ _).symm
  simp only [prependTerm, sh.eq_3, List.map_append, List.map_map]
  simp [Function.comp_def, prependTerm, scale_fun, hl t ht, mul_assoc, mul_left_comm, mul_comm]

private theorem bindR_cons {A : Type} (l : Terms A) (a b : A) (s : ℤ) (x : List A) :
    (bindR (a :: x) (l.map (prependTerm b s))).Perm
      ((bindR x (l.map (prependTerm b s))).map (prependTerm a 1) ++
        (bindR (a :: x) l).map (prependTerm b (s * sign (a :: x).length))) := by
  simp only [bindR, List.flatMap_map, List.map_flatMap]
  refine (List.Perm.flatMap_left l (fun t ht => ?_)).trans (List.flatMap_append_perm l _ _).symm
  simp only [prependTerm, sh.eq_3, List.map_append, List.map_map]
  simp [Function.comp_def, prependTerm, scale_fun, mul_assoc, mul_left_comm, mul_comm]

private theorem threeL {A : Type} (a b c : A) (x y z : List A) :
    (bindL (sh (a :: x) (b :: y)) (c :: z)).Perm
      ((bindL (sh x (b :: y)) (c :: z)).map (prependTerm a 1) ++
       (bindL (sh (a :: x) y) (c :: z)).map (prependTerm b (sign (a :: x).length)) ++
       (bindL (sh (a :: x) (b :: y)) z).map
         (prependTerm c (sign ((a :: x).length + (b :: y).length)))) := by
  rw [sh.eq_3 a x b y, bindL_append, bindL_append, List.map_append]
  have ha := bindL_cons (sh x (b :: y)) a c 1 z _ (length_mem x (b :: y))
  have hb := bindL_cons (sh (a :: x) y) b c (sign (a :: x).length) z _ (length_mem (a :: x) y)
  have e₁ : x.length + (b :: y).length + 1 = (a :: x).length + (b :: y).length := by simp; omega
  have e₂ : (a :: x).length + y.length + 1 = (a :: x).length + (b :: y).length := by simp; omega
  rw [e₁] at ha
  rw [e₂] at hb
  refine (ha.append hb).trans ?_
  simpa only [List.append_assoc] using (List.perm_append_comm_assoc _ _ _).append_left _

private theorem prefix_comp {A : Type} (a : A) (s t : ℤ) (l : Terms A) :
    (l.map (scale s)).map (prependTerm a t) = l.map (prependTerm a (t * s)) := by
  simp [List.map_map, Function.comp_def, scale, prependTerm, mul_assoc]

private theorem threeR {A : Type} (a b c : A) (x y z : List A) :
    (bindR (a :: x) (sh (b :: y) (c :: z))).Perm
      ((bindR x (sh (b :: y) (c :: z))).map (prependTerm a 1) ++
       (bindR (a :: x) (sh y (c :: z))).map (prependTerm b (sign (a :: x).length)) ++
       (bindR (a :: x) (sh (b :: y) z)).map
         (prependTerm c (sign ((a :: x).length + (b :: y).length)))) := by
  rw [sh.eq_3 b y c z, bindR_append, bindR_append, List.map_append]
  have hb := bindR_cons (sh y (c :: z)) a b 1 x
  have hc := bindR_cons (sh (b :: y) z) a c (sign (b :: y).length) x
  simp only [one_mul] at hb
  rw [mul_comm (sign (b :: y).length), ← sign_add] at hc
  refine (hb.append hc).trans ?_
  simpa only [List.append_assoc] using (List.perm_append_comm_assoc _ _ _).append_left _

theorem associative {A : Type} (x y z : List A) :
    (bindL (sh x y) z).Perm (bindR x (sh y z)) := by
  generalize hn : x.length + y.length + z.length = n
  induction n using Nat.strong_induction_on generalizing x y z with
  | h n ih =>
    cases x with
    | nil => simp [bindL, bindR, sh.eq_1, scale]
    | cons a x =>
      cases y with
      | nil => simp [bindL, bindR, sh_nil_right, sh.eq_1]
      | cons b y =>
        cases z with
        | nil => simp [bindL, bindR, sh_nil_right, scale]
        | cons c z =>
          have hx := ih _ (by simp at hn ⊢; omega) x (b :: y) (c :: z) rfl
          have hy := ih _ (by simp at hn ⊢; omega) (a :: x) y (c :: z) rfl
          have hz := ih _ (by simp at hn ⊢; omega) (a :: x) (b :: y) z rfl
          have h := ((hx.map (prependTerm a 1)).append
            (hy.map (prependTerm b (sign (a :: x).length)))).append
              (hz.map (prependTerm c (sign ((a :: x).length + (b :: y).length))))
          exact (threeL a b c x y z).trans (h.trans (threeR a b c x y z).symm)

private def relabel {A B : Type} (f : A → B) (t : List A × ℤ) : List B × ℤ :=
  (t.1.map f, t.2)

private theorem sh_relabel {A B : Type} (f : A → B) (x y : List A) :
    (sh x y).map (relabel f) = sh (x.map f) (y.map f) := by
  generalize hn : x.length + y.length = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    cases x with
    | nil => simp [sh.eq_1, relabel]
    | cons a x =>
      cases y with
      | nil => simp [sh_nil_right, relabel]
      | cons b y =>
        have hx := ih _ (by simp at hn ⊢; omega) x (b :: y) rfl
        have hy := ih _ (by simp at hn ⊢; omega) (a :: x) y rfl
        simp only [List.map_cons] at hx hy ⊢
        rw [sh.eq_3, sh.eq_3, List.map_append, ← hx, ← hy]
        simp [List.map_map, Function.comp_def, relabel, prependTerm]

private def combine {A : Type} (left right : Terms A) : Terms A :=
  right.flatMap fun t => (bindL left t.1).map (scale t.2)


private def pickTerms {A : Type} : List (Terms A) → List (List (List A) × ℤ)
  | [] => [([], 1)]
  | choices :: rest => choices.flatMap fun (w, c) =>
    (pickTerms rest).map fun (ws, d) => (w :: ws, c * d)

private def interleave {A : Type} : List (List A) → Terms A
  | [] => [([], 1)]
  | first :: rest => bindR first (interleave rest)

private def interleaveChoices {A : Type} : List (Terms A) → Terms A
  | [] => [([], 1)]
  | block :: rest => combine block (interleaveChoices rest)

private theorem flatMap_comm {A B C : Type} (xs : List A) (ys : List B) (f : A → B → List C) :
    (xs.flatMap fun x => ys.flatMap (f x)).Perm
      (ys.flatMap fun y => xs.flatMap fun x => f x y) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    exact ((List.Perm.refl _).append ih).trans (List.flatMap_append_perm ys _ _)

private theorem interleave_relabel {A B : Type} (f : A → B) (streams : List (List A)) :
    (interleave streams).map (relabel f) = interleave (streams.map (List.map f)) := by
  induction streams with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.map_cons, interleave, bindR, List.map_flatMap, ← ih, List.flatMap_map]
    apply congrArg ((interleave rest).flatMap)
    funext t
    simp only [relabel, ← sh_relabel, List.map_map, Function.comp_def, scale_fun]

private theorem combine_perm {A : Type} {u v : Terms A} (h : u.Perm v) (l : Terms A) :
    (combine l u).Perm (combine l v) :=
  h.flatMap_right _

private theorem pair_group {A : Type} (x y : List A) (tail : Terms A) :
    (combine (sh x y) tail).Perm (bindR x (bindR y tail)) := by
  simp only [combine, bindR, List.flatMap_assoc, List.flatMap_map]
  apply List.Perm.flatMap_left
  intro t _
  have ht := (associative x y t.1).map (scale t.2)
  simpa [bindR, Function.comp_def, List.map_flatMap, List.map_map, scale_fun,
    mul_assoc, mul_left_comm, mul_comm] using ht

private theorem single_group {A : Type} (x : List A) (tail : Terms A) :
    combine [(x, 1)] tail = bindR x tail := by
  simp [combine, bindL, bindR, scale_fun]

inductive Block (A : Type)
  | single : List A → Block A
  | pair : List A → List A → Block A

private def Block.streams {A : Type} : Block A → List (List A)
  | .single w => [w]
  | .pair x y => [x, y]

private def Block.choices {A : Type} : Block A → Terms A
  | .single w => [(w, 1)]
  | .pair x y => sh x y

theorem grouping {A : Type} (blocks : List (Block A)) :
    (interleaveChoices (blocks.map Block.choices)).Perm
      (interleave (blocks.flatMap Block.streams)) := by
  induction blocks with
  | nil => rfl
  | cons head rest ih =>
    simp only [List.map_cons, List.flatMap_cons, interleaveChoices]
    refine (combine_perm ih _).trans ?_
    cases head with
    | single w => rw [Block.choices, Block.streams, single_group]; rfl
    | pair x y => exact pair_group _ _ _



private theorem pickTerms_append {A : Type} (a b : List (Terms A)) :
    pickTerms (a ++ b) = (pickTerms a).flatMap fun s =>
      (pickTerms b).map fun t => (s.1 ++ t.1, s.2 * t.2) := by
  induction a with
  | nil => simp [pickTerms]
  | cons head rest ih =>
    simp only [List.cons_append, pickTerms, ih, List.flatMap_assoc, List.flatMap_map,
      List.map_flatMap, List.map_map, Function.comp_def, List.cons_append, mul_assoc]

private theorem pickTerms_singles {A : Type} (streams : List (List A)) :
    pickTerms (streams.map (fun w => [(w, 1)])) = [(streams, 1)] := by
  induction streams with
  | nil => rfl
  | cons w ws ih => simp [pickTerms, ih]

private theorem choices_expansion {A : Type} (l : List (Terms A)) :
    (interleaveChoices l).Perm
      ((pickTerms l).flatMap fun t => (interleave t.1).map (scale t.2)) := by
  induction l with
  | nil => rfl
  | cons head rest ih =>
    let output (t : List (List A) × ℤ) (s : List A × ℤ) :=
      (interleave t.1).flatMap fun a =>
        (sh s.1 a.1).map (scale (s.2 * t.2 * a.2))
    refine (combine_perm ih head).trans ?_
    have e₁ : (combine head ((pickTerms rest).flatMap fun t =>
        (interleave t.1).map (scale t.2))).Perm
        ((pickTerms rest).flatMap (fun t => head.flatMap (output t))) := by
      simp only [combine, bindL, List.flatMap_assoc, List.flatMap_map, List.map_flatMap]
      apply List.Perm.flatMap_left
      intro t _
      simp only [List.map_map, Function.comp_def, scale_fun, output]
      simpa [mul_assoc, mul_left_comm, mul_comm, scale_fun, Function.comp_def] using
        (flatMap_comm (interleave t.1) head (fun a s =>
          (sh s.1 a.1).map (scale (s.2 * t.2 * a.2))))
    have e₂ : (pickTerms (head :: rest)).flatMap (fun t =>
        (interleave t.1).map (scale t.2)) =
        head.flatMap (fun s => (pickTerms rest).flatMap (fun t => output t s)) := by
      simp [pickTerms, interleave, bindR, output, List.flatMap_assoc, List.flatMap_map,
        List.map_flatMap, List.map_map, Function.comp_def, scale_fun, mul_assoc]
    rw [e₂]
    exact e₁.trans (flatMap_comm _ _ _)


private abbrev Event := ℕ × ℕ × ℤ
private abbrev Word := List ℤ
private abbrev Row := List Word
private abbrev Grid := List Row

private def tag (i j : ℕ) (w : Word) : List Event := w.map fun a => (i, j, a)

private def mergeCol (cut : ℕ) (e : Event) : Event :=
  (e.1, if cut < e.2.1 then e.2.1 - 1 else e.2.1, e.2.2)

private def rowStreams (i j : ℕ) : Row → List (List Event)
  | [] => []
  | w :: rest => tag i j w :: rowStreams i (j + 1) rest

private def gridStreams (i : ℕ) : Grid → List (List Event)
  | [] => []
  | row :: rest => rowStreams i 0 row ++ gridStreams (i + 1) rest

private theorem tag_mergeCol (i j cut : ℕ) (w : Word) :
    (tag i j w).map (mergeCol cut) = tag i (if cut < j then j - 1 else j) w := by
  simp [tag, mergeCol, List.map_map, Function.comp_def]

private theorem shiftedRow (i j cut : ℕ) (row : Row) (h : cut < j) :
    (rowStreams i j row).map (List.map (mergeCol cut)) = rowStreams i (j - 1) row := by
  induction row generalizing j with
  | nil => rfl
  | cons w rest ih =>
    have h₁ : cut < j + 1 := by omega
    have h₂ : (j + 1) - 1 = j - 1 + 1 := by omega
    simp only [rowStreams, List.map_cons, tag_mergeCol, if_pos h, ih _ h₁, h₂]

private def rowBlocks (i j : ℕ) : ℕ → Row → List (Block Event)
  | 0, a :: b :: rest =>
    .pair (tag i j a) (tag i j b) :: (rowStreams i (j + 1) rest).map Block.single
  | k + 1, a :: rest => .single (tag i j a) :: rowBlocks i (j + 1) k rest
  | _, _ => []

private theorem rowBlocks_streams (i j k : ℕ) (row : Row) (hk : k + 1 < row.length) :
    (rowBlocks i j k row).flatMap Block.streams =
      (rowStreams i j row).map (List.map (mergeCol (j + k))) := by
  induction k generalizing j row with
  | zero =>
    obtain ⟨a, b, rest, rfl⟩ : ∃ a b rest, row = a :: b :: rest := by
      cases row with
      | nil => simp at hk
      | cons a row =>
        cases row with
        | nil => simp at hk
        | cons b rest => exact ⟨a, b, rest, rfl⟩
    simp only [rowBlocks, List.flatMap_cons, List.flatMap_map, Block.streams,
      rowStreams, List.map_cons, tag_mergeCol, Nat.add_zero, lt_self_iff_false, if_false]
    rw [if_pos (by omega), shiftedRow _ _ _ _ (by omega)]
    simp [List.flatMap_singleton', Nat.add_assoc]
  | succ k ih =>
    cases row with
    | nil => simp at hk
    | cons a rest =>
      have h : k + 1 < rest.length := by simp at hk; omega
      have hc : j + 1 + k = j + (k + 1) := by omega
      simp [rowBlocks, Block.streams, rowStreams, tag_mergeCol, ih _ _ h, hc]

private def rowChoices (k : ℕ) (row : Row) : Terms Word :=
  (sh row[k]! row[k + 1]!).map fun (w, c) => (row.take k ++ w :: row.drop (k + 2), c)

private theorem rowBlocks_choices (i j k : ℕ) (row : Row) (hk : k + 1 < row.length) :
    pickTerms ((rowBlocks i j k row).map Block.choices) =
      (rowChoices k row).map fun (r, c) => (rowStreams i j r, c) := by
  induction k generalizing j row with
  | zero =>
    obtain ⟨a, b, rest, rfl⟩ : ∃ a b rest, row = a :: b :: rest := by
      cases row with
      | nil => simp at hk
      | cons a row =>
        cases row with
        | nil => simp at hk
        | cons b rest => exact ⟨a, b, rest, rfl⟩
    simp only [rowBlocks, List.map_cons, List.map_map, Block.choices, Function.comp_def,
      pickTerms, pickTerms_singles, rowChoices, List.getElem!_cons_zero,
      List.getElem!_cons_succ, List.take_zero, List.nil_append, List.drop_succ_cons,
      List.drop_zero, rowStreams, mul_one, List.map_nil, tag]
    rw [← sh_relabel (fun a => (i, j, a))]
    simp only [List.flatMap_map, ← List.map_eq_flatMap, relabel]
  | succ k ih =>
    cases row with
    | nil => simp at hk
    | cons a rest =>
      have h : k + 1 < rest.length := by simp at hk; omega
      simp [rowBlocks, Block.choices, pickTerms, ih _ _ h, rowChoices,
        rowStreams, List.map_map, Function.comp_def, Nat.add_assoc]

private def gridBlocks (i k : ℕ) : Grid → List (Block Event)
  | [] => []
  | row :: rest => rowBlocks i 0 k row ++ gridBlocks (i + 1) k rest

private theorem gridBlocks_streams (i k : ℕ) (grid : Grid)
    (hk : ∀ row ∈ grid, k + 1 < row.length) :
    (gridBlocks i k grid).flatMap Block.streams =
      (gridStreams i grid).map (List.map (mergeCol k)) := by
  induction grid generalizing i with
  | nil => rfl
  | cons row rest ih =>
    simp only [gridBlocks, gridStreams, List.flatMap_append, List.map_append]
    rw [rowBlocks_streams i 0 k row (hk row (by simp)),
      ih (i + 1) (fun r hr => hk r (by simp [hr])), Nat.zero_add]

private theorem gridBlocks_choices (i k : ℕ) (grid : Grid)
    (hk : ∀ row ∈ grid, k + 1 < row.length) :
    pickTerms ((gridBlocks i k grid).map Block.choices) =
      (pickTerms (grid.map (rowChoices k))).map fun (rows, c) => (gridStreams i rows, c) := by
  induction grid generalizing i with
  | nil => rfl
  | cons row rest ih =>
    simp only [gridBlocks, List.map_append, List.map_cons, pickTerms_append, pickTerms]
    rw [rowBlocks_choices i 0 k row (hk row (by simp)),
      ih (i + 1) (fun r hr => hk r (by simp [hr]))]
    simp [List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def, gridStreams]

theorem mergeCols (i k : ℕ) (grid : Grid)
    (hk : ∀ row ∈ grid, k + 1 < row.length) :
    ((interleave (gridStreams i grid)).map (relabel (mergeCol k))).Perm
      ((pickTerms (grid.map (rowChoices k))).flatMap fun (rows, c) =>
        (interleave (gridStreams i rows)).map (scale c)) := by
  rw [interleave_relabel, ← gridBlocks_streams i k grid hk]
  refine (grouping (gridBlocks i k grid)).symm.trans ?_
  have h := choices_expansion ((gridBlocks i k grid).map Block.choices)
  rw [gridBlocks_choices i k grid hk, List.flatMap_map] at h
  exact h

end SignedShuffle

namespace ShuffleFaces

private abbrev Cube (p q r : ℕ) :=
  { a : Fin (p + 1) → Fin (q + 1) → Fin (r + 1) → ℤ //
    (∀ j k, a 0 j k = 0) ∧ (∀ i k, a i 0 k = 0) ∧ (∀ i j, a i j 0 = 0) }

private def box {P Q R : Type} (a : P → Q → R → ℤ)
    (i₀ i₁ : P) (j₀ j₁ : Q) (k₀ k₁ : R) : ℤ :=
  a i₁ j₁ k₁ - a i₀ j₁ k₁ - a i₁ j₀ k₁ - a i₁ j₁ k₀ +
    a i₀ j₀ k₁ + a i₀ j₁ k₀ + a i₁ j₀ k₀ - a i₀ j₀ k₀

private def pull {p q r p' q' r' : ℕ} (a : Cube p q r)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    (h : Fin (r' + 1) → Fin (r + 1)) : Cube p' q' r' :=
  ⟨fun i j k => box a.val (f 0) (f i) (g 0) (g j) (h 0) (h k),
    fun _ _ => by unfold box; ring,
    fun _ _ => by unfold box; ring,
    fun _ _ => by unfold box; ring⟩

private abbrev Cell := Σ p : ℕ, Σ q : ℕ, Σ r : ℕ, Cube p q r
private abbrev Event := ℕ × ℕ × ℤ
private def eventCell (p q : ℕ) (events : List Event) : Cell :=
  ⟨p, q, events.length, ⟨fun i j k =>
    ((events.take k.val).filterMap fun (row, col, a) =>
      if row < i.val ∧ col < j.val then some a else none).sum,
    fun j k => by simp,
    fun i k => by simp,
    fun i j => by simp⟩⟩


private def mergeIndex (cut x : ℕ) : ℕ := if cut < x then x - 1 else x

private theorem mergeIndex_lt {n : ℕ} (cut i : Fin (n + 1)) (x : ℕ) :
    mergeIndex cut.val x < i.val ↔ x < (cut.succ.succAbove i).val := by
  by_cases hi : i ≤ cut
  · rw [Fin.succAbove_succ_of_le _ _ hi]
    have hi' : i.val ≤ cut.val := hi
    simp only [Fin.val_castSucc, mergeIndex]
    split <;> omega
  · have hlt : cut < i := lt_of_not_ge hi
    rw [Fin.succAbove_succ_of_lt _ _ hlt]
    have hi' : cut.val < i.val := hlt
    simp only [Fin.val_succ, mergeIndex]
    split <;> omega

private theorem cellEq {p q r s : ℕ} {a : Cube p q r} {b : Cube p q s}
    (h : r = s)
    (he : ∀ i j (k : Fin (r + 1)),
      a.val i j k = b.val i j (Fin.cast (congrArg (· + 1) h) k)) :
    (⟨p, q, r, a⟩ : Cell) = ⟨p, q, s, b⟩ := by
  subst s
  apply congrArg (fun x : Cube p q r => (⟨p, q, r, x⟩ : Cell))
  apply Subtype.ext
  funext i j k
  exact he i j k

private def mergeCol (cut : ℕ) (e : Event) : Event :=
  (e.1, mergeIndex cut e.2.1, e.2.2)

private theorem pull_anchored {p q r p' q' r' : ℕ} (a : Cube p q r)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    (h : Fin (r' + 1) → Fin (r + 1))
    (hf : f 0 = 0) (hg : g 0 = 0) (hh : h 0 = 0) (i j k) :
    (pull a f g h).val i j k = a.val (f i) (g j) (h k) := by
  simp [pull, box, hf, hg, hh, a.property.1, a.property.2.1, a.property.2.2]

private theorem mergeColFace {p q : ℕ} (cut : Fin (q + 1)) (events : List Event) :
    (⟨p, q, events.length,
       pull (eventCell p (q + 1) events).2.2.2 id cut.succ.succAbove id⟩ : Cell) =
    eventCell p q (events.map (mergeCol cut.val)) := by
  refine cellEq (by simp) (fun i j k => ?_)
  refine (@pull_anchored p (q + 1) events.length p q events.length
    (eventCell p (q + 1) events).2.2.2 id cut.succ.succAbove id
      rfl (Fin.succ_succAbove_zero cut) rfl i j k).trans ?_
  simp only [eventCell, id_eq, Fin.val_cast, ← List.map_take, List.filterMap_map]
  apply congrArg List.sum
  apply congrArg (fun f : Event → Option ℤ => List.filterMap f (events.take k.val))
  funext e
  rcases e with ⟨row, col, a⟩
  simp [mergeCol, mergeIndex_lt]

end ShuffleFaces

namespace SignedShuffle

noncomputable section

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.valid
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.degree
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.middleStep
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.shuffle
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.Grid
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barWeight
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.secondFaces
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Chains
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1

open private
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.middleFaces
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.CubeModel.secondFaces
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.middleEndpoints
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridMiddle
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridChain
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1

private abbrev Cells := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell
private abbrev Chains := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Chains
private abbrev cube := @ShuffleFaces.eventCell
private abbrev width := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width
private abbrev innerShuffle := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle
private abbrev middleFaces := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.middleFaces
private abbrev gridMiddle := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridMiddle

private theorem weight_eq {A : Type} (w : List A) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barWeight (fun _ => 0) w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.barWeight] at ih ⊢
    omega

private theorem sh_original {A : Type} (x y : List A) :
    sh x y = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle (fun _ => 0) x y := by
  generalize hn : x.length + y.length = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    cases x with
    | nil => rw [sh, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle]
    | cons a x =>
      cases y with
      | nil => rw [sh, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle]
      | cons b y =>
        rw [sh, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.shuffle, weight_eq,
          ih _ (by simp at hn ⊢; omega) x (b :: y) rfl,
          ih _ (by simp at hn ⊢; omega) (a :: x) y rfl]
        have hp (a : A) (z : ℤ) :
            prependTerm a z = fun t => (a :: t.1, z * t.2) := rfl
        simp [hp, sign]

private theorem rowStreams_original (i j : ℕ) (row : Row) :
    rowStreams i j row = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams i j row := by
  induction row generalizing j with
  | nil => rfl
  | cons w rest ih => simp [rowStreams, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowStreams, tag, ih]

private theorem gridStreams_original (i : ℕ) (grid : Grid) :
    gridStreams i grid = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams i grid := by
  induction grid generalizing i with
  | nil => rfl
  | cons row rest ih => simp [gridStreams, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.gridStreams, rowStreams_original, ih]

private theorem interleave_original (streams : List (List Event)) :
    interleave streams = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave streams := by
  induction streams with
  | nil => rfl
  | cons head rest ih =>
    simp [interleave, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interleave, bindR, scale_fun, sh_original, ih]
    simp only [mul_comm]

private theorem choices_original (terms : List (Terms Word)) :
    pickTerms terms = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices terms := by
  induction terms with
  | nil => rfl
  | cons head rest ih => simp [pickTerms, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices, ih]

private def columnChoices (grid : Grid) (k : ℕ) : Terms Row :=
  pickTerms (grid.map (rowChoices k))

private theorem middleStep_original (grid : Grid) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.middleStep grid =
      (List.range (width grid - 1)).flatMap fun j =>
        (columnChoices grid j).map fun (next,c) => (next, sign (grid.length + j + 1) * c) := by
  have hrow (j : ℕ) : rowChoices j = fun row =>
      (OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.shuffle row[j]! row[j + 1]!).map
        (fun (w,c) => (row.take j ++ w :: row.drop (j + 2), c)) := by
    funext row
    simp only [rowChoices, sh_original, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.shuffle]
  simp only [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.middleStep, columnChoices, choices_original, hrow, sign, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign]

private theorem choices_shape {grid : Grid} {k q : ℕ} (h : k + 1 < q + 1)
    (hrect : ∀ row ∈ grid, row.length = q + 1) {t : Grid × ℤ}
    (ht : t ∈ columnChoices grid k) :
    t.1.length = grid.length ∧ ∀ row ∈ t.1, row.length = q := by
  induction grid generalizing t with
  | nil =>
    have he : t = ([], 1) := List.mem_singleton.mp ht
    simp [he]
  | cons row rest ih =>
    simp only [columnChoices, List.map_cons, pickTerms] at ht
    obtain ⟨rowTerm, hrow, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨restTerm, hrest, rfl⟩ := List.mem_map.mp ht
    have hr := hrect row (by simp)
    have hrest' := ih (fun r hr => hrect r (by simp [hr])) hrest
    refine ⟨by simp [hrest'.1], fun r hr' => ?_⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · obtain ⟨⟨w, c⟩, _, he⟩ := List.mem_map.mp hrow
      have he' := congrArg Prod.fst he
      rw [← he']
      simp only [List.length_append, List.length_take, List.length_cons, List.length_drop, hr]
      omega
    · exact hrest'.2 _ hr'

private theorem choices_width {grid : Grid} {k q : ℕ} (h : k + 1 < q + 1)
    (hrect : ∀ row ∈ grid, row.length = q + 1) (hne : grid ≠ []) {t : Grid × ℤ}
    (ht : t ∈ columnChoices grid k) : width t.1 = q := by
  have hshape := choices_shape h hrect ht
  have htne : t.1 ≠ [] := by
    intro hz
    rw [hz] at hshape
    exact hne (List.length_eq_zero_iff.mp hshape.1.symm)
  cases hw : t.1 with
  | nil => exact False.elim (htne hw)
  | cons row rest =>
    exact hshape.2 row (by rw [hw]; simp)

private def basis (p q : ℕ) (t : List Event × ℤ) : Chains :=
  Finsupp.single (cube p q t.1) (sign t.1.length * t.2)

private theorem innerShuffle_single (grid : Grid) (c : ℤ) :
    innerShuffle (Finsupp.single grid c) =
      c • ((interleave (gridStreams 0 grid)).map (basis grid.length (width grid))).sum := by
  simp only [innerShuffle, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle, Finsupp.linearCombination_single,
    interleave_original, gridStreams_original]
  rfl

set_option maxHeartbeats 2000000 in
private theorem middle_single (p q : ℕ) (events : List Event) (z : ℤ) :
    middleFaces (Finsupp.single (cube p (q + 1) events) z) =
      ∑ j : Fin q, Finsupp.single (cube p q (events.map (mergeCol j.val)))
        (z * sign (p + j.val + 1)) := by
  let face (j : Fin (q + 2)) : Cells :=
    ⟨p, q, events.length, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull
      (cube p (q + 1) events).2.2.2 id j.succAbove id⟩
  let term (j : Fin (q + 2)) : Chains := Finsupp.single (face j) (sign (p + j.val))
  simp only [middleFaces, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.middleFaces, Finsupp.linearCombination_single]
  have hfaces : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.CubeModel.secondFaces (cube p (q + 1) events) =
      ∑ j : Fin (q + 2), term j := rfl
  have hends : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.middleEndpoints (cube p (q + 1) events) =
      term 0 + term (Fin.last (q + 1)) := by
    simp only [term, face, Fin.succAbove_zero, Fin.succAbove_last,
      Fin.val_zero, Fin.val_last, Nat.add_zero]
    rfl
  rw [hfaces, hends]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_last]
  rw [show ∀ a b c : Chains, a + (b + c) - (a + c) = b by intros; abel]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hb : face j.castSucc.succ = cube p q (events.map (mergeCol j.val)) :=
    ShuffleFaces.mergeColFace j.castSucc events
  simp only [term, hb, Fin.val_succ, Fin.val_castSucc, Finsupp.smul_single, smul_eq_mul,
    Nat.add_assoc]

private theorem sum_flatMap_map {A B C : Type} [AddMonoid C]
    (xs : List A) (f : A → List B) (g : B → C) :
    ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

private theorem list_sum_fin_comm {A C : Type} [AddCommMonoid C] (l : List A) (q : ℕ)
    (f : A → Fin q → C) :
    (l.map fun a => ∑ i : Fin q, f a i).sum = ∑ i : Fin q, (l.map fun a => f a i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

private theorem smul_list (c : ℤ) {A : Type} (l : List A) (f : A → Chains) :
    c • (l.map f).sum = (l.map fun a => c • f a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, smul_add]

private theorem one_column (grid : Grid) (q : ℕ) (hw : width grid = q + 1)
    (hrect : ∀ row ∈ grid, row.length = q + 1) (j : Fin q) :
    ((interleave (gridStreams 0 grid)).map fun t =>
      Finsupp.single (cube grid.length q (t.1.map (mergeCol j.val)))
        ((sign t.1.length * t.2) * sign (grid.length + j.val + 1))).sum =
    (columnChoices grid j.val |>.map fun (next,c) =>
      innerShuffle (Finsupp.single next (sign (grid.length + j.val + 1) * c))).sum := by
  let s := sign (grid.length + j.val + 1)
  have hk : j.val + 1 < q + 1 := by omega
  have hp := mergeCols 0 j.val grid (fun r hr => (hrect r hr).symm ▸ hk)
  have hs := (hp.map fun t => s • basis grid.length q t).sum_eq
  have hne : grid ≠ [] := by
    intro hz
    simp [width, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width, hz] at hw
  calc
    _ = (((interleave (gridStreams 0 grid)).map (relabel (mergeCol j.val))).map fun t =>
      s • basis grid.length q t).sum := by
        simp only [List.map_map, Function.comp_def, basis, relabel, Finsupp.smul_single,
          smul_eq_mul, List.length_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro t _
        congr 1
        dsimp [s]
        ring
    _ = _ := hs.trans (by
      rw [sum_flatMap_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      rcases t with ⟨next,c⟩
      have hd : next.length = grid.length := (choices_shape hk hrect ht).1
      have hq : width next = q := choices_width hk hrect hne ht
      change ((List.map (fun t => s • basis grid.length q t)
        (List.map (scale c) (interleave (gridStreams 0 next)))).sum) =
        innerShuffle (Finsupp.single next (s * c))
      rw [innerShuffle_single, hd, hq, List.map_map, smul_list]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, scale, basis, Finsupp.smul_single, smul_eq_mul]
      congr 1
      ring)

private theorem middleLaw : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro grid hv hd
  change middleFaces (innerShuffle (Finsupp.single grid 1)) =
    innerShuffle (gridMiddle (Finsupp.single grid 1))
  cases hw : width grid with
  | zero =>
    have hz : grid = [] := by
      cases grid with
      | nil => rfl
      | cons row rest =>
        obtain ⟨w, hm, _⟩ := (hv.1 row (by simp)).2.1
        have hrow := (hv.1 row (by simp)).1.trans hw
        have hnil := List.length_eq_zero_iff.mp hrow
        simp [hnil] at hm
    subst grid
    change 4 ≤ 0 at hd
    omega
  | succ q =>
    classical
    have hrect : ∀ row ∈ grid, row.length = q + 1 := fun r hr => (hv.1 r hr).1.trans hw
    rw [innerShuffle_single, one_smul, hw, map_list_sum]
    simp only [List.map_map, Function.comp_def, basis, middle_single]
    rw [list_sum_fin_comm]
    simp_rw [one_column grid q hw hrect]
    let pullColumn (k : ℕ) : Chains :=
      ((columnChoices grid k).map fun (next,c) =>
        innerShuffle (Finsupp.single next (sign (grid.length + k + 1) * c))).sum
    change (∑ j : Fin q, pullColumn j.val) = _
    rw [Fin.sum_univ_eq_sum_range pullColumn]
    simp only [gridMiddle, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridMiddle, Finsupp.linearCombination_single, one_smul,
      middleStep_original, hw, Nat.add_sub_cancel, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridChain, map_list_sum,
      List.map_map, Function.comp_def, sum_flatMap_map]
    change _ = ((List.range q).map pullColumn).sum
    rw [← List.sum_toFinset _ (by exact List.nodup_range), List.toFinset_range]

end

end SignedShuffle


end OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 :=
  OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3.SignedShuffle.middleLaw
