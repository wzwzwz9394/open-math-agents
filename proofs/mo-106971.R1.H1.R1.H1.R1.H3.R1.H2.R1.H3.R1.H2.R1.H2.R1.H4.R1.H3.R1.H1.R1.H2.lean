import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2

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


private theorem sign_twice (n : ℕ) : sign n * sign n = 1 := by
  rw [← sign_add, ← two_mul]
  simp [sign, pow_mul]

/-- Swapping streams changes each shuffle coefficient by the sign of the
block transposition. The permutation retains all copies of repeated words. -/
theorem exchange {A : Type} (x y : List A) :
    (sh x y).Perm ((sh y x).map (scale (sign (x.length * y.length)))) := by
  generalize hn : x.length + y.length = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    cases x with
    | nil => simp [sh.eq_1, sh_nil_right, sign]
    | cons a x =>
      cases y with
      | nil => simp [sh.eq_1, sh_nil_right, sign]
      | cons b y =>
        let m := (a :: x).length
        let k := (b :: y).length
        have hm : m = x.length + 1 := rfl
        have hk : k = y.length + 1 := rfl
        have ha := ih _ (by simp at hn ⊢; omega) x (b :: y) rfl
        have hb := ih _ (by simp at hn ⊢; omega) (a :: x) y rfl
        have e₁ : sign (m * k) * sign k = sign (x.length * k) := by
          rw [hm, Nat.add_mul, one_mul, sign_add, mul_assoc, sign_twice, mul_one]
        have e₂ : sign m * sign (m * y.length) = sign (m * k) := by
          rw [hk, Nat.mul_add, mul_one, sign_add, mul_comm]
        have e₂' : sign m * sign ((a :: x).length * y.length) = sign (m * k) := e₂
        have hA := ha.map (prependTerm a 1)
        have hB := hb.map (prependTerm b (sign m))
        have hA' : (List.map (prependTerm a 1) (sh x (b :: y))).Perm
            (((sh (b :: y) x).map (prependTerm a (sign k))).map (scale (sign (m * k)))) := by
          simpa only [List.map_map, Function.comp_def, prependTerm, scale, one_mul, ← mul_assoc, e₁] using hA
        have hB' : (List.map (prependTerm b (sign m)) (sh (a :: x) y)).Perm
            (((sh y (a :: x)).map (prependTerm b 1)).map (scale (sign (m * k)))) := by
          simpa only [List.map_map, Function.comp_def, prependTerm, scale, one_mul, ← mul_assoc, e₂'] using hB
        rw [sh.eq_3, sh.eq_3, List.map_append]
        exact (hA'.append hB').trans List.perm_append_comm


private theorem map_scale_comp {A : Type} (l : Terms A) (s t : ℤ) :
    (l.map (scale s)).map (scale t) = l.map (scale (t * s)) := by
  simp [List.map_map, Function.comp_def, scale_fun, mul_assoc]

private theorem combine_left_perm {A : Type} {l r : Terms A} (h : l.Perm r) (tail : Terms A) :
    (combine l tail).Perm (combine r tail) := by
  apply List.Perm.flatMap_left
  intro t _
  exact (h.flatMap_right _).map _

private theorem combine_scale {A : Type} (l tail : Terms A) (c : ℤ) :
    combine (l.map (scale c)) tail = (combine l tail).map (scale c) := by
  simp [combine, bindL, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def, scale_fun, mul_left_comm, mul_comm]

private theorem bindR_scale {A : Type} (x : List A) (l : Terms A) (c : ℤ) :
    bindR x (l.map (scale c)) = (bindR x l).map (scale c) := by
  simp [bindR, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def, scale_fun, mul_assoc]

private theorem bindR_perm {A : Type} (x : List A) {l r : Terms A} (h : l.Perm r) :
    (bindR x l).Perm (bindR x r) :=
  h.flatMap_right _

private theorem adjacent_exchange {A : Type} (x y : List A) (tail : List (List A)) :
    (interleave (x :: y :: tail)).Perm
      ((interleave (y :: x :: tail)).map (scale (sign (x.length * y.length)))) := by
  change (bindR x (bindR y (interleave tail))).Perm
    ((bindR y (bindR x (interleave tail))).map (scale _))
  refine (pair_group x y _).symm.trans ((combine_left_perm (exchange x y) _).trans ?_)
  rw [combine_scale]
  exact (pair_group y x _).map _

private def streamWeight {A : Type} (streams : List (List A)) : ℕ :=
  (streams.map List.length).sum

private theorem move_front {A : Type} (pre : List (List A)) (x : List A)
    (tail : List (List A)) :
    (interleave (pre ++ x :: tail)).Perm
      ((interleave (x :: pre ++ tail)).map (scale (sign (streamWeight pre * x.length)))) := by
  induction pre with
  | nil => simp [streamWeight, sign]
  | cons a pre ih =>
    change (bindR a (interleave (pre ++ x :: tail))).Perm
      ((interleave (x :: a :: (pre ++ tail))).map (scale (sign (streamWeight (a :: pre) * x.length))))
    refine (bindR_perm a ih).trans ?_
    rw [bindR_scale]
    exact ((adjacent_exchange a x (pre ++ tail)).map
      (scale (sign (streamWeight pre * x.length)))).trans (by
        rw [map_scale_comp]
        simp only [streamWeight, List.map_cons, List.sum_cons, Nat.add_mul, sign_add]
        rw [mul_comm])

private def weave {A : Type} : List (List A) → List (List A) → List (List A)
  | a :: l, b :: r => a :: b :: weave l r
  | l, r => l ++ r

private def interchange {A : Type} : List (List A) → List (List A) → ℕ
  | _ :: l, b :: r => b.length * streamWeight l + interchange l r
  | _, _ => 0

private theorem interleave_append_perm {A : Type} (pre l r : List (List A)) (c : ℤ)
    (h : (interleave l).Perm ((interleave r).map (scale c))) :
    (interleave (pre ++ l)).Perm ((interleave (pre ++ r)).map (scale c)) := by
  induction pre with
  | nil => exact h
  | cons a pre ih =>
    change (bindR a (interleave (pre ++ l))).Perm ((bindR a (interleave (pre ++ r))).map (scale c))
    rw [← bindR_scale]
    exact bindR_perm a ih

theorem interleave_weave {A : Type} (left right tail : List (List A)) :
    (interleave (left ++ right ++ tail)).Perm
      ((interleave (weave left right ++ tail)).map (scale (sign (interchange left right)))) := by
  induction left generalizing right with
  | nil => simp [weave, interchange, sign]
  | cons a left ih =>
    cases right with
    | nil => simp [weave, interchange, sign]
    | cons b right =>
      simp only [List.cons_append, weave, interchange, List.append_assoc]
      change (bindR a (interleave (left ++ b :: (right ++ tail)))).Perm
        ((bindR a (bindR b (interleave (weave left right ++ tail)))).map (scale _))
      refine (bindR_perm a (move_front left b (right ++ tail))).trans ?_
      rw [bindR_scale]
      have h : (bindR a (bindR b (interleave (left ++ right ++ tail)))).Perm
          ((bindR a (bindR b (interleave (weave left right ++ tail)))).map
            (scale (sign (interchange left right)))) := by
        have h := bindR_perm a (bindR_perm b (ih right))
        rwa [bindR_scale, bindR_scale] at h
      simp only [List.append_assoc] at h
      refine (h.map (scale (sign (streamWeight left * b.length)))).trans ?_
      rw [map_scale_comp, ← sign_add, Nat.mul_comm (streamWeight left) b.length]


private def mergeRow (cut : ℕ) (e : Event) : Event :=
  (if cut < e.1 then e.1 - 1 else e.1, e.2)

private def pairBlocks (i j : ℕ) : Row → Row → List (Block Event)
  | a :: left, b :: right =>
    .pair (tag i j a) (tag i j b) :: pairBlocks i (j + 1) left right
  | _, _ => []

private theorem pairBlocks_streams (i j : ℕ) (l r : Row) (h : l.length = r.length) :
    (pairBlocks i j l r).flatMap Block.streams =
      weave (rowStreams i j l) (rowStreams i j r) := by
  induction l generalizing j r with
  | nil => cases r <;> simp_all [pairBlocks, rowStreams, weave]
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r => simp [pairBlocks, rowStreams, weave, Block.streams, ih _ _ (by simpa using h)]

private theorem pairBlocks_choices (i j : ℕ) (l r : Row) :
    pickTerms ((pairBlocks i j l r).map Block.choices) =
      (pickTerms (List.zipWith sh l r)).map fun (row, c) => (rowStreams i j row, c) := by
  induction l generalizing j r with
  | nil => cases r <;> rfl
  | cons a l ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      simp only [pairBlocks, List.map_cons, Block.choices, tag, ← sh_relabel,
        List.zipWith_cons_cons, pickTerms, ih, List.flatMap_map, List.map_flatMap,
        List.map_map, Function.comp_def, relabel, rowStreams]

private theorem rowStreams_mergeRow (i j cut : ℕ) (row : Row) :
    (rowStreams i j row).map (List.map (mergeRow cut)) =
      rowStreams (if cut < i then i - 1 else i) j row := by
  induction row generalizing j with
  | nil => rfl
  | cons a row ih => simp [rowStreams, tag, mergeRow, List.map_map, Function.comp_def, ih]

private theorem gridStreams_mergeRow (i cut : ℕ) (grid : Grid) (h : cut < i) :
    (gridStreams i grid).map (List.map (mergeRow cut)) = gridStreams (i - 1) grid := by
  induction grid generalizing i with
  | nil => rfl
  | cons row grid ih =>
    have hi : i + 1 - 1 = (i - 1) + 1 := by omega
    simp [gridStreams, rowStreams_mergeRow, h, ih _ (by omega : cut < i + 1), hi]

private theorem rowStreams_weight (i j : ℕ) (row : Row) :
    streamWeight (rowStreams i j row) = (row.map List.length).sum := by
  induction row generalizing j with
  | nil => rfl
  | cons w rest ih =>
    change (tag i j w).length + streamWeight (rowStreams i (j + 1) rest) =
      w.length + (rest.map List.length).sum
    rw [ih (j + 1)]
    simp [tag]

private def rowInterchange : Row → Row → ℕ
  | _ :: tail, b :: rest => b.length * (tail.map List.length).sum + rowInterchange tail rest
  | _, _ => 0

private theorem rowInterchange_eq (i j : ℕ) (l r : Row) :
    interchange (rowStreams i j l) (rowStreams i j r) = rowInterchange l r := by
  induction l generalizing j r with
  | nil => cases r <;> rfl
  | cons a l ih =>
    cases r with
    | nil => rfl
    | cons b r =>
      simp [rowStreams, interchange, rowInterchange, tag, rowStreams_weight, ih]

private def outerBlocks (i : ℕ) : ℕ → Grid → List (Block Event)
  | 0, a :: b :: rest =>
    pairBlocks i 0 a b ++ (gridStreams (i + 1) rest).map Block.single
  | k + 1, a :: rest =>
    (rowStreams i 0 a).map Block.single ++ outerBlocks (i + 1) k rest
  | _, _ => []

private theorem outerBlocks_streams (i k : ℕ) (grid : Grid) (hk : k + 1 < grid.length)
    (hrect : ∀ row ∈ grid, row.length = (grid.head!).length) :
    (interleave ((gridStreams i grid).map (List.map (mergeRow (i + k))))).Perm
      ((interleave ((outerBlocks i k grid).flatMap Block.streams)).map
        (scale (sign (rowInterchange grid[k]! grid[k + 1]!)))) := by
  induction k generalizing grid i with
  | zero =>
    obtain ⟨a, b, rest, rfl⟩ : ∃ a b rest, grid = a :: b :: rest := by
      cases grid with
      | nil => simp at hk
      | cons a rest =>
        cases rest with
        | nil => simp at hk
        | cons b rest => exact ⟨a, b, rest, rfl⟩
    have heq : a.length = b.length := (hrect b (by simp)).symm
    have htail := gridStreams_mergeRow (i + 1 + 1) i rest (by omega)
    simp only [outerBlocks, gridStreams, List.map_append, List.flatMap_append, List.flatMap_map,
      List.getElem!_cons_zero, Nat.zero_add, List.getElem!_cons_succ, Nat.add_zero]
    rw [rowStreams_mergeRow, rowStreams_mergeRow, htail, pairBlocks_streams _ _ _ _ heq]
    simp only [lt_self_iff_false, if_false, Nat.lt_succ_self, if_true, Nat.add_sub_cancel]
    simp only [Block.streams, List.flatMap_singleton']
    rw [← rowInterchange_eq i 0]
    simpa only [List.append_assoc] using
      interleave_weave (rowStreams i 0 a) (rowStreams i 0 b) (gridStreams (i + 1) rest)
  | succ k ih =>
    cases grid with
    | nil => simp at hk
    | cons a rest =>
      have h : k + 1 < rest.length := by simp at hk; omega
      have hh : ∀ row ∈ rest, row.length = (rest.head!).length := by
        intro row hr
        cases rest with
        | nil => simp at hr
        | cons b rest =>
          exact (hrect row (by simp [hr])).trans (hrect b (by simp)).symm
      have hc : i + (k + 1) = (i + 1) + k := by omega
      simp only [outerBlocks, gridStreams, List.map_append, List.flatMap_append,
        List.flatMap_map, List.getElem!_cons_succ, Nat.add_assoc]
      simp only [Block.streams, List.flatMap_singleton']
      rw [rowStreams_mergeRow, if_neg (by omega : ¬i + (k + 1) < i), hc]
      exact interleave_append_perm _ _ _ _ (ih _ _ h hh)


private def outerChoices (grid : Grid) (k : ℕ) : Terms Row :=
  (pickTerms (List.zipWith sh grid[k]! grid[k + 1]!)).map fun (row, c) =>
    (grid.take k ++ row :: grid.drop (k + 2), c)

private theorem outerBlocks_choices (i k : ℕ) (grid : Grid) (hk : k + 1 < grid.length) :
    pickTerms ((outerBlocks i k grid).map Block.choices) =
      (outerChoices grid k).map fun (next,c) => (gridStreams i next,c) := by
  induction k generalizing grid i with
  | zero =>
    obtain ⟨a, b, rest, rfl⟩ : ∃ a b rest, grid = a :: b :: rest := by
      cases grid with
      | nil => simp at hk
      | cons a rest =>
        cases rest with
        | nil => simp at hk
        | cons b rest => exact ⟨a, b, rest, rfl⟩
    simp [outerBlocks, pickTerms_append, List.map_map, Function.comp_def, Block.choices,
      pairBlocks_choices, pickTerms_singles, outerChoices, gridStreams,
      List.flatMap_map, ← List.map_eq_flatMap]
  | succ k ih =>
    cases grid with
    | nil => simp at hk
    | cons a rest =>
      have h : k + 1 < rest.length := by simp at hk; omega
      simp [outerBlocks, pickTerms_append, List.map_map, Function.comp_def, Block.choices,
        pickTerms_singles, outerChoices, gridStreams, Nat.add_assoc, ih _ _ h]

theorem mergeRows (i k : ℕ) (grid : Grid) (hk : k + 1 < grid.length)
    (hr : ∀ row ∈ grid, row.length = (grid.head!).length) :
    ((interleave (gridStreams i grid)).map (relabel (mergeRow (i+k)))).Perm
      (((outerChoices grid k).flatMap fun (rows, c) =>
        (interleave (gridStreams i rows)).map (scale c)).map
          (scale (sign (rowInterchange grid[k]! grid[k + 1]!)))) := by
  rw [interleave_relabel]
  refine (outerBlocks_streams i k grid hk hr).trans ?_
  apply List.Perm.map
  refine (grouping (outerBlocks i k grid)).symm.trans ?_
  have hh := choices_expansion ((outerBlocks i k grid).map Block.choices)
  rwa [outerBlocks_choices i k grid hk, List.flatMap_map] at hh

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

private def mergeRow (cut : ℕ) (e : Event) : Event :=
  (mergeIndex cut e.1, e.2)

private theorem mergeRowFace {p q : ℕ} (cut : Fin (p + 1)) (events : List Event) :
    (⟨p, q, events.length,
       pull (eventCell (p + 1) q events).2.2.2 cut.succ.succAbove id id⟩ : Cell) =
    eventCell p q (events.map (mergeRow cut.val)) := by
  refine cellEq (by simp) (fun i j k => ?_)
  refine (@pull_anchored (p + 1) q events.length p q events.length
    (eventCell (p + 1) q events).2.2.2 cut.succ.succAbove id id
      (Fin.succ_succAbove_zero cut) rfl rfl i j k).trans ?_
  simp only [eventCell, id_eq, Fin.val_cast, ← List.map_take, List.filterMap_map]
  apply congrArg List.sum
  apply congrArg (fun f : Event → Option ℤ => List.filterMap f (events.take k.val))
  funext e
  rcases e with ⟨row, col, a⟩
  simp [mergeRow, mergeIndex_lt]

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
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.outerStep
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interchange
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength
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
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.outerFaces
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.CubeModel.firstFaces
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.outerEndpoints
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridOuter
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridChain
  from OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1

private abbrev Cells := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Cell
private abbrev Chains := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.Chains
private abbrev cube := @ShuffleFaces.eventCell
private abbrev width := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.width
private abbrev innerShuffle := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle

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

private theorem choices_original {A : Type} (terms : List (Terms A)) :
    pickTerms terms = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices terms := by
  induction terms with
  | nil => rfl
  | cons head rest ih => simp [pickTerms, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.signedChoices, ih]

private def basis (p q : ℕ) (t : List Event × ℤ) : Chains :=
  Finsupp.single (cube p q t.1) (sign t.1.length * t.2)

private theorem innerShuffle_single (grid : Grid) (c : ℤ) :
    innerShuffle (Finsupp.single grid c) =
      c • ((interleave (gridStreams 0 grid)).map (basis grid.length (width grid))).sum := by
  simp only [innerShuffle, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.innerShuffle, Finsupp.linearCombination_single,
    interleave_original, gridStreams_original]
  rfl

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


private abbrev outerFaces := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.outerFaces
private abbrev gridOuter := OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridOuter

private theorem interchange_original (a b : Row) :
    rowInterchange a b = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interchange a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => rfl
    | cons y b =>
      simp [rowInterchange, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.interchange, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.rowLength, ih]

private theorem outerStep_original (grid : Grid) :
    OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.outerStep grid =
      (List.range (grid.length - 1)).flatMap fun j =>
        (outerChoices grid j).map fun (next,c) =>
          (next, sign (j + 1 + rowInterchange grid[j]! grid[j + 1]!) * c) := by
  have hs : @sh ℤ = OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.shuffle := by
    funext x y
    exact sh_original x y
  simp only [OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.outerStep, outerChoices, hs,
    List.map_map, Function.comp_def, interchange_original, sign, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1.sign]
  simp_rw [choices_original]

private theorem pickTerms_length {A : Type} (terms : List (Terms A))
    {t : List (List A) × ℤ} (ht : t ∈ pickTerms terms) : t.1.length = terms.length := by
  induction terms generalizing t with
  | nil =>
    obtain rfl := List.mem_singleton.mp ht
    rfl
  | cons head rest ih =>
    simp only [pickTerms] at ht
    obtain ⟨w, hw, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    simp [ih hu]

private theorem outer_choices_shape {grid : Grid} {j p : ℕ}
    (hp : grid.length = p + 1) (h : j + 1 < grid.length)
    (hrect : ∀ row ∈ grid, row.length = width grid) {t : Grid × ℤ}
    (ht : t ∈ outerChoices grid j) : t.1.length = p ∧ width t.1 = width grid := by
  classical
  obtain ⟨⟨row,c⟩, hrow, rfl⟩ := List.mem_map.mp ht
  have hj : j < grid.length := by omega
  have ha : grid[j]! ∈ grid := by
    rw [getElem!_pos grid j hj]
    exact List.getElem_mem hj
  have hb : grid[j+1]! ∈ grid := by
    rw [getElem!_pos grid (j+1) h]
    exact List.getElem_mem h
  have hr : row.length = width grid := by
    have hlen := pickTerms_length _ hrow
    rw [List.length_zipWith, hrect _ ha, hrect _ hb, min_self] at hlen
    exact hlen
  let out := grid.take j ++ row :: grid.drop (j + 2)
  change out.length = p ∧ width out = width grid
  have hlen : out.length = p := by
    simp only [out, List.length_append, List.length_take, List.length_cons, List.length_drop]
    omega
  have hwidth : ∀ r ∈ out, r.length = width grid := by
    intro r hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hrect r (List.mem_of_mem_take hm)
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact hr
      · exact hrect r (List.mem_of_mem_drop hm)
  refine ⟨hlen, ?_⟩
  cases he : out with
  | nil => exact False.elim (by simp [out] at he)
  | cons r rest =>
    exact hwidth r (by rw [he]; simp)

set_option maxHeartbeats 2000000 in
private theorem outer_single (p q : ℕ) (events : List Event) (z : ℤ) :
    outerFaces (Finsupp.single (cube (p + 1) q events) z) =
      ∑ j : Fin p, Finsupp.single (cube p q (events.map (mergeRow j.val)))
        (z * sign (j.val + 1)) := by
  let face (j : Fin (p + 2)) : Cells :=
    ⟨p, q, events.length, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.pull
      (cube (p + 1) q events).2.2.2 j.succAbove id id⟩
  let term (j : Fin (p + 2)) : Chains := Finsupp.single (face j) (sign j.val)
  simp only [outerFaces, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.outerFaces, Finsupp.linearCombination_single]
  have hfaces : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.CubeModel.firstFaces (cube (p + 1) q events) =
      ∑ j : Fin (p + 2), term j := rfl
  have hends : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.outerEndpoints (cube (p + 1) q events) =
      term 0 + term (Fin.last (p + 1)) := by
    simp only [term, face, Fin.succAbove_zero, Fin.succAbove_last,
      Fin.val_zero, Fin.val_last]
    rfl
  rw [hfaces, hends, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_last]
  rw [show ∀ a b c : Chains, a + (b + c) - (a + c) = b by intros; abel]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hb : face j.castSucc.succ = cube p q (events.map (mergeRow j.val)) :=
    ShuffleFaces.mergeRowFace j.castSucc events
  simp only [term, hb, Fin.val_succ, Fin.val_castSucc, Finsupp.smul_single, smul_eq_mul]

private theorem one_row (grid : Grid) (p : ℕ) (hp : grid.length = p + 1)
    (hrect : ∀ row ∈ grid, row.length = width grid) (j : Fin p) :
    ((interleave (gridStreams 0 grid)).map fun t =>
      Finsupp.single (cube p (width grid) (t.1.map (mergeRow j.val)))
        ((sign t.1.length * t.2) * sign (j.val + 1))).sum =
    ((outerChoices grid j.val).map fun (next,c) =>
      innerShuffle (Finsupp.single next
        (sign (j.val + 1 + rowInterchange grid[j.val]! grid[j.val + 1]!) * c))).sum := by
  let s := sign (j.val + 1)
  let e := rowInterchange grid[j.val]! grid[j.val + 1]!
  have hj : j.val + 1 < grid.length := by omega
  have hperm := mergeRows 0 j.val grid hj hrect
  rw [Nat.zero_add] at hperm
  have hs := (hperm.map fun t => s • basis p (width grid) t).sum_eq
  calc
    _ = (((interleave (gridStreams 0 grid)).map (relabel (mergeRow j.val))).map fun t =>
      s • basis p (width grid) t).sum := by
        simp only [List.map_map, Function.comp_def, basis, relabel, Finsupp.smul_single,
          smul_eq_mul, List.length_map]
        apply congrArg List.sum
        apply List.map_congr_left
        intro t _
        congr 1
        dsimp [s]
        ring
    _ = _ := hs.trans (by
      rw [List.map_map, sum_flatMap_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t ht
      rcases t with ⟨next,c⟩
      have hd : next.length = p := (outer_choices_shape hp hj hrect ht).1
      have hq : width next = width grid := (outer_choices_shape hp hj hrect ht).2
      change ((List.map (fun t => s • basis p (width grid) (scale (sign e) t))
        (List.map (scale c) (interleave (gridStreams 0 next)))).sum) =
        innerShuffle (Finsupp.single next (sign (j.val + 1 + e) * c))
      rw [innerShuffle_single, hd, hq, List.map_map, smul_list, sign_add]
      apply congrArg List.sum
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, scale, basis, Finsupp.smul_single, smul_eq_mul]
      congr 1
      dsimp [s]
      ring)

private theorem outerLaw : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro grid hv hd
  change outerFaces (innerShuffle (Finsupp.single grid 1)) =
    innerShuffle (gridOuter (Finsupp.single grid 1))
  cases hg : grid.length with
  | zero =>
    have he : grid = [] := List.length_eq_zero_iff.mp hg
    subst grid
    change 4 ≤ 0 at hd
    omega
  | succ p =>
    classical
    rw [innerShuffle_single, one_smul, hg, map_list_sum]
    simp only [List.map_map, Function.comp_def, basis, outer_single]
    rw [list_sum_fin_comm]
    simp_rw [one_row grid p hg (fun row hr => (hv.1 row hr).1)]
    let pullRow (k : ℕ) : Chains :=
      ((outerChoices grid k).map fun (next,c) =>
        innerShuffle (Finsupp.single next
          (sign (k + 1 + rowInterchange grid[k]! grid[k + 1]!) * c))).sum
    change (∑ j : Fin p, pullRow j.val) = _
    rw [Fin.sum_univ_eq_sum_range pullRow]
    simp only [gridOuter, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridOuter, Finsupp.linearCombination_single, one_smul,
      outerStep_original, hg, Nat.add_sub_cancel, OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.gridChain, map_list_sum,
      List.map_map, Function.comp_def, sum_flatMap_map]
    change _ = ((List.range p).map pullRow).sum
    rw [← List.sum_toFinset _ (by exact List.nodup_range), List.toFinset_range]

end

end SignedShuffle

end OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 :=
  OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2.SignedShuffle.outerLaw
