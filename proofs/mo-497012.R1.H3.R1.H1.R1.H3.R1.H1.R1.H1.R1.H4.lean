import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012

namespace OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4

private abbrev Node (d : AffineType) := Fin (d.rank + 1)
private abbrev Point (d : AffineType) := Node d → ℤ

private def isShort (d : AffineType) (i : ℕ) : Bool :=
  match d with
  | .B k => i == k + 3
  | .C k => decide (0 < i ∧ i < k + 2)
  | .F4 => decide (3 ≤ i)
  | .G2 => i == 1
  | _ => false

private def cartan (d : AffineType) (i j : Fin (d.rank + 1)) : ℤ :=
  match d.exponent i j with
  | 1 => 2
  | 3 => -1
  | 4 => if isShort d i then -2 else -1
  | 6 => if isShort d i then -3 else -1
  | _ => 0

/-- The positive null vector of the affine Cartan matrix, with affine entry one. -/
private def mark (d : AffineType) (i : ℕ) : ℤ :=
  match d with
  | .A _ => 1
  | .B _ => if i ≤ 1 then 1 else 2
  | .C k => if i = 0 ∨ i = k + 2 then 1 else 2
  | .D k => if i ≤ 1 ∨ k + 3 ≤ i then 1 else 2
  | .E6 => [1, 1, 2, 2, 3, 2, 1][i]?.getD 0
  | .E7 => [1, 2, 2, 3, 4, 3, 2, 1][i]?.getD 0
  | .E8 => [1, 2, 3, 4, 6, 5, 4, 3, 2][i]?.getD 0
  | .F4 => [1, 2, 3, 4, 2][i]?.getD 0
  | .G2 => [1, 3, 2][i]?.getD 0

private def level (d : AffineType) : ℤ :=
  ∑ j : Fin (d.rank + 1), mark d j.val

private def reflect (d : AffineType) (s : Node d) (v : Point d) : Point d :=
  fun i => v i - cartan d s i * v s

private def wordAction (d : AffineType) (w : List (Node d)) (v : Point d) : Point d :=
  w.foldr (reflect d) v

private def scale (d : AffineType) (i : Node d) : ℤ :=
  if isShort d i.val then 1 else
    match d with
    | .B _ | .C _ | .F4 => 2
    | .G2 => 3
    | _ => 1

private def mass (d : AffineType) (v : Point d) : ℤ :=
  ∑ j : Node d, mark d j.val * v j

private def dot (d : AffineType) (s : Node d) (p : Point d) : ℤ :=
  ∑ j : Node d, cartan d s j * p j

private def unit (d : AffineType) (s : Node d) : Point d :=
  fun j => if j = s then 1 else 0

private def highest (d : AffineType) : Point d :=
  fun j => if j.val = 0 then 0 else mark d j.val

private def lower (d : AffineType) (s : Node d) (p : Point d) : Point d :=
  fun j => p j - if j = s then dot d s p else 0

private def dual (d : AffineType) (p : Point d) : Point d :=
  fun i => ∑ j : Node d, scale d j * p j * cartan d j i

private def Null (d : AffineType) : Prop :=
  ∀ s, dot d s (fun j => mark d j.val) = 0

private def Symmetric (d : AffineType) : Prop :=
  ∀ s i, scale d i * cartan d i s = scale d s * cartan d s i

private def Seed (d : AffineType) : Prop :=
  ∃ s : Node d, s.val ≠ 0 ∧ scale d s = scale d 0 ∧
    ∃ w : List (Node d), w.foldl (fun p j => lower d j p) (highest d) = unit d s

private def Connected (d : AffineType) : Prop :=
  ∀ (S : Node d → Prop) (start : Node d), start.val ≠ 0 → scale d start = scale d 0 →
    S start → (∀ s t, S s → t.val ≠ 0 → cartan d s t = -1 → S t) →
      ∀ i, i.val ≠ 0 → S i

private theorem cartan_self (d : AffineType) (s : Node d) : cartan d s s = 2 := by
  simp [cartan, AffineType.exponent]

private theorem mark_zero (d : AffineType) : mark d 0 = 1 := by
  cases d <;> simp [mark]

private theorem scale_pos (d : AffineType) (s : Node d) : 0 < scale d s := by
  cases d <;> simp [scale] <;> split_ifs <;> omega

private theorem reflect_twice (d : AffineType) (s : Node d) (v : Point d) :
    reflect d s (reflect d s v) = v := by
  funext i
  simp only [reflect, cartan_self]
  ring

private theorem action_append (d : AffineType) (u w : List (Node d)) (v : Point d) :
    wordAction d (u ++ w) v = wordAction d u (wordAction d w v) := by
  simp [wordAction, List.foldr_append]

private theorem action_reverse (d : AffineType) (w : List (Node d)) (v : Point d) :
    wordAction d w.reverse (wordAction d w v) = v := by
  induction w generalizing v with
  | nil => rfl
  | cons s w ih =>
    rw [List.reverse_cons, action_append]
    change wordAction d w.reverse (reflect d s (reflect d s (wordAction d w v))) = v
    rw [reflect_twice, ih]

private theorem mass_reflect {d : AffineType} (hn : Null d) (s : Node d) (v : Point d) :
    mass d (reflect d s v) = mass d v := by
  unfold mass reflect
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h : (∑ j : Node d, mark d j.val * (cartan d s j * v s)) = dot d s (fun j => mark d j.val) * v s := by
    rw [dot, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h, hn s, zero_mul, sub_zero]

private theorem mass_action {d : AffineType} (hn : Null d) (w : List (Node d)) (v : Point d) :
    mass d (wordAction d w v) = mass d v := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change mass d (reflect d s (wordAction d w v)) = mass d v
    rw [mass_reflect hn, ih]

private theorem dual_lower {d : AffineType} (hs : Symmetric d) (s : Node d) (p : Point d) :
    dual d (lower d s p) = reflect d s (dual d p) := by
  classical
  funext i
  have h : (∑ j : Node d, scale d j * p j * cartan d j s) = scale d s * dot d s p := by
    rw [dot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = (scale d j * cartan d j s) * p j := by ring
      _ = _ := by rw [hs]; ring
  unfold dual lower reflect
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
  have he : (∑ j : Node d, scale d j * (if j = s then dot d s p else 0) *
      cartan d j i) = scale d s * dot d s p * cartan d s i := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [h, he]
  ring

private theorem dual_highest {d : AffineType} (hn : Null d) (hs : Symmetric d) :
    dual d (highest d) = fun i => -(scale d 0) * cartan d 0 i := by
  classical
  funext i
  have ht : (∑ j : Node d, scale d j * mark d j.val * cartan d j i) = 0 := by
    calc
      _ = scale d i * dot d i (fun j => mark d j.val) := by
        rw [dot, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        calc
          _ = (scale d j * cartan d j i) * mark d j.val := by ring
          _ = _ := by rw [hs]; ring
      _ = 0 := by rw [hn i, mul_zero]
  have he (j : Node d) : highest d j = mark d j.val - if j = 0 then 1 else 0 := by
    by_cases hj : j = 0
    · subst j
      simp [highest, mark_zero]
    · have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [highest, hj, hv]
  simp only [dual, he, mul_sub, sub_mul, Finset.sum_sub_distrib, ht, zero_sub, neg_mul]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem dual_unit {d : AffineType} (s : Node d) :
    dual d (unit d s) = fun i => scale d s * cartan d s i := by
  classical
  funext i
  unfold dual unit
  rw [Finset.sum_eq_single s]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem dual_action {d : AffineType} (hs : Symmetric d)
    (w : List (Node d)) (p : Point d) :
    dual d (w.foldl (fun p j => lower d j p) p) = wordAction d w.reverse (dual d p) := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    rw [List.foldl_cons, List.reverse_cons, action_append, ih, dual_lower hs]
    rfl

private def pair (d : AffineType) (p v : Point d) : ℤ :=
  ∑ j : Node d, p j * v j

private theorem pair_lower (d : AffineType) (s : Node d) (p v : Point d) :
    pair d (lower d s p) v = pair d p (reflect d s v) := by
  classical
  unfold pair lower reflect
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  have he : (∑ j : Node d, (if j = s then dot d s p else 0) * v j) =
      dot d s p * v s := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  rw [he]
  congr 1
  rw [dot, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pair_action (d : AffineType) (w : List (Node d)) (p v : Point d) :
    pair d (w.foldl (fun p j => lower d j p) p) v = pair d p (wordAction d w v) := by
  induction w generalizing p with
  | nil => rfl
  | cons s w ih =>
    rw [List.foldl_cons, ih, pair_lower]
    rfl

private theorem pair_highest (d : AffineType) (v : Point d) :
    pair d (highest d) v = mass d v - v 0 := by
  classical
  have he (j : Node d) : highest d j = mark d j.val - if j = 0 then 1 else 0 := by
    by_cases hj : j = 0
    · subst j
      simp [highest, mark_zero]
    · have hv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [highest, hj, hv]
  simp only [pair, he, sub_mul, Finset.sum_sub_distrib, mass]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem pair_unit (d : AffineType) (s : Node d) (v : Point d) :
    pair d (unit d s) v = v s := by
  classical
  unfold pair unit
  rw [Finset.sum_eq_single s]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem action_sub (d : AffineType) (w : List (Node d))
    (v q : Point d) (a : ℤ) :
    wordAction d w (fun i => v i - a * q i) =
      fun i => wordAction d w v i - a * wordAction d w q i := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    change reflect d s (wordAction d w (fun i => v i - a * q i)) =
      fun i => reflect d s (wordAction d w v) i - a * reflect d s (wordAction d w q) i
    rw [ih]
    funext i
    unfold reflect
    ring

private def LinearShift (d : AffineType) (delta : Point d) : Prop :=
  ∃ w : List (Node d), ∀ v, mass d v = level d →
    wordAction d w v = fun i => v i + delta i

private theorem seed_shift {d : AffineType} (hn : Null d) (hs : Symmetric d)
    {s : Node d} (hscale : scale d s = scale d 0) (w : List (Node d))
    (hw : w.foldl (fun p j => lower d j p) (highest d) = unit d s) :
    LinearShift d (fun i => -(level d) * cartan d s i) := by
  have hp (v : Point d) : (wordAction d w v) 0 = mass d v - v s := by
    have h := pair_action d w (highest d) v
    rw [hw, pair_unit, pair_highest, mass_action hn] at h
    omega
  have hr : wordAction d w.reverse (cartan d 0) = fun i => -cartan d s i := by
    have h := dual_action hs w (highest d)
    rw [hw, dual_unit s, hscale, dual_highest hn hs] at h
    have hh := action_sub d w.reverse (fun _ => 0) (cartan d 0) (scale d 0)
    have hz : wordAction d w.reverse (fun _ => 0) = fun _ => 0 := by
      generalize w.reverse = t
      induction t with
      | nil => rfl
      | cons j t ih =>
        change reflect d j (wordAction d t (fun _ => 0)) = _
        rw [ih]
        funext j
        simp [reflect]
    rw [hz] at hh
    simp only [zero_sub] at hh
    have harg : (fun i => -(scale d 0) * cartan d 0 i) =
        fun i => -(scale d 0 * cartan d 0 i) := by simp only [neg_mul]
    rw [harg, hh] at h
    funext i
    apply mul_left_cancel₀ (ne_of_gt (scale_pos d 0))
    have hi := congrFun h i
    rw [mul_neg]
    linarith
  refine ⟨[s] ++ w.reverse ++ [0] ++ w, fun v hv => ?_⟩
  simp only [List.append_assoc, action_append]
  change reflect d s (wordAction d w.reverse
    (reflect d 0 (wordAction d w v))) = _
  have h0 : reflect d 0 (wordAction d w v) =
      fun i => wordAction d w v i - (mass d v - v s) * cartan d 0 i := by
    funext i
    rw [reflect, hp]
    ring
  rw [h0, action_sub, action_reverse, hr, hv]
  funext i
  simp only [reflect, cartan_self]
  ring

private theorem shift_add {d : AffineType} (hn : Null d) {a b : Point d}
    (ha : LinearShift d a) (hb : LinearShift d b) :
    LinearShift d (fun i => a i + b i) := by
  obtain ⟨w, hw⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨w ++ t, fun v hv => ?_⟩
  rw [action_append, hw _ ((mass_action hn _ _).trans hv)]
  funext i
  rw [ht v hv]
  ring

private theorem shift_neg {d : AffineType} (hn : Null d) {a : Point d}
    (ha : LinearShift d a) : LinearShift d (fun i => -a i) := by
  obtain ⟨w, hw⟩ := ha
  refine ⟨w.reverse, fun v hv => ?_⟩
  have h := action_reverse d w.reverse v
  rw [List.reverse_reverse, hw _ ((mass_action hn _ _).trans hv)] at h
  funext i
  have hi := congrFun h i
  linarith

private theorem shift_mul {d : AffineType} (hn : Null d) {a : Point d}
    (ha : LinearShift d a) (b : ℤ) : LinearShift d (fun i => b * a i) := by
  have h (n : ℕ) : LinearShift d (fun i => (n : ℤ) * a i) := by
    induction n with
    | zero =>
      exact ⟨[], fun v _ => by funext i; simp [wordAction]⟩
    | succ n ih =>
      convert shift_add hn ih ha using 1
      funext i
      push_cast
      ring
  cases b with
  | ofNat n => exact h n
  | negSucc n =>
    convert shift_neg hn (h (n + 1)) using 1
    funext i
    simp [Int.negSucc_eq]
    ring

private theorem shift_step {d : AffineType} (hn : Null d) {s t : Node d}
    (hs : LinearShift d (fun i => level d * cartan d s i)) (hst : cartan d s t = -1) :
    LinearShift d (fun i => level d * cartan d t i) := by
  obtain ⟨w, hw⟩ := hs
  have hsum : LinearShift d (fun i => level d * cartan d s i + level d * cartan d t i) := by
    refine ⟨[t] ++ w ++ [t], fun v hv => ?_⟩
    simp only [List.append_assoc, action_append]
    change reflect d t (wordAction d w (reflect d t v)) = _
    rw [hw _ ((mass_reflect hn _ _).trans hv)]
    funext i
    simp only [reflect, cartan_self, hst]
    ring
  convert shift_add hn hsum (shift_neg hn ⟨w, hw⟩) using 1
  funext i
  ring

private theorem all_shifts {d : AffineType} (hn : Null d) (hs : Symmetric d)
    (he : Seed d) (hc : Connected d) (s : Node d) (hfin : s.val ≠ 0) (b : ℤ) :
    LinearShift d (fun i => level d * b * cartan d s i) := by
  obtain ⟨t, ht, hst, w, hw⟩ := he
  have hseed : LinearShift d (fun i => level d * cartan d t i) := by
    simpa only [neg_mul, neg_neg] using shift_neg hn (seed_shift hn hs hst w hw)
  have hall := hc (fun j => LinearShift d (fun i => level d * cartan d j i))
    t ht hst hseed (fun _ _ h _ hh => shift_step hn h hh) s hfin
  convert shift_mul hn hall b using 1
  funext i
  ring

private def readAt (d : AffineType) (p : Point d) (j : ℕ) : ℤ :=
  if hj : j < d.rank + 1 then p ⟨j, hj⟩ else 0

private def hit {d : AffineType} (a : ℕ) (j : Node d) : ℤ :=
  if j.val = a then 1 else 0

private def rowModel {d : AffineType} (e : List (ℕ × ℤ)) (j : Node d) : ℤ :=
  (e.map fun (a, b) => b * hit a j).sum

private def dotModel (d : AffineType) (e : List (ℕ × ℤ)) (p : Point d) : ℤ :=
  (e.map fun (a, b) => b * readAt d p a).sum

private theorem sum_hit {d : AffineType} (p : Point d) (a : ℕ) :
    (∑ j : Node d, hit a j * p j) = readAt d p a := by
  classical
  unfold readAt
  split
  next h =>
    rw [Finset.sum_eq_single (⟨a, h⟩ : Node d)]
    · simp [hit]
    · intro j _ hj
      have hv : j.val ≠ a := fun he => hj (Fin.ext he)
      simp [hit, hv]
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro j _
    have hv : j.val ≠ a := fun he => h (he ▸ j.isLt)
    simp [hit, hv]

private theorem sum_rowModel {d : AffineType} (e : List (ℕ × ℤ)) (p : Point d) :
    (∑ j : Node d, rowModel e j * p j) = dotModel d e p := by
  induction e with
  | nil => simp [rowModel, dotModel]
  | cons h e ih =>
    obtain ⟨a, b⟩ := h
    change (∑ j : Node d, (b * hit a j + rowModel e j) * p j) =
      b * readAt d p a + dotModel d e p
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, sum_hit, ih]

private theorem dot_of_row {d : AffineType} (s : Node d) (e : List (ℕ × ℤ)) (p : Point d)
    (h : ∀ j, cartan d s j = 2 * hit s.val j - rowModel e j) :
    dot d s p = 2 * p s - dotModel d e p := by
  have hv : readAt d p s.val = p s := by simp [readAt, s.isLt]
  simp only [dot, h, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
    sum_hit, sum_rowModel, hv]

private def aEdges (n a : ℕ) : List (ℕ × ℤ) :=
  if a = 0 then [(1, 1), (n, 1)]
  else if a = n then [(n - 1, 1), (0, 1)]
  else [(a - 1, 1), (a + 1, 1)]

private def bEdges (n a : ℕ) : List (ℕ × ℤ) :=
  if a ≤ 1 then [(2, 1)]
  else if a = 2 then [(0, 1), (1, 1), (3, 1)]
  else if a = n then [(n - 1, 2)]
  else [(a - 1, 1), (a + 1, 1)]

private def cEdges (n a : ℕ) : List (ℕ × ℤ) :=
  if a = 0 then [(1, 1)]
  else if a = n then [(n - 1, 1)]
  else [(a - 1, if a = 1 then 2 else 1), (a + 1, if a + 1 = n then 2 else 1)]

private def dEdges (n a : ℕ) : List (ℕ × ℤ) :=
  if a ≤ 1 then [(2, 1)]
  else if a = 2 then [(0, 1), (1, 1), (3, 1)] ++ (if n = 4 then [(4, 1)] else [])
  else if a + 2 = n then [(a - 1, 1), (a + 1, 1), (a + 2, 1)]
  else if n - 1 ≤ a then [(n - 2, 1)]
  else [(a - 1, 1), (a + 1, 1)]

private theorem a_row (k : ℕ) (s j : Node (.A (k + 1))) :
    cartan (.A (k + 1)) s j = 2 * hit s.val j - rowModel (aEdges (k + 2) s.val) j := by
  have hs : s.val < k + 3 := s.isLt
  have hj : j.val < k + 3 := j.isLt
  rcases le_total s.val j.val with h | h <;>
    simp only [cartan, AffineType.exponent, AffineType.edgeLabel, isShort, Fin.ext_iff,
      Nat.min_eq_left h, Nat.min_eq_right h, Nat.max_eq_left h, Nat.max_eq_right h,
      aEdges, decide_eq_true_eq, beq_iff_eq] <;>
    split_ifs <;> try omega
  all_goals
    simp only [rowModel, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hit, decide_eq_true_eq, beq_iff_eq]
    (try split_ifs) <;> omega

private theorem b_row (k : ℕ) (s j : Node (.B k)) :
    cartan (.B k) s j = 2 * hit s.val j - rowModel (bEdges (k + 3) s.val) j := by
  have hs : s.val < k + 4 := s.isLt
  have hj : j.val < k + 4 := j.isLt
  rcases le_total s.val j.val with h | h <;>
    simp only [cartan, AffineType.exponent, AffineType.edgeLabel, isShort, Fin.ext_iff,
      Nat.min_eq_left h, Nat.min_eq_right h, Nat.max_eq_left h, Nat.max_eq_right h,
      bEdges, decide_eq_true_eq, beq_iff_eq] <;>
    split_ifs <;> try omega
  all_goals
    simp only [rowModel, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hit, decide_eq_true_eq, beq_iff_eq]
    (try split_ifs) <;> omega

private theorem c_entry (k : ℕ) (s j : Node (.C k)) :
    cartan (.C k) s j =
      if j.val = s.val then 2
      else if j.val + 1 = s.val then -(if j.val = 0 then 2 else 1)
      else if s.val + 1 = j.val then -(if j.val = k + 2 then 2 else 1)
      else 0 := by
  have hs : s.val < k + 3 := s.isLt
  have hj : j.val < k + 3 := j.isLt
  by_cases he : j.val = s.val
  · have he' : j = s := Fin.ext he
    subst j
    simp [cartan_self]
  have hne : s ≠ j := fun he' => he (congrArg Fin.val he'.symm)
  by_cases hp : j.val + 1 = s.val
  · have ho : j.val ≤ s.val := by omega
    have hm : (AffineType.C k).exponent s j = if j.val = 0 ∨ s.val = k + 2 then 4 else 3 := by
      simp [AffineType.exponent, AffineType.edgeLabel, hne, hp,
        Nat.min_eq_right ho, Nat.max_eq_left ho]
    rw [cartan, hm]
    by_cases hz : j.val = 0
    · have hpos : 0 < s.val := by omega
      have htop : s.val < k + 2 := by omega
      simp [he, hp, hz, isShort, hpos, htop] <;> (try split_ifs) <;>
        (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega
    · by_cases htop : s.val = k + 2 <;> simp [he, hp, hz, htop, isShort] <;> (try split_ifs) <;>
        (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega
  · by_cases hn : s.val + 1 = j.val
    · have ho : s.val ≤ j.val := by omega
      have hm : (AffineType.C k).exponent s j = if s.val = 0 ∨ j.val = k + 2 then 4 else 3 := by
        simp [AffineType.exponent, AffineType.edgeLabel, hne, hn,
          Nat.min_eq_left ho, Nat.max_eq_right ho]
      rw [cartan, hm]
      by_cases htop : j.val = k + 2
      · have hpos : 0 < s.val := by omega
        have hslt : s.val < k + 2 := by omega
        simp [he, hp, hn, htop, isShort, hpos, hslt] <;> (try split_ifs) <;>
        (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega
      · by_cases hz : s.val = 0 <;> simp [he, hp, hn, hz, htop, isShort] <;> (try split_ifs) <;>
        (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega
    · have hm : (AffineType.C k).exponent s j = 2 := by
        rcases le_total s.val j.val with ho | ho <;>
          simp [AffineType.exponent, AffineType.edgeLabel, hne, hn, hp, eq_comm,
            Nat.min_eq_left ho, Nat.min_eq_right ho, Nat.max_eq_left ho, Nat.max_eq_right ho] <;> omega
      simp [cartan, hm, he, hp, hn]

private theorem c_row (k : ℕ) (s j : Node (.C k)) :
    cartan (.C k) s j = 2 * hit s.val j - rowModel (cEdges (k + 2) s.val) j := by
  have hs : s.val < k + 3 := s.isLt
  have hj : j.val < k + 3 := j.isLt
  rw [c_entry]
  by_cases he : j.val = s.val <;> by_cases hp : j.val + 1 = s.val <;>
    by_cases hn : s.val + 1 = j.val <;> try omega
  all_goals
    by_cases h0 : s.val = 0 <;> by_cases ht : s.val = k + 2 <;> try omega
  all_goals
    simp only [he, hp, hn, cEdges, h0, ht, if_true, if_false, rowModel,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hit]
    (try split_ifs) <;>
      (try simp [rowModel, hit, AffineType.rank]) <;>
      (try split_ifs) <;>
      (try simp only [Fin.ext_iff, Fin.val_zero, AffineType.rank] at *) <;> omega


private theorem d_row (k : ℕ) (s j : Node (.D k)) :
    cartan (.D k) s j = 2 * hit s.val j - rowModel (dEdges (k + 4) s.val) j := by
  have hs : s.val < k + 5 := s.isLt
  have hj : j.val < k + 5 := j.isLt
  rcases le_total s.val j.val with h | h <;>
    simp only [cartan, AffineType.exponent, AffineType.edgeLabel, isShort, Fin.ext_iff,
      Nat.min_eq_left h, Nat.min_eq_right h, Nat.max_eq_left h, Nat.max_eq_right h,
      dEdges, decide_eq_true_eq, beq_iff_eq] <;>
    split_ifs <;> try omega
  all_goals
    simp only [rowModel, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, hit, decide_eq_true_eq, beq_iff_eq]
    (try split_ifs) <;> omega

private theorem a_dot (k : ℕ) (s : Node (.A (k + 1))) (p : Point (.A (k + 1))) :
    dot (.A (k + 1)) s p = 2 * p s - dotModel (.A (k + 1)) (aEdges (k + 2) s.val) p :=
  dot_of_row s _ p (a_row k s)

private theorem b_dot (k : ℕ) (s : Node (.B k)) (p : Point (.B k)) :
    dot (.B k) s p = 2 * p s - dotModel (.B k) (bEdges (k + 3) s.val) p :=
  dot_of_row s _ p (b_row k s)

private theorem c_dot (k : ℕ) (s : Node (.C k)) (p : Point (.C k)) :
    dot (.C k) s p = 2 * p s - dotModel (.C k) (cEdges (k + 2) s.val) p :=
  dot_of_row s _ p (c_row k s)

private theorem d_dot (k : ℕ) (s : Node (.D k)) (p : Point (.D k)) :
    dot (.D k) s p = 2 * p s - dotModel (.D k) (dEdges (k + 4) s.val) p :=
  dot_of_row s _ p (d_row k s)

private theorem read_nat {d : AffineType} (p : ℕ → ℤ) (j : ℕ) (hj : j < d.rank + 1) :
    readAt d (fun i => p i.val) j = p j := by simp [readAt, hj]

private theorem lower_only {d : AffineType} {s : Node d} {p q : Point d}
    (hs : p s - dot d s p = q s) (hi : ∀ i, i ≠ s → p i = q i) :
    lower d s p = q := by
  funext i
  by_cases he : i = s
  · subst i
    simpa [lower] using hs
  · simpa [lower, he] using hi i he

private def Lowerable (d : AffineType) (p q : Point d) : Prop :=
  ∃ w : List (Node d), w.foldl (fun r j => lower d j r) p = q

private theorem lower_refl {d : AffineType} (p : Point d) : Lowerable d p p :=
  ⟨[], rfl⟩

private theorem lower_step {d : AffineType} {p q : Point d} (j : Node d)
    (h : lower d j p = q) : Lowerable d p q :=
  ⟨[j], h⟩

private theorem lower_trans {d : AffineType} {p q r : Point d}
    (h : Lowerable d p q) (h' : Lowerable d q r) : Lowerable d p r := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨t, ht⟩ := h'
  exact ⟨w ++ t, by rw [List.foldl_append, hw, ht]⟩
private theorem a_null (k : ℕ) : Null (.A (k + 1)) := by
  intro s
  have hs : s.val < k + 3 := s.isLt
  rw [a_dot]
  unfold aEdges
  split_ifs <;> simp [mark, dotModel, readAt, AffineType.rank]
  have hp : s.val - 1 < k + 1 + 1 + 1 := by omega
  have hn : s.val + 1 < k + 1 + 1 + 1 := by omega
  simp [hp, hn]

private theorem b_null (k : ℕ) : Null (.B k) := by
  intro s
  have hs : s.val < k + 4 := s.isLt
  rw [b_dot]
  unfold bEdges
  split_ifs <;> simp [mark, dotModel, readAt, AffineType.rank] <;>
    repeat' (first | omega | fail_if_no_progress simp | split) <;>
    (try split_ifs) <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega

private theorem c_null (k : ℕ) : Null (.C k) := by
  intro s
  have hs : s.val < k + 3 := s.isLt
  rw [c_dot]
  unfold cEdges
  split_ifs <;> simp [mark, dotModel, readAt, AffineType.rank] <;>
    repeat' (first | omega | fail_if_no_progress simp | split) <;>
    (try split_ifs) <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega

private theorem d_null (k : ℕ) : Null (.D k) := by
  intro s
  have hs : s.val < k + 5 := s.isLt
  rw [d_dot]
  unfold dEdges
  split_ifs <;> simp [mark, dotModel, readAt, AffineType.rank] <;>
    repeat' (first | omega | fail_if_no_progress simp | split) <;>
    (try split_ifs) <;> (try simp only [Fin.ext_iff, Fin.val_zero] at *) <;> omega

private theorem exponent_symm (d : AffineType) (s i : Node d) :
    d.exponent s i = d.exponent i s := by
  simp [AffineType.exponent, eq_comm (a := s) (b := i), min_comm s.val i.val, max_comm s.val i.val]

private theorem affine_symm (d : AffineType) : Symmetric d := by
  intro s i
  unfold cartan
  rw [exponent_symm d i s]
  cases d with
  | A k => simp [scale, isShort]
  | D k => simp [scale, isShort]
  | E6 => simp [scale, isShort]
  | E7 => simp [scale, isShort]
  | E8 => simp [scale, isShort]
  | F4 => fin_cases s <;> fin_cases i <;> decide +kernel
  | G2 => fin_cases s <;> fin_cases i <;> decide +kernel
  | B k =>
    have hs : s.val < k + 4 := s.isLt
    have hi : i.val < k + 4 := i.isLt
    simp [scale, isShort, AffineType.exponent, AffineType.edgeLabel, Fin.ext_iff,
      Nat.min_def, Nat.max_def]
    split_ifs <;> simp_all <;> omega
  | C k =>
    have hs : s.val < k + 3 := s.isLt
    have hi : i.val < k + 3 := i.isLt
    simp [scale, isShort, AffineType.exponent, AffineType.edgeLabel, Fin.ext_iff,
      Nat.min_def, Nat.max_def]
    split_ifs <;> simp_all <;> omega

private theorem affine_null (d : AffineType) (hd : d ≠ .A 0) : Null d := by
  cases d with
  | A k =>
    cases k with
    | zero => exact (hd rfl).elim
    | succ k => exact a_null k
  | B k => exact b_null k
  | C k => exact c_null k
  | D k => exact d_null k
  | E6 => intro s; fin_cases s <;> decide +kernel
  | E7 => intro s; fin_cases s <;> decide +kernel
  | E8 => intro s; fin_cases s <;> decide +kernel
  | F4 => intro s; fin_cases s <;> decide +kernel
  | G2 => intro s; fin_cases s <;> decide +kernel
private def cutoff (d : AffineType) (t : ℕ) : Point d :=
  fun i => if i.val < t then 0 else mark d i.val

private theorem highest_cutoff (d : AffineType) : highest d = cutoff d 1 := by
  funext i
  simp only [highest, cutoff]
  by_cases h : i.val = 0 <;> simp [h, show i.val < 1 ↔ i.val = 0 by omega]

private theorem lower_span {d : AffineType} (p : ℕ → Point d) (a b : ℕ) (hab : a ≤ b)
    (h : ∀ t, a ≤ t → t < b → Lowerable d (p t) (p (t + 1))) :
    Lowerable d (p a) (p b) := by
  have go (t : ℕ) (ht : a ≤ t) : t ≤ b → Lowerable d (p a) (p t) := by
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => lower_refl _
    | succ t ht ih => exact fun htb => lower_trans (ih (by omega)) (h t ht (by omega))
  exact go b hab le_rfl

private theorem a_seed (k : ℕ) : Seed (.A (k + 1)) := by
  let d := AffineType.A (k + 1)
  let n := k + 2
  let s : Node d := ⟨n, by simp [d, n, AffineType.rank]⟩
  have hs : s.val = n := rfl
  refine ⟨s, by simp [hs, n], rfl, ?_⟩
  have hz : cutoff d n = unit d s := by
    funext i
    have hi : i.val < n + 1 := i.isLt
    simp only [cutoff, unit, Fin.ext_iff, hs, d, mark]
    split_ifs <;> omega
  rw [highest_cutoff, ← hz]
  apply lower_span _ 1 n (by omega)
  intro t ht htn
  let j : Node d := ⟨t, by have : d.rank = n := rfl; omega⟩
  have hj : j.val = t := rfl
  apply lower_step j
  apply lower_only
  · rw [a_dot]
    simp (disch := omega) [aEdges, dotModel, readAt, cutoff, mark, AffineType.rank, hj, ← show k + 2 = n from rfl] <;>
      repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  · intro i hi
    have hv : i.val ≠ t := by simpa [Fin.ext_iff, hj] using hi
    simp only [cutoff]
    split_ifs <;> omega

private theorem c_seed (k : ℕ) : Seed (.C k) := by
  let d := AffineType.C k
  let n := k + 2
  let s : Node d := ⟨n, by simp [d, n, AffineType.rank]⟩
  have hs : s.val = n := rfl
  refine ⟨s, by simp [hs, n], by simp [scale, isShort, d, hs, n], ?_⟩
  have hz : cutoff d n = unit d s := by
    funext i
    have hi : i.val < n + 1 := i.isLt
    simp only [cutoff, unit, Fin.ext_iff, hs, d, mark]
    change (if i.val < n then 0 else if i.val = 0 ∨ i.val = n then 1 else 2) = _
    split_ifs <;> omega
  rw [highest_cutoff, ← hz]
  apply lower_span _ 1 n (by omega)
  intro t ht htn
  let j : Node d := ⟨t, by have : d.rank = n := rfl; omega⟩
  have hj : j.val = t := rfl
  apply lower_step j
  apply lower_only
  · rw [c_dot]
    by_cases h : t + 1 = n <;>
      simp (disch := omega) [cEdges, dotModel, readAt, cutoff, mark, AffineType.rank, hj,
        show k + 2 = n from rfl, h] <;>
        repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  · intro i hi
    have hv : i.val ≠ t := by simpa [Fin.ext_iff, hj] using hi
    simp only [cutoff]
    split_ifs <;> omega

private def front (d : AffineType) (t : ℕ) : Point d :=
  fun i => if i.val < t then 0 else if i.val = t then 1 else mark d i.val

private def pairFront (d : AffineType) (t : ℕ) : Point d :=
  fun i => if i.val = t + 1 then 1 else front d t i

private def firstFront (d : AffineType) : Point d :=
  fun i => if i.val = 1 then 1 else front d 2 i

private theorem first_left {d : AffineType} (j : Node d) (hj : j.val = 2)
    (hmark : mark d 1 = 1)
    (h : highest d j - dot d j (highest d) = 1) :
    Lowerable d (highest d) (firstFront d) := by
  apply lower_step j
  apply lower_only
  · simpa [firstFront, front, hj] using h
  · intro i hi
    have hv : i.val ≠ 2 := by simpa [Fin.ext_iff, hj] using hi
    simp only [highest, firstFront, front]
    split_ifs <;> first | omega | simpa only [*]

private theorem first_right {d : AffineType} (j : Node d) (hj : j.val = 1)
    (h : dot d j (firstFront d) = 1) :
    Lowerable d (firstFront d) (front d 2) := by
  apply lower_step j
  apply lower_only
  · simp [h, firstFront, front, hj]
  · intro i hi
    have hv : i.val ≠ 1 := by simpa [Fin.ext_iff, hj] using hi
    simp [firstFront, hv]

private theorem front_right {d : AffineType} (t : ℕ) (j : Node d) (hj : j.val = t + 1)
    (hm : mark d (t + 1) = 2) (h : dot d j (front d t) = 1) :
    Lowerable d (front d t) (pairFront d t) := by
  apply lower_step j
  apply lower_only
  · simp (disch := omega) [h, pairFront, front, hj, hm]
  · intro i hi
    have hv : i.val ≠ t + 1 := by simpa [Fin.ext_iff, hj] using hi
    simp [pairFront, hv]

private theorem front_left {d : AffineType} (t : ℕ) (j : Node d) (hj : j.val = t)
    (h : dot d j (pairFront d t) = 1) :
    Lowerable d (pairFront d t) (front d (t + 1)) := by
  apply lower_step j
  apply lower_only
  · simp (disch := omega) [h, pairFront, front, hj]
  · intro i hi
    have hv : i.val ≠ t := by simpa [Fin.ext_iff, hj] using hi
    simp only [pairFront, front]
    split_ifs <;> omega

private theorem b_seed (k : ℕ) : Seed (.B k) := by
  let d := AffineType.B k
  let n := k + 3
  let s : Node d := ⟨n - 1, by simp [d, n, AffineType.rank]⟩
  let j1 : Node d := ⟨1, by simp [d, AffineType.rank]⟩
  let j2 : Node d := ⟨2, by simp [d, AffineType.rank]⟩
  let jn : Node d := ⟨n, by simp [d, n, AffineType.rank]⟩
  have hn : k + 3 = n := rfl
  have hs : s.val = n - 1 := rfl
  have h1 : j1.val = 1 := rfl
  have h2 : j2.val = 2 := rfl
  have hN : jn.val = n := rfl
  refine ⟨s, by omega, by simp [scale, isShort, d, hs, hn]; omega, ?_⟩
  refine lower_trans (first_left j2 h2 (by simp [d, mark]) ?_) (lower_trans (first_right j1 h1 ?_) ?_)
  · rw [b_dot]
    simp (disch := omega) [d, bEdges, dotModel, readAt, highest, Fin.ext_iff, h2, mark, AffineType.rank] <;>
      repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  · rw [b_dot]
    simp (disch := omega) [d, bEdges, dotModel, readAt, firstFront, front, h1, AffineType.rank] <;>
      repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  refine lower_trans (lower_span (front d) 2 (n - 1) (by omega) ?_) (lower_step jn ?_)
  · intro t ht htn
    let j : Node d := ⟨t, by have : d.rank = n := rfl; omega⟩
    let j' : Node d := ⟨t + 1, by have : d.rank = n := rfl; omega⟩
    have hj : j.val = t := rfl
    have hj' : j'.val = t + 1 := rfl
    refine lower_trans (front_right t j' hj' (by simp [d, mark]; omega) ?_)
      (front_left t j hj ?_)
    · rw [b_dot]
      simp [d, bEdges, dotModel, readAt, front, mark, hj', AffineType.rank, hn,
        show ¬ t + 1 ≤ 1 by omega, show t + 1 ≠ 2 by omega, show t + 1 ≠ n by omega] <;>
        repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
    · rw [b_dot]
      by_cases h : t = 2 <;>
        simp (disch := omega) [d, bEdges, dotModel, readAt, front, pairFront, mark,
          hj, AffineType.rank, hn, h, show ¬ t ≤ 1 by omega, show t ≠ n by omega] <;>
          repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  · apply lower_only
    · rw [b_dot]
      simp (disch := omega) [d, bEdges, dotModel, readAt, front, unit, mark, hN, hs,
        Fin.ext_iff, AffineType.rank, hn] <;>
        repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
    · intro i hi
      have hv : i.val ≠ n := by simpa [Fin.ext_iff, hN] using hi
      have hi' : i.val < n + 1 := i.isLt
      simp only [front, unit, hs, Fin.ext_iff]
      split_ifs <;> omega

private theorem read_pair_before {d : AffineType} {a t : ℕ} (h : a < t) (ha : a < d.rank + 1) :
    readAt d (pairFront d t) a = 0 := by
  unfold readAt
  rw [dif_pos ha]
  simp [pairFront, front, h, show a ≠ t + 1 by omega]

private theorem read_pair_next {d : AffineType} {t : ℕ} (ht : t + 1 < d.rank + 1) :
    readAt d (pairFront d t) (t + 1) = 1 := by
  unfold readAt
  rw [dif_pos ht]
  simp [pairFront]

set_option maxHeartbeats 800000 in
private theorem d_seed (k : ℕ) : Seed (.D k) := by
  let d := AffineType.D k
  let n := k + 4
  let s : Node d := ⟨n, by simp [d, n, AffineType.rank]⟩
  let j1 : Node d := ⟨1, by simp [d, AffineType.rank]⟩
  let j2 : Node d := ⟨2, by simp [d, AffineType.rank]⟩
  let jm : Node d := ⟨n - 1, by simp [d, n, AffineType.rank]⟩
  let jb : Node d := ⟨n - 2, by simp [d, n, AffineType.rank]⟩
  have hn : k + 4 = n := rfl
  have hs : s.val = n := rfl
  have h1 : j1.val = 1 := rfl
  have h2 : j2.val = 2 := rfl
  have hm : jm.val = n - 1 := rfl
  have hb : jb.val = n - 2 := rfl
  refine ⟨s, by omega, rfl, ?_⟩
  refine lower_trans (first_left j2 h2 (by simp [d, mark]) ?_) (lower_trans (first_right j1 h1 ?_) ?_)
  · rw [d_dot]
    by_cases h : k = 0 <;>
      simp (disch := omega) [d, dEdges, dotModel, readAt, highest, Fin.ext_iff, h2, mark,
        AffineType.rank, h] <;>
        repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  · rw [d_dot]
    simp (disch := omega) [d, dEdges, dotModel, readAt, firstFront, front, h1, AffineType.rank] <;>
      repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
  let tail : Point d := fun i => if i.val = n - 2 ∨ i.val = n then 1 else 0
  refine lower_trans (lower_span (front d) 2 (n - 2) (by omega) ?_)
    (lower_trans (lower_step jm (q := tail) ?_) (lower_step jb ?_))
  · intro t ht htn
    let j : Node d := ⟨t, by have : d.rank = n := rfl; omega⟩
    let j' : Node d := ⟨t + 1, by have : d.rank = n := rfl; omega⟩
    have hj : j.val = t := rfl
    have hj' : j'.val = t + 1 := rfl
    refine lower_trans (front_right t j' hj' (by simp [d, mark, hn]; omega) ?_)
      (front_left t j hj ?_)
    · rw [d_dot]
      by_cases h : t + 1 + 2 = n <;>
        simp [d, dEdges, dotModel, readAt, front, mark, hj', AffineType.rank, hn, h,
          show ¬ t + 1 ≤ 1 by omega, show t + 1 ≠ 2 by omega, show ¬ n - 1 ≤ t + 1 by omega] <;>
          repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
    · rw [d_dot, hj, hn]
      change 2 * pairFront d t j - dotModel d (dEdges n t) (pairFront d t) = 1
      have hjv : pairFront d t j = 1 := by simp [pairFront, front, hj]
      have hnext : readAt d (pairFront d t) (t + 1) = 1 :=
        read_pair_next (by change t + 1 < k + 4 + 1; omega)
      by_cases h : t = 2
      · have he : dEdges n t = [(0, 1), (1, 1), (3, 1)] := by
          simp [dEdges, h, show n ≠ 4 by omega]
        have hz : readAt d (pairFront d t) 0 = 0 :=
          read_pair_before (by omega) (by change 0 < k + 4 + 1; omega)
        have ho : readAt d (pairFront d t) 1 = 0 :=
          read_pair_before (by omega) (by change 1 < k + 4 + 1; omega)
        have ht3 : readAt d (pairFront d t) 3 = 1 := by
          have h3 : t + 1 = 3 := by omega
          rw [← h3, hnext]
        rw [he]
        simp [dotModel, hjv, hz, ho, ht3]
      · have he : dEdges n t = [(t - 1, 1), (t + 1, 1)] := by
          simp [dEdges, h, show ¬ t ≤ 1 by omega, show t + 2 ≠ n by omega,
            show ¬ n - 1 ≤ t by omega]
        have hprev : readAt d (pairFront d t) (t - 1) = 0 :=
          read_pair_before (by omega) (by change t - 1 < k + 4 + 1; omega)
        rw [he]
        simp [dotModel, hjv, hprev, hnext]
  · apply lower_only
    · rw [d_dot]
      simp (disch := omega) [d, dEdges, dotModel, readAt, front, tail, mark, hm, AffineType.rank, hn] <;>
        repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
    · intro i hi
      have hv : i.val ≠ n - 1 := by simpa [Fin.ext_iff, hm] using hi
      have hi' : i.val < n + 1 := i.isLt
      simp only [front, tail, d, mark]
      split_ifs <;> omega
  · apply lower_only
    · rw [d_dot]
      by_cases h : k = 0 <;>
        simp (disch := omega) [d, dEdges, dotModel, readAt, tail, unit, hb, hs, Fin.ext_iff,
          AffineType.rank, hn, h] <;>
          repeat' (first | omega | fail_if_no_progress simp [dotModel, readAt, AffineType.rank] | split | split_ifs)
    · intro i hi
      have hv : i.val ≠ n - 2 := by simpa [Fin.ext_iff, hb] using hi
      simp [tail, unit, Fin.ext_iff, hv, hs]
private def nodeAt (d : AffineType) (j : ℕ) : Node d := Fin.ofNat (d.rank + 1) j

private theorem nodeAt_val (d : AffineType) (j : ℕ) (h : j < d.rank + 1) :
    (nodeAt d j).val = j := by
  change j % (d.rank + 1) = j
  exact Nat.mod_eq_of_lt h

private theorem nodeAt_self {d : AffineType} (j : Node d) : nodeAt d j.val = j :=
  Fin.ext (nodeAt_val _ _ j.isLt)

private theorem walk_up (P : ℕ → Prop) (a b : ℕ) (hab : a ≤ b) (ha : P a)
    (step : ∀ t, a ≤ t → t < b → P t → P (t + 1)) : P b := by
  have go (t : ℕ) (ht : a ≤ t) : t ≤ b → P t := by
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ha
    | succ t ht ih => exact fun htb => step t ht (by omega) (ih (by omega))
  exact go b hab le_rfl

private theorem walk_down (P : ℕ → Prop) (a b : ℕ) (hab : a ≤ b) (hb : P b)
    (step : ∀ t, a ≤ t → t < b → P (t + 1) → P t) : P a := by
  have go (t : ℕ) (ht : t ≤ b - a) : P (b - t) := by
    induction t with
    | zero => simpa using hb
    | succ t ih =>
      have he : b - (t + 1) + 1 = b - t := by omega
      exact step (b - (t + 1)) (by omega) (by omega) (he ▸ ih (by omega))
  have he : b - (b - a) = a := by omega
  exact he ▸ go (b - a) le_rfl

private theorem interval_connected (P : ℕ → Prop) (lo hi a b : ℕ)
    (hal : lo ≤ a) (hah : a ≤ hi) (hbl : lo ≤ b) (hbh : b ≤ hi) (ha : P a)
    (step : ∀ t, lo ≤ t → t < hi → (P t → P (t + 1)) ∧ (P (t + 1) → P t)) : P b := by
  by_cases h : a ≤ b
  · exact walk_up P a b h ha (fun t ht htb => (step t (by omega) (by omega)).1)
  · exact walk_down P b a (by omega) ha (fun t ht hta => (step t (by omega) (by omega)).2)

private theorem a_connected (k : ℕ) : Connected (.A (k + 1)) := by
  let d := AffineType.A (k + 1)
  let n := k + 2
  intro S s hs _ hS step i hi
  have hv (a : ℕ) (ha : a ≤ n) : (nodeAt d a).val = a := nodeAt_val d a (by
    have : d.rank = n := rfl
    omega)
  have adj (t : ℕ) (ht : 1 ≤ t) (htn : t < n) :
      cartan d (nodeAt d t) (nodeAt d (t+1)) = -1 ∧
        cartan d (nodeAt d (t+1)) (nodeAt d t) = -1 := by
    have hj := hv t (by omega)
    have hb := hv (t + 1) (by omega)
    constructor <;> rw [a_row] <;>
      simp [aEdges, rowModel, hit, hv, show k + 2 = n from rfl, hj, hb] <;>
      repeat' (first | omega | fail_if_no_progress simp [rowModel, hit, hv] | split)
  have hsl : s.val < n + 1 := s.isLt
  have hil : i.val < n + 1 := i.isLt
  have h := interval_connected (fun a => S (nodeAt d a)) 1 n s.val i.val
    (by omega) (by omega) (by omega) (by omega) (by simpa [nodeAt_self] using hS) ?_
  · simpa [nodeAt_self] using h
  · intro t ht htn
    exact ⟨fun h => step _ _ h (by rw [hv] <;> omega) (adj t ht htn).1,
      fun h => step _ _ h (by rw [hv] <;> omega) (adj t ht htn).2⟩

private theorem b_connected (k : ℕ) : Connected (.B k) := by
  let d := AffineType.B k
  let n := k + 3
  intro S s hs hl hS step i hi
  have hn : k + 3 = n := rfl
  have hv (a : ℕ) (ha : a ≤ n) : (nodeAt d a).val = a := nodeAt_val d a (by
    have : d.rank = n := rfl
    omega)
  have hsl : s.val < n + 1 := s.isLt
  have hil : i.val < n + 1 := i.isLt
  have hs' : s.val ≠ n := by
    intro h
    simp [scale, isShort, hn, h] at hl
  have adj (t : ℕ) (ht : 1 ≤ t) (htn : t < n - 1) :
      cartan d (nodeAt d t) (nodeAt d (t+1)) = -1 ∧
        cartan d (nodeAt d (t+1)) (nodeAt d t) = -1 := by
    have hj := hv t (by omega)
    have hb := hv (t + 1) (by omega)
    constructor <;> rw [b_row] <;>
      simp [bEdges, rowModel, hit, hv, hn, hj, hb] <;>
      repeat' (first | omega | fail_if_no_progress simp [rowModel, hit, hv, hn] | split)
  have core (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n - 1) : S (nodeAt d j) := by
    apply interval_connected (fun a => S (nodeAt d a)) 1 (n-1) s.val j
      (by omega) (by omega) hj hjn (by simpa [nodeAt_self] using hS)
    intro t ht htn
    exact ⟨fun h => step _ _ h (by rw [hv] <;> omega) (adj t ht htn).1,
      fun h => step _ _ h (by rw [hv] <;> omega) (adj t ht htn).2⟩
  by_cases h : i.val = n
  · have he : cartan d (nodeAt d (n - 1)) (nodeAt d n) = -1 := by
      have hj := hv (n - 1) (by omega)
      have hb := hv n le_rfl
      rw [b_row]
      simp [bEdges, rowModel, hit, hv, hn, hj, hb]
      repeat' (first | omega | fail_if_no_progress simp [rowModel, hit, hv, hn] | split)
    have hin : nodeAt d n = i := Fin.ext (by rw [hv] <;> omega)
    exact hin ▸ step _ _ (core (n-1) (by omega) le_rfl) (by rw [hv] <;> omega) he
  · simpa [nodeAt_self] using core i.val (by omega) (by omega)

private theorem c_connected (k : ℕ) : Connected (.C k) := by
  let d := AffineType.C k
  let n := k + 2
  intro S s hs hl hS step i hi
  have hn : k + 2 = n := rfl
  have hv (a : ℕ) (ha : a ≤ n) : (nodeAt d a).val = a := nodeAt_val d a (by
    have : d.rank = n := rfl
    omega)
  have hsl : s.val < n + 1 := s.isLt
  have hil : i.val < n + 1 := i.isLt
  have hs' : s.val = n := by
    by_contra h
    have hh : s.val < k + 2 := by omega
    simp [scale, isShort, hh, show 0 < s.val by omega] at hl
  have hstart : S (nodeAt d n) := by
    have he : nodeAt d n = s := Fin.ext (by rw [hv] <;> omega)
    rwa [he]
  have h := walk_down (fun a => S (nodeAt d a)) i.val n (by omega) hstart ?_
  · simpa [nodeAt_self] using h
  · intro t ht htn he
    apply step _ _ he (by rw [hv] <;> omega)
    have hj := hv t (by omega)
    have hb := hv (t + 1) (by omega)
    rw [c_row]
    simp [cEdges, rowModel, hit, hv, hn, hj, hb]
    repeat' (first | omega | fail_if_no_progress simp [rowModel, hit, hv, hn] | split)

private theorem d_connected (k : ℕ) : Connected (.D k) := by
  let d := AffineType.D k
  let n := k + 4
  intro S s hs _ hS step i hi
  have hn : k + 4 = n := rfl
  have hv (a : ℕ) (ha : a ≤ n) : (nodeAt d a).val = a := nodeAt_val d a (by
    have : d.rank = n := rfl
    omega)
  have hsl : s.val < n + 1 := s.isLt
  have hil : i.val < n + 1 := i.isLt
  have adj (t : ℕ) (ht : 1 ≤ t) (htn : t < n - 2) :
      cartan d (nodeAt d t) (nodeAt d (t+1)) = -1 ∧
        cartan d (nodeAt d (t+1)) (nodeAt d t) = -1 := by
    have hj := hv t (by omega)
    have hb := hv (t + 1) (by omega)
    constructor <;> rw [d_row] <;>
      simp [dEdges, rowModel, hit, hv, hn, hj, hb] <;>
      repeat' (first | omega | fail_if_no_progress simp [rowModel, hit, hv, hn] | split)
  have fork (j : ℕ) (hl : n - 1 ≤ j) (hh : j ≤ n) :
      cartan d (nodeAt d j) (nodeAt d (n-2)) = -1 ∧
      cartan d (nodeAt d (n-2)) (nodeAt d j) = -1 := by
    have hj := hv j hh
    have hb := hv (n - 2) (by omega)
    constructor <;> rw [d_row] <;>
      simp [dEdges, rowModel, hit, hv, hn, hj, hb] <;>
      repeat' (first | omega | fail_if_no_progress simp [rowModel, hit, hv, hn] | split)
  let start := min s.val (n - 2)
  have hstart : S (nodeAt d start) := by
    by_cases hs' : s.val ≤ n - 2
    · simpa [start, min_eq_left hs', nodeAt_self] using hS
    · rw [show start = n - 2 by dsimp [start]; omega]
      exact step _ _ (by simpa [nodeAt_self] using hS)
        (by rw [hv] <;> omega) (fork s.val (by omega) (by omega)).1
  have core (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n - 2) : S (nodeAt d j) := by
    apply interval_connected (fun a => S (nodeAt d a)) 1 (n-2) start j
      (by dsimp [start]; omega) (by dsimp [start]; omega) hj hjn hstart
    intro t ht htn
    exact ⟨fun h => step _ _ h (by rw [hv] <;> omega) (adj t ht htn).1,
      fun h => step _ _ h (by rw [hv] <;> omega) (adj t ht htn).2⟩
  by_cases h : i.val ≤ n - 2
  · simpa [nodeAt_self] using core i.val (by omega) h
  · have h' := step _ _ (core (n-2) (by omega) le_rfl)
      (by rw [hv] <;> omega) (fork i.val (by omega) (by omega)).2
    simpa [nodeAt_self] using h'
private theorem e6_seed : Seed .E6 := by
  refine ⟨(6 : Node .E6), by decide +kernel, by decide +kernel, ?_⟩
  have hbase : highest .E6 = ![0, 1, 2, 2, 3, 2, 1] := by
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have hlast : unit .E6 6 = ![0, 0, 0, 0, 0, 0, 1] := by
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  rw [hbase, hlast]
  have h1 : Lowerable .E6 ![0, 1, 2, 2, 3, 2, 1] ![0, 1, 1, 2, 3, 2, 1] := by
    apply lower_step (2 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h2 : Lowerable .E6 ![0, 1, 1, 2, 3, 2, 1] ![0, 1, 1, 2, 2, 2, 1] := by
    apply lower_step (4 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h3 : Lowerable .E6 ![0, 1, 1, 2, 2, 2, 1] ![0, 1, 1, 1, 2, 2, 1] := by
    apply lower_step (3 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h4 : Lowerable .E6 ![0, 1, 1, 1, 2, 2, 1] ![0, 0, 1, 1, 2, 2, 1] := by
    apply lower_step (1 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h5 : Lowerable .E6 ![0, 0, 1, 1, 2, 2, 1] ![0, 0, 1, 1, 2, 1, 1] := by
    apply lower_step (5 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h6 : Lowerable .E6 ![0, 0, 1, 1, 2, 1, 1] ![0, 0, 1, 1, 1, 1, 1] := by
    apply lower_step (4 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h7 : Lowerable .E6 ![0, 0, 1, 1, 1, 1, 1] ![0, 0, 0, 1, 1, 1, 1] := by
    apply lower_step (2 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h8 : Lowerable .E6 ![0, 0, 0, 1, 1, 1, 1] ![0, 0, 0, 0, 1, 1, 1] := by
    apply lower_step (3 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h9 : Lowerable .E6 ![0, 0, 0, 0, 1, 1, 1] ![0, 0, 0, 0, 0, 1, 1] := by
    apply lower_step (4 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  have h10 : Lowerable .E6 ![0, 0, 0, 0, 0, 1, 1] ![0, 0, 0, 0, 0, 0, 1] := by
    apply lower_step (5 : Node .E6)
    funext i; change Fin 7 at i; fin_cases i <;> decide +kernel
  refine lower_trans h1 ?_
  refine lower_trans h2 ?_
  refine lower_trans h3 ?_
  refine lower_trans h4 ?_
  refine lower_trans h5 ?_
  refine lower_trans h6 ?_
  refine lower_trans h7 ?_
  refine lower_trans h8 ?_
  refine lower_trans h9 ?_
  exact h10

private theorem e6_connected : Connected .E6 := by
  intro S start hz hl hs step i hi
  change Fin 7 at start i
  fin_cases start
  · exact (hz rfl).elim
  · have h3 : S 3 :=
      step 1 3 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 h3 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h4 : S 4 :=
      step 2 4 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h1 : S 1 :=
      step 3 1 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 hs (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h2 : S 2 :=
      step 4 2 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 hs (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 hs (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h4 : S 4 :=
      step 5 4 hs (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 hs (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h5 : S 5 :=
      step 6 5 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 5 4 h5 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption

private theorem e7_seed : Seed .E7 := by
  refine ⟨(7 : Node .E7), by decide +kernel, by decide +kernel, ?_⟩
  have hbase : highest .E7 = ![0, 2, 2, 3, 4, 3, 2, 1] := by
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have hlast : unit .E7 7 = ![0, 0, 0, 0, 0, 0, 0, 1] := by
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  rw [hbase, hlast]
  have h1 : Lowerable .E7 ![0, 2, 2, 3, 4, 3, 2, 1] ![0, 1, 2, 3, 4, 3, 2, 1] := by
    apply lower_step (1 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h2 : Lowerable .E7 ![0, 1, 2, 3, 4, 3, 2, 1] ![0, 1, 2, 2, 4, 3, 2, 1] := by
    apply lower_step (3 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h3 : Lowerable .E7 ![0, 1, 2, 2, 4, 3, 2, 1] ![0, 1, 2, 2, 3, 3, 2, 1] := by
    apply lower_step (4 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h4 : Lowerable .E7 ![0, 1, 2, 2, 3, 3, 2, 1] ![0, 1, 1, 2, 3, 3, 2, 1] := by
    apply lower_step (2 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h5 : Lowerable .E7 ![0, 1, 1, 2, 3, 3, 2, 1] ![0, 1, 1, 2, 3, 2, 2, 1] := by
    apply lower_step (5 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h6 : Lowerable .E7 ![0, 1, 1, 2, 3, 2, 2, 1] ![0, 1, 1, 2, 2, 2, 2, 1] := by
    apply lower_step (4 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h7 : Lowerable .E7 ![0, 1, 1, 2, 2, 2, 2, 1] ![0, 1, 1, 1, 2, 2, 2, 1] := by
    apply lower_step (3 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h8 : Lowerable .E7 ![0, 1, 1, 1, 2, 2, 2, 1] ![0, 0, 1, 1, 2, 2, 2, 1] := by
    apply lower_step (1 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h9 : Lowerable .E7 ![0, 0, 1, 1, 2, 2, 2, 1] ![0, 0, 1, 1, 2, 2, 1, 1] := by
    apply lower_step (6 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h10 : Lowerable .E7 ![0, 0, 1, 1, 2, 2, 1, 1] ![0, 0, 1, 1, 2, 1, 1, 1] := by
    apply lower_step (5 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h11 : Lowerable .E7 ![0, 0, 1, 1, 2, 1, 1, 1] ![0, 0, 1, 1, 1, 1, 1, 1] := by
    apply lower_step (4 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h12 : Lowerable .E7 ![0, 0, 1, 1, 1, 1, 1, 1] ![0, 0, 0, 1, 1, 1, 1, 1] := by
    apply lower_step (2 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h13 : Lowerable .E7 ![0, 0, 0, 1, 1, 1, 1, 1] ![0, 0, 0, 0, 1, 1, 1, 1] := by
    apply lower_step (3 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h14 : Lowerable .E7 ![0, 0, 0, 0, 1, 1, 1, 1] ![0, 0, 0, 0, 0, 1, 1, 1] := by
    apply lower_step (4 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h15 : Lowerable .E7 ![0, 0, 0, 0, 0, 1, 1, 1] ![0, 0, 0, 0, 0, 0, 1, 1] := by
    apply lower_step (5 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  have h16 : Lowerable .E7 ![0, 0, 0, 0, 0, 0, 1, 1] ![0, 0, 0, 0, 0, 0, 0, 1] := by
    apply lower_step (6 : Node .E7)
    funext i; change Fin 8 at i; fin_cases i <;> decide +kernel
  refine lower_trans h1 ?_
  refine lower_trans h2 ?_
  refine lower_trans h3 ?_
  refine lower_trans h4 ?_
  refine lower_trans h5 ?_
  refine lower_trans h6 ?_
  refine lower_trans h7 ?_
  refine lower_trans h8 ?_
  refine lower_trans h9 ?_
  refine lower_trans h10 ?_
  refine lower_trans h11 ?_
  refine lower_trans h12 ?_
  refine lower_trans h13 ?_
  refine lower_trans h14 ?_
  refine lower_trans h15 ?_
  exact h16

private theorem e7_connected : Connected .E7 := by
  intro S start hz hl hs step i hi
  change Fin 8 at start i
  fin_cases start
  · exact (hz rfl).elim
  · have h3 : S 3 :=
      step 1 3 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 h3 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h4 : S 4 :=
      step 2 4 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h1 : S 1 :=
      step 3 1 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 hs (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h2 : S 2 :=
      step 4 2 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 hs (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 hs (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h4 : S 4 :=
      step 5 4 hs (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 hs (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h5 : S 5 :=
      step 6 5 hs (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 5 4 h5 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h6 : S 6 :=
      step 7 6 hs (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 6 5 h6 (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 5 4 h5 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption

private theorem e8_seed : Seed .E8 := by
  refine ⟨(8 : Node .E8), by decide +kernel, by decide +kernel, ?_⟩
  have hbase : highest .E8 = ![0, 2, 3, 4, 6, 5, 4, 3, 2] := by
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have hlast : unit .E8 8 = ![0, 0, 0, 0, 0, 0, 0, 0, 1] := by
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  rw [hbase, hlast]
  have h1 : Lowerable .E8 ![0, 2, 3, 4, 6, 5, 4, 3, 2] ![0, 2, 3, 4, 6, 5, 4, 3, 1] := by
    apply lower_step (8 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h2 : Lowerable .E8 ![0, 2, 3, 4, 6, 5, 4, 3, 1] ![0, 2, 3, 4, 6, 5, 4, 2, 1] := by
    apply lower_step (7 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h3 : Lowerable .E8 ![0, 2, 3, 4, 6, 5, 4, 2, 1] ![0, 2, 3, 4, 6, 5, 3, 2, 1] := by
    apply lower_step (6 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h4 : Lowerable .E8 ![0, 2, 3, 4, 6, 5, 3, 2, 1] ![0, 2, 3, 4, 6, 4, 3, 2, 1] := by
    apply lower_step (5 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h5 : Lowerable .E8 ![0, 2, 3, 4, 6, 4, 3, 2, 1] ![0, 2, 3, 4, 5, 4, 3, 2, 1] := by
    apply lower_step (4 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h6 : Lowerable .E8 ![0, 2, 3, 4, 5, 4, 3, 2, 1] ![0, 2, 2, 4, 5, 4, 3, 2, 1] := by
    apply lower_step (2 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h7 : Lowerable .E8 ![0, 2, 2, 4, 5, 4, 3, 2, 1] ![0, 2, 2, 3, 5, 4, 3, 2, 1] := by
    apply lower_step (3 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h8 : Lowerable .E8 ![0, 2, 2, 3, 5, 4, 3, 2, 1] ![0, 1, 2, 3, 5, 4, 3, 2, 1] := by
    apply lower_step (1 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h9 : Lowerable .E8 ![0, 1, 2, 3, 5, 4, 3, 2, 1] ![0, 1, 2, 3, 4, 4, 3, 2, 1] := by
    apply lower_step (4 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h10 : Lowerable .E8 ![0, 1, 2, 3, 4, 4, 3, 2, 1] ![0, 1, 2, 2, 4, 4, 3, 2, 1] := by
    apply lower_step (3 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h11 : Lowerable .E8 ![0, 1, 2, 2, 4, 4, 3, 2, 1] ![0, 1, 2, 2, 4, 3, 3, 2, 1] := by
    apply lower_step (5 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h12 : Lowerable .E8 ![0, 1, 2, 2, 4, 3, 3, 2, 1] ![0, 1, 2, 2, 3, 3, 3, 2, 1] := by
    apply lower_step (4 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h13 : Lowerable .E8 ![0, 1, 2, 2, 3, 3, 3, 2, 1] ![0, 1, 1, 2, 3, 3, 3, 2, 1] := by
    apply lower_step (2 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h14 : Lowerable .E8 ![0, 1, 1, 2, 3, 3, 3, 2, 1] ![0, 1, 1, 2, 3, 3, 2, 2, 1] := by
    apply lower_step (6 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h15 : Lowerable .E8 ![0, 1, 1, 2, 3, 3, 2, 2, 1] ![0, 1, 1, 2, 3, 2, 2, 2, 1] := by
    apply lower_step (5 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h16 : Lowerable .E8 ![0, 1, 1, 2, 3, 2, 2, 2, 1] ![0, 1, 1, 2, 2, 2, 2, 2, 1] := by
    apply lower_step (4 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h17 : Lowerable .E8 ![0, 1, 1, 2, 2, 2, 2, 2, 1] ![0, 1, 1, 1, 2, 2, 2, 2, 1] := by
    apply lower_step (3 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h18 : Lowerable .E8 ![0, 1, 1, 1, 2, 2, 2, 2, 1] ![0, 0, 1, 1, 2, 2, 2, 2, 1] := by
    apply lower_step (1 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h19 : Lowerable .E8 ![0, 0, 1, 1, 2, 2, 2, 2, 1] ![0, 0, 1, 1, 2, 2, 2, 1, 1] := by
    apply lower_step (7 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h20 : Lowerable .E8 ![0, 0, 1, 1, 2, 2, 2, 1, 1] ![0, 0, 1, 1, 2, 2, 1, 1, 1] := by
    apply lower_step (6 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h21 : Lowerable .E8 ![0, 0, 1, 1, 2, 2, 1, 1, 1] ![0, 0, 1, 1, 2, 1, 1, 1, 1] := by
    apply lower_step (5 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h22 : Lowerable .E8 ![0, 0, 1, 1, 2, 1, 1, 1, 1] ![0, 0, 1, 1, 1, 1, 1, 1, 1] := by
    apply lower_step (4 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h23 : Lowerable .E8 ![0, 0, 1, 1, 1, 1, 1, 1, 1] ![0, 0, 0, 1, 1, 1, 1, 1, 1] := by
    apply lower_step (2 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h24 : Lowerable .E8 ![0, 0, 0, 1, 1, 1, 1, 1, 1] ![0, 0, 0, 0, 1, 1, 1, 1, 1] := by
    apply lower_step (3 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h25 : Lowerable .E8 ![0, 0, 0, 0, 1, 1, 1, 1, 1] ![0, 0, 0, 0, 0, 1, 1, 1, 1] := by
    apply lower_step (4 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h26 : Lowerable .E8 ![0, 0, 0, 0, 0, 1, 1, 1, 1] ![0, 0, 0, 0, 0, 0, 1, 1, 1] := by
    apply lower_step (5 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h27 : Lowerable .E8 ![0, 0, 0, 0, 0, 0, 1, 1, 1] ![0, 0, 0, 0, 0, 0, 0, 1, 1] := by
    apply lower_step (6 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  have h28 : Lowerable .E8 ![0, 0, 0, 0, 0, 0, 0, 1, 1] ![0, 0, 0, 0, 0, 0, 0, 0, 1] := by
    apply lower_step (7 : Node .E8)
    funext i; change Fin 9 at i; fin_cases i <;> decide +kernel
  refine lower_trans h1 ?_
  refine lower_trans h2 ?_
  refine lower_trans h3 ?_
  refine lower_trans h4 ?_
  refine lower_trans h5 ?_
  refine lower_trans h6 ?_
  refine lower_trans h7 ?_
  refine lower_trans h8 ?_
  refine lower_trans h9 ?_
  refine lower_trans h10 ?_
  refine lower_trans h11 ?_
  refine lower_trans h12 ?_
  refine lower_trans h13 ?_
  refine lower_trans h14 ?_
  refine lower_trans h15 ?_
  refine lower_trans h16 ?_
  refine lower_trans h17 ?_
  refine lower_trans h18 ?_
  refine lower_trans h19 ?_
  refine lower_trans h20 ?_
  refine lower_trans h21 ?_
  refine lower_trans h22 ?_
  refine lower_trans h23 ?_
  refine lower_trans h24 ?_
  refine lower_trans h25 ?_
  refine lower_trans h26 ?_
  refine lower_trans h27 ?_
  exact h28

private theorem e8_connected : Connected .E8 := by
  intro S start hz hl hs step i hi
  change Fin 9 at start i
  fin_cases start
  · exact (hz rfl).elim
  · have h3 : S 3 :=
      step 1 3 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 h3 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 h7 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h4 : S 4 :=
      step 2 4 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 h7 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h1 : S 1 :=
      step 3 1 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 hs (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 h4 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 h7 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h2 : S 2 :=
      step 4 2 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 hs (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 4 5 hs (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 h5 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 h7 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h4 : S 4 :=
      step 5 4 hs (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 5 6 hs (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 h6 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 h7 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h5 : S 5 :=
      step 6 5 hs (by decide +kernel) (by decide +kernel)
    have h7 : S 7 :=
      step 6 7 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 5 4 h5 (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 h7 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h6 : S 6 :=
      step 7 6 hs (by decide +kernel) (by decide +kernel)
    have h8 : S 8 :=
      step 7 8 hs (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 6 5 h6 (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 5 4 h5 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h7 : S 7 :=
      step 8 7 hs (by decide +kernel) (by decide +kernel)
    have h6 : S 6 :=
      step 7 6 h7 (by decide +kernel) (by decide +kernel)
    have h5 : S 5 :=
      step 6 5 h6 (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 5 4 h5 (by decide +kernel) (by decide +kernel)
    have h2 : S 2 :=
      step 4 2 h4 (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 4 3 h4 (by decide +kernel) (by decide +kernel)
    have h1 : S 1 :=
      step 3 1 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption

private theorem f4_seed : Seed .F4 := by
  refine ⟨(2 : Node .F4), by decide +kernel, by decide +kernel, ?_⟩
  have hbase : highest .F4 = ![0, 2, 3, 4, 2] := by
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have hlast : unit .F4 2 = ![0, 0, 1, 0, 0] := by
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  rw [hbase, hlast]
  have h1 : Lowerable .F4 ![0, 2, 3, 4, 2] ![0, 1, 3, 4, 2] := by
    apply lower_step (1 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have h2 : Lowerable .F4 ![0, 1, 3, 4, 2] ![0, 1, 2, 4, 2] := by
    apply lower_step (2 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have h3 : Lowerable .F4 ![0, 1, 2, 4, 2] ![0, 1, 2, 2, 2] := by
    apply lower_step (3 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have h4 : Lowerable .F4 ![0, 1, 2, 2, 2] ![0, 1, 1, 2, 2] := by
    apply lower_step (2 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have h5 : Lowerable .F4 ![0, 1, 1, 2, 2] ![0, 0, 1, 2, 2] := by
    apply lower_step (1 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have h6 : Lowerable .F4 ![0, 0, 1, 2, 2] ![0, 0, 1, 2, 0] := by
    apply lower_step (4 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  have h7 : Lowerable .F4 ![0, 0, 1, 2, 0] ![0, 0, 1, 0, 0] := by
    apply lower_step (3 : Node .F4)
    funext i; change Fin 5 at i; fin_cases i <;> decide +kernel
  refine lower_trans h1 ?_
  refine lower_trans h2 ?_
  refine lower_trans h3 ?_
  refine lower_trans h4 ?_
  refine lower_trans h5 ?_
  refine lower_trans h6 ?_
  exact h7

private theorem f4_connected : Connected .F4 := by
  intro S start hz hl hs step i hi
  change Fin 5 at start i
  fin_cases start
  · exact (hz rfl).elim
  · have h2 : S 2 :=
      step 1 2 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 2 3 h2 (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h1 : S 1 :=
      step 2 1 hs (by decide +kernel) (by decide +kernel)
    have h3 : S 3 :=
      step 2 3 hs (by decide +kernel) (by decide +kernel)
    have h4 : S 4 :=
      step 3 4 h3 (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
  · have h : scale .F4 (3 : Node .F4) ≠ scale .F4 0 := by decide +kernel
    exact (h hl).elim
  · have h : scale .F4 (4 : Node .F4) ≠ scale .F4 0 := by decide +kernel
    exact (h hl).elim

private theorem g2_seed : Seed .G2 := by
  refine ⟨(2 : Node .G2), by decide +kernel, by decide +kernel, ?_⟩
  have hbase : highest .G2 = ![0, 3, 2] := by
    funext i; change Fin 3 at i; fin_cases i <;> decide +kernel
  have hlast : unit .G2 2 = ![0, 0, 1] := by
    funext i; change Fin 3 at i; fin_cases i <;> decide +kernel
  rw [hbase, hlast]
  have h1 : Lowerable .G2 ![0, 3, 2] ![0, 3, 1] := by
    apply lower_step (2 : Node .G2)
    funext i; change Fin 3 at i; fin_cases i <;> decide +kernel
  have h2 : Lowerable .G2 ![0, 3, 1] ![0, 0, 1] := by
    apply lower_step (1 : Node .G2)
    funext i; change Fin 3 at i; fin_cases i <;> decide +kernel
  refine lower_trans h1 ?_
  exact h2

private theorem g2_connected : Connected .G2 := by
  intro S start hz hl hs step i hi
  change Fin 3 at start i
  fin_cases start
  · exact (hz rfl).elim
  · have h : scale .G2 (1 : Node .G2) ≠ scale .G2 0 := by decide +kernel
    exact (h hl).elim
  · have h1 : S 1 :=
      step 2 1 hs (by decide +kernel) (by decide +kernel)
    fin_cases i <;> first | exact (hi rfl).elim | assumption
private theorem affine_seed (d : AffineType) (hd : d ≠ .A 0) : Seed d := by
  cases d with
  | A k =>
    cases k with
    | zero => exact (hd rfl).elim
    | succ k => exact a_seed k
  | B k => exact b_seed k
  | C k => exact c_seed k
  | D k => exact d_seed k
  | E6 => exact e6_seed
  | E7 => exact e7_seed
  | E8 => exact e8_seed
  | F4 => exact f4_seed
  | G2 => exact g2_seed

private theorem affine_connected (d : AffineType) (hd : d ≠ .A 0) : Connected d := by
  cases d with
  | A k =>
    cases k with
    | zero => exact (hd rfl).elim
    | succ k => exact a_connected k
  | B k => exact b_connected k
  | C k => exact c_connected k
  | D k => exact d_connected k
  | E6 => exact e6_connected
  | E7 => exact e7_connected
  | E8 => exact e8_connected
  | F4 => exact f4_connected
  | G2 => exact g2_connected

private theorem orbit_shift (d : AffineType) (hd : d ≠ .A 0)
    (s : Node d) (hs : s.val ≠ 0) (b : ℤ) :
    ∃ w : List (Node d), ∀ u : List (Node d), ∀ i, i.val ≠ 0 →
      wordAction d w (wordAction d u (fun _ => 1)) i =
        wordAction d u (fun _ => 1) i + level d * b * cartan d s i := by
  have hn := affine_null d hd
  obtain ⟨w, hw⟩ := all_shifts hn (affine_symm d) (affine_seed d hd) (affine_connected d hd) s hs b
  refine ⟨w, fun u i _ => ?_⟩
  have hm : mass d (wordAction d u (fun _ => 1)) = level d := by
    rw [mass_action hn]
    simp [mass, level]
  exact congrFun (hw _ hm) i

end OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4

theorem OMA.solution : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro d hd s hs b
  exact OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4.orbit_shift d hd s hs b
