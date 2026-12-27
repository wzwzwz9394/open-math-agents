import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012

namespace OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1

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

private noncomputable def coords (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (x : M.Group) : Fin (d.rank + 1) → ℤ :=
  let w := Classical.choose (M.toCoxeterSystem.exists_isReduced x)
  w.foldr (fun s (v : Fin (d.rank + 1) → ℤ) i => v i - cartan d s i * v s) (fun _ => 1)

/-- The finite diagram involution induced by the longest element. -/
private def opposite (d : AffineType) (i : Fin (d.rank + 1)) : Fin (d.rank + 1) :=
  Fin.ofNat (d.rank + 1) (match d with
    | .A k => k + 2 - i.val
    | .D k => if k % 2 = 1 ∧ i.val = k + 3 then k + 4
              else if k % 2 = 1 ∧ i.val = k + 4 then k + 3 else i.val
    | .E6 => if i.val = 1 then 6 else if i.val = 6 then 1
              else if i.val = 3 then 5 else if i.val = 5 then 3 else i.val
    | _ => i.val)

private def reflect (d : AffineType) (s : Node d) (v : Point d) : Point d :=
  fun i => v i - cartan d s i * v s

private def wordAction (d : AffineType) (w : List (Node d)) (v : Point d) : Point d :=
  w.foldr (reflect d) v

private theorem level_pos (d : AffineType) : 0 < level d := by
  have hmark (j : Fin (d.rank + 1)) : 0 ≤ mark d j.val := by
    cases d with
    | A k => simp [mark]
    | B k => simp only [mark]; split_ifs <;> norm_num
    | C k => simp only [mark]; split_ifs <;> norm_num
    | D k => simp only [mark]; split_ifs <;> norm_num
    | E6 => change Fin 7 at j; fin_cases j <;> decide +kernel
    | E7 => change Fin 8 at j; fin_cases j <;> decide +kernel
    | E8 => change Fin 9 at j; fin_cases j <;> decide +kernel
    | F4 => change Fin 5 at j; fin_cases j <;> decide +kernel
    | G2 => change Fin 3 at j; fin_cases j <;> decide +kernel
  have hone : mark d (0 : Fin (d.rank + 1)).val = 1 := by
    cases d <;> simp [mark]
  have hs : mark d (0 : Fin (d.rank + 1)).val ≤ level d :=
    Finset.single_le_sum (f := fun j : Fin (d.rank + 1) => mark d j.val)
      (fun j _ => hmark j) (Finset.mem_univ 0)
  omega

private theorem eval_word {d : AffineType} {M : CoxeterMatrix (Node d)}
    {act : M.Group →* Equiv.Perm (Point d)}
    (ha : ∀ s v, act (M.simple s) v = reflect d s v)
    (w : List (Node d)) (v : Point d) :
    act (M.toCoxeterSystem.wordProd w) v = wordAction d w v := by
  induction w with
  | nil => simp [wordAction]
  | cons s w ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, Equiv.Perm.mul_apply,
      CoxeterMatrix.toCoxeterSystem_simple, ha, ih]
    rfl

private theorem coords_action {d : AffineType} {M : CoxeterMatrix (Node d)}
    {act : M.Group →* Equiv.Perm (Point d)}
    (ha : ∀ s v, act (M.simple s) v = reflect d s v) (x : M.Group) :
    coords d M x = act x (fun _ => 1) := by
  unfold coords
  conv_rhs => rw [(Classical.choose_spec (M.toCoxeterSystem.exists_isReduced x)).2, eval_word ha]
  rfl

private theorem coords_word_mul {d : AffineType} {M : CoxeterMatrix (Node d)}
    {act : M.Group →* Equiv.Perm (Point d)}
    (ha : ∀ s v, act (M.simple s) v = reflect d s v)
    (w : List (Node d)) (x : M.Group) :
    coords d M (M.toCoxeterSystem.wordProd w * x) = wordAction d w (coords d M x) := by
  rw [coords_action ha, coords_action ha, map_mul, Equiv.Perm.mul_apply, eval_word ha]


private def Shift (d : AffineType) (delta : Point d) : Prop :=
  ∃ w : List (Node d), ∀ u : List (Node d), ∀ i, i.val ≠ 0 →
    wordAction d w (wordAction d u (fun _ => 1)) i =
      wordAction d u (fun _ => 1) i + delta i

private theorem wordAction_append (d : AffineType) (w u : List (Node d)) (v : Point d) :
    wordAction d (w ++ u) v = wordAction d w (wordAction d u v) := by
  simp [wordAction, List.foldr_append]

private theorem Shift.add {d : AffineType} {a b : Point d}
    (ha : Shift d a) (hb : Shift d b) : Shift d (fun i => a i + b i) := by
  obtain ⟨w, hw⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨w ++ t, fun u i hi => ?_⟩
  rw [wordAction_append, ← wordAction_append d t u, hw _ i hi,
    wordAction_append, ht _ i hi]
  ring

private theorem shift_of_word (d : AffineType)
    (hs : ∀ s : Node d, s.val ≠ 0 → ∀ b : ℤ,
      Shift d (fun i => level d * b * cartan d s i))
    (a : Point d) (w : List (Node d)) (hw : ∀ s ∈ w, s.val ≠ 0) :
    Shift d (fun i => level d * (a i - wordAction d w a i)) := by
  induction w with
  | nil =>
    refine ⟨[], fun u i hi => ?_⟩
    simp [wordAction]
  | cons s w ih =>
    obtain ⟨t, ht⟩ := (ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))).add
      (hs s (hw s (by simp)) (wordAction d w a s))
    refine ⟨t, fun u i hi => ?_⟩
    rw [ht u i hi]
    change _ + (_ + _) = _ + level d * (a i - reflect d s (wordAction d w a) i)
    unfold reflect
    ring

/-- The sign criterion for the dominant chamber. -/
def H1 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Node d)), (∀ i j, M.M i j = d.exponent i j) →
      ∀ x, IsDominant M x ↔ ∀ i, i.val ≠ 0 → 0 < coords d M x i

/-- The reflection formulas define an action of the marked Coxeter group. -/
def H2 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∀ (M : CoxeterMatrix (Node d)), (∀ i j, M.M i j = d.exponent i j) →
      ∃ act : M.Group →* Equiv.Perm (Point d),
        ∀ s v, act (M.simple s) v = reflect d s v

/-- A word in the finite generators realizes opposition on finite coordinates. -/
def H3 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 →
    ∃ w : List (Node d), (∀ s ∈ w, s.val ≠ 0) ∧ ∀ v i, i.val ≠ 0 →
      wordAction d w v i = -v (opposite d i)

/-- Each finite Cartan row gives translations on the base point orbit. -/
def H4 : Prop :=
  ∀ (d : AffineType), d ≠ .A 0 → ∀ s : Node d, s.val ≠ 0 → ∀ b : ℤ,
    Shift d (fun i => level d * b * cartan d s i)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro hsign haction hopposition htranslation d hd M hm y hy
  obtain ⟨act, ha⟩ := haction d hd M hm
  obtain ⟨w, hfinite, hw⟩ := hopposition d hd
  let q : Point d := fun i => coords d M y i / level d + 1
  obtain ⟨t, ht⟩ := shift_of_word d (htranslation d hd) q w hfinite
  let z := M.toCoxeterSystem.wordProd t * M.toCoxeterSystem.wordProd w * y
  have hz (i : Node d) (hi : i.val ≠ 0) : coords d M z i =
      (coords d M y i / level d + 2) * level d - coords d M y (opposite d i) % level d := by
    change coords d M (_ * _ * y) i = _
    let u := Classical.choose (M.toCoxeterSystem.exists_isReduced y)
    have hu : coords d M y = wordAction d u (fun _ => 1) := rfl
    rw [mul_assoc, coords_word_mul ha, coords_word_mul ha, hu]
    change wordAction d t (wordAction d w (wordAction d u (fun _ => 1))) i = _
    have hcat : wordAction d (w ++ u) (fun _ => 1) =
        wordAction d w (wordAction d u (fun _ => 1)) := by
      simp [wordAction, List.foldr_append]
    rw [← hcat, ht (w ++ u) i hi, hcat, hw _ _ hi, ← hu]
    change _ + level d * (q i - wordAction d w q i) = _
    rw [hw q i hi]
    dsimp [q]
    have he := Int.emod_add_mul_ediv (coords d M y (opposite d i)) (level d)
    linear_combination he
  have hp (i : Node d) (hi : i.val ≠ 0) := (hsign d hd M hm y).mp hy i hi
  refine ⟨z, (hsign d hd M hm z).mpr ?_, fun i hi => ⟨(hp i hi).le, hz i hi⟩⟩
  intro i hi
  rw [hz i hi]
  have hl := level_pos d
  have hq := Int.ediv_nonneg (hp i hi).le hl.le
  have hr := Int.emod_lt_of_pos (coords d M y (opposite d i)) hl
  have hmul := mul_nonneg hq hl.le
  rw [add_mul, two_mul]
  linarith

end OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
