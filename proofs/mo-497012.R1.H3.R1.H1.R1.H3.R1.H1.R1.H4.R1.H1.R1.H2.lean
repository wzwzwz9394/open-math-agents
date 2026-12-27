import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012
open OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
open scoped BigOperators

namespace OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.Geometry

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

private noncomputable def boxFloor (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (z : M.Group) (i : Fin (d.rank + 1)) : ℤ :=
  if i.val = 0 then 0 else (coords d M z i - 1) / level d

private noncomputable def finiteAction (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (g : M.Group) (v : Fin (d.rank + 1) → ℤ) : Fin (d.rank + 1) → ℤ :=
  let w := Classical.choose (M.toCoxeterSystem.exists_isReduced g)
  w.foldr (fun s (v : Fin (d.rank + 1) → ℤ) i => v i - cartan d s i * v s) v

/-- The leading alcove of the periodic column when the lower box corner of z is acted on by g.
Use residues in the interval from one through the level, so the division works at endpoints. -/
private def AtCorner (d : AffineType) (M : CoxeterMatrix (Fin (d.rank + 1)))
    (g z u : M.Group) : Prop :=
  ∀ i, i.val ≠ 0 →
    coords d M u (opposite d i) =
      finiteAction d M g (boxFloor d M z) (opposite d i) * level d -
        ((coords d M z i - 1) % level d + 1)

private abbrev Node (d : AffineType) := Fin (d.rank + 1)
private abbrev Point (d : AffineType) := Node d → ℤ


private def reflect (d : AffineType) (s : Node d) (v : Point d) : Point d :=
  fun i => v i - cartan d s i * v s

private def PairData (m : ℕ) (a b : ℤ) : Prop :=
  (m = 2 ∧ a = 0 ∧ b = 0) ∨
  (m = 3 ∧ a = -1 ∧ b = -1) ∨
  (m = 4 ∧ a = -1 ∧ b = -2) ∨
  (m = 4 ∧ a = -2 ∧ b = -1) ∨
  (m = 6 ∧ a = -1 ∧ b = -3) ∨
  (m = 6 ∧ a = -3 ∧ b = -1)

private theorem PairData.swap {m a b} (h : PairData m a b) : PairData m b a := by
  unfold PairData at *
  tauto

private theorem exponent_symm (d : AffineType) (i j : Node d) :
    d.exponent i j = d.exponent j i := by
  by_cases h : i = j
  · rw [h]
  · simp [AffineType.exponent, h, Ne.symm h, min_comm, max_comm]

private theorem cartan_diag (d : AffineType) (i : Node d) : cartan d i i = 2 := by
  simp [cartan, AffineType.exponent]

private theorem edges (d : AffineType) (hd : d ≠ .A 0) {i j : ℕ}
    (h : i < j) (hj : j ≤ d.rank) :
    let m := d.edgeLabel i j
    let value := fun s => match m with
      | 1 => (2 : ℤ)
      | 3 => -1
      | 4 => if isShort d s then -2 else -1
      | 6 => if isShort d s then -3 else -1
      | _ => 0
    PairData m (value i) (value j) := by
  cases d with
  | A k =>
    cases k with
    | zero => exact (hd rfl).elim
    | succ k =>
      simp only [AffineType.edgeLabel]
      split_ifs <;> simp [PairData]
  | B k =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank]
  | C k =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank] <;> omega
  | D k =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp [PairData]
  | E6 =>
    simp only [AffineType.edgeLabel, exceptionalELabel]
    split_ifs <;> simp [PairData]
  | E7 =>
    simp only [AffineType.edgeLabel, exceptionalELabel]
    split_ifs <;> simp [PairData]
  | E8 =>
    simp only [AffineType.edgeLabel, exceptionalELabel]
    split_ifs <;> simp [PairData]
  | F4 =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank]
  | G2 =>
    simp only [AffineType.edgeLabel]
    split_ifs <;> simp_all [PairData, isShort, AffineType.rank]

private theorem pairData (d : AffineType) (hd : d ≠ .A 0) (i j : Node d) (h : i ≠ j) :
    PairData (d.exponent i j) (cartan d i j) (cartan d j i) := by
  have forward (s t : Node d) (hst : s.val < t.val) :
      PairData (d.exponent s t) (cartan d s t) (cartan d t s) := by
    have hne : s ≠ t := fun he => (Nat.ne_of_lt hst) (congrArg Fin.val he)
    have he : d.exponent s t = d.edgeLabel s.val t.val := by
      simp [AffineType.exponent, hne, min_eq_left hst.le, max_eq_right hst.le]
    simpa only [cartan, ← exponent_symm d s t, he] using
      edges d hd hst (Nat.le_of_lt_succ t.isLt)
  rcases lt_or_gt_of_ne (fun he => h (Fin.ext he)) with hlt | hgt
  · exact forward i j hlt
  · rw [exponent_symm]
    exact (forward j i hgt).swap

private def reflection (d : AffineType) (i : Node d) : Equiv.Perm (Point d) where
  toFun := reflect d i
  invFun := reflect d i
  left_inv v := by
    funext j
    simp only [reflect, cartan_diag]
    ring
  right_inv v := by
    funext j
    simp only [reflect, cartan_diag]
    ring

private theorem reflection_apply (d : AffineType) (s : Node d) (v : Point d) (i : Node d) :
    reflection d s v i = v i - cartan d s i * v s := rfl

private theorem pair_power (d : AffineType) {i j : Node d} {m : ℕ}
    (h : PairData m (cartan d i j) (cartan d j i)) :
    (reflection d i * reflection d j) ^ m = 1 := by
  apply Equiv.ext
  intro v
  funext k
  rcases h with ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ |
    ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩ | ⟨rfl, ha, hb⟩
  all_goals
    simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      reflection_apply, cartan_diag, ha, hb]
    ring

private theorem action_exists (d : AffineType) (hd : d ≠ .A 0)
    (M : CoxeterMatrix (Node d)) (hm : ∀ i j, M.M i j = d.exponent i j) :
    ∃ act : M.Group →* Equiv.Perm (Point d),
      ∀ s v, act (M.simple s) v = reflect d s v := by
  have h : M.IsLiftable (reflection d) := by
    intro i j
    by_cases hij : i = j
    · subst j
      rw [hm, AffineType.exponent, if_pos rfl, pow_one]
      apply Equiv.ext
      intro v
      exact (reflection d i).left_inv v
    · rw [hm]
      exact pair_power d (pairData d hd i j hij)
  refine ⟨M.toCoxeterSystem.lift ⟨reflection d, h⟩, ?_⟩
  intro s v
  rw [← CoxeterMatrix.toCoxeterSystem_simple, CoxeterSystem.lift_apply_simple]
  rfl

private theorem eval_word {d : AffineType} {M : CoxeterMatrix (Node d)}
    {act : M.Group →* Equiv.Perm (Point d)}
    (ha : ∀ s v, act (M.simple s) v = reflect d s v)
    (w : List (Node d)) (v : Point d) :
    act (M.toCoxeterSystem.wordProd w) v = w.foldr (reflect d) v := by
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [CoxeterSystem.wordProd_cons, map_mul, Equiv.Perm.mul_apply,
      CoxeterMatrix.toCoxeterSystem_simple, ha, ih]
    rfl

section Gallery

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W) (c : W → B → ℤ)

private def zig (i j : B) : ℕ → List B
  | 0 => []
  | n + 1 => i :: zig j i n

@[simp] private theorem zig_length (i j : B) (n : ℕ) :
    (zig i j n).length = n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih => simp [zig, ih]

private theorem reverse_zig (i j : B) (n : ℕ) :
    (zig i j n).reverse = CoxeterSystem.alternatingWord j i n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    simp [zig, List.concat_eq_append, ih, CoxeterSystem.alternatingWord]

private def follow (x : W) (w : List B) : W :=
  cs.wordProd w.reverse * x

private theorem follow_cons (x : W) (i : B) (w : List B) :
    follow cs x (i :: w) = follow cs (cs.simple i * x) w := by
  simp [follow, CoxeterSystem.wordProd_append, mul_assoc]

private theorem follow_braid (x : W) (i j : B) :
    follow cs x (zig i j (M i j)) = follow cs x (zig j i (M i j)) := by
  unfold follow
  rw [reverse_zig, reverse_zig]
  congr 1
  have h := cs.wordProd_braidWord_eq j i
  change cs.wordProd (CoxeterSystem.alternatingWord j i (M j i)) =
    cs.wordProd (CoxeterSystem.alternatingWord i j (M i j)) at h
  rwa [M.symmetric j i] at h

private def Down : W → List B → Prop
  | _, [] => True
  | x, i :: w => c x i < 0 ∧ Down (cs.simple i * x) w

private def ZeroEnd : W → List B → Prop
  | _, [] => False
  | x, [i] => c x i = 0
  | x, i :: j :: w => c x i < 0 ∧ ZeroEnd (cs.simple i * x) (j :: w)

private theorem two_routes (x : W) (i j : B) (a b : ℤ)
    (h : PairData (M i j) a b)
    (hii : ∀ y, c (cs.simple i * y) i = -c y i)
    (hjj : ∀ y, c (cs.simple j * y) j = -c y j)
    (hij' : ∀ y, c (cs.simple i * y) j = c y j - a * c y i)
    (hji' : ∀ y, c (cs.simple j * y) i = c y i - b * c y j)
    (hi : c x i < 0) :
    (c x j < 0 → Down cs c x (zig i j (M i j))) ∧
    (c x j = 0 → ZeroEnd cs c x (zig i j (M i j))) := by
  rcases h with ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩ |
    ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩ | ⟨hm, rfl, rfl⟩
  all_goals
    simp only [hm, zig, Down, ZeroEnd, hii, hjj, hij', hji']
    constructor <;> intro hj
    all_goals repeat' apply And.intro
    all_goals first | trivial | omega

-- A path from the identity using only reflections at positive coordinates.
private inductive Reach : ℕ → W → Prop
  | base : Reach 0 1
  | step {n x} (hx : Reach n x) (i : B) (hi : 0 < c x i) :
      Reach (n + 1) (cs.simple i * x)

private theorem turn_back (x : W) (i : B) : cs.simple i * (cs.simple i * x) = x :=
  cs.simple_mul_simple_cancel_left i

private theorem restore
    (flip : ∀ x i, c (cs.simple i * x) i = -c x i)
    (x : W) (w : List B) (h : Down cs c x w) (n : ℕ)
    (hr : Reach cs c n (follow cs x w)) : Reach cs c (n + w.length) x := by
  induction w generalizing x with
  | nil => simpa [follow] using hr
  | cons i w ih =>
    rw [follow_cons] at hr
    have hd : c x i < 0 ∧ Down cs c (cs.simple i * x) w := h
    have hpos : 0 < c (cs.simple i * x) i := by rw [flip]; omega
    have hs := Reach.step (ih _ hd.2 hr) i hpos
    rw [turn_back] at hs
    exact hs

private def CanRemove (n : ℕ) (x : W) : Prop :=
  ∀ i, c x i ≤ 0 → c x i < 0 ∧ ∃ k, k + 1 = n ∧ Reach cs c k (cs.simple i * x)

private theorem consume {bound n : ℕ}
    (ih : ∀ k < bound, ∀ y, Reach cs c k y → CanRemove cs c k y)
    (hn : n < bound) (x : W) (w : List B)
    (hr : Reach cs c n x) (h : Down cs c x w) :
    ∃ k, k + w.length = n ∧ Reach cs c k (follow cs x w) := by
  induction w generalizing n x with
  | nil => exact ⟨n, rfl, by simpa [follow] using hr⟩
  | cons i w hw =>
    have hd : c x i < 0 ∧ Down cs c (cs.simple i * x) w := h
    obtain ⟨_, k, hk, hrk⟩ := ih n hn x hr i hd.1.le
    obtain ⟨l, hl, hrl⟩ := hw (n := k) (by omega) (cs.simple i * x) hrk hd.2
    exact ⟨l, by simp only [List.length_cons]; omega, by rwa [follow_cons]⟩

private theorem no_zero_end {bound n : ℕ}
    (ih : ∀ k < bound, ∀ y, Reach cs c k y → CanRemove cs c k y)
    (hn : n < bound) (x : W) (w : List B)
    (hr : Reach cs c n x) (h : ZeroEnd cs c x w) : False := by
  induction w generalizing n x with
  | nil => exact h
  | cons i w hw =>
    cases w with
    | nil =>
      have hz : c x i = 0 := h
      have hh := (ih n hn x hr i hz.le).1
      omega
    | cons j w =>
      have hh : c x i < 0 ∧ ZeroEnd cs c (cs.simple i * x) (j :: w) := h
      obtain ⟨_, k, hk, hrk⟩ := ih n hn x hr i hh.1.le
      exact hw (n := k) (by omega) (cs.simple i * x) hrk hh.2

private theorem removable
    (base : ∀ i, 0 < c 1 i)
    (flip : ∀ x i, c (cs.simple i * x) i = -c x i)
    (pair : ∀ x i j, i ≠ j → 1 < M i j → c x i < 0 →
      (c x j < 0 → Down cs c x (zig i j (M i j))) ∧
      (c x j = 0 → ZeroEnd cs c x (zig i j (M i j))))
    (edge : ∀ i j, i ≠ j → 1 < M i j)
    (n : ℕ) (x : W) (hr : Reach cs c n x) : CanRemove cs c n x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases hr with
    | base => exact fun i h => (not_lt_of_ge h (base i)).elim
    | @step n y hy j hj =>
      intro i hi
      have hj' : c (cs.simple j * y) j < 0 := by rw [flip]; omega
      by_cases he : i = j
      · subst i
        exact ⟨hj', n, rfl, by rwa [turn_back]⟩
      let z := cs.simple j * y
      change c z i ≤ 0 at hi
      have hji := edge j i (Ne.symm he)
      have hm := M.symmetric j i
      obtain ⟨m, hsize⟩ := Nat.exists_eq_succ_of_ne_zero (show M j i ≠ 0 by omega)
      have hm0 : m ≠ 0 := by omega
      obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have routes := pair z j i (Ne.symm he) hji hj'
      -- A zero coordinate would give a zero after a shorter path.
      have hit : c z i < 0 := by
        by_contra hn
        have hz : c z i = 0 := by omega
        have hzpath := routes.2 hz
        rw [hsize] at hzpath
        have hzpath' : ZeroEnd cs c (cs.simple j * z) (zig i j (p + 1)) := hzpath.2
        rw [show cs.simple j * z = y from turn_back cs y j] at hzpath'
        exact no_zero_end cs c ih (Nat.lt_succ_self n) y _ hy hzpath'
      -- Follow the braid beginning with the known last generator.
      -- Reverse the other braid to obtain a path ending with the requested generator.
      have hdown := routes.1 hit
      have hother := (pair z i j he (edge i j he) hit).1 hj'
      rw [← hm] at hother
      have hsame := follow_braid cs z j i
      rw [hsize] at hdown hother hsame
      have htail : Down cs c (cs.simple j * z) (zig i j (p + 1)) := hdown.2
      rw [show cs.simple j * z = y from turn_back cs y j] at htail
      obtain ⟨k, hk, hreach⟩ :=
        consume cs c ih (Nat.lt_succ_self n) y _ hy htail
      rw [show y = cs.simple j * z from (turn_back cs y j).symm,
        ← follow_cons, ← show zig j i ((p + 1) + 1) = j :: zig i j (p + 1) from rfl,
        hsame, show zig i j ((p + 1) + 1) = i :: zig j i (p + 1) from rfl,
        follow_cons] at hreach
      have htail' : Down cs c (cs.simple i * z) (zig j i (p + 1)) := hother.2
      have hend := restore cs c flip _ _ htail' k hreach
      refine ⟨hit, n, rfl, ?_⟩
      simp only [zig_length] at hk hend
      rwa [hk] at hend

private theorem reach_length_unique
    (base : ∀ i, 0 < c 1 i)
    (flip : ∀ x i, c (cs.simple i * x) i = -c x i)
    (rem : ∀ n x, Reach cs c n x → CanRemove cs c n x)
    {n k : ℕ} {x : W} (hn : Reach cs c n x) (hk : Reach cs c k x) : n = k := by
  induction hn generalizing k with
  | base =>
    have aux (y : W) (h : Reach cs c k y) (he : y = 1) : 0 = k := by
      cases h with
      | base => rfl
      | @step l u hu i hi =>
        have hneg := flip u i
        rw [he] at hneg
        have hpos := base i
        omega
    exact aux 1 hk rfl
  | @step n y hy i hi ih =>
    have hneg : c (cs.simple i * y) i < 0 := by rw [flip]; omega
    obtain ⟨_, l, hl, hr⟩ := rem k _ hk i hneg.le
    rw [turn_back] at hr
    have he := ih hr
    omega

private theorem reach_le_word
    (rem : ∀ n x, Reach cs c n x → CanRemove cs c n x)
    (w : List B) : ∃ n ≤ w.length, Reach cs c n (cs.wordProd w) := by
  induction w with
  | nil => exact ⟨0, le_rfl, by simpa using Reach.base (cs := cs) (c := c)⟩
  | cons i w ih =>
    obtain ⟨n, hn, hr⟩ := ih
    rw [CoxeterSystem.wordProd_cons]
    by_cases h : 0 < c (cs.wordProd w) i
    · exact ⟨n + 1, Nat.succ_le_succ hn, Reach.step hr i h⟩
    · obtain ⟨_, k, hk, hkr⟩ := rem n _ hr i (le_of_not_gt h)
      exact ⟨k, by simp only [List.length_cons]; omega, hkr⟩

private theorem length_le_reach {n : ℕ} {x : W} (h : Reach cs c n x) :
    cs.length x ≤ n := by
  induction h with
  | base => simp
  | @step n y hy i hi ih =>
    have h := cs.length_mul_le (cs.simple i) y
    rw [cs.length_simple] at h
    omega

private theorem sign_criterion
    (base : ∀ i, 0 < c 1 i)
    (flip : ∀ x i, c (cs.simple i * x) i = -c x i)
    (rem : ∀ n x, Reach cs c n x → CanRemove cs c n x)
    (x : W) (i : B) : cs.length x < cs.length (cs.simple i * x) ↔ 0 < c x i := by
  have reach (y : W) : Reach cs c (cs.length y) y := by
    obtain ⟨w, hw, he⟩ := cs.exists_isReduced y
    obtain ⟨n, hn, hr⟩ := reach_le_word cs c rem w
    rw [← he] at hr
    rw [← hw.eq, ← he] at hn
    have hl := length_le_reach cs c hr
    exact (Nat.le_antisymm hn hl) ▸ hr
  have eqLength (y : W) (n : ℕ) (h : Reach cs c n y) : n = cs.length y :=
    reach_length_unique cs c base flip rem h (reach y)
  constructor
  · intro h
    by_contra hn
    obtain ⟨_, k, hk, hkr⟩ := rem _ x (reach x) i (le_of_not_gt hn)
    have := eqLength _ _ hkr
    omega
  · intro h
    have := eqLength _ _ (Reach.step (reach x) i h)
    omega

end Gallery


private def wordAction (d : AffineType) (w : List (Node d)) (v : Point d) : Point d :=
  w.foldr (reflect d) v


private def mass (d : AffineType) (v : Point d) : ℤ :=
  ∑ j : Node d, mark d j.val * v j

private def dot (d : AffineType) (s : Node d) (p : Point d) : ℤ :=
  ∑ j : Node d, cartan d s j * p j


private def Null (d : AffineType) : Prop :=
  ∀ s, dot d s (fun j => mark d j.val) = 0


private theorem mark_zero (d : AffineType) : mark d 0 = 1 := by
  cases d <;> simp [mark]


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
    simp [cartan_diag]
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

private theorem positive_orbit
    {d : AffineType} (hd : d ≠ .A 0) {M : CoxeterMatrix (Node d)}
    (hm : ∀ i j, M.M i j = d.exponent i j)
    {act : M.Group →* Equiv.Perm (Point d)}
    (ha : ∀ s v, act (M.simple s) v = reflect d s v)
    (v : Point d) (hv : ∀ i, 0 < v i) :
    (∀ g i, M.toCoxeterSystem.length g < M.toCoxeterSystem.length (M.simple i * g) ↔
      0 < act g v i) ∧
    (∀ g, (∀ i, 0 < act g v i) → g = 1) := by
  let c (g : M.Group) : Point d := act g v
  have hbase (i : Node d) : 0 < c 1 i := by simpa [c] using hv i
  have hstep (i j : Node d) (y : M.Group) :
      c (M.toCoxeterSystem.simple i * y) j = c y j - cartan d i j * c y i := by
    simp only [c, map_mul, Equiv.Perm.mul_apply, CoxeterMatrix.toCoxeterSystem_simple,
      ha, reflect]
  have hflip (y : M.Group) (i : Node d) :
      c (M.toCoxeterSystem.simple i * y) i = -c y i := by
    rw [hstep, cartan_diag]
    ring
  have hedge (i j : Node d) (hne : i ≠ j) : 1 < M i j := by
    have hp := pairData d hd i j hne
    rw [← hm] at hp
    rcases hp with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ |
      ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
  have hrem := removable M.toCoxeterSystem c hbase hflip
    (fun y i j hn _ hneg => two_routes M.toCoxeterSystem c y i j _ _
      (by rw [hm]; exact pairData d hd i j hn)
      (fun u => hflip u i) (fun u => hflip u j) (hstep i j) (hstep j i) hneg) hedge
  constructor
  · intro g i
    simpa only [CoxeterMatrix.toCoxeterSystem_simple] using
      sign_criterion M.toCoxeterSystem c hbase hflip hrem g i
  · intro g hg
    obtain ⟨w, _, hw⟩ := M.toCoxeterSystem.exists_isReduced g
    obtain ⟨n, _, hn⟩ := reach_le_word M.toCoxeterSystem c hrem w
    rw [← hw] at hn
    cases hn with
    | base => rfl
    | @step n x hx i hi =>
      have hp : 0 < c (M.toCoxeterSystem.simple i * x) i := hg i
      rw [hflip] at hp
      omega

private theorem shift_fold (d : AffineType) (w : List (Node d))
    (hw : ∀ i ∈ w, i.val ≠ 0) (v : Point d) (b : ℤ) :
    wordAction d w (fun i => v i + if i.val = 0 then b else 0) =
      fun i => wordAction d w v i + if i.val = 0 then b else 0 := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have hs := hw s (by simp)
    have ht : ∀ i ∈ w, i.val ≠ 0 := fun i hi => hw i (List.mem_cons_of_mem _ hi)
    funext i
    change reflect d s (wordAction d w (fun j => v j + if j.val = 0 then b else 0)) i =
      reflect d s (wordAction d w v) i + if i.val = 0 then b else 0
    rw [ih ht]
    simp only [reflect, if_neg hs, add_zero]
    ring

private theorem eval_finiteAction {d : AffineType} {M : CoxeterMatrix (Node d)}
    {act : M.Group →* Equiv.Perm (Point d)}
    (ha : ∀ s v, act (M.simple s) v = reflect d s v) (g : M.Group) (v : Point d) :
    finiteAction d M g v = act g v := by
  let h := M.toCoxeterSystem.exists_isReduced g
  conv_rhs => rw [(Classical.choose_spec h).2, eval_word ha]
  rfl

private theorem opposite_perm (d : AffineType) (i : Node d) (hi : i.val ≠ 0) :
    (opposite d i).val ≠ 0 ∧ opposite d (opposite d i) = i := by
  cases d with
  | A k =>
    have hv (j : Node (.A k)) (hj : j.val ≠ 0) :
        (opposite (.A k) j).val = k + 2 - j.val := by
      have hlt : j.val < k + 2 := j.isLt
      change (k + 2 - j.val) % (k + 2) = k + 2 - j.val
      exact Nat.mod_eq_of_lt (by omega)
    have hj0 : (opposite (.A k) i).val ≠ 0 := by
      have hlt : i.val < k + 2 := i.isLt
      rw [hv i hi]
      omega
    refine ⟨hj0, Fin.ext ?_⟩
    rw [hv _ hj0, hv _ hi]
    have hlt : i.val < k + 2 := i.isLt
    omega
  | D k =>
    have hv (j : Node (.D k)) :
        (opposite (.D k) j).val =
          if k % 2 = 1 ∧ j.val = k + 3 then k + 4
          else if k % 2 = 1 ∧ j.val = k + 4 then k + 3 else j.val := by
      have hj : j.val < k + 5 := j.isLt
      change (if k % 2 = 1 ∧ j.val = k + 3 then k + 4
        else if k % 2 = 1 ∧ j.val = k + 4 then k + 3 else j.val) % (k + 5) = _
      split_ifs <;> apply Nat.mod_eq_of_lt <;> omega
    constructor
    · rw [hv]
      split_ifs <;> omega
    · apply Fin.ext
      rw [hv, hv]
      split_ifs <;> omega
  | E6 =>
    change Fin 7 at i
    fin_cases i <;> norm_num [opposite, Fin.ofNat, AffineType.rank, Fin.ext_iff] at * <;> rfl
  | B k => simp [opposite, hi]
  | C k => simp [opposite, hi]
  | E7 => simp [opposite, hi]
  | E8 => simp [opposite, hi]
  | F4 => simp [opposite, hi]
  | G2 => simp [opposite, hi]

private theorem coords_mass {d : AffineType} (hd : d ≠ .A 0)
    (M : CoxeterMatrix (Node d)) (g : M.Group) : mass d (coords d M g) = level d := by
  unfold coords
  change mass d (wordAction d _ (fun _ => 1)) = _
  rw [mass_action (affine_null d hd)]
  simp [mass, level]

private theorem coords_eq {d : AffineType} (hd : d ≠ .A 0)
    (M : CoxeterMatrix (Node d)) (u v : M.Group)
    (h : ∀ i, i.val ≠ 0 → coords d M u (opposite d i) = coords d M v (opposite d i)) :
    coords d M u = coords d M v := by
  classical
  have hfin (i : Node d) (hi : i.val ≠ 0) : coords d M u i = coords d M v i := by
    obtain ⟨hopp, hper⟩ := opposite_perm d i hi
    simpa only [hper] using h (opposite d i) hopp
  have hmass := (coords_mass hd M u).trans (coords_mass hd M v).symm
  have hoff : (∑ i ∈ (Finset.univ : Finset (Node d)).erase 0,
      mark d i.val * coords d M u i) =
      ∑ i ∈ (Finset.univ : Finset (Node d)).erase 0, mark d i.val * coords d M v i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hfin i (fun hz => (Finset.mem_erase.mp hi).1 (Fin.ext hz))]
  have he (g : M.Group) : mass d (coords d M g) = coords d M g 0 +
      ∑ i ∈ (Finset.univ : Finset (Node d)).erase 0, mark d i.val * coords d M g i := by
    unfold mass
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Node d))]
    simp [mark_zero]
  have hzero : coords d M u 0 = coords d M v 0 := by rw [he, he, hoff, add_left_inj] at hmass; exact hmass
  funext i
  by_cases hi : i.val = 0
  · have heq : i = 0 := Fin.ext hi
    simpa [heq] using hzero
  · exact hfin i hi

private theorem box_positive {d : AffineType} {M : CoxeterMatrix (Node d)}
    (hlevel : 0 < level d) {z : M.Group}
    (hdeep : ∀ i, i.val ≠ 0 → level d < coords d M z i) (i : Node d) (hi : i.val ≠ 0) :
    0 < boxFloor d M z i := by
  have hzi := hdeep i hi
  have hdiv := (Int.le_ediv_iff_mul_le hlevel).2 (show 1 * level d ≤ coords d M z i - 1 by omega)
  rw [boxFloor, if_neg hi]
  omega

private theorem chamber_separation {d : AffineType} (hd : d ≠ .A 0)
    {M : CoxeterMatrix (Node d)} (hm : ∀ i j, M.M i j = d.exponent i j)
    {act : M.Group →* Equiv.Perm (Point d)}
    (ha : ∀ s v, act (M.simple s) v = reflect d s v)
    (hlevel : 0 < level d)
    (z : M.Group) (hdeep : ∀ i, i.val ≠ 0 → level d < coords d M z i)
    (g : M.Group) (w : List (Node d)) (hw : ∀ i ∈ w, i.val ≠ 0)
    (hprod : M.toCoxeterSystem.wordProd w = g) (hg1 : g ≠ 1)
    (u : M.Group) (hu : IsDominant M u) (hc : AtCorner d M g z u) : False := by
  have hbase (i : Node d) (hi : i.val ≠ 0) : 0 < coords d M u i := by
    change 0 < finiteAction d M u (fun _ => 1) i
    rw [eval_finiteAction ha]
    exact ((positive_orbit hd hm ha _ (fun _ => zero_lt_one)).1 u i).mp (hu i hi)
  let q := boxFloor d M z
  have hq (i : Node d) (hi : i.val ≠ 0) : 0 < finiteAction d M g q i := by
    obtain ⟨hop, hsq⟩ := opposite_perm d i hi
    have he := hc (opposite d i) hop
    rw [hsq] at he
    have hpos := hbase i hi
    have hr := Int.emod_nonneg (coords d M z (opposite d i) - 1) hlevel.ne'
    by_contra hn
    have hnon := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hlevel.le
    change _ = finiteAction d M g q i * level d - _ at he
    omega
  let b := max 1 (1 - finiteAction d M g q 0)
  let v : Point d := fun i => q i + if i.val = 0 then b else 0
  have hshift : act g v = fun i => finiteAction d M g q i + if i.val = 0 then b else 0 := by
    rw [eval_finiteAction ha, ← hprod, eval_word ha, eval_word ha]
    exact shift_fold d w hw q b
  have hpos (i : Node d) : 0 < v i := by
    change 0 < boxFloor d M z i + if i.val = 0 then b else 0
    by_cases hi : i.val = 0
    · have hb : 1 ≤ b := le_max_left _ _
      rw [boxFloor, if_pos hi, zero_add]
      omega
    · rw [if_neg hi, add_zero]
      exact box_positive hlevel hdeep i hi
  have hposg (i : Node d) : 0 < act g v i := by
    rw [hshift]
    change 0 < finiteAction d M g q i + if i.val = 0 then b else 0
    by_cases hi : i.val = 0
    · have hb : 1 - finiteAction d M g q 0 ≤ b := le_max_right _ _
      have he : i = 0 := Fin.ext hi
      rw [he]
      simp only [Fin.val_zero, if_true]
      omega
    · simpa [hi] using hq i hi
  exact hg1 ((positive_orbit hd hm ha v hpos).2 g hposg)

theorem solution : H2 := by
  intro d hd M hm
  obtain ⟨act, ha⟩ := action_exists d hd M hm
  constructor
  · intro u v _ _ h
    have he : act u (fun _ => 1) = act v (fun _ => 1) := by
      exact (eval_finiteAction ha u _).symm.trans
        ((coords_eq hd M u v h).trans (eval_finiteAction ha v _))
    have he' : act (u⁻¹ * v) (fun _ => 1) = fun _ => 1 := by
      rw [map_mul, Equiv.Perm.mul_apply, ← he, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel,
        map_one] <;> rfl
    have := (positive_orbit hd hm ha _ (fun _ => zero_lt_one)).2 (u⁻¹ * v)
      (fun i => by rw [he']; exact zero_lt_one)
    exact inv_mul_eq_one.mp this
  · intro z _ hdeep g hg hg1 u hu hc
    have hlevel : 0 < level d := by
      have hmark (j : Node d) : 0 ≤ mark d j.val := by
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
      have hs := Finset.single_le_sum (f := fun j : Node d => mark d j.val)
        (fun j _ => hmark j) (Finset.mem_univ (0 : Node d))
      change mark d 0 ≤ level d at hs
      rw [mark_zero] at hs
      omega
    obtain ⟨w, hw, hprod⟩ := finite_word M _ g hg
    exact chamber_separation hd hm ha hlevel z hdeep g w hw hprod hg1 u hu hc

end OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.Geometry

theorem OMA.solution : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 :=
  OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.Geometry.solution
