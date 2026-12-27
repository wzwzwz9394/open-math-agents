import OMAReductions.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_497012

namespace OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1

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

private theorem solution : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro d hd M hm x
  obtain ⟨act, ha⟩ := action_exists d hd M hm
  let c (y : M.Group) (i : Node d) : ℤ := act y (fun _ => 1) i
  have hbase (i : Node d) : 0 < c 1 i := by simp [c]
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
  have hsign := sign_criterion M.toCoxeterSystem c hbase hflip hrem x
  let w := Classical.choose (M.toCoxeterSystem.exists_isReduced x)
  have hw : x = M.toCoxeterSystem.wordProd w :=
    (Classical.choose_spec (M.toCoxeterSystem.exists_isReduced x)).2
  have hcoord (i : Node d) : c x i = (w.foldr (reflect d) (fun _ => 1)) i := by
    simp only [c]
    conv_lhs => rw [hw, eval_word ha]
  change (∀ i : Node d, i.val ≠ 0 →
    M.toCoxeterSystem.length x < M.toCoxeterSystem.length (M.simple i * x)) ↔
    (∀ i : Node d, i.val ≠ 0 → 0 < (w.foldr (reflect d) (fun _ => 1)) i)
  simp only [← hcoord, ← CoxeterMatrix.toCoxeterSystem_simple, hsign]

end OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 :=
  OMA.P_mo_497012_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1.solution
