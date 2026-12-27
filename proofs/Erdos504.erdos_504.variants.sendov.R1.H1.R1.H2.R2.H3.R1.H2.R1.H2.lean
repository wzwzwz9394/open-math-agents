import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1_H2_R1

-- Credit: @mjkang-estrella
-- Erdős 504, Formal Conjectures and Bl. Sendov, Minimax of the angles in
-- a plane configuration of points, Acta Math. Hungar. 69 (1995), 27–46.
-- https://www.erdosproblems.com/504
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/ErdosProblems/504.lean
-- Reductions by @graydeveloper01, @dynamicwebpaige and @aasper03
-- https://github.com/lefttosolve2/open-math-agents/pull/372056
-- https://lefttosolve.com/p/Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R2.H3.R1.H2.R1.H2
-- Related result for the three-gap subcase alone, proved independently
-- by @bigdegenenergy in the other reduction, discovered after this proof:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H3.lean
-- The n=5 proof in the following ancestor introduced the use of
-- compatible word classes, pivot bounds and forbidden edge domains:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R2.lean
--
-- Extends my eleven-color proof in the sibling n=6 case
-- https://lefttosolve.com/p/Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R2.H3.R1.H2.R1.H1
--
-- For n=7 we prove N ≤ 80 without restricting the endpoint color.
-- Give each vertex a partial word in thirteen coordinates specifying
-- incoming and outgoing colors. Complete it to a maximal word. The masks
-- below represent the two signs by opposite directions on a 26-cycle.
-- Every pair of selected masks has an edge in a common opposite pair.
-- Circulating around any triangle, the three directions go around this
-- cycle in order, with each gap at most a half turn.
--
-- The three lists u1_0, u3_0 and u5_0 consist of maximal masks with
-- one, three and five gaps respectively. Bounds on the numbers selected
-- are 13, 50 and 17. For the latter two we eliminate rotation orbits
-- successively, considering a representative p that must be selected.
-- Any full assignment of signs contains at most one selected mask.
-- Weighted covers by these assignments, with discounts for specified
-- masks, force those masks and tightly restrict possible partners of p.
-- A small tree then branches on classes from which at most one partner
-- can be taken. Leaves are closed by sequences of triangle deductions
-- ruling out every possible direction of an edge.
--
-- Python and SciPy were used to find the covers, trees and obstructions.
-- Their validity and the completeness of the masks are checked below.

namespace ThirteenDirections
open Finset

private def opposite (w : ℕ) : ℕ := (w >>> 13) ||| (w <<< 13)
private def fits (x w : ℕ) : Bool := Nat.beq (x &&& w) x
private def dom (x y : ℕ) : ℕ := x &&& opposite y
private def linked (x y : ℕ) : Bool := !(Nat.beq (dom x y) 0)
private def turn (i j k : ℕ) : Prop :=
  (i < 13 ∧ j < 13 ∧ 13 ≤ k ∧
    ((i ≤ k-13 ∧ k-13 ≤ j ∧ i+2 ≤ j) ∨ (j ≤ k-13 ∧ k-13 ≤ i ∧ j+2 ≤ i))) ∨
  (13 ≤ i ∧ 13 ≤ j ∧ k < 13 ∧
    ((i-13 ≤ k ∧ k ≤ j-13 ∧ i+2 ≤ j) ∨ (j-13 ≤ k ∧ k ≤ i-13 ∧ j+2 ≤ i)))
private instance (i j k : ℕ) : Decidable (turn i j k) := by unfold turn; infer_instance
private def arc (i j : ℕ) : Prop := (i < j ∧ j ≤ i+13) ∨ (j < i ∧ j+13 ≤ i)
private instance (i j : ℕ) : Decidable (arc i j) := by unfold arc; infer_instance
private def triangle (i j k : ℕ) : Prop :=
  (arc i j ∧ arc j k ∧ arc k i) ∨ (arc j i ∧ arc k j ∧ arc i k)
private instance (i j k : ℕ) : Decidable (triangle i j k) := by unfold triangle; infer_instance

private lemma triangle_of_turn {i j k : ℕ} (hi : i < 26) (hj : j < 26)
    (hk : k < 26) (ht : turn i j k ∨ turn j k i ∨ turn k i j) : triangle i j k := by
  unfold turn at ht
  unfold triangle arc
  rcases ht with h|h|h <;> rcases h with h|h <;> omega

private structure Realized (s : Finset ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  edge : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x y < 26 ∧ (dom x y).testBit (f x y)
  tri : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → y ≠ z → z ≠ x →
    triangle (f x y) (f y z) (f z x)

private def Separated (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → linked x y = true

private lemma realized_sep {s : Finset ℕ} {f} (h : Realized s f) : Separated s := by
  intro x hx y hy he
  have ht := (h.edge x hx y hy he).2
  unfold linked
  by_cases hw : dom x y = 0
  · simp [hw] at ht
  cases hq : Nat.beq (dom x y) 0
  · rfl
  exact (hw (Nat.eq_of_beq_eq_true hq)).elim

private lemma bit_fits {x w i : ℕ} (h : fits x w) (hi : x.testBit i) : w.testBit i := by
  have e := Nat.eq_of_beq_eq_true (show Nat.beq (x &&& w) x = true from h)
  have t := congrArg (fun a : ℕ => a.testBit i) e
  simpa [Nat.testBit_and,hi] using t

private lemma not_linked {x y w : ℕ} (hw : dom w w = 0) (hx : fits x w) (hy : fits y w) :
    linked x y = false := by
  have h : dom x y = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    have ht := congrArg (fun a : ℕ => a.testBit i) hw
    simp only [dom,opposite,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight,Nat.zero_testBit] at ht ⊢
    by_contra! hg
    simp only [Bool.not_eq_false,Bool.and_eq_true,Bool.or_eq_true] at hg
    obtain ⟨hi,hj|⟨hj,hk⟩⟩ := hg
    · simp [bit_fits hx hi,bit_fits hy hj] at ht
    · simp [bit_fits hx hi,hj,bit_fits hy hk] at ht
  simp [linked,h]

private def bits (p : ℕ → Prop) [DecidablePred p] : ℕ → ℕ
  | 0 => 0
  | n+1 => bits p n ||| (if p n then 2^n else 0)

private lemma bits_spec (p : ℕ → Prop) [DecidablePred p] (n i : ℕ) :
    (bits p n).testBit i = true ↔ i < n ∧ p i := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits,Nat.testBit_or,Bool.or_eq_true,ih]
    split
    · simp only [Nat.testBit_two_pow,decide_eq_true_eq]
      rcases lt_trichotomy i n with h|rfl|h
      · simp [h,h.ne',Nat.lt_succ_of_lt h]
      · simp_all
      · simp [h.ne,not_lt.mpr h.le,h.not_ge]
    next hn =>
      simp only [Nat.zero_testBit,Bool.false_eq_true,or_false]
      by_cases h : i = n
      · simp [h,hn]
      rw [show i < n+1 ↔ i < n by omega]

private lemma bits_lt (p : ℕ → Prop) [DecidablePred p] (n : ℕ) : bits p n < 2^n := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits]
    apply Nat.or_lt_two_pow
    · exact ih.trans (Nat.pow_lt_pow_right (by decide) (by omega))
    split
    · exact Nat.pow_lt_pow_right (by decide) (by omega)
    · positivity

private def envelope (a cut : ℕ) : ℕ :=
  a ||| (((a ||| (a <<< 1) ||| (a >>> 1) ||| 2^cut) ^^^ (2^13-1)) <<< 13) % 2^26

private lemma envelope_low {a cut i : ℕ} (h : a.testBit i) :
    (envelope a cut).testBit i := by simp [envelope,Nat.testBit_or,h]

private lemma envelope_high {a cut i : ℕ} (hi : i < 13) (hc : i ≠ cut)
    (h : ∀ j, a.testBit j → i+2 ≤ j ∨ j+2 ≤ i) :
    (envelope a cut).testBit (i+13) := by
  have h₁ : a.testBit i = false := by
    by_contra t; simp at t; have := h i t; omega
  have h₂ : a.testBit (1+i) = false := by
    by_contra t; simp at t; have := h (1+i) t; omega
  have h₃ : (a <<< 1).testBit i = false := by
    rw [Nat.testBit_shiftLeft]
    by_contra ht
    simp at ht
    have := h (i-1) ht.2; omega
  have h₄ : (8191 : ℕ).testBit i = true := by
    interval_cases i <;> decide
  simp only [envelope,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_xor,
    Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow, Nat.add_sub_cancel]
  rw [Nat.testBit_shiftLeft] at h₃
  simp [h₁,h₂,h₃,h₄,hc.symm,show i+13 < 26 by omega]

private def Covers (U : List ℕ) : Prop :=
  ∀ a : ℕ, a < 8192 → ¬(a.testBit 0 ∧ a.testBit 12) → ∀ c : ℕ, c = 0 ∨ c = 12 →
    ∃ w ∈ U, fits (envelope a c) w

private def direction {N : ℕ} (a : Fin N → Fin N → Fin 13) (x y : Fin N) : ℕ :=
  if x < y then (a x y).val else (a y x).val + 13

private lemma realize {N : ℕ} (a : Fin N → Fin N → Fin 13)
    (ht : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hn : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hr : ∀ j x y : Fin N, j < x → j < y →
      ¬((a j x : ℕ) = 0 ∧ (a j y : ℕ) = 12))
    (hl : ∀ x y j : Fin N, x < j → y < j →
      ¬((a x j : ℕ) = 0 ∧ (a y j : ℕ) = 12))
    (hN : 2 ≤ N) {U : List ℕ} (hc : Covers U) (good : ∀ x ∈ U, dom x x = 0) :
    ∃ (s : Finset ℕ) (f : ℕ → ℕ → ℕ), s.card = N ∧ (∀ x ∈ s, x ∈ U) ∧ Realized s f := by
  classical
  have atVertex (x : Fin N) : ∃ w ∈ U, ∀ y : Fin N, x ≠ y → w.testBit (direction a x y) := by
    let A := fun i : ℕ => ∃ y : Fin N, x < y ∧ (a x y).val = i
    let B := fun i : ℕ => ∃ y : Fin N, y < x ∧ (a y x).val = i
    let c := if B 0 then 12 else 0
    have hh : ¬ ((bits A 13).testBit 0 ∧ (bits A 13).testBit 12) := by
      simp only [bits_spec]
      rintro ⟨⟨_,y,hy,ey⟩,_,z,hz,ez⟩
      exact hr x y z hy hz ⟨ey,ez⟩
    obtain ⟨w,hw,hf⟩ := hc (bits A 13) (bits_lt A 13) hh c (by unfold c; split <;> simp)
    refine ⟨w,hw,?_⟩
    intro y hy
    apply bit_fits hf
    rw [direction]
    split
    next he => exact envelope_low ((bits_spec _ _ _).mpr ⟨(a x y).isLt,y,he,rfl⟩)
    next he =>
      have hxy : y < x := by omega
      refine envelope_high (a y x).isLt ?_ ?_
      · unfold c
        split
        next h =>
          obtain ⟨z,hz,ez⟩ := h
          exact fun h' => hl z y x hz hxy ⟨ez,h'⟩
        next h => exact fun h' => h ⟨y,hxy,h'⟩
      · intro j hj
        obtain ⟨_,z,hz,rfl⟩ := (bits_spec _ _ _).mp hj
        exact hn y x z hxy hz
  choose g hg hdir using atVertex
  have edge (x y : Fin N) (hne : x ≠ y) :
      direction a x y < 26 ∧ (dom (g x) (g y)).testBit (direction a x y) := by
    refine ⟨by unfold direction; split <;> omega,?_⟩
    rw [dom,Nat.testBit_and,Bool.and_eq_true]
    refine ⟨hdir x y hne,?_⟩
    have hh := hdir y x hne.symm
    rw [opposite,Nat.testBit_or,Bool.or_eq_true]
    rcases lt_or_gt_of_ne hne with he|he
    · left
      rw [Nat.testBit_shiftRight,direction,if_pos he,add_comm]
      rwa [direction,if_neg he.not_gt] at hh
    · right
      rw [Nat.testBit_shiftLeft,direction,if_neg he.not_gt,Bool.and_eq_true,
        Nat.add_sub_cancel,decide_eq_true_eq]
      rw [direction,if_pos he] at hh
      exact ⟨by omega,hh⟩
  have inj : Function.Injective g := by
    intro x y he
    by_contra hne
    have t := (edge x y hne).2
    rw [he,good _ (hg y),Nat.zero_testBit] at t
    contradiction
  let _ : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let r := Function.invFun g
  have hr' : Function.LeftInverse r g := Function.leftInverse_invFun inj
  refine ⟨univ.image g, fun x y => direction a (r x) (r y), by
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_,?_⟩
  · intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact hg v
  constructor
  · intro x hx y hy hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [hr',hr']
    exact edge i j (fun h => hne (congrArg g h))
  intro x hx y hy z hz hxy hyz hzx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  obtain ⟨k,_,rfl⟩ := mem_image.mp hz
  rw [hr',hr',hr']
  have he₁ : i ≠ j := fun h => hxy (congrArg g h)
  have he₂ : j ≠ k := fun h => hyz (congrArg g h)
  have he₃ : k ≠ i := fun h => hzx (congrArg g h)
  have chain (x y z : Fin N) (hxy : x < y) (hyz : y < z) :
      turn (direction a x y) (direction a y z) (direction a z x) ∧
      turn (direction a z y) (direction a y x) (direction a x z) := by
    have tj := ht x y z hxy hyz
    have nj := hn x y z hxy hyz
    simp only [direction, if_pos hxy,if_pos hyz,if_neg (hxy.trans hyz).not_gt,
      if_neg hyz.not_gt, if_neg hxy.not_gt, if_pos (hxy.trans hyz)]
    exact ⟨Or.inl (by omega),Or.inr (by omega)⟩
  apply triangle_of_turn (edge i j he₁).1 (edge j k he₂).1 (edge k i he₃).1
  rcases lt_or_gt_of_ne he₁ with a|a
  · rcases lt_or_gt_of_ne he₂ with b|b
    · exact Or.inl (chain i j k a b).1
    rcases lt_or_gt_of_ne he₃ with c|c
    · exact Or.inr (Or.inr (chain k i j c a).1)
    exact Or.inr (Or.inl (chain i k j c b).2)
  rcases lt_or_gt_of_ne he₂ with b|b
  · rcases lt_or_gt_of_ne he₃ with c|c
    · exact Or.inr (Or.inl (chain j k i b c).1)
    exact Or.inr (Or.inr (chain j i k a c).2)
  exact Or.inl (chain k j i b a).2

private def spin (i : ℕ) := if i = 25 then 0 else i+1
private def twin (i : ℕ) := if i < 13 then i+13 else i-13
private def rot (x : ℕ) := ((x <<< 1) % 2^26) ||| (x >>> 25)

private lemma rot_bit {x i : ℕ} (hi : i < 26) (h : x.testBit i) :
    (rot x).testBit (spin i) := by
  rw [rot,Nat.testBit_or,Bool.or_eq_true]
  by_cases he : i = 25
  · right; subst i; simpa [Nat.testBit_shiftRight,spin]
  left
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  simp [spin,he,h,show i+1 < 26 by omega]

private lemma dom_bit {x y i : ℕ} (hi : i < 26) (hy : y < 2^26)
    (h : (dom x y).testBit i) : (dom (rot x) (rot y)).testBit (spin i) := by
  simp only [dom,opposite,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h ⊢
  have h' : y.testBit (twin i) := by
    unfold twin
    split
    next he =>
      rw [add_comm]
      exact h.2.resolve_right (fun t => he.not_ge t.1)
    next he =>
      have hh := Nat.testBit_lt_two_pow
        (hy.trans_le (Nat.pow_le_pow_right (by decide) (show 26 ≤ 13+i by omega)))
      exact (h.2.resolve_left (by simp [hh])).2
  have hh := rot_bit (i := twin i) (by unfold twin; split <;> omega) h'
  rw [show spin (twin i) = twin (spin i) by unfold twin spin; split_ifs <;> omega] at hh
  refine ⟨rot_bit hi h.1,?_⟩
  unfold twin at hh
  split at hh
  · left; rwa [add_comm]
  · right; exact ⟨by omega,hh⟩

private lemma spin_arc {i j : ℕ} (hi : i < 26) (hj : j < 26) (h : arc i j) :
    arc (spin i) (spin j) := by
  unfold arc at *
  unfold spin
  split_ifs <;> omega

private def stable (U : List ℕ) := U.all fun x =>
  decide (x < 2^26) && Nat.beq (dom x x) 0 && U.contains (rot x)

private lemma rotated {U : List ℕ} (hu : stable U) {s : Finset ℕ} {f} (hs : Realized s f)
    (hc : ∀ x ∈ s, x ∈ U) :
    (s.image rot).card = s.card ∧ (∀ x ∈ s.image rot, x ∈ U) ∧
      ∃ g, Realized (s.image rot) g := by
  simp only [stable,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hu
  have hm (x) (hx : x ∈ s) := (hu x (hc x hx)).2
  have he (x) (hx : x ∈ s) (y) (hy : y ∈ s) (hne : x ≠ y) :=
    dom_bit (hs.edge x hx y hy hne).1 (hu y (hc y hy)).1.1 (hs.edge x hx y hy hne).2
  have inj : Set.InjOn rot (↑s : Set ℕ) := by
    intro x hx y hy heq
    by_contra hne
    have h := he x hx y hy hne
    rw [heq,Nat.eq_of_beq_eq_true (hu _ (hm y hy)).1.2,Nat.zero_testBit] at h
    contradiction
  refine ⟨card_image_iff.mpr inj,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact hm y hy
  let r := Function.invFunOn rot (↑s : Set ℕ)
  have inv (x) (hx : x ∈ s) : r (rot x) = x := inj.leftInvOn_invFunOn hx
  refine ⟨fun x y => spin (f (r x) (r y)),?_,?_⟩
  · intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have hn : a ≠ b := fun h => hne (congrArg rot h)
    rw [inv a ha, inv b hb]
    exact ⟨by have := (hs.edge a ha b hb hn).1; unfold spin; split <;> omega,he a ha b hb hn⟩
  intro x hx y hy z hz hxy hyz hzx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc',rfl⟩ := mem_image.mp hz
  have nab : a ≠ b := fun h => hxy (congrArg rot h)
  have nbc : b ≠ c := fun h => hyz (congrArg rot h)
  have nca : c ≠ a := fun h => hzx (congrArg rot h)
  have i := (hs.edge a ha b hb nab).1
  have j := (hs.edge b hb c hc' nbc).1
  have k := (hs.edge c hc' a ha nca).1
  rw [inv a ha,inv b hb,inv c hc']
  rcases hs.tri a ha b hb c hc' nab nbc nca with h|h
  · exact Or.inl ⟨spin_arc i j h.1,spin_arc j k h.2.1,spin_arc k i h.2.2⟩
  exact Or.inr ⟨spin_arc j i h.1,spin_arc k j h.2.1,spin_arc i k h.2.2⟩

private def banned (U : List ℕ) (b p : ℕ) :=
  ∀ {s : Finset ℕ} {f}, Realized s f → (∀ x ∈ s, x ∈ U) → b ≤ s.card → p ∈ s → False

private def reachable (p : ℕ) : ℕ → ℕ → Bool
  | 0,x => Nat.beq p x
  | n+1,x => Nat.beq p x || reachable p n (rot x)

private lemma shift {U b p} (hu : stable U) (h : banned U b p) {n x}
    (hv : reachable p n x) : banned U b x := by
  induction n generalizing x with
  | zero =>
    have t := Nat.eq_of_beq_eq_true (show Nat.beq p x = true from hv)
    subst x; exact @h
  | succ n ih =>
    rw [reachable,Bool.or_eq_true] at hv
    rcases hv with hv|hv
    · rw [← Nat.eq_of_beq_eq_true hv]; exact @h
    intro s f hs hc hn hx
    obtain ⟨ha,hm,g,hg⟩ := rotated hu hs hc
    exact ih hv hg hm (by omega) (mem_image_of_mem _ hx)

private def safe (U : List ℕ) (b : ℕ) :=
  ∀ {s : Finset ℕ} {f}, Realized s f → (∀ x ∈ s, x ∈ U) → b ≤ s.card → False

private lemma discard {U V : List ℕ} {b : ℕ} (hu : stable U)
    {p : ℕ} (hp : banned U b p)
    (hv : U.all fun x => V.contains x || reachable p 25 x) (h : safe V b) :
    safe U b := by
  intro s f hs hc hn
  apply h hs _ hn
  intro x hx
  have hh := List.all_eq_true.mp hv x (hc x hx)
  rw [Bool.or_eq_true,List.contains_iff_mem] at hh
  exact hh.resolve_right fun hr => shift hu hp hr hs hc hn hx
private def ticket (x w : ℕ) : ℕ := if fits x w then 1 else 0

private lemma ticket_sum {s : Finset ℕ} (hs : Separated s)
    (w : ℕ) (hw : dom w w = 0) : ∑ x ∈ s, ticket x w ≤ 1 := by
  by_cases hp : ∃ x ∈ s, fits x w
  · obtain ⟨x,hx,he⟩ := hp
    rw [sum_eq_single_of_mem x hx]
    · simp [ticket,he]
    intro y hy hne
    have hh := hs y hy x hx hne
    have ht : ¬ fits y w := fun h => Bool.noConfusion ((not_linked hw h he).symm.trans hh)
    simp [ticket,ht]
  push Not at hp
  rw [sum_eq_zero (fun x hx => by simp [ticket,hp x hx])]
  omega

private abbrev Bag := List (ℕ × ℕ)

private def cost (L : Bag) : ℕ := (L.map Prod.snd).sum
private def valueAt (L : Bag) (x : ℕ) : ℕ :=
  (L.map (fun w => ticket x w.1 * w.2)).sum

private lemma bound_cost {s : Finset ℕ} (hs : Separated s)
    (L : Bag) (hl : ∀ w ∈ L, dom w.1 w.1 = 0) : ∑ x ∈ s, valueAt L x ≤ cost L := by
  induction L with
  | nil => simp [valueAt,cost]
  | cons w L ih =>
    have h := ih (fun y hy => hl y (by simp [hy]))
    have ht := Nat.mul_le_mul_right w.2 (ticket_sum hs w.1 (hl w (by simp)))
    simp only [valueAt,cost,List.map_cons,List.sum_cons,sum_add_distrib,← sum_mul,one_mul] at *
    omega

-- The discounted masks T are forced in any extremal family. Any member
-- other than these lies in Z, since all remaining masks cost extra.
private def voucher (L : Bag) (T : List ℕ) (k x : ℕ) :=
  valueAt L x + if T.contains x then k else 0

private def checkBag (U T Z : List ℕ) (L : Bag) (k d b : ℕ) : Bool :=
  decide (0 < k) && decide (cost L + T.length * k ≤ b*d) &&
  L.all (fun w => Nat.beq (dom w.1 w.1) 0) &&
  U.all (fun x => decide (d ≤ voucher L T k x) &&
    (T.contains x || Z.contains x || decide (d < voucher L T k x)))

private lemma force {s : Finset ℕ} (hs : Separated s) {U T Z : List ℕ} {L k d b}
    (h : checkBag U T Z L k d b) (hu : ∀ x ∈ s, x ∈ U) (hn : b ≤ s.card) :
    (∀ x ∈ T, x ∈ s) ∧ (∀ x ∈ s, x ∈ T ∨ x ∈ Z) := by
  simp only [checkBag,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨hk,hc⟩,hl⟩,ht⟩ := h
  let t := s.filter (· ∈ T)
  have hsub : t ⊆ T.toFinset := fun x hx => List.mem_toFinset.mpr (mem_filter.mp hx).2
  have hlen := (card_le_card hsub).trans (List.toFinset_card_le T)
  have hm : ∑ x ∈ s, voucher L T k x ≤ cost L + t.card * k := by
    simp only [voucher,sum_add_distrib,List.contains_iff_mem,← sum_filter,sum_const,smul_eq_mul]
    exact Nat.add_le_add_right (bound_cost hs L fun w hw => Nat.eq_of_beq_eq_true (hl w hw)) _
  have hd : b*d ≤ ∑ _x ∈ s, d := by
    rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right d hn
  have lo (x) (hx : x ∈ s) := (ht x (hu x hx)).1
  constructor
  · have hh := (hd.trans (sum_le_sum lo)).trans hm
    have ht' : T.toFinset ⊆ t := by
      apply (eq_of_subset_of_card_le hsub ?_).symm.subset
      by_contra! hlt
      have hlt' := Nat.mul_lt_mul_of_pos_right (hlt.trans_le (List.toFinset_card_le T)) hk
      omega
    exact fun x hx => (mem_filter.mp (ht' (List.mem_toFinset.mpr hx))).1
  intro x hx
  apply (ht x (hu x hx)).2.resolve_right
  intro hlt
  have hstrict := hd.trans_lt (sum_lt_sum lo ⟨x,hx,hlt⟩)
  have ht' := Nat.mul_le_mul_right k hlen
  omega

private abbrev Rows := List (List ℕ)
private def classes (R : Rows) : Bool :=
  R.all fun r => r.all fun x => r.all fun y => !(linked x y)

private lemma class_bound {s : Finset ℕ} (h : Separated s) {R : Rows}
    (hc : classes R) (hu : ∀ x ∈ s, x ∈ R.flatten) : s.card ≤ R.length := by
  induction R generalizing s with
  | nil =>
    exact (card_eq_zero.mpr (eq_empty_of_forall_notMem (by simpa using hu))).le
  | cons r R ih =>
    simp only [classes,List.all_cons,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at hc
    have h₁ : (s ∩ r.toFinset).card ≤ 1 := by
      rw [card_le_one]
      intro x hx y hy
      obtain ⟨a,b⟩ := mem_inter.mp hx
      obtain ⟨c,d⟩ := mem_inter.mp hy
      by_contra hne
      have := hc.1 x (List.mem_toFinset.mp b) y (List.mem_toFinset.mp d)
      simp [h x a y c hne] at this
    have h₂ : (s \ r.toFinset).card ≤ R.length := by
      apply ih (fun x hx y hy => h x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1)
      · simpa [classes,List.all_eq_true] using hc.2
      intro x hx
      obtain ⟨u,v⟩ := mem_sdiff.mp hx
      have hx' : x ∉ r := by simpa using v
      simpa [hx'] using hu x u
    rw [List.length_cons,← card_sdiff_add_card_inter s r.toFinset]
    omega

-- A node tests a row. If the number still needed matches the number
-- of rows, the row cannot be missed. Otherwise include the skip case.
private inductive Search
  | stop (i : ℕ)
  | cut (i : ℕ) (children : List Search)

private def options (r A : List ℕ) (k m : ℕ) : List (Option ℕ) :=
  (if k < m then [none] else []) ++
    (r.filter (fun x => A.all (linked x))).map some

private def explore (B : Rows) : ℕ → Search → Rows → List ℕ → ℕ → Bool
  | 0,_,_,_,_ => false
  | _+1,.stop i,_,A,_ =>
    match B[i]? with
    | none => false
    | some u => u.all A.contains
  | n+1,.cut i kids,R,A,k =>
    match R[i]? with
    | none => false
    | some r =>
      List.all₂ (fun o child =>
        match o with
        | none => explore B n child (R.erase r) A k
        | some x => explore B n child (R.erase r) (x::A) (k-1))
        (options r A k R.length) kids

private lemma paired {α β : Type} {l : List α} {t : List β} {r : α → β → Bool}
    (h : List.all₂ r l t) {x} (hx : x ∈ l) : ∃ y, r x y := by
  rw [List.all₂_eq_true] at h
  induction h with
  | nil => simp at hx
  | cons he _ ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨_,he⟩
    exact ih h

private lemma explored {B : Rows} {s : Finset ℕ} (h : Separated s)
    (hb : ∀ u ∈ B, (∀ x ∈ u, x ∈ s) → False) {n t R A k}
    (ht : explore B n t R A k) (hc : classes R) (ha : ∀ x ∈ A, x ∈ s)
    (v : Finset ℕ) (hv : v ⊆ s) (hu : ∀ x ∈ v, x ∈ R.flatten)
    (hd : ∀ x ∈ v, x ∉ A) (hn : k ≤ v.card) : False := by
  induction n generalizing t R A k v with
  | zero => simp [explore] at ht
  | succ n ih =>
    cases t with
    | stop i =>
      rw [explore] at ht
      split at ht
      · contradiction
      next u he =>
        obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp he
        exact hb _ (List.getElem_mem hi) fun x hx =>
          ha x (List.contains_iff_mem.mp (List.all_eq_true.mp ht x hx))
    | cut i kids =>
      rw [explore] at ht
      split at ht
      · contradiction
      next r he =>
        have hr : r ∈ R := by
          obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp he
          exact List.getElem_mem hi
        have hR : classes (R.erase r) := List.all_eq_true.mpr
          fun w hw => List.all_eq_true.mp hc w (List.erase_subset hw)
        have part (x) (hx : x ∈ v) (hh : x ∉ r) : x ∈ (R.erase r).flatten := by
          obtain ⟨w,hw,hx'⟩ := List.mem_flatten.mp (hu x hx)
          have ne : w ≠ r := by rintro rfl; contradiction
          exact List.mem_flatten.mpr ⟨w,(List.mem_erase_of_ne ne).mpr hw,hx'⟩
        by_cases hh : ∃ x ∈ v, x ∈ r
        · obtain ⟨x,hx,hxr⟩ := hh
          have ho : some x ∈ options r A k R.length := by
            apply List.mem_append_right
            exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hxr,List.all_eq_true.mpr
              fun y hy => h x (hv hx) y (ha y hy) (by rintro rfl; exact hd x hx hy)⟩)
          obtain ⟨kid,hkid⟩ := paired ht ho
          refine ih hkid hR (by simpa using And.intro (hv hx) ha) (v.erase x)
            ((erase_subset _ _).trans hv) ?_ ?_ (by rw [card_erase_of_mem hx]; omega)
          · intro y hy
            obtain ⟨hne,hy⟩ := mem_erase.mp hy
            apply part y hy
            intro hyr
            have hj := List.all_eq_true.mp (List.all_eq_true.mp
              (List.all_eq_true.mp hc r hr) y hyr) x hxr
            simp [h y (hv hy) x (hv hx) hne] at hj
          · intro y hy
            obtain ⟨hne,hy⟩ := mem_erase.mp hy
            simp [hne,hd y hy]
        push Not at hh
        have rest := fun x hx => part x hx (hh x hx)
        have hnum := class_bound (s := v) (fun x hx y hy => h x (hv hx) y (hv hy)) hR rest
        rw [List.length_erase_of_mem hr] at hnum
        have hm : 0 < R.length := List.length_pos_of_mem hr
        have ho : none ∈ options r A k R.length := by
          simp [options,show k < R.length by omega]
        obtain ⟨kid,hkid⟩ := paired ht ho
        exact ih hkid hR ha v hv rest hd hn
-- The edge directions on a triangle run around the circle in one
-- orientation with each successive gap at most a half turn. Each update
-- intersects the domain for xy with the possibilities through z.
private abbrev Move := ℕ × ℕ × ℕ × ℕ
private abbrev Domains := ℕ → ℕ → ℕ

private def supported (a b i : ℕ) : Bool :=
  (List.range 26).any fun j => a.testBit j &&
    (List.range 26).any fun k => b.testBit k && decide (triangle i j k)

private def permits (a b c m : ℕ) : Bool :=
  (List.range 26).all fun i => !a.testBit i || m.testBit i || !supported b c i

private def tightened (D : Domains) (x y m : ℕ) : Domains :=
  fun u v => if Nat.beq x u && Nat.beq y v then m else D u v

private def traceOK (U : List ℕ) : List Move → Domains → Bool
  | [],_ => false
  | (x,y,z,m)::rest,D =>
    (U.contains x && U.contains y && U.contains z && decide (x ≠ y ∧ y ≠ z ∧ z ≠ x)) &&
    permits (D x y) (D y z) (D z x) m &&
    (Nat.beq m 0 || traceOK U rest (tightened D x y m))

private lemma impossible {s : Finset ℕ} {f} (hs : Realized s f) {U steps D}
    (h : traceOK U steps D) (hu : ∀ x ∈ U, x ∈ s)
    (hd : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (D x y).testBit (f x y)) : False := by
  induction steps generalizing D with
  | nil => simp [traceOK] at h
  | cons e rest ih =>
    obtain ⟨x,y,z,m⟩ := e
    simp only [traceOK,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq,
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨hx,hy⟩,hz⟩,hxy,hyz,hzx⟩,hp⟩,hh⟩ := h
    have a := hu x hx
    have b := hu y hy
    have c := hu z hz
    have sup : supported (D y z) (D z x) (f x y) := by
      simp only [supported,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨f y z,(hs.edge y b z c hyz).1,hd y b z c hyz,
        f z x,(hs.edge z c x a hzx).1,hd z c x a hzx,hs.tri x a y b z c hxy hyz hzx⟩
    have hm : m.testBit (f x y) := by
      have t := List.all_eq_true.mp hp _ (List.mem_range.mpr (hs.edge x a y b hxy).1)
      simpa [hd x a y b hxy,sup] using t
    rcases hh with he|he
    · rw [Nat.eq_of_beq_eq_true he,Nat.zero_testBit] at hm
      contradiction
    apply ih he
    intro i hi j hj hij
    rw [tightened]
    split
    next he =>
      rw [Bool.and_eq_true] at he
      obtain ⟨h₁,h₂⟩ := he
      rwa [← Nat.eq_of_beq_eq_true h₁,← Nat.eq_of_beq_eq_true h₂]
    exact hd i hi j hj hij

private def rejects (B : Rows) (M : List (List Move)) :=
  List.all₂ (fun u w => traceOK u w dom) B M

private lemma rejected {s : Finset ℕ} {f} (hs : Realized s f) {B M} (h : rejects B M)
    (u) (hu : u ∈ B) (h' : ∀ x ∈ u, x ∈ s) : False := by
  obtain ⟨w,hw⟩ := paired h hu
  exact impossible hs hw h' fun x hx y hy hne => (hs.edge x hx y hy hne).2

private lemma partners {s : Finset ℕ} {f} (hs : Realized s f) {U : List ℕ} {p b}
    (hc : ∀ x ∈ s, x ∈ U) (hn : b+1 ≤ s.card) (hp : p ∈ s) :
    Separated (s.erase p) ∧ (∀ x ∈ s.erase p, x ∈ U.filter (linked p)) ∧
      b ≤ (s.erase p).card := by
  have h := realized_sep hs
  refine ⟨fun x hx y hy => h x (mem_erase.mp hx).2 y (mem_erase.mp hy).2,?_,
    by rw [card_erase_of_mem hp]; omega⟩
  intro x hx
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  exact List.mem_filter.mpr ⟨hc x hx,h p hp x hx hne.symm⟩

private lemma direct {U p T L k d b steps}
    (hc : checkBag (U.filter (linked p)) T U L k d b)
    (ho : traceOK (p::T) steps dom) : banned U (b+1) p := by
  intro s f hs hu hn hp
  obtain ⟨he,hv,hb⟩ := partners hs hu hn hp
  have hf := (force he hc hv hb).1
  apply impossible hs ho _ (fun x hx y hy hne => (hs.edge x hx y hy hne).2)
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · exact hp
  exact (mem_erase.mp (hf x h)).2

private lemma branching {U p T L k d b R B M n t}
    (hc : checkBag (U.filter (linked p)) T R.flatten L k d b)
    (hr : classes R) (hb : rejects B M)
    (ht : explore B n t R (p::T) (b-T.length)) : banned U (b+1) p := by
  intro s f hs hu hn hp
  obtain ⟨he,hv,hk⟩ := partners hs hu hn hp
  obtain ⟨hf,hz⟩ := force he hc hv hk
  have ha : ∀ x ∈ p::T, x ∈ s := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact hp
    exact (mem_erase.mp (hf x h)).2
  apply explored (realized_sep hs) (rejected hs hb) ht hr ha (s.erase p \ T.toFinset)
  · exact fun _ hx => (mem_erase.mp (mem_sdiff.mp hx).1).2
  · intro x hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    exact (hz x h).resolve_left (fun t => h' (List.mem_toFinset.mpr t))
  · intro x hx
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    simpa only [List.mem_cons,not_or,List.mem_toFinset] using
      And.intro (mem_erase.mp h).1 (show x ∉ T by simpa using h')
  have hh := card_sdiff_add_card_inter (s.erase p) T.toFinset
  have h' := (card_le_card (show (s.erase p ∩ T.toFinset) ⊆ T.toFinset from inter_subset_right)).trans
    (List.toFinset_card_le T)
  omega

private lemma simple {U : List ℕ} {b} {R : Rows} (h : classes R)
    (hu : U.all R.flatten.contains) (hn : R.length < b) : safe U b := by
  intro s f hs hc hk
  have := class_bound (realized_sep hs) h (fun x hx =>
    List.contains_iff_mem.mp (List.all_eq_true.mp hu x (hc x hx)))
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u1_0 : List ℕ := [
  67092480,67076097,67043331,66977799,66846735,66584607,66060351,
  65011839,62914815,58720767,50332671,33556479,4095,8190,
  16380,32760,65520,131040,262080,524160,1048320,
  2096640,4193280,8386560,16773120,33546240]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def r1_0 : Rows := [[67092480,67076097],[67043331,66977799],[66846735,66584607],[66060351,65011839],[62914815,58720767],[50332671,33556479],[4095,8190],[16380,32760],[65520,131040],[262080,524160],[1048320,2096640],[4193280,8386560],[16773120,33546240]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma end1_0 : safe u1_0 14 :=
  simple (R := r1_0) (by decide +kernel) (by decide +kernel) (by decide)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u3_9 : List ℕ := [
  66175008,65241153,63373443,59638023,52167183,37225503,7342143,
  14684286,29368572,58737144,50365425,33621987,135111,270222,
  540444,1080888,2161776,4323552,8647104,17294208,34588416,
  2067969,4135938,8271876,16543752,33087504,66076728,65044593,
  62980323,58851783,50594703,34080543,1052223,2104446,4208892,
  8417784,16835568,33671136,233409,466818,933636,1867272,
  3734544,7469088,14938176,29876352,59752704,52396545,37684227,
  8259591,16519182,33038364,63160512,59212161,51315459,35522055,
  3935247,7870494,15740988,31481976,62963952,58819041,50529219,
  33949575,790287,1580574,3161148,6322296,12644592,25289184,
  50578368,34047873,986883,1973766,3947532,7895064,15790128,
  31580256]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def r3_9 : Rows := [[66175008,65241153],[63373443,59638023],[52167183,37225503],[7342143,14684286],[29368572,58737144],[50365425,33621987],[135111,270222],[540444,1080888],[2161776,4323552],[8647104,17294208],[34588416,2067969],[4135938,8271876],[16543752,33087504],[66076728,65044593],[62980323,58851783],[50594703,34080543],[1052223,2104446],[4208892,8417784],[16835568,33671136],[233409,466818],[933636,1867272],[3734544,7469088],[14938176,29876352],[59752704,52396545],[37684227,8259591],[16519182,33038364],[63160512,59212161],[51315459,35522055],[3935247,7870494],[15740988,31481976],[62963952,58819041],[50529219,33949575],[790287,1580574],[3161148,6322296],[12644592,25289184],[50578368,34047873],[986883,1973766],[3947532,7895064],[15790128,31580256]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma end3_9 : safe u3_9 51 :=
  simple (R := r3_9) (by decide +kernel) (by decide +kernel) (by decide)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u3_8 : List ℕ := [
  66863112,66617361,66125859,65142855,63176847,59244831,51380799,
  35652735,4196607,8393214,16786428,33572856,36849,73698,
  147396,294792,589584,1179168,2358336,4716672,9433344,
  18866688,37733376,8357889,16715778,33431556] ++ u3_9
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u3_7 : List ℕ := [
  65028216,62947569,58786275,50463687,33818511,528159,1056318,
  2112636,4225272,8450544,16901088,33802176,495489,990978,
  1981956,3963912,7927824,15855648,31711296,63422592,59736321,
  52363779,37618695,8128527,16257054,32514108] ++ u3_8
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u3_6 : List ℕ := [
  65257536,63406209,59703555,52298247,37487631,7866399,15732798,
  31465596,62931192,58753521,50398179,33687495,266127,532254,
  1064508,2129016,4258032,8516064,17032128,34064256,1019649,
  2039298,4078596,8157192,16314384,32628768] ++ u3_7
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u3_5 : List ℕ := [
  66109488,65110113,63111363,59113863,51118863,35128863,3148863,
  6297726,12595452,25190904,50381808,33654753,200643,401286,
  802572,1605144,3210288,6420576,12841152,25682304,51364608,
  35620353,4131843,8263686,16527372,33054744] ++ u3_6
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u3_4 : List ℕ := [
  63029472,58950081,50791299,34473735,1838607,3677214,7354428,
  14708856,29417712,58835424,50561985,34015107,921351,1842702,
  3685404,7370808,14741616,29483232,58966464,50824065,34539267,
  1969671,3939342,7878684,15757368,31514736] ++ u3_5
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u3_3 : List ℕ := [
  65060976,63013089,58917315,50725767,34342671,1576479,3152958,
  6305916,12611832,25223664,50447328,33785793,462723,925446,
  1850892,3701784,7403568,14807136,29614272,59228544,51348225,
  35587587,4066311,8132622,16265244,32530488] ++ u3_4
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u3_2 : List ℕ := [
  65126496,63144129,59179395,51249927,35390991,3673119,7346238,
  14692476,29384952,58769904,50430945,33753027,397191,794382,
  1588764,3177528,6355056,12710112,25420224,50840448,34572033,
  2035203,4070406,8140812,16281624,32563248] ++ u3_3
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u3_1 : List ℕ := [
  66600984,66093105,65077347,63045831,58982799,50856735,34604607,
  2100351,4200702,8401404,16802808,33605616,102369,204738,
  409476,818952,1637904,3275808,6551616,13103232,26206464,
  52412928,37716993,8325123,16650246,33300492] ++ u3_2
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u3_0 : List ℕ := [
  66633744,66158625,65208387,63307911,59506959,51905055,36701247,
  6293631,12587262,25174524,50349048,33589233,69603,139206,
  278412,556824,1113648,2227296,4454592,8909184,17818368,
  35636736,4164609,8329218,16658436,33316872] ++ u3_1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u5_6 : List ℕ := [
  63193224,59277585,51446307,35783751,4458639,8917278,17834556,
  35669112,4229361,8458722,16917444,33834888,560913,1121826,
  2243652,4487304,8974608,17949216,35898432,4688001,9376002,
  18752004,37504008,7899153,15798306,31596612]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def r5_6 : Rows := [[63193224,59277585],[51446307,35783751],[4458639,8917278],[17834556,35669112],[4229361,8458722],[16917444,33834888],[560913,1121826],[2243652,4487304],[8974608,17949216],[35898432,4688001],[9376002,18752004],[37504008,7899153],[15798306,31596612]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma end5_6 : safe u5_6 18 :=
  simple (R := r5_6) (by decide +kernel) (by decide +kernel) (by decide)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u5_5 : List ℕ := [
  51429936,35751009,4393155,8786310,17572620,35145240,3181617,
  6363234,12726468,25452936,50905872,34702881,2296899,4593798,
  9187596,18375192,36750384,6391905,12783810,25567620,51135240,
  35161617,3214371,6428742,12857484,25714968] ++ u5_6
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u5_4 : List ℕ := [
  58999176,50889489,34670115,2231367,4462734,8925468,17850936,
  35701872,4294881,8589762,17179524,34359048,1609233,3218466,
  6436932,12873864,25747728,51495456,35882049,4655235,9310470,
  18620940,37241880,7374897,14749794,29499588] ++ u5_5
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u5_3 : List ℕ := [
  59293968,51479073,35849283,4589703,9179406,18358812,36717624,
  6326385,12652770,25305540,50611080,34113297,1117731,2235462,
  4470924,8941848,17883696,35767392,4425921,8851842,17703684,
  35407368,3705873,7411746,14823492,29646984] ++ u5_4
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u5_2 : List ℕ := [
  51954192,36799521,6490179,12980358,25960716,51921432,36734001,
  6359139,12718278,25436556,50873112,34637361,2165859,4331718,
  8663436,17326872,34653744,2198625,4397250,8794500,17589000,
  35178000,3247137,6494274,12988548,25977096] ++ u5_3
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u5_1 : List ℕ := [
  59261208,51413553,35718243,4327623,8655246,17310492,34620984,
  2133105,4266210,8532420,17064840,34129680,1150497,2300994,
  4601988,9203976,18407952,36815904,6522945,13045890,26091780,
  52183560,37258257,7407651,14815302,29630604] ++ u5_2
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def u5_0 : List ℕ := [
  59523336,51937809,36766755,6424647,12849294,25698588,51397176,
  35685489,4262115,8524230,17048460,34096920,1084977,2169954,
  4339908,8679816,17359632,34719264,2329665,4659330,9318660,
  18637320,37274640,7440417,14880834,29761668] ++ u5_1

private def family := (u1_0 ++ u5_0) ++ u3_0
private def libraryBits : ℕ := 39643970036507161607359569793059631016366234052145444829896622967239686832251285928866856097035006304056740741917470158572394272610389491376441225513280706828904247396493666992627951478905073596076667905324228958391131664089446614457896903573317293199900241476963353600228462841117388736102317540327405896637269892770972229417581403548970182513076996950181008422592436977906782888104894086844328378561084828671693714566632097512554963668516905941089009807426446276123112990970283527034772679333804802465312782547216324422229103749563277422688186032354819842511268444968664808626608824956466199737967199141243112988302177416733987051259349049474543948973942489556121710347448631881210230677540660586496246850513132957807161202897125017249456330087341726010577866249824999850953192463116925025387788781078867460354233816127947197446630915308011498332424258068372197372356283262188449075040999004305531946714192839873546812474151106770457130740434971397960704198363055410158278063221945309699464128686256448769915918403972269434998866716735744701223408199460422653302064578006821996727977630153688840066104082263336383134609880196503576460717002818635037935962012408589885080025472434808714819981603951787458298262569200443829913095045303207143809587548762798493044063598888995472954856999786075350247463916757567071387863169719425523315561803496595195008536710889232668102285460152577847224640926169718159617119413284478045198445127656495388121255328249105130629170476369503338926029359773705296471057641187081970300455921962356338881190442519503413641597611630848897262725543394627218319605765523870531883965371853344538219406810682585434157397001584023040324030070980198497966700520794855128635439297612283173209895288851721984281707625896520073813907092704866245126273696128342528354068558767339652773865389620027772325614938907705883137391539993668191149276432717355321380734661110107271891512558367255630282699033637416725159844367168582920514417612209339253201095277206450092348164968129991244661458778535661349321854377155445694673513112506878406220325647283012797635413603675656838387137522588193596498734384280887203030843979211380847560429693514367934809734173575024421337679722407604088529359952550917338393323422391365198618463667856782875515839254626712134116900006061944009335107750180447714877719267642727561162536048014105353760332806239633445580136980598250452478290098972142751562952343879519940992468120679212477747870218492197633886692997983278672288321968995591175785037608321870044965724888321021466852730427909389284151509580218593606318555697035396033294341465673670868352012592395176033773861313174830220616138380237019989623488764975929763577419038375767386399177410357982208783230037734701061068030406964658773789801592560851487838916731093113931415054545536094765104756359055619836922010484855400081667918409695658743191033220428732698557083061702070439504144539613773701987184674661097237463386554361038156280543733350040866058484208132118346171524382649722602475675341995495321992740807711659117860569950732228209787072713945069985944399220053749551788541836238520679709602693572774222438711359987793848162153116038031385268277443674205636688529862641361524025366359831124871746335555926678388497176326198841516691334457119981738104163220918729509412286646601700909706276992382439064620225001076922274104085270919221425359957937320221966738237185278210548270440638576927236717393109632527305028728732361296961146545142888308878815514230057919687496770098941261365701327618921598102163257025747496140069151677756001589685415021401331916882476020793977115207734335284744410146864971777481720375712560076346680090128768680792412694615501527636788737100534963281607552287625201637494100728832237345463947038063034767071166388625791510400570405476559326081434647164817904681945029237938981532307228403522866577978116911509392470039364252406278278563453617556464740144374031661939286956402895006965316607592584273011190649842678275180079340206775332109955001138154773557896269273401438478378929953218444078901627599981087742683625232798818116812800
private def directory : List ℕ := [
  1468223438704170255919906218875927532914162306612358019030185996285910801285785557296391832783736247686255216634233654027723526339435895888702288165372499537637040742049511613888781044437415679426375023265911694492328304873314308881164882908894744327039503778068772855752043883752769391739875094740611725825215301947779221850536354590469279919529001195308446027526007977254095301117762372794108905462933486711840577091606796663646844943684412844272922632473226008999017538273455337455207568811074109301509507486287354862835079868836021468660229368433579008257475519131368287504223840238432659235598878257726806894085542747298105980221039254129812873594420727190914965902380498409815663969747323211702065474845190613387629714443593882447671711201330731796634980329955485561661655722971865898484907906771360238564304285742446524917942128463729233380674680260813994260540498919931127614832729468732464738292506566967695013266844717180090573331597672832688659261994604181593104889286486613454950699582710820548425634129195910637385708952430511153980756496766285826680438914993416062049739382174385940048048792383691194244741130459767979687601011745551021709396916383450881624817075300752678889134233315031589134479238905864407601859379026763706770632251084443261706307561769840118211337929011419741801598314123286453595529441184663823931520082691346842879900856945061374563334301009717363073920069060493521430833629758442431218050735142592681594318567077085201144674415419741851610855953666598319143113041933147712677902625982115457932880536576,
  1651751368542191491910568236510558924168813129517379000460760288272328038805793695071969724136594057609918701830131126011015384834355703993918313956131217057456948828007033207423992472443062867444069122369432466037159666994249508287596068048910093431257605456659134637038311332007126883599192917505779159969860693638820104454039109321707801057147930779562025350458111688709555207102577052191126550491689694755032444931497801398340153323680254006471154475649879799189926252703433213366505593365956173584118765982081864287892891837792500086529222289498259608358568688457374587300510829469343115639511120906454261612164870174890702702316976701775572896365678719339652556111796477759198082576535561480488705861433691032664257029227791616453664240228037894672566268557748772377996866086414285812849016745953735960247656863997431382405548206027043850983444351822183749514054114330578221602755137839183042635091565171844763649376257256765449125214994336250961022179742104770007626840708911080381096213265721029896810822282251844567880497246487314566306774693192381736016305966103460093531362220096195543512404142011332873951864922575735705467357410885082790449286951193456071263083712621731984724901993404591912986902684874301064302998723373214048869561414838377606394347011208832418197270771381095392952085973925688901746366151480735531263593580612026614842433056573935426122063428435246009149592139415295109879977938802313191641264366882042512755379668520521836887221906951762900962630017452207451476249835224865727123043208191055747320725633512,
  1835279298380212798192335549904526257546013699838970215112946111794734418860683523368272729205138475019583542097873847325174472631131793496856855944822048723931860025495421204049420468840035321299680371034438949722016046053981851074498074501360948352240562619935318517140782887204415570309930123921019748242139101977836615369140435668782783070226268712916755369418659791727151325275470797717311678757559356847647639255472067876232961217754562039653345681037391173993876674582393433292288038191020243808761747987019455439536941160907454474643407371547647943434961499877665786227703730236357054687017733148478018347728472069778892595361296755464717643462408083434316955002899213949720368145869551091381130906003289519601501797975006855136964031785998486951805803189543115233095779560140189491261350852329673512846507636403907684890576791356793219909606186827030669741612738429487764322217192776074146195191151804392597654079163829209394194069181212215790188907879826950178236008902010811961624745866963240573046631739473013938950490648366332746281700153283386308732258393154449764502779300243806346641563388397570002997511505105626071428134705036516097508642377487959321476440487890685552866212983659735907337594683295881143478703356630495565552120413913408300220388360233706481263511652036613443715107863763249017673286256548948085035520121409902981660553422832815315291582134018205664156533570380192321016864318943453861516422445154110496771882936307085818497412979798194844445864707451630856587417796103168754449885889951974855272008439039,
  1835279298380212798192335549904526257546013699838970215112946111794734418860683523368272729205138475019583542097873847325174472631131793496856855944822048723931860025495421204049420468840035321299680371034438949722016046053981851074498074501360948352240562619935318517140782887204415570309930123921019748242139101977836615369140435668782783070226268712916755369418659791727151325275470797717311678757559356847647639255472067876232961217754562039653345681037391173993876674582393433292288038191020243808761747987019455439536941160907454474643407371547647943434961499877665786227703730236357054687017733148478018347728472069778892595361296755464717643462408083434316955002899213949720368145869551091381130906003289519601501797975006855136964031785998486951805803189543115233095779560140189491261350852329673512846507636403907684890576791356793219909606186827030669741612738429487764322217192776074146195191151804392597654079163829209394194069181212215790188907879826950178236008902010811961624745866963240573046631739473013938950490648366332746281700153283386308732258393154449764502779300243806346641563388397570002997511505105626071428134705036516097508633994168185711051384982334629564857715064351956401396116849402231709368650225657630598268752075447497465464339878420329421138289277909102237158214718632857358520015444173574025722306314111615423049388728572854576676976378232833598098926724640545907448724115499985042311035661622296106821498821463657650988575447290190402126721505721023852772236374803882453296855563960053843325119336806,
  2018807228218234005716690219256530649615237829817804610974021503346999756511099850055437231366108985867570746854247598668736290045818653985041458159900532622618675286149602649026756376553247196000495936347619098454770085357761321227628040475391414273873971992247029022772540330061262754733604747361087034847571845929433138191246061802869175137256282281853245654403927385894012805930237676461440368996984701150431202675877841461254154247924487704845062595490437201849863124161397404534208767952558432050694576414292448932232421024322602002274219146494156801688193712940344503422174015750658009732713407238413261134913150649047447499057667921866986137141542994429922037285625576245410143181836321679848124834984197232189884394763633752091370811487019590872432652561680807528942751322529078864130131413760467128812909639787730061059833940489244165414023092306989970057772582851566155216285483320408028759806878470448881087617480528830848518769940402883030329363997224651229630687042786639681272038840208632586315507876048655160480131428443279686133226574336310293356297734352322430286942363308911070551160188282093621718195590867775384710512788919104217360806864365654112428625211950545644047601231930332392907714477199197520340390808120002447520148211406990058313394673605464695385034473467539003297852601582655677675868465968849630820548969253791457672680075783742190791661791694180398739226024485217237356170109098132979600402206257453787246617927102106327042806332073207505865954561619639657546811458210440827346944956485735218489216489910,
  2018807228218234005716690219256530649615237829817804610974021503346999756511099850055437231366108985867570746854247598668736290045818653985041458159900532622618675286149602649026756376553247196000495936347619098454770085357761321227628040475391414273873971992247029022772540330061262754733604747361087034847571845929433138191246061802869175137256282281853245654403927385894012805930237676461440368996984701150431202675877841461254154247924487704845062595490437201849863124161397404534208767952558432050694576414292448932232421024322602002274219146494156801688193712940344503422174015750658009732713407238413261134913150649047447499057667921866986137141542994429922037285625576245410143181836321679848124834984197232189884394763633752091370811487019590872432652561680807431449119288021270693059088775507634041715415091267151566889817634150078608305633650717286201749415269624066794709728893098169660904106378627618382627825507645630405260698364713464370147117032947479097977730553290629182142902569466470878693688381798787561933859237743907776688794192312540081777302728418750747193743523754046235392336143943474089534530608760217910263800547919542584059531596363611219239384955349163133008856755671369903262553121763889322452216618293905289338647071012422784159368815009578662861729350065965667506222799924169220717641851173965555318275777895945823330381847767693493573943029296721623240287985113340290409475053122974503051549790823594786183064620791334015473681590643598781338078175315301572721221258694578245497975152416352885439587176910,
  2018807228218234005716690219256530649615237829817804610974021503346999756511099850055437231366108985867570746854247598668736290045818653985041458159900532622618675286149602649026756376553247196000495936347619098454770085357761321227628040475391414273873971992247029022772540330061262754733604747361087034847571845929433138191246061802869175137256282281853245654403927385894012805930237676461440368996984701150431202675877841461254154247924487704845062595490437201849863124161397404534208767952558432050694576414292448932232421024322602002274219146494156801688193712940344503422174015750658009732713407238413261134913150649047447499057667921866986137141542994429922037285625576245410143181836321679848124834984197232189884394763633752091370811487019590872432652561680807431449119288021270693059088775507634041715415091267151566889817634150078608305633650717286201749415269624066794709728893098169660904106378627618382627825507645630405260698364713464370147117032947479097977730553290629182142902569466470878693688381798787561933859237743907776688794192312540081777302728418750747193743523754046235392336143943474089534530608760217910263800547919542584059536256024359172606718246443170742671578097396843943847197627793110888946290060945186256514614774103837406966186076186969608259972462318465978680701019023031391612652417617925156807076599729400300640627767596573319414200941268358712270790965120764871869578405687422422939011111661450240993131544658771491029155553784867563380248238224825628898335736733568323865431094990111638380751115493,
  2018807228218234005716690219256530649615237829817804610974021503346999756511099850055437231366108985867570746854247598668736290045818653985041458159900532622618675286149602649026756376553247196000495936347619098454770085357761321227628040475391414273873971992247029022772540330061262754733604747361087034847571845929433138191246061802869175137256282281853245654403927385894012805930237676461440368996984701150431202675877841461254154247924487704845062595490437201849863124161397404534208767952558432050694576414292448932232421024322602002274219146494156801688193712940344503422174015750658009732713407238413261134913150649047447499057667921866986137141542994429922037285625576245410143181836321679848124834984197232189884394763633752091370811487019590872432652561680807431449119288021270693059088775507634041715415091267151566889817634150078608305633650717286201749415269624066794709728893098169660904106378627618382627825507645630405260698364713464370147117032947479097977730553290629182142902569466470878693688381798787561933859237743907776688794192312540081777302728418750747193743523754046235392336143943474089534530608760217910263800547919542584059531596363611219239384955349163133008856755671369903262553121763889322452216618293905289338647071012422784159368815009578662861729350065965667506222799924169220717641851173965555318275777895945823330381847767693493573943029296721623240287985113340290409475053122974503051549790823594786183064620791334015473681590643598781338078175315301572721221258694578245497975152416352885439587176910,
  77815810396642507453588759596220759473190794220148674835713868738447023614455094665447966715169103033064098604594864420688937241081689208386265723337941673251536801654273238915991693901413353588050249336191292540170017878895718732058575669190936330358777116216086795219693731510336037586220537581844437498233001723903924095175972271154000462397397435935475797019541270074554798921233683078250159545295783395283201047127842361611479750618475058579391279447029831334125326682767668399018231181971075444748012454673010112082251103812332144547756510565923936254407743686081632306943974234229839966904535503752058224938620242377407570471772793586336637981567187995622675170864418563038774825469120714901773296803355075262365189226236906004434635776160172662471146288790047977291865227847565655186044246190722228571357988820058238472828217153706658933339467453582129108665431689077318459663073624281950126956187043620294540228247795133117751674645649774479518695907666999404606390614866199067667873836369634332590011894989725177516116329355973062327646018707994040798821761103596024854133289884192777737545026979742344881076078769449397891371759060710048892401315378342363430740470377599558335497200068242027503562530594284001659478181962267803813922194815737985471423299043827323493322903605684089045449257758415302677902423712718843637711602531431060922538523464500773101381230119401824503311883802127153521959965012051573305030568095827118370326759419773744761898212095220090876228964055523596599045357174245301024024235752676212630058313997335,
  2202335158056255278761260684655698861038565253686086227256745520526534418651529739920087015361276482023124332347622311207747284317168516527545870599427687607522015878767502480111508876792362930790698231147416109062372100616242764138857530482700759609289152687035666474187940685356471317584412164441939293899396095307070106769807619126472089384752200858566338014149368374292517928189605426569626477732219883778704413471283371372572093010665959244135007418441472771486326936693396716005025922670647319877237176548688827582518588490962940005843662343873515878479334486690600494745512145415033434757774324618308350103573905249128931932707806609697382470262147253583630380835207817862403914359387846657370801171704992092094173911395526533821664036108084471224611632995733085755510612909047802479943749808792445850635464584659577580765026657538546812688279832475486784324121064403534418187412098645477545149883190327514941429119354057085499702888473388884738772088506144998227852351905073770874945985891579570003329286489082776136205657033714254358825715471124365411511448210771582537957658500035718659968264171056548904275847177597515099761835971791200790419556382866193428294358380584406981849168146577435537863611913375280129781541232545726497428861941368779756014554488105663274647462166942924784374745723643744557928845552923750507985702547736490239607666880740117871469084482021683264728925973289622477957742300657367503506681180506433641029336133016279867467261290992776042205463692628925008068918413739263875809781348049244718261510098964,
  2202335158056255278761260684655698861038565253686086227256745520526534418651529739920087015361276482023124332347622311207747284317168516527545870599427687607522015878767502480111508876792362930790698231147416109062372100616242764138857530482700759609289152687035666474187940685356471317584412164441939293899396095307070106769807619126472089384752200858566338014149368374292517928189605426569626477732219883778704413471283371372572093010665959244135007418441472771486326936693396716005025922670647319877237176548688827582518588490962940005843662343873515878479334486690600494745512145415033434757774324618308350103573905249128931932707806609697382470262147253583630380835207817862403914359387846657370801171704992092094173911395526533821664036108084471224611632995733085755510612909047802479943749808792445850635464584659577580765026657538546812688279832475486784324121064403534418187412098645477545149883190327514941429119354057085499702888473388884738772088506144998227852351905073770874945985891579570003329286489082776136205657033714254358825715471124365411511448210771582537957658500035718659968264171056548904275847177597515099761835971791200790419565783577629840877517219271252179649161746938089905210157726499062265413593741911997880258513995920575490795804511508979684108782038351182663217072438948226524051299294990091979759614645516613507508518910572148346453982871902013762739854273808712285103447258460686652316749877792498634815887871490393319048673846543823320562025462965435389909733568739374390378145622073683102685589427221,
  2202335158056255278761260684655698861038565253686086227256745520526534418651529739920087015361276482023124332347622311207747284317168516527545870599427687607522015878767502480111508876792362930790698231147416109062372100616242764138857530482700759609289152687035666474187940685356471317584412164441939293899396095307070106769807619126472089384752200858566338014149368374292517928189605426569626477732219883778704413471283371372572093010665959244135007418441472771486326936693396716005025922670647319877237176548688827582518588490962940005843662343873515878479334486690600494745512145415033434757774324618308350103573905249128931932707806609697382470262147253583630380835207817862403914359387846657370801171704992092094173911395526533821664036108084471224611632995733085755510612909047802479943749808792445850635464584659577580765026657538546812688279832475486784324121064403534418187412098645477545149883190327514941429119354057085499702888473388884738772088506144998227852351905073770874945985891579570003329286489082776136205657033714254358825715471124365411511448210771582537957658500035718659968264171056548904275847177597515099761835971791200790419556382866193428294358380584406981849168146577435537863611913375280129781541232545726497428861941368779756014554488105663274647462166942924784374745723643744557928845552923750507985702547736490239607666880740117871469084482021683264728925973289622477957742300657367503506681180506433641029336133016279867467261290992776042205463692628925008068918413739263875809781348049244718261510098964,
  2202335158056255278761260684655698861038565253686086227256745520526534418651529739920087015361276482023124332347622311207747284317168516527545870599427687607522015878767502480111508876792362930790698231147416109062372100616242764138857530482700759609289152687035666474187940685356471317584412164441939293899396095307070106769807619126472089384752200858566338014149368374292517928189605426569626477732219883778704413471283371372572093010665959244135007418441472771486326936693396716005025922670647319877237176548688827582518588490962940005843662343873515878479334486690600494745512145415033434757774324618308350103573905249128931932707806609697382470262147253583630380835207817862403914359387846657370801171704992092094173911395526533821664036108084471224611632995733085852505479138723494090700323774173085464530139053287313308522265701278475995628763566771282825144842105408250846608080688050037318765265161375077395890926816719244329687714782479656695056800659998097028727686078423589833050037165893502981517614079219276150705037776843981829100289677033767060701607300307048694880724199799800793437654648324604768121294971296936702476760132754855560400928071487181286301243508881649777817457456434733175693144476171289805497269452525813487758784404237004858781073324009676586941144234577748762032925295932435577484674975385576168214186087863620293651128384067829776430954267099529661761470490323253271173559011217618842312050512951838136201502679483831931646315701565380157264771970589108763059039176012744156281703231668150661603469056022,
  2202335158056255278761260684655698861038565253686086227256745520526534418651529739920087015361276482023124332347622311207747284317168516527545870599427687607522015878767502480111508876792362930790698231147416109062372100616242764138857530482700759609289152687035666474187940685356471317584412164441939293899396095307070106769807619126472089384752200858566338014149368374292517928189605426569626477732219883778704413471283371372572093010665959244135007418441472771486326936693396716005025922670647319877237176548688827582518588490962940005843662343873515878479334486690600494745512145415033434757774324618308350103573905249128931932707806609697382470262147253583630380835207817862403914359387846657370801171704992092094173911395526533821664036108084471224611632995733085755510612909047802479943749808792445850635464584659577580765026657538546812688279832475486784324121064403534418187412098645477545149883190327514941429119354057085499702888473388884738772088506144998227852351905073770874945985891579570003329286489082776136205657033714254358825715471124365411511448210771582537957658500035718659968264171056548904275847177597515099761835971791200790419556382866193428294358380584406981849168146577435537863611913375280129781541232545726497428861941368779756014554488105663274647462166942924784374745723643744557928845552923750507985702547736490239607666880740117871469084482021683264728925973289622477957742300657367503506681180506433641029336133016279867467261290992776042205463692628925008068918413739263875809781348049244718261510098964,
  2202335158056255278761260684655698861038565253686086227256745520526534418651529739920087015361276482023124332347622311207747284317168516527545870599427687607522015878767502480111508876792362930790698231147416109062372100616242764138857530482700759609289152687035666474187940685356471317584412164441939293899396095307070106769807619126472089384752200858566338014149368374292517928189605426569626477732219883778704413471283371372572093010665959244135007418441472771486326936693396716005025922670647319877237176548688827582518588490962940005843662343873515878479334486690600494745512145415033434757774324618308350103573905249128931932707806609697382470262147253583630380835207817862403914359387846657370801171704992092094173911395526533821664036108084471224611632995733085755510612909047802479943749808792445850635464584659577580765026657538546812688279832475486784324121064403534418187412098645477545149883190327514941429119354057085499702888473388884738772088506144998227852351905073770874945985891579570003329286489082776136205657033714254358825715471124365411511448210771582537957658500035718659968264171056548904275847177597515099761835971791200790419565783577629840877517219271252179649161746938089905210157726499062265413593741911997880258513995920575490795804511508979684108782038351182663217072438948226524051299294990091979759614645516613507508518910572148346453982871902013762739854273808712285103447258460686652316749877792498634815887871490393319048673846543823320562025462965435389909733568739374390378145622073683102685589427221,
  2202335158056255278761260684655698861038565253686086227256745520526534418651529739920087015361276482023124332347622311207747284317168516527545870599427687607522015878767502480111508876792362930790698231147416109062372100616242764138857530482700759609289152687035666474187940685356471317584412164441939293899396095307070106769807619126472089384752200858566338014149368374292517928189605426569626477732219883778704413471283371372572093010665959244135007418441472771486326936693396716005025922670647319877237176548688827582518588490962940005843662343873515878479334486690600494745512145415033434757774324618308350103573905249128931932707806609697382470262147253583630380835207817862403914359387846657370801171704992092094173911395526533821664036108084471224611632995733085755510612909047802479943749808792445850635464584659577580765026657538546812688279832475486784324121064403534418187412098645477545149883190327514941429119354057085499702888473388884738772088506144998227852351905073770874945985891579570003329286489082776136205657033714254358825715471124365411511448210771582537957658500035718659968264171056548904275847177597515099761835971791200790419556382866193428294358380584406981849168146577435537863611913375280129781541232545726497428861941368779756014554488105663274647462166942924784374745723643744557928845552923750507985702547736490239607666880740117871469084482021683264728925973289622477957742300657367503506681180506433641029336133016279867467261290992776042205463692628925008068918413739263875809781348049244718261510098964,
  37805552520257714159576610570467598730939526381565502948723672180746786263080452296401509012154985136016105279036087354154216106496407374102772018726599923506760470173329468051516864573125645426146406474047557655214379148977891247167635638030092304683359146912691658226122818488499413219062157119994806592506738027478760985173019256032066878666800892824974391039978527488683796576699114679407302388083746862673894549325657339418742298414605799029717024487390551055286815945151230384720431956447482288396412900396887593953217038376636748986058349184498502018839155596024900336072335676009355238260679654917894705427281966320229705357915709657694877174855986669806738020427212388830300475319011843661887779585616017382597442014114106503158180456469045807515665960254645921795487600976065300842525562574778315472510511232018116293264968694710300045029126451056265576463199558209844883148131440106298292237068258800064938735290496863583895603295746069738399896848240964285434137656188722214560223846524643520660486839211889192389058327280904226314039479452068917103764026774786960002699392250076823237463842775872909441167847448003137778056797729199669597558267499470255423639137881496378009985416555770979164703213748502273388266646418447606345177955943332677991848997052966841228167854140165350692416589857463690673582022410687170079660708982413501688580157188194955378837718900455514460087346244021718841040570158799802938022005940580673515499554402985714381912217880278970436784713008458666658022401222720047359563706556706275264061464,
  74385925097659649309305602232342708044923873368584223107351256516359227280909541049480534319692650062975976457085253995242651468545560232913193755114770115656621724113729462434599552477684303134775798910756120034194080424770614168407820628581718323598798224595792634098497611021782138005659747487259915861657280806803950641706966014293484106109232064084816442656081187557405999369806495638857050921320242846478521403978223017327081887151419755999659049889138952118119459357421690843651816900269033007421390454305476565381868560394965604543206310387192882413961184089702402695944314261868507238314592051971171370380153652180492887669054560070365727761690799345778387693016005497224203696169449522586607551030488185540624771878238841626933102135162145722189740830728290799602508877013211076856417689198119475064902663613974024529572056198203725718659794427956328693812862586912738878711097570416487358080542548590229541743038378203635939914742378669553129822138837998359457444976309781569737663876491400208541668444731393743465612527355776657451800892396606319604029671917861988752446351363105919511017013937714564571791699466500905611136336778159610158382824997569872598926995211679439814274217187383142129823318229872035473941320202459434888594693451168429487756611828801694221317710512134371188342174144122796389882803176544755720520025889394161991116630327017250288416375768133006931927055937552848633175432600586261694675167980674621796339348675658517906810768591137507300611780325101471338184306713222420379991462428972226603045300,
  2275334179458869788751898515551451039052597328414761362218348462920264728215999241027092703251357142924476699111545096846247382451847644776385584108283444660808289429115644859385749050033429872902873413405145750697549746332135291147243949520850308725764015461900972804758441110354440595091525299416776671393033997040904918684986181362468157571344624349421694903055370180799138783692488973064891848784187381685397686269646277551570361627757709194052975004682977645686190016181347557439175031182460329189354097376202150815851096731292343906311462674704461889105243367275300565123726432820518071559389210984588416637371678894591531913697158943942125413876112377773821909687371144828149502313561147919059799251317139736023027247776980908526801307383595769958204705018243920594249176650536305032195264514398933783099375434780533290788727890148386346398376256877890342307433860031336188121947214377969599997434849316779120169477276007243297032219904189043624373741265550115610746660000085110502983582367385671366621855986176202651455633423490627959523242327504759842221485647095351457749041080952107444195594620512940125529709741940795571452405119526900527008400157162642007192058433575584543443122633833926160239977437112997493809124225670635512534021035176954410634235536549761805942509210222720175478757573053076472524820173462249800305266561708335487990268553467015930321990568235474333185807683008239885494083505014383916157584696244267331027077357547708348530861980847586132211606580278511832459559399255316633456055083607780136866837,
  2275334179458869788751898515551451039052597328414761362218348462920264728215999241027092703251357142924476699111545096846247382451847644776385584108283444660808289429115644859385749050033429872902873413405145750697549746332135291147243949520850308725764015461900972804758441110354440595091525299416776671393033997040904918684986181362468157571344624349421694903055370180799138783692488973064891848784187381685397686269646277551570361627757709194052975004682977645686190016181347557439175031182460329189354097376202150815851096731292343906311462674704461889105243367275300565123726432820518071559389210984588416637371678894591531913697158943942125413876112377773821909687371144828149502313561147919059799251317139736023027247776980908526801307383595769958204705018243920594249176650536305032195264514398933783099375434780533290788727890148386346398376256877890342307433860031336188121947214377969599997434849316779120169477276007243297032219904189043624373741265550115610746660000085110502983582367385671366621855986176202651455633423490627959523242327504759842221485647095351457749041080952107444195594620512940125529709741940795571452405119526900527008392724964785967211391122101485904156892570530247231540704969962308154588699205126086610897019062875692524155879562709078080088357837751635820120614973330160309005447953500641198297328414402376172590205493986915614032907614098781123664655347243641274106906215072830940700437392815065260477923142154554788120956513362357465086156830550106732153746407600286620191480729309275056263188,
  2275334179458869788751898515551451039052597328414761362218348462920264728215999241027092703251357142924476699111545096846247382451847644776385584108283444660808289429115644859385749050033429872902873413405145750697549746332135291147243949520850308725764015461900972804758441110354440595091525299416776671393033997040904918684986181362468157571344624349421694903055370180799138783692488973064891848784187381685397686269646277551570361627757709194052975004682977645686190016181347557439175031182460329189354097376202150815851096731292343906311462674704461889105243367275300565123726432820518071559389210984588416637371678894591531913697158943942125413876112377773821909687371144828149502313561147919059799251317139736023027247776980908526801307383595769958204705018243920780867771117687178597592648654622767587238247832300196018975341158394381287466857317481907544265001257831441544847455404944830959058518320528668009262663374734932043968279160221163925563014706877316595458136319893753828103625686281808121359421552635163580420983733656329384439683002313096530647778660199843560344515617589507316277782297066656621789038155991027791117973530729526712406315758546419158574099056340506983001064056548034241432392800092088448219860995322248274460373047107365999539016001312425069303962097234042041111681329825201136388636163030193673939221271029216482031275539635479856474774727348346973767252151700114877864940208966823859282491933123592018622951274794985577361087525976341360831311209776363339655541044827571102827463287624071544592406,
  2275334179458869788751898515551451039052597328414761362218348462920264728215999241027092703251357142924476699111545096846247382451847644776385584108283444660808289429115644859385749050033429872902873413405145750697549746332135291147243949520850308725764015461900972804758441110354440595091525299416776671393033997040904918684986181362468157571344624349421694903055370180799138783692488973064891848784187381685397686269646277551570361627757709194052975004682977645686190016181347557439175031182460329189354097376202150815851096731292343906311462674704461889105243367275300565123726432820518071559389210984588416637371678894591531913697158943942125413876112377773821909687371144828149502313561147919059799251317139736023027247776980908526801307383595769958204705018243920594249176650536305032195264514398933783099375434780533290788727890148386346398376256877890342307433860031336188121947214377969599997434849316779120169477276007243297032219904189043624373741265550115610746660000085110502983582367385671366621855986176202651455633423490627959523242327504759842221485647095351457749041080952107444195594620512940125529709741940795571452405119526900527008392724964785967211391122101485904156892570530247231540704969962308154588699205126086610897019062875692524155879562709078080088357837751635820120614973330160309005447953500641198297328414402376172590205493986915614032907614098781123664655347243641274106906215072830940700437392815065260477923142154554788120956513362357465086156830550106732153746407600286620191480729309275056263188,
  2275334179458869788751898515551451039052597328414761362218348462920264728215999241027092703251357142924476699111545096846247382451847644776385584108283444660808289429115644859385749050033429872902873413405145750697549746332135291147243949520850308725764015461900972804758441110354440595091525299416776671393033997040904918684986181362468157571344624349421694903055370180799138783692488973064891848784187381685397686269646277551570361627757709194052975004682977645686190016181347557439175031182460329189354097376202150815851096731292343906311462674704461889105243367275300565123726432820518071559389210984588416637371678894591531913697158943942125413876112377773821909687371144828149502313561147919059799251317139736023027247776980908526801307383595769958204705018243920594249176650536305032195264514398933783099375434780533290788727890148386346398376256877890342307433860031336188121947214377969599997434849316779120169477276007243297032219904189043624373741265550115610746660000085110502983582367385671366621855986176202651455633423490627959523242327504759842221485647095351457749041080952107444195594620512940125529709741940795571452405119526900527008400157162642007192058433575584543443122633833926160239977437112997493809124225670635512534021035176954410634235536549761805942509210222720175478757573053076472524820173462249800305266561708335487990268553467015930321990568235474333185807683008239885494083505014383916157584696244267331027077357547708348530861980847586132211606580278511832459559399255316633456055083607780136866837,
  2275334179458869788751898515551451039052597328414761362218348462920264728215999241027092703251357142924476699111545096846247382451847644776385584108283444660808289429115644859385749050033429872902873413405145750697549746332135291147243949520850308725764015461900972804758441110354440595091525299416776671393033997040904918684986181362468157571344624349421694903055370180799138783692488973064891848784187381685397686269646277551570361627757709194052975004682977645686190016181347557439175031182460329189354097376202150815851096731292343906311462674704461889105243367275300565123726432820518071559389210984588416637371678894591531913697158943942125413876112377773821909687371144828149502313561147919059799251317139736023027247776980908526801307383595769958204705018243920594249176650536305032195264514398933783099375434780533290788727890148386346398376256877890342307433860031336188121947214377969599997434849316779120169477276007243297032219904189043624373741265550115610746660000085110502983582367385671366621855986176202651455633423490627959523242327504759842221485647095351457749041080952107444195594620512940125529709741940795571452405119526900527008392724964785967211391122101485904156892570530247231540704969962308154588699205126086610897019062875692524155879562709078080088357837751635820120614973330160309005447953500641198297328414402376172590205493986915614032907614098781123664655347243641274106906215072830940700437392815065260477923142154554788120956513362357465086156830550106732153746407600286620191480729309275056263188,
  42356220879191674761379428986787913720418398547174637765333846821063291760374755455880284765257453500934184427387693990661109817029139217524413225847891022191226705655892127597463629284999850633410939089625541135378120459449193626681353978428146256250300935686572877914162067434773095915515393133490478453466336976997866329680668179058540422655169167160177519445632371532168130315365053795004375055580215428225670347950313991531602603358366138164988327353186618261520176247005473476518552904369836713281670660525315189769548044519456284059928984001371058852805694633310728949597167811413699597900267879851941957201094293057661331519812535470802108672429734900203879831721747520668079833945054374114569224749199881793732318271680487275239036122203483861495208614075088829996194803755343772021047937687427246043772431686878145466380139317767556912944196891762580306703133116922155733893414618904599451986335018149197849581725722083833549348973706185421042629131664768628601804327337019624529042886951177047148002037546041534053497852918954627514155284767434254713354880936415046287627417548841671221264021382729000542444674329608595283019644411665372557848773912130365943271534635438463323550479235303891321667869745062308222942357569136484692100204611945558125743690505105981922072769974164263611521881730264833353596470222501670270736418859781685140146389064496590998760690151085612246966715247601450198575640063373165395304001808504644494167922361547442421307811348707244596537089817429920812458707598397242652203158210641811468213271,
  2275334179458869788751898515551451039052597328414761362218348462920264728215999241027092703251357142924476699111545096846247382451847644776385584108283444660808289429115644859385749050033429872902873413405145750697549746332135291147243949520850308725764015461900972804758441110354440595091525299416776671393033997040904918684986181362468157571344624349421694903055370180799138783692488973064891848784187381685397686269646277551570361627757709194052975004682977645686190016181347557439175031182460329189354097376202150815851096731292343906311462674704461889105243367275300565123726432820518071559389210984588416637371678894591531913697158943942125413876112377773821909687371144828149502313561147919059799251317139736023027247776980908526801307383595769958204705018243920594249176650536305032195264514398933783099375434780533290788727890148386346398376256877890342307433860031336188121947214377969599997434849316779120169477276007243297032219904189043624373741265550115610746660000085110502983582367385671366621855986176202651455633423490627959523242327504759842221485647095351457749041080952107444195594620512940125529709741940795571452405119526900527008392724964785967211391122101485904156892570530247231540704969962308154588699205126086610897019062875692524155879562709078080088357837751635820120614973330160309005447953500641198297328414402376172590205493986915614032907614098781123664655347243641274106906215072830940700437392815065260477923142154554788120956513362357465086156830550106732153746407600286620191480729309275056263188,
  2275334179458869788751898515551451039052597328414761362218348462920264728215999241027092703251357142924476699111545096846247382451847644776385584108283444660808289429115644859385749050033429872902873413405145750697549746332135291147243949520850308725764015461900972804758441110354440595091525299416776671393033997040904918684986181362468157571344624349421694903055370180799138783692488973064891848784187381685397686269646277551570361627757709194052975004682977645686190016181347557439175031182460329189354097376202150815851096731292343906311462674704461889105243367275300565123726432820518071559389210984588416637371678894591531913697158943942125413876112377773821909687371144828149502313561147919059799251317139736023027247776980908526801307383595769958204705018243920594249176650536305032195264514398933783099375434780533290788727890148386346398376256877890342307433860031336188121947214377969599997434849316779120169477276007243297032219904189043624373741265550115610746660000085110502983582367385671366621855986176202651455633423490627959523242327504759842221485647095351457749041080952107444195594620512940125529709741940795571452405119526900527008400157162642007192058433575584543443122633833926160239977437112997493809124225670635512534021035176954410634235536549761805942509210222720175478757573053076472524820173462249800305266561708335487990268553467015930321990568235474333185807683008239885494083505014383916157584696244267331027077357547708348530861980847586132211606580278511832459559399255316633456055083607780136866837,
  2275334179458869788751898515551451039052597328414761362218348462920264728215999241027092703251357142924476699111545096846247382451847644776385584108283444660808289429115644859385749050033429872902873413405145750697549746332135291147243949520850308725764015461900972804758441110354440595091525299416776671393033997040904918684986181362468157571344624349421694903055370180799138783692488973064891848784187381685397686269646277551570361627757709194052975004682977645686190016181347557439175031182460329189354097376202150815851096731292343906311462674704461889105243367275300565123726432820518071559389210984588416637371678894591531913697158943942125413876112377773821909687371144828149502313561147919059799251317139736023027247776980908526801307383595769958204705018243920594249176650536305032195264514398933783099375434780533290788727890148386346398376256877890342307433860031336188121947214377969599997434849316779120169477276007243297032219904189043624373741265550115610746660000085110502983582367385671366621855986176202651455633423490627959523242327504759842221485647095351457749041080952107444195594620512940125529709741940795571452405119526900527008392724964785967211391122101485904156892570530247231540704969962308154588699205126086610897019062875692524155879562709078080088357837751635820120614973330160309005447953500641198297328414402376172590205493986915614032907614098781123664655347243641274106906215072830940700437392815065260477923142154554788120956513362357465086156830550106732153746407600286620191480729309275056263188,
  2275334179458869788751898515551451039052597328414761362218348462920264728215999241027092703251357142924476699111545096846247382451847644776385584108283444660808289429115644859385749050033429872902873413405145750697549746332135291147243949520850308725764015461900972804758441110354440595091525299416776671393033997040904918684986181362468157571344624349421694903055370180799138783692488973064891848784187381685397686269646277551570361627757709194052975004682977645686190016181347557439175031182460329189354097376202150815851096731292343906311462674704461889105243367275300565123726432820518071559389210984588416637371678894591531913697158943942125413876112377773821909687371144828149502313561147919059799251317139736023027247776980908526801307383595769958204705018243920780867771117687178597592648654622767587238247832300196018975341158394381287466857317481907544265001257831441544847455404944830959058518320528668009262663374734932043968279160221163925563014706877316595458136319893753828103625686281808121359421552635163580420983733656329384439683002313096530647778660199843560344515617589507316277782297066656621789038155991027791117973530729526712406315758546419158574099056340506983001064056548034241432392800092088448219860995322248274460373047107365999539016001312425069303962097234042041111681329825201136388636163030193673939221271029216482031275539635479856474774727348346973767252151700114877864940208966823859282491933123592018622951274794985577361087525976341360831311209776363339655541044827571102827463287624071544592406,
  2275334179458869788751898515551451039052597328414761362218348462920264728215999241027092703251357142924476699111545096846247382451847644776385584108283444660808289429115644859385749050033429872902873413405145750697549746332135291147243949520850308725764015461900972804758441110354440595091525299416776671393033997040904918684986181362468157571344624349421694903055370180799138783692488973064891848784187381685397686269646277551570361627757709194052975004682977645686190016181347557439175031182460329189354097376202150815851096731292343906311462674704461889105243367275300565123726432820518071559389210984588416637371678894591531913697158943942125413876112377773821909687371144828149502313561147919059799251317139736023027247776980908526801307383595769958204705018243920594249176650536305032195264514398933783099375434780533290788727890148386346398376256877890342307433860031336188121947214377969599997434849316779120169477276007243297032219904189043624373741265550115610746660000085110502983582367385671366621855986176202651455633423490627959523242327504759842221485647095351457749041080952107444195594620512940125529709741940795571452405119526900527008392724964785967211391122101485904156892570530247231540704969962308154588699205126086610897019062875692524155879562709078080088357837751635820120614973330160309005447953500641198297328414402376172590205493986915614032907614098781123664655347243641274106906215072830940700437392815065260477923142154554788120956513362357465086156830550106732153746407600286620191480729309275056263188,
  2275334179458869788751898515551451039052597328414761362218348462920264728215999241027092703251357142924476699111545096846247382451847644776385584108283444660808289429115644859385749050033429872902873413405145750697549746332135291147243949520850308725764015461900972804758441110354440595091525299416776671393033997040904918684986181362468157571344624349421694903055370180799138783692488973064891848784187381685397686269646277551570361627757709194052975004682977645686190016181347557439175031182460329189354097376202150815851096731292343906311462674704461889105243367275300565123726432820518071559389210984588416637371678894591531913697158943942125413876112377773821909687371144828149502313561147919059799251317139736023027247776980908526801307383595769958204705018243920594249176650536305032195264514398933783099375434780533290788727890148386346398376256877890342307433860031336188121947214377969599997434849316779120169477276007243297032219904189043624373741265550115610746660000085110502983582367385671366621855986176202651455633423490627959523242327504759842221485647095351457749041080952107444195594620512940125529709741940795571452405119526900527008400157162642007192058433575584543443122633833926160239977437112997493809124225670635512534021035176954410634235536549761805942509210222720175478757573053076472524820173462249800305266561708335487990268553467015930321990568235474333185807683008239885494083505014383916157584696244267331027077357547708348530861980847586132211606580278511832459559399255316633456055083607780136866837,
  2275334179458869788751898515551451039052597328414761362218348462920264728215999241027092703251357142924476699111545096846247382451847644776385584108283444660808289429115644859385749050033429872902873413405145750697549746332135291147243949520850308725764015461900972804758441110354440595091525299416776671393033997040904918684986181362468157571344624349421694903055370180799138783692488973064891848784187381685397686269646277551570361627757709194052975004682977645686190016181347557439175031182460329189354097376202150815851096731292343906311462674704461889105243367275300565123726432820518071559389210984588416637371678894591531913697158943942125413876112377773821909687371144828149502313561147919059799251317139736023027247776980908526801307383595769958204705018243920594249176650536305032195264514398933783099375434780533290788727890148386346398376256877890342307433860031336188121947214377969599997434849316779120169477276007243297032219904189043624373741265550115610746660000085110502983582367385671366621855986176202651455633423490627959523242327504759842221485647095351457749041080952107444195594620512940125529709741940795571452405119526900527008392724964785967211391122101485904156892570530247231540704969962308154588699205126086610897019062875692524155879562709078080088357837751635820120614973330160309005447953500641198297328414402376172590205493986915614032907614098781123664655347243641274106906215072830940700437392815065260477923142154554788120956513362357465086156830550106732153746407600286620191480729309275056263188]

private def word (i : ℕ) : ℕ := (libraryBits >>> (26*i)) % 67108864

private lemma inLibrary (i : ℕ) (hi : i < 520) : word i ∈ family := by
  have h : (List.range 520).all (fun i => family.contains (word i)) := by decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

private def masks (a u : ℕ) : Bool :=
  (a.testBit 0 && a.testBit 12) ||
    (decide (u%1024 < 520) && fits (envelope a 0) (word (u%1024)) &&
     decide (u/1024 < 520) && fits (envelope a 12) (word (u/1024)))

private def checkMasks : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | n+1,a,w => masks a (w%1048576) && checkMasks n (a+1) (w >>> 20)

private lemma look {n a w : ℕ} (hc : checkMasks n a w) (i : ℕ) (hl : a ≤ i) (hu : i < a+n) :
    ∃ u, masks i u := by
  induction n generalizing a w with
  | zero => omega
  | succ n ih =>
    rw [checkMasks,Bool.and_eq_true] at hc
    rcases hl.eq_or_lt with rfl|h
    · exact ⟨_,hc.1⟩
    exact ih hc.2 h (by omega)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 5000 in
private lemma cover : Covers family := by
  intro a ha h c hc
  have htest : (List.range 32).all (fun i =>
      checkMasks 256 (256*i) (directory.getD i 0)) := by decide +kernel
  have hi : a / 256 ∈ List.range 32 := List.mem_range.mpr (by omega)
  obtain ⟨u,hu⟩ := look (List.all_eq_true.mp htest _ hi) a (by omega) (by omega)
  simp only [masks,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hu
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hu.resolve_left h
  rcases hc with rfl|rfl
  · exact ⟨_,inLibrary _ h₁,h₂⟩
  exact ⟨_,inLibrary _ h₃,h₄⟩

private lemma clean : ∀ x ∈ family, dom x x = 0 := by
  have h : family.all (fun v => Nat.beq (dom v v) 0) := by decide +kernel
  exact fun x hx => Nat.eq_of_beq_eq_true (List.all_eq_true.mp h x hx)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w3_0 : Bag := [
  (66158707,13),(66289763,187),(66256999,323),(65257697,117),(65265888,298),(65528000,108),(65241315,79),
  (65503427,120),(65405135,200),(65126641,17),(65134832,91),(65110259,110),(65061113,383),(65069304,49),
  (65036540,91),(63947137,23),(63955328,392),(63406531,10),(63930755,370),(63373767,17),(63897991,6),
  (63308239,172),(63832463,140),(63701407,11),(63168992,14),(63144419,197),(63111655,134),(63037936,3),
  (63013363,3),(62964217,10),(62939644,3),(59761536,88),(60809984,20),(59736963,39),(60785411,91),
  (59704199,17),(59638671,100),(60687119,260),(59507615,20),(60293951,492),(59237312,20),(59212739,61),
  (59179975,3),(59114447,197),(58967009,134),(58975200,355),(58950627,121),(58844144,17),(58819571,68),
  (58770425,442),(58778616,51),(58745852,17),(54511105,3),(54519296,500),(54494723,429),(54461959,3),
  (54396431,260),(54265375,3),(54003263,28),(53479039,3),(51365761,25),(51373952,392),(51349379,385),
  (51316615,8),(51251087,138),(51120031,11),(50841537,6),(50825155,7),(50792391,3),(50726863,57),
  (50579425,129),(50587616,14),(50563043,65),(50530279,263),(50456560,6),(50431987,6),(50382841,7),
  (50358268,6),(37735937,14),(41929729,6),(37719555,64),(41913347,7),(37686791,17),(41880583,3),
  (37621263,172),(41815055,68),(37490207,17),(41683999,3),(37228095,83),(41421887,389),(36703871,20),
  (39849215,500),(35639041,6),(35622659,7),(35589895,3),(35524367,68),(35393311,3),(35131199,389),
  (34590593,100),(34541447,120),(34475919,186),(34344863,120),(33951695,11),(33804257,374),(33755111,189),
  (33607673,510),(16750595,510),(16717831,3),(8264719,192),(16652303,257),(16521247,3),(7871551,34),
  (16259135,94),(7347327,3),(15734911,3),(14686463,17),(12589567,6),(4169219,432),(4070927,185),
  (3677759,20),(1974031,78),(1580863,11),(1023875,410),(925583,68),(499651,13),(401359,138),
  (237539,136),(204775,185),(106483,13),(33435662,253),(33452044,260),(33501190,10),(33304606,10),
  (33058876,97),(33042494,416),(32567416,6),(32518270,10),(31715552,114),(31977664,3),(31518968,377),
  (31469822,422),(29487600,3),(29389308,3),(29372926,4),(26211200,20),(27259648,3),(25686976,3),
  (25424864,131),(25228280,449),(25179134,500),(16676876,192),(16578584,71),(16316472,321),(16382000,131),
  (16283708,34),(15857776,3),(15988832,389),(15792248,62),(15759484,3),(15743102,10),(15202496,17),
  (14809328,17),(14743800,58),(14711036,17),(14694654,61),(13105600,3),(13629824,500),(12843488,386),
  (12712432,3),(12646904,68),(12614140,3),(12597758,13),(8338438,16),(8272910,55),(8289292,260),
  (8141854,16),(7896124,97),(7879742,376),(7404664,6),(7355518,3),(6552800,114),(6814912,3),
  (6421744,3),(6356216,374),(6323452,3),(6307070,426),(4144646,75),(4095500,117),(3997208,146),
  (3948062,75),(3735096,260),(3800624,117),(3702332,20),(3685950,2),(3407456,406),(3210872,140),
  (3161726,91),(2047750,16),(1982222,169),(1998604,146),(1900312,114),(1851166,16),(1638200,92),
  (1605436,11),(1589054,399),(999302,97),(933774,95),(851864,317),(802718,97),(475078,3),
  (409550,125),(425932,206),(212966,189)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t3_0 : List ℕ := [59212161,31580256,65241153,29876352]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m3_0 : List Move := [(59212161,31580256,66633744,262400),(59212161,31580256,65241153,256),(59212161,31580256,29876352,0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual3_0 : checkBag (u3_0.filter (linked 66633744)) t3_0 u3_0 w3_0 20 523 50 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban3_0 : banned u3_0 51 66633744 :=
  direct (steps := m3_0) dual3_0 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step3_0 : safe u3_1 51 → safe u3_0 51 :=
  discard (by decide +kernel) ban3_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w3_1 : Bag := [
  (66183280,97),(66306145,13),(66314336,413),(66158707,260),(66289763,250),(66256999,13),(65265888,55),
  (65528000,42),(65503427,260),(65405135,510),(65134832,37),(65110259,192),(65061113,71),(65069304,318),
  (65036540,134),(63422913,3),(63431104,89),(63947137,3),(63955328,386),(63406531,189),(63930755,68),
  (63373767,3),(63897991,3),(63832463,7),(63701407,6),(63160801,13),(63168992,321),(63144419,58),
  (63111655,13),(63037936,97),(63013363,260),(59753345,17),(59761536,86),(60801793,3),(60809984,28),
  (59736963,172),(60785411,260),(59704199,17),(60752647,3),(59638671,64),(60687119,429),(59507615,14),
  (60556063,3),(60293951,500),(59237312,22),(59212739,185),(59114447,432),(58967009,75),(58917863,75),
  (58844144,17),(58819571,117),(58770425,146),(58778616,263),(58745852,114),(54519296,492),(54494723,260),
  (54396431,91),(54003263,20),(53479039,3),(51365761,3),(51373952,389),(51349379,68),(51316615,3),
  (51251087,7),(51120031,6),(50849728,6),(50825155,78),(50579425,16),(50587616,404),(50563043,169),
  (50530279,16),(50456560,11),(50431987,146),(50382841,114),(50391032,92),(37735937,20),(41929729,11),
  (37719555,117),(41913347,123),(41880583,23),(37621263,42),(41815055,367),(41683999,23),(37228095,88),
  (41421887,392),(36703871,20),(39849215,500),(35639041,11),(35622659,138),(35589895,8),(35524367,385),
  (35393311,25),(35131199,392),(34590593,120),(34574211,186),(34541447,120),(34344863,100),(34066369,5),
  (34049987,63),(34017223,5),(33951695,410),(33804257,92),(33787875,100),(33755111,92),(33607673,317),
  (8363011,189),(16750595,200),(8264719,13),(16652303,120),(16259135,108),(15734911,3),(6298879,3),
  (14686463,17),(12589567,3),(4169219,180),(4136455,20),(4070927,58),(3677759,20),(3153535,3),
  (2072323,57),(2039559,3),(1974031,7),(1842975,6),(1023875,11),(499651,138),(401359,13),
  (237539,125),(204775,3),(106483,206),(33435662,187),(33452044,13),(33501190,323),(32764000,13),
  (32567416,6),(31977664,3),(31518968,65),(31469822,389),(30404992,3),(29618656,13),(29422072,6),
  (26211200,17),(27259648,3),(25686976,3),(25424864,88),(25293808,3),(25228280,137),(25195516,3),
  (25179134,406),(16660494,62),(16676876,127),(16578584,383),(16529438,134),(16316472,49),(16382000,91),
  (16283708,91),(16267326,298),(15988832,419),(15792248,377),(15743102,114),(14940384,71),(15202496,17),
  (14809328,20),(14743800,55),(14711036,20),(13629824,500),(12843488,419),(12646904,377),(12597758,114),
  (8338438,134),(8272910,194),(8289292,6),(8191000,7),(7994416,6),(7896124,6),(7879742,14),
  (7601248,7),(6552800,10),(6814912,6),(6421744,3),(6356216,68),(6323452,3),(6307070,386),
  (4079118,124),(4095500,65),(3997208,445),(3948062,134),(3735096,51),(3800624,14),(3702332,14),
  (3685950,355),(3276400,3),(3407456,500),(3210872,449),(3178108,3),(3161726,131),(2047750,263),
  (1982222,65),(1998604,6),(1900312,7),(1851166,129),(1703728,6),(1605436,6),(1589054,14),
  (999302,189),(851864,510),(802718,374),(475078,185),(409550,136),(425932,13),(212966,189)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t3_1 : List ℕ := [3935247,15740988,7342143,16519182]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m3_1 : List Move := [(3935247,15740988,66600984,1025),(3935247,15740988,7342143,1),(3935247,15740988,16519182,0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual3_1 : checkBag (u3_1.filter (linked 66600984)) t3_1 u3_1 w3_1 20 523 50 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban3_1 : banned u3_1 51 66600984 :=
  direct (steps := m3_1) dual3_1 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step3_1 : safe u3_2 51 → safe u3_1 51 :=
  discard (by decide +kernel) ban3_1 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w3_2 : Bag := [
  (66871324,25),(66895897,81),(67002380,66),(66633785,40),(66641976,51),(66682931,51),(66609212,3),
  (66256999,121),(66109561,11),(66117752,9),(66084988,58),(65208551,51),(65036540,94),(63422913,6),
  (63955328,166),(63406531,34),(63930755,132),(63897991,6),(63308239,109),(63832463,57),(63701407,6),
  (63144419,75),(63111655,12),(63013363,34),(62964217,17),(62972408,61),(60801793,6),(60785411,34),
  (60687119,109),(60293951,166),(59212739,34),(59114447,51),(58967009,6),(58975200,160),(58950627,17),
  (58835953,6),(58819571,34),(58770425,81),(58778616,7),(58745852,6),(54519296,166),(52397827,54),
  (54494723,78),(52365063,6),(52299535,26),(54396431,31),(52168479,6),(53479039,6),(51373952,166),
  (51349379,78),(51251087,31),(50849728,6),(50825155,60),(50726863,90),(50579425,28),(50563043,30),
  (50530279,31),(50448369,6),(50431987,45),(50391032,57),(50358268,21),(41929729,6),(37719555,61),
  (41913347,27),(41880583,6),(37621263,77),(41815055,58),(41683999,6),(41421887,166),(39849215,166),
  (35639041,6),(35524367,58),(35131199,166),(34574211,34),(34475919,51),(33804257,123),(33755111,51),
  (33673201,15),(33656819,15),(33607673,94),(16750595,139),(16652303,108),(15734911,6),(12589567,6),
  (4169219,78),(4070927,31),(3153535,6),(2072323,27),(2039559,6),(1842975,6),(1023875,105),
  (925583,57),(499651,33),(401359,64),(237539,16),(204775,57),(106483,33),(33435662,37),
  (33452044,45),(33501190,24),(33320988,6),(33353752,64),(33304606,27),(33091640,51),(33157168,6),
  (33042494,111),(31518968,11),(31469822,57),(29880768,6),(29389308,6),(29372926,15),(27259648,6),
  (25424864,6),(25293808,6),(25228280,102),(25179134,145),(16726022,9),(16676876,57),(16316472,51),
  (16267326,34),(15988832,166),(15792248,64),(15759484,6),(15743102,21),(14940384,6),(14809328,6),
  (14743800,91),(14694654,88),(13629824,166),(12843488,160),(12646904,64),(12597758,6),(8338438,51),
  (8272910,30),(8289292,25),(8191000,90),(8141854,60),(7928888,31),(7879742,78),(7470192,6),
  (7404664,20),(7355518,33),(6814912,6),(6356216,11),(6323452,6),(6307070,72),(4144646,43),
  (4079118,17),(4095500,6),(3997208,51),(3948062,34),(3407456,166),(3210872,135),(3161726,61),
  (2047750,18),(1982222,57),(1998604,31),(1900312,84),(1851166,27),(1638200,31),(1703728,6),
  (1605436,6),(1589054,105),(999302,34),(950156,32),(851864,51),(802718,34),(409550,17),
  (425932,89),(212966,66)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t3_2 : List ℕ := [50381808,200643,50398179,33802176,36849]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m3_2 : List Move := [(50381808,200643,50398179,16793600),(50381808,200643,33802176,16384),(50381808,200643,36849,0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual3_2 : checkBag (u3_2.filter (linked 65126496)) t3_2 u3_2 w3_2 15 172 50 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban3_2 : banned u3_2 51 65126496 :=
  direct (steps := m3_2) dual3_2 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step3_2 : safe u3_3 51 → safe u3_2 51 :=
  discard (by decide +kernel) ban3_2 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w3_3 : Bag := [
  (66895897,502),(66904088,209),(66682931,209),(66306145,3),(66289763,166),(66256999,336),(65257697,177),
  (65519809,126),(65528000,405),(65241315,169),(65503427,70),(65208551,40),(65470663,63),(65405135,272),
  (63431104,3),(63955328,240),(63930755,515),(63897991,63),(63308239,169),(63832463,144),(63701407,126),
  (63144419,169),(63111655,333),(59753345,63),(59761536,405),(60809984,3),(59736963,124),(60785411,9),
  (59638671,63),(60687119,441),(60556063,54),(60293951,468),(59212739,9),(59114447,209),(58967009,333),
  (58975200,375),(58950627,200),(58844144,3),(58819571,9),(58770425,702),(58778616,6),(58745852,3),
  (52422400,6),(54519296,702),(52397827,3),(54494723,699),(54396431,207),(54265375,9),(54003263,180),
  (53479039,63),(51365761,260),(51373952,249),(51349379,252),(51316615,326),(51251087,75),(51120031,252),
  (50841537,3),(50849728,3),(50726863,112),(50579425,57),(50587616,109),(50563043,112),(50530279,390),
  (50391032,9),(37735937,9),(41913347,3),(37686791,9),(37621263,320),(41815055,175),(37228095,144),
  (41421887,378),(36703871,9),(39849215,639),(35524367,175),(35131199,315),(34590593,196),(34541447,130),
  (34475919,65),(34344863,144),(34017223,3),(33804257,539),(33755111,206),(33673201,6),(33656819,3),
  (33607673,702),(16750595,708),(8264719,88),(16652303,448),(7871551,194),(16259135,139),(6298879,63),
  (14686463,9),(4169219,702),(4070927,207),(3939871,9),(3677759,46),(1580863,197),(1023875,515),
  (991111,66),(925583,275),(794527,55),(401359,172),(237539,172),(204775,330),(33435662,227),
  (33452044,484),(33353752,18),(33091640,344),(33157168,140),(33058876,140),(33042494,571),(32764000,112),
  (31715552,140),(31977664,54),(31486204,16),(31469822,695),(30404992,9),(29618656,109),(29422072,9),
  (26211200,54),(25424864,224),(25228280,693),(25179134,708),(16726022,3),(16660494,35),(16676876,209),
  (16529438,1),(16316472,125),(16382000,84),(16283708,84),(15988832,375),(15792248,18),(15743102,1),
  (14940384,30),(14809328,54),(14743800,639),(14711036,38),(14694654,6),(13629824,648),(12843488,378),
  (12646904,9),(12597758,3),(8272910,162),(8289292,302),(8158236,2),(8191000,198),(7928888,55),
  (7994416,249),(7896124,247),(7879742,377),(7601248,3),(7404664,180),(7371900,2),(6552800,240),
  (6814912,63),(6421744,9),(6323452,25),(6307070,639),(4144646,9),(4079118,245),(3997208,209),
  (3685950,85),(3276400,54),(3407456,405),(3210872,468),(3178108,36),(3161726,9),(1982222,250),
  (1998604,207),(1867548,45),(1900312,250),(1703728,252),(1605436,207),(1589054,374),(999302,130),
  (933774,124),(851864,209),(802718,85),(425932,502),(212966,209)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t3_3 : List ℕ := [59113863,35128863,59244831,52298247,33818511]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m3_3 : List Move := [(59113863,35128863,59244831,8519680),(59113863,35128863,52298247,131072),(59113863,35128863,33818511,0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual3_3 : checkBag (u3_3.filter (linked 65060976)) t3_3 u3_3 w3_3 63 711 50 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban3_3 : banned u3_3 51 65060976 :=
  direct (steps := m3_3) dual3_3 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step3_3 : safe u3_4 51 → safe u3_3 51 :=
  discard (by decide +kernel) ban3_3 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w3_4 : Bag := [
  (67002380,134),(66633785,4),(66699313,10),(66707504,124),(66682931,124),(66609212,124),(66256999,10),
  (66084988,6),(65503427,55),(65470663,5),(65405135,123),(65036540,132),(63947137,13),(63955328,123),
  (63406531,50),(63930755,20),(63897991,4),(63701407,11),(63144419,24),(63111655,4),(63013363,106),
  (62939644,4),(60785411,105),(60752647,9),(60687119,125),(60556063,3),(60293951,124),(59212739,55),
  (59114447,134),(58819571,4),(58778616,16),(58745852,118),(52414209,15),(52422400,19),(52397827,18),
  (52365063,4),(52168479,8),(54003263,2),(53479039,8),(51365761,2),(51373952,100),(50849728,38),
  (50825155,81),(50726863,2),(50587616,98),(50456560,40),(50431987,132),(50391032,80),(37735937,63),
  (41929729,71),(37686791,2),(41880583,134),(41815055,4),(41683999,132),(41421887,4),(40897663,130),
  (35622659,59),(35524367,134),(35131199,130),(34574211,57),(33951695,136),(33787875,6),(33607673,58),
  (16750595,67),(7871551,2),(6298879,8),(14686463,4),(12589567,122),(2072323,16),(1974031,2),
  (1580863,6),(1023875,4),(499651,77),(237539,53),(106483,76),(33501190,4),(33353752,14),
  (33304606,14),(32764000,14),(32518270,8),(30404992,15),(27259648,119),(25179134,16),(16726022,63),
  (16578584,122),(16529438,122),(16267326,2),(15988832,122),(15792248,136),(15743102,126),(14711036,2),
  (13105600,130),(12843488,6),(12712432,132),(12646904,4),(12614140,134),(8338438,75),(8191000,16),
  (8141854,14),(7470192,4),(7601248,12),(7371900,2),(7355518,8),(6814912,8),(4144646,61),
  (3997208,120),(3948062,122),(3407456,114),(3210872,132),(3178108,4),(3161726,122),(2047750,61),
  (1982222,14),(1998604,2),(1900312,16),(1703728,24),(1605436,2),(1589054,10),(999302,57),
  (851864,94),(802718,122),(409550,81),(425932,44),(212966,9)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t3_4 : List ℕ := [66863112,66175008,66125859,66076728,63373443,63176847,62980323,51380799,37733376,4196607,36849,16786428,16715778,9433344,2358336,933636,589584,540444,147396]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def r3_4 : Rows := [[63422592,59752704],[62931192,29368572],[52363779,51315459],[52167183,51118863],[51364608,34588416],[50791299,50561985,50529219],[50594703,50463687],[50578368,33802176,17032128],[50398179,50365425],[50381808,16835568],[37684227,4131843],[37487631,8128527,3935247],[7342143,3148863],[1838607,921351,790287],[1052223,528159],[1019649,986883],[266127,135111],[233409,200643],[16543752,16314384],[16527372,16519182],[15855648,14938176],[15790128,15757368,14741616],[15740988,15732798],[12841152,8647104],[12644592,8450544,4258032],[12595452,4208892],[4135938,4078596],[3963912,3734544],[3947532,3939342,3685404],[3210288,2161776],[3161148,2112636]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def b3_4 : Rows := [[51364608,4131843,52363779,37733376,1019649],[50381808,12595452,62931192,16786428,8450544],[3935247,15740988,7342143,16519182,3685404],[51315459,3935247,52167183,37684227,921351],[51364608,12841152,63422592,17032128,9433344],[50578368,12644592,63029472,16835568,8647104],[3148863,12595452,4196607,15732798,2112636]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m3_4 : List (List Move) := [[(51364608,4131843,52363779,16793600),(51364608,4131843,37733376,16384),(51364608,4131843,1019649,0)],[(50381808,12595452,62931192,33554944),(50381808,12595452,16786428,512),(50381808,12595452,8450544,0)],[(3935247,15740988,7342143,262145),(3935247,15740988,16519182,262144),(3935247,15740988,3685404,0)],[(51315459,3935247,52167183,16842752),(51315459,3935247,37684227,65536),(51315459,3935247,921351,0)],[(51364608,12841152,63422592,33554944),(51364608,12841152,17032128,512),(51364608,12841152,9433344,0)],[(50578368,12644592,63029472,33554944),(50578368,12644592,16835568,512),(50578368,12644592,8647104,0)],[(3148863,12595452,4196607,1048577),(3148863,12595452,15732798,1048576),(3148863,12595452,2112636,0)]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def s3_4 : Search := .cut 2 [.cut 9 [.cut 24 [.cut 25 [.cut 26 [.cut 23 [.cut 1 [.cut 22 [.cut 22 [.cut 19 [.cut 18 [.cut 15 [.cut 15 [.cut 15 [.cut 15 [.cut 8 [.cut 1 [.cut 3 [.cut 2 [.cut 2 []]]],.cut 9 [.cut 10 [.cut 2 [.stop 0]],.cut 9 [.cut 8 [.stop 2]]]]]]]],.cut 19 [.cut 7 [.stop 1]]],.cut 9 [.stop 6]]]]]]]]]],.cut 4 [.cut 5 [.cut 20 [.cut 17 [.cut 17 [.cut 17 [.cut 9 [.cut 10 [.cut 9 [.cut 9 [.cut 3 [.cut 0 [.stop 4]]]]]]]]]]],.cut 4 [.cut 2 [.cut 4 [.cut 4 [.cut 5 [.cut 12 [.cut 11 [.cut 12 [.cut 14 []]]],.cut 6 [.cut 7 [.cut 2 [.cut 0 [.cut 5 [.cut 5 [.cut 15 [.cut 13 [.cut 2 [.stop 3]],.cut 16 [.cut 12 [.cut 0 [.cut 12 [.cut 12 [.cut 10 [.cut 7 [.cut 4 [.cut 4 [.cut 4 [.cut 5 [.cut 0 [.stop 5]]]]],.cut 7 [.cut 2 [.stop 6]]]]]]]]]]]]]]],.cut 6 [.cut 5 [.cut 12 [.cut 6 [.cut 6 [.cut 15 [.cut 13 [.cut 4 [.cut 12 [.cut 12 [.cut 10 [.cut 8 [.cut 5 [.cut 5 [.cut 5 [.cut 5 [.cut 3 [.stop 5]]]]]]]]]]],.cut 16 [.cut 12 [.cut 1 [.cut 12 [.cut 12 [.cut 10 [.cut 8 [.cut 5 [.cut 5 [.stop 2]]]]]]]]]]]]]]]]]]]]]]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual3_4 : checkBag (u3_4.filter (linked 63029472)) t3_4 r3_4.flatten w3_4 2 136 50 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma kill3_4 : rejects b3_4 m3_4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma done3_4 : explore b3_4 55 s3_4 r3_4 (63029472 :: t3_4) (50-t3_4.length) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban3_4 : banned u3_4 51 63029472 :=
  branching dual3_4 (by decide +kernel) kill3_4 done3_4
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step3_4 : safe u3_5 51 → safe u3_4 51 :=
  discard (by decide +kernel) ban3_4 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w3_5 : Bag := [
  (67002380,92),(66289763,31),(66256999,61),(65257697,22),(65519809,9),(65528000,61),(65241315,30),
  (65470663,31),(63947137,22),(63406531,5),(63930755,56),(63308239,62),(63701407,30),(63144419,62),
  (62964217,92),(59753345,9),(59761536,21),(60801793,40),(59704199,36),(60687119,56),(59507615,38),
  (60293951,24),(58967009,30),(58917863,30),(54519296,92),(54494723,52),(52365063,2),(54461959,38),
  (52299535,8),(54265375,28),(54003263,26),(53479039,42),(51365761,22),(51316615,54),(51120031,54),
  (50579425,62),(50530279,62),(50382841,92),(41913347,2),(37621263,12),(41815055,42),(41683999,38),
  (40897663,50),(35639041,40),(35524367,32),(35131199,38),(34590593,30),(34066369,40),(33951695,38),
  (33804257,14),(33755111,30),(33673201,16),(16750595,90),(8330247,50),(16521247,12),(7871551,42),
  (6298879,92),(4136455,40),(2072323,52),(1974031,6),(1580863,54),(991111,40),(925583,54),
  (499651,22),(466887,24),(237539,16),(106483,76),(33042494,92),(31977664,31),(31469822,92),
  (26211200,71),(25424864,92),(25228280,92),(25179134,92),(16726022,2),(16660494,42),(16545820,12),
  (16578584,34),(16529438,38),(16382000,92),(15202496,61),(14743800,46),(13629824,21),(8338438,2),
  (8289292,46),(7928888,46),(6552800,46),(6814912,10),(6421744,46),(6323452,46),(4095500,44),
  (3964444,2),(3735096,38),(3800624,8),(3407456,36),(3178108,46),(1982222,46),(1998604,2),
  (1900312,44),(1703728,48),(1605436,8),(1589054,38),(933774,38),(950156,6),(475078,6),
  (425932,86)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t3_5 : List ℕ := [16543752,12644592,4208892,3161148,2161776,540444]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m3_5 : List Move := [(12644592,540444,16543752,12582976),(12644592,540444,4208892,4194368),(3161148,12644592,4208892,1048580),(3161148,12644592,2161776,4),(3161148,12644592,540444,0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual3_5 : checkBag (u3_5.filter (linked 66109488)) t3_5 u3_5 w3_5 46 92 50 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban3_5 : banned u3_5 51 66109488 :=
  direct (steps := m3_5) dual3_5 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step3_5 : safe u3_6 51 → safe u3_5 51 :=
  discard (by decide +kernel) ban3_5 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w3_6 : Bag := [
  (66895897,8),(67002380,100),(66633785,86),(66641976,10),(66682931,14),(66256999,94),(66117752,12),
  (65208551,9),(65405135,5),(65110259,66),(65061113,42),(65069304,48),(65036540,6),(63406531,66),
  (63897991,42),(63832463,30),(63701407,73),(63111655,33),(63037936,18),(62939644,12),(59761536,30),
  (60801793,78),(60785411,30),(60752647,36),(59507615,35),(59229121,6),(59212739,36),(59114447,36),
  (58967009,72),(58917863,39),(58844144,54),(58819571,36),(58770425,72),(58778616,24),(54519296,36),
  (52365063,42),(52299535,30),(52168479,43),(54265375,35),(51906367,27),(53479039,81),(50726863,37),
  (50587616,30),(50530279,33),(50456560,12),(50358268,108),(37735937,34),(41929729,38),(41913347,70),
  (41880583,38),(37621263,8),(41815055,62),(37490207,3),(41421887,70),(36703871,27),(35639041,74),
  (35589895,28),(34590593,34),(34475919,33),(34344863,38),(34066369,74),(34017223,38),(33804257,34),
  (33673201,32),(33656819,75),(16652303,8),(16521247,38),(15734911,38),(14686463,10),(12589567,98),
  (3939871,35),(3153535,48),(1580863,33),(991111,80),(794527,37),(204775,70),(106483,1),
  (33501190,8),(33320988,26),(33353752,44),(33304606,62),(33091640,28),(33157168,26),(33042494,20),
  (32534652,38),(32518270,50),(31486204,4),(31469822,10),(29618656,24),(29389308,66),(29372926,10),
  (27259648,72),(25686976,78),(25293808,12),(25228280,6),(16726022,100),(16545820,20),(16382000,10),
  (15857776,42),(15988832,30),(15792248,2),(14940384,36),(15202496,42),(14711036,6),(13629824,36),
  (12843488,6),(12712432,66),(12646904,24),(12614140,12),(8289292,8),(8158236,8),(8191000,72),
  (8141854,70),(7994416,26),(7896124,8),(7404664,34),(7355518,36),(6814912,30),(6356216,18),
  (6323452,48),(6307070,24),(4144646,108),(4095500,20),(3948062,2),(3735096,10),(3702332,46),
  (3276400,30),(3407456,78),(3210872,8),(1998604,80),(1900312,8),(1851166,11),(1638200,9),
  (1605436,35),(1589054,27),(999302,28),(819100,17),(851864,91),(409550,71),(212966,37)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t3_6 : List ℕ := [16543752,12644592,4208892,3161148,2161776,540444]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m3_6 : List Move := [(12644592,540444,16543752,12582976),(12644592,540444,4208892,4194368),(3161148,12644592,4208892,1048580),(3161148,12644592,2161776,4),(3161148,12644592,540444,0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual3_6 : checkBag (u3_6.filter (linked 65257536)) t3_6 u3_6 w3_6 18 108 50 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban3_6 : banned u3_6 51 65257536 :=
  direct (steps := m3_6) dual3_6 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step3_6 : safe u3_7 51 → safe u3_6 51 :=
  discard (by decide +kernel) ban3_6 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w3_7 : Bag := [
  (66904088,192),(67002380,288),(66699313,219),(66682931,261),(66314336,261),(66289763,219),(65257697,186),
  (65265888,33),(65241315,75),(65470663,206),(65405135,274),(63422913,150),(63947137,255),(63955328,75),
  (63930755,75),(63897991,199),(63701407,206),(63160801,111),(63111655,199),(63013363,206),(59761536,150),
  (60785411,150),(60752647,281),(60556063,131),(60293951,143),(59114447,281),(58950627,75),(58835953,88),
  (58844144,186),(58770425,186),(58778616,294),(52422400,330),(54511105,13),(54519296,150),(52397827,49),
  (54494723,268),(54396431,199),(52168479,150),(54003263,268),(53479039,69),(51120031,199),(50841537,294),
  (50849728,186),(50563043,206),(50530279,199),(50448369,206),(50358268,480),(41929729,317),(37686791,212),
  (41815055,69),(37490207,26),(41683999,186),(40897663,385),(39849215,26),(35639041,150),(35589895,69),
  (35131199,36),(34574211,105),(34475919,199),(34344863,95),(34049987,81),(34017223,281),(33673201,274),
  (33656819,75),(8363011,163),(16717831,411),(16521247,225),(16259135,69),(15734911,26),(12589567,454),
  (4169219,105),(4070927,199),(3153535,95),(2072323,225),(1580863,349),(991111,81),(925583,186),
  (499651,294),(237539,105),(204775,199),(106483,131),(33435662,123),(33501190,69),(33320988,225),
  (33353752,255),(33157168,33),(33058876,56),(33042494,199),(32632944,186),(31977664,186),(30404992,219),
  (29422072,186),(26211200,144),(25424864,294),(16660494,132),(16382000,192),(16267326,186),(15857776,69),
  (15759484,39),(14940384,294),(14694654,454),(13629824,117),(12843488,186),(12646904,294),(12597758,26),
  (8272910,268),(8158236,186),(8191000,294),(7994416,102),(7601248,117),(7371900,175),(7355518,131),
  (6814912,363),(6356216,186),(4144646,212),(3948062,26),(3800624,84),(3276400,175),(3210872,119),
  (3161726,174),(2047750,69),(1998604,281),(1900312,199),(1703728,221),(1605436,281),(1589054,25),
  (999302,105),(950156,25),(819100,68),(851864,60),(802718,106),(409550,108),(425932,327),
  (212966,45)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t3_7 : List ℕ := [8271876,6322296,2104446,1580574,1080888,270222]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m3_7 : List Move := [(6322296,270222,8271876,6291488),(6322296,270222,2104446,2097184),(1580574,6322296,2104446,524290),(1580574,6322296,1080888,2),(1580574,6322296,270222,0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual3_7 : checkBag (u3_7.filter (linked 65028216)) t3_7 u3_7 w3_7 80 480 50 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban3_7 : banned u3_7 51 65028216 :=
  direct (steps := m3_7) dual3_7 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step3_7 : safe u3_8 51 → safe u3_7 51 :=
  discard (by decide +kernel) ban3_7 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w3_8 : Bag := [
  ]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t3_8 : List ℕ := []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def r3_8 : Rows := [[66175008,31580256],[66125859,65241153],[66076728,31481976],[65142855,63373443],[65044593,62963952],[63160512,29876352],[63176847,59638023],[62980323,58851783],[59752704,59212161],[59244831,52167183],[58819041,50529219],[58737144,16786428],[34588416,18866688],[52396545,37733376],[51315459,35522055],[51380799,34080543],[50578368,34047873],[50594703,33949575],[50365425,33671136],[37684227,8259591],[37225503,3935247],[35652735,1052223],[33621987,135111],[33572856,36849],[8357889,16715778],[7342143,7870494],[4196607,2104446],[2067969,986883],[790287,1973766],[233409,73698],[29368572,14684286],[25289184,12644592],[17294208,9433344],[16835568,8417784],[16543752,8271876],[16519182,7870494],[15790128,7895064],[15740988,7870494],[14938176,4716672],[8647104,4323552],[8393214,4208892],[7469088,3734544],[6322296,2161776],[4135938,1973766],[3947532,1867272],[3161148,1580574],[2358336,1179168],[1080888,589584],[933636,270222],[540444,294792],[466818,147396]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def b3_8 : Rows := [[50594703,790287,233409,135111,16543752,16519182,15740988,14938176,12644592,8647104,4208892],[63176847,62963952,540444,147396,52167183,50529219,7342143,3935247,1052223,986883,36849,29368572,15790128]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m3_8 : List (List Move) := [[(50594703,14938176,8647104,33554703),(50594703,12644592,8647104,33816583),(790287,233409,135111,524292),(790287,16543752,16519182,1794),(790287,14938176,50594703,1807),(790287,14938176,135111,1799),(790287,14938176,16519182,1798),(790287,14938176,4208892,774),(790287,12644592,50594703,263687),(790287,12644592,16543752,263683),(790287,12644592,16519182,263682),(790287,12644592,8647104,263170),(790287,12644592,4208892,262146),(790287,8647104,50594703,1039),(790287,8647104,135111,1031),(790287,8647104,4208892,7),(135111,15740988,16519182,132992),(135111,12644592,8647104,132103),(135111,12644592,4208892,131079),(16543752,790287,16519182,14696448),(16543752,790287,8647104,2113536),(16543752,135111,790287,16269312),(16543752,135111,15740988,16252928),(16519182,12644592,16543752,1835010),(14938176,790287,50594703,14802944),(14938176,790287,135111,14737408),(14938176,790287,16519182,14729216),(14938176,790287,12644592,49152),(12644592,790287,50594703,12640288),(12644592,790287,135111,57376),(12644592,790287,16543752,24608),(12644592,790287,16519182,16416),(790287,233409,14938176,4),(790287,14938176,12644592,6),(233409,16543752,790287,67329),(233409,16543752,135111,1792),(16543752,790287,233409,2097152),(16543752,790287,14938176,0)],[(62963952,540444,63176847,62947328),(62963952,540444,29368572,29392896),(62963952,147396,29368572,29392912),(62963952,3935247,7342143,16826592),(62963952,3935247,36849,16810208),(62963952,1052223,36849,29393024),(62963952,986883,36849,29360240),(540444,62963952,63176847,7684),(540444,62963952,29368572,3588),(52167183,7342143,3935247,17039360),(52167183,15790128,540444,33554951),(50529219,540444,147396,50462785),(50529219,3935247,52167183,16842944),(7342143,52167183,3935247,2080),(7342143,986883,1052223,4194360),(3935247,62963952,7342143,1837062),(3935247,62963952,36849,1837060),(3935247,50529219,52167183,1574920),(3935247,15790128,7342143,262151),(1052223,62963952,540444,3590),(1052223,62963952,36849,3588),(1052223,15790128,7342143,519),(986883,62963952,36849,921088),(986883,7342143,1052223,459264),(986883,29368572,62963952,986624),(986883,15790128,7342143,393987),(986883,15790128,1052223,393731),(986883,15790128,36849,393729),(29368572,986883,62963952,29360248),(15790128,52167183,540444,4255744),(15790128,52167183,7342143,61440),(15790128,3935247,52167183,8445952),(15790128,3935247,7342143,57344),(15790128,1052223,7342143,4251648),(15790128,986883,7342143,6316080),(15790128,986883,1052223,4218928),(15790128,986883,36849,4202544),(62963952,1052223,540444,29392896),(52167183,15790128,7342143,33554439),(50529219,15790128,52167183,33685635),(3935247,62963952,15790128,1050628),(3935247,15790128,52167183,7),(1052223,15790128,3935247,7),(986883,15790128,3935247,393217),(29368572,986883,15790128,120),(15790128,63176847,52167183,1110016),(15790128,63176847,986883,61440),(15790128,50529219,52167183,1077264),(15790128,1052223,3935247,57344),(15790128,986883,3935247,8240),(62963952,3935247,15790128,16810112),(986883,62963952,29368572,917504),(986883,29368572,15790128,983040),(15790128,986883,62963952,48),(62963952,3935247,986883,32896),(62963952,986883,29368572,112),(540444,986883,62963952,24),(147396,15790128,986883,132992),(52167183,147396,15790128,51380225),(50529219,540444,986883,16908352),(50529219,15790128,986883,131200),(7342143,50529219,15790128,7340056),(3935247,62963952,986883,1048580),(3935247,147396,15790128,3145729),(3935247,50529219,15790128,1048584),(1052223,62963952,3935247,4),(1052223,50529219,15790128,1048600),(986883,15790128,62963952,393216),(15790128,50529219,986883,1048592),(62963952,50529219,1052223,16400),(62963952,1052223,3935247,32768),(147396,3935247,50529219,8576),(50529219,62963952,1052223,131074),(50529219,540444,62963952,16908288),(50529219,3935247,7342143,65728),(50529219,3935247,15790128,65664),(50529219,1052223,62963952,16973824),(50529219,1052223,3935247,196608),(15790128,50529219,1052223,16),(147396,15790128,50529219,131072),(52167183,147396,15790128,33554433),(50529219,62963952,15790128,131072),(50529219,540444,15790128,131072),(50529219,3935247,15790128,65536),(3935247,147396,50529219,1),(15790128,63176847,147396,12288),(15790128,3935247,147396,8192),(62963952,147396,50529219,16777232),(62963952,147396,15790128,16),(62963952,15790128,63176847,33554432),(540444,147396,50529219,16),(147396,3935247,540444,8448),(147396,3935247,52167183,8192),(3935247,62963952,147396,1048576),(3935247,62963952,15790128,0)]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def s3_8 : Search := .cut 10 [.cut 27 [.cut 16 [.cut 9 [.cut 17 [.cut 32 [.cut 31 [.cut 21 [.cut 17 [.cut 23 [.cut 27 [.cut 26 [.cut 28 [.cut 6 [.cut 11 [.cut 12 [.cut 20 [.cut 23 [.cut 22 [.cut 5 [.cut 25 [.cut 0 [.cut 3 [.cut 1 [.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 10 [.cut 21 [.cut 10 [.cut 6 [.stop 0]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],.cut 41 []],.cut 15 [.cut 4 [.cut 0 [.cut 1 [.cut 26 [.cut 30 [.cut 30 [.cut 20 []]]]]]],.cut 13 [.cut 4 [.cut 0 [.cut 1 [.cut 25 [.cut 29 [.cut 29 [.cut 19 []]]]]]],.cut 25 [.cut 4 [.cut 0 [.cut 1 [.cut 24 [.cut 28 [.cut 28 [.cut 19 []]]]]]],.cut 39 [.cut 4 [.cut 0 [.cut 1 [.cut 24 [.cut 28 [.cut 28 [.cut 19 []]]]]]]]]]],.cut 16 [.cut 20 [.cut 26 [.cut 15 [.cut 26 [.cut 33 [.cut 32 [.cut 5 [.cut 41 [.cut 40 [.cut 35 [.cut 23 [.cut 28 [.cut 28 [.cut 20 [.cut 16 [.cut 16 [.cut 20 [.cut 22 [.cut 22 [.cut 22 [.cut 12 [.cut 5 [.cut 7 [.cut 22 [.cut 0 [.cut 3 [.cut 1 [.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 9 [.cut 4 [.cut 5 [.stop 1]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],.cut 9 [.cut 19 [.cut 25 [.cut 6 [.cut 13 [.cut 24 [.cut 31 [.cut 30 [.cut 5 [.cut 39 [.cut 38 [.cut 33 [.cut 21 [.cut 26 [.cut 26 [.cut 18 [.cut 14 [.cut 14 [.cut 18 [.cut 20 [.cut 20 [.cut 20 [.stop 0]]]]]]]]]]]]]]]]]]]]],.cut 17 [.cut 18 [.cut 24 [.cut 6 [.cut 11 [.cut 12 [.cut 22 [.cut 29 [.cut 28 [.cut 5 [.cut 37 [.cut 36 [.cut 31 [.cut 19 [.cut 24 [.cut 24 [.cut 16 [.cut 13 [.cut 17 [.cut 19 [.cut 19 [.cut 19 [.stop 0]]]]]]]]]]]]]]]]]]]]],.cut 24 [.cut 32 [.cut 31 [.cut 18 [.cut 20 [.cut 17 [.cut 21 [.cut 21 [.cut 25 [.cut 24 [.cut 26 [.cut 6 [.cut 11 [.cut 12 [.cut 18 [.cut 21 [.cut 20 [.cut 5 [.cut 23 [.cut 27 [.cut 26 [.cut 22 [.cut 0 [.cut 3 [.cut 1 [.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 9 [.cut 4 [.cut 5 [.stop 1]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],.cut 32 [.cut 18 [.cut 20 [.cut 17 [.cut 21 [.cut 21 [.cut 25 [.cut 24 [.cut 24 [.cut 26 [.cut 6 [.cut 11 [.cut 12 [.cut 18 [.cut 21 [.cut 20 [.cut 5 [.cut 23 [.cut 27 [.cut 26 [.cut 22 [.cut 0 [.cut 3 [.cut 1 [.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 9 [.cut 4 [.cut 5 [.stop 1]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],.cut 31 [.cut 18 [.cut 20 [.cut 17 [.cut 21 [.cut 21 [.cut 25 [.cut 24 [.cut 26 [.cut 6 [.cut 11 [.cut 12 [.cut 18 [.cut 21 [.cut 20 [.stop 0]]]]]]]]]]]]]],.cut 18 [.cut 20 [.cut 17 [.cut 22 [.cut 26 [.cut 25 [.cut 27 [.cut 6 [.cut 11 [.cut 12 [.cut 19 [.cut 22 [.cut 21 [.cut 5 [.cut 24 [.cut 0 [.cut 3 [.cut 1 [.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 9 [.cut 20 [.cut 9 [.cut 18 [.cut 14 [.cut 4 [.cut 5 [.stop 1]]]]]]]]]]]]]]]]]]]]]]]]]]]],.cut 20 [.cut 22 [.cut 22 [.cut 26 [.cut 25 [.cut 27 [.cut 6 [.cut 11 [.cut 12 [.cut 19 [.cut 22 [.cut 21 [.stop 0]]]]]]]]]]],.cut 17 [.cut 21 [.cut 21 [.cut 25 [.cut 24 [.cut 26 [.cut 6 [.cut 11 [.cut 12 [.cut 18 [.cut 21 [.cut 20 [.stop 0]]]]]]]]]]],.cut 21 [.cut 21 [.cut 25 [.cut 24 [.cut 26 [.cut 6 [.cut 11 [.cut 12 [.cut 18 [.cut 21 [.cut 20 [.cut 5 [.cut 23 [.cut 27 [.cut 26 [.cut 22 [.cut 0 [.cut 3 [.cut 1 [.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 9 [.cut 4 [.cut 5 [.stop 1]]]]]]]]]]]]]]]]]]]]]]]]],.cut 21 [.cut 25 [.cut 24 [.cut 6 [.cut 11 [.cut 12 [.cut 18 [.cut 21 [.cut 20 [.cut 5 [.cut 24 [.cut 28 [.cut 27 [.cut 23 [.cut 0 [.cut 3 [.cut 1 [.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 9 [.cut 4 [.cut 5 [.cut 4 [.cut 7 [.cut 8 [.cut 8 [.cut 8 [.cut 10 [.cut 0 [.cut 0 [.cut 5 [.stop 0]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]],.cut 25 [.cut 27 [.cut 6 [.cut 11 [.cut 12 [.cut 18 [.cut 22 [.cut 21 [.cut 5 [.cut 24 [.cut 28 [.cut 27 [.cut 23 [.cut 19 [.cut 0 [.cut 3 [.cut 1 [.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 9 [.cut 4 [.cut 5 [.stop 1]]]]]]]]]]]]]]]]]]]]]]],.cut 24 [.cut 26 [.cut 6 [.cut 11 [.cut 12 [.cut 18 [.cut 21 [.cut 20 [.cut 5 [.cut 23 [.cut 27 [.cut 26 [.cut 22 [.cut 0 [.cut 3 [.cut 1 [.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 9 [.cut 4 [.cut 5 [.stop 1]]]]]]]]]]]]]]]]]]]]]],.cut 26 [.cut 6 [.cut 11 [.cut 12 [.cut 18 [.cut 21 [.cut 20 [.cut 5 [.cut 23 [.cut 27 [.cut 26 [.cut 22 [.cut 0 [.cut 3 [.cut 1 [.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 9 [.cut 4 [.cut 5 [.stop 1]]]]]]]]]]]]]]]]]]]]],.cut 6 [.cut 11 [.cut 12 [.cut 18 [.cut 21 [.cut 20 [.stop 0]]]]],.cut 11 [.cut 12 [.cut 18 [.cut 21 [.cut 20 [.stop 0]]]],.cut 12 [.cut 27 [.cut 31 [.cut 30 [.cut 26 [.cut 0 [.cut 3 [.cut 16 [.cut 19 [.cut 18 [.stop 0]]]]]]]]],.cut 18 [.cut 26 [.cut 30 [.cut 29 [.cut 25 [.cut 0 [.cut 3 [.cut 1 [.cut 1 [.cut 2 [.cut 2 [.cut 1 [.cut 2 [.cut 9 [.cut 4 [.cut 5 [.stop 1]]]]]]]]]]]]]]],.cut 21 [.cut 25 [.cut 29 [.cut 28 [.cut 24 [.cut 0 [.cut 3 [.cut 1 [.cut 1 [.cut 2 [.cut 2 [.cut 1 [.cut 2 [.cut 9 [.cut 4 [.cut 5 [.stop 1]]]]]]]]]]]]]]],.cut 20 [.cut 5 [.cut 23 [.cut 27 [.cut 26 [.cut 22 [.cut 0 [.cut 3 [.cut 1 [.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 9 [.cut 4 [.cut 5 [.stop 1]]]]]]]]]]]]]]],.stop 0]]]]]]]]]]]]]]]]]]]]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual3_8 : checkBag (u3_8.filter (linked 66863112)) t3_8 r3_8.flatten w3_8 1 0 50 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma kill3_8 : rejects b3_8 m3_8 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma done3_8 : explore b3_8 55 s3_8 r3_8 (66863112 :: t3_8) (50-t3_8.length) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban3_8 : banned u3_8 51 66863112 :=
  branching dual3_8 (by decide +kernel) kill3_8 done3_8
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step3_8 : safe u3_9 51 → safe u3_8 51 :=
  discard (by decide +kernel) ban3_8 (by decide +kernel)
private lemma safe3 : safe u3_0 51 := by
  apply step3_0
  apply step3_1
  apply step3_2
  apply step3_3
  apply step3_4
  apply step3_5
  apply step3_6
  apply step3_7
  apply step3_8
  exact @end3_9

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w5_0 : Bag := [
  (54322712,1),(54117937,1),(54101555,1),(51930940,1),(54027836,2),(53593713,2),(53601904,14),
  (53732960,10),(53577331,22),(53708387,1),(53675623,2),(53528185,1),(53536376,8),(53503612,16),
  (37539353,25),(36949601,1),(41143393,1),(40357057,13),(40078563,3),(40340675,9),(40307911,12),
  (40242383,13),(39898361,2),(34394009,26),(16357427,26),(6790339,2),(6692047,2),(15079631,1),
  (6397171,1),(14784755,2),(48335091,21),(13605251,3),(13572487,1),(12982735,1),(13375903,8),
  (3776051,2),(3251827,24),(31666406,25),(31928518,1),(30208408,1),(26800952,2),(26866480,3),
  (26768188,2),(26751806,4),(25375718,26),(13580678,22),(13515150,4),(13531532,1),(13400476,6),
  (13433240,19),(13384094,15),(6503654,24),(6765766,1),(6716620,1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t5_0 : List ℕ := [35898432,4458639,17834556,8974608]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def r5_0 : Rows := [[51446307,36766755,34670115],[51429936,36750384,34653744],[37504008,35407368],[34359048,34129680,34113297,33834888,560913],[7899153,7407651,7374897,15798306,7411746],[6490179,4393155,2296899],[6326385,4229361],[3214371,3181617,1117731,1084977,3218466,1121826],[31596612,29499588,14880834,14823492,12783810,12726468],[25305540,16917444,8589762,8532420,8458722],[12857484,9187596,8663436],[9376002,8851842],[6436932,4339908,2243652]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def b5_0 : Rows := [[4229361,9187596,59523336,4458639,9376002,8974608],[51429936,31596612,59523336,51446307],[51429936,2243652,59523336,51446307,35898432,17834556],[59523336,31596612,17834556,8663436],[6490179,9376002,51446307,1117731],[35898432,33834888,7899153,17834556]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m5_0 : List (List Move) := [[(4229361,9187596,59523336,97),(4229361,9187596,4458639,33),(4229361,9187596,9376002,32),(4229361,9187596,8974608,0)],[(51429936,31596612,59523336,16),(51429936,31596612,51446307,0)],[(51429936,2243652,59523336,50331664),(51429936,2243652,51446307,50331648),(51429936,2243652,35898432,33554432),(51429936,2243652,17834556,0)],[(59523336,31596612,17834556,524288),(59523336,31596612,8663436,0)],[(6490179,9376002,51446307,64),(6490179,9376002,1117731,0)],[(35898432,33834888,7899153,2097152),(35898432,33834888,17834556,0)]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def s5_0 : Search := .cut 11 [.cut 6 [.cut 4 [.cut 2 [.cut 2 [.stop 5]]],.cut 2 [.cut 1 [.cut 7 [.cut 7 [.cut 5 [.cut 3 [.cut 2 [.cut 2 [.cut 0 [.stop 2]]]],.cut 3 [.cut 0 [.stop 2]]]],.stop 0,.cut 6 [.cut 3 [.cut 2 [.cut 0 [.cut 2 [.stop 1,.cut 2 [.stop 2]],.cut 1 [.cut 2 [.cut 1 [.stop 3]]]]],.cut 0 [.cut 2 [.cut 1 [.cut 1 []],.cut 0 [.cut 2 [.cut 0 [.cut 0 [.stop 1]],.stop 2],.cut 2 [.cut 0 [.cut 0 [.stop 1]],.stop 2]]]]]]],.cut 7 [.cut 7 [.cut 5 [.cut 2 [],.cut 3 [.cut 3 []]]],.stop 0,.cut 6 [.cut 3 [.cut 2 [],.cut 3 []]]],.cut 1 [.cut 6 [.cut 6 [.cut 4 [.cut 2 [.cut 2 []],.cut 2 [.cut 2 []]]],.stop 0,.cut 5 [.cut 2 [.cut 1 [.cut 0 [.cut 1 [.stop 3,.cut 1 [.cut 0 [.stop 4]]],.cut 0 [.cut 1 [.cut 0 [.stop 3]]]]],.cut 2 []]]],.cut 6 [.cut 5 [.cut 4 [.cut 2 [.cut 2 []]]],.stop 0,.cut 5 [.cut 2 [.cut 1 [.cut 0 [.cut 1 [.stop 3,.cut 1 [.cut 0 [.stop 4]]],.cut 0 [.cut 1 [.cut 0 [.stop 3]]]]],.cut 2 []]]]]],.cut 2 [.cut 1 [.cut 6 [.cut 5 [.cut 4 [.cut 2 [.cut 0 [.cut 2 [.stop 2]]]]],.stop 0,.cut 5 [.cut 2 [.cut 0 [.cut 2 [.stop 1,.cut 2 [.stop 2]],.cut 1 [.cut 2 [.cut 1 [.stop 3]]]],.cut 0 [.cut 1 [.cut 0 [.cut 0 []],.cut 2 [.cut 1 [.stop 1],.stop 2]]]]]],.cut 6 [.cut 5 [.cut 4 [.cut 1 []]],.stop 0,.cut 5 [.cut 2 [.cut 1 [],.cut 2 []]]],.cut 6 [.cut 5 [.cut 4 [.cut 2 [.cut 2 []]]],.stop 0,.cut 5 [.cut 2 [.cut 0 [.cut 2 [.stop 3,.cut 2 [.cut 1 [.stop 4]]],.cut 1 [.cut 2 [.cut 1 [.stop 3]]]],.cut 2 []]]]]]]],.cut 9 [.cut 6 [.cut 4 [.cut 2 [.cut 2 [.stop 5]]]]]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual5_0 : checkBag (u5_0.filter (linked 59523336)) t5_0 r5_0.flatten w5_0 1 26 17 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma kill5_0 : rejects b5_0 m5_0 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma done5_0 : explore b5_0 55 s5_0 r5_0 (59523336 :: t5_0) (17-t5_0.length) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban5_0 : banned u5_0 18 59523336 :=
  branching dual5_0 (by decide +kernel) kill5_0 done5_0
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step5_0 : safe u5_1 18 → safe u5_0 18 :=
  discard (by decide +kernel) ban5_0 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w5_1 : Bag := [
  (52324108,2),(54421004,4),(53732960,26),(53577331,1),(53708387,25),(53528185,22),(51169177,1),
  (50751436,5),(37539353,16),(41733145,8),(37277241,3),(41536561,1),(41520179,1),(40946809,2),
  (40340675,2),(40242383,26),(39898361,2),(35442457,5),(35180345,2),(34394009,19),(7969843,2),
  (16357427,13),(15833203,9),(15964259,3),(6790339,21),(15177923,1),(6397171,2),(14784755,12),
  (13081027,1),(13605251,1),(12818915,2),(12786151,1),(12687859,11),(3251827,21),(3382883,4),
  (1679155,1),(31666406,1),(31862990,2),(31928518,21),(32714854,2),(29831622,3),(30290318,1),
  (30159262,20),(26162054,8),(27161356,1),(27210502,18),(25965470,2),(25637830,14),(25375718,10),
  (13433240,26),(13384094,4),(12794342,1),(6765766,3),(6700238,23)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t5_1 : List ℕ := [33834888,7899153,18752004,8458722]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def r5_1 : Rows := [[51495456,35898432,35767392,34719264,17949216],[51479073,51446307,35751009,35718243,34702881,34670115],[35783751,6424647,4589703,4458639,2231367],[35701872,35669112],[35178000,35161617,35145240],[6391905,6359139,6363234],[4688001,4655235],[1150497,1117731,1121826],[31596612,14823492,14815302],[25567620,8794500,8786310],[12873864,8974608,8941848,8679816,4487304],[8925468,8917278],[6436932,6428742,4601988,4593798,2243652,2235462]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def b5_1 : Rows := [[51446307,18752004,59261208,8974608],[25567620,1121826,59261208,31596612,18752004,8458722],[8794500,1121826,31596612,18752004,8925468],[35145240,4688001,59261208,35669112,33834888,7899153],[35178000,4688001,59261208,35767392,33834888]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m5_1 : List (List Move) := [[(51446307,18752004,59261208,32),(51446307,18752004,8974608,0)],[(25567620,1121826,59261208,25427968),(25567620,1121826,31596612,25165824),(25567620,1121826,18752004,16777216),(25567620,1121826,8458722,0)],[(8794500,1121826,31596612,8388736),(8794500,1121826,18752004,128),(8794500,1121826,8925468,0)],[(35145240,4688001,59261208,536),(35145240,4688001,35669112,24),(35145240,4688001,33834888,8),(35145240,4688001,7899153,0)],[(35178000,4688001,59261208,528),(35178000,4688001,35767392,16),(35178000,4688001,33834888,0)]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def s5_1 : Search := .cut 6 [.cut 3 [.cut 0 [],.cut 9 [.cut 8 [.cut 3 [.cut 0 [.stop 4],.cut 0 [.cut 0 [.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 1 [.stop 1],.cut 0 []]]]]]],.stop 3]],.cut 3 [.cut 0 [.stop 4],.cut 4 [.cut 1 [.cut 2 [.cut 2 [.cut 0 [.cut 3 [.cut 1 [.stop 1],.cut 1 [.stop 1]]]]],.cut 2 [.cut 1 [.cut 4 [.cut 2 [.cut 1 [.stop 1]]]]]]],.stop 3]]],.cut 2 [.cut 9 [.cut 8 [.cut 7 [.cut 6 [.cut 2 [.cut 0 [.cut 2 [.cut 2 [.cut 0 [.stop 0],.stop 1],.cut 3 [.cut 2 [.cut 0 [.stop 0],.stop 1]]]],.cut 2 [.cut 3 [.cut 1 [.stop 0],.stop 1],.cut 3 [.stop 1],.cut 2 [.cut 0 [.cut 0 [.stop 0,.cut 0 [.stop 1]],.cut 1 [.cut 0 [.stop 0],.stop 1]],.cut 2 [.cut 0 [.cut 0 [.stop 0]],.cut 1 [.cut 0 [],.stop 0],.stop 1],.cut 3 [.cut 2 [.cut 0 [.cut 0 [.stop 0]],.cut 1 [.cut 0 [],.stop 0],.stop 1]]]]],.cut 6 [.cut 4 [.cut 2 [.cut 0 [.cut 1 [.cut 1 [.cut 0 [.stop 0],.cut 0 [.stop 0]]],.cut 1 [.cut 1 [.cut 0 [.stop 0]]]]],.cut 4 [.cut 3 [.cut 0 [.cut 0 [.stop 0]]],.cut 3 [.cut 1 [.stop 0],.cut 1 [.cut 0 [],.stop 0]]]]]],.cut 6 [.cut 2 [.cut 0 [.cut 2 [.cut 2 [.cut 0 [.stop 0],.stop 2],.cut 3 []]],.cut 5 [.cut 3 [.cut 0 [.cut 1 [.cut 0 [.stop 0,.cut 0 [.stop 2]]],.cut 1 [.cut 1 [.cut 0 [.stop 0],.stop 2]]],.cut 2 [.cut 2 [.cut 1 [.stop 0],.stop 2],.cut 1 [],.cut 2 [.cut 0 [.cut 0 [.stop 0]],.cut 1 [.cut 0 [],.stop 0],.stop 2]]],.cut 3 [.cut 0 [.cut 1 [.cut 1 [.cut 0 [.stop 0],.cut 0 [.stop 0]]],.cut 1 [.cut 1 [.cut 0 [.stop 0]]]],.cut 3 [.cut 2 [.cut 0 [.cut 0 [.stop 0]]],.cut 2 [.cut 1 [.stop 0],.cut 1 [.cut 0 [],.stop 0]]]]]],.cut 6 [.cut 4 [.cut 2 [.cut 0 [.cut 1 [.cut 1 [.cut 0 [.stop 0],.cut 0 [.stop 0]]],.cut 1 [.cut 1 [.cut 0 [.stop 0]]]]],.cut 4 [.cut 3 [.cut 0 [.cut 0 [.stop 0]]],.cut 3 [.cut 1 [.stop 0],.cut 1 [.cut 0 [],.stop 0]]]]]]]]]]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual5_1 : checkBag (u5_1.filter (linked 59261208)) t5_1 r5_1.flatten w5_1 1 26 17 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma kill5_1 : rejects b5_1 m5_1 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma done5_1 : explore b5_1 55 s5_1 r5_1 (59261208 :: t5_1) (17-t5_1.length) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban5_1 : banned u5_1 18 59261208 :=
  branching dual5_1 (by decide +kernel) kill5_1 done5_1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step5_1 : safe u5_2 18 → safe u5_1 18 :=
  discard (by decide +kernel) ban5_1 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w5_2 : Bag := [
  (63332812,3),(63857036,1),(53708387,1),(53675623,3),(50751436,4),(41520179,2),(40094945,4),
  (40045799,1),(40242383,2),(39898361,4),(7969843,2),(7576675,1),(6495463,2),(13605251,4),
  (13506959,2),(12818915,1),(12786151,1),(1679155,4),(32714854,4),(29766094,1),(30208408,1),
  (29569510,1),(27144974,2),(27161356,2),(26751806,4),(12990926,1),(13007308,1),(13515150,1),
  (13433240,3),(12794342,1),(7552102,2),(6700238,1),(6716620,1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t5_2 : List ℕ := []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def r5_2 : Rows := [[63193224,58999176],[51446307,34670115],[50611080,33834888,17179524,16917444],[35898432,35767392],[35701872,35669112,6326385,4229361],[7899153,7374897,3705873,3181617],[6490179,6359139,2296899,2165859],[4688001,4655235,9376002,8851842],[4589703,4458639],[1609233,1117731,560913,1121826],[31596612,15798306,14823492,14749794],[18358812,17834556,8925468,8917278],[18752004,18620940,17703684,17572620],[12988548,12857484,8794500,8663436],[12783810,12652770,8589762,8458722],[8974608,8941848],[6436932,2243652]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def b5_2 : Rows := [[51446307,8458722,7899153,2243652],[8974608,8458722,4458639,18752004],[63193224,51954192,35898432,35701872],[51446307,18752004,51954192,35669112],[63193224,51954192,35669112,17703684],[2296899,17834556,51446307,35898432,9376002,2243652],[51446307,6490179,9376002,8589762],[17834556,8458722,35898432,6326385],[7899153,8974608,51954192,33834888],[58999176,35898432,51954192,4229361],[58999176,35767392,51954192,4688001,31596612]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m5_2 : List (List Move) := [[(51446307,8458722,7899153,1048576),(51446307,8458722,2243652,0)],[(8974608,8458722,4458639,16384),(8974608,8458722,18752004,0)],[(63193224,51954192,35898432,4194304),(63193224,51954192,35701872,0)],[(51446307,18752004,51954192,1),(51446307,18752004,35669112,0)],[(63193224,51954192,35669112,128),(63193224,51954192,17703684,0)],[(2296899,17834556,51446307,67585),(2296899,17834556,35898432,65537),(2296899,17834556,9376002,65536),(2296899,17834556,2243652,0)],[(51446307,6490179,9376002,16777216),(51446307,6490179,8589762,0)],[(17834556,8458722,35898432,8),(17834556,8458722,6326385,0)],[(7899153,8974608,51954192,1),(7899153,8974608,33834888,0)],[(58999176,35898432,51954192,256),(58999176,35898432,4229361,0)],[(58999176,35767392,51954192,262400),(58999176,35767392,4688001,262144),(58999176,35767392,31596612,0)]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def s5_2 : Search := .cut 3 [.cut 0 [.cut 0 [.cut 12 [.cut 12 [.cut 7 [],.cut 5 [.cut 4 [],.cut 4 [.cut 3 [.cut 4 [.cut 7 [.cut 6 [.cut 1 [.stop 2,.cut 3 [.cut 3 [.stop 1],.cut 3 [.stop 1]]],.cut 1 [.stop 2,.cut 3 [.cut 3 [.stop 1]]]]]],.cut 1 [.stop 2,.cut 4 [.cut 4 [.stop 3,.stop 4],.cut 5 [.cut 4 [.stop 3,.stop 4],.cut 4 [.stop 3]]]]],.cut 8 [.cut 7 [.cut 6 [.cut 5 [.cut 3 [.stop 5,.cut 1 [.stop 2]],.cut 1 [.stop 2]]],.cut 6 [.cut 0 [.cut 5 [.cut 4 [.cut 2 [.stop 5,.cut 0 [.stop 2]]],.cut 0 [.stop 2]]]]],.cut 7 [.cut 6 [.cut 0 [.cut 0 [.stop 2,.cut 3 [.cut 1 [.cut 2 [.stop 6,.stop 7],.stop 5]],.cut 1 [.cut 3 [.stop 6],.stop 5]],.cut 3 [.cut 1 [.stop 8,.cut 2 [.cut 0 [.cut 1 [.cut 0 [.stop 6,.stop 5]]]]],.cut 2 [.cut 2 [.cut 2 [.stop 6,.cut 0 [.stop 2,.stop 7]]],.cut 0 [.stop 2]]]]]]],.cut 8 [.cut 8 [.cut 5 [.cut 3 [.cut 2 [.cut 2 [.cut 0 [.cut 0 [.stop 2,.cut 0 [.cut 0 [.stop 3]]]]],.cut 1 []],.cut 2 [.cut 2 [.cut 0 [.cut 0 [.stop 2,.cut 0 [.cut 0 [.stop 3]]]]]]]],.cut 6 [.cut 6 [.stop 1],.cut 1 [.stop 2,.stop 7]]],.cut 8 [.cut 5 [.cut 3 [.cut 2 [.cut 2 [.cut 0 [.cut 0 [.stop 2,.cut 0 [.cut 0 [.stop 3]]]]],.cut 1 []],.cut 2 [.cut 2 [.cut 0 [.cut 0 [.stop 2,.cut 0 [.cut 0 [.stop 3]]]]]]]],.cut 6 [.cut 6 [.stop 1],.cut 1 [.stop 2,.stop 7]]]]]]],.cut 8 [.cut 5 [.cut 4 []]]],.cut 6 [.cut 12 [.cut 6 []]]],.cut 1 [.cut 0 [.cut 8 [.cut 3 [.cut 3 [.cut 2 [.cut 6 [.cut 0 [.cut 0 [.cut 4 [.stop 1,.cut 2 []],.cut 0 []],.stop 3]],.cut 2 [.cut 1 [.cut 0 [.cut 3 [.cut 0 [],.cut 3 [.stop 1,.cut 1 []]],.stop 3]]]]],.cut 3 [.cut 6 [.cut 7 [.cut 7 [.cut 3 [.cut 5 [.cut 3 [.cut 1 []],.stop 1],.cut 2 [.cut 2 [],.cut 2 []]]]],.cut 7 [.cut 6 [.cut 6 [.cut 4 [.cut 2 [.cut 2 [.cut 1 []],.cut 1 [.cut 1 []]]]],.stop 1]]]]],.cut 7 [.cut 9 [.cut 9 [.cut 6 [.cut 6 [.cut 3 [.cut 5 [.cut 3 [.cut 2 [.cut 0 [.cut 0 [.stop 8,.cut 0 []]],.cut 0 [.cut 1 [.cut 0 [.stop 8]]]]]]],.cut 6 [.cut 3 [.cut 3 [.cut 0 [.cut 0 [.stop 8,.cut 1 []],.cut 1 [.stop 6,.cut 1 [.cut 0 [.stop 8]]],.stop 9]]],.cut 0 [.cut 0 [.stop 8,.cut 3 []],.stop 7]]]],.cut 5 [.cut 1 [.stop 8,.cut 0 [.stop 9]],.cut 2 [.cut 3 [.cut 5 [.cut 2 [.stop 6],.cut 0 [.cut 0 [.stop 0],.stop 7]]],.cut 0 [.cut 0 [.stop 8]]]]]]]],.cut 5 [.cut 11 [.cut 5 [.cut 2 [.cut 3 [.cut 5 [.cut 2 [],.cut 6 [.cut 5 [.cut 2 [.cut 3 [.cut 2 [.cut 1 [.stop 8,.cut 0 [.stop 9]]]]],.cut 1 [.stop 8,.cut 0 []]]]]],.cut 1 [.cut 5 [.cut 1 [.cut 4 [.cut 1 [.cut 0 [.cut 1 [.cut 1 [.stop 1,.cut 0 []],.cut 0 [.cut 0 [.stop 8]]],.cut 0 [.cut 0 [.cut 0 [.stop 1]],.cut 0 [.cut 0 [.stop 1]]]]]]],.cut 6 [.stop 8]]]]]]]]]],.cut 3 [.cut 0 [.cut 0 [.cut 1 [.cut 5 [.cut 10 [.cut 7 [.cut 7 [.stop 0],.cut 5 [.cut 5 [.stop 3]]]],.cut 10 [.cut 1 [.cut 2 [.cut 3 [.cut 6 [.cut 5 [.cut 1 [.cut 2 []],.stop 0]],.cut 6 [.cut 4 [.cut 1 [],.cut 1 []]]]],.cut 7 [.cut 1 [.cut 1 [.cut 4 [.cut 2 [.cut 2 []],.cut 2 [.cut 2 []]]]],.stop 0]]]],.cut 4 [.cut 9 [.cut 9 [.cut 4 [],.cut 3 [.cut 2 [.cut 1 [.cut 1 [.cut 4 [.cut 3 [.cut 0 [.cut 1 [.stop 3,.cut 0 []]],.cut 0 [.cut 0 [.cut 0 [.stop 3]]]]]],.cut 5 [.cut 1 [.cut 0 [.cut 1 [.stop 3,.cut 0 []],.cut 2 [.cut 1 [.stop 3,.cut 0 []],.cut 0 [.cut 0 [.stop 3]]],.cut 2 [.cut 0 [.cut 0 [.stop 3,.stop 4],.cut 0 [.stop 3,.stop 4],.cut 0 [.stop 3,.stop 4]],.cut 0 [.cut 0 [.stop 3,.stop 4]]]]],.cut 0 [.cut 2 [.stop 3,.cut 1 []],.cut 3 [.cut 2 [.stop 3,.cut 1 []],.cut 1 [.cut 1 [.stop 3]]]]]]],.cut 4 [.cut 4 [.stop 3,.stop 4],.cut 5 [.cut 4 [.stop 3,.stop 4],.cut 0 [.cut 3 [.stop 3]]]]]],.cut 5 [.cut 3 [.cut 2 [.cut 1 [.cut 1 [.cut 2 [.cut 0 [.cut 1 [.cut 0 [.stop 3]]]]],.cut 3 [.cut 4 [.cut 2 [.stop 3,.stop 4]],.cut 0 [.cut 1 [.stop 3]]]]]]]]]],.cut 1 [.cut 4 [.cut 10 [.cut 4 []]]]],.cut 1 [.cut 0 [.cut 0 [.cut 6 [.stop 3,.cut 5 []],.cut 3 []],.cut 0 [.cut 3 [.cut 9 [.cut 3 [.cut 0 [.cut 1 [.cut 3 [.cut 0 [],.cut 1 [.cut 1 [.cut 0 [.cut 0 [.cut 0 [.stop 1]]]]]]],.cut 4 [.cut 4 [.cut 3 [.cut 3 [.stop 8,.cut 2 [.cut 1 [.cut 0 [.stop 10]]]],.cut 2 []]],.cut 2 [.cut 2 [.cut 3 [.stop 8]]]]]]]]]]]]]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual5_2 : checkBag (u5_2.filter (linked 51954192)) t5_2 r5_2.flatten w5_2 1 4 17 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma kill5_2 : rejects b5_2 m5_2 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma done5_2 : explore b5_2 55 s5_2 r5_2 (51954192 :: t5_2) (17-t5_2.length) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban5_2 : banned u5_2 18 51954192 :=
  branching dual5_2 (by decide +kernel) kill5_2 done5_2
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step5_2 : safe u5_3 18 → safe u5_2 18 :=
  discard (by decide +kernel) ban5_2 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w5_3 : Bag := [
  (54421004,3),(53724769,4),(53708387,3),(53675623,3),(37539353,3),(37277241,3),(41471033,1),
  (36753017,1),(40946809,1),(40094945,2),(40242383,4),(39898361,4),(34394009,6),(16357427,5),
  (14915811,3),(6692047,1),(14784755,2),(13081027,1),(13605251,5),(13506959,1),(12818915,1),
  (12786151,1),(3382883,4),(3350119,2),(31862990,5),(31879372,1),(26096526,3),(26162054,1),
  (27144974,3),(26751806,6),(25572302,2),(25375718,4),(15939686,1),(13433240,6),(6700238,5),
  (6716620,1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t5_3 : List ℕ := []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def r5_3 : Rows := [[51446307,35849283,34670115],[37504008,35407368,35161617,35145240,1609233],[36750384,36717624,7899153,3181617],[35898432,35767392],[35701872,35669112,4229361],[34359048,34113297,33834888,560913],[4688001,4655235,4393155,12783810],[4589703,4458639],[3214371,2296899,1117731,3218466,1121826],[31596612,29499588,12857484,12726468],[25567620,17179524,9376002],[18752004,18620940,17572620,9187596],[18358812,17834556,8925468,8917278],[25305540,16917444,8458722],[15798306,14749794,7411746,6363234],[8974608,8941848],[4470924,2243652]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def b5_3 : Rows := [[36750384,4458639,37504008,35898432,4229361,8974608],[59293968,3181617,51446307,37504008,4229361]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m5_3 : List (List Move) := [[(36750384,4458639,37504008,1064992),(36750384,4458639,35898432,16416),(36750384,4458639,4229361,32),(36750384,4458639,8974608,0)],[(59293968,3181617,51446307,25165824),(59293968,3181617,37504008,8388608),(59293968,3181617,4229361,0)]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def s5_3 : Search := .cut 3 [.cut 6 [.cut 5 [],.cut 13 [.cut 13 [.cut 7 [.cut 5 [.cut 6 [.cut 8 [.cut 8 [.cut 2 [.cut 2 [],.cut 2 []],.cut 0 [.cut 2 [.cut 1 [.cut 2 [.cut 0 [.cut 1 [],.cut 2 []],.cut 0 [.cut 1 [],.cut 2 []]]],.cut 5 [.cut 0 [.cut 2 []]]],.cut 4 [.cut 2 [.cut 1 [.cut 0 [.cut 1 [],.cut 2 []]],.cut 4 [.cut 0 []]]]]]],.cut 8 [.cut 8 [.cut 2 [.cut 2 [],.cut 2 []],.cut 0 [.cut 3 [.cut 3 []],.cut 3 []]]]],.cut 10 [.cut 2 [.cut 2 [.cut 1 [.stop 0,.cut 4 []]],.cut 7 []]]],.cut 10 [.cut 7 [.cut 5 [.cut 6 [.cut 6 [.cut 1 [.cut 0 [],.cut 3 []]],.cut 6 [.cut 3 [.cut 2 [.cut 4 []],.cut 0 [.cut 2 [.cut 0 [.cut 0 [.stop 0,.stop 1]]],.cut 2 []]]]]]]]],.cut 12 [.cut 2 [.cut 2 [.cut 1 [.stop 0,.cut 6 [.cut 1 [.cut 6 [.cut 3 []]]]]],.cut 9 [.cut 2 [.cut 7 [.cut 1 []]]],.cut 5 [.cut 4 [.cut 4 [.cut 2 [.cut 0 [.cut 5 [.cut 2 [.cut 2 [.cut 0 [],.cut 0 [.stop 1]]]]]]]]]],.cut 7 [.cut 5 [.cut 6 [.cut 8 [.cut 5 [.cut 0 [.cut 3 [.cut 0 [.cut 2 []]]],.cut 4 []]]]]]]],.cut 10 []]],.cut 3 [.cut 2 [.cut 11 [.cut 6 [.cut 8 [.cut 9 [.cut 7 [.cut 6 [.cut 6 [.cut 6 [.cut 1 [.cut 1 [],.cut 1 []]]]]]]]],.cut 12 [.cut 9 [.cut 10 [.cut 8 [.cut 1 [.cut 0 [.cut 1 []],.cut 4 []]]]]]]]]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual5_3 : checkBag (u5_3.filter (linked 59293968)) t5_3 r5_3.flatten w5_3 1 6 17 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma kill5_3 : rejects b5_3 m5_3 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma done5_3 : explore b5_3 55 s5_3 r5_3 (59293968 :: t5_3) (17-t5_3.length) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban5_3 : banned u5_3 18 59293968 :=
  branching dual5_3 (by decide +kernel) kill5_3 done5_3
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step5_3 : safe u5_4 18 → safe u5_3 18 :=
  discard (by decide +kernel) ban5_3 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w5_4 : Bag := [
  (54421004,6),(54060600,3),(54126128,1),(52004659,1),(54101555,5),(54027836,3),(53601904,1),
  (53732960,4),(53536376,1),(41471033,1),(41143393,1),(36900455,1),(40094945,1),(40078563,3),
  (40340675,2),(40242383,5),(39947507,1),(39898361,5),(34394009,6),(7969843,1),(16357427,4),
  (13605251,4),(13572487,1),(13506959,1),(12818915,2),(3776051,5),(1679155,1),(31666406,3),
  (32714854,3),(29569510,4),(26751806,3),(13580678,1),(13515150,3),(13433240,6),(13384094,3),
  (7552102,2),(6503654,4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t5_4 : List ℕ := []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def r5_4 : Rows := [[37504008,35407368,18752004,18620940],[51479073,51446307,35161617,34702881],[35145240,18375192,18358812,17834556],[51495456,35898432,17949216],[51429936,35669112,17883696],[35849283,4688001,2296899],[35783751,4458639,2231367],[35751009,6391905,6326385,4229361],[34359048,33834888],[7899153,7374897],[1609233,1121826],[31596612,14823492,14749794],[9376002,9310470,8851842,8786310,4593798],[12873864,8974608,8941848,4487304],[12857484,9187596,8925468,8917278,4470924],[8589762,8458722],[6436932,6428742,6363234,2243652,2235462]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def b5_4 : Rows := [[7899153,8786310,33834888,4688001,8917278,8458722],[58999176,35751009,35783751,35161617,4688001,18752004]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m5_4 : List (List Move) := [[(7899153,8786310,33834888,3178496),(7899153,8786310,4688001,1081344),(7899153,8786310,8917278,32768),(7899153,8786310,8458722,0)],[(58999176,35751009,35783751,8388872),(58999176,35751009,35161617,8388864),(58999176,35751009,4688001,8388608),(58999176,35751009,18752004,0)]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def s5_4 : Search := .cut 8 [.cut 0 [.cut 7 [.cut 1 [.cut 5 [.cut 10 [.cut 5 [.cut 3 [.cut 0 []]]]]]]],.cut 8 [.cut 13 [.cut 5 [.cut 1 [.cut 4 [.cut 5 [.cut 6 [.cut 0 [.cut 0 [.cut 1 [.cut 0 [.cut 3 [.cut 2 [],.cut 2 []]]]]]]]]],.cut 7 [.cut 5 [.cut 7 [.cut 0 [.cut 1 [.cut 2 [.cut 0 [.cut 0 [.cut 3 [.cut 1 [.cut 0 []],.cut 3 []]]],.cut 1 [.cut 0 [.cut 3 [.cut 2 [],.cut 2 []]]]]]]]]]],.cut 8 [.cut 0 [.cut 0 [.cut 1 [.cut 1 [.cut 3 [.cut 1 [.cut 3 [.cut 0 [.cut 3 [.stop 0],.cut 3 []],.cut 5 []]]]]],.cut 5 [.cut 3 [.cut 5 [.cut 3 [.cut 5 [.cut 0 [],.stop 0]],.cut 3 []]],.cut 2 [.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 0 [.cut 2 [.cut 0 [],.cut 2 []],.cut 2 [.cut 0 [],.cut 2 []]]]]]],.cut 1 [.cut 1 [.cut 1 [.cut 2 [.cut 0 [.cut 2 [.cut 0 [],.cut 1 []],.cut 2 [.cut 0 [],.cut 1 []]]]]]]]]],.cut 1 [.cut 2 [.cut 0 [.cut 0 [.cut 0 [.cut 1 [.cut 0 [.cut 3 [.cut 0 [],.cut 3 []]]]]]],.cut 1 [.cut 3 [.cut 0 [.cut 0 [.cut 0 [.cut 3 [.cut 0 [],.cut 2 []]]]]]]]]],.cut 5 [.cut 1 [.cut 5 [.cut 3 [.cut 2 [.cut 2 [.cut 6 [.cut 4 []]]]]]],.cut 3 [.cut 1 [.cut 2 [.cut 3 [.cut 2 [.cut 3 []]]]],.cut 3 [.cut 4 [.cut 1 [.cut 1 [.cut 0 [.cut 2 [.cut 0 [.stop 1],.cut 4 [.cut 0 [.stop 1]]]],.cut 0 [.cut 2 [.cut 3 [],.cut 3 []]]]],.cut 8 [.cut 6 [.cut 2 [.cut 0 [.cut 3 [.cut 1 [.cut 2 [.stop 0]]]]]],.cut 3 [.cut 3 [.cut 3 [.cut 0 [.cut 1 []],.cut 4 [.cut 3 [],.stop 0]]]]]]]]]]],.cut 7 [.cut 12 [.cut 4 [.cut 1 [.cut 3 [.cut 4 [.cut 2 [.cut 2 [.cut 3 [.cut 0 [.cut 0 [.cut 2 [.cut 0 [],.cut 2 []]]]]]]]]],.cut 3 [.cut 3 [.cut 1 [.cut 2 [.cut 2 [.cut 6 [.cut 4 []]]]],.cut 4 [.cut 1 [.cut 2 [.cut 3 [.cut 0 [.cut 0 [.cut 2 [.cut 0 [],.cut 1 []]]]]]]]]]]]]]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual5_4 : checkBag (u5_4.filter (linked 58999176)) t5_4 r5_4.flatten w5_4 1 6 17 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma kill5_4 : rejects b5_4 m5_4 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma done5_4 : explore b5_4 55 s5_4 r5_4 (58999176 :: t5_4) (17-t5_4.length) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban5_4 : banned u5_4 18 58999176 :=
  branching dual5_4 (by decide +kernel) kill5_4 done5_4
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step5_4 : safe u5_5 18 → safe u5_4 18 :=
  discard (by decide +kernel) ban5_4 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def w5_5 : Bag := [
  ]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def t5_5 : List ℕ := []
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def r5_5 : Rows := [[63193224,31596612],[37504008,18752004],[51446307,35783751],[51135240,33834888,17572620],[35898432,4688001],[7899153,3214371,3181617],[6391905,4393155,2296899,6363234],[4458639,8786310,4593798],[4229361,8458722],[560913,1121826],[31596612,12783810,12726468],[25567620,12857484,9187596,8786310],[25567620,9376002,8786310],[25452936,8974608],[17834556,8917278],[25567620,16917444,8786310],[15798306,6428742,6363234],[4487304,2243652]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def b5_5 : Rows := [[51429936,16917444,51446307,37504008,35898432],[51429936,15798306,560913,17834556,8974608]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def m5_5 : List (List Move) := [[(51429936,16917444,51446307,1081344),(51429936,16917444,37504008,1048576),(51429936,16917444,35898432,0)],[(51429936,15798306,560913,33554944),(51429936,15798306,17834556,512),(51429936,15798306,8974608,0)]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private def s5_5 : Search := .cut 13 [.cut 1 [.cut 4 [.cut 4 [.cut 1 [.cut 2 [.cut 4 [.cut 9 [.cut 4 [.cut 4 [.cut 1 [.cut 4 [.cut 4 [.stop 0]]]]]]]]]],.cut 7 [.cut 2 [.cut 3 [.cut 1 [.cut 1 [.cut 7 [.stop 0]]],.cut 1 [.cut 1 [.cut 8 [.cut 0 [.cut 2 [.cut 5 [.stop 0],.cut 2 [.cut 3 [.cut 3 [.stop 0]]]]]]]]],.cut 7 [.cut 6 [.cut 3 [.cut 1 [.cut 1 [.cut 4 [.cut 4 [.stop 0]]]]]]]]]],.cut 2 [.cut 7 [.cut 3 [.cut 12 [.cut 7 [.cut 7 [],.cut 4 []]]]]]],.cut 11 [.cut 13 [.cut 7 []],.cut 7 [.cut 10 []]],.cut 16 [.cut 1 [.cut 4 [.cut 4 [.cut 1 [.cut 2 [.cut 4 [.cut 9 [.cut 4 [.cut 4 [.cut 1 [.cut 4 [.stop 1]]]]]]]]],.cut 7 [.cut 2 [.cut 3 [.cut 1 [.cut 1 [.cut 7 [.stop 0]]],.cut 1 [.cut 1 [.cut 8 [.cut 0 [.cut 2 [.cut 5 [.stop 0],.cut 2 [.cut 3 [.stop 1]]]]]]]],.cut 7 [.cut 6 [.cut 3 [.cut 1 [.cut 1 [.cut 4 [.cut 4 [.stop 0]]]]]]]]]],.cut 2 [.cut 7 [.cut 3 [.cut 8 [.cut 7 [],.cut 4 []]]]]],.cut 9 [.cut 14 [.cut 0 [.cut 4 [.cut 4 [.cut 6 [.cut 6 [.cut 0 [.cut 0 [.cut 1 [.cut 4 [.cut 4 [.stop 0]]]]]]]],.cut 4 [.cut 6 [.cut 6 [.cut 0 [.cut 0 [.cut 1 [.cut 4 [.cut 4 [.stop 0]]]]]]],.cut 1 [.cut 2 [.cut 4 [.cut 7 [.cut 2 [.cut 5 [.cut 2 [.cut 3 [.cut 0 [.stop 0]]]]]],.cut 4 [.cut 0 [.cut 4 [.cut 4 [.stop 0]]]]]]]]]]],.cut 14 [.cut 3 [.cut 1 [.cut 3 [.cut 3 [.cut 1 [.cut 1 [.cut 7 [.stop 0]]]],.cut 3 [.cut 1 [.cut 1 [.cut 7 [.stop 0]]],.cut 1 [.cut 1 [.cut 7 [.stop 0,.cut 1 []]]]]]],.cut 9 [.cut 8 [.cut 5 [.cut 1 [.cut 3 [.cut 1 [.cut 1 [.cut 4 [.cut 4 [.stop 0]]]]]]]]]],.cut 0 [.cut 2 [.cut 0 [.cut 2 [.cut 2 [.cut 4 [.cut 4 [.cut 0 [.cut 0 [.cut 3 [.stop 1]]]]]],.cut 2 [.cut 4 [.cut 4 [.cut 0 [.cut 0 [.cut 3 [.stop 1]]]]],.cut 0 [.cut 0 [.cut 2 [.cut 5 [.stop 0],.cut 2 [.cut 3 [.stop 1]]]]]]]],.cut 8 [.cut 7 [.cut 4 [.cut 3 [.cut 0 [.cut 0 [.cut 0 [.cut 3 [.stop 1]]]]]]]]],.cut 2 [.cut 3 [.cut 3 [.cut 5 [.cut 5 [.cut 0 [.cut 0 [.cut 0 [.cut 3 [.stop 1]]]]]]],.cut 3 [.cut 5 [.cut 5 [.cut 0 [.cut 0 [.cut 0 [.cut 3 [.stop 1]]]]]],.cut 1 [.cut 1 [.cut 3 [.cut 6 [.cut 1 [.cut 4 [.stop 1]]],.cut 3 [.cut 0 [.cut 3 [.stop 1]]]]]]]],.cut 0 [.cut 2 [.cut 2 [.cut 4 [.cut 4 [.cut 0 [.cut 0 [.cut 3 [.stop 1]]]]]],.cut 2 [.cut 4 [.cut 4 [.cut 0 [.cut 0 [.cut 3 [.stop 1]]]]],.cut 0 [.cut 0 [.cut 2 [.cut 5 [.cut 0 [.cut 3 [.stop 1]]],.cut 2 [.cut 3 [.stop 1]]]]]]],.cut 2 [.cut 2 [.cut 4 [.cut 4 [.cut 0 [.cut 0 [.cut 3 [.stop 1]]]]],.cut 0 [.cut 0 [.cut 2 [.cut 5 [.stop 0],.cut 2 [.cut 3 [.stop 1]]]]]],.cut 2 [.cut 0 [.cut 3 [.cut 0 [.cut 5 [.stop 0]],.cut 3 [.cut 4 [.stop 1]]]],.cut 4 [.cut 0 [.cut 0 [.cut 5 [.stop 0]]],.cut 4 [.cut 0 [.cut 0 [.cut 4 [.stop 0]]],.cut 0 [.cut 0 [.cut 3 [.stop 1]],.cut 0 [.cut 3 [.stop 1],.cut 3 [.cut 3 [.stop 0],.stop 1]]]]]],.cut 2 [.cut 4 [.cut 1 [.cut 6 [.cut 1 [.cut 0 [.stop 0]]]],.cut 4 [.cut 5 [.stop 1]]],.cut 4 [.cut 0 [.cut 0 [.cut 5 [.stop 0]]],.cut 4 [.cut 0 [.cut 0 [.cut 4 [.stop 0]]],.cut 0 [.cut 0 [.cut 3 [.stop 1]],.cut 0 [.cut 3 [.stop 1],.cut 3 [.cut 3 [.stop 0],.stop 1]]]]],.cut 0 [.cut 0 [.cut 2 [.cut 5 [.cut 0 [.cut 3 [.stop 1]]],.cut 2 [.cut 3 [.stop 1]]]],.cut 0 [.cut 2 [.cut 5 [.cut 0 [.cut 3 [.stop 1]]],.cut 2 [.cut 3 [.stop 1]]],.cut 2 [.cut 5 [.stop 0,.cut 0 []],.cut 5 [.cut 0 [.cut 3 [.stop 1]],.stop 0],.cut 2 [.cut 4 [.stop 0],.cut 3 [.cut 3 [.stop 0],.stop 1]]]]]]]],.cut 8 [.cut 0 [.cut 8 [.stop 1]],.cut 7 [.cut 0 [.cut 7 [.stop 1]],.cut 4 [.cut 0 [.cut 1 [.cut 5 [.stop 1]]],.cut 3 [.cut 0 [.cut 0 [.cut 0 [.cut 3 [.stop 1]]]],.cut 0 [.cut 0 [.cut 0 [.cut 3 [.stop 1]]],.cut 0 [.cut 0 [.cut 3 [.stop 1]],.cut 0 [.cut 3 [.stop 1],.cut 3 [.cut 3 [.stop 0],.stop 1]]]]]]]]]]]]]]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma dual5_5 : checkBag (u5_5.filter (linked 51429936)) t5_5 r5_5.flatten w5_5 1 0 17 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma kill5_5 : rejects b5_5 m5_5 := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma done5_5 : explore b5_5 55 s5_5 r5_5 (51429936 :: t5_5) (17-t5_5.length) := by decide +kernel
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma ban5_5 : banned u5_5 18 51429936 :=
  branching dual5_5 (by decide +kernel) kill5_5 done5_5
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private lemma step5_5 : safe u5_6 18 → safe u5_5 18 :=
  discard (by decide +kernel) ban5_5 (by decide +kernel)
private lemma safe5 : safe u5_0 18 := by
  apply step5_0
  apply step5_1
  apply step5_2
  apply step5_3
  apply step5_4
  apply step5_5
  exact @end5_6

private lemma partition_le (s : Finset ℕ) (U V : List ℕ) (h : ∀ x ∈ s, x ∈ U ++ V) :
    s.card ≤ (s.filter (· ∈ U)).card + (s.filter (· ∈ V)).card := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  simp only [mem_union,mem_filter,hx,true_and]
  exact List.mem_append.mp (h x hx)

private lemma restricted {s : Finset ℕ} {f} (hs : Realized s f) {t : Finset ℕ} (ht : t ⊆ s) :
    Realized t f :=
  ⟨fun x hx y hy => hs.edge x (ht hx) y (ht hy),
    fun x hx y hy z hz => hs.tri x (ht hx) y (ht hy) z (ht hz)⟩

private lemma total {s : Finset ℕ} {f} (hs : Realized s f)
    (hc : ∀ x ∈ s, x ∈ family) : s.card ≤ 80 := by
  let u := s.filter (· ∈ u1_0 ++ u5_0)
  let v := s.filter (· ∈ u3_0)
  have h : s.card ≤ u.card + v.card := partition_le _ _ _ hc
  have hv : v.card < 51 := lt_of_not_ge (safe3
    (restricted hs (show v ⊆ s from filter_subset _ _)) (fun _ hx => (mem_filter.mp hx).2))
  have hu := partition_le u u1_0 u5_0 (fun _ hx => (mem_filter.mp hx).2)
  have hs' : Realized u f := restricted hs (filter_subset _ _)
  have h₁ := lt_of_not_ge (end1_0
    (restricted hs' (filter_subset (· ∈ u1_0) u)) (fun _ hx => (mem_filter.mp hx).2))
  have h₂ := lt_of_not_ge (safe5
    (restricted hs' (filter_subset (· ∈ u5_0) u)) (fun _ hx => (mem_filter.mp hx).2))
  omega

end ThirteenDirections

open ThirteenDirections in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro N hN a ht hn hr hl _
  obtain ⟨s,f,hs,hc,h⟩ := realize a ht hn hr hl hN cover clean
  exact hs ▸ total h hc
