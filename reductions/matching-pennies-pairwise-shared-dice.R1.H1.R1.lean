import OMAReductions.R_matching_pennies_pairwise_shared_dice_R1
import Mathlib

-- Reduction matching-pennies-pairwise-shared-dice.R1.H1.R1 of step matching-pennies-pairwise-shared-dice.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_matching_pennies_pairwise_shared_dice_R1_H1_R1

/-!
# Exterior tests for an active degree-two triangle

Take the two crossing lists at the neighbours of the degree-two vertex.
An observer of both lists is `none` in `view`. The remaining players,
indexed by I, are the exterior. Each input has at most two readers
including the observer. The two lists are disjoint. Individual players
may see part of both lists. Everything is measured under a product law.

* A(F,G) is the mass of exterior unanimity on Heads together with both
  tests passing. S is the exterior Tails mass. U(F) counts exterior Tails
  with F passing. B(F,G) counts exterior Tails with at least one failure.
* For spoke biases x,y, a rectangle costs
  x(1-y)U(F) + (1-x)yU(G) on Tails. The remaining Tails mass after this
  cost is subtracted from (1-xy)S is called rest. The Heads mass is xy A.
  Tests compete by varying three real numbers with Heads held above a
  specified level. The predicates single and competes express precisely
  these scalar comparisons.
* The conclusion pack offers two explicit constructions. Either combine
  the tests by AND into the observer and add one independent pair, or
  take a three-player table and equal pairs. Both orientations are allowed
  in the three-player table. Board.packed proves the realization.

The hypotheses are finite inequalities on an even exterior team. H1 uses
one rectangle with both marginal costs prescribed. H2 uses nested
rectangles with strictly positive surplus. Neither needs graph regularity,
connectivity, any derivative assumptions or optimization over other teams.
All parameters of each exterior test are explicit in its quantifiers.

The proof orients the triangle, inserts both spoke factors without losing
payoff, and evaluates all eight outcomes. The opposite edge is active, so
the high rectangle has strictly greater Heads mass than the mixture.
ThreeBit.prices balances the spokes and computes the marginal rate of
exchange between the rectangles. ThreeBit.alternative replaces the lower
rectangle by zero and adjusts the trigger exactly. Equality gives the two
marginals in H1. Strict loss forces positive low Heads mass, strict surplus,
and the high-face identity in H2. Only these two estimates remain open.
-/

open OMA.S_matching_pennies_pairwise_shared_dice
open OMA.R_matching_pennies_pairwise_shared_dice_R1
open DiceReroute DiceStrip DiceGlobal DiceOpt DiceSort DiceChord Finset
open scoped Classical
noncomputable section

namespace ThreeBit

private def mix (z a b : ℝ) := (1-z)*a+z*b

private def fee (x y U V : ℝ) := x*(1-y)*U + (1-x)*y*V

private def rest (x y S U V : ℝ) := (1-x*y)*S - fee x y U V

private def test (S H U V P Q : ℝ) : Prop :=
  ∀ a b, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
    P ≤ a*b*H → rest a b S U V ≤ Q

variable {x y z S H U V H₀ H₁ U₀ U₁ V₀ V₁ : ℝ}

theorem balance (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (h : test S H U V (x*y*H) (rest x y S U V)) : x*U = y*V := by
  have e := DiceOpt.stationary (a:=y) (c:=-y*S-(1-y)*U+y*V)
    (d:=-x*S+x*U-(1-x)*V) (k:=1) (l:=-S+U+V) hx.1 hx hy (by
      intro s t hs ht he
      have h' := h _ _ hs ht (by
        have hr : x*y = (x+s)*(y+t) := by linarith only [he]
        rw [hr])
      unfold rest fee at h'
      linarith only [h'])
  linarith only [e]

theorem tangent (hx : x ∈ Set.Ioo (0:ℝ) 1) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hH : 0 < H) (ha : H = mix z H₀ H₁) (hu : U = mix z U₀ U₁)
    (hv : V = mix z V₀ V₁)
    (h : ∀ a t, a ∈ Set.Icc (0:ℝ) 1 → t ∈ Set.Icc (0:ℝ) 1 →
      x*H ≤ a*mix t H₀ H₁ →
      rest a y S (mix t U₀ U₁) (mix t V₀ V₁) ≤ rest x y S U V) :
    H*(fee x y U₁ V₁ - fee x y U₀ V₀) =
      (H₁-H₀)*(x*y*S - y*V + fee x y U V) := by
  have e := DiceOpt.stationary (a:=x*(H₁-H₀))
    (c:= -(fee x y U₁ V₁ - fee x y U₀ V₀)) (d:=-y*S-(1-y)*U+y*V)
    (k:=H₁-H₀) (l:=-(1-y)*(U₁-U₀)+y*(V₁-V₀)) hH hz hx (by
      intro s t hs ht he
      have h' := h _ _ ht hs (by
        rw [ha] at he ⊢
        unfold mix at he ⊢
        linarith only [he])
      rw [hu,hv] at h' ⊢
      unfold rest fee mix at h'
      unfold fee mix
      linarith only [h'])
  unfold fee at e ⊢
  linarith only [e]

theorem face (ha : H = mix z H₀ H₁) (hu : U = mix z U₀ U₁) (hv : V = mix z V₀ V₁)
    (h : H*(fee x y U₁ V₁ - fee x y U₀ V₀) =
      (H₁-H₀)*(x*y*S - y*V + fee x y U V)) :
    H*(x*y*S - y*V + fee x y U₁ V₁) = H₁*(x*y*S - y*V + fee x y U V) := by
  rw [ha,hu,hv] at h ⊢
  unfold fee mix at h ⊢
  linear_combination (1-z)*h


private def competes (S H₀ H₁ U₀ U₁ V₀ V₁ P Q : ℝ) : Prop :=
  ∀ t, t ∈ Set.Icc (0:ℝ) 1 → test S (mix t H₀ H₁)
    (mix t U₀ U₁) (mix t V₀ V₁) P Q

private def single (S H₁ U₁ V₁ P Q : ℝ) : Prop :=
  ∀ t, t ∈ Set.Icc (0:ℝ) 1 → test S (t*H₁) (t*U₁) (t*V₁) P Q

theorem prices (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hH : 0 < H) (ha : H = mix z H₀ H₁) (hu : U = mix z U₀ U₁)
    (hv : V = mix z V₀ V₁)
    (h : competes S H₀ H₁ U₀ U₁ V₀ V₁ (x*y*H) (rest x y S U V)) :
    x*U = y*V ∧
    H*(x*y*S - y*V + fee x y U₁ V₁) = H₁*(x*y*S - y*V + fee x y U V) := by
  constructor
  · have he := h z (Set.Ioo_subset_Icc_self hz)
    rw [← ha,← hu,← hv] at he
    exact balance hx hy he
  · apply face ha hu hv
    apply tangent hx hz hH ha hu hv
    intro a t ha' ht h'
    apply h t ht a y ha' (Set.Ioo_subset_Icc_self hy)
    linarith only [mul_le_mul_of_nonneg_right h' hy.1.le]

theorem single_balance (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (hH : 0 < z*H₁)
    (h : single S H₁ U₁ V₁ (x*y*(z*H₁)) (rest x y S (z*U₁) (z*V₁))) :
    z*U₁ = y*S ∧ z*V₁ = x*S := by
  have hm : competes S 0 H₁ 0 U₁ 0 V₁ (x*y*(z*H₁)) (rest x y S (z*U₁) (z*V₁)) := by
    simpa [competes,single,mix] using h
  obtain ⟨he,hf⟩ := prices hx hy hz hH (H₀:=0) (U₀:=0) (V₀:=0)
    (by simp [mix]) (by simp [mix]) (by simp [mix]) hm
  have hzero : x*y*S - y*(z*V₁) = 0 := by
    have hne : H₁ ≠ 0 := right_ne_zero_of_mul hH.ne'
    apply mul_left_cancel₀ (mul_ne_zero (sub_pos.mpr hz.2).ne' hne)
    unfold fee at hf
    linarith only [hf]
  constructor
  · apply mul_left_cancel₀ hx.1.ne'
    linarith only [he,hzero]
  · apply mul_left_cancel₀ hy.1.ne'
    linarith only [hzero]

/-- A pure high-mode trigger either ties the original, or has strictly
positive Tails deficit. In the latter case both modes have positive Heads
mass and the spoke balance is strict against the cost of isolation. -/
theorem alternative (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (hH : 0 < H) (hh : H ≤ H₁)
    (ha : H = mix z H₀ H₁) (hu : U = mix z U₀ U₁) (hv : V = mix z V₀ V₁)
    (hm : competes S H₀ H₁ U₀ U₁ V₀ V₁ (x*y*H) (rest x y S U V))
    (hs : single S H₁ U₁ V₁ (x*y*H) (rest x y S U V))
    (hf₀ : 0 ≤ fee x y U₀ V₀) (hm' : 0 ≤ fee x y U V) :
    (∃ r, 0 < r ∧ r ≤ 1 ∧ H = r*H₁ ∧
      rest x y S U V = rest x y S (r*U₁) (r*V₁) ∧
      (r = 1 ∨ (r*U₁ = y*S ∧ r*V₁ = x*S))) ∨
    (x*U = y*V ∧ y*V < x*y*S ∧ 0 < H₀ ∧ H < H₁ ∧
      H*(x*y*S - y*V + fee x y U₁ V₁) = H₁*(x*y*S - y*V + fee x y U V)) := by
  have hh' := hH.trans_le hh
  let r := H/H₁
  have hr : 0 < r := div_pos hH hh'
  have hr' : r ≤ 1 := (div_le_iff₀ hh').mpr (by simpa using hh)
  have hrH : H = r*H₁ := (div_mul_cancel₀ H hh'.ne').symm
  have he := hs r ⟨hr.le,hr'⟩ x y (Set.Ioo_subset_Icc_self hx)
    (Set.Ioo_subset_Icc_self hy) (by rw [← hrH])
  rcases he.eq_or_lt with h|h
  · left
    refine ⟨r,hr,hr',hrH,h.symm,?_⟩
    rcases hr'.eq_or_lt with h'|h'
    · exact Or.inl h'
    right
    rw [← h,hrH] at hs
    exact single_balance hx hy ⟨hr,h'⟩ (hrH ▸ hH) hs
  right
  obtain ⟨hb,hf⟩ := prices hx hy hz hH ha hu hv hm
  have hfee : fee x y U V < r * fee x y U₁ V₁ := by
    unfold rest fee at h
    unfold fee
    linarith only [h]
  have hd : 0 < (H₁-H)*(x*y*S-y*V) := by
    have hi := mul_lt_mul_of_pos_right hfee hh'
    rw [mul_assoc r, mul_comm (fee x y U₁ V₁) H₁, ← mul_assoc, ← hrH] at hi
    linarith only [hi,hf]
  have hlt := lt_of_le_of_ne hh (by intro h'; rw [h',sub_self,zero_mul] at hd; exact lt_irrefl _ hd)
  refine ⟨hb,sub_pos.mp (pos_of_mul_pos_right hd (sub_pos.mpr hlt).le),?_,hlt,hf⟩
  have h0 : H*(x*y*S - y*V + fee x y U₀ V₀) = H₀*(x*y*S - y*V + fee x y U V) := by
    apply mul_left_cancel₀ (sub_pos.mpr hz.2).ne'
    rw [ha,hu,hv] at hf ⊢
    unfold fee mix at hf ⊢
    linear_combination -z*hf
  have hd' := pos_of_mul_pos_right hd (sub_pos.mpr hlt).le
  have hp := mul_pos hH (add_pos_of_pos_of_nonneg hd' hf₀)
  rw [h0] at hp
  exact pos_of_mul_pos_left hp (add_pos_of_pos_of_nonneg hd' hm').le

end ThreeBit
namespace Panels
open ThreeBit
private abbrev Bits (E : Type) := E → Fin 2
private abbrev Fn (E : Type) := Bits E → ℝ
private abbrev Team (n : ℕ) := Fin n → Fn (Die n)
private abbrev unitI := Set.Icc (0:ℝ) 1
private abbrev interiorI := Set.Ioo (0:ℝ) 1

variable {E I : Type} [Fintype E] [Fintype I] {n : ℕ}

private def wt (p : ℝ) (b : Fin 2) : ℝ := if b = 0 then 1-p else p
private def avg (p : E → ℝ) (f : Fn E) : ℝ :=
  ∑ x : Bits E, (∏ e, wt (p e) (x e))*f x

private def allH (g : I → Fn E) : Fn E := fun x => ∏ i, g i x
private def allT (g : I → Fn E) : Fn E := fun x => ∏ i, (1-g i x)
private def bounded (p : E → ℝ) := p ∈ Set.Icc (0 : E → ℝ) 1
private def bool (f : Fn E) := ∀ x, f x = 0 ∨ f x = 1
private def reads (D : E → Prop) (f : Fn E) :=
  ∀ a b, (∀ e, D e → a e = b e) → f a = f b
private def good (g : Team n) :=
  (∀ i, reads (fun e : Die n => i ∈ e.val) (g i)) ∧ (∀ i, bool (g i)) ∧
  ∀ i, Monotone (g i)
private def feasible (n : ℕ) (P Q : ℝ) :=
  ∃ (p : Die n → ℝ) (g : Team n), (∀ e, p e ∈ unitI) ∧
    (∀ i, reads (fun e : Die n => i ∈ e.val) (g i)) ∧ (∀ i, bool (g i)) ∧
    (∀ i, Monotone (g i)) ∧ P = avg p (allH g) ∧ Q = avg p (allT g)
private def peel (n : ℕ) (P Q : ℝ) := ∃ A B r : ℝ, feasible n A B ∧ r ∈ unitI ∧
    P ≤ A*r ∧ Q ≤ B*(1-r)
private def crit (m : ℕ) (P Q : ℝ) :=
  0 < P ∧ 0 < Q ∧ 8*((278:ℝ)/1000)^2 ≤ 2^(2*m+3+2)*P*Q

private def twice (V : I → E → Prop) := ∀ e, (univ.filter (fun i => V i e)).card ≤ 2

/-- An even exterior team plus a single observer of the crossing inputs.
The two tests at the observer see disjoint lists of inputs. -/
private structure Board (I E : Type) [Fintype I] [Fintype E] where
  p : E → ℝ
  g : I → Fn E
  V : Option I → E → Prop
  L : E → Prop
  R : E → Prop
  hp : bounded p
  hg : ∀ i, bool (g i)
  hm : ∀ i, Monotone (g i)
  hl : ∀ i, reads (V (some i)) (g i)
  count : twice V
  left : ∀ e, L e → V none e
  right : ∀ e, R e → V none e
  disj : ∀ e, L e → R e → False

namespace Board
variable (d : Board I E)
private def valid (F G : Fn E) := bool F ∧ bool G ∧ Monotone F ∧ Monotone G ∧
  reads d.L F ∧ reads d.R G
private def S := avg d.p (allT d.g)
private def A (F G : Fn E) := avg d.p (fun x => F x * G x * allH d.g x)
private def U (F : Fn E) := avg d.p (fun x => F x * allT d.g x)
private def B (F G : Fn E) := avg d.p (fun x => (1-F x * G x) * allT d.g x)
private def pack (m : ℕ) (P Q : ℝ) (F G : Fn E) :=
  (∃ r ∈ unitI, P ≤ d.A F G * r ∧ Q ≤ d.B F G * (1-r)) ∨
  (∃ a b r : ℝ, feasible 3 a b ∧ r ∈ unitI ∧
    P ≤ a*r^(m+1) ∧ Q ≤ b*(1-r)^(m+1))

theorem packed {m : ℕ} (hc : Fintype.card I = 2*m+2)
    {F G : Fn E} (ht : d.valid F G) {P Q : ℝ} (ha : d.pack m P Q F G) :
    peel (2*m+3) P Q := by
  rcases ha with ⟨r,hr,h₁,h₂⟩|⟨a,b,r,h,hr,h₁,h₂⟩
  · let u : Option I → Fn E := fun i x => match i with
      | none => F x*G x
      | some j => d.g j x
    have hcard : Fintype.card (Option I) = 2*m+3 := by rw [Fintype.card_option,hc]
    obtain ⟨a,b,hab,ha,hb⟩ := DiceReroute.realize (V:=d.V) (g:=u) d.count d.p d.hp
      (by
        refine ⟨?_,?_,?_⟩
        · rintro (_|i) x y h
          · exact congrArg₂ (· * ·) (ht.2.2.2.2.1 x y (fun e he => h e (d.left e he)))
              (ht.2.2.2.2.2 x y (fun e he => h e (d.right e he)))
          · exact d.hl i _ _ h
        · rintro (_|i) x
          · change F x * G x = 0 ∨ F x * G x = 1
            rcases ht.1 x with hx|hx <;> simp [hx,ht.2.1 x]
          · exact d.hg i x
        · rintro (_|i)
          · intro x y h
            exact mul_le_mul (ht.2.2.1 h) (ht.2.2.2.1 h)
              (by rcases ht.2.1 x with h|h <;> simp [h])
              (by rcases ht.1 y with h|h <;> simp [h])
          · exact d.hm i) hcard (by omega)
    change avg d.p (allH u) ≤ a at ha
    change avg d.p (allT u) ≤ b at hb
    unfold allH at ha
    unfold allT at hb
    have hA : d.A F G ≤ a := by simpa only [A,allH,Fintype.prod_option,u] using ha
    have hB : d.B F G ≤ b := by simpa only [B,allT,Fintype.prod_option,u] using hb
    exact ⟨a,b,r,hab,hr,h₁.trans (mul_le_mul_of_nonneg_right hA hr.1),
      h₂.trans (mul_le_mul_of_nonneg_right hB (sub_nonneg.mpr hr.2))⟩
  · obtain ⟨a',b',hab,ha,hb⟩ := DiceCut.legal_many (m:=3) (U:=a) (V:=b) h hr m
    rw [show 3+2*m = 2*m+3 by omega] at hab
    rw [pow_succ,← mul_assoc] at h₁ h₂
    exact ⟨a',b',r,hab,hr,h₁.trans (mul_le_mul_of_nonneg_right ha hr.1),
      h₂.trans (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hr.2))⟩

end Board

private structure Frame (n : ℕ) where
  i : Fin n
  j : Fin n
  k : Fin n
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k
  e : Die n
  f : Die n
  h : Die n
  he : e.val = {i,j}
  hf : f.val = {i,k}
  hh : h.val = {j,k}
  ef : e ≠ f
  eh : e ≠ h
  fh : f ≠ h

namespace Frame
variable (t : Frame n) {g : Team n} {p : Die n → ℝ}
private abbrev Out := {l : Fin n // l ≠ t.i ∧ l ≠ t.j ∧ l ≠ t.k}
private def view : Option t.Out → Die n → Prop
  | none, d => t.i ∈ d.val ∨ t.j ∈ d.val ∨ t.k ∈ d.val
  | some l, d => l.val ∈ d.val

private def board (hp : bounded p) (hg : good g) : Board t.Out (Die n) where
  p := p
  g l := g l.val
  V := t.view
  L d := t.j ∈ d.val ∧ d ≠ t.h
  R d := t.k ∈ d.val ∧ d ≠ t.h
  hp := hp
  hg l := hg.2.1 l.val
  hm l := hg.2.2 l.val
  hl l := hg.1 l.val
  count := by
    intro d
    apply le_trans _ (DiceReroute.vis_twice t.i t.j t.k d)
    apply card_le_card
    intro l hl
    have h := (mem_filter.mp hl).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    cases l <;> exact h
  left _ h := Or.inr (Or.inl h.1)
  right _ h := Or.inr (Or.inr h.1)
  disj d h h' := h.2 (Subtype.ext ((DicePaths.pair_from_two d.property t.hjk h.1 h'.1).trans t.hh.symm))

private def fill (x : Bits (Die n)) (a b c : Fin 2) : Bits (Die n) :=
  fun d => if d = t.e then a else if d = t.f then b else if d = t.h then c else x d

private def positive (g : Team n) (c : Fin 2) (l : Fin n) : Fn (Die n) :=
  fun x => g l (t.fill x 1 1 c)

theorem fill_mono {x y : Bits (Die n)} (h : x ≤ y) {c d : Fin 2} (hc : c ≤ d) :
    t.fill x 1 1 c ≤ t.fill y 1 1 d := by
  intro i
  unfold fill
  split_ifs <;> first | exact le_rfl | exact h i | exact hc

theorem test_valid (hp : bounded p) (hg : good g) (c : Fin 2) :
    (t.board hp hg).valid (t.positive g c t.j) (t.positive g c t.k) := by
  have obs (i : Fin n) : reads (fun d : Die n => i ∈ d.val ∧ d ≠ t.h) (t.positive g c i) := by
    intro x y he
    apply hg.1
    intro d hd
    unfold fill
    split_ifs <;> first | rfl | exact he d ⟨hd,by assumption⟩
  have mono (i : Fin n) : Monotone (t.positive g c i) :=
    fun _ _ h => hg.2.2 i (t.fill_mono h le_rfl)
  exact ⟨fun x => hg.2.1 _ _,fun x => hg.2.1 _ _,mono _,mono _,obs _,obs _⟩

private def up (g : Team n) :=
  (∀ x, (∀ l, g l x = 1) → x t.e = 1 ∧ x t.f = 1) ∧
  (∀ x, (∀ l, g l x = 0) → x t.e = 0 ∨ x t.f = 0)

private def val (a : Fin 2) : ℝ := if a = 1 then 1 else 0

private def mask (b : Bool) (a : Fin 2) : ℝ := if b then val a else 1

/-- With the switch off we retain both modes. With the switch on, the
low face is replaced by a zero row at each neighbour. -/
private def play (g : Team n) (b : Bool) : Team n := fun l x =>
  if l = t.i then val (x t.e) * val (x t.f)
  else if l = t.j then val (x t.e) * mask b (x t.h) * g l x
  else if l = t.k then val (x t.f) * mask b (x t.h) * g l x
  else g l x

lemma play_i (g : Team n) (b : Bool) (x : Bits (Die n)) :
    t.play g b t.i x = val (x t.e) * val (x t.f) := by simp [play]
lemma play_j (g : Team n) (b : Bool) (x : Bits (Die n)) :
    t.play g b t.j x = val (x t.e)*mask b (x t.h)*g t.j x := by simp [play,t.hij.symm]
lemma play_k (g : Team n) (b : Bool) (x : Bits (Die n)) :
    t.play g b t.k x = val (x t.f)*mask b (x t.h)*g t.k x := by simp [play,t.hik.symm,t.hjk.symm]
lemma play_out (g : Team n) (b : Bool) (x : Bits (Die n)) (v : t.Out) :
    t.play g b v.val x = g v.val x := by
  simp [play,v.property.1,v.property.2.1,v.property.2.2]

private def row (l : Fin n) (F : Fn (Die n)) :=
  reads (fun d : Die n => l ∈ d.val) F ∧ bool F ∧ Monotone F

lemma row_mul {l : Fin n} {F G : Fn (Die n)} (hf : row l F) (hg : row l G) :
    row l (fun x => F x * G x) := by
  refine ⟨fun x y h => congrArg₂ (· * ·) (hf.1 x y h) (hg.1 x y h),?_,?_⟩
  · intro x
    rcases hf.2.1 x with h|h <;> simp [h,hg.2.1 x]
  · intro x y h
    apply mul_le_mul (hf.2.2 h) (hg.2.2 h)
    · rcases hg.2.1 x with h|h <;> simp [h]
    · rcases hf.2.1 y with h|h <;> simp [h]

lemma row_bit {l : Fin n} {d : Die n} (hd : l ∈ d.val) :
    row l (fun x => val (x d)) := by
  refine ⟨fun x y h => congrArg val (h d hd),?_,?_⟩
  · intro x
    by_cases h : x d = 1 <;> simp [val,h]
  · intro x y h
    have hv : Monotone val := by
      intro a b he
      by_cases ha : a = 1
      · have hb : b = 1 := by omega
        simp [val,ha,hb]
      · by_cases hb : b = 1 <;> simp [val,ha,hb]
    exact hv (h d)

lemma row_mask {l : Fin n} {d : Die n} (hd : l ∈ d.val) (b : Bool) :
    row l (fun x => mask b (x d)) := by
  cases b
  · exact ⟨fun _ _ _ => rfl,fun _ => Or.inr rfl,fun _ _ _ => le_rfl⟩
  · exact row_bit hd

theorem play_good (hg : good g) (b : Bool) : good (t.play g b) := by
  have old (l) : row l (g l) := ⟨hg.1 l,hg.2.1 l,hg.2.2 l⟩
  have new (l) : row l (t.play g b l) := by
    by_cases hi : l = t.i
    · subst l
      rw [show t.play g b t.i = _ from funext (t.play_i g b)]
      exact row_mul (row_bit (by simp [t.he])) (row_bit (by simp [t.hf]))
    by_cases hj : l = t.j
    · subst l
      rw [show t.play g b t.j = _ from funext (t.play_j g b)]
      exact row_mul (row_mul (row_bit (by simp [t.he])) (row_mask (by simp [t.hh]) b)) (old _)
    by_cases hk : l = t.k
    · subst l
      rw [show t.play g b t.k = _ from funext (t.play_k g b)]
      exact row_mul (row_mul (row_bit (by simp [t.hf])) (row_mask (by simp [t.hh]) b)) (old _)
    rw [show t.play g b l = g l from funext (fun x => t.play_out g b x ⟨l,hi,hj,hk⟩)]
    exact old _
  exact ⟨fun i => (new i).1,fun i => (new i).2.1,fun i => (new i).2.2⟩

lemma pos (hg : good g) (i : Fin n) (x : Bits (Die n)) :
    0 ≤ g i x ∧ 0 ≤ 1-g i x := by
  rcases hg.2.1 i x with h|h <;> simp [h]

theorem better (hp : bounded p) (hg : good g) (ho : t.up g) :
    avg p (allH g) ≤ avg p (allH (t.play g false)) ∧
    avg p (allT g) ≤ avg p (allT (t.play g false)) := by
  have hn := t.play_good hg false
  have cmp {F G : Fn (Die n)} (h : ∀ x, F x ≤ G x) : avg p F ≤ avg p G :=
    DiceFinner.weighted_mono _ (DicePenalty.coin_nn hp) h
  constructor
  · apply cmp
    intro x
    by_cases h : ∀ i, g i x = 1
    · have w := ho.1 x h
      have hw (i) : t.play g false i x = 1 := by
        simp [play,w.1,w.2,mask,val,h]
      simp [allH,h,hw]
    push Not at h
    obtain ⟨i,hi⟩ := h
    unfold allH
    rw [prod_eq_zero (mem_univ i) ((hg.2.1 i x).resolve_right hi)]
    exact prod_nonneg (fun i _ => (pos hn i x).1)
  · apply cmp
    intro x
    by_cases h : ∀ i, g i x = 0
    · have hw (i) : t.play g false i x = 0 := by
        rcases ho.2 x h with he|he <;> simp [play,he,mask,val,h]
      simp [allT,h,hw]
    push Not at h
    obtain ⟨i,hi⟩ := h
    unfold allT
    rw [prod_eq_zero (mem_univ i) (sub_eq_zero.mpr ((hg.2.1 i x).resolve_left hi).symm)]
    exact prod_nonneg (fun i _ => (pos hn i x).2)

lemma exterior (hg : good g) (v : t.Out) (x : Bits (Die n)) (a b c : Fin 2) :
    g v.val (t.fill x a b c) = g v.val x := by
  apply hg.1
  intro d h
  have he : d ≠ t.e := by
    intro h'
    simp [h',t.he,v.property.1,v.property.2.1] at h
  have hf : d ≠ t.f := by
    intro h'
    simp [h',t.hf,v.property.1,v.property.2.2] at h
  have hh : d ≠ t.h := by
    intro h'
    simp [h',t.hh,v.property.2.1,v.property.2.2] at h
  simp [fill,he,hf,hh]

lemma left_bit (hg : good g) (u : Bool) (x : Bits (Die n)) (a b c : Fin 2) :
    t.play g u t.j (t.fill x a b c) = val a * mask u c * t.positive g c t.j x := by
  rw [play_j]
  have ha : t.fill x a b c t.e = a := by simp [fill]
  have hc : t.fill x a b c t.h = c := by simp [fill,t.eh.symm,t.fh.symm]
  rw [ha,hc]
  fin_cases a
  · simp [val]
  congr 1
  apply hg.1
  intro d hd
  have hf : d ≠ t.f := by
    intro h'
    simp [h',t.hf,t.hij.symm,t.hjk] at hd
  simp [fill,hf]

lemma right_bit (hg : good g) (u : Bool) (x : Bits (Die n)) (a b c : Fin 2) :
    t.play g u t.k (t.fill x a b c) = val b * mask u c * t.positive g c t.k x := by
  rw [play_k]
  have ha : t.fill x a b c t.f = b := by simp [fill,t.ef.symm]
  have hc : t.fill x a b c t.h = c := by simp [fill,t.eh.symm,t.fh.symm]
  rw [ha,hc]
  fin_cases b
  · simp [val]
  congr 1
  apply hg.1
  intro d hd
  have hf : d ≠ t.e := by
    intro h'
    simp [h',t.he,t.hik.symm,t.hjk.symm] at hd
  simp [fill,hf]

private def roll3 (x y z : ℝ) (W : Fin 2 → Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, wt x a * wt y b * wt z c * W a b c

private def replaceThree {D : Type} (w : Bits D) (e f h : D) (a b c : Fin 2) (i : D) :=
  if i = e then a else if i = f then b else if i = h then c else w i

theorem expand {q : Die n → ℝ}
    (hq : ∀ d, d ≠ t.e → d ≠ t.f → d ≠ t.h → q d = p d) (W : Fn (Die n)) :
    avg q W = avg p (fun w => roll3 (q t.e) (q t.f) (q t.h)
      (fun a b c => W (t.fill w a b c))) :=
  by
    have h : avg q W = avg p (fun w => roll3 (q t.e) (q t.f) (q t.h)
        (fun a b c => W (replaceThree w t.e t.f t.h a b c))) :=
      DiceReroute.three p q _ _ _ t.ef t.eh t.fh hq W
    rw [h]
    apply congrArg (avg p)
    funext w
    apply congrArg (roll3 _ _ _)
    funext a b c
    apply congrArg W
    funext i
    unfold replaceThree fill
    split_ifs <;> rfl

private def blend (u : Bool) (z a b : ℝ) := mix z (if u then 0 else a) b

lemma sumH (u : Bool) (x y z w : ℝ) (F G : Fin 2 → ℝ) :
    roll3 x y z (fun a b c => val a * val b * (val a * mask u c * F c) *
      (val b * mask u c * G c) * w) =
    x*y*blend u z (F 0*G 0*w) (F 1*G 1*w) := by
  cases u <;> simp [roll3,Fin.sum_univ_two,wt,val,mask,blend,mix] <;> ring

lemma sumT (u : Bool) (x y z w : ℝ) (F G : Fin 2 → ℝ) :
    roll3 x y z (fun a b c => (1-val a * val b) * (1-val a * mask u c * F c) *
      (1-val b * mask u c * G c) * w) =
    rest x y w (blend u z (F 0*w) (F 1*w)) (blend u z (G 0*w) (G 1*w)) := by
  cases u <;> simp [roll3,Fin.sum_univ_two,wt,val,mask,blend,mix,rest,fee] <;> ring

set_option maxHeartbeats 600000 in
theorem pay (hp : bounded p) (hg : good g) (u : Bool) {q : Die n → ℝ}
    (hq : ∀ d, d ≠ t.e → d ≠ t.f → d ≠ t.h → q d = p d) :
    let d := t.board hp hg
    let F := fun c => t.positive g c t.j
    let G := fun c => t.positive g c t.k
    avg q (allH (t.play g u)) = q t.e*q t.f*blend u (q t.h) (d.A (F 0) (G 0)) (d.A (F 1) (G 1)) ∧
    avg q (allT (t.play g u)) = rest (q t.e) (q t.f) d.S
      (blend u (q t.h) (d.U (F 0)) (d.U (F 1))) (blend u (q t.h) (d.U (G 0)) (d.U (G 1))) := by
  let d := t.board hp hg
  let F := fun c => t.positive g c t.j
  let G := fun c => t.positive g c t.k
  have hi (x : Bits (Die n)) (a b c : Fin 2) :
      t.play g u t.i (t.fill x a b c) = val a * val b := by
    simp [play_i,fill,t.ef.symm]
  have hout (l : t.Out) (x : Bits (Die n)) (a b c : Fin 2) :
      t.play g u l.val (t.fill x a b c) = g l.val x :=
    (t.play_out _ _ _ l).trans (t.exterior hg l x a b c)
  constructor
  · have step (x : Bits (Die n)) (a b c : Fin 2) :
        allH (t.play g u) (t.fill x a b c) =
          val a * val b * (val a * mask u c * F c x) * (val b * mask u c * G c x) * allH d.g x := by
      unfold allH
      rw [DiceReroute.triple_prod t.i t.j t.k t.hij t.hik t.hjk,hi,t.left_bit hg,t.right_bit hg]
      exact congrArg (_ * ·) (prod_congr rfl (fun l _ => hout l _ _ _ _))
    rw [t.expand hq]
    simp only [step]
    have he (w : Bits (Die n)) := sumH u (q t.e) (q t.f) (q t.h) (allH d.g w)
      (fun c => F c w) (fun c => G c w)
    simp only [he]
    cases u <;> simp [d,F,G,board,Board.A,avg,blend,mix,mul_sum,← sum_add_distrib] <;>
      apply sum_congr rfl <;> intros <;> ring
  · have step (x : Bits (Die n)) (a b c : Fin 2) :
        allT (t.play g u) (t.fill x a b c) =
          (1-val a * val b) * (1-val a * mask u c * F c x) *
          (1-val b * mask u c * G c x) * allT d.g x := by
      unfold allT
      rw [DiceReroute.triple_prod t.i t.j t.k t.hij t.hik t.hjk,hi,t.left_bit hg,t.right_bit hg]
      exact congrArg (_ * ·) (prod_congr rfl (fun l _ => congrArg (1-·) (hout l _ _ _ _)))
    rw [t.expand hq]
    simp only [step]
    have he (w : Bits (Die n)) := sumT u (q t.e) (q t.f) (q t.h) (allT d.g w)
      (fun c => F c w) (fun c => G c w)
    simp only [he]
    cases u <;> simp [d,F,G,board,Board.S,Board.U,avg,rest,fee,blend,mix,mul_sum,← sum_add_distrib,← sum_sub_distrib] <;>
      apply sum_congr rfl <;> intros <;> ring

private def best (p : Die n → ℝ) (g : Team n) : Prop :=
  ∀ (u : Team n) (q : Die n → ℝ), good u → bounded q →
    avg p (allH g) ≤ avg q (allH u) → avg p (allT g) ≤ avg q (allT u) →
    avg p (allH g) = avg q (allH u) ∧ avg p (allT g) = avg q (allT u)

private def rises (p : Die n → ℝ) (g : Team n) (h : Die n) :=
  ∃ q : Die n → ℝ, bounded q ∧ q h = 1 ∧ (∀ d, d ≠ h → q d = p d) ∧
    avg p (allH g) < avg q (allH g)

theorem sharp (hp : bounded p) (hg : good g) (ho : t.up g)
    (hb : best p g) (hr : rises p g t.h) (hx : p t.e ∈ interiorI) (hy : p t.f ∈ interiorI) :
    let d := t.board hp hg
    let F := fun c => t.positive g c t.j
    let G := fun c => t.positive g c t.k
    let H₀ := d.A (F 0) (G 0)
    let H₁ := d.A (F 1) (G 1)
    let P := avg p (allH g)
    let Q := avg p (allT g)
    P = p t.e*p t.f*mix (p t.h) H₀ H₁ ∧
      Q = rest (p t.e) (p t.f) d.S (mix (p t.h) (d.U (F 0)) (d.U (F 1)))
        (mix (p t.h) (d.U (G 0)) (d.U (G 1))) ∧
      mix (p t.h) H₀ H₁ < H₁ := by
  have hw := t.better hp hg ho
  have hn := hb _ _ (t.play_good hg false) hp hw.1 hw.2
  have he := t.pay hp hg false (q:=p) (fun _ _ _ _ => rfl)
  refine ⟨hn.1.trans he.1,hn.2.trans he.2,?_⟩
  obtain ⟨q,hq,ha,hq',hh⟩ := hr
  have hf := t.pay hp hg false (q:=q) (fun d _ _ h => hq' d h)
  have hlt := hh.trans_le ((t.better hq hg ho).1.trans_eq hf.1)
  rw [hn.1,he.1,hq' t.e t.eh,hq' t.f t.fh,ha] at hlt
  have h := lt_of_mul_lt_mul_left hlt (mul_nonneg hx.1.le hy.1.le)
  simpa [blend,mix] using h

theorem trials (hp : bounded p) (hg : good g) (hb : best p g) (u : Bool) :
    let d := t.board hp hg
    let F := fun c => t.positive g c t.j
    let G := fun c => t.positive g c t.k
    ∀ z, z ∈ unitI → test d.S (blend u z (d.A (F 0) (G 0)) (d.A (F 1) (G 1)))
      (blend u z (d.U (F 0)) (d.U (F 1))) (blend u z (d.U (G 0)) (d.U (G 1)))
      (avg p (allH g)) (avg p (allT g)) := by
  intro d F G z hz x y hx hy hh
  obtain ⟨q,hq,he,hf,hh',hrest⟩ :=
    DiceReroute.three_exists p _ _ _ t.ef t.eh t.fh hp hx hy hz
  obtain ⟨hH,hT⟩ := t.pay hp hg u hrest
  rw [he,hf,hh'] at hH hT
  apply hT.ge.trans
  by_contra! hlt
  exact hlt.ne (hb _ q (t.play_good hg u) hq (hh.trans_eq hH.symm) hlt.le).2

end Frame
end Panels

open Panels ThreeBit

/-- The one-rectangle test. All expectations involve only the exterior
players. No edge of the triangle is part of the test. -/
def H1 : Prop :=
  ∀ (m : ℕ) (I E : Type) [Fintype I] [Fintype E]
    (p : E → ℝ) (g : I → Fn E) (view : Option I → E → Prop) (L R : E → Prop)
    (hp : bounded p) (hg : ∀ i, bool (g i)) (hm : ∀ i, Monotone (g i))
    (hl : ∀ i, reads (view (some i)) (g i)) (hc : twice view)
    (hl' : ∀ e, L e → view none e) (hr' : ∀ e, R e → view none e)
    (hd : ∀ e, L e → R e → False),
    let d : Board I E := ⟨p,g,view,L,R,hp,hg,hm,hl,hc,hl',hr',hd⟩
    Fintype.card I = 2*m+2 → ∀ (F G : Fn E), d.valid F G →
    ∀ x y r : ℝ, x ∈ interiorI → y ∈ interiorI → r ∈ interiorI →
    r*d.U F = y*d.S → r*d.U G = x*d.S →
    let P := x*y*(r*d.A F G)
    let Q := (1-x*y*(3-x-y))*d.S
    crit m P Q → single d.S (d.A F G) (d.U F) (d.U G) P Q →
    d.pack m P Q F G

/-- The positive surplus test for two nested rectangles. The last
identity prices the high rectangle using the average rectangle. -/
def H2 : Prop :=
  ∀ (m : ℕ) (I E : Type) [Fintype I] [Fintype E]
    (p : E → ℝ) (g : I → Fn E) (view : Option I → E → Prop) (L R : E → Prop)
    (hp : bounded p) (hg : ∀ i, bool (g i)) (hm : ∀ i, Monotone (g i))
    (hl : ∀ i, reads (view (some i)) (g i)) (hc : twice view)
    (hl' : ∀ e, L e → view none e) (hr' : ∀ e, R e → view none e)
    (hd : ∀ e, L e → R e → False),
    let d : Board I E := ⟨p,g,view,L,R,hp,hg,hm,hl,hc,hl',hr',hd⟩
    Fintype.card I = 2*m+2 → ∀ (F G J K : Fn E),
    d.valid F G → d.valid J K → F ≤ J → G ≤ K →
    ∀ x y z : ℝ, x ∈ interiorI → y ∈ interiorI → z ∈ interiorI →
    let H := mix z (d.A F G) (d.A J K)
    let U := mix z (d.U F) (d.U J)
    let V := mix z (d.U G) (d.U K)
    let P := x*y*H
    let Q := rest x y d.S U V
    crit m P Q →
    competes d.S (d.A F G) (d.A J K) (d.U F) (d.U J) (d.U G) (d.U K) P Q →
    single d.S (d.A J K) (d.U J) (d.U K) P Q →
    x*U = y*V → y*V < x*y*d.S → 0 < d.A F G → H < d.A J K →
    H*(x*y*d.S - y*V + fee x y (d.U J) (d.U K)) =
      d.A J K*(x*y*d.S - y*V + fee x y U V) →
    d.pack m P Q J K

namespace Panels
variable {I E : Type} [Fintype I] [Fintype E]

lemma Board.U_nn (d : Board I E) {F : Fn E} (hf : bool F) : 0 ≤ d.U F := by
  apply DiceFinner.weighted_nonneg _ (DicePenalty.coin_nn d.hp) (fun x => F x * allT d.g x)
  intro x
  apply mul_nonneg
  · rcases hf x with h|h <;> simp [h]
  · apply prod_nonneg
    intro i _
    rcases d.hg i x with h|h <;> simp [h]

lemma fee_nn {x y U V : ℝ} (hx : x ∈ interiorI) (hy : y ∈ interiorI)
    (hu : 0 ≤ U) (hv : 0 ≤ V) : 0 ≤ fee x y U V :=
  add_nonneg (mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hy.2.le)) hu)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.2.le) hy.1.le) hv)

lemma mix_nn {z a b : ℝ} (hz : z ∈ interiorI) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mix z a b :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2.le) ha) (mul_nonneg hz.1.le hb)

theorem classify (hone : H1) (htwo : H2)
    (m : ℕ) (d : Board I E) (hc : Fintype.card I = 2*m+2)
    {F G J K : Fn E} (h₀ : d.valid F G) (h₁ : d.valid J K) (hf : F ≤ J) (hg : G ≤ K)
    {x y z : ℝ} (hx : x ∈ interiorI) (hy : y ∈ interiorI) (hz : z ∈ interiorI)
    {P Q : ℝ} (hp : crit m P Q)
    (hm : competes d.S (d.A F G) (d.A J K) (d.U F) (d.U J) (d.U G) (d.U K) P Q)
    (hs : single d.S (d.A J K) (d.U J) (d.U K) P Q)
    (ha : P = x*y*mix z (d.A F G) (d.A J K))
    (hb : Q = rest x y d.S (mix z (d.U F) (d.U J)) (mix z (d.U G) (d.U K)))
    (hlt : mix z (d.A F G) (d.A J K) < d.A J K) :
    peel (2*m+3) P Q := by
  apply d.packed hc h₁
  have hH : 0 < mix z (d.A F G) (d.A J K) :=
    pos_of_mul_pos_right (hp.1.trans_eq ha) (mul_nonneg hx.1.le hy.1.le)
  have hn := fee_nn hx hy (d.U_nn h₀.1) (d.U_nn h₀.2.1)
  have ht := fee_nn hx hy (mix_nn hz (d.U_nn h₀.1) (d.U_nn h₁.1))
    (mix_nn hz (d.U_nn h₀.2.1) (d.U_nn h₁.2.1))
  have hm' := hm
  have hs' := hs
  rw [ha,hb] at hm' hs'
  rcases alternative hx hy hz hH hlt.le rfl rfl rfl hm' hs' hn ht with
      ⟨r,hr,hr',he,ht',hh⟩|⟨hq,hu,hv,hh,he⟩
  · have hr1 : r < 1 := by
      rcases hr'.eq_or_lt with h|h
      · rw [he,h,one_mul] at hlt
        exact (lt_irrefl _ hlt).elim
      · exact h
    obtain ⟨hu,hv⟩ := hh.resolve_left hr1.ne
    have heP := ha.trans (congrArg (x*y*·) he)
    have heQ : Q = (1-x*y*(3-x-y))*d.S := by
      rw [hb,ht',hu,hv]
      unfold rest fee
      ring
    rw [heP,heQ] at hp hs ⊢
    exact hone m I E d.p d.g d.V d.L d.R d.hp d.hg d.hm d.hl d.count
      d.left d.right d.disj hc J K h₁ x y r hx hy ⟨hr,hr1⟩ hu hv hp hs
  · rw [ha,hb] at hp ⊢
    exact htwo m I E d.p d.g d.V d.L d.R d.hp d.hg d.hm d.hl d.count
      d.left d.right d.disj hc F G J K h₀ h₁ hf hg x y z hx hy hz hp hm' hs' hq hu hv hh he

namespace Frame

theorem upright (hone : H1) (htwo : H2) (m : ℕ)
    (t : Frame (2*m+3+2)) {p : Die (2*m+3+2) → ℝ} {g : Team (2*m+3+2)}
    (hp : bounded p) (hg : good g) (ho : t.up g)
    (hb : best p g) (hr : rises p g t.h)
    (hx : p t.e ∈ interiorI) (hy : p t.f ∈ interiorI) (hz : p t.h ∈ interiorI)
    (hc : crit m (avg p (allH g)) (avg p (allT g))) :
    peel (2*m+3) (avg p (allH g)) (avg p (allT g)) := by
  have hd : Fintype.card t.Out = 2*m+2 := by
    have h : Fintype.card t.Out + 3 = 2*m+3+2 :=
      DiceReroute.outside_card _ _ _ t.hij t.hik t.hjk
    omega
  have hm (i : Fin (2*m+3+2)) : t.positive g 0 i ≤ t.positive g 1 i :=
    fun _ => hg.2.2 i (t.fill_mono le_rfl (by decide : (0:Fin 2) ≤ 1))
  obtain ⟨hH,hT,hlt⟩ := t.sharp hp hg ho hb hr hx hy
  refine classify hone htwo m (t.board hp hg) hd (t.test_valid hp hg 0)
    (t.test_valid hp hg 1) (hm _) (hm _) hx hy hz hc (t.trials hp hg hb false) ?_ hH hT hlt
  intro z hz'
  have h := t.trials hp hg hb true z hz'
  simp only [blend,mix,if_true,mul_zero,zero_add] at h
  exact h

end Frame
end Panels

open Panels Panels.Frame

private def activeX {E : Type} (p : E → ℝ) (e : E) := p e ∈ Set.Ioo (0:ℝ) 1
private def fixedX {E : Type} (p : E → ℝ) (x : Bits E) (e : E) : Fin 2 :=
  if activeX p e then x e else if p e = 0 then 0 else 1
private def rev {n : ℕ} (g : Team n) : Team n := fun i x =>
  1-g i (fun d => if x d = 0 then 1 else 0)
private def revP {E : Type} (p : E → ℝ) (e : E) := 1 - p e

lemma best_rev {n : ℕ} {p : Die n → ℝ} {g : Team n} (hb : best p g) :
    best (revP p) (rev g) := by
  intro u q hu hq hH hT
  have hH' : avg (revP p) (allH (rev g)) = avg p (allT g) := DiceFlip.heads p g
  have hT' : avg (revP p) (allT (rev g)) = avg p (allH g) := DiceFlip.tails p g
  have hH'' : avg (revP q) (allH (rev u)) = avg q (allT u) := DiceFlip.heads q u
  have hT'' : avg (revP q) (allT (rev u)) = avg q (allH u) := DiceFlip.tails q u
  rw [hH'] at hH ⊢
  rw [hT'] at hT ⊢
  have h := hb (rev u) (revP q) (DiceFlip.valid_invert
    (V:=fun i (d : Die n) => i ∈ d.val) (g:=u) hu) (DiceFlip.box_q hq)
    (hT.trans_eq hH''.symm) (hH.trans_eq hT''.symm)
  exact ⟨h.2.trans hT'',h.1.trans hH''⟩

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_matching_pennies_pairwise_shared_dice_R1.H1 := by
  intro hone htwo m p g hmax _ hP hQ hZ hnc _ _ _ _ _ hcl _ hex
  obtain ⟨i,hi⟩ := hex
  obtain ⟨j,k,e,f,h,hij,hik,hjk,he,hf,hh,hs,hh'⟩ := hcl i hi
  have hne : e ≠ f := by
    intro heq
    rw [hs,heq] at hi
    simp at hi
  have hie : i ∈ e.val := by simp [he]
  have hif : i ∈ f.val := by simp [hf]
  have hih : i ∉ h.val := by simp [hh,hij,hik]
  have heh : e ≠ h := fun he' => hih (he' ▸ hie)
  have hfh : f ≠ h := fun hf' => hih (hf' ▸ hif)
  let t : Frame (2*m+3+2) := ⟨i,j,k,hij,hik,hjk,e,f,h,he,hf,hh,hne,heh,hfh⟩
  have has (d) (hd : d = e ∨ d = f) : p d ∈ interiorI := by
    have hmem : d ∈ ({e,f} : Finset _) := by simpa using hd
    rw [← hs] at hmem
    exact (mem_filter.mp (mem_filter.mp hmem).1).2
  have hx := has e (.inl rfl)
  have hy := has f (.inr rfl)
  have hz : p h ∈ interiorI := hh'
  have hp := hmax.2.1.1.1
  have hg := hmax.1
  have hc := DiceClamp.valid hg p
  have hC := DiceStrip.conflict_star hg hs
  have hw := DiceStrip.crosses hc.2.1 (DiceClamp.noCommon hp hP hQ hnc)
  have ha := DiceClamp.heads hp g
  have hb := DiceClamp.tails hp g
  have hH := hP.trans_eq ha.symm
  have hT := hQ.trans_eq hb.symm
  have hprod := hZ.1
  rw [← ha,← hb] at hprod
  have hsl := hmax.2.1.2.1 h hh'
  let c : Team (2*m+3+2) := fun l x => g l (fixedX p x)
  have vc : good c := hc
  have ac : avg p (allH c) = avg p (allH g) := ha
  have bc : avg p (allT c) = avg p (allT g) := hb
  have cc : crit m (avg p (allH c)) (avg p (allT c)) := ⟨hH,hT,hprod⟩
  have mb : best p c := by
    intro u q hu hq hu₁ hu₂
    rw [ac] at hu₁ ⊢
    rw [bc] at hu₂ ⊢
    exact hmax.2.2 u q hu hq hu₁ hu₂
  change peel (2*m+3) (avg p (allH g)) (avg p (allT g))
  rw [← ac,← bc]
  rcases hw e with ⟨w,hw',we⟩|he'
  · have hflip : avg (revP p) (allH (rev c)) = avg p (allT c) := DiceFlip.heads p c
    have hflip' : avg (revP p) (allT (rev c)) = avg p (allH c) := DiceFlip.tails p c
    have hr : rises (revP p) (rev c) h := by
      have hq := DiceOpt.move_box hp h (s:=0-p h) (by simp)
      refine ⟨_,DiceFlip.box_q hq,?_,?_,?_⟩
      · change 1-_ = (1:ℝ)
        rw [DiceOpt.move_at]
        ring
      · intro d hd
        exact congrArg (fun x : ℝ => 1-x) (DiceOpt.move_of_ne p (0-p h) hd)
      · rw [hflip,bc]
        have hs := DiceGlobal.tail_line p c h 0
        simp only [sub_zero,one_mul,zero_mul,add_zero] at hs
        have he₀ := hs.trans (DiceClamp.tail_face hp g h hh' 0)
        rw [DiceGlobal.line_tail_slope] at he₀
        have hlt := mul_pos hz.1 (neg_pos.mpr hsl.2)
        exact ((lt_add_of_pos_right _ hlt).trans_eq he₀.symm).trans_eq (DiceFlip.heads _ c).symm
    have hup : t.up (rev c) := by
      have htop : 0 < avg (revP p) (allH (rev c)) := hT.trans_eq hflip.symm
      apply DiceStrip.same_orientation (DiceStrip.conflict_invert hC)
        (DiceStrip.cross_invert (hw f)) _ (DiceStrip.heads_exist (DiceFlip.valid_invert hc).2.1 htop)
      have flipwin := DiceStrip.win_opp hw'
      rw [sub_self] at flipwin
      refine ⟨_,flipwin,?_⟩
      change (if w e = 0 then (1:Fin 2) else 0) = 1
      simp [we]
    have hv : crit m (avg (revP p) (allH (rev c))) (avg (revP p) (allT (rev c))) := by
      rw [hflip,hflip']
      exact ⟨cc.2.1,cc.1,by rw [mul_right_comm]; exact cc.2.2⟩
    have hi' {a : ℝ} (ha' : a ∈ interiorI) : 1-a ∈ interiorI :=
      ⟨sub_pos.mpr ha'.2,sub_lt_self _ ha'.1⟩
    exact DiceFlip.removable (p:=p) (g:=c) (upright hone htwo m t (p:=revP p) (g:=rev c)
      (DiceFlip.box_q hp) (DiceFlip.valid_invert hc) hup (best_rev mb) hr (hi' hx) (hi' hy) (hi' hz) hv)
  · have hr : rises p c h := by
      refine ⟨_,DiceOpt.move_box hp h (s:=1-p h) (by simp),?_,?_,?_⟩
      · rw [DiceOpt.move_at]
        ring
      · intro d hd
        exact DiceOpt.move_of_ne _ _ hd
      · rw [ac]
        have hs := DiceGlobal.head_line p c h 1
        simp only [sub_self,zero_mul,zero_add,one_mul] at hs
        have he₁ := hs.trans (DiceClamp.head_face hp g h hh' 1)
        rw [DiceGlobal.line_head_slope] at he₁
        have hlt := mul_pos (sub_pos.mpr hz.2) hsl.1
        exact (lt_add_of_pos_right _ hlt).trans_eq he₁.symm
    exact upright hone htwo m t hp vc
      (DiceStrip.same_orientation hC (hw f) he' (DiceStrip.heads_exist hc.2.1 hH))
      mb hr hx hy hz cc

end
end OMA.R_matching_pennies_pairwise_shared_dice_R1_H1_R1
