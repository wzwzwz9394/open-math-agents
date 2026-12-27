import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3

/-
Credit: @GusEllerm
This file contains a port of parts of the Lean proof of the polynomial diameter bound for alternating groups by
Matija Bucić, https://github.com/mbucic4/polynomial-diameter-palomar (commit 9834e442632fb44b1041533d8567e115e70bf31a,
folder BabaiDiameter/), licensed under the Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0. Changes: ported to
Lean 4.33.1, merged into one file, only the needed declarations kept, comments removed.
The bridge to the statement of this step at the end of the file is new.
-/
section
namespace BabaiDiameter
section
namespace ExtendTuples
theorem extend {α ι : Type*} [Fintype α] [Fintype ι] (x y : ι ↪ α) :
    ∃ p : Equiv.Perm α, ∀ i, p (x i) = y i :=
  Equiv.Perm.exists_extending_pair x y x.injective y.injective
end ExtendTuples
end
section
namespace LowDegree
open Module.End Finset
open scoped RealInnerProductSpace
noncomputable section
variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {G X Y : Type*}
abbrev Rows (X : Type*) := EuclideanSpace ℝ X
variable {V : Type*} {t s D : ℕ}
abbrev Tuple (V : Type*) (s : ℕ) := Fin s ↪ V
def onTuple (s : ℕ) (g : Equiv.Perm V) : Equiv.Perm (Tuple V s) :=
  (Equiv.refl (Fin s)).embeddingCongr g
end
end LowDegree
end
end BabaiDiameter
namespace BabaiDiameter
section
open Finset
namespace BoundaryDecay
variable {α : Type*} [DecidableEq α]
variable [Fintype α]
def fixed (w : Equiv.Perm α) := univ.filter (fun z => w z = z)
end BoundaryDecay
end
section
namespace LowDegree
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {V X G : Type*}
def uniformWeight (G : Type*) [Fintype G] (_ : G) : ℝ := (Fintype.card G : ℝ)⁻¹
theorem uniformWeight_sum [Fintype G] [Nonempty G] :
    (∑ g : G, uniformWeight G g) = 1 := by
  have h : (Fintype.card G : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  simp only [uniformWeight, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h]
variable [Fintype G] [Fintype X]
variable [Group G]
theorem onTuple_mul (D : ℕ) (g h : Equiv.Perm V) (z : Tuple V D) :
    onTuple D (g*h) z = onTuple D g (onTuple D h z) :=
  Function.Embedding.ext fun _ => rfl
theorem onTuple_one (D : ℕ) (z : Tuple V D) :
    onTuple D (1 : Equiv.Perm V) z = z :=
  Function.Embedding.ext fun _ => rfl
variable [Fintype V] [DecidableEq V]
end
end LowDegree
end
section
open Finset BoundaryDecay
namespace Conjugation
def Balanced {A B : Type*} (p : A → B) : Prop :=
  ∀ b c, ∃ e : Equiv.Perm A, ∀ a, p a = b ↔ p (e a) = c
theorem sum_balanced {A B : Type*} [Fintype A] [Fintype B] {p : A → B}
    (hp : Balanced p) (f : B → ℝ) :
    (∑ a, f (p a)) = (Fintype.card A : ℝ) * ((∑ b, f b) / (Fintype.card B : ℝ)) := by
  classical
  cases isEmpty_or_nonempty A with
  | inl h => simp
  | inr h =>
    let b₀ := p (Classical.arbitrary A)
    let c := Fintype.card {a // p a = b₀}
    have card (b : B) : Fintype.card {a // p a = b} = c := by
      obtain ⟨e, he⟩ := hp b b₀
      exact Fintype.card_congr (e.subtypeEquiv he)
    have eq (g : B → ℝ) : (∑ a, g (p a)) = (c : ℝ) * ∑ b, g b := by
      rw [← Fintype.sum_fiberwise' p g, mul_sum]
      apply sum_congr rfl
      intro b _
      rw [sum_const, card_univ, nsmul_eq_mul, card b]
    have count := eq (fun _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at count
    have hb : 0 < (Fintype.card B : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty B from ⟨b₀⟩)
    rw [eq, count, mul_assoc, ← mul_div_assoc, mul_comm (Fintype.card B : ℝ),
        mul_div_cancel_right₀ _ hb.ne']
variable {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]
def imageTuple (x : κ ↪ α) (h : Equiv.Perm α) : κ ↪ α := x.trans h.toEmbedding
omit [DecidableEq α] [DecidableEq κ] in
theorem image_balanced (x : κ ↪ α) : Balanced (imageTuple x) := by
  intro X Y
  obtain ⟨p,hp⟩ := ExtendTuples.extend X Y
  let e : Equiv.Perm (Equiv.Perm α) :=
    { toFun := fun h => h.trans p
      invFun := fun h => h.trans p.symm
      left_inv := by intro h; ext; simp
      right_inv := by intro h; ext; simp }
  refine ⟨e, fun h => ?_⟩
  constructor
  · intro he
    apply Function.Embedding.ext
    intro i
    change p (imageTuple x h i) = Y i
    rw [he, hp]
  · intro he
    apply Function.Embedding.ext
    intro i
    apply p.injective
    rw [hp]
    exact congrArg (fun z : κ ↪ α => z i) he
end Conjugation
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace WordBall
open Finset BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {W : ℕ}
def spells (S : Finset (Equiv.Perm V)) (W : ℕ) (g : Equiv.Perm V) : Prop :=
  ∃ l : List (Equiv.Perm V), (∀ a ∈ l, a ∈ S) ∧ l.length ≤ W ∧ l.prod = g
def ball (S : Finset (Equiv.Perm V)) (W : ℕ) : Finset (Equiv.Perm V) := by
  classical
  exact univ.filter (spells S W)
variable {S : Finset (Equiv.Perm V)} {a b : Equiv.Perm V}
@[simp] theorem mem_ball : a ∈ ball S W ↔ spells S W a := by
  classical
  simp [ball]
theorem one_mem (S : Finset (Equiv.Perm V)) (W : ℕ) : 1 ∈ ball S W :=
  mem_ball.mpr ⟨[],by simp⟩
theorem mul_mem {R : ℕ} (ha : a ∈ ball S W) (hb : b ∈ ball S R) :
    a*b ∈ ball S (W+R) := by
  obtain ⟨u,hu,hU,rfl⟩ := mem_ball.mp ha
  obtain ⟨v,hv,hV,rfl⟩ := mem_ball.mp hb
  refine mem_ball.mpr ⟨u ++ v, ?_, ?_, List.prod_append⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (hu c) (hv c)
  · rw [List.length_append]
    exact Nat.add_le_add hU hV
theorem inv_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W) : a⁻¹ ∈ ball S W := by
  obtain ⟨u,hu,hU,rfl⟩ := mem_ball.mp ha
  refine mem_ball.mpr ⟨(u.reverse.map fun g => g⁻¹), ?_, by simpa, ?_⟩
  · intro c hc
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hc
    exact hs g (hu g (List.mem_reverse.mp hg))
  · clear hu hU ha
    induction u with
    | nil => simp
    | cons x u ih =>
      rw [List.reverse_cons,List.map_append,List.prod_append,ih]
      simp
theorem quotient_mem (hs : ∀ g ∈ S, g⁻¹ ∈ S) (ha : a ∈ ball S W) (hb : b ∈ ball S W) :
    b⁻¹*a ∈ ball S (2*W) := by
  rw [two_mul]
  exact mul_mem (inv_mem hs hb) ha
def NoSmall (S : Finset (Equiv.Perm V)) (W : ℕ) : Prop :=
  ∀ g ∈ ball S (2*W), g ≠ 1 →
    51 * Fintype.card V < 100 * (univ.filter (fun v => g v ≠ v)).card
theorem fixed_lt (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (a b : ↥(ball S W)) (hne : a ≠ b) :
    100 * (fixed (b.val⁻¹*a.val)).card < 49 * Fintype.card V := by
  have hd : b.val⁻¹ * a.val ≠ 1 := by
    intro he
    exact hne (Subtype.ext (inv_mul_eq_one.mp he).symm)
  have hp := h _ (quotient_mem hs a.property b.property) hd
  have he := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun v => (b.val⁻¹ * a.val) v = v)
  rw [card_univ] at he
  change 51 * Fintype.card V <
    100 * (univ.filter (fun v => ¬ (b.val⁻¹ * a.val) v = v)).card at hp
  unfold fixed
  omega
end
end WordBall
end
section
namespace RestrictedQuotient
open Finset LowDegree BoundaryDecay
variable {V : Type*} [Fintype V] [DecidableEq V] {i s : ℕ}
def agreements (a b : Equiv.Perm V) := univ.filter (fun v => a v = b v)
theorem mem_agreements {a b : Equiv.Perm V} {v : V} :
    v ∈ agreements a b ↔ a v = b v := by simp [agreements]
end RestrictedQuotient
end
section
open Finset LowDegree BoundaryDecay RestrictedQuotient
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W m : ℕ}
theorem label_card (V : Type*) [Fintype V] (m : ℕ) :
    Fintype.card (Tuple V m) = (Fintype.card V).descFactorial m := by
  unfold Tuple
  rw [Fintype.card_embedding_eq,Fintype.card_fin]
theorem agreements_eq (a b : Equiv.Perm V) :
    agreements a b = fixed (b⁻¹*a) := by
  ext v
  rw [mem_agreements, fixed, mem_filter, and_iff_right (mem_univ _)]
  change a v = b v ↔ b.symm (a v) = v
  exact (b.symm_apply_eq).symm
theorem agreements_lt (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h : NoSmall S W)
    (a b : ↥(ball S W)) (hne : a ≠ b) :
    100 * (agreements a.val b.val).card < 49 * Fintype.card V := by
  rw [agreements_eq]
  exact fixed_lt hs h a b hne
end
end WordBall
end
section
open Finset LowDegree BoundaryDecay
namespace WordBall
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W m i s : ℕ}
def exponent (S : Finset (Equiv.Perm V)) (W : ℕ) : ℝ :=
  Real.log (ball S W).card / Real.log (Fintype.card V)
end
end WordBall
end
section
namespace Accuracy
open Finset LowDegree
variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
def Accurate (D : ℕ) (σ : Equiv.Perm V → ℝ) : Prop :=
  ∀ z : Tuple V D, (∑ t : Tuple V D,
    |(∑ g : Equiv.Perm V, if onTuple D g z = t then σ g else 0) -
      (Fintype.card (Tuple V D) : ℝ)⁻¹|) / 2 ≤ Real.exp (-10 * D)
end Accuracy
end
end BabaiDiameter
namespace BabaiDiameter
section
open Finset LowDegree
namespace WordBall
noncomputable section
def eta : ℝ := 1/10^12
def alpha : ℝ := eta/10^5
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W i s D : ℕ}
end
end WordBall
end
section
namespace Law
open Finset LowDegree
noncomputable section
structure Prob (V : Type*) [Fintype V] [DecidableEq V] where
  w : Equiv.Perm V → ℝ
  nonneg : ∀ g, 0 ≤ w g
  total : ∑ g, w g = 1
namespace Prob
variable {V : Type*} [Fintype V] [DecidableEq V] {p q : Prob V} {S : Finset (Equiv.Perm V)} {R T i k : ℕ} {e : ℝ}
def E (p : Prob V) (f : Equiv.Perm V → ℝ) : ℝ := ∑ g, p.w g * f g
def unif (V : Type*) [Fintype V] [DecidableEq V] : Prob V where
  w := uniformWeight _
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := uniformWeight_sum
def Supported (p : Prob V) (S : Finset (Equiv.Perm V)) (R : ℕ) : Prop :=
  ∀ g, p.w g ≠ 0 → g ∈ WordBall.ball S R
def Err (p : Prob V) (k : ℕ) (e : ℝ) : Prop :=
  ∀ x : Tuple V k, ∀ f : Tuple V k → ℝ, (∀ y, |f y| ≤ 1) →
    |p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x))| ≤ e
theorem ext (h : ∀ g, p.w g = q.w g) : p = q := by
  cases p
  cases q
  congr
  exact funext h
theorem E_const (p : Prob V) (c : ℝ) : p.E (fun _ => c) = c := by
  rw [E, ← sum_mul, p.total, one_mul]
theorem E_sub (p : Prob V) (f g : Equiv.Perm V → ℝ) :
    p.E (fun h => f h - g h) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]
theorem E_mul (p : Prob V) (c : ℝ) (f : Equiv.Perm V → ℝ) :
    p.E (fun h => c * f h) = c * p.E f := by
  unfold E
  rw [mul_sum]
  exact sum_congr rfl fun h _ => mul_left_comm _ _ _
theorem abs_E_le (p : Prob V) (f : Equiv.Perm V → ℝ) {a : ℝ}
    (hf : ∀ g, |f g| ≤ a) : |p.E f| ≤ a := by
  unfold E
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (p.E_const a).le
  refine sum_le_sum fun g _ => ?_
  rw [abs_mul, abs_of_nonneg (p.nonneg g)]
  exact mul_le_mul_of_nonneg_left (hf g) (p.nonneg g)
def thenP (p q : Prob V) : Prob V where
  w k := ∑ h, q.w h * p.w (h⁻¹ * k)
  nonneg _ := sum_nonneg fun h _ => mul_nonneg (q.nonneg h) (p.nonneg _)
  total := by
    rw [sum_comm]
    have hsum (h : Equiv.Perm V) : ∑ k, p.w (h⁻¹ * k) = 1 :=
      (Equiv.sum_comp (Equiv.mulLeft h⁻¹) p.w).trans p.total
    simp only [← mul_sum, hsum, mul_one, q.total]
theorem E_thenP (p q : Prob V) (f : Equiv.Perm V → ℝ) :
    (p.thenP q).E f = p.E (fun g => q.E (fun h => f (h*g))) := by
  simp only [E, thenP, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun g h =>
    p.w g * (q.w h * f (h * g)))]
  refine sum_congr rfl fun h _ => ?_
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft h)
  intro g
  change p.w g * (q.w h * f (h*g)) = q.w h * p.w (h⁻¹ * (h*g)) * f (h*g)
  rw [inv_mul_cancel_left]
  ac_rfl
theorem unif_thenP (p : Prob V) : (unif V).thenP p = unif V := by
  apply ext
  intro g
  simp only [thenP, unif, uniformWeight, ← sum_mul, p.total, one_mul]
theorem Supported.thenP (hp : p.Supported S R) (hq : q.Supported S T) :
    (p.thenP q).Supported S (R+T) := by
  intro k hk
  by_contra h
  apply hk
  refine sum_eq_zero fun b _ => ?_
  by_cases hb : q.w b = 0
  · rw [hb, zero_mul]
  by_cases ha : p.w (b⁻¹ * k) = 0
  · rw [ha, mul_zero]
  have hm := WordBall.mul_mem (hq b hb) (hp _ ha)
  rw [mul_inv_cancel_left, Nat.add_comm] at hm
  exact (h hm).elim
theorem Err.thenP (hp : p.Err k e) (q : Prob V) : (p.thenP q).Err k e := by
  intro x f hf
  rw [← unif_thenP q, E_thenP, E_thenP]
  simp only [onTuple_mul]
  exact hp x (fun y => q.E (fun h => f (onTuple k h y)))
    (fun _ => q.abs_E_le _ (fun _ => hf _))
theorem Err.mono (hp : p.Err k e) (hk : i ≤ k) (hn : k ≤ Fintype.card V) :
    p.Err i e := by
  intro x f hf
  let inc : Fin i ↪ Fin k :=
    ⟨fun a => ⟨a.val, Nat.lt_of_lt_of_le a.isLt hk⟩, fun _ _ h => Fin.ext (congrArg (fun t : Fin k => t.val) h)⟩
  obtain ⟨y⟩ : Nonempty (Tuple V k) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hn)
  obtain ⟨b,hb⟩ := ExtendTuples.extend (inc.trans y) x
  let z := onTuple k b y
  have he (g : Equiv.Perm V) : inc.trans (onTuple k g z) = onTuple i g x :=
    Function.Embedding.ext fun a => congrArg g (hb a)
  have h := hp z (fun t => f (inc.trans t)) (fun _ => hf _)
  simpa only [he] using h
end Prob
end
end Law
end
section
namespace Law.Prob
open Finset LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {p q : Prob V} {S : Finset (Equiv.Perm V)} {R k : ℕ} {e d : ℝ}
def imageMass (p : Prob V) (x y : Tuple V k) : ℝ :=
  ∑ g, if onTuple k g x = y then p.w g else 0
theorem E_image (p : Prob V) (x : Tuple V k) (f : Tuple V k → ℝ) :
    p.E (fun g => f (onTuple k g x)) = ∑ y, p.imageMass x y * f y := by
  simp only [imageMass, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, E]
theorem E_unif (x : Tuple V k) (f : Tuple V k → ℝ) :
    (unif V).E (fun g => f (onTuple k g x)) =
      ∑ y, (Fintype.card (Tuple V k) : ℝ)⁻¹ * f y := by
  have hu := Conjugation.sum_balanced (Conjugation.image_balanced x) f
  have hG : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [E, unif, uniformWeight, ← mul_sum]
  change (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
    (∑ g, f (Conjugation.imageTuple x g)) = _
  rw [hu, inv_mul_cancel_left₀ hG, div_eq_inv_mul]
theorem E_diff (p : Prob V) (x : Tuple V k) (f : Tuple V k → ℝ) :
    p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x)) =
    ∑ y, (p.imageMass x y - (Fintype.card (Tuple V k) : ℝ)⁻¹) * f y := by
  rw [E_image, E_unif, ← sum_sub_distrib]
  exact sum_congr rfl fun y _ => (sub_mul _ _ _).symm
theorem err_iff (p : Prob V) (k : ℕ) (e : ℝ) :
    p.Err k e ↔ ∀ x : Tuple V k,
      (∑ y : Tuple V k, |(∑ g : Equiv.Perm V, if onTuple k g x = y then p.w g else 0) -
        (Fintype.card (Tuple V k) : ℝ)⁻¹|) ≤ e := by
  constructor
  · intro hp x
    let r (y : Tuple V k) := p.imageMass x y - (Fintype.card (Tuple V k) : ℝ)⁻¹
    let f (y : Tuple V k) : ℝ := if 0 ≤ r y then 1 else -1
    have hf (y : Tuple V k) : |f y| ≤ 1 := by unfold f; split <;> simp
    have hr (y : Tuple V k) : r y * f y = |r y| := by
      unfold f
      split
      · rename_i hy
        rw [abs_of_nonneg hy, mul_one]
      · rename_i hy
        rw [abs_of_neg (lt_of_not_ge hy), mul_neg_one]
    have h := hp x f hf
    rw [E_diff] at h
    change |∑ y, r y * f y| ≤ e at h
    simp only [hr] at h
    exact (le_abs_self _).trans h
  · intro hp x f hf
    rw [E_diff]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hp x))
    refine sum_le_sum fun y _ => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf y)
theorem Err.scaled (hp : p.Err k e) (hd : 0 ≤ d) (x : Tuple V k)
    (f : Tuple V k → ℝ) (hf : ∀ y, |f y| ≤ d) :
    |p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x))| ≤ e*d := by
  rcases hd.eq_or_lt with hd | hd
  · subst d
    have hz (y) : f y = 0 := abs_eq_zero.mp (le_antisymm (hf y) (abs_nonneg _))
    simp only [hz, E_const, sub_self, abs_zero, mul_zero, le_rfl]
  · have hf' (y) : |f y / d| ≤ 1 := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
      exact hf y
    have h := hp x (fun y => f y / d) hf'
    simp only [E, ← mul_div_assoc, ← sum_div, ← sub_div, abs_div, abs_of_pos hd] at h
    exact (div_le_iff₀ hd).mp h
theorem Err.mul (hp : p.Err k e) (hq : q.Err k d) (hd : 0 ≤ d) :
    (p.thenP q).Err k (e*d) := by
  intro x f hf
  let c := ∑ y, (Fintype.card (Tuple V k) : ℝ)⁻¹ * f y
  let F (y : Tuple V k) := q.E (fun h => f (onTuple k h y))
  have hF (y) : |F y - c| ≤ d := by
    have h := hq y f hf
    rw [E_unif] at h
    exact h
  have h := hp.scaled hd x (fun y => F y - c) hF
  rw [E_sub, E_sub, E_const, E_const, sub_sub_sub_cancel_right] at h
  rw [← unif_thenP q, E_thenP, E_thenP]
  simp only [onTuple_mul]
  exact h
def reverse (p : Prob V) : Prob V where
  w g := p.w g⁻¹
  nonneg _ := p.nonneg _
  total := (Equiv.sum_comp (Equiv.inv _) p.w).trans p.total
theorem Supported.reverse (hp : p.Supported S R) (hs : ∀ g ∈ S, g⁻¹ ∈ S) :
    p.reverse.Supported S R := by
  intro g hg
  simpa only [inv_inv] using WordBall.inv_mem hs (hp g⁻¹ hg)
theorem thenP_reverse (p : Prob V) (g : Equiv.Perm V) :
    (p.thenP p.reverse).w g⁻¹ = (p.thenP p.reverse).w g := by
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  change p.w h⁻¹ * p.w (h⁻¹ * g⁻¹) =
    p.w (g * h)⁻¹ * p.w ((g * h)⁻¹ * g)
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, mul_comm]
theorem copies (hp : p.Err k e) (he : 0 ≤ e) (hb : p.Supported S R) (l : ℕ) :
    ∃ q : Prob V, q.Err k (e^(l+1)) ∧ q.Supported S ((l+1)*R) := by
  induction l with
  | zero =>
    rw [zero_add, pow_one, one_mul]
    exact ⟨p,hp,hb⟩
  | succ l ih =>
    obtain ⟨q,hq,hbq⟩ := ih
    rw [pow_succ, Nat.succ_mul]
    exact ⟨q.thenP p,hq.mul hp he,hbq.thenP hb⟩
theorem amplify (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hp : p.Err k e) (he : 0 ≤ e)
    (hb : p.Supported S R) (l : ℕ) (hl : 1 ≤ l) :
    ∃ q : Prob V, q.Err k (e^l) ∧ q.Supported S (2*l*R) ∧ ∀ g, q.w g⁻¹ = q.w g := by
  have h := copies hp he hb (l-1)
  rw [Nat.sub_add_cancel hl] at h
  obtain ⟨q,hq,hbq⟩ := h
  rw [two_mul, add_mul]
  exact ⟨q.thenP q.reverse, hq.thenP _, hbq.thenP (hbq.reverse hs), thenP_reverse q⟩
end
end Law.Prob
end
section
open Law LowDegree Finset
namespace WordBall
theorem ball_mono {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Equiv.Perm V)} {R T : ℕ} (h : R ≤ T) : ball S R ⊆ ball S T := by
  intro g hg
  obtain ⟨l,hs,hr,he⟩ := mem_ball.mp hg
  exact mem_ball.mpr ⟨l,hs,hr.trans h,he⟩
end WordBall
end
end BabaiDiameter
namespace BabaiDiameter
section
open Finset LowDegree Law Law.Prob WordBall
namespace StepBridge
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W i s : ℕ} {σ p : Prob V}
def ident (V : Type*) [Fintype V] [DecidableEq V] : Prob V where
  w g := if g = 1 then 1 else 0
  nonneg _ := by split <;> norm_num
  total := by simp
end
end StepBridge
end
section
open Finset LowDegree Law Law.Prob
namespace Law.Prob
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} {p : Prob V} {e : ℝ}
theorem accurate_iff (p : Prob V) (k : ℕ) :
    Accuracy.Accurate k p.w ↔ p.Err k (2 * Real.exp (-10 * k)) := by
  rw [err_iff]
  constructor
  · intro h x
    linarith only [h x]
  · intro h x
    linarith only [h x]
theorem Err.event (hp : p.Err k e) (x : Tuple V k) (A : Finset (Tuple V k)) :
    |(∑ g, if onTuple k g x ∈ A then p.w g else 0) -
      (A.card : ℝ) / Fintype.card (Tuple V k)| ≤ e / 2 := by
  let f := fun y : Tuple V k => if y ∈ A then (1 : ℝ) else 0
  have h := hp x (fun y => 2 * f y - 1) (by intro y; unfold f; split <;> norm_num)
  have hA : (unif V).E (fun g => f (onTuple k g x)) =
      (A.card : ℝ) / Fintype.card (Tuple V k) := by
    rw [E_unif]
    simp only [f,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,
      sum_const,nsmul_eq_mul,div_eq_mul_inv]
  have hB : p.E (fun g => f (onTuple k g x)) =
      ∑ g, if onTuple k g x ∈ A then p.w g else 0 := by
    simp only [E,f,mul_ite,mul_one,mul_zero]
  rw [E_sub,E_sub,E_const,E_const,sub_sub_sub_cancel_right,E_mul,E_mul,hA,hB,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  linarith only [h]
end Law.Prob
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Ten
noncomputable section
def threshold (L : ℝ) := Real.exp (-1000 * L^2)
end
end Ten
end
section
namespace Ten
open Finset LowDegree Law
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
theorem image_nonneg (p : Prob V) (x y : Tuple V k) : 0 ≤ p.imageMass x y := by
  refine sum_nonneg fun g _ => ?_
  split
  · exact p.nonneg _
  · exact le_rfl
theorem image_indicator (p : Prob V) (x y : Tuple V k) :
    p.imageMass x y = p.E (fun g => if onTuple k g x = y then (1 : ℝ) else 0) := by
  simp only [Prob.imageMass, Prob.E, mul_ite, mul_one, mul_zero]
theorem reverse_image (p : Prob V) (x y : Tuple V k) :
    p.reverse.imageMass x y = p.imageMass y x := by
  apply Fintype.sum_equiv (Equiv.inv _)
  intro g
  change (if onTuple k g x = y then p.w g⁻¹ else 0) =
    (if onTuple k g⁻¹ y = x then p.w g⁻¹ else 0)
  have he : onTuple k g x = y ↔ onTuple k g⁻¹ y = x := by
    constructor
    · intro h
      rw [← h, ← onTuple_mul, inv_mul_cancel, onTuple_one]
    · intro h
      rw [← h, ← onTuple_mul, mul_inv_cancel, onTuple_one]
  simp only [he]
end Ten
end
end BabaiDiameter
namespace BabaiDiameter
section
open Finset WordBall Law Law.Prob
namespace Sixteen
def Ready {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W D : ℕ) : Prop :=
  ∃ σ : Prob V, σ.Supported S W ∧ (∀ g, σ.w g⁻¹ = σ.w g) ∧ Accuracy.Accurate D σ.w
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W D R J : ℕ}
end Sixteen
end
section
namespace Sixteen
open Finset WordBall LowDegree BoundaryDecay
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
def Nine (S : Finset (Equiv.Perm V)) : Prop :=
  ∀ p q : Tuple V 9, ∃ g ∈ Subgroup.closure (S : Set (Equiv.Perm V)),
    ∀ i, g (p i) = q i
def Child (S : Finset (Equiv.Perm V)) (U : ℕ) (H lo : ℝ) : Prop :=
  ∃ (Y : Finset V) (P : Finset (Equiv.Perm ↥Y)),
    9 ≤ Y.card ∧ Y.card < Fintype.card V ∧ lo ≤ Real.log Y.card ∧
    Real.log Y.card ≤ (999/1000 : ℝ)*Real.log (Fintype.card V) ∧
    (∀ g ∈ P, g⁻¹ ∈ P) ∧ Nine P ∧ H * Real.log Y.card ≤ exponent P 1 ∧
    ∀ R : ℕ, (∀ g ∈ alternatingGroup ↥Y, g ∈ ball P R) →
      Y.card.factorial ≤ 2*(ball S (2*U*R)).card
end
end Sixteen
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Sixteen
open WordBall Real
theorem start_degree (n : ℕ) (hL : 100000000 ≤ Real.log n)
    (hll : 100000 ≤ Real.log (Real.log n)) :
    let L := Real.log n
    let D := ⌈(100/alpha)*L⌉₊
    6 ≤ D ∧ D ≤ n ∧ (D:ℝ) ≤ L^3 ∧ (D:ℝ) ≤ 10^21*L := by
  intro L D
  change 100000000 ≤ L at hL
  change 100000 ≤ log L at hll
  have hn : 0 < (n:ℝ) := by
    have hl : 0 < log n := by change 0 < L; linarith only [hL]
    by_contra! hh
    exact hl.not_ge (log_nonpos (Nat.cast_nonneg n) (hh.trans zero_le_one))
  have hL0 : 0 < L := by linarith only [hL]
  have hbig : (10:ℝ)^21 ≤ L := calc
    _ ≤ (1000:ℝ)^10 := by norm_num
    _ ≤ exp 10000 ^ 10 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 10000)) _
    _ = exp 100000 := by rw [← exp_nat_mul]; norm_num
    _ ≤ L := (le_log_iff_exp_le hL0).mp hll
  have ha : (100/alpha:ℝ) = 10^19 := by norm_num [alpha,eta]
  have hl : (100/alpha)*L ≤ (D:ℝ) := Nat.le_ceil _
  have hu : (D:ℝ) < (100/alpha)*L+1 := Nat.ceil_lt_add_one (by rw [ha]; positivity)
  rw [ha] at hl hu
  have hD : (D:ℝ) ≤ 10^21*L := by linarith only [hu,hL]
  have hD3 : (D:ℝ) ≤ L^3 := calc
    _ ≤ 10^21*L := hD
    _ ≤ L*L := mul_le_mul_of_nonneg_right hbig hL0.le
    _ = L^2 := (sq _).symm
    _ ≤ L^3 := pow_le_pow_right₀ (by linarith only [hL]) (by decide)
  refine ⟨?_,?_,hD3,hD⟩
  · exact_mod_cast (show (6:ℝ) ≤ D by linarith only [hl,hL])
  · have hlog := log_le_sub_one_of_pos (show 0 < L/4 by positivity)
    rw [log_div hL0.ne' (by norm_num)] at hlog
    apply (Nat.cast_le (α := ℝ)).mp
    refine hD3.trans ((log_le_log_iff (by positivity) hn).mp ?_)
    rw [log_pow,Nat.cast_ofNat]
    change 3*log L ≤ L
    linarith only [hlog,hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
end Sixteen
end
end BabaiDiameter
end
section
namespace BabaiDiameter
namespace Sixteen
open WordBall LowDegree Law Law.Prob Finset
def Mix {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Equiv.Perm V)) (W k : ℕ) : Prop :=
  ∃ p : Prob V, p.Supported S W ∧ ∀ x y : Tuple V k,
    1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W k : ℕ}
theorem half_test (p : Prob V) (hn : k ≤ Fintype.card V)
    (hp : ∀ x y : Tuple V k,
      1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y)
    (x : Tuple V k) (f : Tuple V k → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    |p.E (fun g => f (onTuple k g x)) - (unif V).E (fun g => f (onTuple k g x)) / 2| ≤
      1/2 := by
  let M : ℝ := Fintype.card (Tuple V k)
  let c := 1 / (2*M)
  have hM : 0 < M := by
    unfold M
    rw [label_card]
    exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hn)
  have hc : (∑ _y : Tuple V k, c) = 1/2 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    change M * (1 / (2*M)) = 1/2
    field_simp
  have htot : ∑ y, p.imageMass x y = 1 := by
    have h := p.E_image x (fun _ => 1)
    simp only [E_const, mul_one] at h
    exact h.symm
  have hu : (unif V).E (fun g => f (onTuple k g x)) / 2 = ∑ y, c * f y := by
    rw [E_unif, sum_div]
    refine sum_congr rfl fun y _ => ?_
    change M⁻¹ * f y / 2 = (1 / (2*M)) * f y
    ring
  rw [E_image, hu, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ y, (p.imageMass x y - c) := by
      refine sum_le_sum fun y _ => ?_
      have hnn : 0 ≤ p.imageMass x y - c := sub_nonneg.mpr (hp x y)
      rw [← sub_mul, abs_mul, abs_of_nonneg hnn]
      exact mul_le_of_le_one_right hnn (hf y)
    _ = _ := by rw [sum_sub_distrib, htot, hc]; norm_num
theorem two_steps (p : Prob V) (hn : k ≤ Fintype.card V)
    (hp : ∀ x y : Tuple V k, 1 / (2 * (Fintype.card (Tuple V k) : ℝ)) ≤ p.imageMass x y) :
    (p.thenP p).Err k (1/2) := by
  have he : p.Err k 1 := by
    intro x f hf
    have hr := abs_le.mp (half_test p hn hp x f hf)
    have hu := abs_le.mp ((unif V).abs_E_le (fun g => f (onTuple k g x)) (fun _ => hf _))
    exact abs_le.mpr ⟨by linarith only [hr.1,hu.2], by linarith only [hr.2,hu.1]⟩
  intro x f hf
  let c := (∑ y, (Fintype.card (Tuple V k) : ℝ)⁻¹ * f y) / 2
  let F (y : Tuple V k) := p.E (fun g => f (onTuple k g y))
  have hF (y) : |F y - c| ≤ 1/2 := by
    have h := half_test p hn hp y f hf
    rw [E_unif] at h
    exact h
  have hh := he.scaled (by norm_num : (0 : ℝ) ≤ 1/2) x (fun y => F y - c) hF
  rw [E_sub, E_sub, E_const, E_const, sub_sub_sub_cancel_right, one_mul] at hh
  rw [← unif_thenP p, E_thenP, E_thenP]
  simp only [onTuple_mul]
  exact hh
theorem bootstrap_mix (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    (hL : 100000000 ≤ Real.log (Fintype.card V)) (hk : 6 ≤ k)
    (hn : k ≤ Fintype.card V) (h : Mix S W k) : Ready S (100*k*W) k := by
  have _ := hL
  obtain ⟨p,hp,hentry⟩ := h
  obtain ⟨σ,herr,hσ,hinv⟩ := Law.Prob.amplify hs (two_steps p hn hentry)
    (by norm_num) (hp.thenP hp) (25*k) (by omega)
  rw [show 2*(25*k)*(W+W) = 100*k*W by ring] at hσ
  refine ⟨σ,hσ,hinv,(accurate_iff σ k).mpr ?_⟩
  intro x f hf
  calc
    _ ≤ (1/2 : ℝ)^(25*k) := herr x f hf
    _ ≤ Real.exp (-1/2)^(25*k) :=
      pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp (-1/2))) _
    _ ≤ Real.exp (-10 * k) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [Nat.cast_nonneg (α := ℝ) k]
    _ ≤ 2 * Real.exp (-10 * k) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)
end Sixteen
end BabaiDiameter
namespace BabaiDiameter
namespace Sixteen
open WordBall LowDegree Law Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {k : ℕ}
theorem short_path (hs : ∀ g ∈ S, g⁻¹ ∈ S) (x : Tuple V k) (g : Equiv.Perm V)
    (hg : g ∈ Subgroup.closure (S : Set (Equiv.Perm V))) :
    ∃ b ∈ ball S (Fintype.card (Tuple V k)), onTuple k b x = onTuple k g x := by
  let N := Fintype.card (Tuple V k)
  let C (r : ℕ) := (ball S r).image fun b => onTuple k b x
  have hx (r : ℕ) : x ∈ C r := mem_image.mpr ⟨1,one_mem S r,onTuple_one k x⟩
  have hfix : ∃ r < N, C (r+1) ⊆ C r := by
    by_contra! h
    have hcard (r : ℕ) (hr : r ≤ N) : r < (C r).card := by
      induction r with
      | zero => exact card_pos.mpr ⟨x,hx 0⟩
      | succ r ih =>
        have hlt : (C r).card < (C (r+1)).card :=
          card_lt_card ⟨image_mono _ (ball_mono (Nat.le_succ _)),h r hr⟩
        exact lt_of_le_of_lt (ih (Nat.le_of_succ_le hr)) hlt
    exact (hcard N le_rfl).not_ge (card_le_univ _)
  obtain ⟨r,hr,hstable⟩ := hfix
  have hstep (a : Equiv.Perm V) (ha : a ∈ S) (z : Tuple V k) (hz : z ∈ C r) :
      onTuple k a z ∈ C r := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have ha' : a ∈ ball S 1 := mem_ball.mpr ⟨[a],by simp [ha]⟩
    apply hstable
    refine mem_image.mpr ⟨a*b,?_,onTuple_mul _ _ _ _⟩
    rw [Nat.add_comm]
    exact WordBall.mul_mem ha' hb
  have hreach : ∀ z, z ∈ C r ↔ onTuple k g z ∈ C r := by
    refine Subgroup.closure_induction
      (p := fun a _ => ∀ z, z ∈ C r ↔ onTuple k a z ∈ C r) ?_ ?_ ?_ ?_ hg
    · intro a ha z
      refine ⟨hstep a ha z,fun hz => ?_⟩
      simpa only [← onTuple_mul, inv_mul_cancel, onTuple_one] using hstep a⁻¹ (hs a ha) _ hz
    · intro z
      rw [onTuple_one]
    · intro a b _ _ h₁ h₂ z
      rw [onTuple_mul]
      exact (h₂ z).trans (h₁ _)
    · intro a _ h₁ z
      simpa only [← onTuple_mul,mul_inv_cancel,onTuple_one] using (h₁ (onTuple k a⁻¹ z)).symm
  obtain ⟨b,hb,he⟩ := mem_image.mp ((hreach x).mp (hx r))
  exact ⟨b,ball_mono hr.le hb,he⟩
theorem nine_reach (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 9 ≤ Fintype.card V) (h : Nine S)
    (hk : k ≤ 9) (x y : Tuple V k) :
    ∃ b ∈ ball S (Fintype.card (Tuple V k)), onTuple k b x = y := by
  obtain ⟨z⟩ : Nonempty (Tuple V 9) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hn)
  let i : Fin k ↪ Fin 9 := Fin.castLEEmb hk
  obtain ⟨a,ha⟩ := ExtendTuples.extend (i.trans z) x
  obtain ⟨b,hb⟩ := ExtendTuples.extend (i.trans z) y
  obtain ⟨g,hg,he⟩ := h (onTuple 9 a z) (onTuple 9 b z)
  obtain ⟨c,hc,he'⟩ := short_path hs x g hg
  refine ⟨c,hc,he'.trans (Function.Embedding.ext fun j => ?_)⟩
  change g (x j) = y j
  rw [← ha j,← hb j]
  exact he (i j)
theorem pair_law (R : ℕ) [Nonempty (Tuple V k)]
    (ht : ∀ x y : Tuple V k, ∃ b ∈ ball S R, onTuple k b x = y) :
    ∃ q : Prob V, q.Supported S R ∧ ∀ x y : Tuple V k,
      1 / (Fintype.card (Tuple V k) : ℝ)^2 ≤ q.imageMass x y := by
  choose f hmem hact using ht
  let B := (univ : Finset (Tuple V k × Tuple V k)).image fun z => f z.1 z.2
  have hf (x y : Tuple V k) : f x y ∈ B := mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩
  have hc : 0 < B.card := by
    obtain ⟨x⟩ : Nonempty (Tuple V k) := inferInstance
    exact card_pos.mpr ⟨_,hf x x⟩
  have hu : B.card ≤ Fintype.card (Tuple V k)^2 := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,pow_two]
  let q : Prob V :=
    { w := fun g => if g ∈ B then (B.card : ℝ)⁻¹ else 0
      nonneg := fun g => by split <;> positivity
      total := by
        rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
          mul_inv_cancel₀ (by positivity)] }
  refine ⟨q,?_,?_⟩
  · intro g hg
    have hg' : g ∈ B := by by_contra h; simp [q,h] at hg
    obtain ⟨z,_,rfl⟩ := mem_image.mp hg'
    exact hmem _ _
  · intro x y
    unfold Prob.imageMass
    refine le_trans ?_ (single_le_sum (f := fun g => if onTuple k g x = y then q.w g else 0)
      (fun g _ => ite_nonneg (q.nonneg g) le_rfl) (mem_univ (f x y)))
    rw [if_pos (hact x y)]
    change _ ≤ if f x y ∈ B then (B.card : ℝ)⁻¹ else 0
    rw [if_pos (hf x y),← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu)
lemma row_sum (p : Prob V) (x : Tuple V k) :
    ∑ y, p.imageMass x y = 1 := by
  simpa only [Prob.E_const,mul_one] using (p.E_image x (fun _ => 1)).symm
lemma row_product (p q : Prob V) (x y : Tuple V k) :
    (p.thenP q.reverse).imageMass x y = ∑ z, p.imageMass x z * q.imageMass y z := by
  have h (z : Tuple V k) :
      q.reverse.E (fun g => if onTuple k g z = y then (1 : ℝ) else 0) = q.imageMass y z :=
    (Ten.image_indicator q.reverse z y).symm.trans (Ten.reverse_image q z y)
  rw [Ten.image_indicator,Prob.E_thenP]
  simp only [onTuple_mul,h]
  exact p.E_image x (q.imageMass y)
theorem increase {X : Type*} [Fintype X] [Nonempty X]
    (p q : X → ℝ) (hp : ∑ z, p z = 1) (hq : ∑ z, q z = 1)
    (j : ℕ) (hj : j ≤ Fintype.card X)
    (hp' : ∀ z, (j : ℝ)/(2*(Fintype.card X : ℝ)^2) ≤ p z)
    (hq' : ∀ z, 1/(Fintype.card X : ℝ)^2 ≤ q z) :
    ((j : ℝ)+1)/(2*(Fintype.card X : ℝ)^2) ≤ ∑ z, p z * q z := by
  let N := (Fintype.card X : ℝ)
  let a := (j : ℝ)/(2*N^2)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hle : (j : ℝ) ≤ N := Nat.cast_le.mpr hj
  have hhalf : 1/2 ≤ 1 - N*a := by
    unfold a
    field_simp
    linarith only [hle]
  calc
    _ = (1/2)*(1/N^2) + a := by unfold a N; ring
    _ ≤ (1 - N*a)*(1/N^2) + a :=
      add_le_add (mul_le_mul_of_nonneg_right hhalf (by positivity)) le_rfl
    _ = ∑ z, ((p z - a)*(1/N^2) + a*q z) := by
      rw [sum_add_distrib,← sum_mul,← mul_sum,sum_sub_distrib,hp,hq,
        sum_const,card_univ,nsmul_eq_mul,mul_one]
    _ ≤ _ := by
      refine sum_le_sum fun z _ => ?_
      have h := mul_le_mul_of_nonneg_left (hq' z) (sub_nonneg.mpr (hp' z))
      exact (add_le_add h (le_refl (a*q z))).trans_eq (by unfold a N; ring)
theorem repeat_law [Nonempty (Tuple V k)] (hs : ∀ g ∈ S, g⁻¹ ∈ S)
    {R : ℕ} (q : Prob V) (hsupp : q.Supported S R)
    (hq : ∀ x y : Tuple V k, 1 / (Fintype.card (Tuple V k) : ℝ)^2 ≤ q.imageMass x y)
    (j : ℕ) (hj : j ≤ Fintype.card (Tuple V k)) :
    ∃ p : Prob V, p.Supported S (j*R) ∧ ∀ x y : Tuple V k,
      (j : ℝ) / (2 * (Fintype.card (Tuple V k) : ℝ)^2) ≤ p.imageMass x y := by
  induction j with
  | zero =>
    refine ⟨StepBridge.ident V,?_,?_⟩
    · intro g hg
      have h : g = 1 := by by_contra h; simp [StepBridge.ident,h] at hg
      rw [h]
      exact one_mem _ _
    · intro x y
      rw [Nat.cast_zero,zero_div]
      exact Ten.image_nonneg _ x y
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    obtain ⟨p,hp,hp'⟩ := ih hj'
    rw [Nat.succ_mul]
    refine ⟨p.thenP q.reverse,hp.thenP (hsupp.reverse hs),fun x y => ?_⟩
    rw [row_product,Nat.cast_succ]
    exact increase _ _ (row_sum p x) (row_sum q y) j hj' (hp' x) (hq y)
theorem six_mix (hs : ∀ g ∈ S, g⁻¹ ∈ S) (hn : 9 ≤ Fintype.card V) :
    Nine S → ∃ p : Prob V, p.Supported S ((Fintype.card V)^30) ∧ ∀ x y : Tuple V 6,
      1 / (2 * (Fintype.card (Tuple V 6) : ℝ)) ≤ p.imageMass x y := by
  intro h
  let N := Fintype.card (Tuple V 6)
  let : Nonempty (Tuple V 6) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  have hN : N ≤ (Fintype.card V)^6 := by
    have hu := Fintype.card_le_of_injective (fun x : Tuple V 6 => (x : Fin 6 → V))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
    rwa [Fintype.card_fun,Fintype.card_fin] at hu
  obtain ⟨q,hq,hq'⟩ := pair_law N (nine_reach hs hn h (by decide : 6 ≤ 9))
  obtain ⟨p,hp,hp'⟩ := repeat_law hs q hq hq' N le_rfl
  have hr : N*N ≤ (Fintype.card V)^30 := by
    refine (Nat.mul_le_mul hN hN).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨p,fun g hg => ball_mono hr (hp g hg),fun x y => ?_⟩
  refine le_of_eq_of_le ?_ (hp' x y)
  have hn' : 0 < (Fintype.card (Tuple V 6) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  unfold N
  field_simp
end Sixteen
end BabaiDiameter
namespace BabaiDiameter
section
namespace Five
open Finset WordBall LowDegree Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {k j : ℕ}
def bit {X : Type*} [DecidableEq X] (E : Finset X) (x : X) : ℝ :=
  if x ∈ E then 1 else 0
def changeSum (E : Finset (Tuple V k)) (g : Equiv.Perm V) : ℝ :=
  ∑ x, |bit E x - bit E (onTuple k g x)|
def boundary (p : Prob V) (E : Finset (Tuple V k)) : ℝ := p.E (changeSum E)
def Close (p : Prob V) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ x y : Tuple V k, |(Fintype.card (Tuple V k):ℝ)*p.imageMass x y - 1| ≤ ε
def Strong (p : Prob V) (k : ℕ) : Prop :=
  ∀ j ≤ k, Close p j ((Fintype.card V:ℝ)^(-100:ℝ))
def Separated (p : Prob V) : Prop :=
  ∀ a b : Equiv.Perm V, p.w a ≠ 0 → p.w b ≠ 0 → a ≠ b →
    5 * (univ.filter (fun x => a x = b x)).card < 3 * Fintype.card V
def ballLaw (S : Finset (Equiv.Perm V)) (W : ℕ) : Prob V where
  w g := if g ∈ ball S W then ((ball S W).card:ℝ)⁻¹ else 0
  nonneg _ := by split <;> positivity
  total := by
    have he : ((ball S W).card:ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem S W⟩)).ne'
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_inv_cancel₀ he]
end
end Five
end
section
namespace Five
open Finset WordBall LowDegree Law
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {j s : ℕ}
def blend (p q : Prob V) : Prob V where
  w g := (p.w g + q.w g) / 2
  nonneg g := div_nonneg (add_nonneg (p.nonneg _) (q.nonneg _)) (by norm_num)
  total := by rw [← sum_div,sum_add_distrib,p.total,q.total]; norm_num
lemma blend_support {S : Finset (Equiv.Perm V)} {p q : Prob V} {W : ℕ}
    (hp : p.Supported S W) (hq : q.Supported S W) : (blend p q).Supported S W := by
  intro g hg
  by_cases he : p.w g = 0
  · refine hq g (fun h => hg ?_)
    simp [blend,he,h]
  · exact hp g he
lemma blend_boundary (p q : Prob V) (E : Finset (Tuple V s)) :
    boundary p E + boundary q E = 2*boundary (blend p q) E := by
  unfold boundary Prob.E
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  change p.w g * _ + q.w g * _ = 2*((p.w g+q.w g)/2 * _)
  ring
lemma boundary_nonneg (p : Prob V) (E : Finset (Tuple V s)) : 0 ≤ boundary p E :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (sum_nonneg fun _ _ => abs_nonneg _)
end
end Five
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Five
open WordBall Law LowDegree Sixteen Finset
lemma inverse_decay (n K k : ℕ) (hL : 100000000 ≤ Real.log n)
    (hk : (k:ℝ) ≤ Real.log n ^ 3 + 1)
    (hK : 0 < K) (hK' : K ≤ n^k) :
    Real.exp (-(Real.log n)^5/2) * K ≤ (n:ℝ)^(-100:ℝ) := by
  let L := Real.log n
  change 100000000 ≤ L at hL
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg n)
    unfold L at hL
    rw [hz,Real.log_zero] at hL
    norm_num at hL
  have hp : 1 ≤ L := by linarith only [hL]
  have h₄ : L ≤ L^4 := by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 4)
  have h₅ : 100000000*L^4 ≤ L^5 := by
    rw [show L^5 = L*L^4 by ring]
    exact mul_le_mul_of_nonneg_right hL (by positivity)
  have hlg := Real.log_le_log (Nat.cast_pos.mpr hK) (Nat.cast_le (α:=ℝ) |>.mpr hK')
  rw [Nat.cast_pow,Real.log_pow] at hlg
  have hkl : Real.log K ≤ (L^3+1)*L := hlg.trans (mul_le_mul_of_nonneg_right hk (by linarith only [hp]))
  rw [Real.rpow_def_of_pos hn, ← Real.exp_log (Nat.cast_pos (α:=ℝ) |>.mpr hK),
    ← Real.exp_add,Real.exp_le_exp]
  change -L^5/2 + Real.log K ≤ L * -100
  linarith only [hkl,h₄,h₅,hp]
lemma tuple_bound (V : Type*) [Fintype V] (k : ℕ) :
    Fintype.card (Tuple V k) ≤ (Fintype.card V)^k := by
  have hu := Fintype.card_le_of_injective (fun x : Tuple V k => (x : Fin k → V))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  rwa [Fintype.card_fun,Fintype.card_fin] at hu
lemma amp_radius (L : ℝ) (hL : 100000000 ≤ L) (W : ℕ) :
    2 * ⌈L^5⌉₊ * (W+W) ≤ ⌊(W:ℝ)*L^10⌋₊ := by
  have hp : 1 ≤ L := by linarith only [hL]
  have hu : 8 ≤ L^5 :=
    le_trans (by linarith only [hL] : 8 ≤ L)
      (by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 5))
  have hc : (⌈L^5⌉₊ : ℝ) ≤ 2*L^5 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^5)).le.trans (by linarith only [hu])
  apply Nat.le_floor
  push_cast
  calc
    _ = (W:ℝ)*(4*⌈L^5⌉₊) := by ring
    _ ≤ (W:ℝ)*(L^5*L^5) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (by linarith only [hc] : 4*(⌈L^5⌉₊:ℝ) ≤ 8*L^5).trans
        (mul_le_mul_of_nonneg_right hu (by positivity))
    _ = _ := by rw [← pow_add]
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W k : ℕ}
theorem amplify_five (hs : ∀ g∈S, g⁻¹∈S) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hk : (k:ℝ) ≤ Real.log (Fintype.card V)^3) (hkn : k ≤ Fintype.card V)
    (h : Mix S W k) :
    ∃ p : Prob V, p.Supported S ⌊(W:ℝ)*Real.log (Fintype.card V)^10⌋₊ ∧ Strong p k := by
  let n := Fintype.card V
  let L := Real.log n
  let t := ⌈L^5⌉₊
  have hL' : 100000000 ≤ L := hL
  have ht : L^5 ≤ (t:ℝ) := Nat.le_ceil _
  have ht' : 1 ≤ t := by
    exact_mod_cast ((one_le_pow₀ (by linarith only [hL'] : 1 ≤ L) (n:=5)).trans ht)
  obtain ⟨p,hp,hm⟩ := h
  obtain ⟨u,hu,hsupp,_⟩ := Prob.amplify hs (two_steps p hkn hm)
    (by norm_num) (hp.thenP hp) t ht'
  refine ⟨u,fun g hg => ball_mono (amp_radius L hL W) (hsupp g hg), fun j hj x y => ?_⟩
  let K := Fintype.card (Tuple V j)
  have hK : 0 < K := Fintype.card_pos_iff.mpr ⟨x⟩
  have hK' : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  have hj' : (j:ℝ) ≤ L^3+1 :=
    (Nat.cast_le.mpr hj).trans (le_trans hk (by change L^3 ≤ _; linarith))
  have he : (1/2:ℝ)^t/2 ≤ Real.exp (-L^5/2) := by
    calc
      _ ≤ (1/2:ℝ)^t := by linarith only [show 0 ≤ (1/2:ℝ)^t by positivity]
      _ ≤ Real.exp (-1/2)^t :=
        pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) (Real.add_one_le_exp (-1/2))) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp]
        linarith only [ht]
  have herr := (hu.mono hj hkn).event x {y}
  simp only [mem_singleton,card_singleton,Nat.cast_one] at herr
  change |u.imageMass x y - 1/(K:ℝ)| ≤ _ at herr
  have hb := (mul_le_mul_of_nonneg_left (herr.trans he) hK'.le).trans
    (by rw [mul_comm]; exact inverse_decay n K j hL hj' hK (tuple_bound V j) :
      (K:ℝ)*Real.exp (-L^5/2) ≤ (n:ℝ)^(-100:ℝ))
  rw [← abs_of_pos hK', ← abs_mul,mul_sub,mul_one_div,abs_of_pos hK',div_self hK'.ne'] at hb
  exact hb
end Five
end
section
namespace Five
open Finset LowDegree Law
noncomputable section
lemma median_exists {X : Type*} [Fintype X] (f : X → ℝ) :
    ∃ m : ℝ, 2*(univ.filter (fun x => m < f x)).card ≤ Fintype.card X ∧
      2*(univ.filter (fun x => f x < m)).card ≤ Fintype.card X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0, by simp, by simp⟩
  | inr h =>
    let U (z : X) := univ.filter fun x => f z < f x
    let A := univ.filter fun z => 2*(U z).card ≤ Fintype.card X
    have hA : A.Nonempty := by
      obtain ⟨w,hw,hmax⟩ := univ.exists_max_image f univ_nonempty
      have he : U w = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        (mem_filter.mp hx).2.not_ge (hmax x (mem_univ _))
      exact ⟨w,mem_filter.mpr ⟨hw,by simp [he]⟩⟩
    obtain ⟨v,hv,hmin⟩ := A.exists_min_image f hA
    refine ⟨f v,(mem_filter.mp hv).2,?_⟩
    let B := univ.filter fun x => f x < f v
    change 2*B.card ≤ _
    by_cases hb : B.Nonempty
    · obtain ⟨y,hy,hymax⟩ := B.exists_max_image f hb
      have hlt : Fintype.card X < 2*(U y).card :=
        lt_of_not_ge fun hle => (mem_filter.mp hy).2.not_ge
          (hmin y (mem_filter.mpr ⟨mem_univ _,hle⟩))
      have hd : Disjoint B (U y) := disjoint_left.mpr fun x hx hx' =>
        (mem_filter.mp hx').2.not_ge (hymax x hx)
      have hu := card_le_univ (B ∪ U y)
      rw [card_union_of_disjoint hd] at hu
      omega
    · rw [not_nonempty_iff_eq_empty.mp hb]
      simp
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
def variation (p : Prob V) (f : Tuple V k → ℝ) : ℝ :=
  p.E fun g => ∑ x, |f x - f (onTuple k g x)|
def energy (p : Prob V) (f : Tuple V k → ℝ) : ℝ :=
  p.E fun g => ∑ x, (f x - f (onTuple k g x))^2
lemma peel (a b t u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : (a = 0 ∧ u = 0) ∨ (t ≤ a ∧ u = 1))
    (hv : (b = 0 ∧ v = 0) ∨ (t ≤ b ∧ v = 1)) :
    |a-b| = |(a-t*u)-(b-t*v)| + t*|u-v| := by
  rcases hu with ⟨rfl,rfl⟩ | ⟨ha',rfl⟩ <;> rcases hv with ⟨rfl,rfl⟩ | ⟨hb',rfl⟩
  · simp
  · simp [abs_of_nonneg hb,abs_of_nonpos (sub_nonpos.mpr hb')]
  · simp [abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr ha')]
  · rw [show (a-t*1)-(b-t*1) = a-b by ring]
    simp
theorem coarea (p : Prob V) (φ : ℝ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : 2*(univ.filter (fun x => 0 < f x)).card ≤ Fintype.card (Tuple V k)) :
    φ*(∑ x, f x) ≤ variation p f := by
  let E := univ.filter fun x => 0 < f x
  by_cases hE : E.Nonempty
  · obtain ⟨w,hw,hmin⟩ := E.exists_min_image f hE
    have hw' : 0 < f w := (mem_filter.mp hw).2
    let r (x : Tuple V k) := f x - f w * bit E x
    have hspl (x : Tuple V k) : (f x = 0 ∧ bit E x = 0) ∨
        (f w ≤ f x ∧ bit E x = 1) := by
      by_cases hx : x ∈ E
      · exact Or.inr ⟨hmin x hx,by simp [bit,hx]⟩
      · exact Or.inl ⟨le_antisymm (le_of_not_gt fun h =>
          hx (mem_filter.mpr ⟨mem_univ _,h⟩)) (hf x),by simp [bit,hx]⟩
    have hr (x : Tuple V k) : 0 ≤ r x := by
      unfold r
      rcases hspl x with ⟨he,hb'⟩ | ⟨hle,hb'⟩
      · simp [he,hb']
      · simpa [hb'] using sub_nonneg.mpr hle
    have hlt : (univ.filter (fun x => 0 < r x)).card < E.card := by
      apply card_lt_card
      constructor
      · intro x hx
        refine mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 ?_⟩
        exact sub_le_self _ (mul_nonneg hw'.le (by unfold bit; split <;> norm_num))
      · intro hh
        have h := (mem_filter.mp (hh hw)).2
        simp [r,bit,hw] at h
    have hrec := coarea p φ hb r hr ((Nat.mul_le_mul_left 2 hlt.le).trans hs)
    have he : variation p f = variation p r + f w * boundary p E := by
      unfold variation boundary changeSum Prob.E
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [mul_left_comm (f w),← mul_add]
      congr 1
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => peel _ _ _ _ _ (hf x) (hf _) (hspl x) (hspl _)
    have hbit : ∑ x, bit E x = (E.card:ℝ) := by
      simp only [bit,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    have hr' : ∑ x, r x = ∑ x, f x - f w * E.card := by
      unfold r
      rw [sum_sub_distrib,← mul_sum,hbit]
    rw [hr'] at hrec
    rw [he]
    linarith only [hrec,mul_le_mul_of_nonneg_left (hb E hs) hw'.le]
  · have hzero : f = fun _ => 0 := by
      funext x
      exact le_antisymm (le_of_not_gt fun hx => hE ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩) (hf x)
    simp [hzero,variation,Prob.E]
termination_by (univ.filter (fun x => 0 < f x)).card
decreasing_by exact hlt
lemma young_square (φ a b : ℝ) :
    φ * |a^2-b^2| ≤ 2*(a-b)^2 + (φ^2/4)*(a^2+b^2) := by
  rcases le_total 0 (a^2-b^2) with h | h
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg (4*(a-b)-φ*(a+b)),sq_nonneg (φ*(a-b))]
  · rw [abs_of_nonpos h]
    linarith only [sq_nonneg (4*(a-b)+φ*(a+b)),sq_nonneg (φ*(a-b))]
lemma weighted (p : Prob V) {a b : Equiv.Perm V → ℝ} (h : ∀ g, a g ≤ b g) :
    p.E a ≤ p.E b :=
  sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (p.nonneg g)
lemma linear (p : Prob V) (a b : Equiv.Perm V → ℝ) :
    p.E (fun g => a g + b g) = p.E a + p.E b := by
  simp only [Prob.E,mul_add,sum_add_distrib]
lemma supported_gap (p : Prob V) (φ : ℝ) (hφ : 0 < φ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : 2*(univ.filter (fun x => 0 < f x)).card ≤ Fintype.card (Tuple V k)) :
    φ^2*(∑ x, (f x)^2) ≤ 4 * energy p f := by
  have hs' : univ.filter (fun x => 0 < (f x)^2) = univ.filter (fun x => 0 < f x) := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => lt_of_le_of_ne (hf x) (fun he => by rw [← he] at h; norm_num at h),
      fun h => pow_pos h _⟩
  have h := coarea p φ hb (fun x => (f x)^2) (fun x => sq_nonneg _) (by rwa [hs'])
  have hstep (g : Equiv.Perm V) :
      φ*(∑ x, |(f x)^2-(f (onTuple k g x))^2|) ≤
        2*(∑ x, (f x-f (onTuple k g x))^2) + φ^2/2*(∑ x, (f x)^2) := by
    have hu := sum_le_sum (s:=univ) fun x _ => young_square φ (f x) (f (onTuple k g x))
    have he : (∑ x, (f (onTuple k g x))^2) = ∑ x, (f x)^2 :=
      Equiv.sum_comp (onTuple k g) (fun x => (f x)^2)
    rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,he] at hu
    linarith only [hu]
  have hupper := weighted p hstep
  rw [Prob.E_mul,linear,Prob.E_mul,Prob.E_const] at hupper
  unfold variation at h
  unfold energy
  linarith only [hupper,mul_le_mul_of_nonneg_left h hφ.le]
lemma split_energy (a b m : ℝ) :
    (max (a-m) 0-max (b-m) 0)^2 + (max (m-a) 0-max (m-b) 0)^2 ≤ (a-b)^2 := by
  rcases le_total a m with ha | ha <;> rcases le_total b m with hb | hb
  · rw [max_eq_right (sub_nonpos.mpr ha),max_eq_right (sub_nonpos.mpr hb),
      max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr hb)]
    exact le_of_eq (by ring)
  · rw [max_eq_right (sub_nonpos.mpr ha),max_eq_left (sub_nonneg.mpr hb),
      max_eq_left (sub_nonneg.mpr ha),max_eq_right (sub_nonpos.mpr hb)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · rw [max_eq_left (sub_nonneg.mpr ha),max_eq_right (sub_nonpos.mpr hb),
      max_eq_right (sub_nonpos.mpr ha),max_eq_left (sub_nonneg.mpr hb)]
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · rw [max_eq_left (sub_nonneg.mpr ha),max_eq_left (sub_nonneg.mpr hb),
      max_eq_right (sub_nonpos.mpr ha),max_eq_right (sub_nonpos.mpr hb)]
    exact le_of_eq (by ring)
theorem poincare (p : Prob V) (φ : ℝ) (hφ : 0 < φ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∑ x, f x = 0) :
    φ^2*(∑ x, (f x)^2) ≤ 4 * energy p f := by
  obtain ⟨m,hu,hv⟩ := median_exists f
  let u (x : Tuple V k) := max (f x-m) 0
  let v (x : Tuple V k) := max (m-f x) 0
  have hu' := supported_gap p φ hφ hb u (fun _ => le_max_right _ _)
    (by simpa [u,lt_max_iff] using hu)
  have hv' := supported_gap p φ hφ hb v (fun _ => le_max_right _ _)
    (by simpa [v,lt_max_iff] using hv)
  have hm : (∑ x, (f x)^2) ≤ (∑ x, (u x)^2) + (∑ x, (v x)^2) := by
    have he (x : Tuple V k) : (u x)^2 + (v x)^2 = (f x)^2-2*m*f x+m^2 := by
      unfold u v
      rcases le_total (f x) m with h | h
      · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
        ring
    rw [← sum_add_distrib]
    simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,hf,mul_zero,sub_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  have he : energy p u + energy p v ≤ energy p f := by
    unfold energy
    rw [← linear]
    apply weighted
    intro g
    rw [← sum_add_distrib]
    exact sum_le_sum fun x _ => split_energy (f x) (f (onTuple k g x)) m
  linarith only [hu',hv',he,mul_le_mul_of_nonneg_left hm (sq_nonneg φ)]
lemma lazy_entry (p : Prob V) (a : ℝ) (G : Equiv.Perm V → ℝ) :
    4*((a+p.E G)/2)^2 + p.E (fun g => (a-G g)^2) ≤
      2*a^2+2*p.E (fun g => (G g)^2) := by
  let m := p.E G
  have h (g : Equiv.Perm V) :
      4*((a+m)/2)^2 + (a-G g)^2 + 2*(a+m)*(G g-m) ≤
      2*a^2+2*(G g)^2 := by
    linarith only [sq_nonneg (G g-m)]
  have hu := weighted p h
  rw [linear,linear,Prob.E_const,Prob.E_mul,Prob.E_sub,Prob.E_const,
    linear,Prob.E_const,Prob.E_mul] at hu
  unfold m at hu
  rwa [sub_self,mul_zero,add_zero] at hu
lemma sum_expected {X : Type*} [Fintype X] (p : Prob V)
    (f : X → Equiv.Perm V → ℝ) :
    (∑ x, p.E (fun g => f x g)) = p.E (fun g => ∑ x, f x g) := by
  simp only [Prob.E,mul_sum]
  rw [sum_comm]
theorem gap (p : Prob V) (φ : ℝ) (hφ : 0 < φ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∑ x, f x = 0) :
    (∑ x, ((f x + p.E (fun g => f (onTuple k g x)))/2)^2) ≤
      (1-φ^2/100)*(∑ x, (f x)^2) := by
  have h := sum_le_sum (s:=univ) fun x _ =>
    lazy_entry p (f x) (fun g => f (onTuple k g x))
  have hi (g : Equiv.Perm V) :
      (∑ x, (f (onTuple k g x))^2) = ∑ x, (f x)^2 :=
    Equiv.sum_comp (onTuple k g) (fun x => (f x)^2)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_expected,sum_expected] at h
  simp only [hi,Prob.E_const] at h
  have he := poincare p φ hφ hb f hf
  unfold energy at he
  have hp : 0 ≤ φ^2 * (∑ x, (f x)^2) :=
    mul_nonneg (sq_nonneg φ) (sum_nonneg fun _ _ => sq_nonneg _)
  linarith only [h,he,hp]
end
end Five
end
section
namespace Five
open Finset LowDegree WordBall Law Sixteen
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W R k : ℕ} {p : Prob V}
def pause (p : Prob V) : Prob V where
  w g := (p.w g + (StepBridge.ident V).w g)/2
  nonneg g := div_nonneg (add_nonneg (p.nonneg g) ((StepBridge.ident V).nonneg g))
    (by norm_num)
  total := by rw [← sum_div,sum_add_distrib,p.total,(StepBridge.ident V).total]; norm_num
lemma pause_support (hp : p.Supported S R) : (pause p).Supported S R := by
  intro g hg
  by_cases he : g = 1
  · rw [he]
    exact WordBall.one_mem S R
  apply hp g
  intro hw
  exact hg (by simp [pause,StepBridge.ident,he,hw])
lemma pause_mean (p : Prob V) (f : Equiv.Perm V → ℝ) :
    (pause p).E f = (f 1 + p.E f)/2 := by
  simp only [Prob.E,pause,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib]
  simp [StepBridge.ident,ite_mul,add_comm]
def move (p : Prob V) (f : Tuple V k → ℝ) (x : Tuple V k) :=
  p.E (fun g => f (onTuple k g x))
lemma move_sum (p : Prob V) (f : Tuple V k → ℝ) :
    ∑ x, move p f x = ∑ x, f x := by
  unfold move Prob.E
  rw [sum_comm]
  calc
    _ = ∑ g, p.w g * ∑ x, f x := by
      refine sum_congr rfl fun g _ => ?_
      rw [← mul_sum,Equiv.sum_comp (onTuple k g) f]
    _ = _ := by rw [← sum_mul,p.total,one_mul]
lemma iterate_walk (p : Prob V) (hp : p.Supported S R)
    (c : ℝ) (hc : 0 ≤ c)
    (hgap : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, ((f x + p.E (fun g => f (onTuple k g x)))/2)^2) ≤ c * ∑ x, (f x)^2)
    (t : ℕ) : ∃ u : Prob V, u.Supported S (t*R) ∧
      ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
        (∑ x, (move u f x)^2) ≤ c^t * ∑ x, (f x)^2 := by
  induction t with
  | zero =>
    refine ⟨StepBridge.ident V,?_,?_⟩
    · intro g hg
      have he : g = 1 := by by_contra h; simp [StepBridge.ident,h] at hg
      rw [he]
      exact WordBall.one_mem _ _
    · intro f _
      simp [move,Prob.E,StepBridge.ident,ite_mul,onTuple_one]
  | succ t ih =>
    obtain ⟨u,hu,he⟩ := ih
    rw [Nat.succ_mul,Nat.add_comm]
    refine ⟨(pause p).thenP u,(pause_support hp).thenP hu,?_⟩
    intro f hf
    have he' (x : Tuple V k) : move ((pause p).thenP u) f x =
        (move u f x + p.E (fun g => move u f (onTuple k g x)))/2 := by
      simp only [move,Prob.E_thenP,pause_mean,onTuple_mul,onTuple_one]
    simp only [he']
    rw [pow_succ',mul_assoc]
    exact (hgap (move u f) ((move_sum u f).trans hf)).trans
      (mul_le_mul_of_nonneg_left (he f hf) hc)
lemma test_singleton (p : Prob V) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, (move p f x)^2) ≤ r * ∑ x, (f x)^2)
    (x y : Tuple V k)
    (hr' : r ≤ (1/(2*(Fintype.card (Tuple V k):ℝ)))^2) :
    1/(2*(Fintype.card (Tuple V k):ℝ)) ≤ p.imageMass x y := by
  let K : ℝ := Fintype.card (Tuple V k)
  have hK : 0 < K := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  let b : Tuple V k → ℝ := fun z => if z = y then 1 else 0
  let f : Tuple V k → ℝ := fun z => b z - 1/K
  have hb : ∑ z, b z = 1 := by simp [b]
  have hb' : ∑ z, b z ^ 2 = 1 := by simp [b,ite_pow]
  have hf : ∑ z, f z = 0 := by
    unfold f
    rw [sum_sub_distrib,hb,sum_const,card_univ,nsmul_eq_mul]
    change 1 - K * (1/K) = 0
    field_simp
    ring
  have hsq : (∑ z, f z ^ 2) ≤ 1 := by
    simp only [f,sub_sq,sum_add_distrib,sum_sub_distrib,hb',← sum_mul,← mul_sum,hb,
      sum_const,card_univ,nsmul_eq_mul]
    change 1-2*1*(1/K)+K*(1/K)^2 ≤ 1
    field_simp
    linarith
  have hu := (single_le_sum (s:=univ) (f:=fun z => (move p f z)^2)
    (fun z _ => sq_nonneg _) (mem_univ x)).trans
      ((he f hf).trans ((mul_le_of_le_one_right hr hsq).trans hr'))
  have hp : move p f x = p.imageMass x y - 1/K := by
    unfold move f b
    rw [Prob.E_sub,Prob.E_const,Ten.image_indicator]
  rw [hp] at hu
  change 1/(2*K) ≤ p.imageMass x y
  change (p.imageMass x y-1/K)^2 ≤ (1/(2*K))^2 at hu
  have hv := (sq_le_sq.mp hu).trans_eq (abs_of_pos (by positivity : 0 < 1/(2*K)))
  have hl := (abs_le.mp hv).1
  rw [show 1/(2*K) = (1/K)/2 by ring] at hl ⊢
  linarith only [hl]
lemma rate (L : ℝ) (hL : 100000000 ≤ L) :
    let c := 1-(L^120)⁻¹ ^ 2 /100
    0 ≤ c ∧ c^⌈L^250⌉₊ ≤ Real.exp (-L^5/2)^2 := by
  intro c
  have hp : 1 ≤ L := by linarith only [hL]
  have hpos : 0 < L := by linarith only [hp]
  have he : c = 1 - 1/(100*L^240) := by
    unfold c
    rw [inv_pow,← pow_mul]
    ring
  rw [he]
  have hbig : 1 ≤ 100*L^240 := by
    linarith only [one_le_pow₀ hp (n:=240)]
  have hc : 0 ≤ 1-1/(100*L^240) := by
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr hbig)
  refine ⟨hc,?_⟩
  have h₁ : 100 ≤ L^5 :=
    le_trans (by linarith only [hL] : 100 ≤ L)
      (by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 5))
  have h₂ : L^5*(100*L^240) ≤ (⌈L^250⌉₊:ℝ) := by
    calc
      _ ≤ L^5*(L^5*L^240) := by gcongr
      _ = L^250 := by ring
      _ ≤ _ := Nat.le_ceil _
  calc
    _ ≤ Real.exp (-(1/(100*L^240)))^⌈L^250⌉₊ := by
      apply pow_le_pow_left₀ hc
      linarith only [Real.add_one_le_exp (-(1/(100*L^240)))]
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_ofNat,mul_neg,mul_one_div]
      linarith only [(le_div_iff₀ (by positivity : 0 < 100*L^240)).mpr h₂]
lemma final_error (n K k : ℕ) (hL : 100000000 ≤ Real.log n)
    (hk : (k:ℝ) ≤ Real.log n ^ 3 + 1)
    (hK : 0 < K) (hK' : K ≤ n^k) :
    Real.exp (-(Real.log n)^5/2)^2 ≤ (1/(2*(K:ℝ)))^2 := by
  have hn : 0 < (n:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg n),Real.log_zero] at hL
    norm_num at hL
  have hsmall : (n:ℝ)^(-100:ℝ) ≤ 1/2 := by
    rw [Real.rpow_def_of_pos hn]
    have h : 2 ≤ Real.exp (Real.log n * 100) := by
      linarith only [Real.add_one_le_exp (Real.log n * 100),hL]
    rw [mul_neg,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  have hK₀ : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  rw [le_div_iff₀ (by positivity)]
  linarith only [(inverse_decay n K k hL hk hK hK').trans hsmall]
lemma walk_radius (L : ℝ) (hL : 100000000 ≤ L) (W : ℕ) :
    ⌈L^250⌉₊ * ⌊(W:ℝ)*L^10⌋₊ ≤ ⌊(W:ℝ)*L^300⌋₊ := by
  have hp : 1 ≤ L := by linarith only [hL]
  have hu : (⌈L^250⌉₊:ℝ) ≤ 2*L^250 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ L^250)).le.trans
      (by linarith only [one_le_pow₀ hp (n:=250)])
  have h₂ : 2 ≤ L^40 :=
    le_trans (by linarith only [hL] : 2 ≤ L)
      (by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 40))
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ (2*L^250)*((W:ℝ)*L^10) :=
      mul_le_mul hu (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)
    _ ≤ (L^40*L^250)*((W:ℝ)*L^10) := by gcongr
    _ = _ := by ring
theorem walk_mix (p : Prob V) (hL : 100000000 ≤ Real.log (Fintype.card V))
    (hk : (k:ℝ) ≤ Real.log (Fintype.card V)^3 + 1)
    (hp : p.Supported S ⌊(W:ℝ)*Real.log (Fintype.card V)^10⌋₊)
    (hgap : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, ((f x + p.E (fun g => f (onTuple k g x)))/2)^2) ≤
        (1-((Real.log (Fintype.card V))^120)⁻¹ ^ 2 /100) * (∑ x, (f x)^2)) :
    Mix S ⌊(W:ℝ)*Real.log (Fintype.card V)^300⌋₊ k := by
  let L := Real.log (Fintype.card V)
  obtain ⟨hc,he⟩ := rate L hL
  obtain ⟨u,hu,hstep⟩ := iterate_walk p hp _ hc hgap ⌈L^250⌉₊
  refine ⟨u,fun g hg => ball_mono (walk_radius L hL W) (hu g hg),fun x y => ?_⟩
  exact test_singleton u _ (pow_nonneg hc _) hstep x y
    (he.trans (final_error _ _ _ hL hk (Fintype.card_pos_iff.mpr ⟨x⟩) (tuple_bound V k)))
end
end Five
end
section
namespace Five
open Finset WordBall LowDegree Law
variable {V : Type*} [Fintype V] [DecidableEq V]
def mistakes (g : Equiv.Perm V) (d : V → V) : ℕ :=
  (univ.filter (fun y => d y ≠ g⁻¹ y)).card
end Five
end
section
namespace Five
open Finset Law
variable {V : Type*} [Fintype V] [DecidableEq V] {ν : Prob V} {m : ℕ}
theorem unique_recovery (hs : Separated ν) {g h : Equiv.Perm V}
    (hg : ν.w g ≠ 0) (hh : ν.w h ≠ 0) (d : V → V)
    (hg' : 5 * mistakes g d ≤ Fintype.card V)
    (hh' : 5 * mistakes h d ≤ Fintype.card V) : g = h := by
  by_contra hne
  have ha := hs g h hg hh hne
  have hc : (univ.filter (fun x => ¬ g x = h x)).card ≤ mistakes g d + mistakes h d := by
    unfold mistakes
    refine le_trans ?_ (card_union_le _ _)
    refine card_le_card_of_injOn g ?_ g.injective.injOn
    intro x hx
    apply mem_union.mpr
    by_cases hx' : d (g x) = g⁻¹ (g x)
    · refine Or.inr (mem_filter.mpr ⟨mem_univ _,?_⟩)
      intro hd
      have he : h.symm (g x) = x := hd.symm.trans (hx'.trans (g.symm_apply_apply x))
      exact (mem_filter.mp hx).2 ((h.apply_symm_apply (g x)).symm.trans (congrArg h he))
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hx'⟩)
  have hu := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun x => g x = h x)
  rw [card_univ] at hu
  omega
theorem half_recovered (hn : 0 < Fintype.card V) (e : Equiv.Perm V → ℕ)
    (he : ν.E (fun g => (e g:ℝ)) ≤ (Fintype.card V:ℝ)/10) :
    1/2 ≤ ∑ g ∈ univ.filter (fun g => ν.w g ≠ 0 ∧ 5 * e g ≤ Fintype.card V), ν.w g := by
  let n := Fintype.card V
  have h (g : Equiv.Perm V) :
      ν.w g * (n:ℝ) ≤ (if ν.w g ≠ 0 ∧ 5 * e g ≤ n then ν.w g else 0) * (n:ℝ) +
        5 * (ν.w g * (e g:ℝ)) := by
    split
    · exact le_add_of_nonneg_right (by have := ν.nonneg g; positivity)
    · rename_i h
      by_cases hz : ν.w g = 0
      · simp [hz]
      have hb : (n:ℝ) ≤ 5 * (e g:ℝ) := by
        exact_mod_cast (le_of_not_ge (fun h' => h ⟨hz,h'⟩))
      linarith only [mul_le_mul_of_nonneg_left hb (ν.nonneg g)]
  have hu := sum_le_sum (s := univ) fun g _ => h g
  rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,ν.total,one_mul,← sum_filter] at hu
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < Fintype.card V)
  unfold Prob.E at he
  unfold n at hu
  linarith only [hu,he]
theorem count_labels (hn : 0 < Fintype.card V) (hs : Separated ν) (P : Fin m → V)
    (d : (Fin m → V) → V → V)
    (he : ν.E (fun g => (mistakes g (d (g ∘ P)):ℝ)) ≤ (Fintype.card V:ℝ)/10) :
    ∃ g, 1/2 ≤ (Fintype.card V:ℝ)^m * ν.w g := by
  let e := fun g : Equiv.Perm V => mistakes g (d (g ∘ P))
  let G := univ.filter (fun g => ν.w g ≠ 0 ∧ 5 * e g ≤ Fintype.card V)
  have hc : G.card ≤ (univ : Finset (Fin m → V)).card := by
    refine card_le_card_of_injOn (fun g : Equiv.Perm V => g ∘ P) (fun _ _ => mem_univ _) ?_
    intro g hg h hh hEq
    obtain ⟨hg₀,hg'⟩ := (mem_filter.mp hg).2
    obtain ⟨hh₀,hh'⟩ := (mem_filter.mp hh).2
    apply unique_recovery hs hg₀ hh₀ (d (g ∘ P)) hg'
    change g ∘ P = h ∘ P at hEq
    rw [hEq]
    exact hh'
  rw [card_univ,Fintype.card_fun,Fintype.card_fin] at hc
  obtain ⟨g,_,hmax⟩ := exists_max_image (univ : Finset (Equiv.Perm V)) ν.w univ_nonempty
  refine ⟨g,(half_recovered hn e he).trans ?_⟩
  calc
    (∑ h ∈ G, ν.w h) ≤ ∑ _h ∈ G, ν.w g := sum_le_sum fun h _ => hmax h (mem_univ h)
    _ = G.card * ν.w g := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (ν.nonneg g)
theorem large_atom {C : ℕ} (hn : 2 ≤ Fintype.card V)
    (hm : (m:ℝ)+1 ≤ (C:ℝ)*Real.log (Fintype.card V))
    (hs : Separated ν) (P : Fin m → V) (d : (Fin m → V) → V → V)
    (he : ν.E (fun g => (mistakes g (d (g ∘ P)):ℝ)) ≤ (Fintype.card V:ℝ)/10) :
    ∃ g, (Fintype.card V:ℝ)^(-(C:ℝ)*Real.log (Fintype.card V)) ≤ ν.w g := by
  obtain ⟨g,hg⟩ := count_labels (by omega) hs P d he
  have hn' : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hp : (0:ℝ) < Fintype.card V := by linarith only [hn']
  refine ⟨g,le_of_mul_le_mul_left (le_trans ?_ hg) (pow_pos hp m)⟩
  rw [← Real.rpow_natCast, ← Real.rpow_add hp]
  calc
    _ ≤ (Fintype.card V:ℝ)^(-1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hn']) (by linarith only [hm])
    _ ≤ _ := by
      rw [Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hn'
end Five
end
section
namespace Five
open Finset Law
open scoped Classical
noncomputable section
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J] {s m C : ℕ}
def trials (w : J → ℝ) (a : Fin s → J) := ∏ i, w (a i)
omit [Fintype J] in
lemma trials_nn (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (a : Fin s → J) : 0 ≤ trials w a :=
  prod_nonneg fun _ _ => hw _
lemma trials_total (w : J → ℝ) (ht : ∑ j, w j = 1) :
    ∑ a : Fin s → J, trials w a = 1 := by
  unfold trials
  rw [← Fintype.prod_sum (κ := fun _ : Fin s => J) (fun _ => w)]
  simp only [ht,prod_const_one]
theorem logarithmic_trials {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hk : κ ≤ 1)
    (hs : 4*Real.log n ≤ κ*(s:ℝ)) : (n:ℝ)^2*(1-κ)^s ≤ 1/2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith only [hn']
  have h : (1-κ)^s ≤ Real.exp (-(4*Real.log n)) := by
    refine le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hk)
      (by linarith only [Real.add_one_le_exp (-κ)] : 1-κ ≤ Real.exp (-κ)) s) ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [hs]
  refine le_trans (mul_le_mul_of_nonneg_left h (sq_nonneg _)) ?_
  rw [Real.exp_neg,show (4:ℝ)*Real.log n = (4:ℕ)*Real.log n by norm_num,
    Real.exp_nat_mul,Real.exp_log hp,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_right
    (show (2:ℝ) ≤ (n:ℝ)^2 by nlinarith only [hn']) (sq_nonneg (n:ℝ))]
end
end Five
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Four
open Finset Law Five
noncomputable section
variable {J V : Type*} [Fintype J] [Fintype V] [DecidableEq V] {s : ℕ}
theorem trial_marginal (w H : J → ℝ) (ht : ∑ j, w j = 1) (b : Fin s) :
    (∑ a : Fin s → J, trials w a * H (a b)) = ∑ j, w j * H j := by
  let f := fun (i : Fin s) (j : J) => w j * (if i = b then H j else 1)
  have h : (∏ i, ∑ j, f i j) = ∑ j, w j * H j := by
    rw [prod_eq_single b]
    · simp [f]
    · intro i _ hi
      simp [f,hi,ht]
    · simp
  rw [← h,Fintype.prod_sum (κ := fun _ : Fin s => J) f]
  refine sum_congr rfl fun a _ => ?_
  unfold f trials
  rw [prod_mul_distrib]
  simp
theorem trials_cost (w H : J → ℝ) (ht : ∑ j, w j = 1) :
    (∑ a : Fin s → J, trials w a * ∑ i, H (a i)) = (s:ℝ) * ∑ j, w j * H j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  have he := trial_marginal (s := s) w H ht
  simp_rw [he]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_sum]
end
end Four
end
section
namespace Four
open Finset Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
def incoming (A : Finset (V × V)) (U : Finset V) (h : Perm V) (x : V) : ℕ :=
  ∑ z ∈ U, if (h z,h x) ∈ A then 1 else 0
def rowChange (A B : Finset (V × V)) (h : Perm V) (z : V) : ℝ :=
  ∑ x, |bit A (z,x) - bit B (h z,h x)|
def setChange (U W : Finset V) (g : Perm V) : ℝ :=
  ∑ z, |bit U z - bit W (g z)|
def rowBound (A : Finset (V × V)) (D : ℝ) : Prop :=
  ∀ z, ((univ.filter (fun x => (z,x) ∈ A)).card:ℝ) ≤ D
theorem incoming_eq (A : Finset (V × V)) (U : Finset V) (h : Perm V) (x : V) :
    (incoming A U h x:ℝ) = ∑ z, bit U z * bit A (h z,h x) := by
  unfold incoming bit
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul]
  conv_rhs => rw [← sum_filter,filter_mem_eq_inter,univ_inter]
theorem row_total {C : Finset (V × V)} {D : ℝ} (hc : rowBound C D)
    (g : Perm V) (z : V) : ∑ x, bit C (g z,g x) ≤ D := by
  rw [Equiv.sum_comp g (fun y => bit C (g z,y))]
  unfold bit
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact hc _
lemma entry_change (a b c u v : ℝ) (hu : 0 ≤ u) (hc : 0 ≤ c) :
    |u*b-v*c| ≤ u*(|a-b|+|a-c|) + |u-v| * c := by
  calc
    _ = |u*(b-c)+(u-v)*c| := by ring_nf
    _ ≤ |u*(b-c)| + |(u-v)*c| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg hu,abs_of_nonneg hc]
      refine add_le_add (mul_le_mul_of_nonneg_left ?_ hu) le_rfl
      rw [abs_sub_comm a b]
      exact abs_sub_le _ _ _
theorem change_counts (A B C : Finset (V × V)) (U W : Finset V) (h g : Perm V)
    {D : ℝ} (hc : rowBound C D) :
    (∑ x, |(incoming B U h x:ℝ) - incoming C W 1 (g x)|) ≤
      (∑ z ∈ U, rowChange A B h z) + (∑ z ∈ U, rowChange A C g z) + D*setChange U W g := by
  let cost (z x : V) :=
    bit U z * (|bit A (z,x) - bit B (h z,h x)| + |bit A (z,x) - bit C (g z,g x)|) +
      |bit U z - bit W (g z)| * bit C (g z,g x)
  have hx (x : V) : |(incoming B U h x:ℝ) - incoming C W 1 (g x)| ≤ ∑ z, cost z x := by
    rw [incoming_eq,incoming_eq]
    simp only [Perm.one_apply]
    rw [← Equiv.sum_comp g (fun y => bit W y * bit C (y,g x)),← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    unfold cost
    apply entry_change <;> unfold bit <;> split <;> norm_num
  have hz (z : V) : (∑ x, cost z x) ≤
      (if z ∈ U then rowChange A B h z + rowChange A C g z else 0) +
        D * |bit U z - bit W (g z)| := by
    unfold cost rowChange
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
    have ht := mul_le_mul_of_nonneg_left (row_total hc g z) (abs_nonneg (bit U z - bit W (g z)))
    rw [mul_comm _ D] at ht
    refine add_le_add ?_ ht
    by_cases hu : z ∈ U <;> simp [bit,hu]
  refine (sum_le_sum (s := univ) fun x _ => hx x).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s := univ) fun z _ => hz z).trans_eq ?_
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib,← mul_sum]
  rfl
end
end Four
end
section
namespace Four
open Finset LowDegree Law Five Equiv
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
theorem choose_trial (w c : I → ℝ) (H : Finset I) {b : ℝ} (hb : 0 < b)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (hh : 1/2 ≤ ∑ i ∈ H, w i)
    (he : ∑ i, w i * c i ≤ b/3) :
    ∃ i ∈ H, c i ≤ b := by
  by_contra! h
  have h' : 1/2 * b ≤ ∑ i, w i * c i := by
    refine (mul_le_mul_of_nonneg_right hh hb.le).trans ?_
    rw [sum_mul]
    refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi).le (hw i)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => mul_nonneg (hw i) (hc i))
  linarith only [h',hb,he]
end
end Four
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Four
open Finset Equiv Law Five
universe u
noncomputable section
structure Scheme (V : Type u) where
  I : Type u
  K : Type
  [indices : Fintype I]
  [labels : Fintype K]
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  P : I → K → V
  R : (K → V) → Finset V
  U : I → Finset V
  W : I → Perm V → Finset V
  decode : ∀ i g, W i g = R (g ∘ P i)
  action : ∀ g, ∃ e : I ≃ I, ∀ i, w (e i) = w i ∧ W i g = U (e i)
instance (S : Scheme V) : Fintype S.I := S.indices
instance (S : Scheme V) : Fintype S.K := S.labels
namespace Scheme
variable {V : Type u} [Fintype V] [DecidableEq V]
omit [Fintype V] [DecidableEq V] in
lemma distribution (S : Scheme V) (g : Perm V) (f : Finset V → ℝ) :
    ∑ i, S.w i * f (S.W i g) = ∑ i, S.w i * f (S.U i) := by
  obtain ⟨e,he⟩ := S.action g
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [(he i).1,(he i).2]
def first (hn : 0 < Fintype.card V) : Scheme V where
  I := V
  K := Unit
  w _ := (Fintype.card V:ℝ)⁻¹
  nn _ := by positivity
  total := by
    have hp : (Fintype.card V:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp]
  P x _ := x
  R y := {y ()}
  U x := {x}
  W x g := {g x}
  decode _ _ := rfl
  action g := ⟨g,fun _ => ⟨rfl,rfl⟩⟩
def transport (S : Scheme V) (p : Prob V) :=
  ∑ i, S.w i * p.E (fun g => setChange (S.U i) (S.W i g) g)
def marginal (S : Scheme V) (x : V) := ∑ i, S.w i * bit (S.U i) x
theorem first_transport (hn : 0 < Fintype.card V) (p : Prob V) :
    (first hn).transport p = 0 := by
  have h (g : Perm V) (x : V) : setChange {x} {g x} g = 0 := by
    simp [setChange,bit,g.injective.eq_iff]
  simp [transport,first,h,Prob.E]
theorem first_marginal (hn : 0 < Fintype.card V) (x : V) :
    (first hn).marginal x = (Fintype.card V:ℝ)⁻¹ := by
  simp [marginal,first,bit,mul_ite]
  exact fun h => (h (mem_univ _)).elim
end Scheme
end
end Four
end
section
namespace Four
open Finset Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
def expandSet (U : Finset V) (A B : Finset (V × V)) : Finset V :=
  univ.filter fun x => 0 < incoming A U 1 x + incoming B U 1 x
theorem mem_expandSet (x : V) (U : Finset V) (A B : Finset (V × V)) :
    x ∈ expandSet U A B ↔ 0 < incoming A U 1 x + incoming B U 1 x := by simp [expandSet]
theorem expand_occupied (x : V) (U : Finset V) (A B : Finset (V × V)) :
    bit (expandSet U A B) x ≤ (incoming A U 1 x:ℝ) + incoming B U 1 x := by
  unfold bit
  split
  · rename_i h
    exact_mod_cast (show 1 ≤ incoming A U 1 x + incoming B U 1 x from (mem_expandSet _ _ _ _).mp h)
  · positivity
lemma occupied_diff (a b c d : ℕ) :
    |(if 0 < a+b then (1:ℝ) else 0) - (if 0 < c+d then 1 else 0)| ≤
      |(a:ℝ)-c| + |(b:ℝ)-d| := by
  split_ifs with h k k
  · rw [sub_self,abs_zero]
    positivity
  · have hu : (1:ℝ) + (c+d) ≤ a+b := by exact_mod_cast (show 1+(c+d) ≤ a+b by omega)
    rw [sub_zero,abs_one]
    linarith only [hu,le_abs_self ((a:ℝ)-c),le_abs_self ((b:ℝ)-d)]
  · have hu : (1:ℝ) + (a+b) ≤ c+d := by exact_mod_cast (show 1+(a+b) ≤ c+d by omega)
    rw [zero_sub,abs_neg,abs_one]
    linarith only [hu,neg_le_abs ((a:ℝ)-c),neg_le_abs ((b:ℝ)-d)]
  · rw [sub_self,abs_zero]
    positivity
theorem change_expandSet (A B C R : Finset (V × V)) (U W : Finset V)
    (g : Perm V) {D : ℝ} (hc : rowBound C D) (hr : rowBound R D) :
    setChange (expandSet U A B) (expandSet W C R) g ≤
      ((∑ z ∈ U, rowChange A C g z) + D * setChange U W g) +
      ((∑ z ∈ U, rowChange B R g z) + D * setChange U W g) := by
  have single (F G : Finset (V × V)) (hg : rowBound G D) :
      (∑ x, |(incoming F U 1 x:ℝ)-incoming G W 1 (g x)|) ≤
      (∑ z ∈ U, rowChange F G g z) + D * setChange U W g := by
    have hz (z : V) : rowChange F F 1 z = 0 := by simp [rowChange]
    simpa only [hz,sum_const_zero,zero_add] using change_counts F F G U W 1 g hg
  refine le_trans ?_ (add_le_add (single A C hc) (single B R hr))
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [bit,mem_expandSet]
  exact occupied_diff _ _ _ _
end
end Four
end
section
namespace Four.Scale
open Finset Five Law
noncomputable section
variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V] [DecidableEq V]
def drawOne (w : I → ℝ) (p : I × J) := w p.1 * (Fintype.card J:ℝ)⁻¹
lemma drawOne_eq (w : I → ℝ) (F : I → J → ℝ) :
    (∑ p : I × J, drawOne w p * F p.1 p.2) =
      (Fintype.card J:ℝ)⁻¹ * ∑ j, ∑ i, w i * F i j := by
  rw [Fintype.sum_prod_type,sum_comm (f := fun j i => w i * F i j),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [drawOne]
  rw [← mul_sum,← mul_sum]
  ring
theorem mean_mask {r : ℝ} (w : I → ℝ) (U : I → Finset V)
    (hm : ∀ x, ∑ i, w i * bit (U i) x ≤ r) (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ i, w i * ∑ x ∈ U i, f x) ≤ r * ∑ x, f x := by
  have he (i : I) : (∑ x ∈ U i, f x) = ∑ x, bit (U i) x * f x := by
    unfold bit
    simp only [ite_mul,one_mul,zero_mul]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [he,mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hm x) (hf x)
theorem mean_E (w : I → ℝ) (ρ : Prob V) (f : I → Equiv.Perm V → ℝ) :
    (∑ i, w i * ρ.E (f i)) = ρ.E (fun g => ∑ i, w i * f i g) := by
  unfold Prob.E
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
lemma E_mono (ρ : Prob V) {f h : Equiv.Perm V → ℝ} (hf : ∀ g, f g ≤ h g) :
    ρ.E f ≤ ρ.E h := sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hf g) (ρ.nonneg g)
lemma E_add (ρ : Prob V) (f h : Equiv.Perm V → ℝ) :
    ρ.E (fun g => f g + h g) = ρ.E f + ρ.E h := by
  simp only [Prob.E,mul_add,sum_add_distrib]
end
end Four.Scale
end
section
namespace Four
open Finset Law Equiv Five LowDegree
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
lemma change_nn (U W : Finset V) (g : Perm V) : 0 ≤ setChange U W g :=
  sum_nonneg fun _ _ => abs_nonneg _
theorem deficit_diff (U W : Finset V) (t : ℝ) :
    max (t - (W.card:ℝ)) 0 ≤ max (t - (U.card:ℝ)) 0 + setChange U W 1 := by
  have he (S : Finset V) : (∑ x, bit S x) = (S.card:ℝ) := by
    unfold bit
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  have hc : (U.card:ℝ) - W.card ≤ setChange U W 1 := by
    rw [← he,← he,← sum_sub_distrib]
    exact sum_le_sum fun x _ => le_abs_self _
  exact max_le (by linarith only [hc,le_max_left (t - (U.card:ℝ)) 0])
    (add_nonneg (le_max_right _ _) (change_nn _ _ _))
theorem change_map (U W : Finset V) (g : Perm V) :
    setChange (U.map g.toEmbedding) W 1 = setChange U W g := by
  unfold setChange
  rw [← Equiv.sum_comp g (fun x => |bit (U.map g.toEmbedding) x - bit W ((1:Perm V) x)|)]
  refine sum_congr rfl fun x _ => ?_
  have hx : g x ∈ U.map g.toEmbedding ↔ x ∈ U := by
    change g.toEmbedding x ∈ U.map g.toEmbedding ↔ x ∈ U
    simp
  simp only [bit,hx,Perm.one_apply]
  rfl
theorem expand_diff (U W : Finset V) (A B : Finset (V × V)) (g : Perm V)
    (t : ℝ) {D : ℝ} (ha : rowBound A D) (hb : rowBound B D) :
    max (t - ((expandSet W A B).card:ℝ)) 0 ≤
      max (t - ((expandSet (U.map g.toEmbedding) A B).card:ℝ)) 0 + 2*D*setChange U W g := by
  refine (deficit_diff _ _ t).trans (add_le_add le_rfl ?_)
  have h := change_expandSet A B A B (U.map g.toEmbedding) W 1 ha hb
  have he (C : Finset (V × V)) (z : V) : rowChange C C 1 z = 0 := by
    simp [rowChange]
  simp only [he,sum_const_zero,zero_add,change_map] at h
  linarith only [h]
end
end Four
end
section
namespace Four.Scale
open Finset Real
noncomputable section
variable {n d δ t b x y r : ℝ} {i : ℕ} {A : Finset ℝ}
def Link (n d x y : ℝ) : Prop := y = 2*d*x ∨ y = x*d/n
end
end Four.Scale
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Four.Dist
open Finset Law Law.Prob LowDegree Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V} {e : ℝ} {k : ℕ}
def LocalOn (S : Finset V) (F : Perm V → ℝ) : Prop :=
  ∀ g h : Perm V, (∀ z ∈ S, g z = h z) → F g = F h
theorem err_of_close (hc : Five.Close σ k e) : σ.Err k e := by
  rw [err_iff]
  intro x
  let n := Fintype.card (Tuple V k)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  apply (mul_le_mul_iff_right₀ hn).mp
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun _ => e) ?_) ?_
  · intro y _
    change (n:ℝ) * |σ.imageMass x y - (n:ℝ)⁻¹| ≤ e
    rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn, mul_sub,mul_inv_cancel₀ hn.ne']
    exact hc x y
  · rw [sum_const,card_univ,nsmul_eq_mul]
theorem local_transfer (hσ : σ.Err k e) {S : Finset V} (hs : S.card ≤ k)
    (hn : k ≤ Fintype.card V) (F : Perm V → ℝ)
    (hF : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) :
    |σ.E F - (unif V).E F| ≤ e := by
  let a := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let x : Tuple V S.card := a.toEmbedding.trans (Function.Embedding.subtype _)
  choose p hp using fun y : Tuple V S.card => ExtendTuples.extend x y
  have eqn : (fun g : Perm V => F (p (onTuple S.card g x))) = F := by
    funext g
    refine hF _ _ fun z hz => ?_
    obtain ⟨i,hi⟩ := a.surjective ⟨z,hz⟩
    have hx : x i = z := congrArg Subtype.val hi
    rw [← hx]
    exact hp _ i
  have h := hσ.mono hs hn x (fun y => F (p y)) fun _ => hb _
  rwa [eqn] at h
theorem e_sum {I : Type*} (p : Prob V) (A : Finset I) (f : I → Perm V → ℝ) :
    p.E (fun g => ∑ i ∈ A, f i g) = ∑ i ∈ A, p.E (f i) := by
  simp only [Prob.E,mul_sum]
  rw [sum_comm]
theorem e_mono (p : Prob V) {F G : Perm V → ℝ} (h : ∀ g, F g ≤ G g) :
    p.E F ≤ p.E G :=
  sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (h g) (p.nonneg g)
theorem e_nn (p : Prob V) {F : Perm V → ℝ} (h : ∀ g, 0 ≤ F g) : 0 ≤ p.E F :=
  sum_nonneg fun g _ => mul_nonneg (p.nonneg g) (h g)
theorem e_right (p : Perm V) (F : Perm V → ℝ) :
    (unif V).E (fun g => F (g*p)) = (unif V).E F := by
  exact Fintype.sum_equiv (Equiv.mulRight p) _ _ fun g => rfl
theorem expand (p : Prob V) (U : Finset V) (F : Perm V → ℝ)
    (f : V → Perm V → ℝ) (r : ℕ) :
    p.E (fun g => F g * (∑ z ∈ U, f z g)^(r+1)) =
      ∑ z ∈ U, p.E (fun g => (F g * f z g) * (∑ w ∈ U, f w g)^r) := by
  rw [← e_sum p U (fun z g => (F g * f z g) * (∑ w ∈ U, f w g)^r)]
  refine congrArg p.E (funext fun g => ?_)
  rw [← sum_mul,← mul_sum,pow_succ']
  ring
omit [Fintype V] in
theorem local_product {S : Finset V} {F G : Perm V → ℝ} {z : V}
    (hF : LocalOn S F) (hG : LocalOn (insert z S) G) :
    LocalOn (insert z S) (fun g => F g * G g) := by
  intro g h hh
  change F g * G g = F h * G h
  rw [hF g h (fun a ha => hh a (mem_insert_of_mem ha)), hG g h hh]
theorem transfer (hσ : σ.Err k e) (hn : k ≤ Fintype.card V)
    (U : Finset V) (f : V → Perm V → ℝ) (hf : ∀ z g, |f z g| ≤ 1)
    (r : ℕ) {S : Finset V} (hsize : S.card + r ≤ k)
    (hl : ∀ z, LocalOn (insert z S) (f z)) (F : Perm V → ℝ)
    (hF : LocalOn S F) (hb : ∀ g, |F g| ≤ 1) :
    |σ.E (fun g => F g * (∑ z ∈ U, f z g)^r) -
      (unif V).E (fun g => F g * (∑ z ∈ U, f z g)^r)| ≤ (U.card:ℝ)^r * e := by
  induction r generalizing S F with
  | zero =>
    simpa only [pow_zero,mul_one,one_mul] using local_transfer hσ hsize hn F hF hb
  | succ r ih =>
    rw [expand,expand,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (sum_le_sum (g := fun _ => (U.card:ℝ)^r * e) ?_) ?_
    · intro z _
      apply ih (S := insert z S) _ _ _ (local_product hF (hl z))
      · intro g
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hf z g)).trans (hb g)
      · have h := card_insert_le z S
        omega
      · intro w g h hh
        apply hl w g h
        intro i hi
        apply hh
        rcases mem_insert.mp hi with rfl|hi
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_of_mem hi)
    · rw [sum_const,nsmul_eq_mul,pow_succ',mul_assoc]
theorem transfer_power (hσ : σ.Err k e) (hn : k ≤ Fintype.card V)
    (U : Finset V) (f : V → Perm V → ℝ) (hf : ∀ z g, |f z g| ≤ 1)
    (r : ℕ) {S : Finset V} (hsize : S.card + r ≤ k)
    (hl : ∀ z, LocalOn (insert z S) (f z)) :
    |σ.E (fun g => (∑ z ∈ U, f z g)^r) -
      (unif V).E (fun g => (∑ z ∈ U, f z g)^r)| ≤ (U.card:ℝ)^r * e := by
  simpa only [one_mul] using transfer hσ hn U f hf r hsize hl
    (fun _ => 1) (fun _ _ _ => rfl) (by simp)
end
end Four.Dist
end
section
namespace Four
open Finset LowDegree Law Five
variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
theorem bit_sum {X : Type*} [Fintype X] [DecidableEq X] (E : Finset X) :
    (∑ x, bit E x) = E.card := by
  simp only [bit,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
theorem trim_change {E F : Finset (Tuple V k)} (h : F ⊆ E) (g : Equiv.Perm V) :
    changeSum F g ≤ changeSum E g + 2 * ((E.card:ℝ) - F.card) := by
  let D (x : Tuple V k) := bit E x - bit F x
  have hp (x) : 0 ≤ D x := by
    by_cases hx : x ∈ F
    · simp [D,bit,hx,h hx]
    · unfold D bit
      simp only [hx,↓reduceIte,sub_zero]
      split <;> norm_num
  have hd : (∑ x, D x) = (E.card:ℝ) - F.card := by
    unfold D
    rw [sum_sub_distrib,bit_sum,bit_sum]
  have ha (x y) : |bit F x - bit F y| ≤ |bit E x - bit E y| + (D x + D y) := by
    have hh := abs_le.mp (le_refl |bit E x - bit E y|)
    have hx := hp x
    have hy := hp y
    unfold D at hx hy ⊢
    rw [abs_le]
    constructor <;> linarith only [hh.1,hh.2,hx,hy]
  have hu := sum_le_sum (s := univ) fun x _ => ha x (onTuple k g x)
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp (onTuple k g) D,hd,← two_mul] at hu
  exact hu
theorem trim_boundary {E F : Finset (Tuple V k)} (h : F ⊆ E) (ρ : Prob V) :
    boundary ρ F ≤ boundary ρ E + 2 * ((E.card:ℝ) - F.card) := by
  have hu := sum_le_sum (s := univ) fun g _ =>
    mul_le_mul_of_nonneg_left (trim_change h g) (ρ.nonneg g)
  simp only [mul_add,sum_add_distrib,← sum_mul,ρ.total,one_mul] at hu
  exact hu
end Four
end
section
namespace Four
open Finset LowDegree Law Five
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ} {σ : Prob V} {δ a b : ℝ}
def heavy (E : Finset (Tuple V k)) (a : ℝ) (i : Fin r ↪ Fin k) : Finset (Tuple V r) :=
  univ.filter fun x => (1+a)*E.card/Fintype.card (Tuple V r) <
    ((E.filter fun z => i.trans z = x).card:ℝ)
def discard (E : Finset (Tuple V k)) (a : ℝ) (i : Fin r ↪ Fin k) :=
  E.filter fun z => i.trans z ∈ heavy E a i
end
end Four
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}
theorem one_sample (f : V → ℝ) (z : V) :
    (unif V).E (fun g => f (g z)) = (Fintype.card V:ℝ)⁻¹ * ∑ v, f v := by
  have hz : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  have he (w : V) : (unif V).E (fun g => f (g w)) = (unif V).E (fun g => f (g z)) := by
    rw [← e_right (swap z w) (fun g => f (g z))]
    simp only [Perm.mul_apply,swap_apply_left]
  have h : (Fintype.card V:ℝ) * (unif V).E (fun g => f (g z)) = ∑ v, f v := by
    calc
      _ = ∑ w, (unif V).E (fun g => f (g w)) := by
        simp_rw [he]
        rw [sum_const,card_univ,nsmul_eq_mul]
      _ = (unif V).E (fun g => ∑ w, f (g w)) := (e_sum _ _ (fun w g => f (g w))).symm
      _ = _ := by simp only [Equiv.sum_comp _ f,E_const]
  rw [← h,inv_mul_cancel_left₀ hz.ne']
theorem sample_mean (U : Finset V) (f : V → ℝ) :
    (unif V).E (fun g => ∑ z ∈ U, f (g z)) =
      U.card * ((Fintype.card V:ℝ)⁻¹ * ∑ v, f v) := by
  rw [e_sum _ U (fun z g => f (g z))]
  simp only [one_sample f,sum_const,nsmul_eq_mul]
theorem offdiag (f : V → ℝ) (hf : ∑ z, f z = 0) {z w : V} (hzw : z ≠ w) :
    (unif V).E (fun g => f (g z)*f (g w)) ≤ 0 := by
  let c (v : V) := (unif V).E (fun g => f (g z)*f (g v))
  have he : ∑ v, c v = 0 := by
    unfold c
    rw [← e_sum _ univ (fun v g => f (g z)*f (g v))]
    simp only [← mul_sum,Equiv.sum_comp _ f,hf,mul_zero,E_const]
  by_contra! hp
  change 0 < c w at hp
  have hc (v : V) : 0 ≤ c v := by
    by_cases hv : v = z
    · subst v
      exact e_nn _ fun _ => mul_self_nonneg _
    · have hh : swap w v z = z := swap_apply_of_ne_of_ne hzw (Ne.symm hv)
      have h : c v = c w := by
        unfold c
        rw [← e_right (swap w v) (fun g => f (g z)*f (g w))]
        simp only [Perm.mul_apply,hh,swap_apply_left]
      exact h.symm ▸ hp.le
  exact hp.not_ge ((single_le_sum (fun v _ => hc v) (mem_univ w)).trans_eq he)
lemma sample_sq_zero (U : Finset V) (f : V → ℝ) (hf : ∑ z, f z = 0) :
    (unif V).E (fun g => (∑ z ∈ U, f (g z))^2) ≤
      U.card * ((Fintype.card V:ℝ)⁻¹ * ∑ v, f v^2) := by
  have he (z : V) (hz : z ∈ U) :
      (∑ w ∈ U, (unif V).E (fun g => f (g z)*f (g w))) ≤
        (Fintype.card V:ℝ)⁻¹ * ∑ v, f v^2 := by
    refine le_trans (b := ∑ w ∈ U, if z = w then
      (unif V).E (fun g => f (g z)^2) else 0) ?_ ?_
    · refine sum_le_sum fun w _ => ?_
      split
      · rename_i h
        subst w
        simp only [sq,le_refl]
      · rename_i h
        exact offdiag f hf h
    · rw [sum_ite_eq_of_mem U z (fun _ => (unif V).E (fun g => f (g z)^2)) hz,
        one_sample (fun v => f v^2) z]
  have hh := sum_le_sum he
  rw [sum_const,nsmul_eq_mul] at hh
  refine le_trans ?_ hh
  have hrow (z : V) : (∑ w ∈ U, (unif V).E (fun g => f (g z)*f (g w))) =
      (unif V).E (fun g => ∑ w ∈ U, f (g z)*f (g w)) :=
    (e_sum _ U (fun w g => f (g z)*f (g w))).symm
  simp_rw [hrow]
  rw [← e_sum _ U (fun z g => ∑ w ∈ U, f (g z) * f (g w))]
  exact le_of_eq (congrArg (unif V).E (funext fun g => by rw [sq,sum_mul]; simp only [mul_sum]))
theorem sample_variance (U : Finset V) (f : V → ℝ) (m : ℝ)
    (hm : (Fintype.card V:ℝ)*m = ∑ v, f v) :
    (unif V).E (fun g => ((∑ z ∈ U, f (g z)) - U.card*m)^2) ≤
      U.card * ((Fintype.card V:ℝ)⁻¹ * ∑ v, f v^2) := by
  let F := fun z => f z - m
  have hF : ∑ z, F z = 0 := by
    unfold F
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,hm,sub_self]
  have hs : ∑ z, F z ^ 2 ≤ ∑ z, f z ^ 2 := by
    simp only [F,sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,
      sum_const,nsmul_eq_mul,card_univ,← hm]
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) (sq_nonneg m)]
  have he := sample_sq_zero U F hF
  simp only [F,sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (by positivity)) (Nat.cast_nonneg _))
end
end Four.Dist
end
section
namespace Four.Dist
open Finset Law Law.Prob Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V}
theorem sample_transfer (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (U : Finset V) (f : V → ℝ) (hf : ∀ v, |f v| ≤ 1) {r : ℕ} (hr : r ≤ 2) :
    |σ.E (fun g => (∑ z ∈ U, f (g z))^r) -
      (unif V).E (fun g => (∑ z ∈ U, f (g z))^r)| ≤ 1/(Fintype.card V:ℝ)^2 := by
  let X := fun z (g : Perm V) => f (g z)
  have hl (z : V) : LocalOn (insert z ∅) (X z) :=
    fun g h he => congrArg f (he z (mem_insert_self _ _))
  have ht := transfer_power (err_of_close hσ) (by omega) U X
    (fun z g => hf (g z)) r (S := ∅) (by rw [card_empty]; omega) hl
  have hn' : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V by omega)
  have hp : (0:ℝ) < Fintype.card V := zero_lt_one.trans_le hn'
  refine ht.trans ?_
  calc
    _ ≤ (Fintype.card V:ℝ)^r * (Fintype.card V:ℝ)^(-50:ℝ) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_univ _)) _) (by positivity)
    _ ≤ (Fintype.card V:ℝ)^(-(2:ℝ)) := by
      rw [← Real.rpow_natCast,← Real.rpow_add hp]
      apply Real.rpow_le_rpow_of_exponent_le hn'
      linarith only [show (r:ℝ) ≤ 2 by exact_mod_cast hr]
    _ = _ := by rw [Real.rpow_neg hp.le,Real.rpow_two,one_div]
theorem samples (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (U : Finset V) (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) (hf' : ∀ v, f v ≤ 1) :
    let m := (Fintype.card V:ℝ)⁻¹ * ∑ v, f v
    let v := (Fintype.card V:ℝ)⁻¹ * ∑ v, f v ^ 2
    let a := (U.card:ℝ)*m
    let X := fun g : Perm V => ∑ z ∈ U, f (g z)
    let e := 1/(Fintype.card V:ℝ)^2
    a - e ≤ σ.E X ∧ σ.E (fun g => X g^2) ≤ a^2 + U.card*v + e ∧
      σ.E (fun g => (X g - a)^2) ≤ U.card*v + e := by
  intro m v a X e
  have hn' : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hm : (Fintype.card V:ℝ)*m = ∑ z, f z := mul_inv_cancel_left₀ hn'.ne' _
  have hb : 0 ≤ m := mul_nonneg (by positivity) (sum_nonneg fun _ _ => hf _)
  have hb' : m ≤ 1 := by
    apply (mul_le_mul_iff_right₀ hn').mp
    rw [hm,mul_one]
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := univ) (fun z _ => hf' z))
  have hvar : (unif V).E (fun g => (X g - a)^2) ≤ U.card*v := sample_variance U f m hm
  have hmean : (unif V).E X = a := sample_mean U f
  have hsquare : (unif V).E (fun g => X g^2) ≤ a^2 + U.card*v := by
    have he : (unif V).E (fun g => (X g - a)^2) =
        (unif V).E (fun g => X g^2) - a^2 := by
      have h (g : Perm V) : (X g - a)^2 = X g^2 - (2*a*X g - a^2) := by ring
      simp only [h,E_sub,E_mul,E_const,hmean]
      ring
    linarith only [he,hvar]
  have hunit (z : V) : |f z| ≤ 1 := (abs_of_nonneg (hf _)).trans_le (hf' z)
  have ht₁ := sample_transfer hn hσ U f hunit (r := 1) (by decide)
  simp only [pow_one] at ht₁
  have ht₂ := sample_transfer hn hσ U f hunit (r := 2) le_rfl
  have ht₃ := sample_transfer hn hσ U (fun z => f z - m)
    (fun z => abs_le.mpr (by constructor <;> linarith only [hf z,hf' z,hb,hb'])) (r := 2) le_rfl
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at ht₃
  change |σ.E X - (unif V).E X| ≤ e at ht₁
  change |σ.E (fun g => X g^2) - (unif V).E (fun g => X g^2)| ≤ e at ht₂
  change |σ.E (fun g => (X g - a)^2) - (unif V).E (fun g => (X g - a)^2)| ≤ e at ht₃
  exact ⟨by linarith only [(abs_le.mp ht₁).1,hmean],
    by linarith only [(abs_le.mp ht₂).2,hsquare],
    by linarith only [(abs_le.mp ht₃).2,hvar]⟩
end
end Four.Dist
end
section
namespace Four.Grow
open Finset Law Law.Prob LowDegree Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V} {A B : Finset (V × V)} {D : ℝ}
def column (A B : Finset (V × V)) (x z : V) : ℝ :=
  (bit A (z,x) + bit B (z,x))/2
def col (A : Finset (V × V)) (x : V) : ℝ := ∑ z, bit A (z,x)
def common (A B : Finset (V × V)) (x : V) : ℝ := ∑ z, bit A (z,x)*bit B (z,x)
omit [Fintype V] in
lemma col_unit (A B : Finset (V × V)) (x z : V) :
    0 ≤ column A B x z ∧ column A B x z ≤ 1 := by
  unfold column bit
  split_ifs <;> norm_num
lemma col_sum (A B : Finset (V × V)) (x : V) :
    ∑ z, column A B x z = (col A x + col B x)/2 := by
  simp only [column,col,← sum_div,sum_add_distrib]
lemma col_square (A B : Finset (V × V)) (x : V) :
    ∑ z, column A B x z ^ 2 = (col A x + col B x + 2*common A B x)/4 := by
  have he (z : V) : column A B x z ^ 2 =
      (bit A (z,x) + bit B (z,x) + 2*(bit A (z,x)*bit B (z,x)))/4 := by
    unfold column bit
    split_ifs <;> norm_num
  simp only [he,col,common,← sum_div,sum_add_distrib,← mul_sum]
omit [Fintype V] in
lemma incoming_map (A : Finset (V × V)) (S : Finset V) (g : Perm V) (x : V) :
    (incoming A (S.map g.toEmbedding) 1 x:ℝ) = ∑ z ∈ S, bit A (g z,x) := by
  simp only [incoming,sum_map,Perm.one_apply,Equiv.toEmbedding_apply,bit,Nat.cast_sum]
  exact sum_congr rfl fun z _ => by by_cases hz : (g z,x) ∈ A <;> simp [hz]
lemma occupied (A B : Finset (V × V)) (S : Finset V) (g : Perm V) (x : V) :
    let X := ∑ z ∈ S, column A B x (g z)
    3 * X - 2 * X^2 ≤ bit (expandSet (S.map g.toEmbedding) A B) x := by
  intro X
  let J := incoming A (S.map g.toEmbedding) 1 x + incoming B (S.map g.toEmbedding) 1 x
  have he : (J:ℝ) = 2*X := by
    unfold J X column
    rw [Nat.cast_add,incoming_map,incoming_map,← sum_div,sum_add_distrib]
    ring
  unfold bit
  split
  · rename_i h
    have hp : 0 < J := (mem_expandSet _ _ _ _).mp h
    by_cases h1 : J = 1
    · rw [h1,Nat.cast_one] at he
      rw [show X = 1/2 by linarith only [he]]
      norm_num
    · have hx : 1 ≤ X := by
        linarith only [he,show (2:ℝ) ≤ J by exact_mod_cast (show 2 ≤ J by omega)]
      nlinarith only [hx]
  · rename_i h
    have hz : J = 0 := Nat.eq_zero_of_not_pos (fun hJ => h ((mem_expandSet _ _ _ _).mpr hJ))
    rw [hz,Nat.cast_zero] at he
    rw [show X = 0 by linarith only [he]]
    norm_num
theorem one_column (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (S : Finset V) (x : V) (ha : col A x ≤ D) (hb : col B x ≤ D) :
    let n : ℝ := Fintype.card V
    let r := (S.card:ℝ)/n
    r*(col A x + col B x) - r*common A B x - (2*(r*D)^2 + 5*(1/n^2)) ≤
      σ.E (fun g => bit (expandSet (S.map g.toEmbedding) A B) x) := by
  intro n r
  let X (g : Perm V) := ∑ z ∈ S, column A B x (g z)
  let m := (S.card:ℝ) * (n⁻¹ * ∑ z, column A B x z)
  have hr : 0 ≤ r := by unfold r n; positivity
  have he : m = r*((col A x + col B x)/2) := by unfold m r; rw [col_sum,div_eq_mul_inv (S.card:ℝ) n,mul_assoc]
  have hp : 0 ≤ m := by
    unfold m n
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (sum_nonneg fun z _ => (col_unit A B x z).1))
  have hu : m^2 ≤ (r*D)^2 := by
    apply pow_le_pow_left₀ hp
    rw [he]
    exact mul_le_mul_of_nonneg_left (by linarith only [ha,hb]) hr
  have hh : (S.card:ℝ) * (n⁻¹ * ∑ z, column A B x z ^ 2) =
      r*((col A x + col B x + 2*common A B x)/4) := by
    unfold r
    rw [col_square,div_eq_mul_inv (S.card:ℝ) n,mul_assoc]
  obtain ⟨h₁,h₂,_⟩ := Dist.samples hn hσ S (column A B x)
    (fun z => (col_unit A B x z).1) (fun z => (col_unit A B x z).2)
  change m - 1/n^2 ≤ σ.E X at h₁
  change σ.E (fun g => X g ^ 2) ≤ m^2 + (S.card:ℝ) *
    (n⁻¹ * ∑ z, column A B x z ^ 2) + 1/n^2 at h₂
  rw [hh] at h₂
  refine le_trans (b := σ.E (fun g => 3*X g - 2*X g^2)) ?_
    (Dist.e_mono _ fun g => occupied A B S g x)
  rw [E_sub,E_mul,E_mul]
  linarith only [he,hu,h₁,h₂]
end
end Four.Grow
end
section
namespace Four.Grow
open Finset Law Law.Prob LowDegree Five
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] {D : Tuple V 6 → Finset V} {σ ν : Prob V} {d a ε : ℝ}
lemma all_edges (G : Finset (V × V)) : (∑ x, ∑ z, bit G (z,x)) = (G.card:ℝ) := by
  have h : (∑ z, bit G z) = (G.card:ℝ) := by
    unfold bit
    rw [← sum_filter]
    simp
  rw [Fintype.sum_prod_type_right] at h
  exact h
def overlap (G H : Finset (V × V)) := ∑ x, ∑ z, bit G (z,x)*bit H (z,x)
end
end Four.Grow
end
section
namespace Four.Grow
open Finset Law Law.Prob Five Equiv
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {σ : Prob V} {A B : Finset (V × V)} {D d t : ℝ} {S U : Finset V}
lemma bit_card (U : Finset V) : (∑ x, bit U x) = (U.card:ℝ) := by
  unfold bit
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
theorem expected_size (hn : 100 ≤ Fintype.card V)
    (hσ : Five.Close σ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (S : Finset V) (ha : ∀ x, col A x ≤ D) (hb : ∀ x, col B x ≤ D) :
    let n : ℝ := Fintype.card V
    let r := (S.card:ℝ)/n
    r*((A.card:ℝ) + B.card) - r*overlap A B - n*(2*(r*D)^2 + 5*(1/n^2)) ≤
      σ.E (fun g => ((expandSet (S.map g.toEmbedding) A B).card:ℝ)) := by
  intro n r
  have h := sum_le_sum (s := univ) fun x _ => one_column hn hσ S x (ha x) (hb x)
  rw [← Dist.e_sum σ univ
    (fun x g => bit (expandSet (S.map g.toEmbedding) A B) x)] at h
  simp only [bit_card,sum_sub_distrib,← mul_sum,sum_add_distrib,
    col,all_edges,sum_const,card_univ,nsmul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  unfold r n common overlap
  ring
end
end Four.Grow
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Batch
open Finset Five Four Four.Grow
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {I : Type} [Fintype I] [DecidableEq I]
abbrev Edges (V : Type) := Finset (V × V)
def join (A : I → Edges V) : Edges V := univ.biUnion A
omit [Fintype V] [DecidableEq I] in
lemma join_upper (A : I → Edges V) (e : V × V) :
    bit (join A) e ≤ ∑ i, bit (A i) e := by
  by_cases h : e ∈ join A
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    rw [show bit (join A) e = bit (A i) e by simp [bit,h,hi]]
    exact single_le_sum (f:=fun j => bit (A j) e)
      (fun j _ => by unfold bit; split <;> norm_num) (mem_univ i)
  · rw [show bit (join A) e = 0 by simp [bit,h]]
    exact sum_nonneg fun _ _ => by unfold bit; split <;> norm_num
def hit (A B : Edges V) : ℝ := ∑ e, bit A e * bit B e
omit [Fintype V] in
lemma pair_le (A : I → Edges V) (e : V × V) :
    ∑ i, bit (A i) e ≤ bit (join A) e +
      ∑ i, ∑ j, if i = j then 0 else bit (A i) e*bit (A j) e := by
  let B := univ.filter fun i => e ∈ A i
  have hB : ∑ i, bit (A i) e = (B.card:ℝ) := by simp [B,bit]
  have h₂ (i j : I) :
      (if i = j then 0 else bit (A i) e*bit (A j) e) =
        bit (A i) e * bit (A j) e - (if i = j then bit (A i) e else 0) := by
    by_cases h : i = j
    · subst j
      unfold bit
      split_ifs <;> norm_num
    · simp [h]
  simp only [h₂,sum_sub_distrib,sum_ite_eq,mem_univ,↓reduceIte,← mul_sum,← sum_mul,hB]
  by_cases h : e ∈ join A
  · rw [show bit (join A) e = 1 by simp [bit,h]]
    linarith only [sq_nonneg ((B.card:ℝ)-1)]
  · have hb : B = ∅ := eq_empty_of_forall_notMem (fun i hi => h
      (mem_biUnion.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩))
    simp [bit,h,hb]
theorem join_lower (A : I → Edges V) :
    ∑ i, ((A i).card:ℝ) ≤ (join A).card + (∑ i, ∑ j, if i = j then 0 else hit (A i) (A j)) := by
  have h := sum_le_sum (s:=univ) fun e => fun _ => pair_le A e
  rw [sum_comm,sum_add_distrib,bit_sum] at h
  simp only [bit_sum] at h
  refine h.trans_eq ?_
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hh : i = j <;> simp [hh,hit]
omit [Fintype V] [DecidableEq I] in
lemma join_lipschitz (A B : I → Edges V) (e f : V × V) :
    |bit (join A) e - bit (join B) f| ≤ ∑ i, |bit (A i) e - bit (B i) f| := by
  have h (C D : I → Edges V) (a b : V × V) :
      bit (join C) a - bit (join D) b ≤ ∑ i, |bit (C i) a-bit (D i) b| := by
    by_cases hb : b ∈ join D
    · refine le_trans ?_ (sum_nonneg (fun _ _ => abs_nonneg _))
      rw [show bit (join D) b = 1 by simp [bit,hb]]
      unfold bit
      split <;> norm_num
    · have hn (i : I) : b ∉ D i := fun hi => hb (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
      rw [show bit (join D) b = 0 by simp [bit,hb],sub_zero]
      refine (join_upper C a).trans (sum_le_sum fun i _ => ?_)
      rw [show bit (D i) b = 0 by simp [bit,hn],sub_zero]
      exact le_abs_self _
  apply abs_sub_le_iff.mpr
  exact ⟨h A B e f,by simpa only [abs_sub_comm] using h B A f e⟩
omit [DecidableEq I] in
lemma join_degrees (A : I → Edges V) {D : ℝ}
    (hr : ∀ i, rowBound (A i) D) (hc : ∀ i x, col (A i) x ≤ D) :
    rowBound (join A) (Fintype.card I*D) ∧ ∀ x, col (join A) x ≤ Fintype.card I*D := by
  constructor
  · intro z
    have h := sum_le_sum (s:=univ) fun x _ => join_upper A (z,x)
    rw [sum_comm (f:=fun x i => bit (A i) (z,x))] at h
    have hh (i : I) : ∑ x, bit (A i) (z,x) ≤ D := by simpa [bit] using hr i z
    simpa [bit] using h.trans (sum_le_sum (s:=univ) fun i _ => hh i)
  · intro x
    have h := sum_le_sum (s:=univ) fun z _ => join_upper A (z,x)
    rw [sum_comm (f:=fun z i => bit (A i) (z,x))] at h
    simpa [col] using h.trans (sum_le_sum (s:=univ) fun i _ => hc i x)
end
end Hexagon.Batch
end
section
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section
def avg {I : Type} [Fintype I] (f : I → ℝ) : ℝ := (Fintype.card I:ℝ)⁻¹*∑ i, f i
section
variable {I K : Type} [Fintype I] [Fintype K]
lemma avg_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)
lemma avg_const [Nonempty I] (c : ℝ) : avg (fun _ : I => c) = c := by
  have hi : (Fintype.card I:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [avg,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hi,one_mul]
lemma avg_add (f g : I → ℝ) : avg (fun i => f i+g i) = avg f+avg g := by
  rw [avg,avg,avg,sum_add_distrib,mul_add]
lemma avg_sub (f g : I → ℝ) : avg (fun i => f i-g i) = avg f-avg g := by
  rw [avg,avg,avg,sum_sub_distrib,mul_sub]
lemma avg_mul (c : ℝ) (f : I → ℝ) : avg (fun i => c*f i) = c*avg f := by
  rw [avg,avg,← mul_sum,mul_left_comm]
lemma avg_sum (f : I → K → ℝ) : avg (fun i => ∑ k, f i k) = ∑ k, avg (fun i => f i k) := by
  simp only [avg,← mul_sum]
  rw [sum_comm]
lemma avg_upper [Nonempty I] {c : ℝ} {f : I → ℝ} (h : (∑ i, f i) ≤ c*Fintype.card I) :
    avg f ≤ c := by
  rw [avg,inv_mul_eq_div,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact h
end
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}
def disturbance (A : (J → V) → Finset (V × V)) (p : Prob V) :=
  avg fun P => p.E fun g => ∑ z, rowChange (A P) (A (g ∘ P)) g z
structure Quality (A : (J → V) → Finset (V × V)) (a d : ℝ) (ξ ν : Prob V) : Prop where
  row : ∀ P, rowBound (A P) d
  col : ∀ P x, Grow.col (A P) x ≤ d
  mass : (1-10*a)*Fintype.card V*d - 4*d^2 ≤ avg fun P => ((A P).card:ℝ)
  low : disturbance A ξ ≤ 1000*a^9*Fintype.card V*d
  high : disturbance A ν ≤ 1000*a^9*Fintype.card V*d
def nb (U : Finset V) (G : Finset (V × V)) := expandSet U G ∅
def advance [Nonempty V] (S : Scheme V) (A : (J → V) → Finset (V × V)) : Scheme V where
  I := S.I × (J → V)
  K := S.K ⊕ J
  w i := S.w i.1 * (Fintype.card (J → V):ℝ)⁻¹
  nn i := mul_nonneg (S.nn _) (by positivity)
  total := by
    have hp : (Fintype.card (J → V):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_left_comm (Fintype.card (J → V):ℝ),
      mul_inv_cancel₀ hp,mul_one,S.total]
  P i := Sum.elim (S.P i.1) i.2
  R Y := nb (S.R (Y ∘ Sum.inl)) (A (Y ∘ Sum.inr))
  U i := nb (S.U i.1) (A i.2)
  W i g := nb (S.W i.1 g) (A (g ∘ i.2))
  decode i g := by
    change nb (S.W i.1 g) (A (g ∘ i.2)) = nb (S.R (g ∘ S.P i.1)) (A (g ∘ i.2))
    rw [S.decode]
  action g := by
    obtain ⟨e,he⟩ := S.action g
    refine ⟨e.prodCongr (Equiv.arrowCongr (Equiv.refl J) g),fun i => ?_⟩
    exact ⟨congrArg (· * (Fintype.card (J → V):ℝ)⁻¹) (he i.1).1,
      congrArg (fun U => nb U (A (g ∘ i.2))) (he i.1).2⟩
end
end Hexagon.Block
end
section
namespace Hexagon
open Real WordBall Equiv Sixteen
variable {V : Type} [Fintype V] [DecidableEq V]
def Small (S : Finset (Perm V)) (W : ℕ) : Prop :=
  ∃ g ∈ ball S W, g ≠ 1 ∧ 100*g.support.card ≤ 51*Fintype.card V
end Hexagon
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Hexagon.Observe
open Finset Five Law Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m s C : ℕ} {ν : Prob V} {r : ℝ}
def loss (p q : Fin s → ℝ) := ∑ i, (p i - q i)^2
lemma loss_nn (p q : Fin s → ℝ) : 0 ≤ loss p q :=
  sum_nonneg fun _ _ => sq_nonneg _
lemma loss_triangle (p q u : Fin s → ℝ) :
    loss p q ≤ 2*loss p u + 2*loss q u := by
  unfold loss
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => by linarith only [sq_nonneg (p i + q i - 2*u i)]
theorem decode (P : Fin m → V) (F : V → Fin s → ℝ)
    (A : (Fin m → V) → V → Fin s → ℝ) (U : Finset V) (hr : 0 < r)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 4*r ≤ loss (F x) (F y)) :
    ∃ d : (Fin m → V) → V → V, ∀ g : Perm V,
      r * (mistakes g (d (g ∘ P)):ℝ) ≤
        r*(Uᶜ.card:ℝ) + ∑ x, loss (F x) (A (g ∘ P) (g x)) := by
  classical
  let D (y : V) (q : Fin s → ℝ) :=
    if h : ∃ x ∈ U, loss (F x) q < r then h.choose else y
  have hd (y x : V) (q : Fin s → ℝ) (hx : x ∈ U) (hq : loss (F x) q < r) :
      D y q = x := by
    have h : ∃ z ∈ U, loss (F z) q < r := ⟨x,hx,hq⟩
    unfold D
    rw [dif_pos h]
    by_contra hn
    linarith only [hsep _ h.choose_spec.1 _ hx hn,hq,h.choose_spec.2,
      loss_triangle (F h.choose) (F x) q]
  refine ⟨fun Q y => D y (A Q y),?_⟩
  intro g
  let e x := loss (F x) (A (g ∘ P) (g x))
  let B := univ.filter fun x => r ≤ e x
  have he : mistakes g (fun y => D y (A (g ∘ P) y)) ≤ Uᶜ.card + B.card := by
    unfold mistakes
    refine le_trans ?_ (card_union_le Uᶜ B)
    refine card_le_card_of_injOn g.symm ?_ g.symm.injective.injOn
    intro y hy
    apply mem_union.mpr
    by_cases hx : g.symm y ∈ U
    · refine Or.inr (mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun h => ?_⟩)
      unfold e at h
      rw [g.apply_symm_apply] at h
      exact (mem_filter.mp hy).2 (hd y _ _ hx h)
    exact Or.inl (mem_compl.mpr hx)
  have hb : r * (B.card:ℝ) ≤ ∑ x, e x := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum fun x hx => (mem_filter.mp hx).2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => loss_nn _ _)
  have hc := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr he) hr.le
  rw [Nat.cast_add,mul_add] at hc
  exact hc.trans (add_le_add le_rfl hb)
theorem atom (hn : 2 ≤ Fintype.card V) (hs : Separated ν) (hr : 0 < r)
    (P : Fin m → V) (F : V → Fin s → ℝ)
    (A : (Fin m → V) → V → Fin s → ℝ) (U : Finset V)
    (hm : (m:ℝ)+1 ≤ (C:ℝ)*Real.log (Fintype.card V))
    (hu : 100*(Uᶜ.card:ℝ) ≤ 8*Fintype.card V)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → 4*r ≤ loss (F x) (F y))
    (he : ν.E (fun g => ∑ x, loss (F x) (A (g ∘ P) (g x))) ≤ r*Fintype.card V/100) :
    ∃ g, Real.exp (-(C:ℝ)*(Real.log (Fintype.card V))^2) ≤ ν.w g := by
  obtain ⟨d,hd⟩ := decode P F A U hr hsep
  have hh := sum_le_sum (s := univ) fun g _ => mul_le_mul_of_nonneg_left (hd g) (ν.nonneg g)
  change ν.E _ ≤ ν.E _ at hh
  rw [ν.E_mul] at hh
  have hsum (c : ℝ) (f : Perm V → ℝ) :
      ν.E (fun g => c + f g) = c + ν.E f := by
    unfold Prob.E
    simp_rw [mul_add]
    rw [sum_add_distrib,← sum_mul,ν.total,one_mul]
  rw [hsum] at hh
  have he' : ν.E (fun g => (mistakes g (d (g ∘ P)):ℝ)) ≤ (Fintype.card V:ℝ)/10 := by
    apply le_of_mul_le_mul_left _ hr
    linarith only [hh,he,mul_le_mul_of_nonneg_left hu hr.le,
      mul_nonneg hr.le (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]
  obtain ⟨g,hg⟩ := Five.large_atom hn hm hs P d he'
  refine ⟨g,le_trans ?_ hg⟩
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (by omega)),sq]
  exact le_of_eq (congrArg Real.exp (by ring))
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv
noncomputable section
def potential (F D : ℝ) := F^4 + 100*D^2
lemma exchange_step (F D u v : ℝ) (hu : |u| ≤ 2) (hv : |v| ≤ 2) :
    potential (F+(v-u)) (D+(v^2-u^2)) - potential F D ≤
      4*F^3*(v-u) + 200*D*(v^2-u^2) + (16*F^2+896)*(u^2+v^2) := by
  have hu' : u^2 ≤ 4 := by nlinarith only [abs_le.mp hu]
  have hv' : v^2 ≤ 4 := by nlinarith only [abs_le.mp hv]
  have hd : (v-u)^2 ≤ 2*(u^2+v^2) := by linarith only [sq_nonneg (v+u)]
  have hL : 0 ≤ u^2+v^2 := by positivity
  have hd' : (v-u)^4 ≤ 32*(u^2+v^2) := by
    linarith only [pow_le_pow_left₀ (sq_nonneg _) hd 2,
      mul_le_mul_of_nonneg_right (add_le_add hu' hv') hL]
  have he : (v^2-u^2)^2 ≤ 8*(u^2+v^2) := by
    linarith only [mul_le_mul_of_nonneg_right (add_le_add hu' hv') hL,
      mul_nonneg (sq_nonneg u) (sq_nonneg v)]
  unfold potential
  linarith only [he,hd',mul_le_mul_of_nonneg_left hd (sq_nonneg F),
    sq_nonneg (F*(v-u)-(v-u)^2)]
lemma absorb_drift (F D Z : ℝ) (hz : 1/10^12 ≤ Z) :
    -4*F^3*F + 200*D*(20*Z-D) + (16*F^2+896)*(D+20*Z) ≤ 10^35*Z^2-F^4 := by
  have hh : 1 ≤ 10^24 * Z^2 := by linarith only [pow_le_pow_left₀ (by norm_num) hz 2]
  linarith only [sq_nonneg (F^2-8*D),sq_nonneg (F^2-160*Z),
    sq_nonneg (10*D-200*Z),sq_nonneg (D-448),sq_nonneg (Z-8960),
    sq_nonneg (F^2),sq_nonneg D,hh,sq_nonneg Z]
variable {V : Type} [Fintype V] [DecidableEq V]
lemma swap_sum (U : Finset V) (f : V → ℝ) {i j : V} (hi : i ∈ U) (hj : j ∈ Uᶜ) :
    ∑ k ∈ U, f (swap i j k) = (∑ k ∈ U, f k) + (f j - f i) := by
  have h : ∑ k ∈ U.erase i, f (swap i j k) = ∑ k ∈ U.erase i, f k := by
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨h₁,h₂⟩ := mem_erase.mp hk
    rw [swap_apply_of_ne_of_ne h₁ (fun he : k = j => mem_compl.mp hj (he ▸ h₂))]
  rw [← add_sum_erase U _ hi,swap_apply_left,h,← add_sum_erase U f hi]
  ring
lemma across_diff (U : Finset V) (f : V → ℝ) :
    ∑ i ∈ U, ∑ j ∈ Uᶜ, (f j - f i) =
      U.card*(∑ j, f j) - (Fintype.card V:ℝ)*(∑ i ∈ U, f i) := by
  have he : (U.card:ℝ) + ((Uᶜ).card:ℝ) = Fintype.card V := by
    exact_mod_cast (show U.card+(Uᶜ).card = Fintype.card V by
      rw [card_compl]; have := card_le_univ U; omega)
  simp_rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  rw [← sum_add_sum_compl U f,← he]
  ring
lemma across_add (U : Finset V) (f : V → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ U, ∑ j ∈ Uᶜ, (f i + f j) ≤
      (Fintype.card V:ℝ)*(∑ i ∈ U, f i) + U.card*(∑ j, f j) := by
  simp_rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
    (sum_nonneg fun i _ => hf i)) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf i
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Real
noncomputable section
variable {J : Type} [Fintype J] {Z : ℝ}
def gap : ℝ := 1/10^64
lemma gap_pos : 0 < gap := by unfold gap; positivity
lemma gap_le : gap ≤ 1 := by unfold gap; norm_num
lemma negative_exp (x : ℝ) (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x^2 := by
  rw [exp_neg,← one_div]
  refine (one_div_le_one_div_of_le (by positivity : 0 < x+1) (add_one_le_exp x)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [pow_nonneg hx 3]
lemma fourth_diff (x y : ℝ) : (x-y)^4 ≤ 8*(x^4+y^4) := by
  have h : (x-y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x+y)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (x^2-y^2)]
theorem laplace (w f g : J → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (hz : 0 < Z)
    (hd : Z/100 ≤ ∑ j, w j * (f j - g j)^2)
    (hf : ∑ j, w j * f j ^ 4 ≤ 10^50 * Z^2)
    (hg : ∑ j, w j * g j ^ 4 ≤ 10^50 * Z^2) :
    (∑ j, w j * exp (gap - (f j - g j)^2 / (10^60*Z))) ≤ 1-gap := by
  let a := 10^60*Z
  have ha : 0 < a := by unfold a; positivity
  let u (j : J) := (f j - g j)^2 / a
  have hu (j : J) : 0 ≤ u j := by unfold u; positivity
  have hl : 100*gap ≤ ∑ j, w j * u j := by
    unfold u
    simp_rw [← mul_div_assoc]
    rw [← sum_div,le_div_iff₀ ha]
    unfold a gap
    linarith only [hd]
  have hh : ∑ j, w j * u j ^ 2 ≤ gap := by
    have h := sum_le_sum (s := univ) fun j _ =>
      mul_le_mul_of_nonneg_left (fourth_diff (f j) (g j)) (hw j)
    simp_rw [← mul_assoc,mul_comm _ (8:ℝ),mul_assoc,mul_add] at h
    rw [sum_add_distrib,← mul_sum,← mul_sum] at h
    unfold u
    simp_rw [div_pow,← pow_mul,← mul_div_assoc]
    rw [← sum_div,div_le_iff₀ (by positivity)]
    unfold a gap
    linarith only [h,hf,hg,sq_nonneg Z]
  have hu' : (∑ j, w j * exp (-u j)) ≤ 1 - 2*gap := by
    refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (negative_exp _ (hu j)) (hw j)).trans ?_
    simp_rw [mul_add,mul_sub,mul_one]
    rw [sum_add_distrib,sum_sub_distrib,ht]
    linarith only [hl,hh,gap_pos]
  have h₁ : 1-2*gap ≤ exp (-gap)*(1-gap) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-gap)) (sub_nonneg.mpr gap_le)
    linarith only [h,sq_nonneg gap]
  apply le_of_mul_le_mul_left _ (exp_pos (-gap))
  rw [mul_sum]
  refine le_trans ?_ (hu'.trans h₁)
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  rw [mul_left_comm,← exp_add]
  unfold u a
  ring_nf
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Law Four.Dist Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {ξ : Prob V}
theorem second (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (U : Finset V) (f : V → ℝ) (hf : ∑ z, f z = 0) :
    ξ.E (fun g => (∑ z ∈ U, f (g z))^2) ≤
      (2*U.card/(Fintype.card V:ℝ))*(∑ z, f z^2) := by
  let n := (Fintype.card V:ℝ)
  have hn' : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ Fintype.card V by omega)
  have hp := zero_lt_one.trans_le hn'
  have hclose : Five.Close ξ 6 (n^(-50:ℝ)) := fun x y =>
    (hξ 6 le_rfl x y).trans (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num))
  let d := √(∑ z, f z^2)
  have hd : d^2 = ∑ z, f z^2 := sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hd' : 0 ≤ d := sqrt_nonneg _
  have hle (z : V) : |f z| ≤ d := by
    apply le_of_sq_le_sq _ hd'
    rw [sq_abs,hd]
    exact single_le_sum (f := fun z => f z^2) (fun _ _ => sq_nonneg _) (mem_univ z)
  by_cases h₀ : U = ∅
  · simp [h₀,Prob.E_const]
  by_cases h : d = 0
  · have hzero (z : V) : f z = 0 := abs_nonpos_iff.mp ((hle z).trans_eq h)
    simp [hzero,Prob.E_const]
  have hpos := hd'.lt_of_ne (Ne.symm h)
  let a z := f z / d
  have ha (z : V) : |a z| ≤ 1 := by
    unfold a
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos,one_mul]
    exact hle z
  have h₁ := sample_transfer hn hclose U a ha (r := 2) le_rfl
  have he (p : Prob V) : p.E (fun g => (∑ z ∈ U, f (g z))^2) =
      d^2*p.E (fun g => (∑ z ∈ U, a (g z))^2) := by
    rw [← p.E_mul]
    refine congrArg p.E (funext fun g => ?_)
    unfold a
    rw [← sum_div,div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 h)]
  have h₂ := sample_variance U f 0 (by rw [hf,mul_zero])
  simp only [mul_zero,sub_zero] at h₂
  have hs : (1:ℝ) ≤ U.card := by
    exact_mod_cast (show 1 ≤ U.card from card_pos.mpr (nonempty_iff_ne_empty.mpr h₀))
  have h₃ : 1/n^2 ≤ U.card/n := by
    rw [div_le_div_iff₀ (by positivity) hp,sq,one_mul,← mul_assoc]
    exact le_mul_of_one_le_left hp.le (one_le_mul_of_one_le_of_one_le hs hn')
  have hu := mul_le_mul_of_nonneg_left ((abs_le.mp h₁).2.trans h₃) (sq_nonneg d)
  rw [mul_sub,← he,← he] at hu
  rw [← hd] at h₂ ⊢
  simp only [div_eq_mul_inv] at hu ⊢
  linarith only [h₂,hu]
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Law Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m s : ℕ}
abbrev Test (V : Type) := Fin 3 → V
abbrev Predictor (V : Type) (m : ℕ) := (Fin m → V) → V → Test V → ℝ
abbrev Profile (V : Type) := V → Test V → ℝ
def uniform (V : Type) [Fintype V] (_ : Test V) := (Fintype.card (Test V):ℝ)⁻¹
omit [DecidableEq V] in
lemma uniform_nn (b : Test V) : 0 ≤ uniform V b := by unfold uniform; positivity
omit [DecidableEq V] in
lemma uniform_total (hn : 0 < Fintype.card V) : ∑ b, uniform V b = 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp hn
  unfold uniform
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
def error (ν : Prob V) (P : Fin m → V) (A : Predictor V m) (F : Profile V) (b : Test V) :=
  ν.E fun g => ∑ x, (F x b - A (g ∘ P) (g x) (g ∘ b))^2
lemma error_nn (ν : Prob V) (P : Fin m → V) (A : Predictor V m) (F : Profile V) (b : Test V) :
    0 ≤ error ν P A F b :=
  sum_nonneg fun g _ => mul_nonneg (ν.nonneg g) (sum_nonneg fun _ _ => sq_nonneg _)
def price (ν : Prob V) (P : Fin m → V) (A : Predictor V m) (F : Profile V) :=
  ∑ b, uniform V b * error ν P A F b
lemma price_nn (ν : Prob V) (P : Fin m → V) (A : Predictor V m) (F : Profile V) :
    0 ≤ price ν P A F :=
  sum_nonneg fun b _ => mul_nonneg (uniform_nn b) (error_nn _ _ _ _ _)
abbrev Label (m s : ℕ) := Fin m ⊕ (Fin s × Fin 3)
def list (P : Fin m → V) (q : Fin s → Test V) :
    Fin (Fintype.card (Label m s)) → V :=
  (Sum.elim P (fun a : Fin s × Fin 3 => q a.1 a.2)) ∘
    (Fintype.equivFin (Label m s)).symm
def recover (A : Predictor V m)
    (Q : Fin (Fintype.card (Label m s)) → V) (x : V) (i : Fin s) : ℝ :=
  let L := Q ∘ Fintype.equivFin (Label m s)
  A (fun j => L (.inl j)) x (fun k => L (.inr (i,k)))
omit [Fintype V] [DecidableEq V] in
lemma recover_image (A : Predictor V m) (P : Fin m → V) (q : Fin s → Test V)
    (g : Perm V) (x : V) (i : Fin s) :
    recover (s := s) A (g ∘ list P q) x i = A (g ∘ P) x (g ∘ q i) := by
  simp [recover,list,Function.comp_def]
lemma joint_error (ν : Prob V) (P : Fin m → V) (A : Predictor V m)
    (F : Profile V) (q : Fin s → Test V) :
    ν.E (fun g => ∑ x, loss (F x ∘ q) (recover (s := s) A (g ∘ list P q) (g x))) =
      ∑ i, error ν P A F (q i) := by
  unfold loss error Prob.E
  simp_rw [recover_image,Function.comp_apply]
  rw [sum_comm (s := univ) (t := univ) (f := fun i g =>
    ν.w g * ∑ x, (F x (q i) - A (g ∘ P) (g x) (g ∘ q i))^2)]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_sum,sum_comm]
def signal (U : Finset V) (c : V → Test V → V → ℝ) (h : Perm V) : Profile V :=
  fun x b => ∑ z ∈ U, c x b (h z)
def Spread (Z : ℝ) (F : Profile V) : Prop :=
  ∃ D : Finset V, 95*Fintype.card V ≤ 100*D.card ∧
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      Z/100 ≤ ∑ b, uniform V b * (F x b - F y b)^2
def moment (F : Profile V) (x : V) := ∑ b, uniform V b * F x b ^ 4
omit [DecidableEq V] in
lemma moment_nn (F : Profile V) (x : V) : 0 ≤ moment F x :=
  sum_nonneg fun b _ => mul_nonneg (uniform_nn b) (by positivity)
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Real Five
open scoped Classical
noncomputable section
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] {s : ℕ} {Z : ℝ}
def distinguish (U : Finset V) (F : V → J → ℝ) (Z : ℝ) (q : Fin s → J) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    (s:ℝ)*Z/10^4 ≤ loss (F x ∘ q) (F y ∘ q)
lemma weight_power (w a : J → ℝ) :
    ∑ q : Fin s → J, trials w q * exp (∑ i, a (q i)) =
      (∑ j, w j * exp (a j))^s := by
  let b (j : J) := w j * exp (a j)
  have h : (∑ j, w j * exp (a j))^s = ∏ _i : Fin s, ∑ j, b j := by
    rw [prod_const,card_univ,Fintype.card_fin]
  rw [h,Fintype.prod_sum (κ := fun _ : Fin s => J) (fun _ => b)]
  refine sum_congr rfl fun q _ => ?_
  unfold trials b
  rw [exp_sum,prod_mul_distrib]
omit [Fintype J] in
lemma small_loss (f g : J → ℝ) (q : Fin s → J) (hz : 0 < Z)
    (h : loss (f ∘ q) (g ∘ q) < (s:ℝ)*Z/10^4) :
    1 ≤ exp (∑ i, (gap - (f (q i) - g (q i))^2/(10^60*Z))) := by
  rw [one_le_exp_iff,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← sum_div,sub_nonneg,div_le_iff₀ (by positivity)]
  simp only [loss,Function.comp_apply] at h
  unfold gap
  linarith only [h]
theorem select_tests (U : Finset V) (w : J → ℝ) (F : V → J → ℝ) (cost : J → ℝ)
    {B : ℝ} (hb : 0 < B) (hc : ∀ j, 0 ≤ cost j)
    (hn : 2 ≤ Fintype.card V) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (hz : 0 < Z) (hs : 4*log (Fintype.card V) ≤ gap*(s:ℝ))
    (hfour : ∀ x ∈ U, ∑ j, w j * (F x j)^4 ≤ 10^50*Z^2)
    (hpair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → Z/100 ≤ ∑ j, w j * (F x j - F y j)^2)
    (he : (s:ℝ) * ∑ j, w j * cost j ≤ B/3) :
    ∃ q : Fin s → J, distinguish U F Z q ∧ ∑ i, cost (q i) ≤ B := by
  let a (z : V × V) (j : J) := gap - (F z.1 j - F z.2 j)^2/(10^60*Z)
  let c (z : V × V) (q : Fin s → J) : ℝ :=
    if z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2 then
      trials w q * exp (∑ i, a z (q i)) else 0
  have hc' (z : V × V) (q : Fin s → J) : 0 ≤ c z q := by
    unfold c
    split
    · exact mul_nonneg (trials_nn w hw _) (exp_pos _).le
    exact le_rfl
  have hm (z : V × V) : ∑ q, c z q ≤ (1-gap)^s := by
    by_cases h : z.1 ∈ U ∧ z.2 ∈ U ∧ z.1 ≠ z.2
    · simp only [c,if_pos h]
      rw [weight_power]
      exact pow_le_pow_left₀ (sum_nonneg fun j _ => mul_nonneg (hw j) (exp_pos _).le)
        (laplace w _ _ hw ht hz (hpair _ h.1 _ h.2.1 h.2.2)
          (hfour _ h.1) (hfour _ h.2.1)) _
    · simp only [c,h,↓reduceIte,sum_const_zero]
      exact pow_nonneg (sub_nonneg.mpr gap_le) _
  have hq (q : Fin s → J) :
      trials w q ≤ (if distinguish U F Z q then trials w q else 0) + ∑ z, c z q := by
    split
    · exact le_add_of_nonneg_right (sum_nonneg fun z _ => hc' z q)
    rename_i h
    unfold distinguish at h
    push Not at h
    obtain ⟨x,hx,y,hy,hxy,h⟩ := h
    rw [zero_add]
    refine le_trans ?_ (single_le_sum (f := fun z => c z q) (fun z _ => hc' z q)
      (mem_univ (x,y)))
    unfold c
    rw [if_pos (show x ∈ U ∧ y ∈ U ∧ x ≠ y from ⟨hx,hy,hxy⟩)]
    exact le_mul_of_one_le_right (trials_nn w hw q) (small_loss _ _ q hz h)
  have h := sum_le_sum (s := univ) fun q _ => hq q
  rw [trials_total w ht,sum_add_distrib,← sum_filter,sum_comm (f := fun q z => c z q)] at h
  have hu := sum_le_sum (s := univ) fun z _ => hm z
  rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,← sq] at hu
  have half : 1/2 ≤ ∑ q ∈ (univ : Finset (Fin s → J)).filter (distinguish U F Z), trials w q := by
    linarith only [h,hu,logarithmic_trials hn gap_le hs]
  obtain ⟨q,h₁,h₂⟩ := Four.choose_trial (trials w) (fun q => ∑ i, cost (q i)) _ hb
    (trials_nn w hw) (fun q => sum_nonneg fun _ _ => hc _) half
    ((Four.trials_cost w cost ht).trans_le he)
  exact ⟨q,(mem_filter.mp h₁).2,h₂⟩
end
end Hexagon.Observe
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Polar
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ε : ℝ}
omit [FiniteDimensional ℝ E] in
lemma coordinates {I : Type*} [Fintype I] (f : OrthonormalBasis I ℝ E)
    {x y : E} (h : ∀ i, ⟪f i,x⟫ = ⟪f i,y⟫) : x = y :=
  calc
    _ = ∑ i, ⟪f i,x⟫ • f i := (f.sum_repr' x).symm
    _ = ∑ i, ⟪f i,y⟫ • f i := by simp only [h]
    _ = _ := f.sum_repr' y
end
end Hexagon.Polar
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Observe
open Finset Equiv Five Law
noncomputable section
theorem combined_choice {J : Type} [Fintype J] (w T E : J → ℝ) (H : Finset J)
    {n Z : ℝ} (hn : 0 < n) (hz : 0 < Z) (hw : ∀ j, 0 ≤ w j)
    (ht : ∀ j, 0 ≤ T j) (he : ∀ j, 0 ≤ E j)
    (hh : 1/2 ≤ ∑ j ∈ H, w j)
    (ht' : ∑ j, w j * T j ≤ 10^36*n*Z^2)
    (he' : ∑ j, w j * E j ≤ n*Z/10^20) :
    ∃ j ∈ H, T j ≤ 10^39*n*Z^2 ∧ E j ≤ n*Z/10^9 := by
  let a := 10^48*Z
  have ha : 0 < a := by unfold a; positivity
  have hbound : (∑ j, w j * (T j + a*E j)) ≤ 10^39*n*Z^2/3 := by
    simp_rw [mul_add,mul_left_comm _ a (E _)]
    rw [sum_add_distrib,← mul_sum]
    have h := mul_le_mul_of_nonneg_left he' ha.le
    unfold a at h
    linarith only [ht',h,mul_pos hn (sq_pos_of_pos hz)]
  obtain ⟨j,hj,h⟩ := Four.choose_trial w (fun j => T j + a*E j) H
    (by positivity : 0 < 10^39*n*Z^2) hw
    (fun j => add_nonneg (ht _) (mul_nonneg ha.le (he _))) hh hbound
  refine ⟨j,hj,(le_add_of_nonneg_right (mul_nonneg ha.le (he j))).trans h,?_⟩
  apply le_of_mul_le_mul_left _ ha
  unfold a at h ⊢
  linarith only [ht j,h]
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {ξ ν : Prob V} {t θ : ℝ} {m : ℕ} {w : I → ℝ} {U : I → Finset V} {c : I → V → Test V → V → ℝ} {P : I → Perm V → Fin m → V} {A : Predictor V m}
structure Input (ξ ν : Prob V) (t θ : ℝ) (w : I → ℝ)
    (U : I → Finset V) (c : I → V → Test V → V → ℝ)
    (P : I → Perm V → Fin m → V) (A : Predictor V m) : Prop where
  degree : 4 ≤ Fintype.card V
  large : 1 ≤ Real.log (Fintype.card V)
  strong : Strong ξ 6
  separated : Separated ν
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  scale : 1 ≤ t
  lower : 1/10^12 ≤ t*θ
  length : (m:ℝ) ≤ 10^30*Real.log (Fintype.card V)
  zero : ∀ i x b, ∑ z, c i x b z = 0
  bound : ∀ i x b z, |c i x b z| ≤ 2
  squares : ∀ i x b, ∑ z, c i x b z ^ 2 ≤ 10*(Fintype.card V:ℝ)*θ
  spread : ∃ H : Finset (I × Perm V),
    9/10 ≤ ∑ p ∈ H, w p.1 * ξ.w p.2 ∧
    ∀ p ∈ H, ((U p.1).card:ℝ) ≤ 2*t ∧ Spread (t*θ) (signal (U p.1) (c p.1) p.2)
  prediction : (∑ i, w i * ξ.E (fun h => price ν (P i h) A (signal (U i) (c i) h))) ≤
    Fintype.card V*(t*θ)/10^20
omit [DecidableEq V] in
lemma total_moment_nn (F : Profile V) : 0 ≤ ∑ x, moment F x :=
  sum_nonneg fun x _ => moment_nn F x
theorem Input.choose (D : Input ξ ν t θ w U c P A)
    (hfour : ∀ i, ((U i).card:ℝ) ≤ 2*t →
      ξ.E (fun h => ∑ x, moment (signal (U i) (c i) h) x) ≤ 10^36*Fintype.card V*(t*θ)^2) :
    ∃ i h, let F := signal (U i) (c i) h
      Spread (t*θ) F ∧ (∑ x, moment F x) ≤ 10^39*Fintype.card V*(t*θ)^2 ∧
        price ν (P i h) A F ≤ Fintype.card V*(t*θ)/10^9 := by
  let Z := t*θ
  let n := Fintype.card V
  let μ (p : I × Perm V) := w p.1 * ξ.w p.2
  let T (p : I × Perm V) := if ((U p.1).card:ℝ) ≤ 2*t then
      ∑ x, moment (signal (U p.1) (c p.1) p.2) x else 0
  let E (p : I × Perm V) := price ν (P p.1 p.2) A (signal (U p.1) (c p.1) p.2)
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) D.degree)
  have hz : 0 < Z := lt_of_lt_of_le (by norm_num) D.lower
  have hμ (p) : 0 ≤ μ p := mul_nonneg (D.nn _) (ξ.nonneg _)
  have ht (p) : 0 ≤ T p := by
    unfold T
    split
    · exact total_moment_nn _
    exact le_rfl
  have he (p) : 0 ≤ E p := price_nn _ _ _ _
  have hh : ∑ p, μ p * T p ≤ 10^36*n*Z^2 := by
    rw [Fintype.sum_prod_type]
    have heq : 10^36*n*Z^2 = ∑ i, w i * (10^36*n*Z^2) := by rw [← sum_mul,D.total,one_mul]
    rw [heq]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : ((U i).card:ℝ) ≤ 2*t
    · simp only [μ,T,if_pos hi,mul_assoc (w i) (ξ.w _),← mul_sum]
      exact mul_le_mul_of_nonneg_left (hfour i hi) (D.nn i)
    simp only [μ,T,hi,↓reduceIte,mul_zero,sum_const_zero]
    exact mul_nonneg (D.nn _) (by positivity)
  have hp : ∑ p, μ p * E p ≤ n*Z/10^20 := by
    rw [Fintype.sum_prod_type]
    simp only [μ,E,mul_assoc,← mul_sum]
    exact D.prediction
  obtain ⟨H,hH,hgood⟩ := D.spread
  obtain ⟨⟨i,h⟩,hmem,h₁,h₂⟩ := combined_choice μ T E H hn hz hμ ht he
    ((by norm_num : (1:ℝ)/2 ≤ 9/10).trans hH) hh hp
  obtain ⟨hi,hs⟩ := hgood (i,h) hmem
  simp only [T,if_pos hi] at h₁
  exact ⟨i,h,hs,h₁,h₂⟩
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Law Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {Z : ℝ}
def value (U : Finset V) (f : V → ℝ) :=
  potential (∑ i ∈ U, f i) (∑ i ∈ U, f i ^ 2)
theorem drift (U : Finset V) (f : V → ℝ)
    (hz : 1/10^12 ≤ Z) (hf : ∑ i, f i = 0) (hb : ∀ i, |f i| ≤ 2)
    (hs : U.card * (∑ i, f i ^ 2) ≤ 20*(Fintype.card V:ℝ)*Z) :
    ∑ i ∈ U, ∑ j ∈ Uᶜ, (value U (f ∘ swap i j) - value U f) ≤
      (Fintype.card V:ℝ)*(10^35*Z^2 - (∑ i ∈ U, f i)^4) := by
  let F := ∑ i ∈ U, f i
  let D := ∑ i ∈ U, f i ^ 2
  let n := (Fintype.card V:ℝ)
  have hd : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have h (i j : V) (hi : i ∈ U) (hj : j ∈ Uᶜ) :
      value U (f ∘ swap i j) - value U f ≤
        4*F^3*(f j - f i) + 200*D*(f j^2 - f i^2) +
          (16*F^2+896)*(f i^2 + f j^2) := by
    unfold value
    simp only [Function.comp_apply]
    rw [swap_sum U f hi hj,swap_sum U (fun z => f z ^ 2) hi hj]
    exact exchange_step F D _ _ (hb i) (hb j)
  have hall := sum_le_sum (s := U) fun i hi =>
    sum_le_sum (s := Uᶜ) fun j hj => h i j hi hj
  refine hall.trans ?_
  simp only [sum_add_distrib,← mul_sum]
  have h₁ : (∑ i ∈ U, ∑ j ∈ Uᶜ, (f j - f i)) = -n*F := by
    rw [across_diff,hf,mul_zero,zero_sub,neg_mul]
  have h₂ : (∑ i ∈ U, ∑ j ∈ Uᶜ, (f j^2 - f i^2)) ≤ n*(20*Z-D) := by
    rw [across_diff U (fun i => f i ^ 2)]
    unfold n D
    linarith only [hs]
  have h₃ : (∑ i ∈ U, ∑ j ∈ Uᶜ, (f i^2 + f j^2)) ≤ n*(D+20*Z) := by
    apply (across_add U (fun i => f i ^ 2) (fun _ => sq_nonneg _)).trans
    unfold n D
    linarith only [hs]
  simp only [sum_add_distrib] at h₃
  rw [h₁]
  change _ ≤ n * (10^35*Z^2-F^4)
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 200*D by positivity),
    mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 16*F^2+896 by positivity),
    mul_le_mul_of_nonneg_left (absorb_drift F D Z hz) (show 0 ≤ n by unfold n; positivity)]
lemma stationarity (U : Finset V) (c : V → ℝ) :
    (Prob.unif V).E (fun h =>
      ∑ i ∈ U, ∑ j ∈ Uᶜ, (value U ((c ∘ h) ∘ swap i j) - value U (c ∘ h))) = 0 := by
  rw [e_sum _ U (fun i h => ∑ j ∈ Uᶜ,
    (value U ((c ∘ h) ∘ swap i j) - value U (c ∘ h)))]
  refine sum_eq_zero fun i _ => ?_
  rw [e_sum _ Uᶜ (fun j h => value U ((c ∘ h) ∘ swap i j) - value U (c ∘ h))]
  refine sum_eq_zero fun j _ => ?_
  rw [Prob.E_sub,sub_eq_zero]
  exact e_right (swap i j) (fun h => value U (c ∘ h))
theorem fourth_uniform (hn : 0 < Fintype.card V)
    (U : Finset V) (c : V → ℝ)
    (hz : 1/10^12 ≤ Z) (hf : ∑ i, c i = 0) (hb : ∀ i, |c i| ≤ 2)
    (hs : U.card * (∑ i, c i ^ 2) ≤ 20*(Fintype.card V:ℝ)*Z) :
    (Prob.unif V).E (fun h => (∑ i ∈ U, c (h i))^4) ≤ 10^35*Z^2 := by
  have h (g : Perm V) := drift U (c ∘ g) hz ((Equiv.sum_comp g c).trans hf) (fun i => hb (g i))
    (by simp only [Function.comp_apply]; rw [Equiv.sum_comp g (fun i => c i ^ 2)]; exact hs)
  have h' := e_mono (Prob.unif V) h
  rw [stationarity,Prob.E_mul,Prob.E_sub,Prob.E_const] at h'
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h' (Nat.cast_pos.mpr hn))
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Law Four.Dist Five Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {ξ : Prob V} {t θ : ℝ}
lemma small_error {s n : ℕ} (hn : 1 ≤ n) (hs : s ≤ n) :
    (s:ℝ)^4 * (n:ℝ)^(-100:ℝ) ≤ 1 := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hp.le,show (100:ℝ) = ((100:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hs) 4).trans
    (pow_le_pow_right₀ (by exact_mod_cast hn) (by decide))
theorem fourth (hn : 4 ≤ Fintype.card V) (hξ : Strong ξ 6)
    (ht : 1 ≤ t) (hz : 1/10^12 ≤ t*θ)
    (U : Finset V) (hu : (U.card:ℝ) ≤ 2*t) (c : V → ℝ)
    (hf : ∑ i, c i = 0) (hb : ∀ i, |c i| ≤ 2)
    (hc : ∑ i, c i ^ 2 ≤ 10*(Fintype.card V:ℝ)*θ) :
    ξ.E (fun h => (∑ i ∈ U, c (h i))^4) ≤ 10^36*(t*θ)^2 := by
  have hn' : 1 ≤ Fintype.card V := by omega
  have hs : U.card * (∑ i, c i ^ 2) ≤ 20*(Fintype.card V:ℝ)*(t*θ) := by
    linarith only [mul_le_mul hu hc (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)]
  have h₀ := fourth_uniform hn' U c hz hf hb hs
  let f (i : V) (g : Perm V) := c (g i)/2
  have h₁ (i : V) (g : Perm V) : |f i g| ≤ 1 := by
    unfold f
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hb (g i)]
  have h₂ (i : V) : LocalOn (insert i ∅) (f i) := by
    intro g h he
    unfold f
    rw [he i (mem_insert_self _ _)]
  have h := transfer_power (err_of_close (hξ 4 (by decide))) hn U f h₁ 4
    (S := ∅) (by simp) h₂
  have hh := (le_abs_self _).trans (h.trans (small_error hn' (card_le_univ _)))
  have he (p : Prob V) :
      p.E (fun g => (∑ i ∈ U, c (g i))^4) =
        16 * p.E (fun g => (∑ i ∈ U, f i g)^4) := by
    rw [← p.E_mul]
    refine congrArg p.E (funext fun g => ?_)
    unfold f
    rw [← sum_div]
    ring
  rw [he] at h₀ ⊢
  linarith only [h₀,hh,pow_le_pow_left₀ (by norm_num) hz 2]
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Five Four
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {θ : ℝ}
abbrev Kernel (V : Type) := V → Test V → V → ℝ
def Control (K : Kernel V) (θ : ℝ) : Prop :=
  ∀ d : V → ℝ,
    (∑ b, uniform V b * ∑ x, (∑ z, d z * K x b z)^2) ≤
      16*Fintype.card V*θ*(∑ z, d z ^ 2)
omit [DecidableEq V] in
theorem Control.permute {K : Kernel V} (hk : Control K θ) (g e : Perm V) (d : V → ℝ) :
    (∑ b, uniform V b * ∑ x, (∑ z, d z * K (g x) (g ∘ b) (e z))^2) ≤
      16*Fintype.card V*θ*(∑ z, d z ^ 2) := by
  let L (b : Test V) (x : V) := (∑ z, d (e.symm z) * K x b z)^2
  let G : Test V ≃ Test V := Equiv.arrowCongr (Equiv.refl (Fin 3)) g
  have hl (b : Test V) (x : V) :
      L (G b) (g x) = (∑ z, d z * K (g x) (g ∘ b) (e z))^2 := by
    unfold L
    rw [← Equiv.sum_comp e (fun z => d (e.symm z) * K (g x) (G b) z)]
    simp only [e.symm_apply_apply]
    rfl
  have hs (b : Test V) : (∑ x, L (G b) (g x)) = ∑ x, L (G b) x := Equiv.sum_comp g _
  have he : (∑ z, d (e.symm z)^2) = ∑ z, d z ^ 2 := Equiv.sum_comp e.symm (fun z => d z^2)
  calc
    _ = ∑ b, uniform V (G b) * ∑ x, L (G b) (g x) := by simp_rw [hl]; rfl
    _ = ∑ b, uniform V b * ∑ x, L b x := by
      simp_rw [hs]
      exact Equiv.sum_comp G (fun b => uniform V b * ∑ x, L b x)
    _ ≤ _ := by rw [← he]; exact hk (fun z => d (e.symm z))
lemma sum_indicator (U : Finset V) (f : V → ℝ) :
    (∑ z ∈ U, f z) = ∑ z, bit U z * f z := by
  simp only [bit,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
lemma indicator_change (U W : Finset V) (g : Perm V) :
    (∑ z, (bit U z - bit W (g z))^2) = setChange U W g := by
  refine sum_congr rfl fun z _ => ?_
  unfold bit
  split_ifs <;> norm_num
theorem Control.change {K : Kernel V} (hk : Control K θ) (g e : Perm V) (U W : Finset V) :
    (∑ b, uniform V b * ∑ x,
      ((∑ z ∈ U, K (g x) (g ∘ b) (e z)) - (∑ z ∈ W, K (g x) (g ∘ b) z))^2) ≤
      16*Fintype.card V*θ*setChange U W e := by
  have h (f : V → ℝ) :
      ((∑ z ∈ U, f (e z)) - (∑ z ∈ W, f z)) =
        ∑ z, (bit U z - bit W (e z)) * f (e z) := by
    rw [sum_indicator U,sum_indicator W,← Equiv.sum_comp e (fun z => bit W z * f z),
      ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => (sub_mul _ _ _).symm
  have he (b : Test V) (x : V) := h (K (g x) (g ∘ b))
  simp_rw [he]
  rw [← indicator_change]
  exact hk.permute g e _
theorem change_triangle (U T W : Finset V) (h g : Perm V) :
    setChange U W (g*h) ≤ setChange U T h + setChange T W g := by
  unfold setChange
  rw [← Equiv.sum_comp h (fun z => |bit T z - bit W (g z)|),← sum_add_distrib]
  exact sum_le_sum fun z _ => abs_sub_le _ (bit T (h z)) _
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Law Five Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} {ν : Prob V} {Z : ℝ}
lemma trim (F : Profile V) (D : Finset V)
    (hz : 0 < Z) (hd : 95*Fintype.card V ≤ 100*D.card)
    (hfour : ∑ x, moment F x ≤ 10^39*Fintype.card V*Z^2) :
    ∃ U ⊆ D, 100*(Uᶜ.card:ℝ) ≤ 8*Fintype.card V ∧
      ∀ x ∈ U, moment F x ≤ 10^50*Z^2 := by
  let U := D.filter fun x => moment F x ≤ 10^50*Z^2
  let B := D.filter fun x => ¬ moment F x ≤ 10^50*Z^2
  have hb : B.card*(10^50*Z^2) ≤ 10^39*Fintype.card V*Z^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ hfour
    exact (sum_le_sum fun x hx => (lt_of_not_ge (mem_filter.mp hx).2).le).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => moment_nn F x)
  have hsmall : 100*B.card ≤ Fintype.card V := by
    have h : 100*(B.card:ℝ) ≤ Fintype.card V := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hz)
      linarith only [hb,mul_nonneg (Nat.cast_nonneg B.card) (sq_nonneg Z)]
    exact_mod_cast h
  have he : U.card+B.card = D.card := card_filter_add_card_filter_not (s := D) (fun x => moment F x ≤ 10^50*Z^2)
  refine ⟨U,filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2⟩
  exact_mod_cast (show 100*Uᶜ.card ≤ 8*Fintype.card V by rw [card_compl]; omega)
theorem recover_atom (hn : 2 ≤ Fintype.card V) (hl : 1 ≤ log (Fintype.card V))
    (hν : Separated ν) (hz : 0 < Z) (P : Fin m → V) (A : Predictor V m) (F : Profile V)
    (hm : (m:ℝ) ≤ 10^30*log (Fintype.card V)) (hs : Spread Z F)
    (hfour : ∑ x, moment F x ≤ 10^39*Fintype.card V*Z^2)
    (hprice : price ν P A F ≤ Fintype.card V*Z/10^9) :
    ∃ g, exp (-(10:ℝ)^66*(log (Fintype.card V))^2) ≤ ν.w g := by
  let n := Fintype.card V
  let s := ⌈4*10^64*log n⌉₊
  let r := (s:ℝ)*Z/40000
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl' : 0 < log n := zero_lt_one.trans_le hl
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have hr : 0 < r := by unfold r; positivity
  have hlower : 4*log n ≤ gap*(s:ℝ) := by
    have hs₀ : 4*10^64*log n ≤ (s:ℝ) := Nat.le_ceil _
    unfold gap
    linarith only [hs₀]
  have hupper : (Fintype.card (Label m s):ℝ)+1 ≤ ((10^66:ℕ):ℝ)*log n := by
    simp only [Label,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have h : (s:ℝ) < 4*10^64*log n + 1 := Nat.ceil_lt_add_one (by positivity)
    change (m:ℝ) ≤ 10^30*log n at hm
    change 1 ≤ log n at hl
    linarith only [h,hm,hl]
  obtain ⟨D,hd,hsep⟩ := hs
  obtain ⟨U,hu,hsize,hf⟩ := trim F D hz hd hfour
  have he : (s:ℝ) * ∑ b, uniform V b * error ν P A F b ≤ r*n/100/3 := by
    change (s:ℝ) * price ν P A F ≤ _
    unfold r
    change _ ≤ n*Z/10^9 at hprice
    linarith only [mul_le_mul_of_nonneg_left hprice hs'.le,
      mul_pos hs' (mul_pos hn' hz)]
  obtain ⟨q,hq,hc⟩ := select_tests U (uniform V) F (error ν P A F)
    (show 0 < r*n/100 by positivity) (error_nn _ _ _ _) hn uniform_nn
    (uniform_total (by omega)) hz hlower hf
    (fun x hx y hy => hsep x (hu hx) y (hu hy)) he
  have hsep' (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ U) (hxy : x ≠ y) :
      4*r ≤ loss (F x ∘ q) (F y ∘ q) := by
    unfold r
    linarith only [hq x hx y hy hxy]
  have h := atom hn hν hr (list P q) (fun x => F x ∘ q) (recover (s := s) A) U
    hupper hsize hsep' ((joint_error ν P A F q).trans_le hc)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Four Law Four.Dist
noncomputable section
variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R]
lemma avg_add (p : Prob V) (f h : Perm V → ℝ) :
    p.E (fun g => f g + h g) = p.E f + p.E h := by
  simp only [Prob.E,mul_add,sum_add_distrib]
lemma avg_weights (p : Prob V) (w : J → ℝ) (f : J → Perm V → ℝ) :
    p.E (fun g => ∑ j, w j * f j g) = ∑ j, w j * p.E (f j) := by
  rw [e_sum _ univ (fun j g => w j * f j g)]
  exact sum_congr rfl fun j _ => p.E_mul (w j) (f j)
lemma avg_swap (p q : Prob V) (f : Perm V → Perm V → ℝ) :
    p.E (fun g => q.E (fun h => f g h)) = q.E (fun h => p.E (fun g => f g h)) :=
  avg_weights p q.w (fun h g => f g h)
def move (S : Scheme V) (h : Perm V) := (S.action h).choose
omit [Fintype V] [DecidableEq V] in
lemma move_spec (S : Scheme V) (h : Perm V) (i : S.I) :
    S.w (move S h i) = S.w i ∧ S.W i h = S.U (move S h i) :=
  (S.action h).choose_spec i
def combined (S : Scheme V) (ξ ν : Prob V) (i : S.I) :=
  ξ.E fun h => ν.E fun g => setChange (S.U i) (S.W (move S h i) g) (g*h)
theorem combined_bound (S : Scheme V) (ξ ν : Prob V) :
    ∑ i, S.w i * combined S ξ ν i ≤ S.transport ξ + S.transport ν := by
  let d (i : S.I) := ν.E fun g => setChange (S.U i) (S.W i g) g
  have h (i : S.I) : combined S ξ ν i ≤
      ξ.E (fun h => setChange (S.U i) (S.W i h) h) + ξ.E (fun h => d (move S h i)) := by
    rw [← avg_add]
    refine e_mono ξ fun h => ?_
    have he := e_mono ν fun g =>
      change_triangle (S.U i) (S.W i h) (S.W (move S h i) g) h g
    rw [avg_add,Prob.E_const] at he
    refine he.trans_eq ?_
    exact congrArg (fun T => setChange (S.U i) (S.W i h) h +
      ν.E (fun g => setChange T (S.W (move S h i) g) g)) (move_spec S h i).2
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (S.nn i)).trans_eq ?_
  simp_rw [mul_add]
  rw [sum_add_distrib,← avg_weights ξ S.w (fun i h => d (move S h i))]
  have hm (h : Perm V) : (∑ i, S.w i * d (move S h i)) = S.transport ν := by
    refine Fintype.sum_equiv (move S h) _ _ fun i => ?_
    rw [(move_spec S h i).1]
  simp_rw [hm,Prob.E_const]
  rfl
abbrev Slots (S : Scheme V) (R : Type) := S.K ⊕ R
def pack (S : Scheme V) (X : R → V) (i : S.I) (h : Perm V) :
    Fin (Fintype.card (Slots S R)) → V :=
  Sum.elim (S.P (move S h i)) X ∘ (Fintype.equivFin (Slots S R)).symm
def predict (S : Scheme V) (K : (R → V) → Kernel V) :
    Predictor V (Fintype.card (Slots S R)) :=
  fun Q x b =>
    let L := Q ∘ Fintype.equivFin (Slots S R)
    ∑ z ∈ S.R (fun j => L (.inl j)), K (fun j => L (.inr j)) x b z
omit [Fintype V] [DecidableEq V] in
lemma predict_image (S : Scheme V) (K : (R → V) → Kernel V) (X : R → V)
    (i : S.I) (h g : Perm V) (x : V) (b : Test V) :
    predict S K (g ∘ pack S X i h) x b =
      ∑ z ∈ S.W (move S h i) g, K (g ∘ X) x b z := by
  simp [predict,pack,S.decode,Function.comp_def]
end
end Hexagon.Observe
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Batch
open Finset Law Equiv LowDegree Five Four Four.Grow Block
noncomputable section
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] {q : ℕ} {d a : ℝ} {p : Prob V} {G : Fin q → (J → V) → Edges V}
def batch (G : Fin q → (J → V) → Edges V) (P : J → V) : Edges V := join (fun i => G i P)
theorem batch_mass [Nonempty V]
    (hm : ∀ i, (1-10*a)*Fintype.card V*d ≤ avg fun P => ((G i P).card:ℝ))
    (ho : ∀ i j, i ≠ j → avg (fun P => hit (G i P) (G j P)) ≤ 4*d^2) :
    (1-10*a)*Fintype.card V*(q*d) - 4*(q*d)^2 ≤
      avg fun P => ((batch G P).card:ℝ) := by
  let c (P : J → V) (i j : Fin q) := if i = j then 0 else hit (G i P) (G j P)
  have h (P : J → V) :
      ∑ i, ((G i P).card:ℝ) ≤ (batch G P).card + ∑ i, ∑ j, c P i j :=
    join_lower (fun i => G i P)
  have hu := avg_mono h
  rw [avg_sum,avg_add,avg_sum] at hu
  have hi (i : Fin q) : avg (fun P => ∑ j, c P i j) ≤ (q:ℝ)*(4*d^2) := by
    rw [avg_sum]
    have ht (j : Fin q) : avg (fun P => c P i j) ≤ 4*d^2 := by
      by_cases he : i = j
      · simp only [c,he,↓reduceIte,avg_const]
        positivity
      · simpa only [c,he,↓reduceIte] using ho i j he
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s:=univ) (fun j _ => ht j)
  have h₁ := sum_le_sum (s:=univ) (fun i _ => hm i)
  have h₂ := sum_le_sum (s:=univ) (fun i _ => hi i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁ h₂
  linarith only [hu,h₁,h₂]
theorem batch_error (he : ∀ i, disturbance (G i) p ≤ 1000*a^9*Fintype.card V*d) :
    disturbance (batch G) p ≤ 1000*a^9*Fintype.card V*(q*d) := by
  have h (P : J → V) :
      p.E (fun g => ∑ z, rowChange (batch G P) (batch G (g ∘ P)) g z) ≤
      ∑ i, p.E (fun g => ∑ z, rowChange (G i P) (G i (g ∘ P)) g z) := by
    unfold Prob.E
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun g _ => ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (p.nonneg g)
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    unfold rowChange
    conv_rhs => rw [sum_comm]
    exact sum_le_sum fun x _ => join_lipschitz (fun i => G i P)
      (fun i => G i (g ∘ P)) (z,x) (g z,g x)
  have hu := avg_mono h
  rw [avg_sum] at hu
  refine hu.trans ?_
  have hh := sum_le_sum (s:=univ) fun i _ => he i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.trans_eq (by ring)
theorem assemble [Nonempty V] {ξ ν : Prob V}
    (hr : ∀ i P, rowBound (G i P) d) (hc : ∀ i P x, col (G i P) x ≤ d)
    (hm : ∀ i, (1-10*a)*Fintype.card V*d ≤ avg fun P => ((G i P).card:ℝ))
    (ho : ∀ i j, i ≠ j → avg (fun P => hit (G i P) (G j P)) ≤ 4*d^2)
    (hξ : ∀ i, disturbance (G i) ξ ≤ 1000*a^9*Fintype.card V*d)
    (hν : ∀ i, disturbance (G i) ν ≤ 1000*a^9*Fintype.card V*d) :
    Quality (batch G) a (q*d) ξ ν := by
  have h (P : J → V) : rowBound (batch G P) (q*d) ∧ ∀ x, col (batch G P) x ≤ q*d := by
    simpa only [batch,Fintype.card_fin] using join_degrees (fun i => G i P)
      (fun i => hr i P) (fun i => hc i P)
  exact ⟨fun P => (h P).1,fun P => (h P).2,batch_mass hm ho,batch_error hξ,batch_error hν⟩
end
end Hexagon.Batch
end
section
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}
variable {ξ ν : Prob V}
def bill (n d t a : ℝ) := 10*a*t*d + 11*(t*d)^2/n
lemma bill_bound {n s : ℝ} (hn : 0 < n) (hd : 1 ≤ d) (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hs : 0 ≤ s) (hs' : s ≤ t) :
    s*d-bill n d t a ≤
      s/n*((1-10*a)*n*d-4*d^2) - n*(2*(s/n*d)^2+5*(1/n^2)) := by
  have hd' : 0 ≤ d := by linarith
  have ht' : 0 ≤ t := by linarith
  have h₁ : s*d^2 ≤ (t*d)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have h₂ : (s*d)^2 ≤ (t*d)^2 :=
    pow_le_pow_left₀ (by positivity) (by gcongr) _
  have h₃ : 1 ≤ (t*d)^2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ht hd)
  have h₄ := mul_le_mul_of_nonneg_left hs' (show 0 ≤ n*a*d by positivity)
  unfold bill
  field_simp
  linarith only [h₁,h₂,h₃,h₄]
lemma at_set [Nonempty V] (h : Quality A a d ξ ν)
    (hn : 100 ≤ Fintype.card V) (hd : 1 ≤ d) (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hξ : Close ξ 6 ((Fintype.card V:ℝ)^(-50:ℝ))) (U : Finset V) (hu : (U.card:ℝ) ≤ t) :
    U.card*d-bill (Fintype.card V) d t a ≤
      avg fun P => ξ.E fun g => ((nb (U.map g.toEmbedding) (A P)).card:ℝ) := by
  let n : ℝ := Fintype.card V
  let r := (U.card:ℝ)/n
  have hn' : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 ≤ r := by unfold r; positivity
  have hempty (x : V) : col ∅ x ≤ d := by simpa [col,bit] using (show 0 ≤ d by linarith)
  have hb (P : J → V) :
      r*((A P).card:ℝ)-n*(2*(r*d)^2+5*(1/n^2)) ≤
        ξ.E (fun g => ((nb (U.map g.toEmbedding) (A P)).card:ℝ)) := by
    simpa [overlap,bit,nb,r,n] using expected_size hn hξ U (h.col P) hempty
  have hh := avg_mono hb
  rw [avg_sub,avg_mul,avg_const] at hh
  exact (bill_bound hn' hd ht ha (Nat.cast_nonneg _) hu).trans
    ((sub_le_sub (mul_le_mul_of_nonneg_left h.mass hr) le_rfl).trans hh)
def amount (S : Scheme V) : ℝ := ∑ i, S.w i*((S.U i).card:ℝ)
lemma nb_lipschitz {G : Finset (V × V)} (hr : rowBound G d)
    (U W : Finset V) (g : Perm V) (hd : 1 ≤ d) :
    ((nb (U.map g.toEmbedding) G).card:ℝ) ≤ (nb W G).card + 2*d*setChange U W g := by
  have he : rowBound (∅ : Finset (V × V)) d :=
    fun _ => by simpa using (show (0:ℝ) ≤ d by linarith)
  have h := expand_diff U W G ∅ g ((nb (U.map g.toEmbedding) G).card:ℝ) hr he
  change max (((nb (U.map g.toEmbedding) G).card:ℝ) - (nb W G).card) 0 ≤
    max (((nb (U.map g.toEmbedding) G).card:ℝ)-(nb (U.map g.toEmbedding) G).card) 0 + _ at h
  rw [sub_self,max_self,zero_add] at h
  linarith only [(le_max_left _ _).trans h]
theorem gain [Nonempty V] (h : Quality A a d ξ ν)
    (hn : 100 ≤ Fintype.card V) (hd : 1 ≤ d) (ht : 1 ≤ t) (ha : 0 ≤ a)
    (hξ : Close ξ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (S : Scheme V) (hu : ∀ i, ((S.U i).card:ℝ) ≤ t) :
    amount S*d-bill (Fintype.card V) d t a ≤ amount (advance S A)+2*d*S.transport ξ := by
  let f (P : J → V) (U : Finset V) := ((nb U (A P)).card:ℝ)
  have h₁ (i : S.I) : (S.U i).card*d-bill (Fintype.card V) d t a ≤
      avg (fun P => ξ.E (fun g => f P (S.W i g))) +
        2*d*ξ.E (fun g => setChange (S.U i) (S.W i g) g) := by
    have hf (P : J → V) :
        ξ.E (fun g => f P ((S.U i).map g.toEmbedding)) ≤
        ξ.E (fun g => f P (S.W i g)) + 2*d*ξ.E (fun g => setChange (S.U i) (S.W i g) g) := by
      rw [← Prob.E_mul,← Scale.E_add]
      exact Scale.E_mono ξ (fun g => nb_lipschitz (h.row P) _ _ _ hd)
    have hh := avg_mono hf
    rw [avg_add,avg_const] at hh
    exact (at_set h hn hd ht ha hξ _ (hu i)).trans hh
  have h₂ (P : J → V) :
      ∑ i, S.w i*ξ.E (fun g => f P (S.W i g)) = ∑ i, S.w i*f P (S.U i) := by
    rw [Scale.mean_E S.w ξ (fun i g => f P (S.W i g))]
    simp_rw [S.distribution]
    exact ξ.E_const _
  have h₃ : ∑ i, S.w i*avg (fun P => ξ.E (fun g => f P (S.W i g))) = amount (advance S A) := by
    change _ = ∑ i : S.I × (J → V), Scale.drawOne S.w i * f i.2 (S.U i.1)
    simp_rw [← avg_mul]
    rw [← avg_sum]
    simp_rw [h₂]
    exact (Scale.drawOne_eq S.w (fun i P => f P (S.U i))).symm
  have hall := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (S.nn i)
  simp only [mul_sub,sum_sub_distrib,mul_add,sum_add_distrib,← mul_assoc,← sum_mul,S.total,one_mul] at hall
  rw [h₃] at hall
  refine hall.trans (add_le_add le_rfl (le_of_eq ?_))
  unfold Scheme.transport
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring
end
end Hexagon.Block
end
section
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section
open Four.Scale
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}
variable {G H : Finset (V × V)}
lemma occupied (U : Finset V) (G : Finset (V × V)) (x : V) :
    bit (nb U G) x ≤ ∑ z ∈ U, bit G (z,x) := by
  have h := expand_occupied x U G ∅
  rw [show incoming ∅ U 1 x = 0 by simp [incoming],Nat.cast_zero,add_zero] at h
  refine h.trans_eq ?_
  simp only [incoming,Perm.one_apply,Nat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : (z,x) ∈ G <;> simp [bit,he]
lemma nb_size (U : Finset V) (h : rowBound G d) :
    ((nb U G).card:ℝ) ≤ (U.card:ℝ)*d := by
  rw [← bit_sum]
  refine (sum_le_sum (s:=univ) fun x _ => occupied U G x).trans ?_
  rw [sum_comm]
  exact (sum_le_sum (s:=U) fun z _ => row_total h 1 z).trans_eq
    (by simp [sum_const])
lemma moved (U W : Finset V) (G : Finset (V × V)) (g : Perm V) (h : rowBound H d) :
    setChange (nb U G) (nb W H) g ≤
      (∑ z ∈ U, rowChange G H g z)+d*setChange U W g := by
  have hz (z : V) : rowChange G G 1 z = 0 := by simp [rowChange]
  refine le_trans ?_ (show (∑ x, |(incoming G U 1 x:ℝ)-incoming H W 1 (g x)|) ≤ _ by
    simpa only [hz,sum_const_zero,zero_add] using change_counts G G H U W 1 g h)
  refine sum_le_sum fun x _ => ?_
  have he (A : Finset (V × V)) (Y : Finset V) (v : V) :
      bit (nb Y A) v = if 0 < incoming A Y 1 v then 1 else 0 := by
    simp [bit,nb,mem_expandSet,show incoming ∅ Y 1 v = 0 by simp [incoming]]
  rw [he,he]
  generalize incoming G U 1 x = m
  generalize incoming H W 1 (g x) = n
  split_ifs with h₁ h₂ h₂
  · simpa only [sub_self,abs_zero] using abs_nonneg ((m:ℝ)-n)
  · rw [show n = 0 by omega]
    simpa using (show (1:ℝ) ≤ m by exact_mod_cast h₁)
  · rw [show m = 0 by omega]
    simpa using (show (1:ℝ) ≤ n by exact_mod_cast h₂)
  · simpa only [sub_self,abs_zero] using abs_nonneg ((m:ℝ)-n)
variable [Nonempty V]
theorem point (S : Scheme V) {r : ℝ} (hr : 0 ≤ r)
    (hm : ∀ x, S.marginal x ≤ r) (hc : ∀ P x, col (A P) x ≤ d) (x : V) :
    (advance S A).marginal x ≤ r*d := by
  let f (i : S.I) (P : J → V) := bit (nb (S.U i) (A P)) x
  change (∑ i : S.I × (J → V), drawOne S.w i * f i.1 i.2) ≤ _
  rw [drawOne_eq S.w f]
  change avg (fun P => ∑ i, S.w i*f i P) ≤ _
  refine avg_upper ?_
  rw [mul_comm]
  refine le_trans ?_ (show (∑ _P : J → V, r*d) ≤ _ by rw [sum_const,card_univ,nsmul_eq_mul])
  refine sum_le_sum fun P _ => ?_
  refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (occupied (S.U i) (A P) x) (S.nn i)) ?_
  exact (mean_mask S.w S.U hm (fun z => bit (A P) (z,x))
    (fun z => by unfold bit; split <;> norm_num)).trans (mul_le_mul_of_nonneg_left (hc P x) hr)
theorem transfer (S : Scheme V) {r : ℝ} (hm : ∀ x, S.marginal x ≤ r)
    (hc : ∀ P, rowBound (A P) d) (ρ : Prob V) :
    (advance S A).transport ρ ≤ r*disturbance A ρ+d*S.transport ρ := by
  let f (i : S.I) (P : J → V) := ρ.E (fun g =>
    setChange (nb (S.U i) (A P)) (nb (S.W i g) (A (g ∘ P))) g)
  let R (P : J → V) (g : Perm V) (z : V) := rowChange (A P) (A (g ∘ P)) g z
  have h (P : J → V) :
      ∑ i, S.w i*f i P ≤ r*ρ.E (fun g => ∑ z, R P g z)+d*S.transport ρ := by
    refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Scale.E_mono ρ (fun g => moved (S.U i) (S.W i g) (A P) g (hc (g ∘ P)))) (S.nn i)) ?_
    simp only [Scale.E_add,Prob.E_mul,mul_add,sum_add_distrib]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [mean_E S.w ρ (fun i g => ∑ z ∈ S.U i, R P g z),← Prob.E_mul]
      refine Scale.E_mono ρ fun g => ?_
      exact mean_mask S.w S.U hm _ (fun z => sum_nonneg fun _ _ => abs_nonneg _)
    · unfold Scheme.transport
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  change (∑ i : S.I × (J → V), drawOne S.w i * f i.1 i.2) ≤ _
  rw [drawOne_eq S.w f]
  have hh := avg_mono h
  rw [avg_add,avg_mul,avg_const] at hh
  exact hh
end
end Hexagon.Block
end
section
namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
abbrev Idx (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Fin (finrank ℝ E)
def diag {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (s : I → ℝ) : E →ₗ[ℝ] E :=
  e.toBasis.constr ℝ (fun i => s i • e i)
omit [FiniteDimensional ℝ E] in
lemma diag_val {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (s : I → ℝ) (i : I) :
    diag e s (e i) = s i • e i := by
  exact e.toBasis.constr_basis ℝ (fun j => s j • e j) i
omit [FiniteDimensional ℝ E] in
lemma diag_entry {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ E) (s : I → ℝ) (i : I) (x : E) :
    ⟪e i,diag e s x⟫ = s i * ⟪e i,x⟫ := by
  have he : diag e s x = ∑ j, ⟪e j,x⟫ • (s j • e j) := by
    simpa only [map_sum,map_smul,diag_val] using congrArg (diag e s) (e.sum_repr' x).symm
  rw [he,inner_sum,sum_eq_single i]
  · rw [real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one]
    ring
  · intro j _ hj
    rw [real_inner_smul_right,real_inner_smul_right,e.inner_eq_zero (Ne.symm hj)]
    ring
  · simp
structure Data (T : E →ₗ[ℝ] F) where
  e : OrthonormalBasis (Idx E) ℝ E
  s : Idx E → ℝ
  pos : ∀ i, 0 ≤ s i
  gram : ∀ i x, ⟪T (e i),T x⟫ = s i ^ 2 * ⟪e i,x⟫
def make (T : E →ₗ[ℝ] F) : Data T := by
  let H := T.isSymmetric_adjoint_comp_self
  let e := H.eigenvectorBasis rfl
  let θ := H.eigenvalues rfl
  let s (j) := ‖T (e j)‖
  have eig (j) : T.adjoint (T (e j)) = θ j • e j := by
    simpa only [LinearMap.comp_apply,RCLike.ofReal_real_eq_id,id_eq] using
      H.apply_eigenvectorBasis rfl j
  have gram (j) (x : E) : ⟪T (e j),T x⟫ = θ j * ⟪e j,x⟫ := by
    rw [← T.adjoint_inner_left,eig,real_inner_smul_left]
  have sqval (j) : θ j = s j ^ 2 := by
    have hh := gram j (e j)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,mul_one] at hh
    exact hh.symm
  exact ⟨e,s,fun j => norm_nonneg _,fun j x => (gram j x).trans (by rw [sqval])⟩
namespace Data
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {T : E →ₗ[ℝ] F} (D : Data T)
def H : E →ₗ[ℝ] E := diag D.e D.s
def lift : E →ₗ[ℝ] F := T.comp (diag D.e (fun i => (D.s i)⁻¹))
lemma represent (x : E) : ‖D.H x‖^2 = ‖T x‖^2 := by
  have hx : T x = ∑ j, ⟪D.e j,x⟫ • T (D.e j) := by
    simpa only [map_sum,map_smul] using congrArg T (D.e.sum_repr' x).symm
  rw [← D.e.sum_sq_inner_right,← real_inner_self_eq_norm_sq (T x)]
  conv_rhs => lhs; rw [hx]
  rw [sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,D.gram,H,diag_entry]
  ring
lemma contract (x : E) : ‖D.lift x‖^2 ≤ ‖x‖^2 := by
  rw [lift,LinearMap.comp_apply,← D.represent,← D.e.sum_sq_inner_right,
    ← D.e.sum_sq_inner_right x]
  refine sum_le_sum fun i _ => ?_
  rw [H,diag_entry,diag_entry,← mul_assoc]
  by_cases h : D.s i = 0
  · simp [h,sq_nonneg]
  · rw [mul_inv_cancel₀ h,one_mul]
lemma preimage (x : E) : D.lift (D.H x) = T x := by
  let B := diag D.e (fun i => (D.s i)⁻¹)
  have hh : D.H (B (D.H x) - x) = 0 := by
    apply Polar.coordinates D.e
    intro i
    unfold B H
    rw [diag_entry,inner_sub_right,diag_entry,diag_entry,inner_zero_right]
    by_cases h : D.s i = 0
    · rw [h,zero_mul]
    · rw [← mul_assoc,inv_mul_cancel₀ h,one_mul,sub_self,mul_zero]
  have hz := D.represent (B (D.H x)-x)
  rw [hh,norm_zero,zero_pow (by decide : 2 ≠ 0),map_sub] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz.symm))
lemma entry (i : Idx E) (x : E) :
    ⟪D.lift (D.e i),T x⟫ = D.s i * ⟪D.e i,x⟫ := by
  rw [lift,LinearMap.comp_apply,diag_val,map_smul,real_inner_smul_left,D.gram]
  by_cases h : D.s i = 0
  · simp [h]
  · field_simp
lemma eigen (i : Idx E) : D.H (D.e i) = D.s i • D.e i := diag_val _ _ _
lemma factor (i : Idx E) : T (D.e i) = D.s i • D.lift (D.e i) := by
  rw [← D.preimage,D.eigen,map_smul]
end Data
end
end Hexagon.Factor
end
section
namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {I J : Type} [Fintype I] [Fintype J]
def mass (e : OrthonormalBasis I ℝ E) (T : E →ₗ[ℝ] F) := ∑ i, ‖T (e i)‖^2
lemma adj_mass (e : OrthonormalBasis I ℝ E) (f : OrthonormalBasis J ℝ F)
    (T : E →ₗ[ℝ] F) : mass e T = mass f T.adjoint := by
  unfold mass
  have h (i : I) : ‖T (e i)‖^2 = ∑ j, ⟪T.adjoint (f j),e i⟫^2 := by
    simp_rw [T.adjoint_inner_left,f.sum_sq_inner_right]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => e.sum_sq_inner_left _
lemma same_mass (e : OrthonormalBasis I ℝ E) (b : OrthonormalBasis J ℝ E)
    (T : E →ₗ[ℝ] F) : mass e T = mass b T := by
  let f := stdOrthonormalBasis ℝ F
  exact (adj_mass e f T).trans (adj_mass b f T).symm
lemma contract_adj {L : E →ₗ[ℝ] F} (h : ∀ x, ‖L x‖^2 ≤ ‖x‖^2) (y : F) :
    ‖L.adjoint y‖^2 ≤ ‖y‖^2 := by
  let x := L.adjoint y
  have hx : ‖L x‖ ≤ ‖x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h x)
  have he : ‖x‖^2 = ⟪y,L x⟫ := by
    rw [← L.adjoint_inner_left]
    exact (real_inner_self_eq_norm_sq x).symm
  have hu := (abs_le.mp (abs_real_inner_le_norm y (L x))).2.trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  change ‖x‖^2 ≤ ‖y‖^2
  linarith only [hu,he,sq_nonneg (‖x‖-‖y‖)]
lemma frame_bound (e : OrthonormalBasis I ℝ E) {L : E →ₗ[ℝ] F}
    (h : ∀ x, ‖L x‖^2 ≤ ‖x‖^2) (y : F) :
    ∑ i, ⟪L (e i),y⟫^2 ≤ ‖y‖^2 := by
  simp_rw [← L.adjoint_inner_right,e.sum_sq_inner_right]
  exact contract_adj h y
lemma scalar (s t a b : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (s*a-t*a)^2 ≤ (s*a-t*b)^2+(s*b-t*a)^2 := by
  linarith only [sq_nonneg ((s-t)*b),mul_nonneg (mul_nonneg hs ht) (sq_nonneg (a-b))]
end
end Hexagon.Factor
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Hexagon.Factor
open Finset LowDegree
open scoped RealInnerProductSpace
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
abbrev unitVec (I : Type) [Fintype I] := EuclideanSpace.basisFun I ℝ
def asMap (A : I → J → ℝ) : Rows I →ₗ[ℝ] Rows J where
  toFun u := WithLp.toLp 2 (fun j => ∑ i, u i * A i j)
  map_add' u v := by
    ext j
    change (∑ i, (u i+v i)*A i j) = (∑ i, u i*A i j) + ∑ i, v i*A i j
    simp only [add_mul,sum_add_distrib]
  map_smul' c u := by
    ext j
    change (∑ i, c*u i*A i j) = c*∑ i, u i*A i j
    simp only [mul_assoc,mul_sum]
omit [Fintype J] in
lemma as_apply (A : I → J → ℝ) (u : Rows I) (j : J) :
    asMap A u j = ∑ i, u i*A i j := rfl
def entries (T : Rows I →ₗ[ℝ] Rows J) (i : I) (j : J) : ℝ := T (unitVec I i) j
omit [Fintype J] in
lemma entries_map (A : I → J → ℝ) : entries (asMap A) = A := by
  classical
  funext i j
  simp only [entries,as_apply,unitVec,EuclideanSpace.basisFun_apply,PiLp.single_apply]
  simp [ite_mul]
omit [Fintype J] in
lemma map_entries (T : Rows I →ₗ[ℝ] Rows J) : asMap (entries T) = T := by
  apply (unitVec I).toBasis.ext
  intro i
  ext j
  exact congrFun (congrFun (entries_map (entries T)) i) j
lemma rows_sq (x : Rows I) : ‖x‖^2 = ∑ i, x i^2 := by
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
lemma mass_eq (T : Rows I →ₗ[ℝ] Rows J) : mass (unitVec I) T =
    ∑ i, ∑ j, entries T i j^2 := by
  simp only [mass,rows_sq,entries]
lemma distance (T S : Rows I →ₗ[ℝ] Rows J) : mass (unitVec I) (T-S) =
    ∑ i, ∑ j, (entries T i j-entries S i j)^2 := by
  rw [mass_eq]
  rfl
end
end Hexagon.Factor
end
section
namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {I : Type} [Fintype I] {T S : E →ₗ[ℝ] F}
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma cross (A : Data T) (B : Data S) (i j : Idx E) :
    ⟪A.e i,(A.H-B.H) (B.e j)⟫^2 ≤
      ⟪A.lift (A.e i),(T-S) (B.e j)⟫^2 + ⟪B.lift (B.e j),(T-S) (A.e i)⟫^2 := by
  have h₁ : ⟪A.e i,(A.H-B.H) (B.e j)⟫ =
      A.s i * ⟪A.e i,B.e j⟫ - B.s j * ⟪A.e i,B.e j⟫ := by
    rw [LinearMap.sub_apply,inner_sub_right,B.eigen,real_inner_smul_right,Data.H,diag_entry]
  have h₂ : ⟪A.lift (A.e i),(T-S) (B.e j)⟫ =
      A.s i * ⟪A.e i,B.e j⟫ - B.s j * ⟪A.lift (A.e i),B.lift (B.e j)⟫ := by
    rw [LinearMap.sub_apply,inner_sub_right,A.entry,B.factor,real_inner_smul_right]
  have h₃ : ⟪B.lift (B.e j),(T-S) (A.e i)⟫ =
      A.s i * ⟪A.lift (A.e i),B.lift (B.e j)⟫ - B.s j * ⟪A.e i,B.e j⟫ := by
    rw [LinearMap.sub_apply,inner_sub_right,B.entry,A.factor,real_inner_smul_right,
      real_inner_comm (A.lift (A.e i)),real_inner_comm (A.e i)]
  rw [h₁,h₂,h₃]
  exact scalar _ _ _ _ (A.pos _) (B.pos _)
theorem lipschitz (e : OrthonormalBasis I ℝ E) (A : Data T) (B : Data S) :
    mass e (A.H-B.H) ≤ 2*mass e (T-S) := by
  have h := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ) fun i _ => cross A B i j
  simp only [A.e.sum_sq_inner_right,sum_add_distrib] at h
  have h₁ := sum_le_sum (s:=univ) fun j _ =>
    frame_bound A.e A.contract ((T-S) (B.e j))
  have h₂ := sum_le_sum (s:=univ) fun i _ =>
    frame_bound B.e B.contract ((T-S) (A.e i))
  rw [sum_comm] at h₂
  rw [same_mass e B.e,two_mul]
  exact h.trans (add_le_add (h₁.trans_eq (same_mass B.e e _))
    (h₂.trans_eq (same_mass A.e e _)))
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem approximation (e : OrthonormalBasis I ℝ E) (A : Data T) (M : E →ₗ[ℝ] E) :
    mass e (T-A.lift.comp M) ≤ mass e (A.H-M) := by
  refine sum_le_sum fun i _ => ?_
  rw [LinearMap.sub_apply,LinearMap.comp_apply,← A.preimage,← map_sub,LinearMap.sub_apply]
  exact A.contract _
end
end Hexagon.Factor
end
section
namespace Hexagon.Factor
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {T S : E →ₗ[ℝ] F}
def Data.shift (A : Data T) (e : E ≃ₗᵢ[ℝ] E) (f : F ≃ₗᵢ[ℝ] F)
    (he : ∀ x, T (e x) = f (S x)) : Data S where
  e := A.e.map e.symm
  s := A.s
  pos := A.pos
  gram i x := by
    rw [← f.inner_map_map,← he,← he,OrthonormalBasis.map_apply,e.apply_symm_apply,A.gram,
      ← e.inner_map_map (e.symm (A.e i)) x,e.apply_symm_apply]
lemma Data.shift_H (A : Data T) (e : E ≃ₗᵢ[ℝ] E) (f : F ≃ₗᵢ[ℝ] F)
    (he : ∀ x, T (e x) = f (S x)) (x : E) :
    e ((A.shift e f he).H x) = A.H (e x) := by
  apply Polar.coordinates A.e
  intro i
  have hh (y : E) : ⟪A.e i,e y⟫ = ⟪(A.shift e f he).e i,y⟫ := by
    change _ = ⟪e.symm (A.e i),y⟫
    rw [← e.inner_map_map (e.symm (A.e i)) y,e.apply_symm_apply]
  rw [hh,Data.H,diag_entry,Data.H,diag_entry,hh]
  rfl
variable {I J : Type} [Fintype I] [Fintype J]
def rename (e : Equiv.Perm I) := (unitVec I).equiv (unitVec I) e
lemma rename_one (e : Equiv.Perm I) (i : I) : rename e (unitVec I i) = unitVec I (e i) :=
  (unitVec I).equiv_apply_basis (unitVec I) e i
lemma rename_get (e : Equiv.Perm I) (i : I) (x : LowDegree.Rows I) :
    rename e x (e i) = x i := by
  have h := (rename e).inner_map_map (unitVec I i) x
  rw [rename_one] at h
  simpa only [unitVec,EuclideanSpace.basisFun_inner] using h
lemma reindex (A : I → J → ℝ) (e : Equiv.Perm I) (f : Equiv.Perm J) (x : LowDegree.Rows I) :
    asMap A (rename e x) =
      rename f (asMap (fun i j => A (e i) (f j)) x) := by
  ext j
  obtain ⟨b,rfl⟩ := f.surjective j
  rw [rename_get,as_apply,as_apply,← Equiv.sum_comp e (fun i => rename e x i*A i (f b))]
  exact sum_congr rfl fun i _ => by rw [rename_get]
theorem after_rename (A B : I → J → ℝ) (e : Equiv.Perm I) (f : Equiv.Perm J) :
    ∑ i, ∑ j, (entries (make (asMap A)).H i j-entries (make (asMap B)).H (e i) (e j))^2 ≤
      2*∑ i, ∑ j, (A i j-B (e i) (f j))^2 := by
  let C := make (asMap B)
  let D := C.shift (rename e) (rename f) (reindex B e f)
  have he (i j : I) : entries D.H i j = entries C.H (e i) (e j) := by
    rw [entries,← rename_get e j]
    unfold D
    rw [Data.shift_H,rename_one]
    rfl
  have h := lipschitz (unitVec I) (make (asMap A)) D
  rw [distance,distance,entries_map,entries_map] at h
  simp only [he] at h
  exact h
end
end Hexagon.Factor
end
section
namespace Hexagon.Observe
open Finset Equiv Law Real Four.Dist
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {ξ ν : Prob V} {t θ : ℝ} {m : ℕ} {w : I → ℝ} {U : I → Finset V} {c : I → V → Test V → V → ℝ} {P : I → Perm V → Fin m → V} {A : Predictor V m}
theorem Input.moments (D : Input ξ ν t θ w U c P A) (i : I)
    (hu : ((U i).card:ℝ) ≤ 2*t) :
    ξ.E (fun h => ∑ x, moment (signal (U i) (c i) h) x) ≤
      10^36*Fintype.card V*(t*θ)^2 := by
  have h (x : V) : ξ.E (fun g => moment (signal (U i) (c i) g) x) ≤
      10^36*(t*θ)^2 := by
    unfold moment
    rw [e_sum ξ univ (fun b g => uniform V b * signal (U i) (c i) g x b ^ 4)]
    have hh := sum_le_sum (s := univ) fun b _ => mul_le_mul_of_nonneg_left
      (fourth D.degree D.strong D.scale D.lower _ hu _ (D.zero i x b)
        (D.bound i x b) (D.squares i x b)) (uniform_nn b)
    rw [← sum_mul,uniform_total (lt_of_lt_of_le (by decide) D.degree),one_mul] at hh
    simp_rw [Prob.E_mul]
    exact hh
  rw [e_sum ξ univ (fun x g => moment (signal (U i) (c i) g) x)]
  refine (sum_le_sum fun x _ => h x).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)
theorem Input.atom (D : Input ξ ν t θ w U c P A) :
    ∃ g, exp (-(10:ℝ)^66*(log (Fintype.card V))^2) ≤ ν.w g := by
  obtain ⟨i,h,hs,hfour,hprice⟩ := D.choose D.moments
  exact recover_atom (le_trans (by decide) D.degree) D.large D.separated
    (lt_of_lt_of_le (by norm_num) D.lower) (P i h) A _ D.length hs hfour hprice
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def Operator (K : Kernel V) (θ : ℝ) : Prop :=
  ∀ u : V → V → ℝ,
    (∑ b, (∑ x, ∑ z, u x z * K x b z)^2) ≤
      16*(Fintype.card V:ℝ)^3*θ*(∑ x, ∑ z, u x z ^ 2)
omit [DecidableEq V] in
lemma uniform_cube (b : Test V) : uniform V b = ((Fintype.card V:ℝ)^3)⁻¹ := by
  simp [uniform,Test]
theorem Operator.control {K : Kernel V} {θ : ℝ} (hk : Operator K θ)
    (hn : 0 < Fintype.card V) : Control K θ := by
  intro d
  let n := (Fintype.card V:ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have h (x : V) :
      (∑ b, (∑ z, d z * K x b z)^2) ≤ 16*n^3*θ*(∑ z, d z ^ 2) := by
    let u (y z : V) := if y = x then d z else 0
    have he (b : Test V) : (∑ y, ∑ z, u y z * K y b z) = ∑ z, d z * K x b z := by
      rw [sum_eq_single x]
      · simp [u]
      · intro y _ hy
        simp [u,hy]
      · simp
    have hf : (∑ y, ∑ z, u y z ^ 2) = ∑ z, d z ^ 2 := by
      rw [sum_eq_single x]
      · simp [u]
      · intro y _ hy
        simp [u,hy]
      · simp
    simpa only [he,hf] using hk u
  simp_rw [uniform_cube]
  rw [← mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun x _ => h x)
    (inv_nonneg.mpr (pow_nonneg hn'.le 3))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  change (n^3)⁻¹ * (n * (16*n^3*θ*∑ z, d z^2)) = 16*n*θ*∑ z, d z^2
  field_simp
def mean (f : V → ℝ) := (Fintype.card V:ℝ)⁻¹ * ∑ z, f z
def center (G : Kernel V) : Kernel V :=
  fun x b z => G x b z - mean (G x b)
omit [DecidableEq V] in
lemma sum_center (G : Kernel V) (x : V) (b : Test V) : ∑ z, center G x b z = 0 := by
  have hp : (Fintype.card V:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)).ne'
  unfold center mean
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,mul_inv_cancel_left₀ hp,sub_self]
omit [DecidableEq V] in
lemma center_bound {G : Kernel V} (hg : ∀ x b z, |G x b z| ≤ 1)
    (x : V) (b : Test V) (z : V) : |center G x b z| ≤ 2 := by
  have hp : 0 < (Fintype.card V:ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hm : |mean (G x b)| ≤ 1 := by
    unfold mean
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum (s := univ) fun t _ => hg x b t).trans_eq (by simp)
  exact (abs_sub _ _).trans (by linarith only [hg x b z,hm])
omit [DecidableEq V] in
lemma center_contraction (G : Kernel V) (x : V) (b : Test V)
    (f : V → ℝ) (hf : ∑ z, f z = 0) :
    (∑ z, (center G x b z - f z)^2) ≤ ∑ z, (G x b z - f z)^2 := by
  let a := mean (G x b)
  let d z := center G x b z - f z
  have hz : ∑ z, d z = 0 := by unfold d; rw [sum_sub_distrib,sum_center,hf,sub_zero]
  have he (z : V) : (G x b z - f z)^2 = d z^2 + 2*a*d z + a^2 := by
    unfold d center a
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,hz,mul_zero,add_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
omit [DecidableEq V] in
lemma center_squares (G : Kernel V) (x : V) (b : Test V) :
    (∑ z, center G x b z ^ 2) ≤ ∑ z, G x b z ^ 2 := by
  simpa only [sub_zero] using center_contraction G x b (fun _ => 0) (by simp)
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Four Law Four.Dist
noncomputable section
variable {V R : Type} [Fintype V] [DecidableEq V] [Fintype R] {θ : ℝ} {ξ ν : Prob V}
def discrepancy (c K : Kernel V) (g : Perm V) :=
  ∑ b, uniform V b * ∑ x, ∑ z, (c x b z - K (g x) (g ∘ b) (g z))^2
def sampled (c K : Kernel V) (g : Perm V) (U : Finset V) (h : Perm V) :=
  ∑ b, uniform V b * ∑ x, (∑ z ∈ U, (c x b (h z) - K (g x) (g ∘ b) (g (h z))))^2
def Centered (c : Kernel V) : Prop := ∀ x b, ∑ z, c x b z = 0
theorem sampled_bound (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    {c K : Kernel V} (hc : Centered c) (hk : Centered K) (g : Perm V) (U : Finset V) :
    ξ.E (sampled c K g U) ≤ (2*U.card/(Fintype.card V:ℝ))*discrepancy c K g := by
  let d (b : Test V) (x z : V) := c x b z - K (g x) (g ∘ b) (g z)
  have hd (b : Test V) (x : V) : ∑ z, d b x z = 0 := by
    unfold d
    rw [sum_sub_distrib,Equiv.sum_comp g (K (g x) (g ∘ b)),hc,hk,sub_self]
  let a := 2*U.card/(Fintype.card V:ℝ)
  let f (b : Test V) (x : V) (h : Perm V) := (∑ z ∈ U, d b x (h z))^2
  change ξ.E (fun h => ∑ b, uniform V b * ∑ x, f b x h) ≤
    a * ∑ b, uniform V b * ∑ x, ∑ z, d b x z ^ 2
  rw [avg_weights _ _ (fun b h => ∑ x, f b x h),mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [mul_left_comm a,e_sum ξ univ (f b)]
  apply mul_le_mul_of_nonneg_left _ (uniform_nn b)
  rw [mul_sum]
  exact sum_le_sum fun x _ => second hn hξ U (d b x) (hd b x)
lemma price_fixed (S : Scheme V) (K : (R → V) → Kernel V)
    (c : Kernel V) (X : R → V) (i : S.I) (h : Perm V)
    (hk : ∀ Y, Control (K Y) θ) :
    price ν (pack S X i h) (predict S K) (signal (S.U i) c h) ≤
      2*ν.E (fun g => sampled c (K (g ∘ X)) g (S.U i) h) +
        32*Fintype.card V*θ*ν.E (fun g => setChange (S.U i) (S.W (move S h i) g) (g*h)) := by
  let U := S.U i
  let W (g : Perm V) := S.W (move S h i) g
  let err (g : Perm V) (x : V) (b : Test V) :=
    (signal U c h x b - predict S K (g ∘ pack S X i h) (g x) (g ∘ b))^2
  unfold price error
  rw [← avg_weights ν (uniform V) (fun b g => ∑ x, err g x b),
    ← ν.E_mul,← ν.E_mul,← avg_add]
  refine e_mono ν fun g => ?_
  let M := K (g ∘ X)
  let D (x : V) (b : Test V) :=
    ∑ z ∈ U, (c x b (h z) - M (g x) (g ∘ b) (g (h z)))
  let T (x : V) (b : Test V) :=
    (∑ z ∈ U, M (g x) (g ∘ b) ((g*h) z)) - ∑ z ∈ W g, M (g x) (g ∘ b) z
  have h₁ (x : V) (b : Test V) : err g x b ≤ 2*D x b ^ 2 + 2*T x b ^ 2 := by
    have he : err g x b = (D x b + T x b)^2 := by
      unfold err D T M U W signal
      rw [predict_image,sum_sub_distrib]
      simp only [Perm.mul_apply]
      ring
    rw [he]
    linarith only [sq_nonneg (D x b - T x b)]
  have h₂ : (∑ b, uniform V b * ∑ x, T x b ^ 2) ≤
      16*Fintype.card V*θ*setChange U (W g) (g*h) :=
    (hk (g ∘ X)).change g (g*h) U (W g)
  refine (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun x _ => h₁ x b) (uniform_nn b)).trans ?_
  simp_rw [sum_add_distrib,← mul_sum,mul_add]
  change _ ≤ 2 * (∑ b, uniform V b * ∑ x, D x b ^ 2) +
    32*Fintype.card V*θ*setChange U (W g) (g*h)
  have h₃ (f : V → Test V → ℝ) :
      ∑ b, uniform V b * (2 * ∑ x, f x b^2) = 2 * ∑ b, uniform V b * ∑ x, f x b^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [sum_add_distrib,h₃ D,h₃ T]
  linarith only [h₂]
theorem price_average (S : Scheme V) (K : (R → V) → Kernel V)
    (c : Kernel V) (X : R → V) (i : S.I)
    (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (hc : Centered c) (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ) :
    ξ.E (fun h => price ν (pack S X i h) (predict S K) (signal (S.U i) c h)) ≤
      (4*(S.U i).card/(Fintype.card V:ℝ)) *
          ν.E (fun g => discrepancy c (K (g ∘ X)) g) +
        32*Fintype.card V*θ*combined S ξ ν i := by
  refine (e_mono ξ (fun h => price_fixed (ν := ν) S K c X i h hK)).trans ?_
  rw [avg_add,ξ.E_mul,ξ.E_mul,
    avg_swap ξ ν (fun h g => sampled c (K (g ∘ X)) g (S.U i) h)]
  refine add_le_add ?_ le_rfl
  have hx := e_mono ν (fun g => sampled_bound hn hξ hc (hk (g ∘ X)) g (S.U i))
  rw [ν.E_mul] at hx
  exact (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
end
end Hexagon.Observe
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Observe
open Finset Equiv Law LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
def frob (G H : Kernel V) := ∑ b, ∑ x, ∑ z, (G x b z - H x b z)^2
def pull (H : Kernel V) (g : Perm V) : Kernel V :=
  fun x b z => H (g x) (g ∘ b) (g z)
abbrev PairOp (V : Type) := V → V → V → V → ℝ
def act (H : PairOp V) (u : V → V → ℝ) (i j : V) :=
  ∑ x, ∑ z, H i j x z * u x z
def model (a b : ℝ) : PairOp V := fun i j x z =>
  (if i = x ∧ j = z then a else 0) + (if i = z ∧ j = x then b else 0)
def defect (H : PairOp V) (a b : ℝ) :=
  ∑ i, ∑ j, ∑ x, ∑ z, (H i j x z - model a b i j x z)^2
def prefixWeight (_ : Tuple V r) := (Fintype.card (Tuple V r):ℝ)⁻¹
def Represents (G : Kernel V) (H : PairOp V) : Prop :=
  ∀ u : V → V → ℝ, (∑ i, ∑ j, act H u i j ^ 2) =
    ∑ b, (∑ x, ∑ z, u x z * G x b z)^2
structure MatrixInput (ν : Prob V) (θ a b : ℝ) (G K : (Fin r → V) → Kernel V)
    (H : Tuple V r → PairOp V) : Prop where
  entries : ∀ Y x p z, |G Y x p z| ≤ 1
  squares : ∀ Y x p, ∑ z, G Y x p z ^ 2 ≤ 10*(Fintype.card V:ℝ)*θ
  centered : ∀ Y x p, ∑ z, K Y x p z = 0
  bounded : ∀ Y, Operator (K Y) θ
  clip : (∑ X : Tuple V r, prefixWeight X * frob (G X) (K X)) ≤
    (Fintype.card V:ℝ)^5*θ/10^27
  moved : (∑ X : Tuple V r, prefixWeight X * ν.E (fun g => frob (G X) (pull (G (g ∘ X)) g))) ≤
    (Fintype.card V:ℝ)^5*θ/10^27
  represents : ∀ X : Tuple V r, Represents (G X) (H X)
  lower : (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2
  approximation : (∑ X : Tuple V r, prefixWeight X * defect (H X) a b) ≤
    (Fintype.card V:ℝ)^5*θ/10^27
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V}
def delta (x y z : V) : ℝ := (if z = x then 1 else 0) - (if z = y then 1 else 0)
def pair (x y : V) (u : V → ℝ) (i j : V) := delta x y i * u j
lemma sum_delta (x y : V) (f : V → ℝ) : ∑ i, delta x y i * f i = f x - f y := by
  simp only [delta,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq',mem_univ,↓reduceIte]
lemma sum_pair (x y : V) (u : V → ℝ) (B : V → V → ℝ) :
    ∑ i, ∑ j, pair x y u i j * B i j =
      (∑ j, u j * B x j) - ∑ j, u j * B y j := by
  simp only [pair,mul_assoc,← mul_sum]
  exact sum_delta x y (fun i => ∑ j, u j * B i j)
lemma pair_sq (hxy : x ≠ y) (u : V → ℝ) :
    ∑ i, ∑ j, pair x y u i j ^ 2 = 2 * ∑ i, u i ^ 2 := by
  have he : ∑ i, delta x y i ^ 2 = 2 := by
    simp only [sq,sum_delta]
    norm_num [delta,hxy,hxy.symm]
  simp only [pair,mul_pow,← mul_sum,← sum_mul,he]
lemma pair_cross (x y : V) (u : V → ℝ) (he : u x = u y) :
    ∑ i, ∑ j, pair x y u i j * pair x y u j i = 0 := by
  rw [sum_pair x y u (fun i j => pair x y u j i)]
  simp only [pair,he,sub_self]
lemma act_model (a b : ℝ) (f : V → V → ℝ) (i j : V) :
    act (model a b) f i j = a*f i j + b*f j i := by
  have h (a : ℝ) (i j : V) : (∑ x, ∑ z, (if i = x ∧ j = z then a else 0)*f x z) =
      a*f i j := by
    rw [sum_eq_single i]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  unfold act model
  simp only [add_mul,sum_add_distrib]
  rw [h]
  exact congrArg (_ + ·) (by simpa only [and_comm] using h b j i)
lemma model_size (a b : ℝ) (hxy : x ≠ y) (u : V → ℝ) (he : u x = u y) :
    (∑ i, ∑ j, act (model a b) (pair x y u) i j ^ 2) =
      (a^2+b^2)*(2*∑ i, u i^2) := by
  let p := pair x y u
  have h (i j : V) : act (model a b) p i j ^ 2 =
      a^2*(p i j)^2 + b^2*(p j i)^2 + (2*a*b)*(p i j*p j i) := by
    rw [act_model]
    ring
  change (∑ i, ∑ j, act (model a b) p i j ^ 2) = _
  simp only [h,sum_add_distrib,← mul_sum]
  rw [sum_comm (f := fun i j => p j i ^ 2)]
  unfold p
  rw [pair_cross _ _ _ he,pair_sq hxy]
  ring
def vec (U : Finset V) (g : Perm V) (z : V) :=
  bit (U.map g.toEmbedding) z - (U.card:ℝ)*(Fintype.card V:ℝ)⁻¹
lemma vec_test (U : Finset V) (g : Perm V) (f : V → ℝ) :
    (∑ z, vec U g z * f z) = ∑ z ∈ U, (f (g z) - mean f) := by
  unfold vec mean
  rw [show (∑ z, (bit (U.map g.toEmbedding) z - (U.card:ℝ)*(Fintype.card V:ℝ)⁻¹)* f z) =
      (∑ z ∈ U.map g.toEmbedding, f z) -
        (U.card:ℝ)*(Fintype.card V:ℝ)⁻¹*(∑ z, f z) by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,bit,ite_mul,one_mul,zero_mul,
      ← sum_filter,filter_mem_eq_inter,univ_inter]]
  rw [sum_map,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_assoc]
  rfl
lemma vec_equal {U : Finset V} {g : Perm V}
    (hx : x ∉ U.map g.toEmbedding) (hy : y ∉ U.map g.toEmbedding) :
    vec U g x = vec U g y := by simp only [vec,bit,hx,hy,↓reduceIte]
lemma vec_size {t : ℝ} {U : Finset V} (g : Perm V) (hn : 0 < Fintype.card V)
    (hl : t/2 ≤ (U.card:ℝ)) (hu : (U.card:ℝ) ≤ t)
    (ht : t ≤ (Fintype.card V:ℝ)/10^9) :
    t/4 ≤ ∑ z, vec U g z ^ 2 := by
  have hd : (U.card:ℝ)*(Fintype.card V:ℝ)⁻¹ ≤ 1/4 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr hn)]
    linarith only [hu,ht,Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
  have h (z : V) (hz : z ∈ U.map g.toEmbedding) : (1:ℝ)/2 ≤ vec U g z ^ 2 := by
    simp only [vec,bit,if_pos hz]
    nlinarith only [hd]
  have hh := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,card_map] at hh
  exact (le_trans (by linarith only [hl]) hh).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Four Law Four.Dist
noncomputable section
variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R] {θ t : ℝ} {ξ ν : Prob V}
lemma factor_sum (w f : J → ℝ) (a : ℝ) :
    (∑ j, w j * (a * f j)) = a * ∑ j, w j * f j := by
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
omit [DecidableEq V] in
lemma discrepancy_nn (c K : Kernel V) (g : Perm V) : 0 ≤ discrepancy c K g :=
  sum_nonneg fun b _ => mul_nonneg (uniform_nn b)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
theorem price_prefix (S : Scheme V) (K : (R → V) → Kernel V)
    (c : Kernel V) (X : R → V)
    (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6) (hθ : 0 ≤ θ)
    (hc : Centered c) (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ)
    (hsize : (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ 2*t) :
    (∑ i, S.w i * ξ.E (fun h =>
      price ν (pack S X i h) (predict S K) (signal (S.U i) c h))) ≤
        (8*t/(Fintype.card V:ℝ)) * ν.E (fun g => discrepancy c (K (g ∘ X)) g) +
        32*Fintype.card V*θ*(S.transport ξ + S.transport ν) := by
  let n := (Fintype.card V:ℝ)
  let B := ν.E fun g => discrepancy c (K (g ∘ X)) g
  have hb : 0 ≤ B := e_nn ν fun _ => discrepancy_nn _ _ _
  have h (i : S.I) : ξ.E (fun h =>
      price ν (pack S X i h) (predict S K) (signal (S.U i) c h)) ≤
        4/n*B*((S.U i).card:ℝ) + 32*n*θ*combined S ξ ν i := by
    refine (price_average S K c X i hn hξ hc hk hK).trans_eq ?_
    change (4*(S.U i).card/n)*B + 32*n*θ*combined S ξ ν i = _
    ring
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (S.nn i)).trans ?_
  simp_rw [mul_add (S.w _)]
  rw [sum_add_distrib,factor_sum,factor_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (combined_bound S ξ ν) (by positivity))
  change _ ≤ 8*t/n*B
  exact (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ 4/n*B)).trans_eq (by ring)
def pairWeight (S : Scheme V) (w : J → ℝ) (p : J × S.I) := w p.1 * S.w p.2
omit [Fintype V] [DecidableEq V] in
lemma pair_total (S : Scheme V) (w : J → ℝ) (hw : ∑ j, w j = 1) :
    ∑ p, pairWeight S w p = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pairWeight,← mul_sum,S.total,mul_one,hw]
theorem price_total (S : Scheme V) (w : J → ℝ) (X : J → R → V)
    (c : J → Kernel V) (K : (R → V) → Kernel V)
    (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (ht : 0 ≤ t) (hθ : 0 ≤ θ) (hw : ∀ j, 0 ≤ w j) (htot : ∑ j, w j = 1)
    (hc : ∀ j, Centered (c j)) (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ)
    (hsize : (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ 2*t)
    (hmove : S.transport ξ + S.transport ν ≤ t/10^25)
    (hmat : (∑ j, w j * ν.E (fun g => discrepancy (c j) (K (g ∘ X j)) g)) ≤
      (Fintype.card V:ℝ)^2*θ/10^25) :
    (∑ p, pairWeight S w p * ξ.E (fun h =>
      price ν (pack S (X p.1) p.2 h) (predict S K) (signal (S.U p.2) (c p.1) h))) ≤
      Fintype.card V*(t*θ)/10^20 := by
  let n := (Fintype.card V:ℝ)
  have hpos : 0 < n := Nat.cast_pos.mpr (by omega)
  rw [Fintype.sum_prod_type]
  simp only [pairWeight,mul_assoc (w _) (S.w _),← mul_sum]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (price_prefix (ν := ν) S K (c j) (X j) hn hξ hθ (hc j) hk hK hsize) (hw j)).trans ?_
  simp_rw [mul_add (w _)]
  rw [sum_add_distrib,factor_sum,← sum_mul,htot,one_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left hmat (by positivity))
    (mul_le_mul_of_nonneg_left hmove (by positivity))).trans ?_
  change 8*t/n*(n^2*θ/10^25) + 32*n*θ*(t/10^25) ≤ n*(t*θ)/10^20
  field_simp
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg n) ht) hθ,
    mul_nonneg (mul_nonneg hpos.le ht) hθ,mul_nonneg ht hθ]
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {θ a b : ℝ} {K : Kernel V}
def pairMass (H : PairOp V) := ∑ i, ∑ j, ∑ x, ∑ z, H i j x z ^ 2
def kernelMass (G : Kernel V) := ∑ p, ∑ x, ∑ z, G x p z ^ 2
lemma Represents.mass {G : Kernel V} {H : PairOp V} (h : Represents G H) :
    pairMass H = kernelMass G := by
  have pick (x z : V) (B : V → V → ℝ) :
      (∑ i, ∑ j, model 1 0 x z i j * B i j) = B x z := by
    simpa only [act,one_mul,zero_mul,add_zero] using act_model 1 0 B x z
  have he (x z i j : V) : act H (model 1 0 x z) i j = H i j x z := by
    unfold act
    simp_rw [mul_comm (H i j _ _) (model 1 0 x z _ _)]
    exact pick x z (H i j)
  have h₁ (x z : V) : (∑ i, ∑ j, H i j x z ^ 2) = ∑ p, G x p z ^ 2 := by
    have hp (p : Test V) := pick x z (fun i j => G i p j)
    have hx := h (model 1 0 x z)
    simp_rw [he,hp] at hx
    exact hx
  calc
    pairMass H = ∑ u : V × V, ∑ v : V × V, H u.1 u.2 v.1 v.2 ^ 2 := by
      simp only [pairMass,Fintype.sum_prod_type]
    _ = ∑ x, ∑ z, ∑ p, G x p z ^ 2 := by
      rw [sum_comm]
      simp only [Fintype.sum_prod_type,h₁]
    _ = kernelMass G := by
      unfold kernelMass
      rw [sum_comm (f := fun p x => ∑ z, G x p z ^ 2)]
      exact sum_congr rfl fun _ _ => sum_comm
lemma model_mass (V : Type) [Fintype V] [DecidableEq V] (a b : ℝ) :
    pairMass (model (V := V) a b) = (Fintype.card V:ℝ)^2*(a^2+b^2) +
      Fintype.card V*(2*a*b) := by
  have h (i j : V) : (∑ x, ∑ z, model a b i j x z ^ 2) =
      (a^2+b^2) + (if i = j then 2*a*b else 0) := by
    simp only [sq]
    rw [show (∑ x, ∑ z, model a b i j x z * model a b i j x z) =
      a*model a b i j i j + b*model a b i j j i from act_model a b (model a b i j) i j]
    by_cases he : i = j
    · subst j; simp [model]; ring
    simp [model,he,Ne.symm he]
  unfold pairMass
  simp only [h,sum_add_distrib,sum_ite_eq,mem_univ,↓reduceIte,
    sum_const,card_univ,nsmul_eq_mul]
  ring
lemma mass_compare (G : Kernel V) (H : PairOp V) (a b : ℝ) (h : Represents G H) :
    4*kernelMass G ≤ 5*pairMass (model (V := V) a b) + 20*defect H a b ∧
    pairMass (model (V := V) a b) ≤ 2*kernelMass G + 2*defect H a b := by
  rw [← h.mass]
  unfold pairMass defect
  simp only [mul_sum,← sum_add_distrib]
  constructor
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ =>
      sum_le_sum fun z _ => ?_
    linarith only [sq_nonneg (4*H i j x z-5*model a b i j x z)]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun x _ =>
    sum_le_sum fun z _ => ?_
  linarith only [sq_nonneg (2*H i j x z-model a b i j x z)]
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Law Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V} {ξ : Prob V} {t θ a b : ℝ} {H : PairOp V}
def row (H : PairOp V) (a b : ℝ) (u : V → ℝ) (x : V) :=
  ∑ i, ∑ j, (∑ z, u z * (H i j x z - model a b i j x z))^2
lemma row_nn (H : PairOp V) (a b : ℝ) (u : V → ℝ) (x : V) :
    0 ≤ row H a b u x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
lemma vector_second (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (U : Finset V) (f : V → ℝ) (x : V) :
    ξ.E (fun h => (∑ z, vec U h z * f z)^2) ≤
      (2*U.card/(Fintype.card V:ℝ))*(∑ z, f z^2) := by
  let G : Kernel V := fun _ _ => f
  let p : Test V := fun _ => x
  simp_rw [vec_test]
  exact (second hn hξ U _ (sum_center G x p)).trans
    (mul_le_mul_of_nonneg_left (center_squares G x p) (by positivity))
omit [DecidableEq V] in
lemma sum_reorder (f : V → V → V → ℝ) :
    (∑ x, ∑ i, ∑ j, f i j x) = ∑ i, ∑ j, ∑ x, f i j x := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm
theorem row_mean (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (U : Finset V) (H : PairOp V) (a b : ℝ) :
    ξ.E (fun h => ∑ x, row H a b (vec U h) x) ≤
      (2*U.card/(Fintype.card V:ℝ))*defect H a b := by
  let f (i j x z : V) := H i j x z - model a b i j x z
  let C := 2*U.card/(Fintype.card V:ℝ)
  have h (x : V) : ξ.E (fun h => row H a b (vec U h) x) ≤
      C*(∑ i, ∑ j, ∑ z, f i j x z ^ 2) := by
    let q (i j : V) (h : Perm V) := (∑ z, vec U h z * f i j x z)^2
    change ξ.E (fun h => ∑ i, ∑ j, q i j h) ≤ _
    rw [e_sum ξ univ (fun i h => ∑ j, q i j h),mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [e_sum ξ univ (q i),mul_sum]
    exact sum_le_sum fun j _ => vector_second hn hξ U (f i j x) x
  rw [e_sum ξ univ (fun x h => row H a b (vec U h) x)]
  refine (sum_le_sum fun x _ => h x).trans_eq ?_
  rw [← mul_sum]
  exact congrArg (C * ·) (sum_reorder (fun i j x => ∑ z, f i j x z ^ 2))
lemma pair_action (H : PairOp V) (x y : V) (u : V → ℝ) (i j : V) :
    act H (pair x y u) i j =
      (∑ z, u z * H i j x z) - ∑ z, u z * H i j y z := by
  unfold act
  simp_rw [mul_comm (H i j _ _) (pair x y u _ _)]
  exact sum_pair x y u (H i j)
lemma pair_error (H : PairOp V) (a b : ℝ) (x y : V) (u : V → ℝ) :
    (∑ i, ∑ j, act (model a b) (pair x y u) i j ^ 2) ≤
      2*(∑ i, ∑ j, act H (pair x y u) i j ^ 2) +
        4*row H a b u x + 4*row H a b u y := by
  unfold row
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let E r := ∑ z, u z * (H i j r z - model a b i j r z)
  have he : act (model a b) (pair x y u) i j =
      act H (pair x y u) i j - E x + E y := by
    unfold E
    simp only [pair_action,mul_sub,sum_sub_distrib]
    ring
  rw [he]
  change _ ≤ 2*(act H (pair x y u) i j)^2 + 4*(E x)^2 + 4*(E y)^2
  linarith only [sq_nonneg (act H (pair x y u) i j + E x - E y),sq_nonneg (E x + E y)]
theorem separated_rows {G : Kernel V} {U : Finset V} {g : Perm V}
    (hn : 0 < Fintype.card V) (ht : 1 ≤ t) (hθ : 0 ≤ θ)
    (hl : t/2 ≤ (U.card:ℝ)) (hu : (U.card:ℝ) ≤ t)
    (ht' : t ≤ (Fintype.card V:ℝ)/10^9)
    (hG : Represents G H) (hab : (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2)
    (hxy : x ≠ y) (hx : x ∉ U.map g.toEmbedding) (hy : y ∉ U.map g.toEmbedding)
    (hex : row H a b (vec U g) x ≤ (Fintype.card V:ℝ)^3*(t*θ)/1000)
    (hey : row H a b (vec U g) y ≤ (Fintype.card V:ℝ)^3*(t*θ)/1000) :
    t*θ/100 ≤ ∑ p, uniform V p *
      (signal U (center G) g x p - signal U (center G) g y p)^2 := by
  let u := vec U g
  let n := (Fintype.card V:ℝ)
  let D (p : Test V) := signal U (center G) g x p - signal U (center G) g y p
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hl' : n^3*θ/4*(2*(t/4)) ≤ (a^2+b^2)*(2*∑ i, u i ^ 2) :=
    mul_le_mul hab (mul_le_mul_of_nonneg_left (vec_size g hn hl hu ht') (by norm_num))
      (by positivity) (by positivity)
  have he (p : Test V) : (∑ i, ∑ j, pair x y u i j * G i p j) = D p := by
    rw [sum_pair x y u (fun i j => G i p j)]
    unfold u D signal center
    rw [vec_test,vec_test]
  have hm := pair_error H a b x y u
  rw [model_size a b hxy u (vec_equal hx hy),hG (pair x y u)] at hm
  simp_rw [he] at hm
  simp_rw [uniform_cube]
  rw [← mul_sum,le_inv_mul_iff₀ (pow_pos hn' 3)]
  change n^3*(t*θ/100) ≤ ∑ p, D p^2
  change row H a b u x ≤ n^3*(t*θ)/1000 at hex
  change row H a b u y ≤ n^3*(t*θ)/1000 at hey
  linarith only [hl',hm,hex,hey,mul_nonneg (pow_nonneg hn'.le 3)
    (mul_nonneg (zero_le_one.trans ht) hθ)]
end
end Hexagon.Observe
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Sparse
open Finset Equiv Law LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
theorem away (F G : V → ℝ) (Y : Finset V) (q : ℝ)
    (hq : (Y.card:ℝ) ≤ q) (hn : 2*q ≤ Fintype.card V)
    (hc : ∀ x ∉ Y, ∀ y ∉ Y, G x = G y) :
    (Fintype.card V:ℝ)*(∑ x ∈ univ \ Y, F x ^ 2) ≤
      16*(∑ x, F x)^2 + 16*q*(∑ x, F x^2) +
        16*Fintype.card V*(∑ x, (F x-G x)^2) := by
  let Z := univ \ Y
  have hs : (Fintype.card V:ℝ) ≤ 2*Z.card := by
    unfold Z
    rw [card_sdiff_of_subset (subset_univ _),card_univ,
      Nat.cast_sub (card_le_univ _)]
    linarith only [hn,hq]
  have hg : (Z.card:ℝ)*(∑ x ∈ Z, G x^2) = (∑ x ∈ Z, G x)^2 := by
    rcases Z.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simp [h]
    have he : ∀ y ∈ Z, G y = G x :=
      fun y hy => hc _ (mem_sdiff.mp hy).2 _ (mem_sdiff.mp hx).2
    rw [sum_congr rfl he,sum_congr rfl (show ∀ y ∈ Z, G y ^ 2 = G x ^ 2
      from fun y hy => congrArg (· ^ 2) (he y hy)),sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    ring
  have h₂ : (∑ x ∈ Y, F x)^2 ≤ q*∑ x, F x^2 :=
    (sq_sum_le_card_mul_sum_sq (s:=Y) (f:=F)).trans
      (mul_le_mul hq (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        sq_nonneg _)) (sum_nonneg fun _ _ => sq_nonneg _)
        (le_trans (Nat.cast_nonneg _) hq))
  have h₃ : (∑ x ∈ Z, (F x-G x))^2 ≤ (Fintype.card V:ℝ)*∑ x, (F x-G x)^2 :=
    (sq_sum_le_card_mul_sum_sq (s:=Z) (f:=fun x => F x-G x)).trans
      (mul_le_mul (Nat.cast_le.mpr (card_le_univ _))
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
        (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  have h₄ : (∑ x ∈ Z, G x)^2 ≤ 4*((∑ x, F x)^2 + (∑ x ∈ Y, F x)^2) +
      2*(∑ x ∈ Z, (F x-G x))^2 := by
    rw [sum_sub_distrib,← sum_sdiff (subset_univ Y)]
    change _ ≤ 4*(((∑ x ∈ Z, F x)+(∑ x ∈ Y, F x))^2 + _) + _
    linarith only [sq_nonneg ((∑ x ∈ Z, G x) - 2*∑ x ∈ Z, F x),
      sq_nonneg ((∑ x ∈ Z, F x)+2*∑ x ∈ Y, F x)]
  have h₅ := sum_le_sum (s:=Z) (fun x _ =>
    (show F x^2 ≤ 2*G x^2 + 2*(F x-G x)^2 by linarith only [sq_nonneg (F x-2*G x)]))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h₅
  have h₆ : (∑ x ∈ Z, (F x-G x)^2) ≤ ∑ x, (F x-G x)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h₇ := mul_le_mul (Nat.cast_le.mpr (card_le_univ Z)) h₆
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  change _*(∑ x ∈ Z, F x^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hs
    (sum_nonneg (s:=Z) fun x _ => sq_nonneg (F x)),hg,h₂,h₃,h₄,h₇,
    sq_nonneg (∑ x ∈ Z, (F x-G x)),
    mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (α:=ℝ) Z.card)]
lemma outside (U : Finset V) (h f : V → ℝ)
    (hc : ∃ c, ∀ z ∉ U, f z = c) (hn : 0 < Fintype.card V)
    (hu : 2*U.card ≤ Fintype.card V) :
    let n := (Fintype.card V:ℝ)
    (∑ z, if z ∈ U then 0 else h z ^ 2) ≤ 30 * (∑ z, (h z-f z)^2) +
      30/n*(∑ z,h z)^2 + 30*U.card/n*(∑ z,h z^2) := by
  intro n
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  obtain ⟨c,hc⟩ := hc
  have ha := away h f U U.card le_rfl (by exact_mod_cast hu)
    (fun i hi j hj => (hc i hi).trans (hc j hj).symm)
  have he : (∑ z, if z ∈ U then 0 else h z ^ 2) = ∑ z ∈ univ \ U, h z^2 := by
    simp_rw [show ∀ z : V, (if z ∈ U then 0 else h z^2) = if z ∉ U then h z^2 else 0 by
      intro z; by_cases hz : z ∈ U <;> simp [hz]]
    rw [← sum_filter]
    exact sum_congr (by ext z; simp) (fun _ _ => rfl)
  rw [he]
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_add,mul_add,← mul_assoc n (30/n),mul_div_cancel₀ _ hn'.ne',
    ← mul_assoc n (30*U.card/n),mul_div_cancel₀ _ hn'.ne']
  change n*_ ≤ _ at ha
  linarith only [ha,sq_nonneg (∑ z,h z),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) U.card) (sum_nonneg (s:=univ) fun z _ => sq_nonneg (h z)),
    mul_nonneg hn'.le (sum_nonneg (s:=univ) fun z _ => sq_nonneg (h z-f z))]
end
end Hexagon.Sparse
end
section
namespace Hexagon.Variance
open Law Finset Equiv LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
def invariant (f : Tuple V r → PairOp V) : Prop :=
  ∀ (g : Perm V) X i j x z, f (onTuple r g X) (g i) (g j) (g x) (g z) = f X i j x z
def fringe (X : Tuple V r) (i j x : V) : Finset V :=
  insert x (insert i (insert j (univ.map X)))
def symm (H : Tuple V r → PairOp V) (X : Tuple V r) : PairOp V :=
  fun i j x z => (Prob.unif V).E (fun g => H (onTuple r g X) (g i) (g j) (g x) (g z))
def dist (H F : PairOp V) :=
  ∑ i, ∑ j, ∑ x, ∑ z, (H i j x z - F i j x z)^2
def bad (X : Tuple V r) (G : Kernel V) :=
  ∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0:ℝ) else ∑ p, G x p z ^ 2
def lines (G : Kernel V) :=
  ∑ p, ∑ z, (∑ x, G x p z)^2
end
end Hexagon.Variance
end
section
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {G : Kernel V} {H : PairOp V}
lemma single (h : Represents G H) (x z : V) :
    (∑ i, ∑ j, H i j x z ^ 2) = ∑ p, G x p z ^ 2 := by
  have pick (B : V → V → ℝ) :
      (∑ i, ∑ j, model 1 0 x z i j * B i j) = B x z := by
    simpa only [act,one_mul,zero_mul,add_zero] using act_model 1 0 B x z
  have he (i j : V) : act H (model 1 0 x z) i j = H i j x z := by
    unfold act
    simp_rw [mul_comm (H i j _ _) (model 1 0 x z _ _)]
    exact pick (H i j)
  have hp (p : Test V) := pick (fun i j => G i p j)
  have hx := h (model 1 0 x z)
  simp_rw [he,hp] at hx
  exact hx
lemma right_sums (h : Represents G H) (hz : ∀ x p, ∑ z, G x p z = 0) :
    (∑ i, ∑ j, ∑ x, (∑ z, H i j x z)^2) = 0 := by
  have aux (x : V) : (∑ i, ∑ j, (∑ z, H i j x z)^2) = 0 := by
    have he := h (fun y _ => if x = y then 1 else 0)
    simp only [act,← sum_mul,← mul_sum,hz] at he
    simpa [ite_mul,mul_ite] using he
  have hh : (∑ p : V × V, ∑ x, (∑ z, H p.1 p.2 x z)^2) = 0 := by
    rw [sum_comm]
    simp only [Fintype.sum_prod_type,aux,sum_const_zero]
  simpa only [Fintype.sum_prod_type] using hh
lemma left_sums (h : Represents G H) :
    (∑ i, ∑ j, ∑ z, (∑ x, H i j x z)^2) = lines G := by
  have aux (z : V) : (∑ i, ∑ j, (∑ x, H i j x z)^2) = ∑ p, (∑ x, G x p z)^2 := by
    have he := h (fun _ y => if z = y then 1 else 0)
    simpa [act,ite_mul,mul_ite] using he
  have hh : (∑ p : V × V, ∑ z, (∑ x, H p.1 p.2 x z)^2) = lines G := by
    rw [sum_comm]
    simp only [Fintype.sum_prod_type,aux]
    exact sum_comm
  simpa only [Fintype.sum_prod_type] using hh
def invalid (X : Tuple V r) (H : PairOp V) :=
  ∑ i, ∑ j, ∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0:ℝ) else H i j x z ^ 2
lemma invalid_eq (X : Tuple V r) (H : PairOp V) :
    invalid X H =
      ∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0:ℝ) else
        ∑ i, ∑ j, H i j x z ^ 2 := by
  let t (p q : V × V) := if q.1 ≠ q.2 ∧ q.1 ∉ Set.range X ∧ q.2 ∉ Set.range X
                           then (0:ℝ) else H p.1 p.2 q.1 q.2 ^ 2
  have he : (∑ p, ∑ q, t p q) = ∑ q, ∑ p, t p q := sum_comm
  simp only [Fintype.sum_prod_type,t] at he
  refine he.trans (sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_)
  split <;> simp_all only [sum_const_zero]
lemma invalid_root (X : Tuple V r) (h : Represents G H) : invalid X H = bad X G := by
  rw [invalid_eq]
  simp only [single h,bad]
end
end Hexagon.Variance
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Hexagon.Factor
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {a b θ : ℝ}
omit [DecidableEq V] in
lemma center_cost (G K : Kernel V) (hz : ∀ x p, ∑ z, G x p z = 0) :
    frob G (center K) ≤ frob G K := by
  refine sum_le_sum fun p _ => sum_le_sum fun x _ => ?_
  have ht := center_contraction K x p (G x p) (hz x p)
  have hs (a b : ℝ) : (a-b)^2 = (b-a)^2 := by ring
  exact le_trans (sum_congr rfl (fun z _ => hs (G x p z) (center K x p z))).le
    (ht.trans_eq (sum_congr rfl (fun z _ => hs _ _)))
omit [DecidableEq V] in
lemma center_op (K : Kernel V) (h : Operator K θ) (ht : 0 ≤ θ) :
    Operator (center K) θ := by
  intro u
  let v (x z : V) := u x z - Observe.mean (u x)
  have hs : ∑ x, ∑ z, v x z ^ 2 ≤ ∑ x, ∑ z, u x z ^ 2 :=
    sum_le_sum fun x _ => center_squares (fun y _ => u y) x (fun _ => x)
  have he (x : V) (p : Test V) :
      (∑ z, u x z * center K x p z) = ∑ z, v x z * K x p z := by
    simp only [center,v,Observe.mean,mul_sub,sub_mul,sum_sub_distrib,← sum_mul,← mul_sum]
    ring
  simp_rw [he]
  exact (h v).trans (mul_le_mul_of_nonneg_left hs (by positivity))
lemma model_op (a b : ℝ) (u : V → V → ℝ) :
    ∑ i, ∑ j, act (model a b) u i j ^ 2 ≤
      2*(a^2+b^2)*(∑ i, ∑ j, u i j ^ 2) := by
  have he (i j : V) :
      act (model a b) u i j ^ 2 ≤ 2*a^2*u i j^2 + 2*b^2*u j i^2 := by
    rw [act_model]
    linarith only [sq_nonneg (a*u i j-b*u j i)]
  have h := sum_le_sum (s:=univ) fun i _ =>
    sum_le_sum (s:=univ) fun j _ => he i j
  simp only [sum_add_distrib,← mul_sum] at h
  rw [sum_comm (f:=fun i j => u j i^2)] at h
  exact h.trans_eq (by ring)
end
end Hexagon.Factor
end
section
namespace Hexagon.Factor
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] {a b θ : ℝ}
abbrev Pairs (V : Type) := Rows (V × V)
abbrev Triples (V : Type) := Rows (Test V)
def column (G : Kernel V) (s : V × V) (p : Test V) := G s.1 p s.2
def op (G : Kernel V) := asMap (column G)
def readOp (T : Pairs V →ₗ[ℝ] Triples V) : Kernel V :=
  fun x p z => entries T (x,z) p
def square (H : PairOp V) := asMap (fun s t : V × V => H t.1 t.2 s.1 s.2)
def readSq (T : Pairs V →ₗ[ℝ] Pairs V) : PairOp V :=
  fun i j x z => entries T (x,z) (i,j)
def root (G : Kernel V) := readSq (make (op G)).H
def vec (u : V → V → ℝ) : Pairs V :=
  WithLp.toLp 2 (fun s : V × V => u s.1 s.2)
lemma op_read (T : Pairs V →ₗ[ℝ] Triples V) : op (readOp T) = T := map_entries T
lemma square_read (T : Pairs V →ₗ[ℝ] Pairs V) : square (readSq T) = T := map_entries T
lemma op_sq (G : Kernel V) (u : V → V → ℝ) :
    ‖op G (vec u)‖^2 = ∑ p, (∑ x, ∑ z, u x z*G x p z)^2 := by
  rw [rows_sq]
  refine sum_congr rfl fun p _ => ?_
  rw [op,as_apply,Fintype.sum_prod_type]
  rfl
lemma square_sq (H : PairOp V) (u : V → V → ℝ) :
    ‖square H (vec u)‖^2 = ∑ i, ∑ j, act H u i j ^ 2 := by
  rw [rows_sq,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [square,as_apply,Fintype.sum_prod_type]
  congr 1
  exact sum_congr rfl fun x _ => sum_congr rfl fun z _ => mul_comm _ _
lemma root_rep (G : Kernel V) : Represents G (root G) := by
  intro u
  rw [← square_sq,← op_sq,root,square_read]
  exact (make (op G)).represent _
lemma op_distance (G K : Kernel V) :
    mass (unitVec (V × V)) (op G - op K) = frob G K := by
  rw [distance,sum_comm]
  simp only [op,entries_map,column,frob,Fintype.sum_prod_type]
lemma sq_distance (A B : PairOp V) :
    mass (unitVec (V × V)) (square A - square B) =
       ∑ i, ∑ j, ∑ x, ∑ z, (A i j x z - B i j x z)^2 := by
  rw [distance,sum_comm]
  simp only [square,entries_map,Fintype.sum_prod_type]
lemma root_error [DecidableEq V] (G : Kernel V) (a b : ℝ) :
    mass (unitVec (V × V)) ((make (op G)).H - square (model a b)) = defect (root G) a b := by
  have h := sq_distance (root G) (model a b)
  rw [root,square_read] at h
  exact h
end
end Hexagon.Factor
end
section
namespace Hexagon.Factor
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {a b θ : ℝ}
def candidate (G : Kernel V) (a b : ℝ) :=
  readOp ((make (op G)).lift.comp (square (model a b)))
theorem candidate_cost (G : Kernel V) (a b : ℝ) :
    frob G (candidate G a b) ≤ defect (root G) a b := by
  rw [← op_distance,candidate,op_read,← root_error]
  exact approximation _ _ _
theorem candidate_size (G : Kernel V) (a b : ℝ)
    (h : a^2+b^2 ≤ 8*(Fintype.card V:ℝ)^3*θ) :
    Operator (candidate G a b) θ := by
  intro u
  rw [← op_sq,candidate,op_read,LinearMap.comp_apply]
  refine ((make (op G)).contract _).trans ?_
  rw [square_sq]
  refine (model_op a b u).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · linarith only [h]
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
variable {r : ℕ} {ν : Law.Prob V}
theorem matrix_input (G : (Fin r → V) → Kernel V)
    (ht : 0 ≤ θ)
    (hg : ∀ Y x p z, |G Y x p z| ≤ 1)
    (hs : ∀ Y x p, ∑ z, G Y x p z ^ 2 ≤ 10*(Fintype.card V:ℝ)*θ)
    (hz : ∀ Y x p, ∑ z, G Y x p z = 0)
    (hm : (∑ X : Tuple V r, prefixWeight X * ν.E
      (fun g => frob (G X) (Observe.pull (G (g ∘ X)) g))) ≤
      (Fintype.card V:ℝ)^5*θ/10^27)
    (hl : (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2)
    (hu : a^2+b^2 ≤ 8*(Fintype.card V:ℝ)^3*θ)
    (he : (∑ X : Tuple V r, prefixWeight X * defect (root (G X)) a b) ≤
      (Fintype.card V:ℝ)^5*θ/10^27) :
    MatrixInput ν θ a b G (fun Y => center (candidate (G Y) a b))
      (fun X => root (G X)) := by
  refine ⟨hg,hs,fun _ => sum_center _,fun Y =>
    center_op _ (candidate_size _ _ _ hu) ht,?_,hm,fun _ => root_rep _,hl,he⟩
  refine le_trans (sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_ ?_) he
  · exact (center_cost _ _ (hz _)).trans (candidate_cost _ _ _)
  · unfold prefixWeight
    positivity
end
end Hexagon.Factor
end
section
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [DecidableEq V] {r : ℕ}
lemma fresh_mark {X : Tuple V r} {i j x z : V}
    (hx : x ∉ Set.range X) (hne : x ≠ z) (hm : x ∈ fringe X i j z) :
    x = i ∨ x = j := by
  simp only [fringe,mem_insert,mem_map,mem_univ,true_and] at hm
  rcases hm with e|e|e|e
  · exact (hne e).elim
  · exact Or.inl e
  · exact Or.inr e
  · exact (hx e).elim
lemma fresh_case {X : Tuple V r} {i j x z : V}
    (hx : x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X)
    (h₁ : ¬ (i = x ∧ j = z)) (h₂ : ¬ (i = z ∧ j = x)) :
    z ∉ fringe X i j x ∨ x ∉ fringe X i j z := by
  by_contra! h
  rcases fresh_mark hx.2.1 hx.1 h.2 with he|he <;>
    rcases fresh_mark hx.2.2 hx.1.symm h.1 with hf|hf
  · exact hx.1 (he.trans hf.symm)
  · exact h₁ ⟨he.symm,hf.symm⟩
  · exact h₂ ⟨hf.symm,he.symm⟩
  · exact hx.1 (he.trans hf.symm)
lemma entries_le {f : Tuple V r → PairOp V} {a b : ℝ}
    (hd : ∀ (X : Tuple V r) (i j : V), i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b)
    (X : Tuple V r) (H : PairOp V) (i j x z : V) :
    (H i j x z - model a b i j x z)^2 ≤
      (H i j x z - f X i j x z)^2 +
      (if z ∈ fringe X i j x then 0 else H i j x z ^ 2) +
      (if x ∈ fringe X i j z then 0 else H i j x z ^ 2) +
      2*(if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then 0 else H i j x z ^ 2) +
      2*(if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then 0 else model a b i j x z ^ 2) := by
  have h₁ : 0 ≤ (if z ∈ fringe X i j x then 0 else H i j x z ^ 2) := by
    split <;> positivity
  have h₂ : 0 ≤ (if x ∈ fringe X i j z then 0 else H i j x z ^ 2) := by
    split <;> positivity
  have h₃ := sq_nonneg (H i j x z - f X i j x z)
  by_cases hx : x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X
  · simp only [if_pos hx,mul_zero,add_zero]
    by_cases hs : i = x ∧ j = z
    · obtain ⟨hs₁,hs₂⟩ := hs
      subst x z
      have hm : model a b i j i j = f X i j i j := by simp [model,hx.1,(hd X i j hx).1]
      rw [hm]
      exact (le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂)
    by_cases ht : i = z ∧ j = x
    · obtain ⟨ht₁,ht₂⟩ := ht
      subst x z
      have hh := (hd X i j ⟨hx.1.symm,hx.2.2,hx.2.1⟩).2
      have hm : model a b i j j i = f X i j j i := by simp [model,hx.1.symm,hh]
      rw [hm]
      exact (le_add_of_nonneg_right h₁).trans (le_add_of_nonneg_right h₂)
    have hm : model a b i j x z = 0 := by simp only [model,hs,ht,↓reduceIte,add_zero]
    rw [hm,sub_zero]
    rcases fresh_case hx hs ht with hz|hz
    · rw [if_neg hz]
      linarith only [h₂,h₃]
    · rw [if_neg hz]
      linarith only [h₁,h₃]
  simp only [hx,↓reduceIte]
  linarith only [h₁,h₂,h₃,sq_nonneg (H i j x z + model a b i j x z)]
end
end Hexagon.Variance
end
section
namespace Hexagon.Variance
open Finset Equiv LowDegree Observe
noncomputable section
variable {V : Type} {r : ℕ} {f : Tuple V r → PairOp V}
def marked (X : Tuple V r) (i j : V)
    (h : i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X) : (Fin r ⊕ Bool) ↪ V where
  toFun := Sum.elim X (fun b => if b then i else j)
  inj' := by
    rintro (a|u) (b|v) e
    · exact congrArg Sum.inl (X.injective e)
    · cases v
      · exact (h.2.2 ⟨a,e⟩).elim
      · exact (h.2.1 ⟨a,e⟩).elim
    · cases u
      · exact (h.2.2 ⟨b,e.symm⟩).elim
      · exact (h.2.1 ⟨b,e.symm⟩).elim
    · cases u <;> cases v
      · rfl
      · exact (h.1 e.symm).elim
      · exact (h.1 e).elim
      · rfl
theorem invariant.diagonals [Fintype V] (h : invariant f) :
    ∃ a b : ℝ, ∀ (X : Tuple V r) (i j : V),
      i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b := by
  by_cases hex : ∃ (Y : Tuple V r) (u v : V),
      u ≠ v ∧ u ∉ Set.range Y ∧ v ∉ Set.range Y
  · obtain ⟨Y,u,v,hy⟩ := hex
    refine ⟨f Y u v u v, f Y u v v u, fun X i j hx => ?_⟩
    obtain ⟨g,hg⟩ := ExtendTuples.extend (marked Y u v hy) (marked X i j hx)
    have hX : onTuple r g Y = X := Function.Embedding.ext fun t => hg (.inl t)
    have hi : g u = i := hg (.inr true)
    have hj : g v = j := hg (.inr false)
    simpa only [hX,hi,hj] using And.intro (h g Y u v u v) (h g Y u v v u)
  exact ⟨0,0,fun X i j hi => (hex ⟨X,i,j,hi⟩).elim⟩
variable [DecidableEq V]
theorem invariant.fringe_pair (h : invariant f) (X : Tuple V r) (i j x : V) :
    ∃ a b : ℝ, ∀ z ∉ fringe X i j x, f X i j x z = a ∧ f X i j z x = b := by
  by_cases hex : ∃ y, y ∉ fringe X i j x
  · obtain ⟨y,hy⟩ := hex
    refine ⟨f X i j x y, f X i j y x, fun z hz => ?_⟩
    let g := swap y z
    have hg (a : V) (ha : a ∈ fringe X i j x) : g a = a :=
      swap_apply_of_ne_of_ne (fun e => hy (e ▸ ha)) (fun e => hz (e ▸ ha))
    have hX : onTuple r g X = X := by
      refine Function.Embedding.ext fun t => hg (X t) ?_
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_map.mpr
        ⟨t,mem_univ _,rfl⟩)))
    have hi := hg i (by simp [fringe])
    have hj := hg j (by simp [fringe])
    have hx := hg x (by simp [fringe])
    have hyz : g y = z := swap_apply_left _ _
    simpa only [hX,hi,hj,hx,hyz] using And.intro (h g X i j x y) (h g X i j y x)
  exact ⟨0,0,fun z hz => (hex ⟨z,hz⟩).elim⟩
theorem invariant.fringe_right (h : invariant f) (X : Tuple V r) (i j x : V) :
    ∃ c : ℝ, ∀ z ∉ fringe X i j x, f X i j x z = c := by
  obtain ⟨a,_,ha⟩ := h.fringe_pair X i j x
  exact ⟨a,fun z hz => (ha z hz).1⟩
theorem invariant.fringe_left (h : invariant f) (X : Tuple V r) (i j x : V) :
    ∃ c : ℝ, ∀ z ∉ fringe X i j x, f X i j z x = c := by
  obtain ⟨_,b,hb⟩ := h.fringe_pair X i j x
  exact ⟨b,fun z hz => (hb z hz).2⟩
end
end Hexagon.Variance
end
section
namespace Hexagon.Induct
open Real WordBall Equiv Sixteen
noncomputable section
structure Frame {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) : Prop where
  symm : ∀ g ∈ S, g⁻¹ ∈ S
  nine : Nine S
  degree : 10^16 ≤ Fintype.card V
  large : 100000000 ≤ log (Fintype.card V)
  logs : 100000 ≤ log (log (Fintype.card V))
def base (n : ℕ) := ⌈(100/alpha)*log n⌉₊
def mark (n : ℕ) := ⌈log n^4⌉₊
def Initial (H B : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ R : ℕ, 1 ≤ R → H*log n ≤ exponent S R →
      ∃ W : ℕ, R ≤ W ∧ log W ≤ log R + B*log n ∧
        (Small S W ∨ Sixteen.Ready S W (base n))
def First (H B : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)),
    let n := Fintype.card V
    Frame S → ∀ W : ℕ, 1 ≤ W → H*log n ≤ exponent S W → Sixteen.Ready S W (base n) →
      ∃ R : ℕ, W ≤ R ∧ log R ≤ log W + B*log n ∧
        (Small S R ∨ 4*(mark n:ℝ) ≤ exponent S R ∨ Child S R H (19*log (log n)))
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {R W : ℕ} {A B C H : ℝ}
theorem Frame.nine_le (h : Frame S) : 9 ≤ Fintype.card V :=
  le_trans (by decide) h.degree
theorem Frame.pos (h : Frame S) : 0 < log (Fintype.card V) := by
  linarith only [h.large]
end
end Hexagon.Induct
end
section
namespace Hexagon.Anchor
open Equiv Real LowDegree Law WordBall Induct
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {i : ℕ}
def error (n : ℕ) := exp (-1000*(log n)^2)
end
end Hexagon.Anchor
end
section
namespace Hexagon.Observe
open Finset Equiv Law Four LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
lemma accepted {I : Type} [Fintype I] (w s E : I → ℝ) {L t : ℝ}
    (hl : 0 < L) (ht : 0 < t) (hnn : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hs : ∀ i, s i ≤ t) (he : ∀ i, 0 ≤ E i)
    (hs' : t - (∑ i, w i*s i) ≤ t/10^6) (he' : ∑ i, w i*E i ≤ L*t/10^20) :
    ∃ H : Finset I, 9/10 ≤ ∑ i ∈ H, w i ∧
      ∀ i ∈ H, t/2 ≤ s i ∧ E i ≤ L*t/10^6 := by
  classical
  let good (i : I) := t/2 ≤ s i ∧ E i ≤ L*t/10^6
  let H := univ.filter good
  refine ⟨H,?_,fun i hi => (mem_filter.mp hi).2⟩
  have h (i : I) : w i * (L*t) ≤ (if good i then w i else 0)*(L*t) +
      2*L*(w i*t - w i*s i) + 10^6*(w i * E i) := by
    have h₁ := mul_le_mul_of_nonneg_left (hs i) (mul_nonneg hl.le (hnn i))
    have h₂ := mul_nonneg (hnn i) (he i)
    split
    · linarith only [h₁,h₂]
    rename_i hh
    by_cases hx : t/2 ≤ s i
    · have hh' := (lt_of_not_ge (fun h' => hh ⟨hx,h'⟩))
      linarith only [h₁,mul_le_mul_of_nonneg_left hh'.le (hnn i)]
    linarith only [h₂,mul_le_mul_of_nonneg_left (lt_of_not_ge hx).le
      (mul_nonneg hl.le (hnn i))]
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← sum_filter,
    ← mul_sum,← mul_sum,sum_sub_distrib,← sum_mul,hw,one_mul,one_mul] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hl ht)
  unfold H
  linarith only [hh,mul_le_mul_of_nonneg_left hs' hl.le,he',mul_pos hl ht]
abbrev Trial (S : Scheme V) (r : ℕ) := (Tuple V r × S.I) × Perm V
def weight (S : Scheme V) (ξ : Prob V) (p : Trial S r) :=
  prefixWeight p.1.1 * S.w p.1.2 * ξ.w p.2
omit [DecidableEq V] in
lemma prefix_total (hr : r ≤ Fintype.card V) :
    ∑ X : Tuple V r, prefixWeight X = 1 := by
  have : Nonempty (Tuple V r) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact hr)
  unfold prefixWeight
  rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ (by positivity)]
lemma weight_nn (S : Scheme V) (ξ : Prob V) (p : Trial S r) : 0 ≤ weight S ξ p :=
  mul_nonneg (mul_nonneg (by unfold prefixWeight; positivity) (S.nn _)) (ξ.nonneg _)
lemma by_prefix (S : Scheme V) (ξ : Prob V) (F : Trial S r → ℝ) :
    (∑ p, weight S ξ p * F p) =
      ∑ X, prefixWeight X * ∑ i, S.w i * ξ.E (fun h => F ((X,i),h)) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [weight,Prob.E,mul_assoc,← mul_sum]
lemma weight_total (S : Scheme V) (ξ : Prob V) (hr : r ≤ Fintype.card V) :
    ∑ p : Trial S r, weight S ξ p = 1 := by
  simpa only [mul_one,Prob.E_const,S.total,prefix_total hr] using
    by_prefix S ξ (fun _ : Trial S r => (1:ℝ))
lemma weight_size (S : Scheme V) (ξ : Prob V) (hr : r ≤ Fintype.card V) :
    (∑ p : Trial S r, weight S ξ p * ((S.U p.1.2).card:ℝ)) =
      ∑ i, S.w i * ((S.U i).card:ℝ) := by
  rw [by_prefix S ξ (fun p : Trial S r => ((S.U p.1.2).card:ℝ))]
  simp only [Prob.E_const,← sum_mul,prefix_total hr,one_mul]
end
end Hexagon.Observe
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Sparse
theorem absorb {n r a b E M D B C : ℝ} (hn : 100 ≤ n) (_hr : 0 ≤ r)
    (hu : r+3 ≤ n/10^60) (hm : 0 ≤ M) (hd : 0 ≤ D) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ha : n^2*(a^2+b^2)+n*(2*a*b) ≤ 2*M+2*E)
    (he : E ≤ 61*D + 30/n*C + 60*(r+3)/n*M + 2*B + 20*(r+3)*n*(a^2+b^2)) :
    E ≤ 200*D + 100/n*C + M/10^55 + 4*B := by
  have hn' : 0 < n := by linarith only [hn]
  have hs : 0 ≤ n*(a^2+b^2) := by positivity
  have hl : n^2*(a^2+b^2) ≤ 4*(M+E) := by
    linarith only [ha,mul_nonneg hn'.le (sq_nonneg (a+b)),
      mul_le_mul_of_nonneg_right hn hs,hs]
  have hq : (r+3)*n*(a^2+b^2) ≤ 4*(M+E)/10^60 := by
    linarith only [hl,mul_le_mul_of_nonneg_right hu hs]
  have hx : 60*(r+3)/n ≤ 60/10^60 := by
    rw [div_le_iff₀ hn']
    linarith only [hu]
  have ht : 0 ≤ C/n := div_nonneg hc hn'.le
  rw [div_mul_eq_mul_div, mul_div_assoc] at he
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [he,hq,mul_le_mul_of_nonneg_right hx hm,ht,hm,hd,hb]
end Hexagon.Sparse
end
section
namespace Hexagon.Sparse
open Finset Equiv Law LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
lemma column (x z : V) (a b : ℝ) :
    ∑ i, ∑ j, model a b i j x z ^ 2 ≤ 2*(a^2+b^2) := by
  have he (i j : V) : model a b i j x z = model a b x z i j := by
    simp only [model,eq_comm (a:=i),eq_comm (a:=j),and_comm]
  have hx := act_model a b (model a b x z) x z
  simp only [he,sq]
  rw [← act,hx]
  by_cases h : x = z
  · subst z
    simp [model]
    linarith only [sq_nonneg (a-b)]
  simp [model,h]
  linarith only [sq_nonneg a,sq_nonneg b]
lemma bad_model {r : ℕ} (X : Tuple V r) (a b : ℝ) :
    (∑ x, ∑ z, if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then (0:ℝ)
      else ∑ i, ∑ j, Observe.model a b i j x z ^ 2) ≤
      10*((r:ℝ)+3)*Fintype.card V*(a^2+b^2) := by
  let C := 2*(a^2+b^2)
  have hp : 0 ≤ C := by unfold C; positivity
  let f (x : V) := if x ∈ univ.map X then C else 0
  have hf (x) : 0 ≤ f x := by unfold f; split <;> first | exact hp | exact le_rfl
  have ht : ∑ x, f x = r*C := by
    unfold f
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_map,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
  have hx (x) (h : x ∈ Set.range X) : f x = C := by
    obtain ⟨i,rfl⟩ := h
    exact if_pos (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  refine le_trans (b := ∑ x, ∑ z, (f x + f z + if z = x then C else 0)) ?_ ?_
  · refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
    split
    · split <;> linarith only [hp,hf x,hf z]
    rename_i hh
    refine (column x z a b).trans ?_
    change C ≤ _
    by_cases hz : z = x
    · rw [if_pos hz]
      linarith only [hf x,hf z]
    rw [if_neg hz,add_zero]
    by_cases hy : x ∈ Set.range X
    · rw [hx x hy]
      exact le_add_of_nonneg_right (hf z)
    have hy' : z ∈ Set.range X := by
      by_contra hn
      exact hh ⟨Ne.symm hz,hy,hn⟩
    rw [hx z hy']
    exact le_add_of_nonneg_left (hf x)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum,ht]
  unfold C
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
      (add_nonneg (sq_nonneg a) (sq_nonneg b)),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (mul_nonneg
      (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) (add_nonneg (sq_nonneg a) (sq_nonneg b)))]
end
end Hexagon.Sparse
end
section
namespace Hexagon.Start
open Real
noncomputable section
def rounds (q : ℝ) := ⌈32000*q^2⌉₊
lemma rounds_pos {q : ℝ} (hq : 1 ≤ q) : 1 ≤ rounds q :=
  Nat.ceil_pos.mpr (by
    have : 0 < q := by linarith
    positivity)
lemma rounds_rate {q : ℝ} (hq : 1 ≤ q) :
    let c := 1-(1/(4*q))^2/100
    0 ≤ c ∧ c^(rounds q) ≤ 1/16 := by
  intro c
  have hq0 : 0 < q := by linarith
  have he : c = 1 - 1/(1600*q^2) := by unfold c; ring
  rw [he]
  have hd : 1 ≤ 1600*q^2 := by nlinarith
  have h : 0 ≤ 1-1/(1600*q^2) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hd)
  refine ⟨h,?_⟩
  calc
    _ ≤ exp (-(1/(1600*q^2)))^rounds q := by
      apply pow_le_pow_left₀ h
      linarith only [Real.add_one_le_exp (-(1/(1600*q^2)))]
    _ ≤ exp (-20) := by
      rw [← exp_nat_mul,exp_le_exp,mul_neg,mul_one_div,neg_le_neg_iff,le_div_iff₀ (by positivity)]
      exact le_trans (by ring_nf; exact le_rfl) (Nat.le_ceil (32000*q^2))
    _ ≤ _ := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 20])
def scale (L : ℝ) (k : ℕ) : ℝ := 1+L/k
def price (C L : ℝ) (k : ℕ) : ℝ := C*(scale L k)^40
def bin (D k : ℕ) : ℝ := Nat.choose (2*D+k) k
def tariff (C : ℝ) (D k : ℕ) : ℝ := k*log (64000*C^2)+80*log (bin D k)
lemma price_ge {C L : ℝ} (hc : 1 ≤ C) (hl : 0 ≤ L) (k : ℕ) : 1 ≤ price C L k := by
  have hm : 1 ≤ scale L k := le_add_of_nonneg_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ hm)
lemma bin_ge (D k : ℕ) : 1 ≤ bin D k := by
  unfold bin
  exact_mod_cast Nat.choose_pos (show k ≤ 2*D+k by omega)
lemma tariff_nonneg {C : ℝ} (hc : 1 ≤ C) (D k : ℕ) : 0 ≤ tariff C D k :=
  add_nonneg (mul_nonneg (by positivity) (log_nonneg (by nlinarith)))
    (mul_nonneg (by norm_num) (log_nonneg (bin_ge D k)))
lemma tariff_step {C L : ℝ} {D k : ℕ} (hc : 1 ≤ C) (hl : 0 ≤ L)
    (hd : L ≤ D) (hk : 1 ≤ k) :
    tariff C D k + log (rounds (price C L k)) ≤ tariff C D (k+1) := by
  let q := price C L k
  have hq : 1 ≤ q := price_ge hc hl _
  have hcp : 0 < C := by linarith
  have hb : 0 < bin D k := zero_lt_one.trans_le (bin_ge _ _)
  have hm : 0 < scale L k := by unfold scale; positivity
  have ht : 0 < (rounds q:ℝ) := Nat.cast_pos.mpr (rounds_pos hq)
  have h₁ : log (rounds q) ≤ log (64000*C^2)+80*log (scale L k) := by
    have hr : (rounds q:ℝ) ≤ 64000*C^2*(scale L k)^80 := by
      refine le_trans (Nat.ceil_lt_add_one (show 0 ≤ 32000*q^2 by positivity)).le ?_
      rw [show 64000*C^2*(scale L k)^80 = 64000*q^2 by unfold q price; ring]
      nlinarith
    have hh := log_le_log ht hr
    rw [log_mul (by positivity) (by positivity),log_pow] at hh
    norm_num at hh
    exact hh
  have h₂ : log (scale L k)+log (bin D k) ≤ log (bin D (k+1)) := by
    rw [← log_mul hm.ne' hb.ne']
    apply log_le_log (by positivity)
    have he : ((2:ℝ)*D+k+1)*bin D k = bin D (k+1)*(k+1:ℝ) := by
      unfold bin
      rw [← Nat.add_assoc]
      exact_mod_cast Nat.add_one_mul_choose_eq (2*D+k) k
    have hkp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (k:ℝ)+1)).mp
    rw [← he,mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ hb.le
    unfold scale
    have hk0 : 0 < (k:ℝ) := by linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hd hk0.le, mul_le_mul_of_nonneg_left hkp hl]
  unfold tariff
  push_cast
  change (k:ℝ)*_+_+log (rounds q) ≤ _
  linarith only [h₁,h₂]
lemma tariff_end (C : ℝ) (D : ℕ) :
    tariff C D D ≤ (log (64000*C^2)+240)*D := by
  have hl : log (bin D D) ≤ log ((2:ℝ)^(2*D+D)) :=
    log_le_log (zero_lt_one.trans_le (bin_ge _ _))
      (by unfold bin; exact_mod_cast Nat.choose_le_two_pow (2*D+D) D)
  rw [log_pow] at hl
  push_cast at hl
  have hb : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold tariff
  linarith only [hl,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) D)]
end
end Hexagon.Start
end
section
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W R k : ℕ} {p : Prob V}
def Expands (p : Prob V) (k : ℕ) : Prop :=
  ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
    1/4 * E.card ≤ boundary p E
def pause (p : Prob V) : Prob V where
  w g := (p.w g + (StepBridge.ident V).w g)/2
  nonneg g := div_nonneg (add_nonneg (p.nonneg g) ((StepBridge.ident V).nonneg g))
    (by norm_num)
  total := by rw [← sum_div,sum_add_distrib,p.total,(StepBridge.ident V).total]; norm_num
lemma pause_support (hp : p.Supported S R) : (pause p).Supported S R := by
  intro g hg
  by_cases he : g = 1
  · rw [he]
    exact WordBall.one_mem S R
  apply hp g
  intro hw
  exact hg (by simp [pause,StepBridge.ident,he,hw])
lemma pause_mean (p : Prob V) (f : Equiv.Perm V → ℝ) :
    (pause p).E f = (f 1 + p.E f)/2 := by
  simp only [Prob.E,pause,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib]
  simp [StepBridge.ident,ite_mul,add_comm]
def move (p : Prob V) (f : Tuple V k → ℝ) (x : Tuple V k) :=
  p.E (fun g => f (onTuple k g x))
lemma move_sum (p : Prob V) (f : Tuple V k → ℝ) :
    ∑ x, move p f x = ∑ x, f x := by
  unfold move Prob.E
  rw [sum_comm]
  calc
    _ = ∑ g, p.w g * ∑ x, f x := by
      refine sum_congr rfl fun g _ => ?_
      rw [← mul_sum,Equiv.sum_comp (onTuple k g) f]
    _ = _ := by rw [← sum_mul,p.total,one_mul]
theorem iterate_walk (p : Prob V) (hp : p.Supported S R)
    (c : ℝ) (hc : 0 ≤ c)
    (hgap : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, ((f x + p.E (fun g => f (onTuple k g x)))/2)^2) ≤ c * ∑ x, (f x)^2)
    (t : ℕ) : ∃ u : Prob V, u.Supported S (t*R) ∧
      ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
        (∑ x, (move u f x)^2) ≤ c^t * ∑ x, (f x)^2 := by
  induction t with
  | zero =>
    refine ⟨StepBridge.ident V,?_,?_⟩
    · intro g hg
      have he : g = 1 := by by_contra h; simp [StepBridge.ident,h] at hg
      rw [he]
      exact WordBall.one_mem _ _
    · intro f _
      simp [move,Prob.E,StepBridge.ident,ite_mul,onTuple_one]
  | succ t ih =>
    obtain ⟨u,hu,he⟩ := ih
    rw [Nat.succ_mul,Nat.add_comm]
    refine ⟨(pause p).thenP u,(pause_support hp).thenP hu,?_⟩
    intro f hf
    have he' (x : Tuple V k) : move ((pause p).thenP u) f x =
        (move u f x + p.E (fun g => move u f (onTuple k g x)))/2 := by
      simp only [move,Prob.E_thenP,pause_mean,onTuple_mul,onTuple_one]
    simp only [he']
    rw [pow_succ',mul_assoc]
    exact (hgap (move u f) ((move_sum u f).trans hf)).trans
      (mul_le_mul_of_nonneg_left (he f hf) hc)
lemma exit_lower (p : Prob V) (E : Finset (Tuple V k)) :
    (∑ x ∈ E, (1 - move p (bit E) x)) ≤ boundary p E := by
  have he (x : Tuple V k) : 1 - move p (bit E) x =
      ∑ g, p.w g * (1 - bit E (onTuple k g x)) := by
    simp only [move,Prob.E,mul_sub,mul_one,sum_sub_distrib,p.total]
  simp only [he]
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg g)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ E)
    (f:=fun x => |bit E x - bit E (onTuple k g x)|) fun _ _ _ => abs_nonneg _)
  exact sum_le_sum fun x hx => by rw [show bit E x = 1 by simp [bit,hx]]; exact le_abs_self _
lemma seed_expands (p : Prob V)
    (hm : ∀ x y : Tuple V k, 1/(2*(Fintype.card (Tuple V k):ℝ)) ≤ p.imageMass x y) :
    Expands p k := by
  intro E hd
  refine le_trans ?_ (exit_lower p E)
  rw [show (1:ℝ)/4 * E.card = ∑ _x ∈ E, (1:ℝ)/4 by simp [mul_comm]]
  refine sum_le_sum fun x _ => ?_
  let K : ℝ := Fintype.card (Tuple V k)
  have hk : 0 < K := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hd' : 2*(E.card:ℝ) ≤ K := by unfold K; exact_mod_cast hd
  let f (y : Tuple V k) := 1 - bit E y
  have hf : ∑ y, f y = K - E.card := by
    simp [f,K,bit,sum_sub_distrib]
  have hl := sum_le_sum (s:=univ) fun y _ => mul_le_mul_of_nonneg_right
    (hm x y) (show 0 ≤ f y by unfold f bit; split <;> norm_num)
  rw [← mul_sum,hf,← p.E_image x f] at hl
  unfold f at hl
  rw [p.E_sub,p.E_const] at hl
  refine le_trans ?_ hl
  change 1/4 ≤ 1/(2*K)*(K-E.card)
  field_simp
  linarith only [hd']
theorem expands_of_contract (p : Prob V)
    (he : ∀ f : Tuple V k → ℝ, (∑ x, f x) = 0 →
      (∑ x, (move p f x)^2) ≤ 1/16 * ∑ x, (f x)^2) :
    Expands p k := by
  intro E hd
  by_cases h : E.Nonempty
  · let K : ℝ := Fintype.card (Tuple V k)
    have hK : 0 < K := Nat.cast_pos.mpr (lt_of_lt_of_le (card_pos.mpr h) (card_le_univ E))
    have hd' : 2*(E.card:ℝ) ≤ K := by unfold K; exact_mod_cast hd
    let a := E.card/K
    have ha : K*a = E.card := by unfold a; field_simp
    have ha' : a ≤ 1/2 := by unfold a; field_simp; linarith only [hd']
    have ha₀ : 0 ≤ a := by unfold a; positivity
    let f (x : Tuple V k) := bit E x - a
    have hb : ∑ x, bit E x = (E.card:ℝ) := by simp [bit]
    have hb' : ∑ x, bit E x ^ 2 = (E.card:ℝ) := by simp [bit,ite_pow]
    have hf : ∑ x, f x = 0 := by
      simp only [f,sum_sub_distrib,hb,sum_const,card_univ,nsmul_eq_mul]
      exact sub_eq_zero.mpr ha.symm
    have hs : (∑ x, f x ^ 2) ≤ (E.card:ℝ) := by
      simp only [f,sub_sq,sum_add_distrib,sum_sub_distrib,hb',← sum_mul,← mul_sum,hb,
        sum_const,card_univ,nsmul_eq_mul]
      change E.card - 2*(E.card:ℝ)*a+K*a^2 ≤ (E.card:ℝ)
      linarith only [congrArg (· * a) ha,mul_nonneg (Nat.cast_nonneg (α:=ℝ) E.card) ha₀]
    have hl : (∑ x ∈ E, (move p f x)^2) ≤ 1/16 * E.card :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _ => sq_nonneg _)).trans
        ((he f hf).trans (by gcongr))
    have hu := sum_le_sum (s:=E) fun x _ =>
      (show 3/8 - 2*(move p f x)^2 ≤ 1 - move p (bit E) x by
        have eq : move p f x = move p (bit E) x - a := by
          unfold f move; rw [Prob.E_sub,Prob.E_const]
        linarith only [eq,ha',sq_nonneg (4*move p f x-1)])
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hu
    exact le_trans (by linarith only [hl,hu]) (exit_lower p E)
  · rw [not_nonempty_iff_eq_empty.mp h]
    simpa using boundary_nonneg p (∅ : Finset (Tuple V k))
end
end Hexagon.Start
end
section
namespace Hexagon.Variance
open Law LowDegree Finset Five Start Four.Scale Block Equiv
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} {σ : Prob V}
lemma poincare (h : Expands σ k) (f : Tuple V k → ℝ) (hf : ∑ x, f x = 0) :
    ∑ x, f x ^ 2 ≤ 800*σ.E (fun g => ∑ x, (f x-f (onTuple k g x))^2) := by
  have ht := Five.gap σ (1/4) (by norm_num) h f hf
  have hs := sum_le_sum (s:=univ) fun x _ =>
    (show f x*Start.move σ f x ≤ ((f x + Start.move σ f x)/2)^2 by
      linarith only [sq_nonneg (f x-Start.move σ f x)])
  have hx := hs.trans ht
  have he (g : Perm V) :
      (∑ x, (f x-f (onTuple k g x))^2) =
      (2*∑ x, f x^2) - 2*∑ x, f x*f (onTuple k g x) := by
    have hu := Equiv.sum_comp (onTuple k g) (fun x => f x^2)
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,hu,mul_assoc,← mul_sum]
    ring
  have hh : ∑ x, f x*Start.move σ f x = σ.E (fun g => ∑ x, f x*f (onTuple k g x)) :=
    mean_E f σ (fun x g => f (onTuple k g x))
  simp_rw [he]
  rw [Prob.E_sub,Prob.E_const,Prob.E_mul,← hh]
  linarith only [hx]
lemma centered (h : Expands σ k) (f : Tuple V k → ℝ) (hk : Nonempty (Tuple V k)) :
    avg (fun x => (f x-avg f)^2) ≤
      800*avg (fun x => σ.E (fun g => (f x-f (onTuple k g x))^2)) := by
  have hf : (∑ x, (f x - avg f)) = 0 := by
    have hp : (Fintype.card (Tuple V k):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr hk).ne'
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,avg,← mul_assoc,mul_inv_cancel₀ hp,one_mul,sub_self]
  have hp := poincare h _ hf
  simp only [sub_sub_sub_cancel_right] at hp
  conv_lhs => rw [avg]
  conv_rhs => rw [avg]
  rw [mul_left_comm (800:ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he := mean_E (fun _ : Tuple V k => 1) σ
    (fun x g => (f x-f (onTuple k g x))^2)
  simp only [one_mul] at he
  rwa [he]
lemma lift (h : Expands σ k) (x : Tuple V k) (F : Perm V → ℝ)
    (hf : ∀ g u, onTuple k g x = onTuple k u x → F g = F u) :
    (Prob.unif V).E (fun g => (F g-(Prob.unif V).E F)^2) ≤
      800*(Prob.unif V).E (fun g => σ.E fun u => (F g - F (u*g))^2) := by
  let f := Function.extend (fun g => onTuple k g x) F (fun _ => 0)
  have ht : Function.FactorsThrough F (fun g => onTuple k g x) := fun _ _ he => hf _ _ he
  have he (g : Perm V) : f (onTuple k g x) = F g := ht.extend_apply _ _
  have hm (v : Tuple V k → ℝ) : avg v = (Prob.unif V).E (fun g => v (onTuple k g x)) := by
    rw [Prob.E_unif,avg,mul_sum]
  have hc := centered h f ⟨x⟩
  rw [hm,hm f,hm] at hc
  simp only [← onTuple_mul,he] at hc
  exact hc
lemma uniform_change (g : Perm V) (F : Perm V → ℝ) :
    (Prob.unif V).E (fun u => F (u*g)) = (Prob.unif V).E F := by
  exact Equiv.sum_comp (Equiv.mulRight g) (fun u => (Prob.unif V).w u * F u)
variable {X : Type} [Fintype X]
lemma orbit (h : Expands σ k) (act : Perm V → Perm X)
    (hm : ∀ g u x, act (g*u) x = act g (act u x))
    (hs : ∀ x, ∃ y : Tuple V k, ∀ g u, onTuple k g y = onTuple k u y → act g x = act u x)
    (f : X → ℝ) :
    let m := fun x => (Prob.unif V).E (fun g => f (act g x))
    ∑ x, (f x-m x)^2 ≤ 800*σ.E (fun g => ∑ x, (f x - f (act g x))^2) := by
  intro m
  have he (x : X) (g : Perm V) : m (act g x) = m x := by
    have hh := uniform_change g (fun u => f (act u x))
    simp only [hm] at hh
    exact hh
  have hu (x : X) :
      (Prob.unif V).E (fun g => (f (act g x)-m (act g x))^2) ≤
        800*(Prob.unif V).E (fun g => σ.E fun u => (f (act g x)-f (act u (act g x)))^2) := by
    obtain ⟨y,hy⟩ := hs x
    have hh := lift h y (fun g => f (act g x)) (fun g u hgu => congrArg f (hy g u hgu))
    simp only [hm] at hh
    simp only [he]
    exact hh
  have aux (p : Prob V) (G : X → Perm V → ℝ) :
      (∑ x, p.E (G x)) = p.E fun g => ∑ x, G x g := by
    simpa only [one_mul] using mean_E (fun _ : X => 1) p G
  have hi := sum_le_sum (s:=univ) fun x _ => hu x
  rw [← mul_sum,aux (Prob.unif V) (fun x g => (f (act g x)-m (act g x))^2),
    aux (Prob.unif V) (fun x g => σ.E (fun u => (f (act g x)-f (act u (act g x)))^2))] at hi
  have h₁ (g : Perm V) := Equiv.sum_comp (act g) (fun x => (f x-m x)^2)
  have h₂ (g : Perm V) := Equiv.sum_comp (act g) (fun x => σ.E fun u => (f x-f (act u x))^2)
  simp only [h₁,h₂,Prob.E_const] at hi
  rw [← aux σ (fun x g => (f x-f (act g x))^2)]
  exact hi
end
end Hexagon.Variance
end
section
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
def fresh (X : Tuple V r) (H : PairOp V) :=
  ∑ i, ∑ j, ∑ x, ∑ z, if z ∈ fringe X i j x then 0 else H i j x z ^ 2
def flip (H : PairOp V) : PairOp V := fun i j x z => H i j z x
def sums (H : PairOp V) := ∑ i, ∑ j, ∑ x, (∑ z, H i j x z)^2
omit [Fintype V] in
lemma fringe_card (X : Tuple V r) (i j x : V) : (fringe X i j x).card ≤ r+3 := by
  unfold fringe
  have h₁ := card_insert_le x (insert i (insert j (univ.map X)))
  have h₂ := card_insert_le i (insert j (univ.map X))
  have h₃ := card_insert_le j (univ.map X)
  have h₄ : (univ.map X).card = r := by simp
  omega
lemma fresh_le (X : Tuple V r) (H F : PairOp V)
    (hf : ∀ i j x, ∃ c, ∀ z ∉ fringe X i j x, F i j x z = c)
    (hu : 2*(r+3) ≤ Fintype.card V) :
    let n := (Fintype.card V:ℝ)
    fresh X H ≤ 30*dist H F + 30/n*sums H + 30*((r:ℝ)+3)/n*pairMass H := by
  intro n
  have he (i j x : V) :
      (∑ z, if z ∈ fringe X i j x then 0 else H i j x z ^ 2) ≤
        30*(∑ z, (H i j x z - F i j x z)^2) + 30/n*(∑ z,H i j x z)^2 +
          30*((r:ℝ)+3)/n*(∑ z,H i j x z ^ 2) := by
    have ha := fringe_card X i j x
    refine (Sparse.outside _ _ _ (hf i j x) (by omega) (by omega)).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ha) (by norm_num)) (by positivity))
      (sum_nonneg fun _ _ => sq_nonneg _))
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun x _ => he i j x
  simp only [sum_add_distrib,← mul_sum] at h
  exact h
omit [DecidableEq V] in
lemma flip_back (H F : PairOp V) : dist (flip H) (flip F) = dist H F ∧
    pairMass (flip H) = pairMass H := by
  constructor <;> exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
lemma fresh_flip (X : Tuple V r) (H : PairOp V) :
    fresh X (flip H) = ∑ i, ∑ j, ∑ x, ∑ z, if x ∈ fringe X i j z then 0 else H i j x z ^ 2 :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
end
end Hexagon.Variance
end
section
namespace Hexagon.Block
open Real Start
noncomputable section
lemma possible {D n t : ℝ} {Q : ℕ} (hd : 1 ≤ D) (hq : 2 ≤ Q)
    (ht : 1 ≤ t) (hs : t*D < n/10^10) :
    (t*(Q*D) ≤ n/10^9) ∨
      ∃ q : ℕ, 2 ≤ q ∧ q ≤ Q ∧ t*(q*D) ≤ n/10^9 ∧ n/10^10 ≤ t*(q*D)*D := by
  by_cases he : ∃ q : ℕ, 2 ≤ q ∧ q ≤ Q ∧ t*(q*D) ≤ n/10^9 ∧ n/10^10 ≤ t*(q*D)*D
  · exact Or.inr he
  left
  have hp : 0 ≤ t*D := by nlinarith
  have h (q : ℕ) (h₂ : 2 ≤ q) (hu : q ≤ Q) : t*(q*D) ≤ n/10^9 := by
    induction q, h₂ using Nat.le_induction with
    | base =>
      push_cast
      linarith only [hs,hp]
    | succ q hq ih =>
      have hf := lt_of_not_ge fun h => he ⟨q,hq,by omega,ih (by omega),h⟩
      have hp' : 0 ≤ t*((q:ℝ)*D) := by
        have ht₀ : 0 < t := by linarith
        have hd₀ : 0 < D := by linarith
        positivity
      have hle := le_mul_of_one_le_right hp' hd
      push_cast
      linarith only [hs,hp,hf,hle]
  exact h Q hq le_rfl
lemma run_length (n : ℕ) (hn : 10^16 ≤ n) (ℓ : ℕ) (hl : 1 ≤ ℓ) :
    ∃ N : ℕ, (N:ℝ) ≤ 5*scale (log n) (ℓ+1) ∧ (n:ℝ) ≤ ((2^ℓ:ℕ):ℝ)^N := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0 ≤ log n := log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hl' : 1 ≤ (ℓ:ℝ) := by exact_mod_cast hl
  have hl₀ : 0 < (ℓ:ℝ) := zero_lt_one.trans_le hl'
  have h₂ : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at h
    linarith only [h]
  let N := ⌈2*log n/ℓ⌉₊
  refine ⟨N,?_,?_⟩
  · have hq : 2*log n/(ℓ:ℝ) ≤ 4*log n/(ℓ+1:ℝ) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hl' hL]
    unfold scale
    push_cast
    refine le_trans (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*log n/ℓ)).le ?_
    rw [mul_div_assoc 4] at hq
    linarith only [hq,div_nonneg hL (show 0 ≤ (ℓ:ℝ)+1 by positivity)]
  · have hN : 2*log n ≤ (N:ℝ)*ℓ := (div_le_iff₀ hl₀).mp (Nat.le_ceil _)
    push_cast
    apply (log_le_log_iff hp (by positivity)).mp
    rw [log_pow,log_pow]
    linarith only [hN,mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ N*ℓ by positivity)]
theorem schedule {n ℓ : ℕ} {D : ℝ} (hn : 10^16 ≤ n) (hl : 1 ≤ ℓ) (hd : 1 ≤ D)
    (P : ℕ → ℝ → Prop) (h₀ : P 0 1)
    (step : ∀ (i : ℕ) (t : ℝ), (i:ℝ)+1 ≤ 5*scale (log n) (ℓ+1) → 1 ≤ t → P i t →
      ∀ q : ℕ, 2 ≤ q → q ≤ 2^ℓ → t*(q*D) ≤ (n:ℝ)/10^9 → P (i+1) (t*(q*D))) :
    ∃ (i : ℕ) (t : ℝ), (i:ℝ) ≤ 5*scale (log n) (ℓ+1) ∧ 1 ≤ t ∧ t ≤ (n:ℝ)/10^9 ∧
      (n:ℝ)/10^10 ≤ t*D ∧ P i t := by
  obtain ⟨N,hN,hu⟩ := run_length n hn ℓ hl
  let Q : ℕ := 2^ℓ
  have hQ : 2 ≤ Q := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < 2 by decide) hl
  have hQ' : 2 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have hn' : (10:ℝ)^16 ≤ n := by exact_mod_cast hn
  by_contra he
  have aux (i : ℕ) (hi : i ≤ N) :
      ∃ t : ℝ, (Q:ℝ)^i ≤ t ∧ t ≤ (n:ℝ)/10^9 ∧ P i t := by
    induction i with
    | zero => exact ⟨1,by simp,by linarith only [hn'],h₀⟩
    | succ i ih =>
      obtain ⟨t,h₁,h₂,h₃⟩ := ih (by omega)
      have ht : 1 ≤ t := (one_le_pow₀ (by linarith only [hQ'] : 1 ≤ (Q:ℝ))).trans h₁
      have hb := (Nat.cast_le (α:=ℝ) |>.mpr hi).trans hN
      have hb' : (i:ℝ)+1 ≤ 5*scale (log n) (ℓ+1) := by simpa using hb
      have hs : t*D < (n:ℝ)/10^10 :=
        lt_of_not_ge fun hh => he ⟨i,t,by linarith only [hb'],ht,h₂,hh,h₃⟩
      rcases possible hd hQ ht hs with hfull|⟨q,hq,hq',hcost,hend⟩
      · refine ⟨_,?_,hfull,step i t hb' ht h₃ Q hQ le_rfl hfull⟩
        rw [pow_succ]
        exact mul_le_mul h₁ (le_mul_of_one_le_right (Nat.cast_nonneg _) hd)
          (Nat.cast_nonneg _) (by linarith)
      · have hq₂ : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        exact (he ⟨i+1,_,hb,one_le_mul_of_one_le_of_one_le ht
          (one_le_mul_of_one_le_of_one_le hq₂ hd),hcost,hend,
          step i t hb' ht h₃ q hq hq' hcost⟩).elim
  obtain ⟨t,ht,ht',_⟩ := aux N le_rfl
  have hf : (n:ℝ) ≤ t := hu.trans ht
  linarith only [hf,ht',hn']
end
end Hexagon.Block
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Code
open Finset
abbrev Letter := Fin 16
abbrev Word (k : ℕ) := Fin k → Letter
variable {k q : ℕ}
def diff (x y : Word k) : Finset (Fin k) := univ.filter fun i => x i ≠ y i
lemma diff_comm (x y : Word k) : diff x y = diff y x := by
  ext
  simp [diff,ne_comm]
def weight (x y : Word k) : ℕ := ∏ i, if x i = y i then 16 else 1
lemma total (x : Word k) : ∑ y, weight x y = 31^k := by
  have hc (a : Letter) : (∑ b : Letter, if a = b then (16:ℕ) else 1) = 31 := by
    have hh (b : Letter) : (if a = b then 16 else 1 : ℕ) = 1 + (if a = b then 15 else 0) := by
      split <;> decide
    simp [hh,sum_add_distrib,Letter]
  unfold weight
  rw [← Fintype.prod_sum (κ:= fun _ : Fin k => Letter) (fun i b => if x i = b then (16:ℕ) else 1)]
  simp [hc]
lemma near (x y : Word k) (h : 2*(diff x y).card ≤ k) : 4^k ≤ weight x y := by
  let A := univ.filter fun i => x i = y i
  have ha : A.card+(diff x y).card = k := by
    simpa only [card_univ,Fintype.card_fin,A,diff,ne_eq] using
      card_filter_add_card_filter_not (s:=univ) (fun i => x i = y i)
  have he : weight x y = 4^(2*A.card) := by
    unfold weight
    rw [← prod_filter,prod_const,pow_mul]
    exact congrArg (fun a : ℕ => a^A.card) (by decide : 16 = 4^2)
  rw [he]
  exact Nat.pow_le_pow_right (by decide) (by omega)
lemma fresh (hq : q < 2^k) (f : Fin q → Word k) :
    ∃ y : Word k, ∀ a, k < 2*(diff (f a) y).card := by
  by_contra! h
  have he (y : Word k) : 4^k ≤ ∑ a, weight (f a) y := by
    obtain ⟨a,ha⟩ := h y
    exact (near _ _ ha).trans (single_le_sum (f:=fun i => weight (f i) y)
      (fun _ _ => Nat.zero_le _) (mem_univ a))
  have hu := sum_le_sum (s:=univ) fun y _ => he y
  rw [sum_comm] at hu
  simp only [total,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,smul_eq_mul,
    Word,Letter] at hu
  have hh : q*31^k < 16^k*4^k := calc
    _ < 2^k*31^k := Nat.mul_lt_mul_of_pos_right hq (by positivity)
    _ ≤ _ := by rw [← mul_pow,← mul_pow]; exact Nat.pow_le_pow_left (by decide) _
  exact hh.not_ge hu
def Far (f : Fin q → Word k) : Prop := ∀ a b, a ≠ b → k < 2*(diff (f a) (f b)).card
theorem family (hq : q ≤ 2^k) : ∃ f : Fin q → Word k, Far f := by
  induction q with
  | zero => exact ⟨Fin.elim0,fun a => a.elim0⟩
  | succ q ih =>
    obtain ⟨f,hf⟩ := ih (by omega)
    obtain ⟨y,hy⟩ := fresh (show q < 2^k from hq) f
    refine ⟨Fin.cons y f,?_⟩
    intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact (hab rfl).elim
    · rename_i b
      simpa only [Fin.cons_zero,Fin.cons_succ,diff_comm y] using hy b
    · rename_i a
      simpa only [Fin.cons_zero,Fin.cons_succ] using hy a
    · rename_i a b
      simpa only [Fin.cons_succ] using hf a b (fun h => hab (congrArg Fin.succ h))
end Hexagon.Code
end
section
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section
lemma median_exists {X : Type*} [Fintype X] (f : X → ℝ) :
    ∃ m : ℝ, 2*(univ.filter (fun x => m < f x)).card ≤ Fintype.card X ∧
      2*(univ.filter (fun x => f x < m)).card ≤ Fintype.card X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨0, by simp, by simp⟩
  | inr h =>
    let U (z : X) := univ.filter fun x => f z < f x
    let A := univ.filter fun z => 2*(U z).card ≤ Fintype.card X
    have hA : A.Nonempty := by
      obtain ⟨w,hw,hmax⟩ := univ.exists_max_image f univ_nonempty
      have he : U w = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
        (mem_filter.mp hx).2.not_ge (hmax x (mem_univ _))
      exact ⟨w,mem_filter.mpr ⟨hw,by simp [he]⟩⟩
    obtain ⟨v,hv,hmin⟩ := A.exists_min_image f hA
    refine ⟨f v,(mem_filter.mp hv).2,?_⟩
    let B := univ.filter fun x => f x < f v
    change 2*B.card ≤ _
    by_cases hb : B.Nonempty
    · obtain ⟨y,hy,hymax⟩ := B.exists_max_image f hb
      have hlt : Fintype.card X < 2*(U y).card :=
        lt_of_not_ge fun hle => (mem_filter.mp hy).2.not_ge
          (hmin y (mem_filter.mpr ⟨mem_univ _,hle⟩))
      have hd : Disjoint B (U y) := disjoint_left.mpr fun x hx hx' =>
        (mem_filter.mp hx').2.not_ge (hymax x hx)
      have hu := card_le_univ (B ∪ U y)
      rw [card_union_of_disjoint hd] at hu
      omega
    · rw [not_nonempty_iff_eq_empty.mp hb]
      simp
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
def variation (p : Prob V) (f : Tuple V k → ℝ) : ℝ :=
  p.E fun g => ∑ x, |f x - f (onTuple k g x)|
lemma peel (a b t u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : (a = 0 ∧ u = 0) ∨ (t ≤ a ∧ u = 1))
    (hv : (b = 0 ∧ v = 0) ∨ (t ≤ b ∧ v = 1)) :
    |a-b| = |(a-t*u)-(b-t*v)| + t*|u-v| := by
  rcases hu with ⟨rfl,rfl⟩ | ⟨ha',rfl⟩ <;> rcases hv with ⟨rfl,rfl⟩ | ⟨hb',rfl⟩
  · simp
  · simp [abs_of_nonneg hb,abs_of_nonpos (sub_nonpos.mpr hb')]
  · simp [abs_of_nonneg ha,abs_of_nonneg (sub_nonneg.mpr ha')]
  · rw [show (a-t*1)-(b-t*1) = a-b by ring]
    simp
theorem coarea (p : Prob V) (φ : ℝ)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      φ*E.card ≤ boundary p E)
    (f : Tuple V k → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hs : 2*(univ.filter (fun x => 0 < f x)).card ≤ Fintype.card (Tuple V k)) :
    φ*(∑ x, f x) ≤ variation p f := by
  let E := univ.filter fun x => 0 < f x
  by_cases hE : E.Nonempty
  · obtain ⟨w,hw,hmin⟩ := E.exists_min_image f hE
    have hw' : 0 < f w := (mem_filter.mp hw).2
    let r (x : Tuple V k) := f x - f w * bit E x
    have hspl (x : Tuple V k) : (f x = 0 ∧ bit E x = 0) ∨
        (f w ≤ f x ∧ bit E x = 1) := by
      by_cases hx : x ∈ E
      · exact Or.inr ⟨hmin x hx,by simp [bit,hx]⟩
      · exact Or.inl ⟨le_antisymm (le_of_not_gt fun h =>
          hx (mem_filter.mpr ⟨mem_univ _,h⟩)) (hf x),by simp [bit,hx]⟩
    have hr (x : Tuple V k) : 0 ≤ r x := by
      unfold r
      rcases hspl x with ⟨he,hb'⟩ | ⟨hle,hb'⟩
      · simp [he,hb']
      · simpa [hb'] using sub_nonneg.mpr hle
    have hlt : (univ.filter (fun x => 0 < r x)).card < E.card := by
      apply card_lt_card
      constructor
      · intro x hx
        refine mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 ?_⟩
        exact sub_le_self _ (mul_nonneg hw'.le (by unfold bit; split <;> norm_num))
      · intro hh
        have h := (mem_filter.mp (hh hw)).2
        simp [r,bit,hw] at h
    have hrec := coarea p φ hb r hr ((Nat.mul_le_mul_left 2 hlt.le).trans hs)
    have he : variation p f = variation p r + f w * boundary p E := by
      unfold variation boundary changeSum Prob.E
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [mul_left_comm (f w),← mul_add]
      congr 1
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun x _ => peel _ _ _ _ _ (hf x) (hf _) (hspl x) (hspl _)
    have hbit : ∑ x, bit E x = (E.card:ℝ) := by
      simp only [bit,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    have hr' : ∑ x, r x = ∑ x, f x - f w * E.card := by
      unfold r
      rw [sum_sub_distrib,← mul_sum,hbit]
    rw [hr'] at hrec
    rw [he]
    linarith only [hrec,mul_le_mul_of_nonneg_left (hb E hs) hw'.le]
  · have hzero : f = fun _ => 0 := by
      funext x
      exact le_antisymm (le_of_not_gt fun hx => hE ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩) (hf x)
    simp [hzero,variation,Prob.E]
termination_by (univ.filter (fun x => 0 < f x)).card
decreasing_by exact hlt
lemma split_abs (a b m : ℝ) :
    |max (a-m) 0-max (b-m) 0|+|max (m-a) 0-max (m-b) 0| = |a-b| := by
  rcases le_total a m with ha|ha <;> rcases le_total b m with hb|hb
  · rw [max_eq_right (by linarith : a-m ≤ 0),max_eq_right (by linarith : b-m ≤ 0),
      max_eq_left (by linarith : 0 ≤ m-a),max_eq_left (by linarith : 0 ≤ m-b),
      show (m-a)-(m-b) = b-a by ring, abs_sub_comm b]
    simp
  · rw [max_eq_right (by linarith : a-m ≤ 0),max_eq_left (by linarith : 0 ≤ b-m),
      max_eq_left (by linarith : 0 ≤ m-a),max_eq_right (by linarith : m-b ≤ 0),
      abs_of_nonpos (by linarith : 0-(b-m) ≤ 0), abs_of_nonneg (by linarith : 0 ≤ m-a-0),
      abs_of_nonpos (by linarith : a-b ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ a-m),max_eq_right (by linarith : b-m ≤ 0),
      max_eq_right (by linarith : m-a ≤ 0),max_eq_left (by linarith : 0 ≤ m-b),
      abs_of_nonneg (by linarith : 0 ≤ a-m-0),abs_of_nonpos (by linarith : 0-(m-b) ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ a-b)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ a-m),max_eq_left (by linarith : 0 ≤ b-m),
      max_eq_right (by linarith : m-a ≤ 0),max_eq_right (by linarith : m-b ≤ 0),
      show (a-m)-(b-m) = a-b by ring]
    simp
lemma median_bound {p : Prob V} (h : Expands p k) (f : Tuple V k → ℝ) :
    ∃ m : ℝ, (∑ x, |f x-m|) ≤ 4*variation p f := by
  obtain ⟨m,ha,hb⟩ := median_exists f
  let u (x : Tuple V k) := max (f x-m) 0
  let v (x : Tuple V k) := max (m-f x) 0
  have hu := coarea p (1/4) h u (fun _ => le_max_right _ _)
    (by simpa [u,sub_pos] using ha)
  have hv := coarea p (1/4) h v (fun _ => le_max_right _ _)
    (by simpa [v,sub_pos] using hb)
  have he : variation p u + variation p v = variation p f := by
    unfold variation Prob.E
    rw [← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [← mul_add,← sum_add_distrib]
    exact congrArg (p.w g * ·) (sum_congr rfl fun x _ => split_abs _ _ _)
  have hsum : ∑ x, |f x-m| = ∑ x, u x + ∑ x, v x := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rcases le_total (f x) m with h₁|h₁
    · simp [u,v,max_eq_left (sub_nonneg.mpr h₁),max_eq_right (sub_nonpos.mpr h₁),
        abs_of_nonpos (sub_nonpos.mpr h₁)]
    · simp [u,v,max_eq_left (sub_nonneg.mpr h₁),max_eq_right (sub_nonpos.mpr h₁),
        abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact ⟨m,by linarith only [hu,hv,he,hsum]⟩
lemma deviation {p : Prob V} (h : Expands p k) (f : Tuple V k → ℝ) (d : ℝ)
    (hd : ∑ x, f x = (Fintype.card (Tuple V k):ℝ)*d) :
    (∑ x, |f x-d|) ≤ 8*variation p f := by
  obtain ⟨m,hm⟩ := median_bound h f
  have hu := abs_sum_le_sum_abs (s:=univ) (f:=fun x => f x-m)
  rw [sum_sub_distrib,hd,sum_const,card_univ,nsmul_eq_mul,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm d m] at hu
  have hl := sum_le_sum (s:=univ) fun x _ => abs_sub_le (f x) m d
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at hl
  linarith only [hu,hm,hl]
end
end Hexagon.Start
end
section
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section
open Four
variable {V : Type} [Fintype V] [DecidableEq V] {k j : ℕ} {σ : Prob V}
variable {r : ℕ}
def completions (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (x : Tuple V k) : ℝ :=
  (E.filter fun z => i.trans z = x).card
lemma completion_sum (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) :
    ∑ x, completions E i x = E.card := by
  unfold completions
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter E univ (fun z => i.trans z)]
  simp
lemma completion_fiber (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (x : Tuple V k) :
    completions E i x = ∑ z, if i.trans z = x then bit E z else 0 := by
  unfold completions
  rw [← sum_filter]
  simp only [bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext z
  simp [and_comm]
lemma completion_move (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (x : Tuple V k)
    (g : Equiv.Perm V) :
    completions E i (onTuple k g x) =
      ∑ z, if i.trans z = x then bit E (onTuple r g z) else 0 := by
  rw [completion_fiber,← Equiv.sum_comp (onTuple r g)]
  refine sum_congr rfl fun z _ => ?_
  have h : i.trans (onTuple r g z) = onTuple k g (i.trans z) :=
    Function.Embedding.ext fun _ => rfl
  simp only [h,Equiv.apply_eq_iff_eq]
lemma completion_variation (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) :
    variation σ (completions E i) ≤ boundary σ E := by
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (σ.nonneg g)
  have hh (P : Prop) [Decidable P] (a b : ℝ) :
      |(if P then a else 0)-(if P then b else 0)| = if P then |a-b| else 0 := by
    split <;> simp
  simp only [completion_move]
  simp only [completion_fiber,← sum_sub_distrib]
  refine (sum_le_sum fun x _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  simp [hh,changeSum]
def meanDegree (E : Finset (Tuple V r)) (k : ℕ) : ℝ :=
  E.card/(Fintype.card (Tuple V k):ℝ)
theorem marginal (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r) (h : Expands σ k) :
    (∑ x, |completions E i x - meanDegree E k|) ≤ 8*boundary σ E := by
  refine le_trans (deviation h _ _ ?_) (mul_le_mul_of_nonneg_left
    (completion_variation E i) (by norm_num))
  rw [completion_sum]
  by_cases hp : E.Nonempty
  · obtain ⟨x,_⟩ := hp
    have hk : 0 < (Fintype.card (Tuple V k):ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i.trans x⟩)
    unfold meanDegree
    field_simp
  · simp [meanDegree,not_nonempty_iff_eq_empty.mp hp]
theorem omitted_bound (E : Finset (Tuple V r)) (i : Fin k ↪ Fin r)
    (h : Expands σ k) {a : ℝ} (ha : 0 ≤ a) :
    a*(discard E a i).card ≤ (1+a)*(8*boundary σ E) := by
  let H := heavy E a i
  have hdis : (discard E a i).card = ∑ x ∈ H, (E.filter fun z => i.trans z = x).card := by
    rw [sum_card_fiberwise_eq_card_filter E H (fun z => i.trans z)]
    rfl
  rw [hdis,Nat.cast_sum,mul_sum]
  have hb := (sum_le_sum_of_subset_of_nonneg (subset_univ H)
    (f:=fun x => |completions E i x - meanDegree E k|) (fun _ _ _ => abs_nonneg _)).trans
    (marginal E i h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by linarith))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have hc := (mem_filter.mp hx).2
  rw [mul_div_assoc] at hc
  change (1+a)*meanDegree E k < completions E i x at hc
  change a*completions E i x ≤ _
  linarith only [hc,mul_le_mul_of_nonneg_left (le_abs_self (completions E i x - meanDegree E k))
    (show 0 ≤ 1+a by linarith)]
end
end Hexagon.Start
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Observe
open Finset Equiv Four.Dist Law LowDegree
noncomputable section
variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R] {θ : ℝ} {ν : Prob V}
omit [DecidableEq V] in
lemma frob_pull (G H : Kernel V) (g : Perm V) : frob (pull G g) (pull H g) = frob G H := by
  let e : Test V ≃ Test V := Equiv.arrowCongr (Equiv.refl (Fin 3)) g
  refine Fintype.sum_equiv e _ _ fun _ => ?_
  refine Fintype.sum_equiv g _ _ fun _ => ?_
  exact Fintype.sum_equiv g _ _ fun _ => rfl
omit [DecidableEq V] in
lemma frob_triangle (G H K : Kernel V) : frob G K ≤ 2*frob G H + 2*frob H K := by
  unfold frob
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun b _ => sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  linarith only [sq_nonneg (G x b z + K x b z - 2*H x b z)]
omit [DecidableEq V] in
lemma center_discrepancy (G H K : Kernel V) (g : Perm V) (hk : Centered K) :
    discrepancy (center G) K g ≤
      ((Fintype.card V:ℝ)^3)⁻¹ * (2*frob G (pull H g) + 2*frob H K) := by
  unfold discrepancy
  simp_rw [uniform_cube]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h (b : Test V) (x : V) : ∑ z, K (g x) (g ∘ b) (g z) = 0 :=
    (Equiv.sum_comp g (K (g x) (g ∘ b))).trans (hk _ _)
  refine (sum_le_sum fun b _ => sum_le_sum fun x _ =>
    center_contraction G x b _ (h b x)).trans ?_
  exact (frob_triangle G (pull H g) (pull K g)).trans_eq (by rw [frob_pull])
variable {r : ℕ} {a b : ℝ} {G K : (Fin r → V) → Kernel V} {H : Tuple V r → PairOp V}
theorem MatrixInput.mean_discrepancy (D : MatrixInput ν θ a b G K H)
    (hn : 0 < Fintype.card V) (hθ : 0 ≤ θ) :
    (∑ X : Tuple V r, prefixWeight X * ν.E
      (fun g => discrepancy (center (G X)) (K (g ∘ X)) g)) ≤
      (Fintype.card V:ℝ)^2*θ/10^25 := by
  let n := (Fintype.card V:ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  let d (g : Perm V) (X : Tuple V r) := frob (G X) (pull (G (g ∘ X)) g)
  let e (Y : Fin r → V) := frob (G Y) (K Y)
  have hx (g : Perm V) : (∑ X : Tuple V r, prefixWeight X * e (g ∘ X)) =
      ∑ X : Tuple V r, prefixWeight X * e X :=
    Fintype.sum_equiv (onTuple r g) _ _ (fun _ => rfl)
  have h (g : Perm V) :
      (∑ X : Tuple V r, prefixWeight X * discrepancy (center (G X)) (K (g ∘ X)) g) ≤
      (n^3)⁻¹ * (2*(∑ X, prefixWeight X * d g X) +
        2*(∑ X : Tuple V r, prefixWeight X * e X)) := by
    rw [← hx g]
    refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ => mul_le_mul_of_nonneg_left
      (center_discrepancy (G X) (G (g ∘ X)) (K (g ∘ X)) g (D.centered _))
      (by unfold prefixWeight; positivity : 0 ≤ prefixWeight X)).trans_eq ?_
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    unfold d e n
    ring
  rw [← avg_weights ν prefixWeight (fun (X : Tuple V r) g =>
    discrepancy (center (G X)) (K (g ∘ X)) g)]
  refine (e_mono ν h).trans ?_
  rw [ν.E_mul,avg_add,ν.E_mul,ν.E_const,avg_weights ν prefixWeight (fun X g => d g X)]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left D.moved (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left D.clip (by norm_num : (0:ℝ) ≤ 2)))
    (by positivity : 0 ≤ (n^3)⁻¹)).trans ?_
  change (n^3)⁻¹ * (2*(n^5*θ/10^27)+2*(n^5*θ/10^27)) ≤ n^2*θ/10^25
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (pow_nonneg hn'.le 5) hθ]
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv LowDegree
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {a b θ : ℝ}
lemma coefficient_numbers {n M E : ℝ} (hn : 100 ≤ n) (hθ : 0 ≤ θ)
    (h₁ : 4*M ≤ 5*(n^2*(a^2+b^2)+n*(2*a*b)) + 20*E)
    (h₂ : n^2*(a^2+b^2)+n*(2*a*b) ≤ 2*M + 2*E)
    (hl : 2/5*n^5*θ ≤ M) (hu : M ≤ 2*n^5*θ) (he : E ≤ n^5*θ/10^27) :
    n^3*θ/4 ≤ a^2+b^2 ∧ a^2+b^2 ≤ 8*n^3*θ := by
  have hn' : 0 < n := by linarith only [hn]
  have h := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ n*(a^2+b^2))
  have hp := mul_nonneg (pow_nonneg hn'.le 5) hθ
  constructor
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
    linarith only [h,h₁,hl,he,hp,mul_nonneg hn'.le (sq_nonneg (a-b))]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn')
  linarith only [h,h₂,hu,he,hp,mul_nonneg hn'.le (sq_nonneg (a+b))]
lemma average_bounds {J : Type} [Fintype J] (w f e : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) (A : ℝ)
    (h : ∀ j, 4*f j ≤ 5*A + 20*e j ∧ A ≤ 2*f j + 2*e j) :
    4*(∑ j, w j*f j) ≤ 5*A + 20*(∑ j, w j*e j) ∧
    A ≤ 2*(∑ j, w j*f j) + 2*(∑ j, w j*e j) := by
  have h₁ := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j).1 (hw j)
  have h₂ := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j).2 (hw j)
  have mul (b : ℝ) (v : J → ℝ) : (∑ j, w j*(b*v j)) = b*∑ j, w j*v j := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [mul_add,sum_add_distrib] at h₁ h₂
  rw [mul 4 f,mul 20 e,← sum_mul,ht,one_mul] at h₁
  rw [mul 2 f,mul 2 e,← sum_mul,ht,one_mul] at h₂
  exact ⟨h₁,h₂⟩
theorem coefficient_bound (G : (Fin r → V) → Kernel V) (H : Tuple V r → PairOp V)
    (hn : 100 ≤ Fintype.card V) (hr : r ≤ Fintype.card V) (hθ : 0 ≤ θ)
    (hrep : ∀ X : Tuple V r, Represents (G X) (H X))
    (hl : 2/5*(Fintype.card V:ℝ)^5*θ ≤ ∑ X : Tuple V r, prefixWeight X * kernelMass (G X))
    (hu : (∑ X : Tuple V r, prefixWeight X * kernelMass (G X)) ≤ 2*(Fintype.card V:ℝ)^5*θ)
    (he : (∑ X, prefixWeight X * defect (H X) a b) ≤ (Fintype.card V:ℝ)^5*θ/10^27) :
    (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2 ∧ a^2+b^2 ≤ 8*(Fintype.card V:ℝ)^3*θ := by
  have hh := average_bounds prefixWeight (fun X : Tuple V r => kernelMass (G X))
    (fun X => defect (H X) a b) (fun _ => by unfold prefixWeight; positivity)
    (prefix_total hr) _ (fun X => mass_compare _ _ a b (hrep X))
  rw [model_mass] at hh
  exact coefficient_numbers (by exact_mod_cast hn) hθ hh.1 hh.2 hl hu he
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Four Law Real
variable {V J R : Type} [Fintype V] [DecidableEq V] [Fintype J] [Fintype R] {θ t : ℝ} {ξ ν : Prob V}
theorem kernel_atom (S : Scheme V) (w : J → ℝ) (X : J → R → V)
    (c : J → Kernel V) (K : (R → V) → Kernel V)
    (hn : 100 ≤ Fintype.card V) (hl : 1 ≤ log (Fintype.card V))
    (hξ : Five.Strong ξ 6) (hν : Five.Separated ν)
    (hw : ∀ j, 0 ≤ w j) (htot : ∑ j, w j = 1)
    (ht : 1 ≤ t) (hθ : 0 ≤ θ) (hz : 1/10^12 ≤ t*θ)
    (hlen : (Fintype.card S.K:ℝ) + Fintype.card R ≤ 10^30*log (Fintype.card V))
    (hc : ∀ j, Centered (c j))
    (hb : ∀ j x b z, |c j x b z| ≤ 2)
    (hsq : ∀ j x b, ∑ z, c j x b z ^ 2 ≤ 10*(Fintype.card V:ℝ)*θ)
    (hk : ∀ Y, Centered (K Y)) (hK : ∀ Y, Control (K Y) θ)
    (hsize : (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ 2*t)
    (hmove : S.transport ξ + S.transport ν ≤ t/10^25)
    (hmat : (∑ j, w j * ν.E (fun g => discrepancy (c j) (K (g ∘ X j)) g)) ≤
      (Fintype.card V:ℝ)^2*θ/10^25)
    (hspread : ∃ H : Finset ((J × S.I) × Perm V),
      9/10 ≤ ∑ p ∈ H, pairWeight S w p.1 * ξ.w p.2 ∧
      ∀ p ∈ H, ((S.U p.1.2).card:ℝ) ≤ 2*t ∧
        Spread (t*θ) (signal (S.U p.1.2) (c p.1.1) p.2)) :
    ∃ g, exp (-(10:ℝ)^66*(log (Fintype.card V))^2) ≤ ν.w g := by
  have D : Input ξ ν t θ (pairWeight S w)
      (fun p => S.U p.2) (fun p => c p.1)
      (fun p => pack S (X p.1) p.2) (predict S K) := by
    refine ⟨by omega,hl,hξ,hν,fun p => mul_nonneg (hw p.1) (S.nn p.2),
      pair_total S w htot,ht,hz,?_,fun p => hc p.1,fun p => hb p.1,
      fun p => hsq p.1,hspread,?_⟩
    · simpa only [Slots,Fintype.card_sum,Nat.cast_add] using hlen
    · exact price_total S w X c K hn hξ (zero_le_one.trans ht) hθ hw htot
        hc hk hK hsize hmove hmat
  exact D.atom
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Four Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {t θ a b : ℝ} {ξ ν : Prob V} {G K : (Fin r → V) → Kernel V} {H : Tuple V r → PairOp V}
theorem spread_rows {G : Kernel V} {H : PairOp V} {U : Finset V} {g : Perm V}
    (hn : 0 < Fintype.card V) (ht : 1 ≤ t) (hθ : 0 < θ)
    (hl : t/2 ≤ (U.card:ℝ)) (hu : (U.card:ℝ) ≤ t)
    (ht' : t ≤ (Fintype.card V:ℝ)/10^9)
    (hG : Represents G H) (hab : (Fintype.card V:ℝ)^3*θ/4 ≤ a^2+b^2)
    (he : ∑ x, row H a b (vec U g) x ≤ (Fintype.card V:ℝ)^4*θ*t/10^6) :
    Spread (t*θ) (signal U (center G) g) := by
  let n := (Fintype.card V:ℝ)
  let B := univ.filter fun x => n^3*(t*θ)/1000 < row H a b (vec U g) x
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hb : 100*B.card ≤ Fintype.card V := by
    have hs : B.card*(n^3*(t*θ)/1000) ≤ n^4*θ*t/10^6 := by
      rw [← nsmul_eq_mul,← sum_const]
      refine le_trans ?_ he
      exact (sum_le_sum fun x hx => (mem_filter.mp hx).2.le).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => row_nn _ _ _ _ _)
    have h : 100*(B.card:ℝ) ≤ n := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < n^3*(t*θ))
      linarith only [hs,mul_nonneg (Nat.cast_nonneg B.card)
        (by positivity : 0 ≤ n^3*(t*θ))]
    unfold n at h
    exact_mod_cast h
  have hu' : 100*U.card ≤ Fintype.card V := by
    exact_mod_cast (show 100*(U.card:ℝ) ≤ Fintype.card V by
      linarith only [hu,ht',Nat.cast_nonneg (α:=ℝ) (Fintype.card V)])
  let D := (B ∪ U.map g.toEmbedding)ᶜ
  have hd {x : V} (hx : x ∈ D) : x ∉ U.map g.toEmbedding ∧
      row H a b (vec U g) x ≤ n^3*(t*θ)/1000 := by
    have h := mem_compl.mp hx
    exact ⟨fun h' => h (mem_union_right _ h'),le_of_not_gt fun h' =>
      h (mem_union_left _ (mem_filter.mpr ⟨mem_univ x,h'⟩))⟩
  refine ⟨D,?_,?_⟩
  · have h := card_union_le B (U.map g.toEmbedding)
    rw [card_map] at h
    unfold D
    rw [card_compl]
    omega
  exact fun _ hx _ hy hxy => separated_rows hn ht hθ.le hl hu ht' hG hab hxy
    (hd hx).1 (hd hy).1 (hd hx).2 (hd hy).2
def rowCost (S : Scheme V) (H : Tuple V r → PairOp V) (a b : ℝ) (p : Trial S r) :=
  ∑ x, row (H p.1.1) a b (vec (S.U p.1.2) p.2) x
theorem MatrixInput.mean_cost (D : MatrixInput ν θ a b G K H)
    (S : Scheme V) (hn : 100 ≤ Fintype.card V) (hξ : Five.Strong ξ 6)
    (ht : 1 ≤ t) (hθ : 0 < θ) (hu : ∀ i, ((S.U i).card:ℝ) ≤ t) :
    (∑ p, weight S ξ p * rowCost S H a b p) ≤ (Fintype.card V:ℝ)^4*θ*t/10^20 := by
  let n := (Fintype.card V:ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr (by omega)
  have h (X : Tuple V r) : (∑ i, S.w i * ξ.E (fun h => rowCost S H a b ((X,i),h))) ≤
      2*t/n*defect (H X) a b := by
    have h₀ : 0 ≤ defect (H X) a b := by
      unfold defect
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have h₁ (i : S.I) := (row_mean hn hξ (S.U i) (H X) a b).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hu i) (by norm_num : (0:ℝ) ≤ 2)) hn'.le) h₀)
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h₁ i) (S.nn i)).trans_eq
      (by rw [← sum_mul,S.total,one_mul])
  rw [by_prefix]
  refine (sum_le_sum fun X _ => mul_le_mul_of_nonneg_left (h X)
    (by unfold prefixWeight; positivity : 0 ≤ prefixWeight X)).trans ?_
  have he : (∑ X, prefixWeight X * (2*t/n*defect (H X) a b)) =
      2*t/n * ∑ X, prefixWeight X * defect (H X) a b := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left D.approximation (by positivity : 0 ≤ 2*t/n)).trans ?_
  change 2*t/n*(n^5*θ/10^27) ≤ n^4*θ*t/10^20
  rw [div_mul_eq_mul_div,div_le_iff₀ hn']
  linarith only [mul_nonneg (mul_nonneg (pow_nonneg hn'.le 5) hθ.le) (zero_le_one.trans ht)]
theorem MatrixInput.spread (D : MatrixInput ν θ a b G K H)
    (S : Scheme V) (hn : 100 ≤ Fintype.card V) (hr : r ≤ Fintype.card V)
    (hξ : Five.Strong ξ 6) (ht : 1 ≤ t) (hθ : 0 < θ)
    (ht' : t ≤ (Fintype.card V:ℝ)/10^9)
    (hu : ∀ i, ((S.U i).card:ℝ) ≤ t)
    (hmean : t - (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ t/10^6) :
    ∃ A : Finset (Trial S r), 9/10 ≤ ∑ p ∈ A, weight S ξ p ∧
      ∀ p ∈ A, ((S.U p.1.2).card:ℝ) ≤ 2*t ∧
        Spread (t*θ) (signal (S.U p.1.2) (center (G p.1.1)) p.2) := by
  have hn' : 0 < Fintype.card V := by omega
  have he := D.mean_cost S hn hξ ht hθ hu
  obtain ⟨A,hA,ha⟩ := accepted (weight S ξ) (fun p => ((S.U p.1.2).card:ℝ))
    (rowCost S H a b) (show 0 < (Fintype.card V:ℝ)^4*θ by positivity)
    (zero_lt_one.trans_le ht) (weight_nn S ξ) (weight_total S ξ hr)
    (fun p => hu p.1.2) (fun _ => sum_nonneg fun _ _ => row_nn _ _ _ _ _)
    (by rw [weight_size S ξ hr]; exact hmean) he
  refine ⟨A,hA,?_⟩
  intro p hp
  obtain ⟨hsize,hcost⟩ := ha p hp
  exact ⟨(hu p.1.2).trans (by linarith only [ht]),spread_rows hn' ht hθ hsize
    (hu p.1.2) ht' (D.represents _) D.lower hcost⟩
end
end Hexagon.Observe
end
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Hexagon.Route
open Real Anchor
noncomputable section
structure Costs (n : ℕ) (N : ℝ) where
  L : ℝ
  r : ℕ
  u : ℝ
  bonus : ℝ
  toll : ℕ → ℝ
  log_eq : L = log n
  large : 10^16 ≤ L
  len : (r:ℝ)+1 ≤ 2*L
  size : 100*L ≤ N
  u_pos : 0 < u
  u_small : u ≤ 1/10^6
  charge : (r:ℝ)*u ≤ 1/10^6
  scaled : u*N = 100*L
  fine : ∀ j, 20*N*error n + 2*N*toll j ≤ u*toll (j+1)
  toll_nn : ∀ j, 0 ≤ toll j
  small : toll (2*r) ≤ 1/10^6
  start : 0 < bonus
  payment : u*bonus ≤ 1/10^6
  decay : bonus*(1/10)^r ≤ 1/10^6
  count : 4*N ≤ (log n)^2*bonus
variable {n : ℕ} {N : ℝ}
namespace Costs
variable (c : Costs n N)
def a (j : ℕ) : ℝ := 1 + 3*j*c.u + 3/10^6*(1 - (1/10)^j)
end Costs
end
end Hexagon.Route
end
section
namespace Hexagon.Observe
open Finset Equiv Four LowDegree Law Real
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {ξ ν : Prob V} {t θ a b : ℝ} {G K : (Fin r → V) → Kernel V} {H : Tuple V r → PairOp V}
theorem relation_atom (S : Scheme V) (D : MatrixInput ν θ a b G K H)
    (hn : 100 ≤ Fintype.card V) (hl : 1 ≤ log (Fintype.card V))
    (hr : r ≤ Fintype.card V) (hξ : Five.Strong ξ 6) (hν : Five.Separated ν)
    (ht : 1 ≤ t) (hθ : 0 < θ) (hz : 1/10^12 ≤ t*θ)
    (ht' : t ≤ (Fintype.card V:ℝ)/10^9)
    (hu : ∀ i, ((S.U i).card:ℝ) ≤ t)
    (hmean : t - (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ t/10^6)
    (hmξ : S.transport ξ ≤ t/10^1500) (hmν : S.transport ν ≤ t/10^1500)
    (hK : (Fintype.card S.K:ℝ) ≤ 10^25*log (Fintype.card V))
    (hR : (r:ℝ) ≤ 10^25*log (Fintype.card V)) :
    ∃ g, exp (-(10:ℝ)^66*(log (Fintype.card V))^2) ≤ ν.w g := by
  have hn' : 0 < Fintype.card V := by omega
  have hm : t/10^1500 ≤ t/10^26 := div_le_div_of_nonneg_left (zero_le_one.trans ht)
    (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide))
  have hsum : S.transport ξ + S.transport ν ≤ t/10^25 := by
    linarith only [hmξ.trans hm,hmν.trans hm,ht]
  have hsize : (∑ i, S.w i * ((S.U i).card:ℝ)) ≤ 2*t := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (S.nn i)).trans ?_
    rw [← sum_mul,S.total,one_mul]
    linarith only [ht]
  have hlen : (Fintype.card S.K:ℝ) + Fintype.card (Fin r) ≤
      10^30*log (Fintype.card V) := by
    rw [Fintype.card_fin]
    linarith only [hK,hR,hl]
  refine kernel_atom (J := Tuple V r) (R := Fin r) S prefixWeight (fun X => X)
    (fun X => center (G X)) K hn hl hξ hν
    (fun _ => by unfold prefixWeight; positivity) (prefix_total hr)
    ht hθ.le hz hlen (fun X => sum_center (G X))
    (fun X => center_bound (D.entries X)) ?_ D.centered
    (fun Y => (D.bounded Y).control hn') hsize hsum
    (D.mean_discrepancy hn' hθ.le) (D.spread S hn hr hξ ht hθ ht' hu hmean)
  intro X x p
  exact (center_squares (G X) x p).trans (D.squares X x p)
end Hexagon.Observe
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W R k : ℕ} {p : Prob V}
lemma enlarge_radius {n t : ℕ} (hn : 1 ≤ n) (W : ℕ) :
    ⌊(W:ℝ)*log n^t⌋₊ ≤ W*n^t := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hu : log n ≤ n := (log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_pow]
  exact (Nat.floor_le (by positivity)).trans (by gcongr)
lemma seed (h : Frame S) (hr : 1 ≤ R) :
    let W := R * (Fintype.card V)^40
    ∃ σ ξ : Prob V, σ.Supported S W ∧ ξ.Supported S W ∧ Expands σ 6 ∧ Strong ξ 6 := by
  intro W
  let n := Fintype.card V
  have hn : 9 ≤ n := h.nine_le
  have h₁ : 1 ≤ n := by omega
  have hm : Mix S (n^30) 6 := six_mix h.symm h.nine_le h.nine
  obtain ⟨h6D,_,hd,_⟩ := start_degree n h.large h.logs
  obtain ⟨ξ,hξ,hξ'⟩ := amplify_five h.symm h.large
    ((Nat.cast_le.mpr h6D).trans hd) (le_trans (by decide : 6 ≤ 9) hn) hm
  obtain ⟨σ,hσ,hσ'⟩ := hm
  have hx : n^40 ≤ W := Nat.le_mul_of_pos_left _ hr
  have hu : n^30 ≤ W := (Nat.pow_le_pow_right h₁ (by decide : 30 ≤ 40)).trans hx
  have hv : ⌊((n^30:ℕ):ℝ)*log n^10⌋₊ ≤ W := by
    refine (enlarge_radius h₁ (n^30)).trans ?_
    rw [← pow_add]
    exact hx
  exact ⟨σ,ξ,fun g hg => ball_mono hu (hσ g hg),fun g hg => ball_mono hv (hξ g hg),
    seed_expands σ hσ',hξ'⟩
lemma end_mix (h : Frame S) (hp : p.Supported S W) (he : Expands p k)
    (hk : (k:ℝ) ≤ log (Fintype.card V)^3) : Mix S (W*(Fintype.card V)^300) k := by
  let n := Fintype.card V
  let L := log n
  have hL : 4 ≤ L := le_trans (by norm_num) h.large
  have h1 : 1 ≤ L := by linarith
  have hl : 0 < L := by linarith
  have hW : W ≤ ⌊(W:ℝ)*L^10⌋₊ :=
    Nat.le_floor (le_mul_of_one_le_right (Nat.cast_nonneg W) (one_le_pow₀ h1))
  have h₁ : (L^120)⁻¹ ≤ 1/4 := by
    rw [← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact hL.trans (by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 120))
  have hb (E : Finset (Tuple V k)) (hd : 2*E.card ≤ Fintype.card (Tuple V k)) :
      (L^120)⁻¹ * E.card ≤ boundary p E :=
    le_trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)) (he E hd)
  obtain ⟨u,hu,hm⟩ := walk_mix (W:=W) (k:=k) p h.large (by linarith only [hk])
    (fun g hg => ball_mono hW (hp g hg)) (Five.gap p _ (by positivity) hb)
  have hn : 1 ≤ n := le_trans (by decide) h.nine_le
  exact ⟨u,fun g hg => ball_mono (enlarge_radius hn W) (hu g hg),hm⟩
lemma end_cost {n D W : ℕ} (hn : 100 ≤ n) (hd : 6 ≤ D) (hd' : D ≤ n) (hw : 1 ≤ W) :
    W ≤ 100*D*(W*n^300) ∧ log (100*D*(W*n^300):ℕ) ≤ log W + 302*log n := by
  have hn' : 1 ≤ n := by omega
  have h₁ : W ≤ W*n^300 := Nat.le_mul_of_pos_right _ (one_le_pow₀ hn')
  refine ⟨h₁.trans (Nat.le_mul_of_pos_left _ (by omega)),?_⟩
  have hp : 0 < D := by omega
  have h₀ : log 100 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast hn)
  have h₂ : log D ≤ log n := log_le_log (by positivity) (by exact_mod_cast hd')
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity),log_pow]
  push_cast
  linarith only [h₀,h₂]
end
end Hexagon.Start
end
section
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W R k : ℕ} {p : Prob V}
structure Cut (σ ξ ν : Prob V) (E : Finset (Tuple V (k+1))) (ε : ℝ) : Prop where
  pos : 0 < E.card
  half : 2 * E.card ≤ Fintype.card (Tuple V (k+1))
  expands : Expands σ k
  close : Strong ξ 6
  separate : Separated ν
  drift : boundary σ E ≤ ε * E.card
  low : boundary ξ E ≤ ε * E.card
  high : boundary ν E ≤ ε * E.card
def Separation (A C : ℝ) : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {j : ℕ},
    let n := Fintype.card X
    let L := log n
    10^16 ≤ n → 100000000 ≤ L → 100000 ≤ log L → 6 ≤ j → j < base n →
    ∀ (σ ξ ν : Prob X) (E : Finset (Tuple X (j+1))),
      Cut σ ξ ν E (1/price C L j) → ∃ g, exp (-A*L^2) ≤ ν.w g
lemma ball_support (S : Finset (Equiv.Perm V)) (R : ℕ) : (ballLaw S R).Supported S R := by
  intro g hg
  by_contra hn
  exact hg (by simp [ballLaw,hn])
lemma ball_separated (h : Frame S) (hns : ¬Small S (2*R)) :
    Separated (ballLaw S R) := by
  have hn : NoSmall S R := by
    intro a ha he
    by_contra! ht
    exact hns ⟨a,ha,he,by simpa [Equiv.Perm.support] using ht⟩
  intro a b ha hb he
  have hf := agreements_lt h.symm hn ⟨a,ball_support S R a ha⟩ ⟨b,ball_support S R b hb⟩
    (fun h' => he (congrArg Subtype.val h'))
  change 100*(univ.filter fun x => a x = b x).card < 49*Fintype.card V at hf
  omega
theorem atom_lt {A H : ℝ} (h : Frame S) (ha : A < H)
    (hb : H*log (Fintype.card V) ≤ exponent S R) (g : Equiv.Perm V) :
    (ballLaw S R).w g < exp (-A*log (Fintype.card V)^2) := by
  have hl : 0 < log (Fintype.card V) := by linarith only [h.large]
  have hp : 0 < ((ball S R).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,WordBall.one_mem S R⟩)
  unfold exponent at hb
  have ht := (le_div_iff₀ hl).mp hb
  simp only [ballLaw]
  split
  · rw [← exp_log hp,← exp_neg,exp_lt_exp]
    linarith only [ht,mul_lt_mul_of_pos_right ha (pow_pos hl 2)]
  · exact exp_pos _
theorem combine {A H C : ℝ} (hs : Separation A C) (ha : A < H)
    (h : Frame S) (hb : H*log (Fintype.card V) ≤ exponent S R)
    (hns : ¬Small S (2*R)) (hk : 6 ≤ k) (hk' : k < base (Fintype.card V))
    {σ ξ : Prob V} (hσ : Expands σ k) (hξ : Strong ξ 6) :
    ∀ E : Finset (Tuple V (k+1)), 2*E.card ≤ Fintype.card (Tuple V (k+1)) →
      1/(4*price C (log (Fintype.card V)) k)*E.card ≤
        boundary (blend σ (blend ξ (ballLaw S R))) E := by
  intro E hd
  let ν := ballLaw S R
  by_contra! hf
  have he : 0 < E.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at hf
    exact hf.not_ge (boundary_nonneg _ _)
  have h₁ := blend_boundary σ (blend ξ ν) E
  have h₂ := blend_boundary ξ ν E
  have h₃ := boundary_nonneg σ E
  have h₄ := boundary_nonneg ξ E
  have h₅ := boundary_nonneg ν E
  rw [show ∀ q : ℝ, 1/(4*q) = (1/q)/4 by intro q; ring] at hf
  have hc : Cut σ ξ ν E (1/price C (log (Fintype.card V)) k) :=
    ⟨he,hd,hσ,hξ,ball_separated h hns,by linarith only [h₁,h₂,h₃,h₄,h₅,hf],
      by linarith only [h₁,h₂,h₃,h₄,h₅,hf],by linarith only [h₁,h₂,h₃,h₄,h₅,hf]⟩
  obtain ⟨g,hg⟩ := hs h.degree h.large h.logs hk hk' σ ξ ν E hc
  exact (atom_lt h ha hb g).not_ge hg
theorem amplify {q : ℝ} (hq : 1 ≤ q) (hp : p.Supported S W)
    (hb : ∀ E : Finset (Tuple V k), 2*E.card ≤ Fintype.card (Tuple V k) →
      1/(4*q)*E.card ≤ boundary p E) :
    ∃ u : Prob V, u.Supported S (rounds q * W) ∧ Expands u k := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨hc,hc'⟩ := rounds_rate hq
  obtain ⟨u,hu,he⟩ := iterate_walk p hp _ hc (gap p _ (by positivity) hb) (rounds q)
  exact ⟨u,hu,expands_of_contract u fun f hf => (he f hf).trans
    (mul_le_mul_of_nonneg_right hc' (sum_nonneg fun _ _ => sq_nonneg _))⟩
end
end Hexagon.Start
end
section
namespace Hexagon.Start
open Finset LowDegree WordBall Law Sixteen Five Induct Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Equiv.Perm V)} {W R k : ℕ} {p : Prob V}
variable {A H C : ℝ}
theorem grow (hs : Separation A C) (ha : A < H) (hc : 1 ≤ C)
    (h : Frame S) (hr : 1 ≤ R) (hb : H*log (Fintype.card V) ≤ exponent S R)
    (hns : ¬Small S (2*R)) :
    let n := Fintype.card V
    let L := log n
    let D := base n
    ∀ k, 6 ≤ k → k ≤ D →
      ∃ W : ℕ, R ≤ W ∧ log W ≤ log R+40*L+tariff C D k ∧
        ∃ p : Prob V, p.Supported S W ∧ Expands p k := by
  intro n L D
  let T := R*n^40
  have hn : 1 ≤ n := le_trans (by decide) h.nine_le
  have hL : 0 < L := h.pos
  have hD : L ≤ D := by
    have h₀ : (100/alpha)*L ≤ (D:ℝ) := Nat.le_ceil _
    exact le_trans (le_mul_of_one_le_left hL.le (by norm_num [alpha,eta])) h₀
  obtain ⟨σ,ξ,hσ,hξ,hσ',hξ'⟩ := seed h hr
  have hT : R ≤ T := Nat.le_mul_of_pos_right R (one_le_pow₀ hn)
  have hT' : log T = log R+40*L := by
    unfold T L
    push_cast
    rw [log_mul (by positivity) (by positivity),log_pow]
    norm_num
  suffices ∀ k, 6 ≤ k → k ≤ D →
      ∃ W : ℕ, T ≤ W ∧ log W ≤ log R+40*L+tariff C D k ∧
        ∃ p : Prob V, p.Supported S W ∧ Expands p k by
    intro k hk hd
    obtain ⟨W,hw,hcost,he⟩ := this k hk hd
    exact ⟨W,hT.trans hw,hcost,he⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    exact ⟨T,le_rfl,hT'.le.trans (le_add_of_nonneg_right (tariff_nonneg hc _ _)),σ,hσ,hσ'⟩
  | succ k hk ih =>
    intro hkd
    obtain ⟨W,hw,hcost,p,hp,he⟩ := ih (by omega)
    let q := price C L k
    have hq : 1 ≤ q := price_ge hc hL.le _
    have hξw : ξ.Supported S W := fun g hg => ball_mono hw (hξ g hg)
    have hνw : (ballLaw S R).Supported S W :=
      fun g hg => ball_mono (hT.trans hw) (ball_support S R g hg)
    obtain ⟨u,hu,heu⟩ := amplify hq (blend_support hp (blend_support hξw hνw))
      (combine hs ha h hb hns hk hkd he hξ')
    have ht := rounds_pos hq
    refine ⟨rounds q * W,hw.trans (Nat.le_mul_of_pos_left W ht),?_,u,hu,heu⟩
    have hpw : 1 ≤ W := hr.trans (hT.trans hw)
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    have hstep := tariff_step hc hL.le hD (show 1 ≤ k by omega)
    unfold q
    linarith only [hstep,hcost]
def cost (C : ℝ) : ℝ := 400+(log (64000*C^2)+240)*10^21
lemma cost_ge (hc : 1 ≤ C) : 400 ≤ cost C := by
  have hl : 0 ≤ log (64000*C^2) := log_nonneg (by nlinarith)
  unfold cost
  linarith
theorem initial (hs : Separation A C) (ha : A < H) (hc : 1 ≤ C) :
    Initial H (cost C) := by
  intro V _ _ S n h R hr hb
  let D := base n
  let L := log n
  have hL : 100000000 ≤ L := h.large
  have hl : 0 < L := h.pos
  have hn : 100 ≤ n := le_trans (by decide) h.degree
  by_cases hsm : Small S (2*R)
  · refine ⟨2*R,by omega,?_,Or.inl hsm⟩
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    change log 2 + log R ≤ log R + cost C * L
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),hL,
      mul_le_mul_of_nonneg_right (cost_ge hc) hl.le]
  obtain ⟨hd,hDn,hD3,hD⟩ := start_degree n h.large h.logs
  change 6 ≤ D at hd
  change D ≤ n at hDn
  change (D:ℝ) ≤ 10^21*L at hD
  obtain ⟨W,hw,hw',p,hp,he⟩ := grow hs ha hc h hr hb hsm D hd le_rfl
  obtain ⟨hw₁,hw₂⟩ := end_cost hn hd hDn (hr.trans hw)
  refine ⟨_,hw.trans hw₁,?_,Or.inr (bootstrap_mix h.symm h.large hd hDn
    (end_mix h hp he hD3))⟩
  have hb' : 0 ≤ log (64000*C^2)+240 := add_nonneg (log_nonneg (by nlinarith)) (by norm_num)
  change log W ≤ log R+40*L+tariff C D D at hw'
  change log _ ≤ log W + 302*L at hw₂
  change log _ ≤ log R + cost C*L
  unfold cost
  linarith only [hw₂,hw',hl,tariff_end C D,mul_le_mul_of_nonneg_left hD hb']
end
end Hexagon.Start
end
section
namespace Hexagon.Variance
open Law LowDegree Observe Finset Equiv Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {σ : Prob V}
abbrev Index (V : Type) (r : ℕ) := Tuple V r × (V × V) × (V × V)
def relabel (g : Perm V) : Perm (Index V r) :=
  (onTuple r g).prodCongr ((g.prodCongr g).prodCongr (g.prodCongr g))
omit [Fintype V] [DecidableEq V] in
lemma relabel_mul (g u : Perm V) (x : Index V r) :
    relabel (g*u) x = relabel g (relabel u x) := rfl
lemma support (hn : r+3+1 ≤ Fintype.card V) (y : Index V r) :
    ∃ t : Tuple V (r+3+1), ∀ g u, onTuple _ g t = onTuple _ u t → relabel g y = relabel u y := by
  obtain ⟨X,⟨i,j⟩,x,z⟩ := y
  let A := insert z (fringe X i j x)
  have ha : A.card ≤ r+3+1 := by
    unfold A fringe
    have h := card_insert_le z (insert x (insert i (insert j (univ.map X))))
    have h₁ := card_insert_le x (insert i (insert j (univ.map X)))
    have h₂ := card_insert_le i (insert j (univ.map X))
    have h₃ := card_insert_le j (univ.map X)
    have h₄ : (univ.map X).card = r := by simp
    omega
  obtain ⟨B,hb,hc⟩ := exists_superset_card_eq ha hn
  let e : ↥B ≃ Fin (r+3+1) := Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hc)
  let t : Tuple V (r+3+1) := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨t,fun g u he => ?_⟩
  have hu (v : V) (hv : v ∈ A) : g v = u v := by
    let w : ↥B := ⟨v,hb hv⟩
    have ht : t (e w) = v := by
      change (e.symm (e w)).val = v
      rw [e.symm_apply_apply]
    have h := congrArg (fun p : Tuple V (r+3+1) => p (e w)) he
    change g (t (e w)) = u (t (e w)) at h
    rwa [ht] at h
  refine Prod.ext (Function.Embedding.ext fun l => hu (X l) ?_)
    (Prod.ext (Prod.ext (hu i ?_) (hu j ?_)) (Prod.ext (hu x ?_) (hu z ?_)))
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_map.mpr ⟨l,mem_univ l,rfl⟩))))
  all_goals simp [A,fringe]
lemma symm_invariant (H : Tuple V r → PairOp V) : invariant (symm H) := by
  intro g X i j x z
  exact uniform_change g (fun u => H (onTuple r u X) (u i) (u j) (u x) (u z))
def translate (H : PairOp V) (g : Perm V) : PairOp V :=
  fun i j x z => H (g i) (g j) (g x) (g z)
theorem orbit_pairs (hn : r+3+1 ≤ Fintype.card V) (h : Expands σ (r+3+1))
    (H : Tuple V r → PairOp V) :
    ∑ X, dist (H X) (symm H X) ≤
      800*σ.E (fun g => ∑ X, dist (H X) (translate (H (onTuple _ g X)) g)) := by
  have hh := orbit h relabel relabel_mul (support hn)
    (fun t => H t.1 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2)
  simp only [Fintype.sum_prod_type] at hh
  exact hh
end
end Hexagon.Variance
end
section
namespace Hexagon.Variance
open Finset Equiv Law LowDegree Four.Scale Observe Factor Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {σ : Prob V}
omit [DecidableEq V] in
lemma moved (A B : Kernel V) (g : Perm V) :
    dist (root A) (translate (root B) g) ≤ 2*frob A (pull B g) := by
  let p : Perm (Test V) := Equiv.arrowCongr (Equiv.refl (Fin 3)) g
  have h := after_rename (column A) (column B) (g.prodCongr g) p
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun s t =>
    (column A s t - column B ((g.prodCongr g) s) (p t))^2)] at h
  simp only [Fintype.sum_prod_type] at h
  exact h
theorem variance (hn : r+3+1 ≤ Fintype.card V) (h : Expands σ (r+3+1))
    (G : (Fin r → V) → Kernel V) :
    let H := fun X : Tuple V r => root (G X)
    ∑ X, prefixWeight X * dist (H X) (symm H X) ≤
      1600*∑ X : Tuple V r, prefixWeight X * σ.E (fun g => frob (G X) (pull (G (g ∘ X)) g)) := by
  intro H
  have hu := orbit_pairs hn h H
  have he : σ.E (fun g => ∑ X, dist (H X) (translate (H (onTuple _ g X)) g)) ≤
      σ.E (fun g => 2*∑ X : Tuple V r, frob (G X) (pull (G (g ∘ X)) g)) := by
    refine E_mono σ fun g => ?_
    rw [mul_sum]
    exact sum_le_sum fun X _ => moved _ _ _
  rw [Prob.E_mul] at he
  have hh : (∑ X : Tuple V r, σ.E (fun g => frob (G X) (pull (G (g ∘ X)) g))) =
      σ.E (fun g => ∑ X : Tuple V r, frob (G X) (pull (G (g ∘ X)) g)) := by
    simpa only [one_mul] using mean_E (fun _ : Tuple V r => 1) σ
      (fun X g => frob (G X) (pull (G (g ∘ X)) g))
  simp only [prefixWeight,← mul_sum]
  rw [mul_left_comm (1600:ℝ),hh]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu,he]) (by positivity)
end
end Hexagon.Variance
end
section
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {G : Kernel V} {H : PairOp V} {f : Tuple V r → PairOp V} {a b : ℝ}
lemma entry_sum (hd : ∀ (X : Tuple V r) i j, i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b) (X : Tuple V r) (H : PairOp V) :
    defect H a b ≤ dist H (f X) + fresh X H + fresh X (flip H) +
      2 * invalid X H + 2 * invalid X (model a b) := by
  have ht := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ =>
    sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun z _ =>
      entries_le hd X H i j x z
  simp only [sum_add_distrib,← mul_sum] at ht
  rw [fresh_flip]
  exact ht
lemma defect_aux (hi : invariant f)
    (hd : ∀ (X : Tuple V r) i j, i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b) (X : Tuple V r)
    (hu : 2*(r+3) ≤ Fintype.card V) (h : Represents G H) (hz : ∀ x p, ∑ z, G x p z = 0) :
    let n := (Fintype.card V:ℝ)
    defect H a b ≤ 61*dist H (f X) + 30/n*lines G +
      60*((r:ℝ)+3)/n*kernelMass G + 2*bad X G + 2*invalid X (model a b) := by
  intro n
  have hr : sums H = 0 := right_sums h hz
  have hl : sums (flip H) = lines G := left_sums h
  have h₁ := fresh_le X H (f X) (hi.fringe_right X) hu
  have h₂ := fresh_le X (flip H) (flip (f X)) (hi.fringe_left X) hu
  have h₃ := entry_sum hd X H
  dsimp only at h₁ h₂
  rw [hr,mul_zero,add_zero,h.mass] at h₁
  rw [(flip_back H (f X)).1,(flip_back H (f X)).2,hl,h.mass] at h₂
  rw [invalid_root X h] at h₃
  unfold n
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃]
end
end Hexagon.Variance
end
section
namespace Hexagon.Code
open Finset Function
noncomputable section
abbrev Labels (V : Type) (k : ℕ) := Fin k × Letter → V
variable {V : Type} {k : ℕ}
def read (P : Labels V k) (x : Word k) : Fin k → V := fun i => P (i,x i)
def exchange {I : Type} [DecidableEq I] (i : I) :
    Equiv.Perm ((I → V) × V) where
  toFun p := (update p.1 i p.2,p.1 i)
  invFun p := (update p.1 i p.2,p.1 i)
  left_inv p := by simp
  right_inv p := by simp
variable [Fintype V]
lemma resample {I : Type} [DecidableEq I] [Fintype I] (j : I) (f : (I → V) → ℝ) :
    (Fintype.card V:ℝ)*∑ P, f P = ∑ P, ∑ v, f (update P j v) := by
  have h := Equiv.sum_comp (exchange (V:=V) j) (fun p => f p.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [exchange,Equiv.coe_fn_mk,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  exact h.symm
omit [Fintype V] in
lemma read_fresh (P : Labels V k) {x y : Word k} {i : Fin k}
    (h : x i ≠ y i) (v : V) :
    read (update P (i,y i) v) x = read P x := by
  funext j
  have hn : (j,x j) ≠ (i,y i) := by
    intro he
    obtain ⟨rfl,h'⟩ := Prod.mk.inj he
    exact h h'
  exact update_of_ne hn _ _
omit [Fintype V] in
lemma read_here (P : Labels V k) (y : Word k) (i : Fin k) (v : V) :
    read (update P (i,y i) v) y = update (read P y) i v := by
  funext j
  by_cases h : j = i
  · subst j
    simp [read]
  · have hn : (j,y j) ≠ (i,y i) := fun he => h (Prod.mk.inj he).1
    simp only [read,update_of_ne h,update_of_ne hn]
lemma joint_one (x y : Word k) (i : Fin k) (hi : x i ≠ y i)
    (a b : (Fin k → V) → ℝ) (D : ℝ) (ha : ∀ u, 0 ≤ a u)
    (hb : ∀ u, (∑ v, b (update u i v)) ≤ D) :
    (Fintype.card V:ℝ) * (∑ P : Labels V k, a (read P x)*b (read P y)) ≤
      D * ∑ P : Labels V k, a (read P x) := by
  rw [resample (i,y i),mul_sum]
  refine sum_le_sum fun P _ => ?_
  simp only [read_fresh P hi,read_here,← mul_sum]
  rw [mul_comm D]
  exact mul_le_mul_of_nonneg_left (hb _) (ha _)
theorem joint (x y : Word k) (hxy : k < 2*(diff x y).card)
    (a : (Fin k → V) → ℝ) (b : Fin k → (Fin k → V) → ℝ) (D : ℝ)
    (hd : 0 ≤ D) (ha : ∀ u, 0 ≤ a u)
    (hb : ∀ i u, (∑ v, b i (update u i v)) ≤ D)
    (hgood : ∀ u, k*a u ≤ 4*∑ i ∈ diff x y, b i u) :
    (Fintype.card V:ℝ) * (∑ P : Labels V k, a (read P x)*a (read P y)) ≤
      4*D * ∑ P : Labels V k, a (read P x) := by
  have hk : 0 < (k:ℝ) := by
    have hm := card_le_univ (diff x y)
    rw [Fintype.card_fin] at hm
    exact Nat.cast_pos.mpr (by omega)
  let U := diff x y
  let B := ∑ P : Labels V k, a (read P x)
  have hB : 0 ≤ B := sum_nonneg fun _ _ => ha _
  have hu : (U.card:ℝ) ≤ k := by exact_mod_cast (card_le_univ U).trans_eq (Fintype.card_fin k)
  have h₁ := sum_le_sum (s:=U) fun i hi => joint_one x y i (mem_filter.mp hi).2
    a (b i) D ha (hb i)
  rw [← mul_sum,sum_comm,sum_const,nsmul_eq_mul] at h₁
  have h₂ : (k:ℝ)*(∑ P, a (read P x)*a (read P y)) ≤
      4*(∑ P, ∑ i ∈ U, a (read P x)*b i (read P y)) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun P _ => ?_
    rw [← mul_sum,mul_left_comm (k:ℝ),mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (hgood (read P y)) (ha (read P x))
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))
  have h₄ := mul_le_mul_of_nonneg_right hu (mul_nonneg hd hB)
  apply (mul_le_mul_iff_right₀ hk).mp
  unfold B at h₄
  linarith only [h₁,h₃,h₄]
end
end Hexagon.Code
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Code
open Finset
noncomputable section
variable {V : Type} {k : ℕ}
abbrev Pool (V : Type) (k : ℕ) := Fin k × Letter → V
def select (P : Pool V k) (x : Word k) (i : Fin k) := P (i,x i)
def insertList (P : Pool V k) (x : Word k) (u : Fin k → V) : Pool V k :=
  fun j => if x j.1 = j.2 then u j.1 else P j
lemma insert_self (P : Pool V k) (x : Word k) (u : Fin k → V) :
    insertList (insertList P x u) x (select P x) = P := by
  funext j
  rcases j with ⟨i,a⟩
  by_cases h : x i = a
  · subst a
    simp [insertList,select]
  · simp [insertList,h]
lemma insert_read (P : Pool V k) (x : Word k) (u : Fin k → V) :
    select (insertList P x u) x = u := by
  funext j
  simp [select,insertList]
def swapList (x : Word k) : Equiv.Perm (Pool V k × (Fin k → V)) where
  toFun p := (insertList p.1 x p.2,select p.1 x)
  invFun p := (insertList p.1 x p.2,select p.1 x)
  left_inv p := by simp only [insert_self,insert_read]
  right_inv p := by simp only [insert_self,insert_read]
variable [Fintype V]
theorem uniform (x : Word k) (f : (Fin k → V) → ℝ) :
    (Fintype.card V:ℝ)^k * (∑ P : Pool V k, f (select P x)) =
      (Fintype.card (Pool V k):ℝ) * ∑ u, f u := by
  have h := Equiv.sum_comp (swapList (V:=V) x) (fun p => f p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [swapList,Equiv.coe_fn_mk,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  simpa only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using h
lemma cons_sum (f : (Fin (k+1) → V) → ℝ) :
    ∑ z, f z = ∑ x, ∑ u : Fin k → V, f (Fin.cons x u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => V)) f,Fintype.sum_prod_type]
  rfl
lemma pair_sum (f : (Fin (k+2) → V) → ℝ) :
    ∑ z, f z = ∑ u : Fin k → V, ∑ z, ∑ x, f (Fin.cons z (Fin.cons x u)) := by
  rw [cons_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [cons_sum,sum_comm]
end
end Hexagon.Code
end
section
namespace Hexagon.Start
open Real Induct LowDegree WordBall
noncomputable section
def constant : ℝ := ((10:ℝ)^200)^10
def tolerance (m : ℝ) : ℝ := 1/(10^200*m^4)
lemma tolerance_eq (L : ℝ) (k : ℕ) :
    1/price constant L k = (tolerance (scale L k))^10 := by
  unfold tolerance price constant
  rw [div_pow,one_pow,mul_pow,← pow_mul (scale L k)]
lemma tolerance_pos {m : ℝ} (hm : 1 ≤ m) : 0 < tolerance m := by
  have hp : 0 < m := by linarith
  unfold tolerance
  positivity
lemma tolerance_upper {m : ℝ} (hm : 1 ≤ m) :
    tolerance m * m^4 = 1/10^200 := by
  have hp : 0 < m := by linarith
  unfold tolerance
  field_simp
lemma tiny {m : ℝ} (hm : 1 ≤ m) : tolerance m ≤ 1/10^200 := by
  rw [← tolerance_upper hm]
  exact le_mul_of_one_le_right (tolerance_pos hm).le (one_le_pow₀ hm)
lemma tuple_mass {n k : ℕ} {a : ℝ} (hn : 0 < n) (hk : k ≤ n)
    (h : (k:ℝ)^2 ≤ a*n) :
    (1-a)*(n:ℝ)^k ≤ n.descFactorial k := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have h₀ : (k:ℝ)/n ≤ 1 := (div_le_one hp).mpr (Nat.cast_le.mpr hk)
  have h₁ := one_add_mul_le_pow (by linarith only [h₀] : -2 ≤ -((k:ℝ)/n)) k
  have h₂ : 1-a ≤ (1-(k:ℝ)/n)^k := by
    simp only [sub_eq_add_neg]
    have he : (k:ℝ)*((k:ℝ)/n) ≤ a := by
      rw [← mul_div_assoc,div_le_iff₀ hp]
      linarith only [h]
    linarith only [h₁,he]
  calc
    _ ≤ (1-(k:ℝ)/n)^k * n^k := by gcongr
    _ = (((n-k:ℕ):ℝ))^k := by
      rw [← mul_pow,Nat.cast_sub hk,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]
    _ ≤ _ := by
      exact_mod_cast (Nat.pow_le_pow_left (by omega : n-k ≤ n+1-k) k).trans
        (Nat.pow_sub_le_descFactorial n k)
lemma allowance {n k : ℕ} (hn : 10^16 ≤ n) (hl : 100000000 ≤ log n)
    (hll : 100000 ≤ log (log n)) (hk : 6 ≤ k) (hk' : k < base n) :
    let m := scale (log n) k
    1 ≤ m ∧ k ≤ n ∧ (k:ℝ)^2 ≤ tolerance m*n ∧ (k:ℝ) ≤ 10^21*log n := by
  intro m
  let L := log n
  have hL : 100000000 ≤ L := hl
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL' : 0 < L := by linarith
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hb : 1 ≤ m := le_add_of_nonneg_right (div_nonneg hL'.le (Nat.cast_nonneg k))
  have hbig : (10:ℝ)^200*2^4 ≤ L := calc
    _ ≤ (1000:ℝ)^100 := by norm_num
    _ ≤ exp 1000 ^ 100 := pow_le_pow_left₀ (by norm_num)
      (le_trans (by norm_num) (add_one_le_exp 1000)) _
    _ = exp 100000 := by rw [← exp_nat_mul]; norm_num
    _ ≤ L := (le_log_iff_exp_le hL').mp hll
  have hu : L^11 ≤ (n:ℝ) := by
    have he := log_le_sub_one_of_pos (show 0 < L/12 by positivity)
    rw [log_div hL'.ne' (by norm_num)] at he
    apply (log_le_log_iff (by positivity) hp).mp
    rw [log_pow,Nat.cast_ofNat]
    change 11*log L ≤ L
    linarith only [he,hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 12)]
  have hm : m ≤ 2*L := by
    change 1 + L/k ≤ 2*L
    linarith only [div_le_self hL'.le hk₁,hL]
  obtain ⟨_,h₁,h₂,h₃⟩ := Sixteen.start_degree n hl hll
  have hh : (k:ℝ) ≤ L^3 := (Nat.cast_le.mpr hk'.le).trans h₂
  have h₀ : 0 < m := zero_lt_one.trans_le hb
  refine ⟨hb,hk'.le.trans h₁,?_,(Nat.cast_le.mpr hk'.le).trans h₃⟩
  unfold tolerance
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (L^3)^2*(10^200*(2*L)^4) := by gcongr
    _ = (10^200*2^4)*L^10 := by ring
    _ ≤ L*L^10 := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = L^11 := by ring
    _ ≤ _ := hu
end
end Hexagon.Start
end
section
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section
open Four
variable {V : Type} [Fintype V] [DecidableEq V] {k j : ℕ} {σ : Prob V}
variable {I : Type} [Fintype I] [Nonempty I] {r : ℕ}
def exceptional {Y : Type} [DecidableEq Y] (B : I → Finset Y) (y : Y) : Finset I :=
  univ.filter fun i => y ∈ B i
def frequent {Y : Type} [DecidableEq Y] (E : Finset Y) (B : I → Finset Y) : Finset Y :=
  E.filter fun y => Fintype.card I < 10*(exceptional B y).card
lemma frequent_le {Y : Type} [DecidableEq Y] [Fintype Y] (E : Finset Y) (B : I → Finset Y)
    {b : ℝ} (hb : ∀ i, ((B i).card:ℝ) ≤ b) :
    ((frequent E B).card:ℝ) ≤ 10*b := by
  have hI : 0 < (Fintype.card I:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h₁ (y : Y) : (exceptional B y).card = ∑ i, if y ∈ B i then 1 else 0 := by
    simp [exceptional]
  have h₂ (y : Y) : ((exceptional B y).card:ℝ) = ∑ i, bit (B i) y := by
    rw [h₁]
    simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,bit]
  apply (mul_le_mul_iff_right₀ hI).mp
  calc
    _ = ∑ _y ∈ frequent E B, (Fintype.card I:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ y ∈ frequent E B, (10:ℝ)*(exceptional B y).card := by
      refine sum_le_sum fun y hy => ?_
      exact_mod_cast (mem_filter.mp hy).2.le
    _ ≤ ∑ y, (10:ℝ)*(exceptional B y).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = 10*∑ i, ((B i).card:ℝ) := by
      simp only [← mul_sum,h₂]
      rw [sum_comm]
      simp only [bit_sum]
    _ ≤ 10*∑ _i : I, b := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hb i) (by norm_num)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring
def cleaned (E : Finset (Tuple V r)) (a : ℝ) (s t : Fin k ↪ Fin r)
    (f : I → Fin k ↪ Fin r) : Finset (Tuple V r) :=
  E \ (discard E a s ∪ discard E a t ∪ frequent E (fun i => discard E a (f i)))
lemma cleaned_loss (E : Finset (Tuple V r)) (a : ℝ) (s t : Fin k ↪ Fin r)
    (f : I → Fin k ↪ Fin r) {b : ℝ}
    (hb : ∀ i : Fin k ↪ Fin r, ((discard E a i).card:ℝ) ≤ b) :
    (E.card:ℝ)-(cleaned E a s t f).card ≤ 12*b := by
  let T := frequent E (fun i => discard E a (f i))
  let B := discard E a s ∪ discard E a t ∪ T
  have hT : (T.card:ℝ) ≤ 10*b := frequent_le E _ fun i => hb _
  have h₁ : (E.card:ℝ) ≤ (cleaned E a s t f).card+B.card := by
    exact_mod_cast (card_le_card (show E ⊆ cleaned E a s t f ∪ B by
      intro x hx
      exact (em (x ∈ B)).elim (fun h => mem_union_right _ h)
        fun h => mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))).trans (card_union_le _ _)
  have h₂ : (B.card:ℝ) ≤ (discard E a s).card + ((discard E a t).card:ℝ) + T.card := by
    exact_mod_cast (card_union_le _ T).trans (Nat.add_le_add_right (card_union_le _ _) _)
  linarith only [hb s,hb t,hT,h₁,h₂]
omit [Nonempty I] in
lemma cleaned_structure (E : Finset (Tuple V r)) (a : ℝ) (s t : Fin k ↪ Fin r)
    (f : I → Fin k ↪ Fin r) {z : Tuple V r} (hz : z ∈ cleaned E a s t f) :
    z ∈ E ∧ z ∉ discard E a s ∧ z ∉ discard E a t ∧
      10*(exceptional (fun i => discard E a (f i)) z).card ≤ Fintype.card I := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hz
  simp only [mem_union,not_or] at h'
  exact ⟨h,h'.1.1,h'.1.2,le_of_not_gt fun hf => h'.2 (mem_filter.mpr ⟨h,hf⟩)⟩
lemma degree_cap {E F : Finset (Tuple V r)} {a : ℝ} (ha : 0 ≤ a)
    {i : Fin k ↪ Fin r} (hs : F ⊆ E) (h : ∀ z ∈ F, z ∉ discard E a i)
    (x : Tuple V k) : completions F i x ≤ (1+a)*meanDegree E k := by
  by_cases hx : (F.filter fun z => i.trans z = x).Nonempty
  · obtain ⟨z,hz⟩ := hx
    obtain ⟨hf,rfl⟩ := mem_filter.mp hz
    refine (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans ?_
    unfold meanDegree
    rw [← mul_div_assoc]
    exact le_of_not_gt fun he => h z hf (mem_filter.mpr ⟨hs hf,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  · rw [completions,not_nonempty_iff_eq_empty.mp hx,card_empty,Nat.cast_zero]
    unfold meanDegree
    positivity
end
end Hexagon.Start
end
end BabaiDiameter
end
section
namespace BabaiDiameter
namespace Br
open Finset Real Equiv WordBall Law LowDegree Hexagon.Induct Sixteen
open scoped Pointwise
theorem ball_eq {V : Type*} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (W : ℕ) :
    ball S W = (insert 1 S) ^ W := by
  ext g
  rw [mem_ball]
  constructor
  · rintro ⟨l, hl, hW, rfl⟩
    refine Finset.pow_subset_pow_right (Finset.mem_insert_self 1 S) hW ?_
    clear hW
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.prod_cons, List.length_cons, pow_succ']
      exact Finset.mul_mem_mul (Finset.mem_insert_of_mem (hl a (by simp)))
        (ih fun b hb => hl b (by simp [hb]))
  · intro h
    induction W generalizing g with
    | zero => exact ⟨[], by simp, by simp, by simpa [eq_comm] using h⟩
    | succ W ih =>
      rw [pow_succ', Finset.mem_mul] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      obtain ⟨l, h1, h2, rfl⟩ := ih b hb
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨l, h1, by omega, by simp⟩
      · exact ⟨a :: l, by simpa [ha] using h1, by simpa using h2, by simp⟩
theorem tuple_iff {V : Type*} [Fintype V] {D : ℕ} (g : Perm V) (x y : Fin D ↪ V) :
    onTuple D g x = y ↔ ∀ i, g (x i) = y i :=
  ⟨fun h i => by rw [← h]; rfl, fun h => by ext i; exact h i⟩
theorem sum_iff {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ} (w : Perm V → ℝ)
    (x y : Fin D ↪ V) : (∑ g, if onTuple D g x = y then w g else 0) =
      ∑ g, if ∀ i, g (x i) = y i then w g else 0 :=
  Finset.sum_congr rfl fun g _ => by simp only [tuple_iff]
theorem accurate_iff {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ} (w : Perm V → ℝ) :
    Accuracy.Accurate D w ↔ ∀ x : Fin D ↪ V, ∑ y : Fin D ↪ V,
      |(∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1 / Fintype.card (Fin D ↪ V)| ≤
        2 * exp (-10 * D) := by
  unfold Accuracy.Accurate
  refine forall_congr' fun x => ?_
  simp only [sum_iff, one_div]
  rw [div_le_iff₀ two_pos, mul_comm (exp _)]
theorem ready_iff {V : Type*} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (W D : ℕ) :
    Sixteen.Ready S W D ↔ ∃ w : Perm V → ℝ,
      (∀ g, 0 ≤ w g ∧ w g⁻¹ = w g ∧ (w g ≠ 0 → g ∈ (insert 1 S) ^ W)) ∧ ∑ g, w g = 1 ∧
      ∀ x : Fin D ↪ V, ∑ y : Fin D ↪ V,
        |(∑ g, if ∀ i, g (x i) = y i then w g else 0) - 1 / Fintype.card (Fin D ↪ V)| ≤
          2 * exp (-10 * D) := by
  constructor
  · rintro ⟨p, h1, h2, h3⟩
    exact ⟨p.w, fun g => ⟨p.nonneg g, h2 g, fun h => ball_eq S W ▸ h1 g h⟩, p.total,
      (accurate_iff _).mp h3⟩
  · rintro ⟨w, h1, h2, h3⟩
    exact ⟨⟨w, fun g => (h1 g).1, h2⟩, fun g h => ball_eq S W ▸ (h1 g).2.2 h,
      fun g => (h1 g).2.1, (accurate_iff _).mpr h3⟩
theorem small_iff {V : Type} [Fintype V] [DecidableEq V] (S : Finset (Perm V)) (W : ℕ) :
    Hexagon.Small S W ↔
      ∃ g ∈ (insert 1 S) ^ W, g ≠ 1 ∧ 100 * #g.support ≤ 51 * Fintype.card V := by
  rw [← ball_eq]; rfl
theorem exponent_iff {V : Type*} [Fintype V] [DecidableEq V] {S : Finset (Perm V)} {W : ℕ} {a : ℝ}
    (h : 0 < log (Fintype.card V)) :
    a ≤ exponent S W ↔ a * log (Fintype.card V) ≤ log #((insert 1 S) ^ W) := by
  rw [← ball_eq, exponent, le_div_iff₀ h]
theorem base_eq (n : ℕ) : base n = ⌈10 ^ 19 * log n⌉₊ := by
  unfold base
  congr 2
  norm_num [alpha, eta]
theorem le_of_log {n R W C : ℕ} {B : ℝ} (hn : 1 ≤ n) (hR : 1 ≤ R) (hW : 1 ≤ W) (hB : B ≤ C)
    (h : log W ≤ log R + B * log n) : W ≤ R * n ^ C := by
  have hl : 0 ≤ log (n : ℝ) := log_natCast_nonneg n
  have h1 : log (W : ℝ) ≤ log ((R * n ^ C : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow]
    linarith [mul_le_mul_of_nonneg_right hB hl]
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp h1
end Br
end BabaiDiameter
end
section
namespace BabaiDiameter
section
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {G : Kernel V} {H : PairOp V} {f : Tuple V r → PairOp V} {a b : ℝ}
theorem per_prefix (hi : invariant f)
    (hd : ∀ (X : Tuple V r) i j, i ≠ j ∧ i ∉ Set.range X ∧ j ∉ Set.range X →
      f X i j i j = a ∧ f X i j j i = b) (X : Tuple V r)
    (hn : 100 ≤ Fintype.card V) (hu : (r:ℝ)+3 ≤ Fintype.card V/10^60)
    (h : Represents G H) (hz : ∀ x p, ∑ z, G x p z = 0) :
    defect H a b ≤ 200*dist H (f X) + 100/(Fintype.card V:ℝ)*lines G +
       kernelMass G/10^55 + 4*bad X G := by
  have hn' : (100:ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hru : 2*(r+3) ≤ Fintype.card V := by
    exact_mod_cast (show 2*((r:ℝ)+3) ≤ Fintype.card V by linarith only [hu,hn'])
  have hx := defect_aux hi hd X hru h hz
  have hy := Sparse.bad_model X a b
  have hm := (mass_compare G H a b h).2
  rw [model_mass] at hm
  refine Sparse.absorb hn' (Nat.cast_nonneg _) hu ?_ ?_ ?_ ?_ hm ?_
  · unfold kernelMass
    positivity
  · unfold dist
    positivity
  · unfold bad
    refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
    split <;> positivity
  · unfold lines
    positivity
  · rw [← invalid_eq] at hy
    linarith only [hx,hy]
end
end Hexagon.Variance
end
section
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section
open Start Real
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}
variable {ξ ν : Prob V}
def err (i : ℕ) (a t : ℝ) := 1000*i*a^9*t
def loss (n : ℝ) (i : ℕ) (a t : ℝ) := 20*a*i*t + 22*t^2/n
lemma err_small {m : ℝ} {i : ℕ} (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m)
    (ht : 0 ≤ t) : err i (tolerance m) t ≤ 5*tolerance m*t := by
  let b := tolerance m
  have h : 0 < b := tolerance_pos hm
  have h' : b ≤ 1 := (tiny hm).trans (by norm_num)
  have he : b*m ≤ 1/10^200 := by
    rw [← tolerance_upper hm]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hm (by decide : 1 ≤ 4)) h.le
  have h₁ : (i:ℝ)*b ≤ 1/1000 := by
    linarith only [he,mul_le_mul_of_nonneg_right hi h.le]
  unfold err
  apply mul_le_mul_of_nonneg_right _ ht
  have hu : b^8 ≤ b := pow_le_of_le_one h.le h' (by decide)
  have hv := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) i)
  change 1000*i*b^9 ≤ 5*b
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_right (hv.trans h₁) h.le,h]
lemma loss_step {i : ℕ} {n y z e : ℝ} (hn : 0 < n) (hd : 2 ≤ d)
    (hy : t-loss n i a t ≤ y) (he : e ≤ 5*a*t)
    (hz : y*d-bill n d t a ≤ z+2*d*e) :
    t*d-loss n (i+1) a (t*d) ≤ z := by
  have hd₀ : 0 ≤ d := by linarith
  have h₀ : 0 ≤ t^2/n := by positivity
  have hx : 2*d*(t^2/n) ≤ d^2*(t^2/n) := mul_le_mul_of_nonneg_right (by nlinarith) h₀
  unfold loss at hy ⊢
  unfold bill at hz
  simp only [div_eq_mul_inv] at hx hy hz ⊢
  push_cast
  linarith only [hz,mul_le_mul_of_nonneg_right hy hd₀,
    mul_le_mul_of_nonneg_left he hd₀,hx]
lemma err_step {i : ℕ} {n y z e : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hy : y ≤ err i a t) (he : e ≤ 1000*a^9*n*d)
    (hz : z ≤ t/n*e+d*y) : z ≤ err (i+1) a (t*d) := by
  have h₁ := mul_le_mul_of_nonneg_left he (div_nonneg ht hn.le)
  rw [show t/n*(1000*a^9*n*d) = 1000*a^9*t*d by field_simp] at h₁
  unfold err at hy ⊢
  push_cast
  linarith only [hz,h₁,mul_le_mul_of_nonneg_left hy hd]
structure Built (S : Scheme V) (ξ ν : Prob V) (ℓ i : ℕ) (a t : ℝ) : Prop where
  labels : Fintype.card S.K = 1+i*(ℓ*16)
  size : ∀ j, ((S.U j).card:ℝ) ≤ t
  point : ∀ x, S.marginal x ≤ t/(Fintype.card V:ℝ)
  low : S.transport ξ ≤ err i a t
  high : S.transport ν ≤ err i a t
  mean : t-loss (Fintype.card V) i a t ≤ amount S
lemma start (ℓ : ℕ) (hn : 0 < Fintype.card V) : Built (Scheme.first hn) ξ ν ℓ 0 a 1 := by
  have am : amount (Scheme.first hn) = 1 := by
    have h (i : (Scheme.first hn).I) : (((Scheme.first hn).U i).card:ℝ) = 1 := by
      exact (congrArg (Nat.cast : ℕ → ℝ) (Finset.card_singleton (α:=V) i)).trans Nat.cast_one
    simp only [amount,h,mul_one,Scheme.total]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change Fintype.card Unit = _
    simp
  · intro j
    exact ((congrArg (Nat.cast : ℕ → ℝ) (Finset.card_singleton (α:=V) j)).trans Nat.cast_one).le
  · intro x
    rw [Scheme.first_marginal,one_div]
  · simp [Scheme.first_transport,err]
  · simp [Scheme.first_transport,err]
  · rw [am]
    simp [loss]
    positivity
end
end Hexagon.Block
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five
noncomputable section
open Four
variable {V : Type} [Fintype V] [DecidableEq V] {k j : ℕ} {σ : Prob V}
def lists (E : Finset (Tuple V k)) : Finset (Fin k → V) :=
  E.image (fun z : Tuple V k => (z : Fin k → V))
omit [Fintype V] in
lemma lists_card (E : Finset (Tuple V k)) : (lists E).card = E.card :=
  card_image_of_injective E (f:=fun z : Tuple V k => (z : Fin k → V)) (fun _ _ h => Function.Embedding.ext (congrFun h))
omit [Fintype V] in
lemma lists_mem {E : Finset (Tuple V k)} {z : Tuple V k} :
    (z : Fin k → V) ∈ lists E ↔ z ∈ E := by
  constructor
  · intro h
    obtain ⟨u,hu,he⟩ := mem_image.mp h
    exact (show u = z from Function.Embedding.ext (congrFun he)) ▸ hu
  · exact fun h => mem_image_of_mem _ h
omit [Fintype V] in
lemma bit_lists (E : Finset (Tuple V k)) (z : Tuple V k) :
    bit (lists E) z = bit E z := by simp only [bit,lists_mem]
lemma sum_lists (E : Finset (Tuple V k)) : ∑ z, bit (lists E) z = E.card := by
  rw [bit_sum,lists_card]
theorem change_lists (E : Finset (Tuple V k)) (g : Equiv.Perm V) :
    ∑ z, |bit (lists E) z - bit (lists E) (g ∘ z)| = changeSum E g := by
  let e : Tuple V k ↪ (Fin k → V) := ⟨fun z => z,fun _ _ h =>
    Function.Embedding.ext (congrFun h)⟩
  let f (z : Fin k → V) := |bit (lists E) z - bit (lists E) (g ∘ z)|
  have hh : ∑ z, f z = ∑ z ∈ univ.map e, f z := by
    symm
    refine sum_subset (subset_univ _) fun z _ hz => ?_
    have h : ¬ Function.Injective z := fun h => hz (mem_map.mpr ⟨⟨z,h⟩,mem_univ _,rfl⟩)
    have h₁ : z ∉ lists E := by
      intro h'
      obtain ⟨x,_,rfl⟩ := mem_image.mp h'
      exact h x.injective
    have h₂ : (g ∘ z) ∉ lists E := by
      intro h'
      obtain ⟨x,_,he⟩ := mem_image.mp h'
      exact h fun i j hij => x.injective (by rw [congrFun he,congrFun he]; exact congrArg g hij)
    simp [f,bit,h₁,h₂]
  rw [sum_map] at hh
  refine hh.trans (sum_congr rfl fun z _ => ?_)
  change |bit (lists E) z - bit (lists E) (onTuple k g z)| = _
  rw [bit_lists,bit_lists]
def line (i : Fin (k+1)) : Fin k ↪ Fin (k+1) := i.succAboveEmb
lemma replace_le (F : Finset (Tuple V (k+1))) (i : Fin (k+1)) (D : ℝ) (hd : 0 ≤ D)
    (h : ∀ x, completions F (line i) x ≤ D) (w : Fin (k+1) → V) :
    ∑ v : V, bit (lists F) (Function.update w i v) ≤ D := by
  let T := univ.filter fun v => Function.update w i v ∈ lists F
  have he : (∑ v, bit (lists F) (Function.update w i v)) = (T.card:ℝ) := by
    simp [T,bit]
  rw [he]
  by_cases ht : T.Nonempty
  · obtain ⟨u,hu⟩ := ht
    obtain ⟨x,_,hx⟩ := mem_image.mp (mem_filter.mp hu).2
    let B := F.filter (fun y => (line i).trans y = (line i).trans x)
    have hh : T ⊆ B.image (fun z => z i) := by
      intro v hv
      obtain ⟨y,hy,hy'⟩ := mem_image.mp (mem_filter.mp hv).2
      refine mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,?_⟩,?_⟩
      · apply Function.Embedding.ext
        intro j
        change y (i.succAbove j) = x (i.succAbove j)
        rw [congrFun hy',congrFun hx]
        simp only [Function.update_of_ne (i.succAbove_ne j)]
      · rw [congrFun hy',Function.update_self]
    exact le_trans (Nat.cast_le.mpr ((card_le_card hh).trans card_image_le)) (h ((line i).trans x))
  · simpa [not_nonempty_iff_eq_empty.mp ht] using hd
def marked (E F : Finset (Tuple V (k+1))) (a : ℝ) (i : Fin (k+1)) :=
  F \ discard E a (line i)
theorem marked_cap {E F : Finset (Tuple V (k+1))} (h : F ⊆ E) {a : ℝ} (ha : 0 ≤ a)
    (i : Fin (k+1)) (w : Fin (k+1) → V) :
    ∑ v, bit (lists (marked E F a i)) (Function.update w i v) ≤ (1+a)*meanDegree E k := by
  refine replace_le _ _ _ (by unfold meanDegree; positivity) ?_ _
  exact degree_cap ha (sdiff_subset.trans h) fun _ hz => (mem_sdiff.mp hz).2
end
end Hexagon.Start
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section
open Start Real
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}
variable {ξ ν : Prob V} {i ℓ : ℕ} {m D : ℝ}
theorem Built.step [Nonempty V] {S : Scheme V}
    (b : Built S ξ ν ℓ i (tolerance m) t)
    (h : Quality A (tolerance m) d ξ ν) (hj : Fintype.card J = ℓ*16)
    (hn : 100 ≤ Fintype.card V) (hξ : Close ξ 6 ((Fintype.card V:ℝ)^(-50:ℝ)))
    (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m) (ht : 1 ≤ t) (hd : 2 ≤ d) :
    Built (advance S A) ξ ν ℓ (i+1) (tolerance m) (t*d) := by
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ht' : 0 ≤ t := by linarith
  have hd' : 0 ≤ d := by linarith
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · change Fintype.card (S.K ⊕ J) = _
    rw [Fintype.card_sum,b.labels,hj]
    ring
  · intro j
    change ((nb (S.U j.1) (A j.2)).card:ℝ) ≤ _
    exact (nb_size _ (h.row j.2)).trans (mul_le_mul_of_nonneg_right (b.size j.1) hd')
  · intro x
    exact (Block.point S (by positivity : 0 ≤ t/(Fintype.card V:ℝ)) b.point h.col x).trans_eq (by ring)
  · exact err_step hp hd' ht' b.low h.low (transfer S b.point h.row ξ)
  · exact err_step hp hd' ht' b.high h.high (transfer S b.point h.row ν)
  · exact loss_step hp hd b.mean (b.low.trans (err_small hm hi ht'))
      (gain h hn (by linarith) ht (tolerance_pos hm).le hξ S b.size)
theorem run (hn : 10^16 ≤ Fintype.card V) (hl : 1 ≤ ℓ) (hd : 1 ≤ D)
    (hξ : Strong ξ 6) (he : m = scale (log (Fintype.card V)) (ℓ+1))
    (hA : ∀ q : ℕ, 2 ≤ q → q ≤ 2^ℓ →
      ∃ A : (J → V) → Finset (V × V), Quality A (tolerance m) (q*D) ξ ν)
    (hj : Fintype.card J = ℓ*16) :
    ∃ (S : Scheme V) (i : ℕ) (t : ℝ), (i:ℝ) ≤ 5*m ∧ 1 ≤ t ∧
      t ≤ (Fintype.card V:ℝ)/10^9 ∧ (Fintype.card V:ℝ)/10^10 ≤ t*D ∧
      Built S ξ ν ℓ i (tolerance m) t := by
  have h₀ : 0 < Fintype.card V := by omega
  have hp : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card V from h₀)
  have : Nonempty V := Fintype.card_pos_iff.mp h₀
  have hh : Close ξ 6 ((Fintype.card V:ℝ)^(-50:ℝ)) := fun x y =>
    (hξ 6 le_rfl x y).trans (rpow_le_rpow_of_exponent_le hp (by norm_num))
  have hm : 1 ≤ m := by
    rw [he]
    exact le_add_of_nonneg_right (div_nonneg (log_nonneg hp) (Nat.cast_nonneg _))
  let P (j : ℕ) (r : ℝ) := ∃ S : Scheme V, Built S ξ ν ℓ j (tolerance m) r
  have hP : P 0 1 := ⟨_,start ℓ h₀⟩
  have hs (i : ℕ) (t : ℝ) (hi : (i:ℝ)+1 ≤ 5*scale (log (Fintype.card V)) (ℓ+1))
      (ht : 1 ≤ t) (h : P i t) (q : ℕ) (hq : 2 ≤ q) (hq' : q ≤ 2^ℓ)
      (_ : t*(q*D) ≤ (Fintype.card V:ℝ)/10^9) : P (i+1) (t*(q*D)) := by
    obtain ⟨S,b⟩ := h
    obtain ⟨A,ha⟩ := hA q hq hq'
    have hq₀ : 2 ≤ (q:ℝ) := by exact_mod_cast hq
    rw [← he] at hi
    exact ⟨_,b.step ha hj (by omega) hh hm (by linarith only [hi]) ht
      (hq₀.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hd))⟩
  obtain ⟨i,t,hi,ht,hu,hd',S,hS⟩ := schedule hn hl hd P hP hs
  rw [← he] at hi
  exact ⟨S,i,t,hi,ht,hu,hd',hS⟩
end
end Hexagon.Block
end
section
namespace Hexagon.Block
open Finset Law Equiv LowDegree Five Four Four.Grow
noncomputable section
open Start Real
variable {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J] {A : (J → V) → Finset (V × V)} {d a t : ℝ} {p : Prob V}
structure Target (S : Scheme V) (ξ ν : Prob V) (t θ : ℝ) : Prop where
  labels : (Fintype.card S.K:ℝ) ≤ 10^25*log (Fintype.card V)
  size : ∀ j, ((S.U j).card:ℝ) ≤ t
  mean : t-amount S ≤ t/10^6
  low : S.transport ξ ≤ t/10^1500
  high : S.transport ν ≤ t/10^1500
  h₁ : 1 ≤ t
  h₂ : t ≤ (Fintype.card V:ℝ)/10^9
  θ₀ : 0 < θ
  θ₁ : θ ≤ 1/2
  scale : 1/10^12 ≤ t*θ
variable {m L : ℝ} {ℓ i : ℕ}
lemma times_small (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m) :
    tolerance m*i ≤ 5/10^200 := by
  have h₀ : tolerance m*m ≤ 1/10^200 := by
    rw [← tolerance_upper hm]
    exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ hm (by decide : 1 ≤ 4))
      (tolerance_pos hm).le
  linarith only [h₀,mul_le_mul_of_nonneg_left hi (tolerance_pos hm).le]
lemma transport_price (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m) (ht : 1 ≤ t) :
    err i (tolerance m) t ≤ t/10^1500 := by
  have h₁ := times_small hm hi
  have hp := tolerance_pos hm
  have h₂ : tolerance m^8 ≤ (1/10^200:ℝ)^8 := pow_le_pow_left₀ hp.le (tiny hm) _
  have h₃ : 1000*(tolerance m*i)*tolerance m^8 ≤ (1:ℝ)/10^1500 := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 1000))
      h₂ (by positivity) (by norm_num)).trans ?_
    rw [show (10:ℝ)^1500 = (10^250)^6 from pow_mul 10 250 6]
    norm_num
  unfold err
  calc
    _ = (1000*(tolerance m*i)*tolerance m^8)*t := by ring
    _ ≤ ((1:ℝ)/10^1500)*t := mul_le_mul_of_nonneg_right h₃ (by linarith)
    _ = _ := by rw [div_mul_eq_mul_div,one_mul]
lemma mean_price {n : ℝ} (hn : 0 < n) (hm : 1 ≤ m) (hi : (i:ℝ) ≤ 5*m)
    (ht : 1 ≤ t) (hu : t ≤ n/10^9) :
    loss n i (tolerance m) t ≤ t/10^6 := by
  have h₀ : 0 ≤ t := by linarith
  have h₁ : t^2/n ≤ t/10^9 := by
    rw [div_le_iff₀ hn]
    linarith only [mul_le_mul_of_nonneg_right hu h₀]
  unfold loss
  rw [mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_right (times_small hm hi) h₀,h₁,h₀]
lemma labels_price (_hl : 1 ≤ L) (hk : (ℓ:ℝ)+1 ≤ 10^21*L)
    (hi : (i:ℝ) ≤ 5*scale L (ℓ+1)) :
    1+(i:ℝ)*(ℓ*16) ≤ 10^25*L := by
  unfold scale at hi
  push_cast at hi
  have h₀ := mul_le_mul_of_nonneg_right hi (show 0 ≤ (ℓ:ℝ)+1 by positivity)
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity)] at h₀
  linarith only [h₀,hk,_hl,Nat.cast_nonneg (α:=ℝ) i]
theorem finish {S : Scheme V} {ξ ν : Prob V}
    (hn : 0 < Fintype.card V) (hL : 1 ≤ log (Fintype.card V))
    (hk : (ℓ:ℝ)+1 ≤ 10^21*log (Fintype.card V))
    (hm : 1 ≤ m) (he : m = scale (log (Fintype.card V)) (ℓ+1))
    (b : Built S ξ ν ℓ i (tolerance m) t) (hi : (i:ℝ) ≤ 5*m)
    (ht : 1 ≤ t) (hu : t ≤ (Fintype.card V:ℝ)/10^9)
    (hd : 0 ≤ d) (hd' : 2*d ≤ Fintype.card V)
    (hh : (Fintype.card V:ℝ)/10^10 ≤ t*((1+tolerance m)*d)) :
    Target S ξ ν t (d/Fintype.card V) := by
  have hp : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr hn
  have ht' : 0 < t := by linarith
  have h₁ : (Fintype.card V:ℝ)/10^10 ≤ t*(2*d) :=
    hh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (by linarith only [tiny hm]) hd) ht'.le)
  have h₂ : 0 < d := by
    by_contra! hl
    linarith only [hp,h₁,mul_nonpos_of_nonneg_of_nonpos ht'.le hl]
  refine ⟨?_,b.size,?_,b.low.trans (transport_price hm hi ht),
    b.high.trans (transport_price hm hi ht),ht,hu,by positivity,?_,?_⟩
  · rw [b.labels]
    push_cast
    exact labels_price hL hk (by rwa [← he])
  · linarith only [b.mean,mean_price hp hm hi ht hu]
  · rw [div_le_iff₀ hp]
    linarith only [hd']
  · rw [← mul_div_assoc,le_div_iff₀ hp]
    linarith only [h₁,hp]
end
end Hexagon.Block
end
section
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five Four Function
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}
def pack (u : Fin ℓ → V) (z x : V) : Fin (ℓ+2) → V := Fin.cons z (Fin.cons x u)
def graph (F : Finset (Tuple V (ℓ+2))) (u : Fin ℓ → V) (z x : V) :=
  bit (lists F) (pack u z x)
def sites (ℓ : ℕ) (i : Fin ℓ) : Fin (ℓ+1) ↪ Fin (ℓ+2) := line i.succ.succ
def edges (E : Finset (Tuple V (ℓ+2))) (a : ℝ) : Finset (Tuple V (ℓ+2)) :=
  cleaned E a (line 0) (line (Fin.succ 0)) (sites ℓ)
def goodEdge (E : Finset (Tuple V (ℓ+2))) (a : ℝ) (i : Fin ℓ) :=
  graph (marked E (edges E a) a i.succ.succ)
omit [Fintype V] [DecidableEq V] in
lemma pack_zero (u : Fin ℓ → V) (z x v : V) :
    update (pack u z x) 0 v = pack u v x := by
  unfold pack
  rw [Fin.update_cons_zero]
omit [Fintype V] [DecidableEq V] in
lemma pack_one (u : Fin ℓ → V) (z x v : V) :
    update (pack u z x) (Fin.succ 0) v = pack u z v := by
  unfold pack
  rw [← Fin.cons_update,Fin.update_cons_zero]
omit [Fintype V] [DecidableEq V] in
lemma pack_site (u : Fin ℓ → V) (z x v : V) (i : Fin ℓ) :
    update (pack u z x) i.succ.succ v = pack (update u i v) z x := by
  unfold pack
  rw [Fin.cons_update,Fin.cons_update]
variable {E : Finset (Tuple V (ℓ+2))} {a : ℝ}
theorem graph_degrees (ha : 0 ≤ a) (u : Fin ℓ → V) (y : V) :
    (∑ z, graph (edges E a) u z y) ≤ (1+a)*meanDegree E (ℓ+1) ∧
    (∑ x, graph (edges E a) u y x) ≤ (1+a)*meanDegree E (ℓ+1) := by
  have hp : ∀ z ∈ edges E a, z ∈ E ∧ z ∉ discard E a (line 0) ∧
      z ∉ discard E a (line (Fin.succ 0)) :=
    fun _ hz => ⟨(cleaned_structure _ _ _ _ _ hz).1,(cleaned_structure _ _ _ _ _ hz).2.1,
      (cleaned_structure _ _ _ _ _ hz).2.2.1⟩
  have hs : edges E a ⊆ E := fun z hz => (hp z hz).1
  have hd : 0 ≤ (1+a)*meanDegree E (ℓ+1) := by unfold meanDegree; positivity
  constructor
  · simpa only [pack_zero,graph] using replace_le (edges E a) 0 _ hd
      (degree_cap ha hs (fun z hz => (hp z hz).2.1)) (pack u y y)
  · simpa only [pack_one,graph] using replace_le (edges E a) (Fin.succ 0) _ hd
      (degree_cap ha hs (fun z hz => (hp z hz).2.2)) (pack u y y)
theorem label_cap (ha : 0 ≤ a) (i : Fin ℓ) (u : Fin ℓ → V) (z x : V) :
    (∑ v, goodEdge E a i (update u i v) z x) ≤ (1+a)*meanDegree E (ℓ+1) := by
  have hs : edges E a ⊆ E := sdiff_subset
  simpa only [pack_site,goodEdge,graph] using marked_cap hs ha i.succ.succ (pack u z x)
omit [Fintype V] in
lemma graph_pos (F : Finset (Tuple V (ℓ+2))) (u : Fin ℓ → V) (z x : V) :
    0 ≤ graph F u z x := by unfold graph bit; split <;> norm_num
theorem many_sites (u : Fin ℓ → V) (z x : V) (J : Finset (Fin ℓ))
    (hJ : ℓ < 2*J.card) :
    (ℓ:ℝ)*graph (edges E a) u z x ≤ 4*∑ i ∈ J, goodEdge E a i u z x := by
  by_cases he : pack u z x ∈ lists (edges E a)
  · obtain ⟨y,hy,hw⟩ := mem_image.mp he
    let B := exceptional (fun i => discard E a (sites ℓ i)) y
    have hB : 10*B.card ≤ ℓ := by
      simpa only [Fintype.card_fin] using (cleaned_structure _ _ _ _ _ hy).2.2.2
    have hc : ℓ ≤ 4*(J \ B).card := by
      have h : J.card ≤ (J \ B).card+B.card := by
        exact
          (card_le_card (show J ⊆ (J \ B) ∪ B by
            intro i hi
            by_cases h : i ∈ B
            · exact mem_union_right _ h
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))).trans (card_union_le _ _)
      omega
    have hm : (∑ i ∈ J, goodEdge E a i u z x) = ((J \ B).card:ℝ) := by
      have h₁ (i : Fin ℓ) : goodEdge E a i u z x = if i ∉ B then 1 else 0 := by
        have hi : i ∈ B ↔ y ∈ discard E a (line i.succ.succ) :=
          (mem_filter.trans (and_iff_right (mem_univ _)))
        by_cases h : i ∈ B
        · simp [goodEdge,graph,bit,← hw,lists_mem,marked,hi.mp h,h]
        · simp [goodEdge,graph,bit,← hw,lists_mem,marked,hy,mt hi.mpr h,h]
      simp only [h₁,← sum_filter,sum_const,nsmul_eq_mul,mul_one,sdiff_eq_filter]
    rw [hm,show graph (edges E a) u z x = 1 by simp [graph,bit,he],mul_one]
    exact_mod_cast hc
  · rw [show graph (edges E a) u z x = 0 by simp [graph,bit,he],mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => graph_pos _ _ _ _)
end
end Hexagon.Start
end
section
namespace Hexagon.Start
open Finset LowDegree WordBall Law Five Four Function
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ : ℕ}
open Real
def cap (E : Finset (Tuple V (ℓ+2))) (a : ℝ) := (1+a)*meanDegree E (ℓ+1)
structure Regular (E : Finset (Tuple V (ℓ+2))) (a : ℝ) (σ ξ ν : Prob V) : Prop where
  enough : 1 ≤ cap E a
  frac : 2*meanDegree E (ℓ+1) ≤ Fintype.card V
  loss : (E.card:ℝ)-(edges E a).card ≤ 192*a^9*E.card
  full : (1-10*a)*Fintype.card V*cap E a ≤
    ((edges E a).card:ℝ)/(Fintype.card V:ℝ)^ℓ
  bound : ∀ ρ, ρ = σ ∨ ρ = ξ ∨ ρ = ν →
    boundary ρ (edges E a)/(Fintype.card V:ℝ)^ℓ ≤
      1000*a^9*Fintype.card V*cap E a
variable {E : Finset (Tuple V (ℓ+2))} {a : ℝ} {σ ξ ν : Prob V}
lemma trim_cost [Nonempty (Fin ℓ)] (ha : 0 < a) (ha' : a ≤ 1)
    (h : Cut σ ξ ν E (a^10)) :
    (E.card:ℝ)-(edges E a).card ≤ 192*a^9*E.card := by
  have hb (i : Fin (ℓ+1) ↪ Fin (ℓ+2)) : ((discard E a i).card:ℝ) ≤ 16*a^9*E.card := by
    apply (mul_le_mul_iff_right₀ ha).mp
    refine (omitted_bound E i h.expands ha.le).trans ?_
    calc
      _ ≤ 2*(8*(a^10*E.card)) := mul_le_mul (by linarith)
        (mul_le_mul_of_nonneg_left h.drift (by norm_num))
        (mul_nonneg (by norm_num) (boundary_nonneg _ _)) (by norm_num)
      _ = _ := by ring
  refine le_trans (cleaned_loss E a (line 0) (line (Fin.succ 0)) (sites ℓ) hb) ?_
  exact le_of_eq (by ring)
lemma degree_budget (hk : ℓ+1 ≤ Fintype.card V) (h : Cut σ ξ ν E (a^10)) :
    2*meanDegree E (ℓ+1) ≤ Fintype.card V := by
  let n := Fintype.card V
  have h₀ : 0 < n.descFactorial (ℓ+1) := Nat.descFactorial_pos.mpr hk
  have hb : 2*E.card ≤ n*n.descFactorial (ℓ+1) := by
    have hh := h.half
    rw [label_card,Nat.descFactorial_succ] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  rw [meanDegree,label_card,← mul_div_assoc,div_le_iff₀ (Nat.cast_pos.mpr h₀)]
  exact_mod_cast hb
lemma cap_ge (hp : 0 < (edges E a).card) : 1 ≤ cap E a := by
  obtain ⟨x,hx⟩ := card_pos.mp hp
  let i := line (0 : Fin (ℓ+2))
  have h := cleaned_structure _ _ _ _ _ hx
  have hb : completions E i (i.trans x) ≤ cap E a := by
    rw [cap,meanDegree,← mul_div_assoc]
    exact le_of_not_gt fun he => h.2.1
      (mem_filter.mpr ⟨h.1,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  refine le_trans ?_ hb
  unfold completions
  exact_mod_cast (card_pos.mpr ⟨x,mem_filter.mpr ⟨h.1,rfl⟩⟩ :
    1 ≤ (E.filter fun z => i.trans z = i.trans x).card)
lemma regular_mass {d n u v : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (ha' : a ≤ 1/1000) (hu : (1-a)*n*d ≤ u)
    (hv : u-v ≤ 192*a^9*u) (hp : 0 ≤ u) :
    (1-10*a)*n*((1+a)*d) ≤ v := by
  have h₁ : 192*a^9 ≤ a := by
    have h₂ : a^8 ≤ (1/1000:ℝ)^8 := by gcongr
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left h₂ ha,ha]
  have h₂ : (1-10*a)*(1+a) ≤ (1-a)^2 := by nlinarith
  have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-a by linarith)
  linarith only [h₃,hv,mul_le_mul_of_nonneg_right h₁ hp,
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hn hd)]
theorem regular [Nonempty (Fin ℓ)] (hn : 0 < Fintype.card V)
    (hk : ℓ+1 ≤ Fintype.card V) (hk' : ((ℓ:ℝ)+1)^2 ≤ a*Fintype.card V)
    (ha : 0 < a) (ha' : a ≤ 1/1000) (h : Cut σ ξ ν E (a^10)) :
    Regular E a σ ξ ν := by
  let n : ℝ := Fintype.card V
  let d := meanDegree E (ℓ+1)
  let F := edges E a
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hd : 0 < d := by
    unfold d meanDegree
    rw [label_card]
    exact div_pos (Nat.cast_pos.mpr h.pos) (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk))
  have he : (E.card:ℝ) = (Fintype.card (Tuple V (ℓ+1)):ℝ)*d := by
    have hpos : 0 < (Fintype.card (Tuple V (ℓ+1)):ℝ) := by
      rw [label_card]
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)
    unfold d meanDegree
    field_simp
  have hl : (1-a)*n^(ℓ+1)*d ≤ (E.card:ℝ) := by
    rw [he,label_card]
    exact mul_le_mul_of_nonneg_right (tuple_mass hn hk (by push_cast; exact hk')) hd.le
  have hu : (E.card:ℝ) ≤ n^(ℓ+1)*d := by
    rw [he,label_card]
    exact mul_le_mul_of_nonneg_right (by unfold n; exact_mod_cast Nat.descFactorial_le_pow _ _) hd.le
  have hcost := trim_cost ha (by linarith) h
  have hh := regular_mass (by positivity : 0 ≤ n^(ℓ+1)) hd.le ha.le ha' hl hcost (Nat.cast_nonneg _)
  have hf : 0 < (F.card:ℝ) := lt_of_lt_of_le (by
    have : 0 < 1-10*a := by linarith
    positivity) hh
  refine ⟨cap_ge (Nat.cast_pos.mp hf),degree_budget hk h,hcost,?_,?_⟩
  · change (1-10*a)*n*((1+a)*d) ≤ F.card/n^ℓ
    rw [le_div_iff₀ (by positivity)]
    rw [pow_succ] at hh
    linarith only [hh]
  · intro ρ hρ
    have hi : boundary ρ E ≤ a^10*E.card := by
      rcases hρ with rfl|rfl|rfl
      · exact h.drift
      · exact h.low
      · exact h.high
    have ht := trim_boundary (show F ⊆ E from sdiff_subset) ρ
    have h₁ : a^10 ≤ a^9 := pow_le_pow_of_le_one ha.le (by linarith) (by decide)
    have h₂ : boundary ρ F ≤ 385*a^9*E.card := by
      change (E.card:ℝ)-F.card ≤ _ at hcost
      linarith only [ht,hcost,hi,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) E.card)]
    change boundary ρ F/n^ℓ ≤ 1000*a^9*n*((1+a)*d)
    rw [div_le_iff₀ (by positivity)]
    exact h₂.trans (calc
      _ ≤ 1000*a^9*(n^(ℓ+1)*((1+a)*d)) := by
        have h₃ : d ≤ (1+a)*d := le_mul_of_one_le_left hd.le (by linarith)
        have h₄ := hu.trans (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ n^(ℓ+1)))
        exact mul_le_mul (by gcongr; norm_num) h₄ (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring)
end
end Hexagon.Start
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start Four Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}
def density (E : Finset (Tuple V (r+3+2))) :=
  meanDegree E (r+3+1)/(Fintype.card V:ℝ)
def array (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) : Kernel V :=
  fun x p z => graph F (Fin.append Y p) z x
def raw (E : Finset (Tuple V (r+3+2))) (a : ℝ) (Y : Fin r → V) : Kernel V :=
  center (array (edges E a) Y)
structure RawInput (E : Finset (Tuple V (r+3+2))) (a : ℝ) (σ ξ ν : Prob V) : Prop where
  regular : Regular E a σ ξ ν
  positive : 0 < a
  small : a ≤ 1/10^100
  degree : 100 ≤ Fintype.card V
  room : r+3+1 ≤ Fintype.card V
  square : ((r+3+1:ℕ):ℝ)^2 ≤ a*Fintype.card V
theorem raw_input (hn : 10^16 ≤ Fintype.card V) (hl : 100000000 ≤ log (Fintype.card V))
    (hll : 100000 ≤ log (log (Fintype.card V))) (hk : 6 ≤ r+3+1)
    (hk' : r+3+1 < Induct.base (Fintype.card V))
    (ha : a = tolerance (scale (log (Fintype.card V)) (r+3+1)))
    (h : Regular E a σ ξ ν) : RawInput E a σ ξ ν := by
  subst a
  obtain ⟨h₁,h₂,h₃,_⟩ := allowance hn hl hll hk hk'
  exact ⟨h,tolerance_pos h₁,(tiny h₁).trans (by norm_num),by omega,h₂,h₃⟩
omit [Fintype V] in
lemma binary (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) (x z : V) (p : Test V) :
    array F Y x p z = 0 ∨ array F Y x p z = 1 := by
  unfold array graph Five.bit
  split <;> simp
lemma entries (E : Finset (Tuple V (r+3+2))) (a : ℝ)
    (Y : Fin r → V) (x : V) (p : Test V) (z : V) : |raw E a Y x p z| ≤ 1 := by
  let f := array (edges E a) Y x p
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have h (v : V) : 0 ≤ f v ∧ f v ≤ 1 := by
    unfold f
    rcases binary (edges E a) Y x v p with he|he <;> rw [he] <;> norm_num
  have hl : 0 ≤ mean f := mul_nonneg (by positivity) (sum_nonneg fun v _ => (h v).1)
  have hu : mean f ≤ 1 := by
    unfold mean
    rw [inv_mul_le_iff₀ hn,mul_one]
    exact (sum_le_sum fun v _ => (h v).2).trans_eq (by simp)
  change |f z - mean f| ≤ 1
  exact abs_le.mpr (by constructor <;> linarith only [hl,hu,(h z).1,(h z).2])
namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D
lemma npos : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) D.degree)
lemma cap_eq : cap E a = (1+a)*Fintype.card V*density E := by
  unfold cap density
  have h := D.npos
  field_simp
lemma cap_upper : cap E a ≤ 51/100*Fintype.card V := by
  have h : 0 ≤ meanDegree E (r+3+1) := by unfold meanDegree; positivity
  unfold cap
  linarith only [D.regular.frac,mul_le_mul_of_nonneg_right D.small h,h]
lemma density_pos : 0 < density E := by
  by_contra! hh
  have h := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (1+a)*Fintype.card V by have := D.positive; positivity) hh
  rw [← D.cap_eq] at h
  exact (not_le_of_gt (zero_lt_one.trans_le D.regular.enough)) h
lemma cap_le : cap E a ≤ 2*Fintype.card V*density E := by
  rw [D.cap_eq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [D.small]) (Nat.cast_nonneg _))
    D.density_pos.le
lemma squares (Y : Fin r → V) (x : V) (p : Test V) :
    ∑ z, raw E a Y x p z ^ 2 ≤ 10*(Fintype.card V:ℝ)*density E := by
  refine (center_squares (array (edges E a) Y) x p).trans ?_
  have he (z : V) : array (edges E a) Y x p z ^ 2 = array (edges E a) Y x p z := by
    rcases binary (edges E a) Y x z p with h|h <;> rw [h] <;> norm_num
  simp_rw [he]
  refine ((graph_degrees (E := E) D.positive.le (Fin.append Y p) x).1).trans ?_
  change cap E a ≤ _
  linarith only [D.cap_le,mul_pos D.npos D.density_pos]
end RawInput
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv LowDegree Start Five
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
def packed (Y : Fin r → V) (p : Test V) (x z : V) :=
  Start.pack (Fin.append Y p) z x
def consLast (V : Type) (k : ℕ) : ((Fin k → V) × V) ≃ (Fin (k+1) → V) :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => V))
omit [DecidableEq V] in
lemma sum_packed (f : (Fin (r+3+2) → V) → ℝ) :
    (∑ Y : Fin r → V, ∑ p : Test V, ∑ x, ∑ z, f (packed Y p x z)) = ∑ L, f L := by
  let e := ((Fin.appendEquiv (α := V) r 3).prodCongr (Equiv.refl V)).trans
    (consLast V (r+3))
  let d := (e.prodCongr (Equiv.refl V)).trans (consLast V (r+3+1))
  have h := Equiv.sum_comp d f
  simp only [Fintype.sum_prod_type] at h
  exact h
omit [Fintype V] [DecidableEq V] in
lemma packed_image (Y : Fin r → V) (p : Test V) (x z : V) (g : Perm V) :
    packed (g ∘ Y) (g ∘ p) (g x) (g z) = g ∘ packed Y p x z := by
  have h : g ∘ Fin.append Y p = Fin.append (g ∘ Y) (g ∘ p) := by
    funext i
    cases i using Fin.addCases <;> simp
  unfold packed Start.pack
  rw [Fin.comp_cons,Fin.comp_cons,h]
omit [Fintype V] in
lemma packed_valid {F : Finset (Tuple V (r+3+2))} {Y : Fin r → V}
    {p : Test V} {x z : V} (h : packed Y p x z ∈ lists F) :
    Function.Injective Y ∧ x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y := by
  obtain ⟨t,_,he⟩ := mem_image.mp h
  have hi : Function.Injective (packed Y p x z) := by rw [← he]; exact t.injective
  unfold packed Start.pack at hi
  obtain ⟨hz,hh⟩ := Fin.cons_injective_iff.mp hi
  obtain ⟨hx,ht⟩ := Fin.cons_injective_iff.mp hh
  refine ⟨(Fin.append_injective_iff.mp ht).1,fun e => hz ⟨0,by simp [e]⟩,?_,?_⟩
  · rintro ⟨i,rfl⟩
    exact hx ⟨Fin.castAdd 3 i,by simp⟩
  · rintro ⟨i,rfl⟩
    exact hz ⟨(Fin.castAdd 3 i).succ,by simp⟩
omit [DecidableEq V] in
lemma sum_restricted (f : (Fin r → V) → ℝ) (hf : ∀ Y, ¬ Function.Injective Y → f Y = 0) :
    (∑ X : Tuple V r, f X) = ∑ Y, f Y := by
  let e : Tuple V r ↪ (Fin r → V) := ⟨fun x => x,fun _ _ h =>
    Function.Embedding.ext (congrFun h)⟩
  have h : ∑ Y ∈ univ.map e, f Y = ∑ Y, f Y := by
    refine sum_subset (subset_univ _) fun Y _ hY => hf Y ?_
    exact fun h => hY (mem_map.mpr ⟨⟨Y,h⟩,mem_univ _,rfl⟩)
  rw [sum_map] at h
  exact h
lemma count_graph (F : Finset (Tuple V (r+3+2))) :
    (∑ X : Tuple V r, ∑ p, ∑ x, ∑ z, array F X x p z) = F.card := by
  have hh (Y : Fin r → V) (hy : ¬ Function.Injective Y) :
      ∑ p, ∑ x, ∑ z, array F Y x p z = 0 := by
    refine sum_eq_zero fun p _ => sum_eq_zero fun x _ => sum_eq_zero fun z _ => ?_
    have hh : packed Y p x z ∉ lists F := fun h => hy (packed_valid h).1
    exact if_neg hh
  rw [sum_restricted _ hh]
  exact (sum_packed (bit (lists F))).trans (sum_lists F)
lemma count_changed (F : Finset (Tuple V (r+3+2))) (g : Perm V) :
    (∑ X : Tuple V r, ∑ p, ∑ x, ∑ z,
      |array F X x p z - array F (g ∘ X) (g x) (g ∘ p) (g z)|) = changeSum F g := by
  let f (L : Fin (r+3+2) → V) := |bit (lists F) L - bit (lists F) (g ∘ L)|
  let d (Y : Fin r → V) := ∑ p, ∑ x, ∑ z, f (packed Y p x z)
  have h (Y : Fin r → V) (hy : ¬ Function.Injective Y) : d Y = 0 := by
    refine sum_eq_zero fun p _ => sum_eq_zero fun x _ => sum_eq_zero fun z _ => ?_
    have h₁ : packed Y p x z ∉ lists F := fun h' => hy (packed_valid h').1
    have h₂ : packed (g ∘ Y) (g ∘ p) (g x) (g z) ∉ lists F :=
      fun h' => hy (fun _ _ he => (packed_valid h').1 (congrArg g he))
    rw [packed_image] at h₂
    simp only [f,bit,h₁,h₂,↓reduceIte,sub_self,abs_zero]
  have he : (∑ X : Tuple V r, d X) = changeSum F g :=
    (sum_restricted _ h).trans ((sum_packed f).trans (change_lists F g))
  refine Eq.trans ?_ he
  refine sum_congr rfl fun X _ => sum_congr rfl fun p _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  change |bit (lists F) (packed X p x z) -
    bit (lists F) (packed (g ∘ X) (g ∘ p) (g x) (g z))| = _
  rw [packed_image]
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start Five WordBall
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}
namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D
lemma fits : r ≤ Fintype.card V := le_trans (by omega) D.room
lemma tuple_pos : 0 < (Fintype.card (Tuple V r):ℝ) := by
  rw [label_card]
  exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr D.fits)
lemma tuple_lower : (Fintype.card V:ℝ)^r/2 ≤ Fintype.card (Tuple V r) := by
  have h : (r:ℝ)^2 ≤ a*Fintype.card V :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (by omega : r ≤ r+3+1)) 2).trans D.square
  rw [label_card]
  have h' := tuple_mass (Nat.cast_pos.mp D.npos) D.fits h
  linarith only [h',mul_le_mul_of_nonneg_right D.small
    (pow_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) r),
    pow_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card V)) r]
lemma affine : (1-10*a)*(Fintype.card V:ℝ)^4*cap E a ≤
    (Fintype.card (Tuple V r):ℝ)⁻¹ * (edges E a).card := by
  let n := (Fintype.card V:ℝ)
  have hn : 0 < n := D.npos
  have hu : (Fintype.card (Tuple V r):ℝ) ≤ n^r := by
    rw [label_card]
    unfold n
    exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) r
  rw [le_inv_mul_iff₀ D.tuple_pos]
  have hpos : 0 ≤ (1-10*a)*n^4*cap E a :=
    mul_nonneg (mul_nonneg (by linarith only [D.small]) (by positivity))
      (zero_le_one.trans D.regular.enough)
  refine (mul_le_mul_of_nonneg_right hu hpos).trans ?_
  have hf := (le_div_iff₀ (pow_pos hn (r+3))).mp D.regular.full
  rw [pow_add] at hf
  exact le_trans (le_of_eq (by unfold n; ring)) hf
lemma many : 9/10*(Fintype.card V:ℝ)^5*density E ≤
    (Fintype.card (Tuple V r):ℝ)⁻¹ * (edges E a).card := by
  refine le_trans ?_ D.affine
  rw [D.cap_eq]
  have h : 9/10 ≤ (1-10*a)*(1+a) :=
    (show (9:ℝ)/10 ≤ 1-10*a by linarith only [D.small]).trans
      (le_mul_of_one_le_right (by linarith only [D.small]) (by linarith only [D.positive]))
  linarith only [mul_le_mul_of_nonneg_right h
    (mul_nonneg (pow_nonneg D.npos.le 5) D.density_pos.le)]
lemma little_move (ρ : Prob V) (hρ : ρ = σ ∨ ρ = ξ ∨ ρ = ν) :
    (Fintype.card (Tuple V r):ℝ)⁻¹ * boundary ρ (edges E a) ≤
      (Fintype.card V:ℝ)^5*density E/10^60 := by
  let n := (Fintype.card V:ℝ)
  have hn : 0 < n := D.npos
  have hd := D.density_pos
  have ha := D.positive
  have h₁ : a^9 ≤ 1/10^100 :=
    (pow_le_pow_of_le_one ha.le (by linarith only [D.small]) (by decide : 1 ≤ 9) |>.trans
      (by linarith only [D.small] : a^1 ≤ 1/10^100))
  have h := (div_le_iff₀ (pow_pos hn (r+3))).mp (D.regular.bound ρ hρ)
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr D.tuple_pos.le)).trans ?_
  rw [inv_mul_le_iff₀ D.tuple_pos]
  have h₂ : 1000*a^9*n*cap E a ≤ 1000*(1/10^100)*n*(2*n*density E) := by
    have hc := D.cap_le
    have hd' : 0 ≤ cap E a := zero_le_one.trans D.regular.enough
    change cap E a ≤ 2*n*density E at hc
    gcongr
  refine (mul_le_mul_of_nonneg_right h₂ (pow_pos hn _).le).trans ?_
  change _ ≤ (Fintype.card (Tuple V r):ℝ)*(n^5*density E/10^60)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right D.tuple_lower (by positivity))
  rw [pow_add]
  unfold n
  linarith only [mul_nonneg
    (mul_nonneg (pow_nonneg D.npos.le r) (pow_nonneg D.npos.le 5)) hd.le]
end RawInput
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}
def rowCount (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) (p : Test V) (x : V) :=
  ∑ z, array F Y x p z
def colCount (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) (p : Test V) (z : V) :=
  ∑ x, array F Y x p z
def edgeCount (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) :=
  ∑ p, ∑ x, rowCount F Y p x
omit [DecidableEq V] in
lemma shift_sq (f : V → ℝ) (m : ℝ) :
    (∑ z, (f z - m)^2) = (∑ z, f z ^ 2) - 2*m*(∑ z, f z) + Fintype.card V*m^2 := by
  have h (z : V) : (f z - m)^2 = f z ^ 2 - 2*m*f z + m^2 := by ring
  simp only [h,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum]
omit [DecidableEq V] in
lemma least_sq (hn : 0 < (Fintype.card V:ℝ)) (f : V → ℝ) (D : ℝ) :
    (∑ z, (f z - mean f)^2) ≤ ∑ z, (f z - D)^2 := by
  have h : (Fintype.card V:ℝ)*mean f = ∑ z, f z := mul_inv_cancel_left₀ hn.ne' _
  rw [shift_sq,shift_sq,← h]
  linarith only [mul_nonneg hn.le (sq_nonneg (D-mean f))]
lemma row_positive (F : Finset (Tuple V (r+3+2))) (Y : Fin r → V) (p : Test V) (x : V) :
    0 ≤ rowCount F Y p x := sum_nonneg fun _ _ => graph_pos _ _ _ _
namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D
lemma row_le (Y : Fin r → V) (p : Test V) (x : V) :
    rowCount (edges E a) Y p x ≤ cap E a :=
  (graph_degrees (E := E) D.positive.le (Fin.append Y p) x).1
lemma col_le (Y : Fin r → V) (p : Test V) (z : V) :
    colCount (edges E a) Y p z ≤ cap E a :=
  (graph_degrees (E := E) D.positive.le (Fin.append Y p) z).2
lemma mean_le (Y : Fin r → V) (p : Test V) (x : V) :
    mean (array (edges E a) Y x p) ≤ 51/100 := by
  rw [mean,inv_mul_le_iff₀ D.npos,mul_comm]
  exact (D.row_le Y p x).trans D.cap_upper
lemma row_mass (Y : Fin r → V) (p : Test V) (x : V) :
    49/100*rowCount (edges E a) Y p x ≤ ∑ z, raw E a Y x p z ^ 2 := by
  let f := array (edges E a) Y x p
  have hq : (Fintype.card V:ℝ)*mean f = ∑ z, f z := mul_inv_cancel_left₀ D.npos.ne' _
  have he (z : V) : f z ^ 2 = f z := by
    rcases binary (edges E a) Y x z p with h|h <;> unfold f <;> rw [h] <;> norm_num
  have hm : mean f ≤ 51/100 := D.mean_le _ _ _
  have hp : 0 ≤ ∑ z, f z := row_positive _ _ _ _
  change 49/100*(∑ z, f z) ≤ ∑ z, (f z - mean f)^2
  rw [shift_sq]
  simp_rw [he]
  linarith only [mul_le_mul_of_nonneg_right hm hp,congrArg (fun a => mean f * a) hq]
lemma low (Y : Fin r → V) :
    49/100*edgeCount (edges E a) Y ≤ kernelMass (raw E a Y) := by
  unfold edgeCount kernelMass
  simp only [mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => D.row_mass _ _ _
lemma high (Y : Fin r → V) :
    kernelMass (raw E a Y) ≤ (Fintype.card V:ℝ)^4 * cap E a := by
  have h (x : V) (p : Test V) : (∑ z, raw E a Y x p z ^ 2) ≤ cap E a := by
    refine (center_squares (array (edges E a) Y) x p).trans ?_
    refine le_trans ?_ (D.row_le Y p x)
    refine sum_le_sum fun z _ => ?_
    rcases binary (edges E a) Y x z p with h|h <;> rw [h] <;> norm_num
  refine (sum_le_sum (s := univ) fun p _ => sum_le_sum (s := univ)
    fun x _ => h x p).trans_eq ?_
  simp [Test]
  ring
lemma column_slice (Y : Fin r → V) (p : Test V) :
    (∑ z, (∑ x, raw E a Y x p z)^2) ≤
      cap E a*(Fintype.card V * cap E a - ∑ x, rowCount (edges E a) Y p x) := by
  let f := colCount (edges E a) Y p
  have h (z : V) : (∑ x, raw E a Y x p z) = f z - mean f := by
    unfold raw center f colCount mean
    rw [sum_sub_distrib,← mul_sum]
    congr 2
    rw [sum_comm]
  have h₁ (z : V) : (f z-cap E a)^2 ≤ cap E a*(cap E a-f z) := by
    have hl : 0 ≤ f z := sum_nonneg fun _ _ => graph_pos _ _ _ _
    have hu : f z ≤ cap E a := D.col_le _ _ _
    linarith only [mul_nonneg hl (sub_nonneg.mpr hu)]
  simp_rw [h]
  refine ((least_sq D.npos f _).trans (sum_le_sum fun z _ => h₁ z)).trans_eq ?_
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  unfold f colCount rowCount
  rw [sum_comm]
lemma column_mass (Y : Fin r → V) :
    (∑ p, ∑ z, (∑ x, raw E a Y x p z)^2) ≤
      cap E a*((Fintype.card V:ℝ)^4 * cap E a - edgeCount (edges E a) Y) := by
  refine (sum_le_sum fun p _ => D.column_slice Y p).trans_eq ?_
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  unfold edgeCount
  rw [show Fintype.card (Test V) = (Fintype.card V)^3 by simp [Test],Nat.cast_pow]
  ring
end RawInput
end
end Hexagon.Observe
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Batch
open Finset Law Equiv LowDegree Five Four Four.Grow Block
noncomputable section
open Start Code
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ q : ℕ} {E : Finset (Tuple V (ℓ+2))} {a d : ℝ} {ρ : Prob V}
def sampled (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) (P : Pool V ℓ) : Edges V :=
  univ.filter fun e => pack (Code.select P w) e.1 e.2 ∈ lists F
lemma sampled_bit (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) (P : Pool V ℓ) (z x : V) :
    bit (sampled F w P) (z,x) = graph F (Code.select P w) z x := by
  simp [sampled,graph,bit]
lemma degrees (ha : 0 ≤ a) (w : Word ℓ) (P : Pool V ℓ) :
    rowBound (sampled (edges E a) w P) ((1+a)*meanDegree E (ℓ+1)) ∧
    ∀ x, col (sampled (edges E a) w P) x ≤ (1+a)*meanDegree E (ℓ+1) := by
  constructor
  · intro z
    have h := (graph_degrees (E:=E) ha (Code.select P w) z).2
    simp_rw [← sampled_bit] at h
    simpa [bit] using h
  · intro x
    simp only [col,sampled_bit]
    exact (graph_degrees ha _ _).1
omit [DecidableEq V] in
lemma read_mean [Nonempty V] (w : Word ℓ) (f : (Fin ℓ → V) → ℝ) :
    avg (fun P => f (Code.select P w)) = (∑ u, f u) / (Fintype.card V:ℝ)^ℓ := by
  have h : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h' : 0 < (Fintype.card (Pool V ℓ):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg,inv_mul_eq_div,div_eq_div_iff (by positivity) (by positivity),mul_comm,mul_comm _ (Fintype.card (Pool V ℓ):ℝ)]
  exact Code.uniform w f
theorem number [Nonempty V] (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) :
    avg (fun P => ((sampled F w P).card:ℝ)) = (F.card:ℝ)/(Fintype.card V:ℝ)^ℓ := by
  have he (P : Pool V ℓ) :
      ((sampled F w P).card:ℝ) = ∑ z, ∑ x, graph F (Code.select P w) z x := by
    rw [← bit_sum,Fintype.sum_prod_type]
    simp only [sampled_bit]
  simp_rw [he]
  rw [read_mean w (fun u => ∑ z, ∑ x, graph F u z x)]
  have hh := Code.pair_sum (bit (lists F))
  rw [sum_lists] at hh
  exact congrArg (· / (Fintype.card V:ℝ)^ℓ) hh.symm
omit [Fintype V] [DecidableEq V] in
lemma pack_map (u : Fin ℓ → V) (z x : V) (g : Perm V) :
    g ∘ pack u z x = pack (g ∘ u) (g z) (g x) := by
  funext i
  cases i using Fin.cases
  · rfl
  · rename_i j
    cases j using Fin.cases <;> rfl
lemma moved_mean [Nonempty V] (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) (g : Perm V) :
    avg (fun P => ∑ z, rowChange (sampled F w P) (sampled F w (g ∘ P)) g z) =
      changeSum F g / (Fintype.card V:ℝ)^ℓ := by
  let B (u : Fin ℓ → V) := ∑ z, ∑ x, |graph F u z x - graph F (g ∘ u) (g z) (g x)|
  simp only [rowChange,sampled_bit]
  change avg (fun P => B (Code.select P w)) = _
  rw [read_mean,← change_lists,Code.pair_sum]
  change (∑ u, B u) / _ = (∑ u, ∑ z, ∑ x,
    |bit (lists F) (pack u z x) - bit (lists F) (g ∘ pack u z x)|) / _
  simp only [B,graph,pack_map]
theorem expense [Nonempty V] (F : Finset (Tuple V (ℓ+2))) (w : Word ℓ) (p : Prob V) :
    disturbance (sampled F w) p = boundary p F/(Fintype.card V:ℝ)^ℓ := by
  unfold disturbance
  have he {I : Type} [Fintype I] (f : I → Perm V → ℝ) :
      avg (fun i => p.E (f i)) = p.E (fun g => avg (fun i => f i g)) := by
    simp only [avg,Prob.E,mul_sum]
    rw [sum_comm (f:=fun i g => (Fintype.card I:ℝ)⁻¹*(p.w g*f i g))]
    exact sum_congr rfl fun g _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he (fun P g => ∑ z, rowChange (sampled F w P) (sampled F w (g ∘ P)) g z)]
  simp_rw [moved_mean]
  simp only [boundary,Prob.E,sum_div,mul_div_assoc]
theorem intersect_cost [Nonempty V] (ha : 0 ≤ a) (x y : Word ℓ)
    (hxy : ℓ < 2*(diff x y).card) :
    let d := (1+a)*meanDegree E (ℓ+1)
    avg (fun P => hit (sampled (edges E a) x P) (sampled (edges E a) y P)) ≤ 4*d^2 := by
  intro d
  let F := edges E a
  let n : ℝ := Fintype.card V
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 ≤ d := by unfold d meanDegree; positivity
  have h (e : V × V) :
      n*(∑ P, bit (sampled F x P) e * bit (sampled F y P) e) ≤
        4*d*∑ P, bit (sampled F x P) e := by
    rcases e with ⟨z,v⟩
    simp only [sampled_bit]
    exact joint x y hxy (fun u => graph F u z v) (fun i u => goodEdge E a i u z v)
      d hd (fun _ => graph_pos _ _ _ _) (fun i u => label_cap ha i u z v)
      (fun u => many_sites u z v _ hxy)
  have hh := sum_le_sum (s:=univ) fun e _ => h e
  rw [← mul_sum,← mul_sum,sum_comm,sum_comm (f:=fun e P => bit (sampled F x P) e)] at hh
  have hi (P : Pool V ℓ) : ((sampled F x P).card:ℝ) ≤ n*d := by
    rw [← bit_sum,Fintype.sum_prod_type]
    have hr := (degrees (E:=E) ha x P).1
    exact (sum_le_sum (s:=univ) fun z _ => row_total hr 1 z).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  simp only [bit_sum] at hh
  have h₁ := sum_le_sum (s:=univ) fun P _ => hi P
  rw [sum_const,card_univ,nsmul_eq_mul] at h₁
  apply avg_upper
  apply (mul_le_mul_iff_right₀ hn).mp
  exact hh.trans ((mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 4*d)).trans_eq (by ring))
end
end Hexagon.Batch
end
section
namespace Hexagon.Batch
open Finset Equiv Law LowDegree Five Four Code Start Block Real
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {ℓ q : ℕ} {E : Finset (Tuple V (ℓ+2))} {a d : ℝ} {ρ : Prob V}
variable {σ ξ ν : Prob V}
theorem quality [Nonempty V] (h : Regular E a σ ξ ν) (ha : 0 ≤ a)
    (hq : q ≤ 2^ℓ) :
    ∃ A : Pool V ℓ → Edges V, Quality A a (q*cap E a) ξ ν := by
  obtain ⟨f,hf⟩ := family hq
  let G (i : Fin q) := sampled (edges E a) (f i)
  refine ⟨batch G,assemble ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun i P => (degrees ha (f i) P).1
  · exact fun i P => (degrees ha (f i) P).2
  · intro i
    unfold G
    rw [number]
    exact h.full
  · exact fun i j hne => intersect_cost ha _ _ (hf _ _ hne)
  · intro i
    unfold G
    rw [expense]
    exact h.bound _ (Or.inr (Or.inl rfl))
  · intro i
    unfold G
    rw [expense]
    exact h.bound _ (Or.inr (Or.inr rfl))
theorem make_set (hn : 10^16 ≤ Fintype.card V)
    (hL : 100000000 ≤ log (Fintype.card V))
    (hll : 100000 ≤ log (log (Fintype.card V)))
    (hk : 6 ≤ ℓ+1) (hu : ℓ+1 < Induct.base (Fintype.card V))
    (h : Cut σ ξ ν E (1/price constant (log (Fintype.card V)) (ℓ+1))) :
    let n := Fintype.card V
    let a := tolerance (scale (log n) (ℓ+1))
    Regular E a σ ξ ν ∧ ∃ (S : Scheme V) (t : ℝ),
      Target S ξ ν t (meanDegree E (ℓ+1)/n) := by
  intro n a
  let m := scale (log n) (ℓ+1)
  have hn' : 0 < n := by change 10^16 ≤ n at hn; omega
  have : Nonempty V := Fintype.card_pos_iff.mp hn'
  have : Nonempty (Fin ℓ) := ⟨⟨0,by omega⟩⟩
  obtain ⟨hm,hd,hk',hl⟩ := allowance hn hL hll hk hu
  rw [tolerance_eq] at h
  change Cut σ ξ ν E (a^10) at h
  change 1 ≤ m at hm
  have ha : 0 < a := tolerance_pos hm
  have ha' : a ≤ 1/1000 := (tiny hm).trans (by norm_num)
  have hr := regular hn' hd (by simpa only [Nat.cast_add,Nat.cast_one] using hk') ha ha' h
  have hj : Fintype.card (Fin ℓ × Letter) = ℓ*16 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  obtain ⟨S,i,t,hi,ht,h₁,h₂,b⟩ := run (J:=Fin ℓ × Letter) (ν:=ν) (m:=m)
    hn (by omega : 1 ≤ ℓ) hr.enough h.close rfl
    (fun q _ hq => quality hr ha.le hq) hj
  refine ⟨hr,S,t,finish hn' (by linarith only [hL])
    (by simpa only [Nat.cast_add,Nat.cast_one] using hl)
    hm rfl b hi ht h₁ ?_ hr.frac h₂⟩
  unfold meanDegree
  positivity
end
end Hexagon.Batch
end
section
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}
namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D
theorem mass_lower : 2/5*(Fintype.card V:ℝ)^5*density E ≤
    ∑ X : Tuple V r, prefixWeight X * kernelMass (raw E a X) := by
  unfold prefixWeight
  rw [← mul_sum]
  have h := sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ => D.low X
  rw [← mul_sum,show (∑ X : Tuple V r, edgeCount (edges E a) X) = (edges E a).card
    from count_graph _] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr D.tuple_pos.le))
  linarith only [D.many,mul_nonneg (pow_nonneg D.npos.le 5) D.density_pos.le]
theorem mass_upper : (∑ X : Tuple V r, prefixWeight X * kernelMass (raw E a X)) ≤
    2*(Fintype.card V:ℝ)^5*density E := by
  refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ =>
    mul_le_mul_of_nonneg_left (D.high X) (by unfold prefixWeight; positivity :
      0 ≤ prefixWeight X)).trans ?_
  rw [← sum_mul,prefix_total D.fits,one_mul]
  linarith only [mul_le_mul_of_nonneg_left D.cap_le (pow_nonneg D.npos.le 4)]
theorem columns :
    (∑ X : Tuple V r, prefixWeight X * ∑ p, ∑ z, (∑ x, raw E a X x p z)^2) ≤
      (Fintype.card V:ℝ)^6*density E/10^60 := by
  let n := (Fintype.card V:ℝ)
  let C := cap E a
  have hn : 0 < n := D.npos
  have hc : 0 < C := zero_lt_one.trans_le D.regular.enough
  have ha := D.positive
  have hd := D.density_pos
  have he : C^2 ≤ 2*n^2*density E := by
    have he₁ : C ≤ n := by
      have h : C ≤ 51/100*n := D.cap_upper
      linarith only [h,hn]
    have he₂ : C ≤ 2*n*density E := D.cap_le
    linarith only [mul_le_mul he₁ he₂ hc.le hn.le]
  have hf : (1-10*a)*n^4*C ≤ (Fintype.card (Tuple V r):ℝ)⁻¹ * (edges E a).card :=
    D.affine
  refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ =>
    mul_le_mul_of_nonneg_left (D.column_mass X) (by unfold prefixWeight; positivity :
      0 ≤ prefixWeight X)).trans ?_
  have heq : (∑ X : Tuple V r, prefixWeight X * (C*(n^4*C-edgeCount (edges E a) X))) =
      C*(n^4*C - (Fintype.card (Tuple V r):ℝ)⁻¹ * (edges E a).card) := by
    unfold prefixWeight
    rw [← mul_sum,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      show (∑ X : Tuple V r, edgeCount (edges E a) X) = (edges E a).card from count_graph _]
    rw [mul_left_comm _ C,mul_sub,inv_mul_cancel_left₀ D.tuple_pos.ne']
  change (∑ X : Tuple V r, prefixWeight X * (C*(n^4*C-edgeCount (edges E a) X))) ≤
    n^6*density E/10^60
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left hf hc.le,
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a*n^4),
    mul_le_mul_of_nonneg_right D.small (by positivity : 0 ≤ n^6*density E),
    mul_nonneg (pow_nonneg hn.le 6) hd.le]
end RawInput
end
end Hexagon.Observe
end
section
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start Five Four.Dist
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}
lemma moved_slice (E : Finset (Tuple V (r+3+2))) (a : ℝ)
    (Y : Fin r → V) (g : Perm V) (p : Test V) (x : V) :
    (∑ z, (raw E a Y x p z - raw E a (g ∘ Y) (g x) (g ∘ p) (g z))^2) ≤
      ∑ z, |array (edges E a) Y x p z -
        array (edges E a) (g ∘ Y) (g x) (g ∘ p) (g z)| := by
  let F := edges E a
  let B : Kernel V := fun i b z =>
    array F Y i b z - array F (g ∘ Y) (g i) (g ∘ b) (g z)
  have he (z : V) :
      raw E a Y x p z - raw E a (g ∘ Y) (g x) (g ∘ p) (g z) = center B x p z := by
    unfold raw center B mean F
    rw [sum_sub_distrib,Equiv.sum_comp g (array (edges E a) (g ∘ Y) (g x) (g ∘ p))]
    ring
  simp_rw [he]
  refine (center_squares B x p).trans ?_
  refine sum_le_sum fun z _ => ?_
  unfold B F
  rcases binary (edges E a) Y x z p with h|h <;>
    rcases binary (edges E a) (g ∘ Y) (g x) (g z) (g ∘ p) with hh|hh <;>
    rw [h,hh] <;> norm_num
theorem RawInput.moved (D : RawInput E a σ ξ ν) (ρ : Prob V)
    (hρ : ρ = σ ∨ ρ = ξ ∨ ρ = ν) :
    (∑ X : Tuple V r, prefixWeight X * ρ.E (fun g =>
      frob (raw E a X) (pull (raw E a (g ∘ X)) g))) ≤
      (Fintype.card V:ℝ)^5*density E/10^60 := by
  let f (X : Tuple V r) (g : Perm V) := frob (raw E a X) (pull (raw E a (g ∘ X)) g)
  have h (g : Perm V) : (∑ X, prefixWeight X * f X g) ≤
      (Fintype.card (Tuple V r):ℝ)⁻¹ * changeSum (edges E a) g := by
    unfold prefixWeight
    rw [← mul_sum,← count_changed]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact sum_le_sum fun X _ => sum_le_sum fun p _ => sum_le_sum fun x _ =>
      moved_slice E a X g p x
  rw [← avg_weights ρ prefixWeight f]
  refine (e_mono ρ h).trans ?_
  rw [ρ.E_mul]
  exact D.little_move ρ hρ
end
end Hexagon.Observe
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {E : Finset (Tuple V (r+3+2))} {a : ℝ} {σ ξ ν : Prob V}
omit [Fintype V] in
lemma forbidden {F : Finset (Tuple V (r+3+2))} {Y : Fin r → V} {x z : V}
    (h : ¬(x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y)) (p : Test V) :
    array F Y x p z = 0 := by
  have hh : packed Y p x z ∉ lists F := fun he => h (packed_valid he).2
  exact if_neg hh
lemma invalid_row {Y : Fin r → V} {x : V} (hx : x ∈ Set.range Y) (p : Test V) (z : V) :
    raw E a Y x p z = 0 := by
  have h (z : V) : array (edges E a) Y x p z = 0 :=
    forbidden (fun hh => hh.2.1 hx) p
  simp only [raw,center,mean,h,sum_const_zero,mul_zero,sub_zero]
namespace RawInput
variable (D : RawInput E a σ ξ ν)
include D
lemma invalid_cost (Y : Fin r → V) (x z : V)
    (h : ¬(x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y)) :
    (∑ p, (raw E a Y x p z)^2) ≤ (Fintype.card V:ℝ)^3*(2*density E) := by
  have h₁ (p : Test V) : raw E a Y x p z ^ 2 ≤ 2*density E := by
    let m := mean (array (edges E a) Y x p)
    have h₀ : 0 ≤ m := mul_nonneg (inv_nonneg.mpr D.npos.le) (row_positive _ _ _ _)
    have hm : m ≤ 1 := (D.mean_le Y p x).trans (by norm_num)
    have hu : m ≤ 2*density E := by
      unfold m mean
      rw [inv_mul_le_iff₀ D.npos]
      exact ((D.row_le Y p x).trans D.cap_le).trans_eq (by ring)
    unfold raw center
    rw [forbidden h p,zero_sub,neg_sq]
    rw [sq]
    exact (mul_le_of_le_one_right h₀ hm).trans hu
  exact (sum_le_sum (s := univ) fun p _ => h₁ p).trans_eq (by
    rw [sum_const,card_univ,nsmul_eq_mul,
      show Fintype.card (Test V) = (Fintype.card V)^3 by simp [Test],Nat.cast_pow])
lemma bad_row (Y : Fin r → V) (x : V) :
    (∑ z, if x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y then 0
      else ∑ p, (raw E a Y x p z)^2) ≤
      a*Fintype.card V*((Fintype.card V:ℝ)^3*(2*density E)) := by
  let B := insert x (univ.image Y)
  let c := (Fintype.card V:ℝ)^3*(2*density E)
  have hc : 0 ≤ c := by have := D.density_pos; unfold c; positivity
  have hb : (B.card:ℝ) ≤ a*Fintype.card V := by
    have h : (univ.image Y).card ≤ r := card_image_le.trans (by simp)
    have h' := card_insert_le x (univ.image Y)
    have h₀ : B.card ≤ r+3+1 := by unfold B; omega
    refine (Nat.cast_le.mpr h₀).trans (le_trans ?_ D.square)
    exact le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ r+3+1)) (by decide)
  have h (z : V) : (if x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y then 0
      else ∑ p, (raw E a Y x p z)^2) ≤ if z ∈ B then c else 0 := by
    by_cases hz : z ∈ B
    · rw [if_pos hz]
      split
      · exact hc
      rename_i he
      exact D.invalid_cost Y x z he
    rw [if_neg hz]
    by_cases hx : x ∈ Set.range Y
    · simp [hx,invalid_row hx]
    have hgood : x ≠ z ∧ x ∉ Set.range Y ∧ z ∉ Set.range Y := by
      refine ⟨fun e => hz (mem_insert.mpr (Or.inl e.symm)),hx,?_⟩
      rintro ⟨i,rfl⟩
      exact hz (mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
    rw [if_pos hgood]
  refine (sum_le_sum fun z _ => h z).trans ?_
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hb hc
theorem bad :
    (∑ X : Tuple V r, prefixWeight X * ∑ x, ∑ z,
      if x ≠ z ∧ x ∉ Set.range X ∧ z ∉ Set.range X then 0
      else ∑ p, (raw E a X x p z)^2) ≤ (Fintype.card V:ℝ)^5*density E/10^60 := by
  refine (sum_le_sum (s := (univ : Finset (Tuple V r))) fun X _ =>
    mul_le_mul_of_nonneg_left
      (sum_le_sum (s := univ) fun x _ => D.bad_row X x)
      (by unfold prefixWeight; positivity : 0 ≤ prefixWeight X)).trans ?_
  rw [← sum_mul,prefix_total D.fits,one_mul,sum_const,nsmul_eq_mul,card_univ]
  have h := mul_nonneg (pow_nonneg D.npos.le 5) D.density_pos.le
  linarith only [h,mul_le_mul_of_nonneg_right D.small h]
end RawInput
end
end Hexagon.Observe
end
section
namespace Hexagon.Variance
open Finset LowDegree Observe
noncomputable section
lemma total {I : Type} [Fintype I] (w E D C M B : I → ℝ)
    {n θ : ℝ} (hn : 0 < n) (ht : 0 ≤ θ)
    (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, E i ≤ 200*D i + 100/n*C i + M i/10^55 + 4*B i)
    (hd : ∑ i, w i * D i ≤ 1600*(n^5*θ/10^60))
    (hc : ∑ i, w i * C i ≤ n^6*θ/10^60)
    (hm : ∑ i, w i * M i ≤ 2*n^5*θ)
    (hb : ∑ i, w i * B i ≤ n^5*θ/10^60) :
    ∑ i, w i * E i ≤ n^5*θ/10^27 := by
  have hh := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  have he (a : ℝ) (F : I → ℝ) :
      (∑ i, w i * (a*F i)) = a*∑ i, w i * F i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [mul_add,sum_add_distrib,← mul_div_assoc,← sum_div] at hh
  rw [he 200 D,he (100/n) C,he 4 B] at hh
  have hy := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 100/n)
  rw [show 100/n*(n^6*θ/10^60) = 100*(n^5*θ/10^60) by field_simp] at hy
  linarith only [hh,hd,hy,hm,hb,mul_nonneg (pow_nonneg hn.le 5) ht]
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {E : Finset (Tuple V (r+3+2))} {δ : ℝ} {σ ξ ν : Law.Prob V}
lemma room (D : RawInput E δ σ ξ ν) : (r:ℝ)+3 ≤ Fintype.card V/10^60 := by
  have he := D.square
  push_cast at he
  linarith only [he,mul_le_mul_of_nonneg_right D.small D.npos.le,
    sq_nonneg (r:ℝ),Nat.cast_nonneg (α:=ℝ) r,D.npos]
end
end Hexagon.Variance
end
section
namespace Hexagon.Observe
open Finset Equiv Law LowDegree Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {E : Finset (Tuple V (r+3+2))} {δ a b : ℝ} {σ ξ ν : Prob V}
theorem RawInput.of_approximation (D : RawInput E δ σ ξ ν)
    (he : (∑ X : Tuple V r, prefixWeight X * defect (Factor.root (raw E δ X)) a b) ≤
      (Fintype.card V:ℝ)^5*density E/10^27) :
    MatrixInput ν (density E) a b (raw E δ)
      (fun Y => center (Factor.candidate (raw E δ Y) a b))
      (fun X => Factor.root (raw E δ X)) := by
  have hd := D.density_pos
  obtain ⟨hl,hu⟩ := coefficient_bound (raw E δ) (fun X => Factor.root (raw E δ X))
    D.degree D.fits hd.le (fun X => Factor.root_rep _) D.mass_lower D.mass_upper he
  refine Factor.matrix_input _ hd.le (entries E δ) D.squares
    (fun Y => sum_center (array (edges E δ) Y)) ?_ hl hu he
  refine (D.moved ν (Or.inr (Or.inr rfl))).trans ?_
  linarith only [mul_nonneg (pow_nonneg D.npos.le 5) hd.le]
end
end Hexagon.Observe
end
section
namespace Hexagon.Variance
open Finset LowDegree Observe Law Start
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} {E : Finset (Tuple V (r+3+2))} {δ : ℝ} {σ ξ ν : Prob V}
theorem approximation (D : RawInput E δ σ ξ ν) (hs : Expands σ (r+3+1)) :
    ∃ a b : ℝ, (∑ X : Tuple V r, prefixWeight X * defect (Factor.root (raw E δ X)) a b) ≤
      (Fintype.card V:ℝ)^5*density E/10^27 := by
  let G := raw E δ
  let H := fun X : Tuple V r => Factor.root (G X)
  have hi := symm_invariant H
  obtain ⟨a,b,hd⟩ := hi.diagonals
  refine ⟨a,b,total prefixWeight (fun X : Tuple V r => defect (H X) a b)
    (fun X => dist (H X) (symm H X)) (fun X => lines (G X))
    (fun X => kernelMass (G X)) (fun X => bad X (G X))
    D.npos D.density_pos.le (fun _ => by unfold prefixWeight; positivity) ?_ ?_
    D.columns D.mass_upper D.bad⟩
  · intro X
    exact per_prefix hi hd X D.degree (room D) (Factor.root_rep _)
      (sum_center (array (edges E δ) X))
  · exact (variance D.room hs G).trans
      (mul_le_mul_of_nonneg_left (D.moved σ (Or.inl rfl)) (by norm_num))
end
end Hexagon.Variance
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon
open Law LowDegree Start Observe Real
def Matrices : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    (σ ξ ν : Prob V) (E : Finset (Tuple V (r+3+2))) (δ : ℝ),
    Start.Cut σ ξ ν E (δ^10) → RawInput E δ σ ξ ν →
      ∃ (a b : ℝ) (G K : (Fin r → V) → Kernel V) (H : Tuple V r → PairOp V),
        MatrixInput ν (density E) a b G K H
theorem separation (hm : Matrices) : Separation ((10:ℝ)^66) constant := by
  intro V _ _ k n L hn hl hll hk hu
  obtain ⟨r,rfl⟩ : ∃ r, k = r+3+1 := ⟨k-4,by omega⟩
  intro σ ξ ν E cut
  obtain ⟨reg,S,t,h⟩ := Batch.make_set hn hl hll hk hu cut
  rw [tolerance_eq] at cut
  have D := raw_input hn hl hll hk hu rfl reg
  obtain ⟨a,b,G,K,H,hdata⟩ := hm σ ξ ν E _ cut D
  obtain ⟨_,hr,_,hr'⟩ := allowance hn hl hll hk hu
  have hl' : 100000000 ≤ log (Fintype.card V) := hl
  refine relation_atom S hdata D.degree (by linarith only [hl']) (by have := D.room; omega)
    cut.close cut.separate h.h₁ h.θ₀ h.scale h.h₂ h.size h.mean h.low h.high h.labels ?_
  change (((r+3+1:ℕ):ℝ)) ≤ 10^21*log (Fintype.card V) at hr'
  push_cast at hr'
  linarith only [hr',hl']
end Hexagon
end
end BabaiDiameter
namespace BabaiDiameter
section
namespace Hexagon
theorem matrices : Matrices := by
  intro V _ _ r σ ξ ν E δ cut D
  obtain ⟨a,b,h⟩ := Variance.approximation D cut.expands
  exact ⟨a,b,_,_,_,D.of_approximation h⟩
theorem lemma_two : Start.Separation ((10:ℝ)^66) Start.constant := separation matrices
end Hexagon
end
end BabaiDiameter
end
section
namespace BabaiDiameter
namespace Br
open Finset Real Equiv WordBall Law LowDegree Hexagon.Induct Sixteen
open scoped Pointwise
theorem frame_of {V : Type} [Fintype V] [DecidableEq V] {S : Finset (Perm V)}
    (h : exp (exp 100000) ≤ Fintype.card V) (hs : ∀ g ∈ S, g⁻¹ ∈ S) (h9 : Nine S) : Frame S := by
  have h0 : (0 : ℝ) < Fintype.card V := (exp_pos _).trans_le h
  have h1 : exp 100000 ≤ log (Fintype.card V) := (le_log_iff_exp_le h0).mpr h
  have h2 : (100000 : ℝ) ≤ log (log (Fintype.card V)) :=
    (le_log_iff_exp_le ((exp_pos _).trans_le h1)).mpr h1
  have h3 : (100000000 : ℝ) ≤ exp 100000 := by
    have := pow_div_factorial_le_exp (100000 : ℝ) (by norm_num) 2
    norm_num [Nat.factorial] at this
    linarith
  have h4 : (10 : ℝ) ^ 16 ≤ Fintype.card V := by
    have := pow_div_factorial_le_exp (exp 100000) (exp_pos _).le 2
    have h5 : (100000000 : ℝ) ^ 2 ≤ exp 100000 ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2
    have h6 := pow_div_factorial_le_exp (exp 100000) (exp_pos _).le 3
    have h7 : (100000000 : ℝ) ^ 3 ≤ exp 100000 ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
    norm_num [Nat.factorial] at h6
    linarith
  exact ⟨hs, h9, by exact_mod_cast h4, h3.trans h1, h2⟩
end Br
end BabaiDiameter
end

open Finset Real Equiv BabaiDiameter BabaiDiameter.WordBall BabaiDiameter.Hexagon.Induct in
theorem BabaiDiameter.Br.T2_of {C : ℝ} (hc : Initial (10 ^ 66 + 1) C) :
    OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3.H2 := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 10 ^ 67 := ⟨_, rfl⟩
  refine ⟨⌈exp (exp 100000)⌉₊ + N + ⌈C⌉₊ + 1, ?_⟩
  intro V _ _ S R n m hn hR hs h9 hv
  have h := Br.frame_of (Nat.ceil_le.mp (le_trans (by omega) hn)) hs h9
  have h1 : 1 ≤ Fintype.card V := le_trans (by omega) hn
  have hC : C ≤ (⌈exp (exp 100000)⌉₊ + N + ⌈C⌉₊ + 1 : ℕ) :=
    (Nat.le_ceil C).trans (Nat.cast_le.mpr (by omega))
  have hb : (10 ^ 66 + 1 : ℝ) ≤ (⌈exp (exp 100000)⌉₊ + N + ⌈C⌉₊ + 1 : ℕ) := by
    have h2 : ((N : ℕ) : ℝ) ≤ (⌈exp (exp 100000)⌉₊ + N + ⌈C⌉₊ + 1 : ℕ) :=
      Nat.cast_le.mpr (by omega)
    refine le_trans ?_ h2
    rw [hN]
    norm_num
  generalize ⌈exp (exp 100000)⌉₊ + N + ⌈C⌉₊ + 1 = B at hv hC hb ⊢
  obtain ⟨W, hW, hW', hx⟩ := hc S h R hR ((Br.exponent_iff h.pos).mpr (by
    refine le_trans (le_of_eq_of_le (by ring : _ = (10 ^ 66 + 1 : ℝ) * log (Fintype.card V) ^ 2)
      (mul_le_mul_of_nonneg_right hb (sq_nonneg _))) hv))
  refine ⟨W, hW, Br.le_of_log h1 hR (hR.trans hW) hC hW', ?_⟩
  rw [Br.small_iff, Br.ready_iff, Br.base_eq] at hx
  exact hx

theorem OMA.solution :
    OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R3.H2 :=
  BabaiDiameter.Br.T2_of (BabaiDiameter.Hexagon.Start.initial BabaiDiameter.Hexagon.lemma_two
    (lt_add_one _) (by unfold BabaiDiameter.Hexagon.Start.constant; norm_num))

