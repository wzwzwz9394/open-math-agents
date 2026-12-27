import OMAStatements.S_mo_514729
import Mathlib

-- Problem: A recursive overlap construction of finite Bernoulli-sum laws and an entropy-concavity conjecture
-- Credit: @NONO6202 (Codex, gpt-6)
-- Source: Neunhäuserer, arXiv:2609.05546v2, Conjecture 3.1. https://mathoverflow.net/q/514729

/-!
We disprove the conjecture with finite lists of positive integer weights, one
of which is 1. Every coin has the same probability (1+t)/2 of contributing
its weight. The parameter p in the question is (1-t)/2. No random choice
of weights, limiting probability law, or numerical search is needed.

Amir's MathOverflow answer https://mathoverflow.net/a/515134 describes
the weighted-sum formulation. Earlier LTS discussions include vavo's
cyclic and signed-lift ideas (3162817, 3162875) and IvanTrendafilov's
two-copy obstruction (3181839). We use a direct construction with positive
weights. This proof is independent of the reduction tree.

Guide to the argument
* Frame, cost, gain. Work with uniform averages of densities. A fair block
  has density 1 plus a sum of products. The first variation has small
  squared norm. A quadratic variation pairs negatively with the logarithm
  of the fair density. A test against a sum of one-coordinate functions
  certifies a gain for sufficiently many coordinates.
* mid_info, transfer. Encode repeated blocks as ordinary sums in a large
  base. Bound the negative entropy above by recording carries and below
  by scoring each output digit against a reference density. Only a bounded
  final carry remains. Repetition makes the strict gain decisive.
* panel, masks, block. Correlated translations across the coordinates
  isolate the constant and full products. Three independent sets of
  translating coins make the error from their common bias cubic.
* column, wave, zig, actual. Two long binary strings give a triangle.
  A single extra coin creates the two profiles. Four short binary strings
  control the effect of the carries, uniformly in the base.
* not_concave. Choose an even number of coordinates first, then the bit
  length k. The tilt is k^(-5) and the error scale is k^(-11). The final
  choice of a finite repetition count occurs inside transfer.
-/

namespace Overlap

def Target : Prop :=
    ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 → ∀ n : ℕ,
      ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (OMA.S_mo_514729.entropy a n)

end Overlap

noncomputable section
namespace Overlap
open Finset

/- Uniform averages and the Taylor coefficients of a product. -/
abbrev Vec (α : Type) (n : ℕ) := Fin n → α

variable {α β : Type} {n : ℕ}
section
variable [Fintype α] [Fintype β]

def av (f : α → ℝ) : ℝ := (∑ i, f i) / Fintype.card α

lemma av_eq {f g : α → ℝ} (h : ∀ i, f i = g i) : av f = av g := congrArg av (funext h)
lemma av_le {f g : α → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)
lemma av_nn {f : α → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity)

lemma av_const [Nonempty α] (x : ℝ) : av (fun _ : α => x) = x := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by positivity
  simp [av,mul_div_cancel_left₀ _ hc]
lemma av_add (f g : α → ℝ) :
    av (fun i => f i + g i) = av f + av g := by simp [av,sum_add_distrib,add_div]
lemma av_sub (f g : α → ℝ) :
    av (fun i => f i - g i) = av f - av g := by simp [av,sum_sub_distrib,sub_div]
lemma av_neg (f : α → ℝ) :
    av (fun i => -f i) = -av f := by simp [av,sum_neg_distrib,neg_div]
lemma av_mul (x : ℝ) (f : α → ℝ) :
    av (fun i => x * f i) = x * av f := by rw [av, av, ← Finset.mul_sum, mul_div_assoc]
lemma av_mul' (f : α → ℝ) (x : ℝ) :
    av (fun i => f i * x) = av f * x := by simp [av,sum_mul,div_mul_eq_mul_div]
lemma av_div (f : α → ℝ) (x : ℝ) :
    av (fun i => f i / x) = av f / x := by simp only [div_eq_mul_inv,av_mul']
lemma av_abs (f : α → ℝ) : |av f| ≤ av (fun i => |f i|) := by
  rw [av, abs_div,abs_of_nonneg (Nat.cast_nonneg (Fintype.card α) : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)
lemma av_comm (f : α → β → ℝ) :
    av (fun i => av (f i)) = av (fun j => av (fun i => f i j)) := by
  unfold av
  rw [← sum_div,← sum_div,sum_comm]
  ring

lemma av_move (e : α ≃ β) (f : β → ℝ) : av (fun i => f (e i)) = av f := by
  rw [av,av, Fintype.card_congr e, Fintype.sum_equiv e _ f (fun _ => rfl)]
lemma av_pair (f : α × β → ℝ) :
    av f = av (fun i => av (fun j => f (i,j))) := by
  simp only [av,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,← sum_div]
  ring
lemma av_cons (f : Vec α (n+1) → ℝ) :
    av f = av (fun i => av (fun x : Vec α n => f (Fin.cons i x))) := by
  rw [← av_move (Fin.consEquiv (fun _ : Fin (n+1) => α)), av_pair]
  rfl
lemma av_nil (f : Vec α 0 → ℝ) : av f = f (fun i => Fin.elim0 i) :=
  (av_eq (fun i => congrArg f (Subsingleton.elim i (fun j => Fin.elim0 j)))).trans
    (av_const _)
lemma av_CS (f g : α → ℝ) :
    av (fun i => f i * g i) ^ 2 ≤ av (fun i => f i ^ 2) * av (fun i => g i ^ 2) := by
  simp only [av,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ f g) (sq_nonneg _)
lemma av_sq [Nonempty α] (f : α → ℝ) :
    av f ^ 2 ≤ av (fun i => f i ^ 2) := by simpa only [mul_one,one_pow,av_const] using av_CS f (fun _ => 1)

end

structure Jet where
  a : ℝ
  b : ℝ
  c : ℝ

def Jet.eval (u : Jet) (t : ℝ) := u.a + t * u.b + t^2 * u.c
def Jet.mix (u v : Jet) : Jet :=
  ⟨u.a*v.a,u.a*v.b+u.b*v.a,u.a*v.c+u.b*v.b+u.c*v.a⟩
def Jet.plus (u v : Jet) : Jet := ⟨u.a+v.a,u.b+v.b,u.c+v.c⟩
def Jet.scale (u : Jet) (r : ℝ) : Jet := ⟨r*u.a,r*u.b,r*u.c⟩
def Jet.avg [Fintype α] (u : α → Jet) : Jet :=
  ⟨av (fun i => (u i).a),av (fun i => (u i).b),av (fun i => (u i).c)⟩

def liftJ (u : α → Jet) : {n : ℕ} → Vec α n → Jet
  | 0, _ => ⟨1,0,0⟩
  | _ + 1, x => (u (x 0)).mix (liftJ u (fun j => x j.succ))

lemma lift_cons (u : α → Jet) (i : α) (x : Vec α n) :
    liftJ u (Fin.cons i x) = (u i).mix (liftJ u x) := by simp [liftJ]
lemma lift_a (u : α → Jet) (x : Vec α n) :
    (liftJ u x).a = ∏ i, (u (x i)).a := by
  induction n with
  | zero => simp [liftJ]
  | succ n ih => rw [liftJ, Fin.prod_univ_succ, Jet.mix, ih]
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {α : Type} [Fintype α]

def m0 (u : α → Jet) := av fun x => (u x).a ^ 2
def m1 (u : α → Jet) := av fun x => (u x).b ^ 2
def m2 (u : α → Jet) := av fun x => (u x).c ^ 2
def m01 (u : α → Jet) := av fun x => (u x).a * (u x).b
def m02 (u : α → Jet) := av fun x => (u x).a * (u x).c

variable {n : ℕ}

def tensor (u : α → Jet) (n : ℕ) := fun x : Vec α n => liftJ u x

lemma rec_mom (u : α → Jet) (n : ℕ) (hu : m01 u = 0) (hv : m01 (tensor u n) = 0) :
    let v := tensor u n
    let w := tensor u (n+1)
    m0 w = m0 u * m0 v ∧ m01 w = 0 ∧
    m1 w = m0 u * m1 v + m1 u * m0 v ∧
    m02 w = m0 u * m02 v + m02 u * m0 v ∧
    m2 w = m0 u * m2 v + m1 u * m1 v + m2 u * m0 v + 2 * (m02 u * m02 v) := by
  let v := tensor u n
  let w := tensor u (n+1)
  change m01 v = 0 at hv
  unfold m01 at hu hv
  have am (f : Jet → ℝ) : av (fun x => f (w x)) =
      av (fun i => av (fun x => f ((u i).mix (v x)))) := by
    rw [av_cons]
    simp only [w, v, tensor, lift_cons]
  have h₀ : m0 w = m0 u * m0 v := by
    unfold m0
    rw [am (fun x => x.a ^ 2)]
    simp only [Jet.mix,mul_pow,av_mul,av_mul']
  have h₁ : m01 w = 0 := by
    unfold m01
    rw [am (fun x => x.a * x.b)]
    have e (x y : Jet) : (x.mix y).a * (x.mix y).b =
        x.a^2 * (y.a*y.b) + (x.a*x.b) * y.a^2 := by unfold Jet.mix; ring
    simp only [e,av_add,av_mul,av_mul']
    rw [hu,hv]; ring
  have h₂ : m1 w = m0 u * m1 v + m1 u * m0 v := by
    unfold m0 m1
    rw [am (fun x => x.b ^ 2)]
    have e (x y : Jet) : (x.mix y).b^2 =
        x.a^2*y.b^2+x.b^2*y.a^2 + 2*((x.a*x.b)*(y.a*y.b)) := by unfold Jet.mix; ring
    simp only [e,av_add,av_mul,av_mul']
    rw [hu,hv]; ring
  have h₃ : m02 w = m0 u * m02 v + m02 u * m0 v := by
    unfold m0 m02
    rw [am (fun x => x.a * x.c)]
    have e (x y : Jet) : (x.mix y).a * (x.mix y).c =
        x.a^2 * (y.a*y.c) + (x.a*x.c) * y.a^2 + (x.a*x.b) * (y.a*y.b) := by unfold Jet.mix; ring
    simp only [e,av_add,av_mul,av_mul']
    rw [hu,hv]; ring
  refine ⟨h₀,h₁,h₂,h₃,?_⟩
  change m2 w = m0 u * m2 v + m1 u * m1 v + m2 u * m0 v + 2 * (m02 u * m02 v)
  unfold m0 m1 m2 m02
  rw [am (fun x => x.c ^ 2)]
  have e (x y : Jet) : (x.mix y).c^2 =
      x.a^2*y.c^2 + x.b^2*y.b^2 + x.c^2*y.a^2 +
      2 * ((x.a*x.c)*(y.a*y.c)) + 2 * ((x.a*x.b)*(y.b*y.c)) +
      2 * ((x.b*x.c)*(y.a*y.b)) := by unfold Jet.mix; ring
  simp only [e,av_add,av_mul,av_mul']
  rw [hu,hv]; ring

lemma mom_exact (u : α → Jet) (d f g h : ℝ) (hu : m01 u = 0)
    (ha : m0 u = d) (hb : m1 u = d*f) (he : m02 u = d*g) (hc : m2 u = d*h) (n : ℕ) :
    let v := tensor u n
    m0 v = d^n ∧ m01 v = 0 ∧ m1 v = d^n*(n*f) ∧ m02 v = d^n*(n*g) ∧
    m2 v = d^n*(n*h + (n:ℝ)*(n-1)*(f^2/2+g^2)) := by
  induction n with
  | zero =>
    simp [tensor,m0,m01,m1,m02,m2,av_nil,liftJ]
  | succ n ih =>
    obtain ⟨i0,i01,i1,i02,i2⟩ := ih
    obtain ⟨t0,t01,t1,t02,t2⟩ := rec_mom u n hu i01
    dsimp only
    refine ⟨?_,t01,?_,?_,?_⟩
    all_goals
      simp only [t0,t1,t02,t2,i0,i1,i02,i2,ha,hb,he,hc,Nat.cast_add,Nat.cast_one,pow_succ]
      ring

variable [Nonempty α]
lemma av_bound {A : ℝ} {f : α → ℝ} (h : ∀ x, f x ≤ A) : av f ≤ A :=
  (av_le (g := fun _ => A) h).trans_eq (av_const A)
lemma av_abs_bound {A : ℝ} {f : α → ℝ} (h : ∀ x, |f x| ≤ A) : |av f| ≤ A :=
  (av_abs f).trans (av_bound h)

lemma mom_est (u : α → Jet) {d C : ℝ} (hu : m01 u = 0)
    (ha : m0 u = d) (hd : 1/4 ≤ d) (hC : 1 ≤ C)
    (hb : ∀ x, |(u x).b| ≤ C) (hc : ∀ x, |(u x).c| ≤ C) (hn : 1 ≤ n) :
    let v := tensor u n
    m0 v = d^n ∧ m1 v ≤ d^n*(4*C^2*n) ∧ m2 v ≤ d^n*(16*C^4*(n:ℝ)^2) := by
  have dp : 0 < d := by linarith
  let f := m1 u / d
  let g := m02 u / d
  let h := m2 u / d
  have F : m1 u = d*f := (mul_div_cancel₀ _ dp.ne').symm
  have G : m02 u = d*g := (mul_div_cancel₀ _ dp.ne').symm
  have H : m2 u = d*h := (mul_div_cancel₀ _ dp.ne').symm
  obtain ⟨i0,_,i1,_,i2⟩ := mom_exact u d f g h hu ha F G H n
  have f0 : 0 ≤ f := div_nonneg (av_nn fun _ => sq_nonneg _) dp.le
  have f1 : f ≤ 4*C^2 := by
    apply (div_le_iff₀ dp).mpr
    apply (av_bound (f := fun x => (u x).b ^ 2) (A := C^2)
      (fun x => by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)).trans
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg C)]
  have h1 : h ≤ 4*C^2 := by
    apply (div_le_iff₀ dp).mpr
    apply (av_bound (f := fun x => (u x).c ^ 2) (A := C^2)
      (fun x => by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc x) 2)).trans
    nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg C)]
  have g1 : g^2 ≤ h := by
    have q : m02 u ^ 2 ≤ m0 u * m2 u := av_CS _ _
    rw [G,ha,H,mul_pow,← mul_assoc,← sq] at q
    exact le_of_mul_le_mul_left q (pow_pos dp 2)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨i0,i1.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity)),
    i2.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  · rw [mul_comm]; gcongr
  · have C2 : C^2 ≤ C^4 := by nlinarith [show 1 ≤ C^2 by nlinarith, sq_nonneg (C^2-1)]
    have b1 : f^2/2+g^2 ≤ 12*C^4 := by
      nlinarith [pow_le_pow_left₀ f0 f1 2]
    have b2 := mul_le_mul_of_nonneg_left b1
      (show 0 ≤ (n:ℝ)*(n-1) from mul_nonneg (by positivity) (sub_nonneg.mpr n1))
    nlinarith [mul_le_mul_of_nonneg_left (show h ≤ 4*C^4 by linarith) (show (0:ℝ) ≤ n by positivity),
       mul_nonneg (show (0:ℝ) ≤ n by positivity) (show 0 ≤ C^4 by positivity)]
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {α : Type} [Fintype α] {C : ℝ} {n : ℕ}

structure Frame (α : Type) [Fintype α] (C : ℝ) where
  u : Fin 4 → α → Jet
  v : Fin 4 → α → Jet
  d : ℝ
  hd : 1/4 ≤ d
  hd' : d ≤ 1
  hC : 1 ≤ C
  ua : ∀ j i, (u j i).a = 1
  ub : ∀ j i, |(u j i).b| ≤ 1
  uc : ∀ j i, |(u j i).c| ≤ C
  cancel : ∀ i, av (fun j => (u j i).b) = 0
  va : ∀ j i, |(v j i).a| ≤ 1
  vb : ∀ j i, |(v j i).b| ≤ C
  vc : ∀ j i, |(v j i).c| ≤ C
  small : ∀ i, av (fun j => |(v j i).a|) ≤ 9/10
  norm : ∀ j, m0 (v j) = d
  orth : ∀ j, m01 (v j) = 0
  sep : ∀ j, j ≠ 0 → |av (fun i => (v 0 i).a * (v j i).a)| ≤ 3/4*d
  signal : 1/16 ≤ av (fun i => (u 1 i).b * (v 0 i).a ^ 2)
  flip : α ≃ α
  pos : ∀ j i, u j (flip i) = u j i
  neg : ∀ j i, v j (flip i) = (v j i).scale (-1)

def groupJ (u : Fin 4 → α → Jet) (x : Vec α n) :=
  Jet.avg (fun j => liftJ (u j) x)
def Frame.low (F : Frame α C) (x : Vec α n) := groupJ F.u x
def Frame.high (F : Frame α C) (x : Vec α n) := groupJ F.v x
def Frame.prof (F : Frame α C) (x : Vec α n) := (F.low x).plus (F.high x)
def Frame.test (F : Frame α C) (x : Vec α n) := ∑ i, (F.u 1 (x i)).b

lemma av_four (f : Fin 4 → ℝ) : av f = (f 0 + f 1 + f 2 + f 3)/4 := by
  simp [av,Fin.sum_univ_succ]
  ring

namespace Frame
variable (F : Frame α C)
lemma high_mom [Nonempty α] (hn : 1 ≤ n) :
    m0 (F.high (n := n)) ≤ F.d^n ∧
    m1 (F.high (n := n)) ≤ F.d^n*(4*C^2*n) ∧
    m2 (F.high (n := n)) ≤ F.d^n*(16*C^4*(n:ℝ)^2) := by
  have h j := mom_est (F.v j) (F.orth j) (F.norm j) F.hd F.hC (F.vb j) (F.vc j) hn
  have aux (p : Jet → ℝ) (b : ℝ)
      (bound : ∀ j, av (fun x : Vec α n => p (liftJ (F.v j) x)^2) ≤ b) :
      av (fun x : Vec α n => av (fun j => p (liftJ (F.v j) x)) ^ 2) ≤ b := by
    refine le_trans (av_le fun x => av_sq (fun j => p (liftJ (F.v j) x))) ?_
    rw [av_comm]
    exact av_bound bound
  exact ⟨aux Jet.a _ (fun j => (h j).1.le),
    aux Jet.b _ (fun j => (h j).2.1), aux Jet.c _ (fun j => (h j).2.2)⟩

lemma high_small (x : Vec α (n+1)) : |(F.high x).a| ≤ 9/10 := by
  change |av (fun j => (liftJ (F.v j) x).a)| ≤ _
  refine (av_abs _).trans ((av_le ?_).trans (F.small (x 0)))
  intro j
  rw [lift_a,Fin.prod_univ_succ,abs_mul,Finset.abs_prod]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => F.va _ _))

lemma low_calc (j : Fin 4) (x : Vec α n) :
    (liftJ (F.u j) x).a = 1 ∧ (liftJ (F.u j) x).b = ∑ i, (F.u j (x i)).b ∧
    (∑ i, (F.u j (x i)).b)^2 / 2 - (C+1)*n ≤ (liftJ (F.u j) x).c := by
  induction n with
  | zero => simp [liftJ]
  | succ n ih =>
    let y := fun i : Fin n => x i.succ
    obtain ⟨a,b,c⟩ := ih y
    dsimp [y] at a b c
    rw [Fin.sum_univ_succ, liftJ]
    simp only [Jet.mix,F.ua, a,b,one_mul,mul_one,Nat.cast_add,Nat.cast_one]
    have d := (abs_le.mp (F.uc j (x 0))).1
    have e := (sq_le_sq.mpr (by simpa using F.ub j (x 0) : |(F.u j (x 0)).b| ≤ |(1:ℝ)|))
    refine ⟨trivial,add_comm _ _,?_⟩
    nlinarith

lemma low_main (x : Vec α n) :
    (F.low x).a = 1 ∧ (F.low x).b = 0 ∧ F.test x ^ 2 / 8 - (C+1)*n ≤ (F.low x).c := by
  have q := F.low_calc (n := n)
  refine ⟨(av_eq (fun j => (q j x).1)).trans (av_const _),?_,?_⟩
  · change av (fun j => (liftJ (F.u j) x).b) = 0
    rw [av_eq (fun j => (q j x).2.1)]
    unfold av
    rw [sum_comm]
    have hx (i : Fin n) : (∑ j, (F.u j (x i)).b) = 0 := by
      simpa [av] using F.cancel (x i)
    simp only [hx,sum_const_zero,zero_div]
  · change _ ≤ av (fun j => (liftJ (F.u j) x).c)
    rw [av_four]
    unfold test
    linarith only [(q 0 x).2.2,(q 1 x).2.2,(q 2 x).2.2,(q 3 x).2.2,
      sq_nonneg (∑ i, (F.u 0 (x i)).b),sq_nonneg (∑ i, (F.u 2 (x i)).b),
      sq_nonneg (∑ i, (F.u 3 (x i)).b)]

def togg (n : ℕ) : Equiv.Perm (Vec α (n+1)) where
  toFun x := Fin.cons (F.flip (x 0)) (fun i => x i.succ)
  invFun x := Fin.cons (F.flip.symm (x 0)) (fun i => x i.succ)
  left_inv x := by funext i; cases i using Fin.cases <;> simp
  right_inv x := by funext i; cases i using Fin.cases <;> simp

lemma toggle (x : Vec α (n+1)) : F.low (F.togg n x) = F.low x ∧
    F.high (F.togg n x) = (F.high x).scale (-1) := by
  have e (j : Fin 4) :
      liftJ (F.u j) (F.togg n x) = liftJ (F.u j) x := by
    change liftJ _ (Fin.cons _ _) = _
    rw [lift_cons,F.pos,liftJ]
  have f (j : Fin 4) :
      liftJ (F.v j) (F.togg n x) = (liftJ (F.v j) x).scale (-1) := by
    change liftJ _ (Fin.cons _ _) = _
    rw [lift_cons,F.neg,liftJ]
    simp [Jet.mix,Jet.scale,add_comm,add_assoc]
  simp only [low, high, groupJ, Jet.avg, e,f,Jet.scale,av_mul,true_and]

end Frame
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {α : Type} [Fintype α] {n : ℕ} {C : ℝ}

def pureT (p : α → ℝ) (x : Vec α n) := ∏ i, p (x i)
lemma av_pure (p : α → ℝ) (n : ℕ) :
    av (pureT p (n := n)) = (av p)^n := by
  induction n with
  | zero => simp [av_nil,pureT]
  | succ n ih =>
    rw [av_cons]
    have eq (i : α) (x : Vec α n) : pureT p (Fin.cons i x) = p i * pureT p x := by
      simp [pureT,Fin.prod_univ_succ]
    simp only [eq,av_mul,av_mul',ih,pow_succ']

lemma av_mark (p r : α → ℝ) (n : ℕ) :
    av (fun x : Vec α (n+1) => (∑ i, r (x i)) * pureT p x) =
      (n+1:ℝ) * av (fun i => r i * p i) * (av p)^n := by
  have eq (m : ℕ) (i : α) (x : Vec α m) :
      (∑ k, r ((Fin.cons i x : Vec α (m+1)) k)) * pureT p (Fin.cons i x) =
      (r i*p i)*pureT p x + p i*((∑ k, r (x k))*pureT p x) := by
    simp [pureT,Fin.prod_univ_succ,Fin.sum_univ_succ]
    ring
  induction n with
  | zero =>
    rw [av_cons]
    simp [av_nil,pureT]
  | succ n ih =>
    rw [av_cons]
    simp only [eq,av_add,av_mul,av_mul',av_pure,ih,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

namespace Frame
variable (F : Frame α C)
def ip (j : Fin 4) := av (fun i => (F.v 0 i).a * (F.v j i).a)
def probe (j : Fin 4) := av (fun i => (F.u 1 i).b * ((F.v 0 i).a * (F.v j i).a))

lemma marked (n : ℕ) :
    av (fun x : Vec α (n+1) =>
      (F.test x * (F.high x).a) * (liftJ (F.v 0) x).a) =
      (n+1:ℝ) * av (fun j => F.probe j * F.ip j ^ n) := by
  let p := fun j i => (F.v 0 i).a * (F.v j i).a
  let w := fun i => (F.u 1 i).b
  have eq (x : Vec α (n+1)) : (F.test x * (F.high x).a) * (liftJ (F.v 0) x).a =
      av (fun j => (∑ i, w (x i)) * pureT (p j) x) := by
    simp only [test,high,groupJ,Jet.avg,lift_a,pureT,p,w,prod_mul_distrib,av_mul]
    ring
  rw [av_eq eq, av_comm]
  rw [← av_mul]
  refine av_eq fun j => ?_
  rw [av_mark (p j) w n,mul_assoc]
  rfl

variable [Nonempty α]
lemma probe_off (j : Fin 4) (hj : j ≠ 0) (n : ℕ) :
    -((3/4)^n * F.d^n) ≤ F.probe j * F.ip j ^ n := by
  have hp : |F.probe j| ≤ 1 := by
    apply av_abs_bound
    intro i
    rw [abs_mul,abs_mul]
    exact mul_le_one₀ (F.ub _ _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_le_one₀ (F.va _ _) (abs_nonneg _) (F.va _ _))
  apply (abs_le.mp _).1
  rw [abs_mul, abs_pow, ← mul_pow]
  exact (mul_le_of_le_one_left (by positivity) hp).trans
    (pow_le_pow_left₀ (abs_nonneg _) (F.sep j hj) n)

lemma marked_lb (n : ℕ) (hn : (3/4:ℝ)^n ≤ 1/96) :
    (n+1:ℝ) * F.d^(n+1)/128 ≤
    av (fun x : Vec α (n+1) =>
      (F.test x * (F.high x).a) * (liftJ (F.v 0) x).a) := by
  rw [F.marked,div_eq_mul_inv,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [av_four]
  have q0 : F.ip 0 = F.d := by simpa [m0,ip,sq] using F.norm 0
  have q : 1/16 ≤ F.probe 0 := by simpa [probe,sq] using F.signal
  rw [q0,pow_succ]
  have dp : 0 < F.d := by linarith [F.hd]
  linarith only [F.probe_off 1 (by decide) n,F.probe_off 2 (by decide) n,
    F.probe_off 3 (by decide) n,mul_le_mul_of_nonneg_right q (pow_nonneg dp.le n),
    mul_le_mul_of_nonneg_right hn (pow_nonneg dp.le n),
    mul_le_mul_of_nonneg_left F.hd' (pow_nonneg dp.le n)]

lemma test_bound (n : ℕ) (hn : (3/4:ℝ)^n ≤ 1/96) :
    ((n:ℝ)+1)^2 * F.d^(n+1)/16384 ≤
      av (fun x : Vec α (n+1) => (F.test x * (F.high x).a)^2) := by
  have dp : 0 < F.d := by linarith [F.hd]
  have h := le_trans (pow_le_pow_left₀ (by positivity) (F.marked_lb n hn) 2)
    (av_CS (fun x => F.test x * (F.high x).a) (fun x => (liftJ (F.v 0) x).a))
  have q := (mom_est (F.v 0) (F.orth 0) (F.norm 0) F.hd F.hC (F.vb 0) (F.vc 0)
    (show 1 ≤ n+1 by omega)).1
  unfold m0 tensor at q
  rw [q] at h
  apply le_of_mul_le_mul_right _ (pow_pos dp (n+1))
  convert h using 1
  ring

end Frame
end Overlap
end

noncomputable section
namespace Overlap
open Finset

def cost (p : Jet) := 2*p.c * Real.log p.a + 40*p.b^2

lemma log_small {x : ℝ} (hx : |x| ≤ 9/10) :
    |Real.log (1+x)| ≤ 10*|x| := by
  have b := abs_le.mp hx
  have p : 0 < 1+x := by linarith
  apply abs_le.mpr
  constructor
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
    rw [Real.log_inv] at h
    have k : (1+x)⁻¹ ≤ 1+10*|x| := by
      apply (inv_le_iff_one_le_mul₀ p).mpr
      nlinarith [neg_le_abs x,mul_le_mul_of_nonneg_right b.1 (abs_nonneg x)]
    linarith
  · linarith [Real.log_le_sub_one_of_pos p,le_abs_self x,abs_nonneg x]

lemma cost_high (N v w z : ℝ) (h : |v| ≤ 9/10) (hp : 0 < N) :
    2*z*Real.log (1+v)+40*w^2 ≤
      (100*N)*v^2 + z^2/N + 40*w^2 := by
  have b : 2*z*Real.log (1+v) ≤ 20*|z| * |v| := by
    have c := le_abs_self (2*z*Real.log (1+v))
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at c
    nlinarith [mul_le_mul_of_nonneg_left (log_small h) (abs_nonneg z)]
  have d : 20*|z| * |v| - (100*N)*v^2 ≤ z^2/N := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [sq_nonneg (10*N*|v|-|z|),sq_abs z,
      congrArg (fun u => N^2 * u) (sq_abs v)]
  linarith

lemma cost_low (C N l v x : ℝ) (hC : 1 ≤ C) (hp : 0 < N)
    (hl : x^2/8 - (C+1)*N ≤ l) (h : |v| ≤ 9/10) :
    l*Real.log (1+v)+l*Real.log (1-v) ≤
      -(x*v)^2/8 + (10*(C+1)*N)*v^2 := by
  have hb := abs_le.mp h
  rw [← mul_add,← Real.log_mul (by linarith : 1+v ≠ 0) (by linarith : 1-v ≠ 0),
     show (1+v)*(1-v) = 1+ -v^2 by ring]
  have e : |(-v^2)| ≤ (9:ℝ)/10 := by
    rw [abs_neg,abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have d := (abs_le.mp (log_small e)).1
  rw [abs_neg,abs_of_nonneg (sq_nonneg _)] at d
  have u : Real.log (1+ -v^2) ≤ -v^2 := by
    linarith [Real.log_le_sub_one_of_pos
      (show 0 < 1+ -v^2 from by linarith [(abs_le.mp e).1])]
  have t : Real.log (1+ -v^2) ≤ 0 := by nlinarith
  linarith only [mul_le_mul_of_nonpos_right hl t,
    mul_le_mul_of_nonneg_left u (sq_nonneg x),
    mul_le_mul_of_nonneg_left d (show 0 ≤ (C+1)*N by positivity),show (x*v)^2=x^2*v^2 by ring]

def bigC (C : ℝ) := (10*(C+1)+100) + 16*C^4 + 160*C^2 + 1

lemma cost_pair (C N x : ℝ) (p q : Jet) (hc : 1 ≤ C) (hn : 0 < N)
    (a : p.a = 1) (b : p.b = 0) (c : x^2/8-(C+1)*N ≤ p.c) (d : |q.a| ≤ 9/10) :
    (cost (p.plus q) + cost (p.plus (q.scale (-1))))/2 ≤
      -((x*q.a)^2)/8 + ((10*(C+1)+100)*N)*q.a^2 + q.c^2/N + 40*q.b^2 := by
  simp only [cost,Jet.plus,Jet.scale,a,b,zero_add,neg_one_mul,← sub_eq_add_neg, zero_sub,neg_sq]
  have h := cost_high N q.a q.b q.c d hn
  have k := cost_high N (-q.a) q.b (-q.c) (by rwa [abs_neg]) hn
  rw [neg_sq, neg_sq, ← sub_eq_add_neg] at k
  linarith only [h,k,cost_low C N p.c q.a x hc hn c d]

namespace Frame
variable {α : Type} [Fintype α] [Nonempty α] {C : ℝ} (F : Frame α C)
lemma curve (n : ℕ) (hn : (3/4:ℝ)^n ≤ 1/96)
    (hC : bigC C * 131072 ≤ (n:ℝ)+1) :
    av (fun x : Vec α (n+1) => cost (F.prof x)) ≤ -(1/4:ℝ)^(n+1) := by
  let N : ℝ := n+1
  have np : 0 < N := by unfold N; positivity
  let A := (10*(C+1)+100)*N
  let v := F.high (n := n+1)
  let f := fun x : Vec α (n+1) => cost (F.prof x)
  have pt (x : Vec α (n+1)) :
      (f x + f (F.togg n x))/2 ≤
       -(F.test x * (v x).a)^2/8 + A * (v x).a^2 + (v x).c^2/N + 40 * (v x).b^2 := by
    obtain ⟨a,b,c⟩ := F.low_main x
    simp only [Nat.cast_add,Nat.cast_one] at c
    dsimp [f,prof]
    rw [(F.toggle x).1,(F.toggle x).2]
    exact cost_pair C N (F.test x) _ _ F.hC np a b c (F.high_small x)
  have u := av_le pt
  rw [av_div,av_add,av_move,show (av f+av f)/2=av f by ring] at u
  simp only [av_add,av_mul,av_div,av_neg] at u
  obtain ⟨i0,i1,i2⟩ := F.high_mom (n := n+1) (by omega)
  simp only [Nat.cast_add,Nat.cast_one] at i1 i2
  have Ap : 0 ≤ A := by unfold A; have := F.hC; positivity
  have dp : 0 < F.d := by linarith [F.hd]
  let d := F.d^(n+1)
  have t0 : A * av (fun x => (v x).a ^ 2) ≤ A*d := mul_le_mul_of_nonneg_left i0 Ap
  have t1 : av (fun x => (v x).b^2) ≤ d*(4*C^2*N) := i1
  have t2 : av (fun x => (v x).c^2) / N ≤ d*(16*C^4*N) := by
    apply (div_le_iff₀ np).mpr
    exact i2.trans_eq (by change d*(16*C^4*N^2) = _; ring)
  have z : N^2*d / 16384 ≤ av (fun x => (F.test x * (v x).a)^2) := F.test_bound n hn
  have t : av f ≤ d*N*(bigC C-1-N/131072) := by
    unfold A at t0 u
    unfold bigC
    linarith only [t0,t1,t2,z,u]
  have r : av f ≤ d * N * (-1) :=
    t.trans (mul_le_mul_of_nonneg_left (by unfold N; linarith only [hC]) (by unfold d; positivity))
  have b : (1/4:ℝ)^(n+1) ≤ d := pow_le_pow_left₀ (by norm_num) F.hd _
  have w : 1 ≤ N := by unfold N; simp
  change av f ≤ _
  linarith [le_mul_of_one_le_right (show 0 ≤ d by unfold d; positivity) w]

end Frame
end Overlap
end

noncomputable section
namespace Overlap
open Finset

/-- A uniform error estimate up to degree two. -/
structure Step (t ε : ℝ) : Prop where
  ht : |t| ≤ 1
  he : |t|^3 ≤ ε
  hs : ε ≤ 1

lemma Step.nn {t ε : ℝ} (r : Step t ε) : 0 ≤ ε :=
  le_trans (by positivity) r.he

structure Near (t ε C x : ℝ) (p : Jet) : Prop where
  one : 1 ≤ C
  a : |p.a| ≤ C
  b : |p.b| ≤ C
  c : |p.c| ≤ C
  err : |x - p.eval t| ≤ C * ε

namespace Near
variable {t ε C D x y : ℝ} {p q : Jet}

lemma up (h : Near t ε C x p) (r : Step t ε) (e : C ≤ D) : Near t ε D x p :=
  ⟨h.one.trans e,h.a.trans e,h.b.trans e,h.c.trans e,h.err.trans
    (mul_le_mul_of_nonneg_right e r.nn)⟩

lemma pure (r : Step t ε) {z : ℝ} (h : |z| ≤ 1) :
    Near t ε 1 z ⟨z,0,0⟩ := by
  have := r.nn
  exact ⟨le_rfl,h,by simp,by simp, by simpa [Jet.eval]⟩

lemma plus (h : Near t ε C x p) (g : Near t ε D y q) :
    Near t ε (C+D) (x+y) (p.plus q) := by
  refine ⟨by linarith [h.one,g.one], (abs_add_le _ _).trans (add_le_add h.a g.a),
    (abs_add_le _ _).trans (add_le_add h.b g.b), (abs_add_le _ _).trans (add_le_add h.c g.c),?_⟩
  rw [show x+y-(p.plus q).eval t = (x-p.eval t)+(y-q.eval t) by
        simp only [Jet.eval,Jet.plus]; ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.err g.err)

lemma eval_le (h : Near t ε C x p) (r : Step t ε) : |p.eval t| ≤ 3*C := by
  have hb : |t*p.b| ≤ C := by rw [abs_mul]; exact (mul_le_of_le_one_left
    (abs_nonneg _) r.ht).trans h.b
  have hc : |t^2*p.c| ≤ C := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) r.ht)).trans h.c
  unfold Jet.eval
  exact (abs_add_le _ _).trans (by linarith [abs_add_le p.a (t*p.b),h.a])

lemma abs_le (h : Near t ε C x p) (r : Step t ε) : |x| ≤ 4*C := by
  have hc : 0 ≤ C := by linarith [h.one]
  have z := abs_add_le (x-p.eval t) (p.eval t)
  rw [sub_add_cancel] at z
  linarith [h.eval_le r,h.err,mul_le_of_le_one_right hc r.hs]

lemma mix (h : Near t ε C x p) (g : Near t ε D y q) (r : Step t ε) :
    Near t ε (10*C*D) (x*y) (p.mix q) := by
  have hc : 0 ≤ C := by linarith [h.one]
  have hd : 0 ≤ D := by linarith [g.one]
  have he := r.nn
  have cd : 1 ≤ C*D := one_le_mul_of_one_le_of_one_le h.one g.one
  have m {a b : ℝ} (u : |a| ≤ C) (v : |b| ≤ D) : |a*b| ≤ C*D := by
    rw [abs_mul]; exact mul_le_mul u v (abs_nonneg _) hc
  have w := (abs_add_le _ _).trans (add_le_add (m h.a g.b) (m h.b g.a))
  have k := (abs_add_le _ _).trans (add_le_add (m h.a g.c) (m h.b g.b))
  have l := (abs_add_le _ _).trans (add_le_add k (m h.c g.a))
  refine ⟨by linarith, (m h.a g.a).trans (by linarith), w.trans (by linarith), l.trans (by linarith),?_⟩
  have h₁ : |(x-p.eval t)*y| ≤ C*ε*(4*D) := by
    rw [abs_mul]; gcongr
    · exact h.err
    · exact g.abs_le r
  have h₂ : |p.eval t*(y-q.eval t)| ≤ 3*C*(D*ε) := by
    rw [abs_mul]; gcongr
    · exact h.eval_le r
    · exact g.err
  have h₃ : |p.b*q.c+p.c*q.b+t*(p.c*q.c)| ≤ C*D+C*D+C*D := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (m h.b g.c) (m h.c g.b))) ?_)
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) r.ht).trans (m h.c g.c)
  have h₄ : |t^3*(p.b*q.c+p.c*q.b+t*(p.c*q.c))| ≤ ε*(C*D+C*D+C*D) := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul r.he h₃ (abs_nonneg _) r.nn
  rw [show x*y - (p.mix q).eval t = (x-p.eval t)*y + p.eval t*(y-q.eval t)
        + t^3*(p.b*q.c+p.c*q.b+t*(p.c*q.c)) by simp only [Jet.mix,Jet.eval]; ring]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₄).trans ?_)
  exact le_of_eq (by ring)

lemma pert (h : Near t ε C x p) (e : |y-x| ≤ D*ε) (hd : 0 ≤ D) :
    Near t ε (C+D) y p := by
  have u := le_add_of_nonneg_right hd (a := C)
  refine ⟨h.one.trans u,h.a.trans u,h.b.trans u,h.c.trans u,?_⟩
  have q := (abs_add_le _ _).trans (add_le_add e h.err)
  rw [sub_add_sub_cancel,← add_mul,add_comm D C] at q
  exact q

lemma avg {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ} {j : α → Jet}
    (h : ∀ i, Near t ε C (f i) (j i)) : Near t ε C (av f) (Jet.avg j) := by
  let i := Classical.arbitrary α
  refine ⟨(h i).one,av_abs_bound (fun i => (h i).a),av_abs_bound (fun i => (h i).b),
    av_abs_bound (fun i => (h i).c),?_⟩
  have e := av_abs_bound (f := fun i => f i - (j i).eval t) (fun i => (h i).err)
  simp only [Jet.eval,av_sub,av_add,av_mul] at e
  exact e

lemma dist (h : Near t ε C x p) :
    |x - p.a - t*p.b| ≤ C*(ε+t^2) := by
  rw [show x-p.a-t*p.b = x-p.eval t + t^2*p.c by unfold Jet.eval; ring,mul_add]
  apply (abs_add_le _ _).trans
  apply add_le_add h.err
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm C]
  exact mul_le_mul_of_nonneg_left h.c (sq_nonneg _)

end Near
end Overlap
end

noncomputable section
namespace Overlap
open Finset

/-- Pointwise entropy comparisons. The subtracted linear term integrates to
a constant. The one-sided log estimate gives enough margin for the construction. -/
def phi (x : ℝ) := x * Real.log x - x
def loss (C : ℝ) := 100*C^2

lemma phi_lo {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    phi a + (x-a)*Real.log a ≤ phi x := by
  unfold phi
  rcases hx.eq_or_lt with rfl|hp
  · linarith
  have h := Real.log_le_sub_one_of_pos (div_pos ha hp)
  rw [Real.log_div ha.ne' hp.ne'] at h
  have e := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at e
  linarith

lemma phi_hi {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    phi x ≤ phi a + (x-a)*Real.log a + (x-a)^2/a := by
  unfold phi
  rcases hx.eq_or_lt with rfl|hp
  · have h : (0-a)^2/a = a := by field_simp; ring
    linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hp ha)
  rw [Real.log_div hp.ne' ha.ne'] at h
  have e := mul_le_mul_of_nonneg_right h hp.le
  have r : (x/a-1)*x = (x-a)^2/a+(x-a) := by field_simp; ring
  rw [r] at e
  linarith

variable {x t ε C : ℝ} {u : Jet}
lemma control_log (h : |u.a-1| ≤ 9/10) : |Real.log u.a| ≤ 10 := by
  have e := log_small h
  rw [show 1+(u.a-1)=u.a by ring] at e
  linarith

lemma near_cost_hi (h : |u.a-1| ≤ 9/10) (hx : 0 ≤ x)
    (r : Step t ε) (p : Near t ε C x u) :
    phi x ≤ phi u.a + t*(u.b*Real.log u.a) + t^2/2*cost u + loss C*ε := by
  have d : 1/10 ≤ u.a := by linarith [(abs_le.mp h).1]
  have a := phi_hi hx (by linarith : 0 < u.a)
  have b := (abs_le.mp ((abs_mul (x-u.eval t) (Real.log u.a)).le.trans
    (mul_le_mul p.err (control_log h) (abs_nonneg _) (by nlinarith [r.nn,p.one])))).2
  unfold Jet.eval at b
  have q : (x-u.a)^2/u.a ≤ 10*(x-u.a)^2 := by
    apply (div_le_iff₀ (by linarith : 0 < u.a)).mpr
    nlinarith [mul_le_mul_of_nonneg_left d (sq_nonneg (x-u.a))]
  have h1 : (ε+t^2)^2 ≤ 4*ε := by
    have w : t^4 ≤ ε := by
      have e := (mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) 3) r.ht).trans r.he
      rw [← pow_succ,← abs_pow,abs_of_nonneg (show 0 ≤ t^(3+1) by norm_num; positivity)] at e
      exact e
    nlinarith [sq_nonneg (ε-t^2),mul_le_mul_of_nonneg_left r.hs r.nn]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) p.dist 2
  rw [sq_abs,mul_pow] at h2
  have h3 : (x-u.a)^2 ≤ 2*t^2*u.b^2 + 8*C^2*ε := by
    nlinarith [sq_nonneg (x-u.a-2*(t*u.b)),mul_le_mul_of_nonneg_left h1 (sq_nonneg C)]
  have h4 := mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith [p.one]) r.nn
  unfold cost loss
  linarith only [a,b,q,h3,h4,mul_nonneg (sq_nonneg C) r.nn]

def Jet.Pay (j : Jet) (t : ℝ) := phi j.a + t*(j.b*Real.log j.a) + t^2/2*cost j

variable {α : Type} [Fintype α] [Nonempty α]
lemma gain {n : ℕ} (F : Frame α C) (hn : (3/4:ℝ)^n ≤ 1/96)
    (hC : bigC C * 131072 ≤ (n:ℝ)+1) (t : ℝ) :
    av (fun x : Vec α (n+1) => (F.prof x).Pay t) +
    av (fun x : Vec α (n+1) => (F.prof x).Pay (-t)) ≤
    2*av (fun x : Vec α (n+1) => phi (F.prof x).a) - t^2*(1/4)^(n+1) := by
  simp only [Jet.Pay,av_add,av_mul,neg_sq]
  linarith only [mul_le_mul_of_nonneg_left (F.curve n hn hC) (sq_nonneg t)]

end Overlap
end

noncomputable section
namespace Overlap
open Finset

/-- Draw the independent coins without choosing an ambient probability space. -/
def draw {A : Type} [AddCommMonoid A] (t : ℝ) : List A → (A → ℝ) → ℝ
  | [], f => f 0
  | a :: w, f => ((1-t)/2) * draw t w f + ((1+t)/2) * draw t w (fun i => f (a+i))

namespace Draw
variable {A B I : Type} [AddCommMonoid A] [AddCommMonoid B] {t : ℝ}

lemma norm (w : List A) (c : ℝ) : draw t w (fun _ => c) = c := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [draw,ih]; ring

lemma add (w : List A) (f g : A → ℝ) :
    draw t w (fun i => f i + g i) = draw t w f + draw t w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons a w ih =>
    rw [draw,draw,draw,ih f g,ih (fun i => f (a+i)) (fun i => g (a+i))]
    ring

lemma mul (w : List A) (x : ℝ) (f : A → ℝ) :
    draw t w (fun i => x * f i) = x * draw t w f := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    rw [draw,draw,ih f,ih (fun i => f (a+i))]
    ring

lemma neg (w : List A) (f : A → ℝ) :
    draw t w (fun i => -f i) = -draw t w f := by
  simpa using mul (t := t) w (-1) f

lemma sub (w : List A) (f g : A → ℝ) :
    draw t w (fun i => f i - g i) = draw t w f - draw t w g := by
  simp only [sub_eq_add_neg,add,neg]

lemma sum (w : List A) (s : Finset I) (f : A → I → ℝ) :
    draw t w (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, draw t w (fun i => f i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm]
  | @insert x s hx ih => simp only [sum_insert hx,add,ih]

lemma append (u w : List A) (f : A → ℝ) :
    draw t (u ++ w) f = draw t u (fun i => draw t w (fun j => f (i+j))) := by
  induction u generalizing f with
  | nil => simp [draw]
  | cons a u ih => simp only [List.cons_append,draw,ih,add_assoc]

lemma swap {s : ℝ} (u : List A) (w : List B) (f : A → B → ℝ) :
    draw t u (fun i => draw s w (f i)) = draw s w (fun j => draw t u (fun i => f i j)) := by
  induction u generalizing f with
  | nil => rfl
  | cons a u ih =>
    simp only [draw,add,mul,ih f,ih (fun i => f (a+i))]

lemma perm (w u : List A) (p : w.Perm u) (f : A → ℝ) :
    draw t w f = draw t u f := by
  induction p generalizing f with
  | nil => rfl
  | cons a e ih => rw [draw,draw,ih f,ih (fun i => f (a+i))]
  | swap a b w =>
    simp only [draw,← add_assoc,add_comm b a]
    ring
  | trans h g ih jh => exact (ih f).trans (jh f)

lemma map (w : List A) (g : A → B) (g0 : g 0 = 0) (ga : ∀ x y, g (x+y) = g x + g y)
    (f : B → ℝ) : draw t (w.map g) f = draw t w (fun i => f (g i)) := by
  induction w generalizing f with
  | nil => simp [draw,g0]
  | cons a w ih => simp only [List.map_cons,draw,ih,ga]

lemma bin (ht : |t| ≤ 1) : 0 ≤ (1-t)/2 ∧ 0 ≤ (1+t)/2 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  constructor <;> linarith

lemma mono (ht : |t| ≤ 1) (w : List A) {f g : A → ℝ} (h : ∀ i, f i ≤ g i) :
    draw t w f ≤ draw t w g := by
  obtain ⟨q,r⟩ := bin ht
  induction w generalizing f g with
  | nil => exact h 0
  | cons a w ih =>
    rw [draw,draw]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) q)
      (mul_le_mul_of_nonneg_left (ih (fun i => h (a+i))) r)

lemma nn (ht : |t| ≤ 1) (w : List A) {f : A → ℝ} (h : ∀ i, 0 ≤ f i) :
    0 ≤ draw t w f := (norm (t := t) w 0).symm.le.trans (mono ht w h)

lemma support (ht : |t| ≤ 1) (w : List ℕ) {f g : ℕ → ℝ}
    (h : ∀ i ≤ w.sum, f i ≤ g i) : draw t w f ≤ draw t w g := by
  obtain ⟨q,r⟩ := bin ht
  induction w generalizing f g with
  | nil => exact h 0 (by simp)
  | cons a w ih =>
    rw [draw,draw]
    simp only [List.sum_cons] at h
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun i hi => h i (by omega))) q)
      (mul_le_mul_of_nonneg_left (ih (fun i hi => h (a+i) (by omega))) r)

lemma on_range (ht : |t| ≤ 1) (w : List ℕ) {f g : ℕ → ℝ}
    (h : ∀ i ≤ w.sum, f i = g i) : draw t w f = draw t w g :=
  le_antisymm (support ht w (fun i hi => (h i hi).le))
    (support ht w (fun i hi => (h i hi).ge))

end Draw
end Overlap
end

noncomputable section
namespace Overlap
open Finset

open OMA.S_mo_514729

def hit {α : Type} [DecidableEq α] (i j : α) : ℝ := if i=j then 1 else 0

def massAt (w : List ℕ) (t : ℝ) (h i : ℕ) := draw t w (fun x => hit (h+x) i)
def info (w : List ℕ) (t : ℝ) := draw t w (fun x => Real.log (massAt w t 0 x))

variable {w : List ℕ} {t : ℝ} {h b : ℕ}

lemma mass_nn (ht : |t| ≤ 1) (w : List ℕ) (h i : ℕ) : 0 ≤ massAt w t h i :=
  Draw.nn ht w (fun x => by simp only [hit]; split <;> norm_num)

lemma pmf_sum (ht : |t| ≤ 1) (hb : w.sum < b) (f : ℕ → ℝ) :
    (∑ i ∈ range b, massAt w t 0 i * f i) = draw t w f := by
  have e (i : ℕ) : massAt w t 0 i * f i = draw t w (fun x => hit (0+x) i * f i) := by
    simp only [massAt,mul_comm _ (f i),Draw.mul]
  rw [sum_congr rfl (fun i _ => e i),← Draw.sum w (range b) (fun x i => hit (0+x) i * f i)]
  apply Draw.on_range ht
  intro i hi
  simp [hit,hi.trans_lt hb]

lemma pmf_one (ht : |t| ≤ 1) (hb : w.sum < b) :
    ∑ i ∈ range b, massAt w t 0 i = 1 := by
  simpa only [mul_one,Draw.norm] using pmf_sum ht hb (fun _ => 1)

lemma mass_zero (ht : |t| ≤ 1) (hb : w.sum < b) : massAt w t 0 b = 0 := by
  unfold massAt
  rw [Draw.on_range ht w (g := fun _ => 0) (by
      intro i hi; simp [hit,ne_of_lt (hi.trans_lt hb)]),Draw.norm]

lemma mass_cons (ht : |t| ≤ 1) (w : List ℕ) (a i : ℕ) :
    massAt (a :: w) t 0 i =
     (1-t)/2 * (if i < w.sum+1 then massAt w t 0 i else 0) +
     (1+t)/2 * (if a ≤ i ∧ i < w.sum+1+a then massAt w t 0 (i-a) else 0) := by
  have l : (if i < w.sum+1 then massAt w t 0 i else 0) = massAt w t 0 i := by
    split
    · rfl
    · exact (mass_zero ht (by omega)).symm
  rw [l,massAt,draw]
  congr 2
  split
  · rename_i hi
    apply Draw.on_range ht
    intro j _
    simp only [hit]
    split_ifs <;> first | rfl | omega
  · rename_i hi
    rw [Draw.on_range ht w (g := fun _ => 0) (by
        intro j hj; unfold hit; split <;> first | rfl | omega),Draw.norm]

def seqW (a : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [1]
  | n+1 => (a (n+1)-a n)::seqW a n

variable {a : ℕ → ℕ}

lemma seq_sum (ha : StrictMono a) (h0 : a 0 = 2) (n : ℕ) : (seqW a n).sum+1 = a n := by
  induction n with
  | zero => simp [seqW,h0]
  | succ n ih =>
    rw [seqW,List.sum_cons]
    have hlt : a n < a (n+1) := ha (Nat.lt_succ_self n)
    omega

lemma seq_mass (ha : StrictMono a) (h0 : a 0 = 2) (ht : |t| ≤ 1) (n i : ℕ) :
    massAt (seqW a n) t 0 i = mass a ((1-t)/2) n i := by
  induction n generalizing i with
  | zero =>
    simp only [seqW,mass,massAt,draw,zero_add,add_zero,hit]
    split_ifs <;> first | omega | ring
  | succ n ih =>
    rw [seqW,mass_cons ht,seq_sum ha h0,mass]
    have hlt : a n < a (n+1) := ha (Nat.lt_succ_self n)
    simp only [show a n+(a (n+1)-a n)=a (n+1) by omega,
      show 1-(1-t)/2=(1+t)/2 by ring,ih]

lemma seq_ent (ha : StrictMono a) (h0 : a 0 = 2) (ht : |t| ≤ 1) (n : ℕ) :
    entropy a n ((1-t)/2) = -info (seqW a n) t := by
  have q := seq_sum ha h0 n
  unfold entropy info
  rw [← pmf_sum ht (show (seqW a n).sum < a n by omega)]
  simp only [seq_mass ha h0 ht]

lemma seq_exists (u : List ℕ) (hu : ∀ x ∈ u, 0 < x) :
    ∃ (a : ℕ → ℕ) (n : ℕ), StrictMono a ∧ a 0 = 2 ∧ seqW a n = u ++ [1] := by
  induction u with
  | nil =>
    refine ⟨fun i => 2+i,0,fun i j hij => by simp;omega,rfl,rfl⟩
  | cons x u ih =>
    obtain ⟨a,n,ha,h0,he⟩ := ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
    have hx := hu x (by simp)
    let d (i : ℕ) := if i ≤ n then a i else a n+x+(i-(n+1))
    have ds : StrictMono d := by
      apply strictMono_nat_of_lt_succ
      intro i
      unfold d
      have g := ha (Nat.lt_succ_self i)
      have f := ha.monotone (a := i) (b := n)
      split_ifs <;> first | exact g | omega
    have sd (k : ℕ) (hk : k ≤ n) : seqW d k = seqW a k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [seqW,seqW,ih (by omega)]
        simp [d,hk,show k ≤ n by omega]
    refine ⟨d,n+1,ds,by simp [d,h0],?_⟩
    rw [seqW,sd _ le_rfl,he]
    simp [d]

lemma trim (w : List ℕ) (f : ℕ → ℝ) :
    draw t (w.filter fun i => i ≠ 0) f = draw t w f := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    by_cases e : i = 0
    · subst i; simp only [List.filter_cons, ne_eq,not_true,decide_false,Bool.false_eq_true,
        ↓reduceIte,draw,zero_add,ih]; ring
    · rw [List.filter_cons, if_pos (decide_eq_true e),draw,draw,ih,ih]

lemma realize (w : List ℕ) (hw : 1 ∈ w) :
    ∃ (a : ℕ → ℕ) (n : ℕ), StrictMono a ∧ a 0 = 2 ∧
      ∀ t : ℝ, |t| ≤ 1 → entropy a n ((1-t)/2) = -info w t := by
  let u := w.erase 1
  obtain ⟨a,n,ha,h0,he⟩ := seq_exists (u.filter fun i => i ≠ 0) (by
    intro x hx; simp only [List.mem_filter,decide_eq_true_eq] at hx; omega)
  refine ⟨a,n,ha,h0,?_⟩
  have dr (t : ℝ) (f : ℕ → ℝ) : draw t (seqW a n) f = draw t w f := by
    rw [he,Draw.append,trim,← Draw.append]
    exact Draw.perm _ _ ((List.perm_append_comm).trans (List.perm_cons_erase hw).symm) f
  intro t ht
  rw [seq_ent ha h0 ht]
  simp only [info,massAt,dr]

lemma mid_info (goal : Target) (hw : 1 ∈ w) (ht : |t| ≤ 1) :
    2 * info w 0 ≤ info w t + info w (-t) := by
  obtain ⟨a,n,ha,h0,e⟩ := realize w hw
  have r1 := abs_le.mp ht
  have z := (goal a ha h0 n).2
    (show (1-t)/2 ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
    (show (1- -t)/2 ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at z
  rw [show (1:ℝ)/2*((1-t)/2)+1/2*((1- -t)/2)=(1-0)/2 by ring,
    e t ht,e (-t) (by rwa [abs_neg]),e 0 (by norm_num)] at z
  linarith only [z]

end Overlap
end

noncomputable section
namespace Overlap
open Finset

/-- The proof compares a block modulo b with repeated blocks in base b.
The possible incoming carry need not be independent of earlier digits. -/
def dig (b : ℕ) [NeZero b] (z : ℕ) : Fin b :=
  ⟨z % b,Nat.mod_lt _ (NeZero.pos b)⟩
def cell (b : ℕ) [NeZero b] (w : List ℕ) (t : ℝ) (h : ℕ) (i : Fin b) :=
  draw t w (fun x => hit (dig b (h+x)) i)
def stack (b : ℕ) (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => w ++ (stack b w k).map (fun i => b*i)

def Carry (b H : ℕ) (w : List ℕ) := ∀ h ≤ H, ∀ x ≤ w.sum, (h+x)/b ≤ H

variable {b : ℕ} [NeZero b] {t : ℝ} {w : List ℕ} {H : ℕ}

def bet (q : Fin b → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, y => q (dig b y) * bet q k (y/b)

lemma bet_pos {q : Fin b → ℝ} (hp : ∀ i, 0 < q i) (k y : ℕ) : 0 < bet q k y := by
  induction k generalizing y with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos (hp _) (ih _)

lemma cell_nn (ht : |t| ≤ 1) (w : List ℕ) (h : ℕ) (i : Fin b) :
    0 ≤ cell b w t h i := Draw.nn ht w (fun _ => by unfold hit; split <;> norm_num)

lemma cell_sum (w : List ℕ) (h : ℕ) (f : Fin b → ℝ) :
    (∑ i, cell b w t h i * f i) = draw t w (fun x => f (dig b (h+x))) := by
  have e (i : Fin b) : cell b w t h i * f i =
      draw t w (fun x => hit (dig b (h+x)) i * f i) := by
    simp only [cell,mul_comm _ (f i),Draw.mul]
  rw [sum_congr rfl (fun i _ => e i),← Draw.sum w univ
    (fun x i => hit (dig b (h+x)) i * f i)]
  simp [hit]

lemma cell_one (b : ℕ) [NeZero b] (w : List ℕ) (t : ℝ) (h : ℕ) :
    ∑ i, cell b w t h i = 1 := by
  simpa only [mul_one,Draw.norm] using cell_sum (t := t) w h (fun _ : Fin b => 1)

lemma digit_add (b : ℕ) [NeZero b] (z y : ℕ) :
    dig b (z + b*y) = dig b z := by
  ext
  simp [dig]
lemma digit_div (b : ℕ) [NeZero b] (z y : ℕ) :
    (z+b*y)/b = z/b+y := Nat.add_mul_div_left _ _ (NeZero.pos b)

lemma digit_test (b : ℕ) [NeZero b] (z y q : ℕ) :
    hit (z + b*y) q = hit (dig b z) (dig b q) * hit (z/b+y) (q/b) := by
  by_cases h : z+b*y=q
  · rw [← h,digit_add,digit_div]
    simp [hit]
  have a := Nat.mod_add_div (z+b*y) b
  have a' := Nat.mod_add_div q b
  rw [digit_div, Nat.add_mul_mod_self_left] at a
  unfold hit
  rw [if_neg h]
  split_ifs
  · rename_i e r
    have hv : z%b = q%b := congrArg Fin.val e
    rw [hv,r,a'] at a
    exact False.elim (h a.symm)
  all_goals ring

lemma stack_succ (w : List ℕ) (b k : ℕ) (t : ℝ) (f : ℕ → ℝ) :
    draw t (stack b w (k+1)) f =
    draw t w (fun x => draw t (stack b w k) (fun y => f (x+b*y))) := by
  rw [stack,Draw.append]
  exact congrArg (draw t w) (funext fun x => Draw.map _ _ (mul_zero b)
    (fun p q => Nat.mul_add b p q) (fun y => f (x+y)))

lemma scale_sum (w : List ℕ) (b : ℕ) :
    (w.map (fun i => b*i)).sum = b*w.sum := by
  induction w <;> simp_all [mul_add]

lemma span (a : Carry b H w) (k : ℕ) (h : ℕ) (hh : h ≤ H) :
    h + (stack b w k).sum < b^k*(H+1) := by
  induction k generalizing h with
  | zero => simp [stack]; omega
  | succ k ih =>
    rw [stack,List.sum_append,scale_sum,pow_succ',mul_assoc]
    have z := ih _ (a h hh _ le_rfl)
    rw [mul_comm b (b^k*(H+1)),← Nat.div_lt_iff_lt_mul (NeZero.pos b),← add_assoc,digit_div]
    exact z

lemma bet_sum (q : Fin b → ℝ) (sumq : ∑ i, q i = 1) (k l : ℕ) :
    (∑ y ∈ range (b^k*l), bet q k y) = l := by
  induction k with
  | zero => simp [bet]
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    have grid (m : ℕ) (f : ℕ → ℝ) : (∑ y ∈ range (b*m), f y) =
        ∑ j ∈ range m, ∑ i : Fin b, f (i.val+b*j) := by
      induction m with
      | zero => simp
      | succ m im =>
        rw [Nat.mul_succ,sum_range_add,im,sum_range_succ]
        congr 1
        simp only [add_comm (b*m)]
        exact (Fin.sum_univ_eq_sum_range (fun i => f (i+b*m)) b).symm
    rw [grid]
    have g (j : ℕ) :
        (∑ i : Fin b, bet q (k+1) (i.val+b*j)) = bet q k j := by
      simp only [bet,digit_add,digit_div, Nat.div_eq_of_lt (Fin.isLt _),zero_add,
        show ∀ i : Fin b, dig b i.val = i from fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt),
        ← sum_mul,sumq,one_mul]
    simp only [g,ih]

lemma stack_dom (ht : |t| ≤ 1) (a : Carry b H w) (q : Fin b → ℝ) (hq : ∀ i, 0 < q i)
    (hh : ∀ h ≤ H, ∀ i, cell b w t h i ≤ q i) (k h z : ℕ) (hc : h ≤ H) :
    massAt (stack b w k) t h z ≤ bet q k z := by
  induction k generalizing h z with
  | zero =>
    simp only [stack,massAt,draw,bet,hit]
    split <;> norm_num
  | succ k ih =>
    rw [massAt,stack_succ,bet]
    apply le_trans _ (mul_le_mul_of_nonneg_right (hh h hc (dig b z)) (bet_pos hq k _).le)
    rw [cell,mul_comm _ (bet q k _),← Draw.mul]
    apply Draw.support ht
    intro x hx
    simp only [← add_assoc,digit_test,Draw.mul]
    rw [mul_comm (bet _ _ _)]
    apply mul_le_mul_of_nonneg_left _ (by unfold hit; split <;> norm_num)
    exact ih _ (z/b) (a h hc x hx)

def cash (w : List ℕ) (k h : ℕ) (q : Fin b → ℝ) (t : ℝ) :=
  draw t (stack b w k) fun x => Real.log (bet q k (h+x))

def rent (w : List ℕ) (h : ℕ) (q : Fin b → ℝ) (t : ℝ) :=
  ∑ i, cell b w t h i * Real.log (q i)

lemma cash_add (w : List ℕ) (h k : ℕ) (q : Fin b → ℝ) (t : ℝ) (hq : ∀ i, 0 < q i) :
    cash w (k+1) h q t = rent w h q t +
      draw t w (fun x => cash w k ((h+x)/b) q t) := by
  unfold cash rent
  rw [stack_succ,cell_sum w h (fun i => Real.log (q i))]
  simp only [← add_assoc,bet,digit_add,digit_div,Real.log_mul (hq _).ne' (bet_pos hq _ _).ne',
    Draw.add,Draw.norm]

lemma cash_hi (ht : |t| ≤ 1) (a : Carry b H w) {q : Fin b → ℝ} (hq : ∀ i, 0 < q i)
    {v : ℝ} (e : ∀ h ≤ H, rent w h q t ≤ v) (k h : ℕ) (hc : h ≤ H) :
    cash w k h q t ≤ k*v := by
  induction k generalizing h with
  | zero => simp [cash,stack,draw,bet]
  | succ k ih =>
    rw [cash_add _ _ _ _ _ hq,Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*v)]
    apply add_le_add (e h hc)
    exact le_trans (Draw.support ht w (g := fun _ => (k:ℝ) * v)
      fun x hx => ih _ (a h hc x hx)) (Draw.norm _ _).le

lemma cash_lo (ht : |t| ≤ 1) (a : Carry b H w) {q : Fin b → ℝ} (hq : ∀ i, 0 < q i)
    {v : ℝ} (e : ∀ h ≤ H, v ≤ rent w h q t) (k h : ℕ) (hc : h ≤ H) :
    k*v ≤ cash w k h q t := by
  induction k generalizing h with
  | zero => simp [cash,stack,draw,bet]
  | succ k ih =>
    rw [cash_add _ _ _ _ _ hq,Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*v)]
    apply add_le_add (e h hc)
    exact le_trans (Draw.norm _ _).ge (Draw.support ht w (f := fun _ => (k:ℝ) * v)
      fun x hx => ih _ (a h hc x hx))

end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {t : ℝ} {b : ℕ} [NeZero b] {H : ℕ} {w : List ℕ}

lemma info_hi (ht : |t| ≤ 1) (a : Carry b H w) (q : Fin b → ℝ) (hq : ∀ i, 0 < q i)
    (hh : ∀ h ≤ H, ∀ i, cell b w t h i ≤ q i)
    {v : ℝ} (e : ∀ h ≤ H, rent w h q t ≤ v) (k : ℕ) :
    info (stack b w k) t ≤ k*v := by
  have s : (stack b w k).sum < b^k*(H+1) := by simpa using span a k 0 (Nat.zero_le _)
  refine le_trans ?_ (cash_hi ht a hq e k 0 (Nat.zero_le H))
  unfold info cash
  rw [← pmf_sum ht s, ← pmf_sum ht s]
  apply sum_le_sum
  intro i _
  simp only [zero_add]
  rcases (mass_nn ht (stack b w k) 0 i).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log h (stack_dom ht a q hq hh k 0 i (Nat.zero_le _))) h.le

lemma gibbs {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log y + x - y ≤ x * Real.log x := by
  have h := phi_lo hx hy
  unfold phi at h
  linarith

lemma info_lo (ht : |t| ≤ 1) (a : Carry b H w) (q : Fin b → ℝ) (hq : ∀ i, 0 < q i)
    (hh : ∑ i, q i = 1) {v : ℝ} (e : ∀ h ≤ H, v ≤ rent w h q t) (k : ℕ) :
    k*v - (H:ℝ) ≤ info (stack b w k) t := by
  have s : (stack b w k).sum < b^k*(H+1) := by simpa using span a k 0 (Nat.zero_le _)
  have r := cash_lo ht a hq e k 0 (Nat.zero_le H)
  unfold cash at r
  rw [← pmf_sum ht s] at r
  have j := sum_le_sum (s := range (b^k*(H+1)))
    (fun i _ => gibbs (mass_nn ht (stack b w k) 0 i) (bet_pos hq k i))
  rw [sum_sub_distrib,sum_add_distrib,bet_sum q hh,pmf_one ht s,Nat.cast_succ] at j
  unfold info
  rw [← pmf_sum ht s]
  simp only [zero_add] at r
  linarith only [j,r]

lemma base_av (b : ℕ) [NeZero b] (f : Fin b → ℝ) :
    av (fun i => (b:ℝ)*f i) = ∑ i, f i := by
  rw [av,← mul_sum,Fintype.card_fin,mul_div_cancel_left₀]
  exact_mod_cast NeZero.ne b

def den (b : ℕ) [NeZero b] (w : List ℕ) (t : ℝ) (h : ℕ) (i : Fin b) :=
  (b:ℝ)*cell b w t h i

lemma den_nn (ht : |t| ≤ 1) (w : List ℕ) (h : ℕ) (i : Fin b) :
    0 ≤ den b w t h i := mul_nonneg (by positivity) (cell_nn ht w h i)

lemma den_av (b : ℕ) [NeZero b] (w : List ℕ) (t : ℝ) (h : ℕ) :
    av (den b w t h) = 1 := (base_av _ _).trans (cell_one _ _ _ _)

lemma rent_av (w : List ℕ) (h : ℕ) (q : Fin b → ℝ) (t : ℝ) (hq : ∀ i, 0 < q i) :
    rent w h (fun i => q i/b) t =
      av (fun i => den b w t h i * Real.log (q i)) - Real.log b := by
  have x (i) : cell b w t h i * Real.log (q i / b) =
      cell b w t h i * Real.log (q i) - cell b w t h i * Real.log b := by
    rw [Real.log_div (hq i).ne' (by exact_mod_cast NeZero.ne b),mul_sub]
  unfold rent den
  simp only [x,sum_sub_distrib,← sum_mul,cell_one,one_mul,mul_assoc,base_av]

variable {ε C : ℝ} (J : Fin b → Jet)
def errC (C : ℝ) := loss C + 3*C

lemma profit_hi (ht : Step t ε) (a : Carry b H w) (he : 0 < ε)
    (h0 : ∀ i, |(J i).a-1| ≤ 9/10)
    (hj : ∀ h ≤ H, ∀ i, Near t ε C (den b w t h i) (J i)) (k : ℕ) :
    info (stack b w k) t ≤ (k:ℝ) *
      (av (fun i => (J i).Pay t) + 1 - Real.log b + errC C * ε) := by
  have b0 : (0:ℝ) < b := by exact_mod_cast NeZero.pos b
  have c := (hj 0 (Nat.zero_le H) (0 : Fin b)).one
  let q := fun i => (J i).eval t + 2*C*ε
  have lo (h) (hh : h ≤ H) (i) : den b w t h i < q i := by
    unfold q
    linarith only [(abs_le.mp (hj h hh i).err).2,
      mul_pos (by linarith : 0 < C) he]
  have qp (i) : 0 < q i := (den_nn ht.ht w 0 i).trans_lt (lo 0 (Nat.zero_le _) i)
  apply info_hi ht.ht a (fun i => q i/b) (fun i => div_pos (qp i) b0) _ _ k
  · intro h hh i
    apply (le_div_iff₀ b0).mpr
    rw [mul_comm]
    exact (lo h hh i).le
  intro h hh
  rw [rent_av w h q t qp]
  have aux (i) : den b w t h i * Real.log (q i) ≤
      (J i).Pay t + den b w t h i + errC C * ε := by
    let p := hj h hh i
    have v := den_nn ht.ht w h i
    have g := gibbs v (qp i)
    have u := near_cost_hi (h0 i) v ht p
    unfold phi at u
    unfold q at g
    unfold Jet.Pay phi errC
    linarith only [g,u,(abs_le.mp p.err).1]
  have r := av_le aux
  rw [av_add,av_add,den_av,av_const] at r
  linarith only [r]

lemma profit_lo (ht : Step 0 ε) (a : Carry b H w)
    (h0 : ∀ i, |(J i).a-1| ≤ 9/10)
    (h1 : av (fun i => (J i).a) = 1)
    (hj : ∀ h ≤ H, ∀ i, Near 0 ε C (den b w 0 h i) (J i)) (k : ℕ) :
    (k:ℝ) * (av (fun i => phi (J i).a) + 1 - Real.log b - errC C * ε) - H ≤
      info (stack b w k) 0 := by
  have b0 : (0:ℝ) < b := by exact_mod_cast NeZero.pos b
  have qp (i) : 0 < (J i).a := by linarith [(abs_le.mp (h0 i)).1]
  apply info_lo ht.ht a (fun i => (J i).a/b) (fun i => div_pos (qp i) b0) _ _ k
  · unfold av at h1
    rw [Fintype.card_fin] at h1
    rw [← sum_div]; exact h1
  intro h hh
  rw [rent_av w h _ 0 qp]
  have e (i) : phi (J i).a + (J i).a - errC C * ε ≤
      den b w 0 h i * Real.log (J i).a := by
    have p := hj h hh i
    have q := p.err
    simp only [Jet.eval,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] at q
    have d := (abs_le.mp ((abs_mul _ _).le.trans (mul_le_mul q
      (control_log (h0 i)) (abs_nonneg _) (by nlinarith [ht.nn,p.one])))).1
    unfold phi errC loss
    linarith only [d,mul_le_mul_of_nonneg_right (show C ≤ C^2 by nlinarith [p.one]) ht.nn,
      mul_nonneg (sq_nonneg C) ht.nn]
  have r := av_le e
  rw [av_sub,av_add,h1,av_const] at r
  linarith only [r]

end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {α : Type} [Fintype α] [Nonempty α] {C D t ε : ℝ} {n b H : ℕ} [NeZero b]
  {w : List ℕ}

lemma Frame.center (F : Frame α C) (n : ℕ) :
    av (fun x : Vec α (n+1) => (F.prof x).a) = 1 := by
  have h := av_move (F.togg n) (fun x => (F.high x).a)
  have e (x : Vec α (n+1)) : (F.high (F.togg n x)).a = -(F.high x).a := by
    rw [(F.toggle x).2,Jet.scale,neg_one_mul]
  rw [av_eq e,av_neg] at h
  have a (x : Vec α (n+1)) : (F.low x).a = 1 := (F.low_main x).1
  simp only [prof,Jet.plus,a,av_add,av_const]
  linarith

lemma multiply_gain (x y z e : ℝ) (m : ℕ) (h : x+y ≤ 2*z-e) (g : 0 < e)
    (cancel : ∀ k : ℕ, 1 ≤ k → 2*((k:ℝ)*z-m) ≤ k*x+k*y) : False := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*m/e)
  replace hk := (div_lt_iff₀ g).mp hk
  have kp : 1 ≤ k := by
    by_contra! bad
    have : k = 0 := by omega
    simp [this] at hk
    linarith [(Nat.cast_nonneg (α := ℝ) m)]
  linarith only [cancel k kp,hk,mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ k by positivity)]

/-- Transfer a uniform approximation at three biases to an actual failure
of concavity, with one copy of the mixed block in each position. -/
lemma transfer (F : Frame α C) (e : Vec α (n+1) ≃ Fin b) (a : Carry b H w)
    (hw : 1 ∈ w) (hn : (3/4:ℝ)^n ≤ 1/96) (hc : bigC C * 131072 ≤ (n:ℝ)+1)
    (ht : Step t ε) (he : 0 < ε)
    (hd : 4 * errC D * ε < t^2 * (1/4:ℝ)^(n+1))
    (near : ∀ t' : ℝ, |t'| ≤ |t| → ∀ h ≤ H, ∀ x,
        Near t' ε D (den b w t' h (e x)) (F.prof x)) :
    ¬ Overlap.Target := by
  intro goal
  let J : Fin b → Jet := fun i => F.prof (e.symm i)
  have eJ (x) : J (e x) = F.prof x := by simp [J]
  have j0 (i) : |(J i).a-1| ≤ 9/10 := by
    dsimp only [J,Frame.prof,Jet.plus]
    rw [(F.low_main _).1,add_sub_cancel_left]
    exact F.high_small _
  have j1 : av (fun i => (J i).a) = 1 := by
    rw [← av_move e]
    simp only [eJ,F.center]
  have j2 (u : ℝ) (hu : |u| ≤ |t|) (h) (hh : h ≤ H) (i : Fin b) :
      Near u ε D (den b w u h i) (J i) := by
    simpa only [J,Equiv.apply_symm_apply] using near u hu h hh (e.symm i)
  have cmp :
      av (fun i => (J i).Pay t) + av (fun i => (J i).Pay (-t)) ≤
      2*av (fun i => phi (J i).a) - t^2*(1/4)^(n+1) := by
    rw [← av_move e,← av_move e (fun i => (J i).Pay (-t)),← av_move e (fun i => phi (J i).a)]
    simp only [eJ]
    exact gain F hn hc t
  have t0 : Step 0 ε := ⟨by norm_num,by simpa using he.le,ht.hs⟩
  have tn : Step (-t) ε := ⟨by rw [abs_neg]; exact ht.ht,by rw [abs_neg]; exact ht.he,ht.hs⟩
  let val := fun u => av (fun i => (J i).Pay u) + 1 - Real.log b + errC D * ε
  let mid := av (fun i => phi (J i).a) + 1 - Real.log b - errC D * ε
  refine multiply_gain (val t) (val (-t)) mid (t^2*(1/4)^(n+1) - 4*errC D*ε)
    H ?_ (sub_pos.mpr hd) ?_
  · dsimp [val,mid]; linarith only [cmp]
  intro k hk
  have ww : 1 ∈ stack b w k := by
    cases k with
    | zero => omega
    | succ k => rw [stack]; exact List.mem_append_left _ hw
  dsimp only [mid,val]
  linarith only [mid_info goal ww ht.ht,profit_hi J ht a he j0 (j2 t le_rfl) k,
    profit_hi J tn a he j0 (j2 (-t) (abs_neg _).le) k,
    profit_lo J t0 a j0 j1 (j2 0 (by simp)) k]
end Overlap
end

noncomputable section
namespace Overlap
open Finset

namespace Draw
variable {A : Type} [AddCommMonoid A] {t D : ℝ}

lemma bound (ht : |t| ≤ 1) (w : List A) {f : A → ℝ} (h : ∀ i, |f i| ≤ D) :
    |draw t w f| ≤ D := by
  exact abs_le.mpr ⟨(norm (t := t) w (-D)).ge.trans
    (mono ht w (fun i => (abs_le.mp (h i)).1)),
    (mono ht w (fun i => (abs_le.mp (h i)).2)).trans (norm (t := t) w D).le⟩

lemma drift (ht : |t| ≤ 1) (w : List A) {f : A → ℝ} (h : ∀ i, |f i| ≤ D) :
    |draw t w f - draw 0 w f| ≤ (w.length:ℝ)*|t| * D := by
  induction w generalizing f with
  | nil => simp [draw]
  | cons a w ih =>
    let g := fun i => f (a+i)
    have q := abs_le.mp (ih h)
    have r := abs_le.mp (ih (f := g) fun i => h _)
    have p := abs_le.mp ((abs_mul t _).le.trans
        (mul_le_mul_of_nonneg_left (bound ht w h) (abs_nonneg _)))
    have s := abs_le.mp ((abs_mul t _).le.trans
        (mul_le_mul_of_nonneg_left (bound (f := g) ht w (fun i => h _)) (abs_nonneg _)))
    rw [draw,draw,List.length_cons,Nat.cast_succ]
    change |(1-t)/2 * draw t w f + (1+t)/2 * draw t w g -
        ((1-0)/2 * draw 0 w f + (1+0)/2 * draw 0 w g)| ≤ _
    rw [abs_le]
    constructor <;> linarith

def turn (t : ℝ) (w : List A) (f : A → ℝ) (x : A) :=
  draw t w (fun i => f (x+i))

lemma comm (w : List A) (t s : ℝ) (f : A → ℝ) :
    turn t w (turn s w f) = turn s w (turn t w f) := by
  funext x
  simp only [turn]
  rw [swap w w (fun i j => f (x+i+j))]
  exact congrArg (draw s w) (funext fun j => congrArg (draw t w) (funext fun i =>
    congrArg f (add_right_comm x i j)))

lemma apply_sub (t : ℝ) (w : List A) (f g : A → ℝ) :
    turn t w (fun x => f x - g x) = fun x => turn t w f x - turn t w g x := by
  funext; simp only [turn,sub]

/-- Three repetitions of an averaging block eliminate its linear and quadratic bias. -/
lemma three (ht : |t| ≤ 1) (w : List A) (f : A → ℝ)
    (h : ∀ x, |f x| ≤ D)
    (h0 : ∀ s : ℝ, turn s w (turn 0 w f) = turn 0 w f) :
    |draw t (w++(w++w)) f - draw 0 w f| ≤ (w.length:ℝ)^3*|t|^3*D := by
  let r := (w.length:ℝ)*|t|
  have b (u : ℝ) (g : A → ℝ) (i : A) (k : ℝ) (hg : ∀ x, |g x| ≤ k) (hu : |u| ≤ 1) :
      |turn u w g i - turn 0 w g i| ≤ (w.length:ℝ)*|u| * k :=
    drift hu w (fun j => hg (i+j))
  have a₁ (x) : |turn t w f x - turn 0 w f x| ≤ r*D := b t f x D h ht
  have e₁ : turn 0 w (turn t w f) = turn 0 w f := (comm _ _ _ _).trans (h0 _)
  have a₂ (x) : |turn t w (turn t w f) x - turn 0 w f x| ≤ r*(r*D) := by
    have p := b t _ x _ a₁ ht
    simp only [apply_sub,h0,e₁,sub_self,sub_zero] at p
    exact p
  have e₂ : turn 0 w (turn t w (turn t w f)) = turn 0 w f := by
    rw [comm w 0 t,e₁,h0]
  have a₃ := b t _ 0 _ a₂ ht
  simp only [apply_sub,h0,e₂,sub_self,sub_zero] at a₃
  simp only [turn,zero_add,add_assoc] at a₃
  rw [append]
  simp only [append]
  convert a₃ using 1
  unfold r
  ring

lemma fixed (w : List A) (f : A → ℝ)
    (e : ∀ i ∈ w, ∀ x, f (x+i) = f x) (s : ℝ) : turn s w f = f := by
  funext x
  induction w generalizing x with
  | nil => simp [turn,draw]
  | cons i w ih =>
    have z := ih (fun j hj => e j (List.mem_cons_of_mem i hj))
    have a := z x
    have b := z (x+i)
    rw [e i (by simp)] at b
    simp only [turn,draw,← add_assoc] at a b ⊢
    rw [a,b]
    ring

end Draw
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {n B : ℕ}
lemma av_bool (f : Bool → ℝ) : av f = (f false+f true)/2 := by
  simp [av,add_comm]
lemma av_vec {α : Type} [Fintype α] (f : Fin n → α → ℝ) :
    av (fun x : Vec α n => ∏ i, f i (x i)) = ∏ i, av (f i) := by
  unfold av
  rw [prod_div_distrib, Fintype.prod_sum]
  simp [Vec]

def chooseSum {A : Type} [AddCommMonoid A] (v : Fin n → A) (x : Vec Bool n) :=
  ∑ i, if x i then v i else 0

lemma fair_bits {A : Type} [AddCommMonoid A] (v : Fin n → A) (f : A → ℝ) :
    draw 0 (List.ofFn v) f = av (fun x => f (chooseSum v x)) := by
  induction n generalizing f with
  | zero => simp [draw,chooseSum,av_nil]
  | succ n ih =>
    let u := fun i : Fin n => v i.succ
    rw [List.ofFn_succ,draw,ih u,ih u,av_cons (fun x => f (chooseSum v x)),av_bool]
    have e (i : Bool) (x : Vec Bool n) :
        chooseSum v (Fin.cons i x) = (if i then v 0 else 0) + chooseSum u x := by
      simp [chooseSum,Fin.sum_univ_succ,u]
    simp only [e,Bool.false_eq_true,↓reduceIte,zero_add]
    ring

def jump (q : ℕ) (k : Fin n) : Vec ℕ (n+1) :=
  Fin.cons (4*q) (fun i => if i=k then 4*q else 0)
def signs (b : Bool) : ℝ := if b then -1 else 1
def halfA (d : ZMod B → ℝ) (r y : ZMod B) := (d y+d (y+4*r))/2
def halfG (d : ZMod B → ℝ) (r y : ZMod B) := (d y-d (y+4*r))/2

def event (d : ZMod B → ℝ) (x : Vec (ZMod B) n) (a : Vec ℕ n) :=
  ∏ i, d (x i - (a i:ZMod B))

lemma jump_sum (q : ℕ) (x : Vec Bool n) (i : Fin n) :
    chooseSum (jump q) x i.succ = if x i then 4*q else 0 := by
  unfold chooseSum
  rw [Finset.sum_apply]
  have e (j : Fin n) : ((if x j then jump q j else 0) : Vec ℕ (n+1)) i.succ =
      if i=j then (if x i then 4*q else 0) else 0 := by
    by_cases h : i=j
    · subst j; cases hx : x i <;> simp [jump]
    · cases hx : x j <;> simp [h,jump]
  simp only [e,sum_ite_eq,mem_univ,↓reduceIte]

lemma jump_anchor (q : ℕ) (d : ZMod B → ℝ) (r : ZMod B) (hr : r = -(q:ZMod B))
    (h8 : 8*r=0) (x : Vec Bool n) (z : ZMod B) :
    d (z - (chooseSum (jump q) x 0:ZMod B)) =
    halfA d r z + (∏ i, signs (x i)) * halfG d r z := by
  unfold chooseSum
  rw [Finset.sum_apply]
  have e (j : Fin n) : ((if x j then jump q j else 0) : Vec ℕ (n+1)) 0 =
      (if x j then 4*q else 0) := by
    cases h : x j <;> simp [jump]
  simp only [e]
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on generalizing z with
  | empty => simp [halfA,halfG]; ring
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,Nat.cast_add,← sub_sub,ih]
    cases h : x i
    · simp [signs]
    · have h1 : z - ((4*q:ℕ):ZMod B) = z+4*r := by rw [hr]; push_cast; ring
      have h2 : z+4*r+4*r = z := by linear_combination h8
      simp only [↓reduceIte,signs,halfA,halfG,h1,h2]
      ring
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {n B : ℕ}

def panel (d : ZMod B → ℝ) (r : ZMod B) (x : Vec (ZMod B) n) :=
  (∏ i, halfA d r (x i)) + ∏ i, halfG d r (x i)

lemma panel_eq (q : ℕ) (d : ZMod B → ℝ) (r : ZMod B) (hr : r = -(q:ZMod B))
    (h8 : 8*r=0) (y : Vec (ZMod B) (n+1)) :
    draw 0 (List.ofFn (jump (n:=n) q)) (event d y) = panel d r y := by
  let f (i : Fin n) (b : Bool) := d (y i.succ+if b then 4*r else 0)
  have e (x : Vec Bool n) :
      event d y (chooseSum (jump q) x) =
        halfA d r (y 0)*(∏ i, f i (x i)) +
        halfG d r (y 0)*(∏ i, signs (x i)*f i (x i)) := by
    unfold event
    rw [Fin.prod_univ_succ, jump_anchor q d r hr h8]
    have u (i : Fin n) : d (y i.succ - (chooseSum (jump q) x i.succ:ZMod B)) = f i (x i) := by
      rw [jump_sum]
      unfold f
      cases x i
      · simp
      · simp only [↓reduceIte,hr]; push_cast; congr 1; ring
    simp only [u,prod_mul_distrib]
    ring
  rw [fair_bits,av_eq e,av_add,av_mul,av_mul,
    av_vec f,av_vec (fun i b => signs b * f i b)]
  have a (i : Fin n) : av (f i) = halfA d r (y i.succ) := by
    rw [av_bool]; simp [f,halfA]
  have g (i : Fin n) : av (fun b => signs b * f i b) = halfG d r (y i.succ) := by
    rw [av_bool]; simp [f,signs,halfG,sub_eq_add_neg]
  simp only [a,g,panel,Fin.prod_univ_succ]

def rotate (r : ZMod B) (c : ℕ) (x : Vec (ZMod B) n) : Vec (ZMod B) n :=
  fun i => x i + c*r
def adjust (x : Vec (ZMod B) n) (v : Vec ℕ n) : Vec (ZMod B) n :=
  fun i => x i - (v i:ZMod B)

lemma half_turn (d : ZMod B → ℝ) (r : ZMod B) (h8 : 8*r=0) (x : ZMod B) :
    halfA d r (x+4*r) = halfA d r x ∧ halfG d r (x+4*r) = -halfG d r x := by
  have h : x+4*r+4*r=x := by linear_combination h8
  unfold halfA halfG
  rw [h]; constructor <;> ring

lemma panel_turn (d : ZMod B → ℝ) (r : ZMod B) (h8 : 8*r=0) (hn : Even n)
    (x : Vec (ZMod B) n) (c : ℕ) :
    panel d r (rotate r (c+4) x) = panel d r (rotate r c x) := by
  have e (i) : rotate r (c+4) x i = rotate r c x i + 4*r := by
    unfold rotate; push_cast; ring
  simp only [panel,e,(half_turn d r h8 _).1,(half_turn d r h8 _).2,prod_neg,
    card_univ,Fintype.card_fin,hn.neg_one_pow,one_mul]

lemma panel_jump (q : ℕ) (d : ZMod B → ℝ) (r : ZMod B) (hr : r = -(q:ZMod B))
    (h8 : 8*r=0) (y : Vec (ZMod B) (n+1)) (j : Fin n) :
    panel d r (adjust y (jump q j)) = panel d r y := by
  have h0 : adjust y (jump q j) 0 = y 0+4*r := by
    simp [adjust,jump,hr]; ring
  have h (i : Fin n) : adjust y (jump q j) i.succ =
      if i=j then y i.succ+4*r else y i.succ := by
    by_cases e : i=j
    · simp [adjust,jump,e,hr]; ring
    · simp [adjust,jump,e]
  have a (i : Fin n) : halfA d r (adjust y (jump q j) i.succ) = halfA d r (y i.succ) := by
    rw [h]; split; exact (half_turn d r h8 _).1; rfl
  have g (i : Fin n) : halfG d r (adjust y (jump q j) i.succ) =
      (if i=j then (-1:ℝ) else 1) * halfG d r (y i.succ) := by
    rw [h]; split
    · rw [(half_turn d r h8 _).2,neg_one_mul]
    · rw [one_mul]
  unfold panel
  simp only [Fin.prod_univ_succ,h0,(half_turn d r h8 _).1,(half_turn d r h8 _).2,a,g,
    prod_mul_distrib,prod_ite_eq',mem_univ,↓reduceIte]
  ring
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {n B : ℕ}

def flat (n q : ℕ) : Vec ℕ n := fun _ => q
def masks (n q : ℕ) : List (Vec ℕ (n+1)) :=
  flat _ q :: flat _ (2*q) :: List.ofFn (jump q)
def modes (d : ZMod B → ℝ) (r : ZMod B) (x : Vec (ZMod B) n) :=
  av (fun c : Fin 4 => panel d r (rotate r c.val x))

lemma event_move (d : ZMod B → ℝ) (x : Vec (ZMod B) n) (y z : Vec ℕ n) :
    event d x (y+z) = event d (adjust x y) z := by
  simp [event,adjust,sub_add_eq_sub_sub]

lemma turn_adj (q : ℕ) (r : ZMod B) (hr : r = -(q:ZMod B))
    (x : Vec (ZMod B) n) (c k : ℕ) :
    rotate r c (adjust x (flat n (k*q))) = rotate r (c+k) x := by
  funext i
  unfold rotate adjust flat; rw [hr]; push_cast; ring

lemma jump_adj (q : ℕ) (r : ZMod B) (x : Vec (ZMod B) (n+1)) (j : Fin n) (c : ℕ) :
    rotate r c (adjust x (jump q j)) = adjust (rotate r c x) (jump q j) := by
  funext i
  unfold rotate adjust; ring

lemma masks_fair (q : ℕ) (d : ZMod B → ℝ) (r : ZMod B) (hr : r = -(q:ZMod B))
    (h8 : 8*r=0) (x : Vec (ZMod B) (n+1)) :
    draw 0 (masks n q) (event d x) = modes d r x := by
  have p (y : Vec (ZMod B) (n+1)) : adjust y (flat _ q) = rotate r 1 y := by
    funext i; simp [rotate,adjust,flat,hr,sub_eq_add_neg]
  have e (c j : ℕ) :
      adjust (rotate r c x) (flat _ (j*q)) = rotate r (c+j) x := by
    funext i; unfold adjust rotate flat; rw [hr]; push_cast; ring
  have a0 : rotate r 0 x = x := by funext; simp [rotate]
  have a1 : adjust x (flat _ (2*q)) = rotate r 2 x := by simpa only [a0] using e 0 2
  simp only [masks,draw,event_move,p,panel_eq q d r hr h8,a1,e,modes,av_four]
  change _ = (panel d r (rotate r 0 x) + panel d r (rotate r 1 x) +
    panel d r (rotate r 2 x) + panel d r (rotate r 3 x))/4
  rw [a0]; ring

lemma modes_fixed (q : ℕ) (d : ZMod B → ℝ) (r : ZMod B) (hr : r = -(q:ZMod B))
    (h8 : 8*r=0) (hn : Even (n+1)) (x : Vec (ZMod B) (n+1))
    (v : Vec ℕ (n+1)) (hv : v ∈ masks n q) :
    modes d r (adjust x v) = modes d r x := by
  have e (x : Vec (ZMod B) (n+1)) :
      modes d r x = (panel d r (rotate r 0 x) + panel d r (rotate r 1 x) +
      panel d r (rotate r 2 x) + panel d r (rotate r 3 x))/4 := av_four _
  simp only [masks,List.mem_cons,List.mem_ofFn] at hv
  rcases hv with rfl|rfl|⟨j,rfl⟩
  · rw [e,e]
    have m : flat (n+1) q = flat (n+1) (1*q) := by rw [one_mul]
    rw [m]
    simp only [turn_adj q r hr]
    rw [show rotate r (3+1) x = rotate r (0+4) x by rfl,panel_turn d r h8 hn]
    norm_num
    ring
  · rw [e,e]
    simp only [turn_adj q r hr]
    rw [show rotate r (2+2) x = rotate r (0+4) x by rfl,panel_turn d r h8 hn,
      show rotate r (3+2) x = rotate r (1+4) x by rfl,panel_turn d r h8 hn]
    norm_num
    ring
  · apply av_eq
    intro c
    rw [jump_adj,panel_jump q d r hr h8]

lemma masks_fixed (q : ℕ) (d : ZMod B → ℝ) (r : ZMod B) (hr : r = -(q:ZMod B))
    (h8 : 8*r=0) (hn : Even (n+1)) (x : Vec (ZMod B) (n+1)) (s : ℝ) :
    Draw.turn s (masks n q) (Draw.turn 0 (masks n q) (event d x)) =
    Draw.turn 0 (masks n q) (event d x) := by
  apply Draw.fixed
  intro i hi y
  have eq : adjust x (y+i) = adjust (adjust x y) i := by
    funext; simp [adjust,sub_add_eq_sub_sub]
  simp only [Draw.turn,event_move,masks_fair q d r hr h8,eq,modes_fixed q d r hr h8 hn _ _ hi]
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {n B : ℕ} {C D t ε : ℝ} {α : Type}

lemma event_le {d : ZMod B → ℝ} (hd : ∀ y, |d y| ≤ D)
    (y : Vec (ZMod B) n) (u : Vec ℕ n) : |event d y u| ≤ D^n := by
  rw [event,abs_prod]
  simpa using prod_le_prod (s := univ) (fun i _ => abs_nonneg (d (y i - (u i : ZMod B))))
    (fun i _ => hd (y i - (u i : ZMod B)))

variable [NeZero B]
lemma mk_list_near (s : Step t ε) {d : α → ℝ} {u : α → Jet}
    (h : ∀ i, Near t ε D (d i) (u i)) (x : Vec α n) :
    Near t ε ((10*D)^n) (∏ i, d (x i)) (liftJ u x) := by
  induction n with
  | zero =>
    simp only [prod_empty,univ_eq_empty,liftJ,pow_zero]
    exact Near.pure s (by norm_num)
  | succ n ih =>
    rw [liftJ,Fin.prod_univ_succ,pow_succ']
    exact (h (x 0)).mix (ih (fun i => x i.succ)) s

def Fits (F : Frame (ZMod B) C) (d : ZMod B → ℝ) (r : ZMod B) (t ε D : ℝ) :=
  ∀ (j : Fin 4) (y : ZMod B),
    Near t ε D (halfA d r (y+j.val*r)) (F.u j y) ∧
    Near t ε D (halfG d r (y+j.val*r)) (F.v j y)

lemma modes_near (s : Step t ε) {F : Frame (ZMod B) C}
    {d : ZMod B → ℝ} {r : ZMod B} (h : Fits F d r t ε D)
    (x : Vec (ZMod B) n) :
    Near t ε ((10*D)^n + (10*D)^n) (modes d r x) (F.prof x) := by
  unfold modes panel
  rw [av_add]
  refine Near.plus (Near.avg (fun i => ?_)) (Near.avg (fun i => ?_))
  · exact mk_list_near s (fun y => (h i y).1) x
  · exact mk_list_near s (fun y => (h i y).2) x

def tags (n q : ℕ) := masks n q ++ (masks n q ++ masks n q)
def maskC (D : ℝ) (n : ℕ) := ((10*D)^(n+1)+(10*D)^(n+1)) + (n+2 : ℝ)^3 * D^(n+1)

lemma tags_near (s : Step t ε) (q : ℕ) (r : ZMod B) (hr : r = -(q:ZMod B))
    (h8 : 8*r=0) (hn : Even (n+1)) {F : Frame (ZMod B) C}
    {d : ZMod B → ℝ} (h : Fits F d r t ε D) (hd : ∀ y, |d y| ≤ D)
    (x : Vec (ZMod B) (n+1)) :
    Near t ε (maskC D n) (draw t (tags n q) (event d x)) (F.prof x) := by
  have d0 : 0 ≤ D := (abs_nonneg _).trans (hd 0)
  apply (modes_near s h x).pert _ (by positivity : (0:ℝ) ≤ ((n:ℝ)+2)^3*D^(n+1))
  rw [← masks_fair q d r hr h8 x]
  refine (Draw.three s.ht _ _ (event_le hd x) (masks_fixed q d r hr h8 hn x)).trans ?_
  have l : ((masks n q).length:ℝ) = n+2 := by simp [masks];ring
  rw [l]
  nlinarith only [mul_le_mul_of_nonneg_left s.he
     (show 0 ≤ ((n:ℝ)+2)^3*D^(n+1) by positivity)]
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {n B : ℕ}

def value (B : ℕ) : {n : ℕ} → Vec ℕ n → ℕ
  | 0, _ => 0
  | _ + 1, x => x 0 + B * value B (fun i => x i.succ)

lemma value_add (x y : Vec ℕ n) : value B (x+y) = value B x + value B y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun i => x i.succ) (fun i => y i.succ)
    simp only [Pi.add_def] at h
    simp only [value,Pi.add_apply,h];ring

lemma value_zero (B n : ℕ) : value B (0 : Vec ℕ n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + B * value B (0 : Vec ℕ n) = 0
    simp [ih]

lemma value_sum (B : ℕ) (a : List (Vec ℕ n)) :
    (a.map (value B)).sum = value B a.sum := by
  induction a <;> simp_all [value_zero,value_add]

def pack (x : Vec (ZMod B) n) := value B (fun j => (x j).val)

lemma pack_succ (x : Vec (ZMod B) (n+1)) :
    pack x = (x 0).val + B * pack (fun i => x i.succ) := rfl

variable [NeZero B]
lemma pack_lt (x : Vec (ZMod B) n) : pack x < B^n := by
  induction n with
  | zero => simp [pack,value]
  | succ n ih =>
    rw [pack_succ,pow_succ']
    have h := Nat.mul_le_mul_left B (Nat.succ_le_of_lt (ih (fun i => x i.succ)))
    rw [Nat.mul_succ] at h
    exact lt_of_lt_of_le (by have := ZMod.val_lt (x 0); omega) h

lemma pack_inj : Function.Injective (pack (B := B) (n := n)) := by
  induction n with
  | zero => intro i j _; exact Subsingleton.elim i j
  | succ n ih =>
    intro x y h
    rw [pack_succ,pack_succ] at h
    have r := congrArg (fun z => z % B) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ZMod.val_lt _)] at r
    rw [r] at h
    have z := ih (Nat.eq_of_mul_eq_mul_left (NeZero.pos B) (Nat.add_left_cancel h))
    funext i
    cases i using Fin.cases with
    | zero => exact ZMod.val_injective _ r
    | succ j => exact congrFun z j

def packEquiv (B : ℕ) [NeZero B] (n : ℕ) : Vec (ZMod B) n ≃ Fin (B^n) :=
  Equiv.ofBijective (fun x => ⟨pack x,pack_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => pack_inj (congrArg Fin.val h),by simp [Vec,ZMod.card]⟩)

lemma pack_split (x : Vec (ZMod B) (n+1)) (z t : ℕ) :
    hit (dig (B^(n+1)) (z+B*t)) (packEquiv B (n+1) x) =
      hit (z:ZMod B) (x 0) *
      hit (dig (B^n) (z/B+t)) (packEquiv B n (fun i => x i.succ)) := by
  let y := fun i : Fin n => x i.succ
  have h₀ : ((z:ZMod B) = x 0) ↔ z%B=(x 0).val :=
    (ZMod.val_injective _).eq_iff.symm.trans (by rw [ZMod.val_natCast])
  have h1 : (z+B*t) % (B^(n+1)) = z%B + B*((z/B+t)%(B^n)) := by
    have q : z%B+B*((z/B+t)%(B^n)) < B^(n+1) := by
      have w := Nat.mul_le_mul_left B
        (Nat.succ_le_of_lt (Nat.mod_lt (z/B+t) (pow_pos (NeZero.pos B) n)))
      rw [Nat.mul_succ] at w
      rw [pow_succ']
      exact lt_of_lt_of_le (by have := Nat.mod_lt z (NeZero.pos B); omega) w
    have r : z+B*t = z%B + B*((z/B+t)%(B^n)) + B^(n+1)*((z/B+t)/(B^n)) := by
      rw [pow_succ',add_assoc,mul_assoc B (B^n),← mul_add, Nat.mod_add_div,
        mul_add,← add_assoc,Nat.mod_add_div]
    conv_lhs => lhs; rw [r]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q]
  have e : (dig (B^(n+1)) (z+B*t) = packEquiv B (n+1) x) ↔
      (z:ZMod B) = x 0 ∧ dig (B^n) (z/B+t) = packEquiv B n y := by
    rw [h₀,Fin.ext_iff,Fin.ext_iff]
    change (z+B*t)%(B^(n+1)) = pack x ↔ z%B=(x 0).val ∧ (z/B+t)%(B^n)=pack y
    rw [h1,pack_succ]
    constructor
    · intro h
      have a := congrArg (fun j => j%B) h
      simp only [Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.mod_eq_of_lt (ZMod.val_lt _)] at a
      rw [a] at h
      exact ⟨a,Nat.eq_of_mul_eq_mul_left (NeZero.pos B) (Nat.add_left_cancel h)⟩
    · rintro ⟨a,b⟩; rw [a,b]
  simp only [hit,e,y]
  split_ifs <;> norm_num <;> tauto

lemma pack_block (x : Vec (ZMod B) (n+1)) (h k i y : ℕ) :
    hit (dig (B^(n+1)) (h+B*k+(i+B*y))) (packEquiv B (n+1) x) =
      hit ((h+i:ℕ):ZMod B) (x 0) *
      hit (dig (B^n) (((h+i)/B+k)+y)) (packEquiv B n (fun j => x j.succ)) := by
  rw [show h+B*k+(i+B*y)=h+i+B*(k+y) by ring, pack_split,Nat.add_assoc ((h+i)/B)]

end Overlap
end

noncomputable section
namespace Overlap
open Finset

namespace Draw
variable {t D : ℝ}

lemma weigh {A : Type} [AddCommMonoid A]
    (w : List A) (lim : A → Prop)
    (ok : ∀ f g : A → ℝ, (∀ i, lim i → f i ≤ g i) → draw t w f ≤ draw t w g)
    (a f : A → ℝ) (z : ℝ) (ap : ∀ i, 0 ≤ a i)
    (h : ∀ i, lim i → |f i-z| ≤ D) :
    |draw t w (fun i => a i * f i) - z * draw t w a| ≤ D * draw t w a := by
  rw [abs_le]
  constructor
  · rw [← neg_mul,← mul,← mul,← sub]
    apply ok
    intro i hi
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp (h i hi)).1 (ap i)]
  · rw [← mul,← mul,← sub]
    apply ok
    intro i hi
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp (h i hi)).2 (ap i)]

end Draw

variable {B n T H : ℕ} [NeZero B] {D t ε : ℝ} {w : List ℕ}

def localD (w : List ℕ) (t : ℝ) (h : ℕ) (x : ZMod B) :=
  (B:ℝ)*draw t w (fun i => hit ((h+i:ℕ):ZMod B) x)

def packed (w : List ℕ) (t : ℝ) (h : ℕ) (v : Vec ℕ n) (x : Vec (ZMod B) n) :=
  den (B^n) (stack B w n) t (h+value B v) (packEquiv B n x)

lemma packed_rec (w : List ℕ) (t : ℝ) (h : ℕ)
    (v : Vec ℕ (n+1)) (x : Vec (ZMod B) (n+1)) :
    packed w t h v x = (B:ℝ) * draw t w (fun i =>
      hit ((h+v 0+i:ℕ):ZMod B) (x 0) *
        packed w t ((h+v 0+i)/B) (fun j => v j.succ) (fun j => x j.succ)) := by
  unfold packed den cell
  rw [stack_succ,value,← add_assoc h (v 0)]
  simp only [pack_block,Draw.mul,Nat.cast_pow,Nat.cast_mul,pow_succ']
  rw [mul_assoc]
  congr 1
  rw [← Draw.mul]
  exact congrArg (draw t w) (funext fun i => mul_left_comm _ _ _)

def Width (B H T : ℕ) (w : List ℕ) :=
  ∀ h ≤ H, ∀ v ≤ T, ∀ i ≤ w.sum, (h+v+i)/B ≤ H

lemma width_carry (hw : Width B H T w) {v : Vec ℕ n} (hv : ∀ i, v i ≤ T)
    (h : ℕ) (hh : h ≤ H) :
    (h + value B v + (stack B w n).sum)/(B^n) ≤ H := by
  induction n generalizing h with
  | zero => simpa [value,stack]
  | succ n ih =>
    rw [value,stack,List.sum_append,scale_sum,show
      h+(v 0+B*value B (fun i => v i.succ))+(w.sum+B*(stack B w n).sum) =
      h+v 0+w.sum+B*(value B (fun i => v i.succ)+(stack B w n).sum) by ring,
      pow_succ',← Nat.div_div_eq_div_mul,digit_div,← add_assoc]
    exact ih (v := fun i => v i.succ) (fun i => hv i.succ) _ (hw h hh _ (hv 0) _ le_rfl)

def accum (D : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 2*D*accum D n + D*D^n

lemma accum_nn (hd : 0 ≤ D) (n : ℕ) : 0 ≤ accum D n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [accum]; positivity

lemma digit_mul {a p r z : ℝ} (hd : 0 ≤ D) (he : 0 ≤ ε) (hs : ε ≤ 1)
    (ha : |a| ≤ D) (hp : |p-a| ≤ D*ε)
    (hz : |z| ≤ D^n) (hr : |r-z*p| ≤ accum D n * ε * p) :
    |r-a*z| ≤ accum D (n+1) * ε := by
  have h : p ≤ 2*D := by linarith [(abs_le.mp hp).2,(abs_le.mp ha).2,mul_le_of_le_one_right hd hs]
  have f := mul_le_mul_of_nonneg_left h (mul_nonneg (accum_nn hd n) he)
  have k : |z*(p-a)| ≤ D^n*(D*ε) := by
    rw [abs_mul]; exact mul_le_mul hz hp (abs_nonneg _) (pow_nonneg hd _)
  rw [show r-a*z=(r-z*p)+z*(p-a) by ring,accum]
  apply (abs_add_le _ _).trans
  linarith only [f,k,hr]

lemma packed_bound (s : Step t ε) (hw : Width B H T w)
    {d : ZMod B → ℝ} (hd : ∀ y, |d y| ≤ D)
    (he : ∀ h ≤ H, ∀ y, |localD w t h y - d y| ≤ D*ε)
    (h : ℕ) (hh : h ≤ H) (v : Vec ℕ n) (hv : ∀ i, v i ≤ T) (x : Vec (ZMod B) n) :
    |packed w t h v x - event d x v| ≤ accum D n * ε := by
  induction n generalizing h with
  | zero =>
    have z : ∀ a b : Fin (B^0), a=b := by
      intro a b
      apply Fin.ext
      have e : a.val < 1 := lt_of_lt_of_eq a.isLt (pow_zero _)
      have f : b.val < 1 := lt_of_lt_of_eq b.isLt (pow_zero _)
      omega
    have zz (a b : Fin (B^0)) : hit a b = 1 := if_pos (z a b)
    simp only [packed,den,cell,stack,draw,zz]
    simp [event,accum]
  | succ n ih =>
    let vs := fun i : Fin n => v i.succ
    let xs := fun i : Fin n => x i.succ
    let f (i : ℕ) := packed w t ((h+v 0+i)/B) vs xs
    let k (i : ℕ) := hit ((h+v 0+i:ℕ):ZMod B) (x 0)
    have a : localD w t h (x 0 - (v 0 : ZMod B)) = (B:ℝ)*draw t w k := by
      unfold localD
      congr 1
      apply congrArg (draw t w); funext i
      have u : ((h+v 0+i:ℕ):ZMod B) = ((h+i:ℕ):ZMod B) + (v 0 : ZMod B) := by push_cast;ring
      simp only [hit,k,u,eq_sub_iff_add_eq]
    have e := he h hh (x 0 - (v 0 : ZMod B))
    rw [a] at e
    have r := Draw.weigh w (fun i => i ≤ w.sum)
      (fun _ _ => Draw.support s.ht w) k f (event d xs vs)
      (fun i => by unfold k hit; split <;> norm_num)
      (fun i hi => ih _ (hw h hh _ (hv 0) _ hi) vs (fun j => hv j.succ) xs)
    rw [packed_rec]
    conv_lhs => arg 1; rhs; unfold event; rw [Fin.prod_univ_succ]
    refine digit_mul ((abs_nonneg _).trans (hd 0)) s.nn s.hs (hd _) e
      (event_le hd xs vs) ?_
    have u := mul_le_mul_of_nonneg_left r (Nat.cast_nonneg B (α := ℝ))
    rw [← abs_of_nonneg (Nat.cast_nonneg B (α := ℝ)),← abs_mul] at u
    rw [abs_of_nonneg (Nat.cast_nonneg B (α := ℝ))] at u
    rw [mul_sub,mul_left_comm (B:ℝ) (event d xs vs),mul_left_comm (B:ℝ) (accum D n * ε)] at u
    exact u
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {n B H T q : ℕ} [NeZero B] {C t D ε : ℝ} {w : List ℕ}

lemma Draw.vec_le (ht : |t| ≤ 1) (w : List (Vec ℕ n)) {f g : Vec ℕ n → ℝ}
    (h : ∀ i ≤ w.sum, f i ≤ g i) : draw t w f ≤ draw t w g := by
  obtain ⟨q,r⟩ := Draw.bin ht
  induction w generalizing f g with
  | nil => exact h 0 (by simp)
  | cons a w ih =>
    rw [draw,draw]
    rw [List.sum_cons] at h
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun i hi =>
      h i (hi.trans (le_add_self)))) q)
      (mul_le_mul_of_nonneg_left (ih (fun i hi => h (a+i) (add_le_add_right hi a))) r)

lemma Draw.vec_abs (ht : |t| ≤ 1) (w : List (Vec ℕ n)) {f g : Vec ℕ n → ℝ}
    (h : ∀ i ≤ w.sum, |f i - g i| ≤ C) :
    |draw t w f - draw t w g| ≤ C := by
  rw [← Draw.sub]
  exact abs_le.mpr ⟨(Draw.norm (t := t) w (-C)).ge.trans
      (Draw.vec_le ht w fun i hi => (abs_le.mp (h i hi)).1),
    (Draw.vec_le ht w fun i hi => (abs_le.mp (h i hi)).2).trans (Draw.norm _ _).le⟩

def block (n B q : ℕ) (w : List ℕ) :=
  (tags n q).map (value B) ++ stack B w (n+1)

lemma block_one (hw : 1 ∈ w) (n B q : ℕ) : 1 ∈ block n B q w := by
  apply List.mem_append_right
  rw [stack]
  exact List.mem_append_left _ hw

lemma block_carry (hw : Width B H T w)
    (hm : ∀ i, (tags n q).sum i ≤ T) : Carry (B^(n+1)) H (block n B q w) := by
  intro h hh x hx
  apply le_trans (Nat.div_le_div_right (Nat.add_le_add_left hx h))
  rw [block,List.sum_append,value_sum,← add_assoc]
  exact width_carry hw hm h hh

lemma block_mass (t : ℝ) (w : List ℕ) (q h : ℕ) (x : Vec (ZMod B) (n+1)) :
    den (B^(n+1)) (block n B q w) t h (packEquiv B (n+1) x) =
      draw t (tags n q) (fun v => packed w t h v x) := by
  rw [den,cell,block, Draw.append, Draw.map _ (value B) (value_zero B (n+1)) value_add]
  simp only [packed,den,cell,Draw.mul,← add_assoc]

def blockC (D : ℝ) (n : ℕ) := maskC D n + accum D (n+1)

lemma block_near (s : Step t ε) (hw : Width B H T w) (hm : ∀ i, (tags n q).sum i ≤ T)
    {r : ZMod B} (hr : r = -(q:ZMod B)) (h8 : 8*r=0) (hn : Even (n+1))
    {F : Frame (ZMod B) C} {d : ZMod B → ℝ} (fd : Fits F d r t ε D)
    (hd : ∀ y, |d y| ≤ D)
    (he : ∀ h ≤ H, ∀ y, |localD w t h y - d y| ≤ D*ε)
    (h : ℕ) (hh : h ≤ H) (x : Vec (ZMod B) (n+1)) :
    Near t ε (blockC D n) (den (B^(n+1)) (block n B q w) t h (packEquiv B (n+1) x))
      (F.prof x) := by
  rw [block_mass]
  refine (tags_near s q r hr h8 hn fd hd x).pert
    (Draw.vec_abs s.ht _ (fun v hv => packed_bound s hw hd he h hh v
      (fun i => (hv i).trans (hm i)) x)) (accum_nn ((abs_nonneg _).trans (hd 0)) _)
end Overlap
end

noncomputable section
namespace Overlap
open Finset

/- Taylor coefficients before any grouping of outcomes. -/
def symmStep (a : ℕ) (f : ℕ → ℝ) := fun y : ℕ => (f y+f (a+y))/2
def diffStep (a : ℕ) (f : ℕ → ℝ) := fun y : ℕ => (f (a+y)-f y)/2

def linear : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a::w,f => linear w (symmStep a f) + draw 0 w (diffStep a f)
def quad : List ℕ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a::w,f => quad w (symmStep a f) + linear w (diffStep a f)

def expand (w : List ℕ) (f : ℕ → ℝ) : Jet :=
  ⟨draw 0 w f, linear w f, quad w f⟩

lemma symm_draw (w : List ℕ) (a : ℕ) (f : ℕ → ℝ) :
    draw 0 w (symmStep a f) = draw 0 (a::w) f := by
  have h (f : ℕ → ℝ) (i : ℕ) : symmStep a f i = 1/2 * (f i + f (a+i)) := by
    unfold symmStep;ring
  simp only [show symmStep a f = _ from funext (h f),Draw.mul,Draw.add,draw];ring

lemma diff_draw (w : List ℕ) (a : ℕ) (f : ℕ → ℝ) :
    draw 0 w (diffStep a f) =
    (draw 0 w (fun x => f (a+x))-draw 0 w f)/2 := by
  have h : diffStep a f = fun x => 1/2*(f (a+x)-f x) := by
    funext;unfold diffStep;ring
  rw [h,Draw.mul,Draw.sub];ring

lemma draw_cons (w : List ℕ) (a : ℕ) (f : ℕ → ℝ) (t : ℝ) :
    draw t (a::w) f = draw t w (symmStep a f) + t * draw t w (diffStep a f) := by
  have e : symmStep a f = fun x => 1/2*(f x+f (a+x)) := by
    funext;unfold symmStep;ring
  have h : diffStep a f = fun x => 1/2*(f (a+x)-f x) := by
    funext;unfold diffStep;ring
  rw [e,h,Draw.mul,Draw.mul,Draw.add,Draw.sub,draw];ring

lemma spin_add (w : List ℕ) (f g : ℕ → ℝ) :
    linear w (fun i => f i + g i) = linear w f + linear w g ∧
    quad w (fun i => f i + g i) = quad w f + quad w g := by
  induction w generalizing f g with
  | nil => simp [linear,quad]
  | cons a w ih =>
    have e : symmStep a (fun i => f i + g i) =
        fun i => symmStep a f i + symmStep a g i := by funext; unfold symmStep; ring
    have h : diffStep a (fun i => f i + g i) =
        fun i => diffStep a f i + diffStep a g i := by funext; unfold diffStep; ring
    simp only [linear,quad,e,h,Draw.add,(ih _ _).1,(ih _ _).2]
    constructor <;> ring

lemma spin_scale (w : List ℕ) (r : ℝ) (f : ℕ → ℝ) :
    linear w (fun i => r * f i) = r * linear w f ∧
    quad w (fun i => r * f i) = r * quad w f := by
  induction w generalizing f with
  | nil => simp [linear,quad]
  | cons a w ih =>
    have e : symmStep a (fun i => r * f i) =
        fun i => r * symmStep a f i := by funext; unfold symmStep; ring
    have h : diffStep a (fun i => r * f i) =
        fun i => r * diffStep a f i := by funext; unfold diffStep; ring
    simp only [linear,quad,e,h,Draw.mul,(ih _).1,(ih _).2]
    constructor <;> ring

def mag (w : List ℕ) (f : ℕ → ℝ) := draw 0 w fun x => |f x|

lemma mag_nn (w : List ℕ) (f : ℕ → ℝ) : 0 ≤ mag w f :=
  Draw.nn (by norm_num) w fun i => abs_nonneg _

lemma abs_mag (w : List ℕ) (f : ℕ → ℝ) : |draw 0 w f| ≤ mag w f := by
  rw [abs_le]
  unfold mag
  rw [← Draw.neg]
  exact ⟨Draw.mono (by norm_num) _ (fun i => neg_abs_le _),
    Draw.mono (by norm_num) _ (fun i => le_abs_self _)⟩

lemma mag_smaller (a : ℕ) (w : List ℕ) (f : ℕ → ℝ) :
    mag w (symmStep a f) ≤ mag (a::w) f ∧ mag w (diffStep a f) ≤ mag (a::w) f := by
  unfold mag
  rw [← symm_draw]
  constructor <;> apply Draw.mono (by norm_num) <;> intro i
  · unfold symmStep
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
  · unfold diffStep symmStep
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),add_comm |f i|]
    exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)

lemma count_est (w : List ℕ) (f : ℕ → ℝ) :
    |linear w f| ≤ w.length * mag w f ∧ |quad w f| ≤ (w.length:ℝ)^2 * mag w f := by
  induction w generalizing f with
  | nil => simp [linear,quad]
  | cons a w ih =>
    obtain ⟨u,v⟩ := mag_smaller a w f
    have e := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) w.length)
    have g := mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) w.length)
    have d := mul_le_mul_of_nonneg_left u (sq_nonneg (w.length:ℝ))
    rw [linear,quad,List.length_cons,Nat.cast_succ]
    constructor
    · apply (abs_add_le _ _).trans
      linarith only [e,(ih (symmStep a f)).1,abs_mag w (diffStep a f),v]
    · apply (abs_add_le _ _).trans
      have b := mag_nn (a::w) f
      linarith only [(ih (symmStep a f)).2,(ih (diffStep a f)).1,g,d,b,
        mul_nonneg (Nat.cast_nonneg w.length) b]

lemma count_rem (w : List ℕ) (t : ℝ) (h : w.length*|t| ≤ 1) (f : ℕ → ℝ) :
    |draw t w f - (expand w f).eval t| ≤
    (w.length:ℝ)^3*|t|^3*mag w f := by
  induction w generalizing f with
  | nil => simp [expand,Jet.eval,draw,linear,quad]
  | cons a w ih =>
    rw [List.length_cons,Nat.cast_succ] at h ⊢
    have hk : (w.length:ℝ)*|t| ≤ 1 := by linarith [abs_nonneg t]
    let u := symmStep a f
    let v := diffStep a f
    have ee : draw t (a::w) f - (expand (a::w) f).eval t =
        draw t w u - (expand w u).eval t + t*(draw t w v - (expand w v).eval t)
          + t^3*quad w v := by
      rw [draw_cons]
      simp only [u,v,expand,Jet.eval,linear,quad,symm_draw]
      ring
    rw [ee]
    obtain ⟨su,sv⟩ := mag_smaller a w f
    let m := mag (a::w) f
    let k : ℝ := w.length
    have zp : 0 ≤ k := by unfold k; positivity
    have z := mag_nn (a::w) f
    have e : |draw t w u - (expand w u).eval t| ≤ k^3*|t|^3*m :=
      (ih hk u).trans (mul_le_mul_of_nonneg_left su (by positivity))
    have g : |draw t w v - (expand w v).eval t| ≤ k^3*|t|^3*m :=
      (ih hk v).trans (mul_le_mul_of_nonneg_left sv (by positivity))
    have p : |quad w v| ≤ k^2*m :=
      (count_est w v).2.trans (mul_le_mul_of_nonneg_left sv (sq_nonneg _))
    refine (abs_add_le _ _).trans (le_trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add e (le_trans (abs_mul _ _).le
        (mul_le_mul_of_nonneg_left g (abs_nonneg t)))))
        ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left p (abs_nonneg _)))) ?_)
    rw [abs_pow]
    have gh : k^3+|t| * k^3+k^2 ≤ (k+1)^3 := by
      have kx : k*|t| ≤ 1 := hk
      linarith [mul_le_mul_of_nonneg_left kx (sq_nonneg k),sq_nonneg k]
    have aux := mul_le_mul_of_nonneg_right gh
      (mul_nonneg (pow_nonneg (abs_nonneg t) 3) (show 0 ≤ m from z))
    change k^3*|t|^3*m + |t| * (k^3*|t|^3*m) + |t|^3*(k^2*m) ≤ (k+1)^3*|t|^3*m
    linarith only [aux]

end Overlap
end

noncomputable section
namespace Overlap
open Finset

def gauge (w : List ℕ) (r : ℕ → ℝ) := (w.map r).sum

lemma step_cross (a b : ℕ) (f : ℕ → ℝ) :
    diffStep b (symmStep a f) = symmStep a (diffStep b f) := by
  funext i
  unfold diffStep symmStep; rw [add_left_comm a b]; ring

lemma slope_bound (w : List ℕ) (f : ℕ → ℝ) (r : ℕ → ℝ) (D : ℝ)
    (h : ∀ a v, w.Perm (a::v) → |draw 0 v (diffStep a f)| ≤ r a * D) :
    |linear w f| ≤ gauge w r * D := by
  induction w generalizing f with
  | nil => simp [gauge,linear]
  | cons a w ih =>
    have q : |linear w (symmStep a f)| ≤ gauge w r * D := by
      apply ih
      intro b v p
      rw [step_cross,symm_draw]
      exact h b (a::v) ((p.cons a).trans (List.Perm.swap _ _ _))
    rw [linear]
    apply (abs_add_le _ _).trans
    have z : gauge (a::w) r = r a + gauge w r := by simp [gauge]
    rw [z]; linarith only [q,h a w (List.Perm.refl _)]

lemma curve_bound (w : List ℕ) (f : ℕ → ℝ) (r : ℕ → ℝ) (D : ℝ)
    (hr : ∀ i, 0 ≤ r i) (hd : 0 ≤ D)
    (h : ∀ a b v, w.Perm (a::b::v) →
      |draw 0 v (diffStep b (diffStep a f))| ≤ r b * (r a * D)) :
    |quad w f| ≤ (gauge w r)^2 * D := by
  induction w generalizing f with
  | nil => simp [gauge,quad]
  | cons i w ih =>
    have q : |quad w (symmStep i f)| ≤ (gauge w r)^2 * D := by
      apply ih
      intro a b v p
      rw [step_cross,step_cross,symm_draw]
      exact h a b (i::v) (((p.cons i).trans (List.Perm.swap _ _ _)).trans
        ((List.Perm.swap _ _ _).cons a))
    have e := slope_bound w (diffStep i f) r (r i * D)
      (fun b v p => h i b v (p.cons i))
    have nn : 0 ≤ gauge w r := List.sum_nonneg (by
      intro y hy; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy; exact hr _)
    have z : gauge (i::w) r = r i + gauge w r := by simp [gauge]
    rw [quad,z]
    apply (abs_add_le _ _).trans
    linarith only [q,e,mul_nonneg (sq_nonneg (r i)) hd,mul_nonneg nn (mul_nonneg (hr i) hd)]

lemma reflected (w : List ℕ) (f g : ℕ → ℝ)
    (h : ∀ i ≤ w.sum, f i = g (w.sum-i)) :
    draw 0 w f = draw 0 w g ∧ linear w f = -linear w g := by
  induction w generalizing f g with
  | nil => simpa [draw,linear] using h 0 (by simp)
  | cons a w ih =>
    have e (i) (hi : i ≤ w.sum) : f i = g (a+(w.sum-i)) ∧ f (a+i) = g (w.sum-i) := by
      rw [List.sum_cons] at h
      exact ⟨(h _ (by omega)).trans (congrArg g (by omega)),
        (h _ (by omega)).trans (congrArg g (by omega))⟩
    obtain ⟨p,q⟩ := ih (symmStep a f) (symmStep a g) (by
      intro i hi
      unfold symmStep
      rw [(e i hi).1,(e i hi).2,add_comm (g _)])
    have z := (ih (diffStep a f) (fun i => -diffStep a g i) (by
      intro i hi; unfold diffStep; rw [(e i hi).1,(e i hi).2]; ring)).1
    rw [Draw.neg] at z
    rw [linear,linear,q,z,← symm_draw,← symm_draw,p]
    exact ⟨rfl,by ring⟩
end Overlap
end

noncomputable section
namespace Overlap
open Finset

def tape : ℕ → List ℕ
  | 0 => []
  | k+1 => (2^k) :: tape k

lemma tape_length (k : ℕ) : (tape k).length = k := by
  induction k <;> simp_all [tape]
lemma tape_width (k : ℕ) : (tape k).sum+1=2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tape, List.sum_cons,add_assoc,ih,pow_succ]; omega

lemma tape_mono {k m : ℕ} (h : k ≤ m) (a : ℕ) (ha : a ∈ tape k) : a ∈ tape m := by
  induction m, h using Nat.le_induction with
  | base => exact ha
  | succ i _ ih => rw [tape]; exact List.mem_cons_of_mem _ ih

lemma tape_distinct (k : ℕ) : (tape k).Nodup := by
  induction k with
  | zero => simp [tape]
  | succ k ih =>
    rw [tape,List.nodup_cons]
    refine ⟨?_,ih⟩
    intro h
    have z := (List.perm_cons_erase h).sum_eq
    have e := tape_width k
    rw [List.sum_cons] at z
    omega

lemma take_from (u v : List ℕ) (h : ∀ i, u.count i ≤ v.count i) :
    ∃ l : List ℕ, v.Perm (u ++ l) := by
  induction u generalizing v with
  | nil => exact ⟨v,List.Perm.refl _⟩
  | cons a u ih =>
    have ha : a ∈ v := List.count_pos_iff.mp
      (lt_of_lt_of_le (List.count_pos_iff.mpr (List.mem_cons_self ..)) (h a))
    have p := List.perm_cons_erase ha
    obtain ⟨l,hl⟩ := ih (v.erase a) (by
      intro i
      have e := h i
      rw [p.count_eq i,List.count_cons,List.count_cons] at e
      omega)
    exact ⟨l,p.trans (hl.cons _)⟩

lemma tape_fair (k : ℕ) (f : ℕ → ℝ) :
    draw 0 (tape k) f = (∑ i ∈ range (2^k), f i) / ((2:ℝ)^k) := by
  induction k generalizing f with
  | zero => simp [tape,draw]
  | succ k ih =>
    rw [tape,draw,ih,ih,pow_succ,Nat.mul_two,sum_range_add,pow_succ]
    ring

def smallT (k : ℕ) := tape k ++ tape k ++ tape k ++ tape k
def pairT (k : ℕ) := tape (k+10) ++ tape (k+10)
def tailT (k : ℕ) := smallT k ++ pairT k
def big (k : ℕ) : ℕ := 2^(k+10)
def rad (k : ℕ) : ℕ := 4*big k
def column (k : ℕ) := big k :: tailT k
lemma big_eq (k : ℕ) : big k = 1024 * 2^k := by unfold big; rw [pow_add,mul_comm];rfl
lemma big_pos (k : ℕ) : 0 < big k := by unfold big; positivity
lemma rad_pos (k : ℕ) : 0 < rad k := by unfold rad big; positivity
instance instRad (k : ℕ) : NeZero (rad k) := ⟨(rad_pos _).ne'⟩

lemma col_size (k : ℕ) : (column k).length = 6*k+21 := by
  simp [column,tailT,pairT,smallT,tape_length];omega
lemma pair_width (k : ℕ) : (pairT k).sum = 2*(big k-1) := by
  simp only [pairT,List.sum_append,big]
  have h := tape_width (k+10)
  omega
lemma small_width (k : ℕ) : (smallT k).sum = 4*(2^k-1) := by
  simp only [smallT,List.sum_append]; have h := tape_width k;omega
lemma col_width (k : ℕ) : (column k).sum ≤ rad k := by
  rw [column,List.sum_cons,tailT,List.sum_append,pair_width,small_width,rad,big_eq];omega

lemma col_one (k : ℕ) : 1 ∈ column k := by
  have h := tape_mono (show 1 ≤ k+10 by omega) 1 (by simp [tape])
  simp [column,tailT,pairT,h]

lemma triple_subset (k : ℕ) {v : List ℕ} (h : ∀ a, (column k).count a ≤ v.count a + 2) :
    ∃ l : List ℕ, v.Perm ((tape k ++ tape k ++ tape k) ++ l) := by
  apply take_from
  intro a
  simp only [List.count_append]
  by_cases ha : a ∈ tape k
  · have m := List.count_eq_one_of_mem (tape_distinct k) ha
    have p := List.count_eq_one_of_mem (tape_distinct (k+10)) (tape_mono (by omega) a ha)
    have z := h a
    simp only [column,List.count_cons,tailT,pairT,smallT,List.count_append,m,p] at z
    omega
  · have z := mt List.count_pos_iff.mp ha
    omega

lemma unbroken (k a : ℕ) (v : List ℕ) (h : (tailT k).Perm (a::v)) :
    ∃ l : List ℕ, v.Perm (tape (k+10) ++ l) := by
  apply take_from
  intro i
  have z := h.count_eq i
  simp only [tailT,pairT,List.count_append,List.count_cons] at z
  split at z <;> omega
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {B k : ℕ}

def spur (x : ZMod B) (i : ℕ) := (B:ℝ) * hit (i:ZMod B) x

lemma spur_pos (x : ZMod B) (i : ℕ) : 0 ≤ spur x i := by
  simp only [spur,hit]; split <;> positivity

def smooth (w : List ℕ) (f : ℕ → ℝ) (z : ℕ) := draw 0 w fun i => f (z+i)
lemma smooth_step (w : List ℕ) (f : ℕ → ℝ) (a z : ℕ) :
    smooth w (diffStep a f) z = (smooth w f (z+a) - smooth w f z)/2 := by
  have e : (fun i => diffStep a f (z+i)) = diffStep a (fun i => f (z+i)) := by
    funext i; simp [diffStep,add_left_comm a z]
  unfold smooth
  rw [e,diff_draw]
  simp only [add_assoc]

lemma smooth_all (k : ℕ) (w : List ℕ) (f : ℕ → ℝ) (z : ℕ) :
    smooth (tape k ++ w) f z =
    (∑ i ∈ range (2^k), smooth w f (z+i))/(2:ℝ)^k := by
  simp only [smooth,Draw.append,tape_fair,add_assoc]

variable [NeZero B]
lemma smooth_first (hb : 2^k ≤ B) (w : List ℕ) (x : ZMod B) (z : ℕ) :
    |smooth (tape k ++ w) (spur x) z| ≤ B / (2:ℝ)^k := by
  have hh (y : ℕ) :
      |draw 0 (tape k) (fun j => spur x (z+(y+j)))| ≤ B/(2:ℝ)^k := by
    rw [tape_fair,abs_div,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [abs_of_nonneg (sum_nonneg (fun i _ => spur_pos x _))]
    by_cases e : ∃ i ∈ range (2^k), ((z+(y+i):ℕ):ZMod B) = x
    · obtain ⟨i,hi,he⟩ := e
      rw [sum_eq_single_of_mem i hi]
      · simp only [spur,hit,if_pos he,mul_one,le_refl]
      intro j hj hji
      have q : ((z+(y+j):ℕ):ZMod B) ≠ x := by
        rw [← he]
        intro h
        simp only [Nat.cast_add,add_right_inj] at h
        rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt
            (lt_of_lt_of_le (mem_range.mp hj) hb),Nat.mod_eq_of_lt
            (lt_of_lt_of_le (mem_range.mp hi) hb)] at h
        exact hji h
      simp only [spur,hit,if_neg q,mul_zero]
    · push Not at e
      rw [sum_eq_zero (fun i hi => by simp only [spur,hit,if_neg (e i hi),mul_zero])]
      positivity
  unfold smooth
  rw [Draw.perm _ _ List.perm_append_comm,Draw.append]
  exact Draw.bound (by norm_num) w hh

lemma move_range (f : ℕ → ℝ) (m a : ℕ) :
    (∑ i ∈ range m, (f (a+i) - f i)) =
      ∑ i ∈ range a, (f (m+i) - f i) := by
  rw [sum_sub_distrib,sum_sub_distrib]
  have e := sum_range_add f a m
  rw [add_comm a m,sum_range_add f m a] at e
  linarith

lemma smooth_gain (k : ℕ) (w : List ℕ) (f : ℕ → ℝ) (D : ℝ)
    (b : ∀ y, |smooth w f y| ≤ D) (a z : ℕ) :
    |smooth (tape k ++ w) (diffStep a f) z| ≤ (a:ℝ)*D/(2:ℝ)^k := by
  rw [smooth_all]
  have e (i : ℕ) : smooth w (diffStep a f) (z+i) =
      (smooth w f (z+(a+i)) - smooth w f (z+i))/2 := by
    rw [smooth_step,add_assoc,add_comm i a]
  simp only [e,← sum_div]
  rw [move_range (fun i => smooth w f (z+i)),abs_div,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => D+D) (fun i _ => (abs_sub _ _).trans
    (add_le_add (b _) (b _)))).trans ?_
  simp; ring_nf
  exact le_rfl
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {k : ℕ} {v : List ℕ}

def Spare (k : ℕ) (v : List ℕ) := ∀ a, (column k).count a ≤ v.count a + 2

lemma spare₀ (k : ℕ) : Spare k (column k) := fun _ => by omega
lemma spare₁ {a : ℕ} (p : (column k).Perm (a::v)) : Spare k v := by
  intro i
  rw [p.count_eq,List.count_cons];split <;> omega
lemma spare₂ {a b : ℕ} (p : (column k).Perm (a::b::v)) : Spare k v := by
  intro i
  rw [p.count_eq,List.count_cons,List.count_cons];split_ifs <;> omega

lemma rad_size (k : ℕ) : rad k = 4096*2^k := by rw [rad,big_eq];ring
lemma rad_real (k : ℕ) : (rad k:ℝ) = 4096*(2:ℝ)^k := by rw [rad_size];push_cast;ring

lemma spare_parts (h : Spare k v) :
    ∃ w, v.Perm (tape k ++ (tape k ++ (tape k ++ w))) := by
  obtain ⟨w,p⟩ := triple_subset k h
  exact ⟨w,by simpa only [List.append_assoc] using p⟩

lemma smooth_const (k : ℕ) (w : List ℕ) (x : ZMod (rad k)) (z : ℕ) :
    |smooth (tape k ++ w) (spur x) z| ≤ 4096 := by
  refine (smooth_first (k := k) (by rw [rad_size]; omega) w x z).trans ?_
  rw [rad_real,mul_div_cancel_right₀ _ (by positivity)]

lemma smooth_one (h : Spare k v) (x : ZMod (rad k)) (a z : ℕ) :
    |smooth v (diffStep a (spur x)) z| ≤ a * (4096/(2:ℝ)^k) := by
  obtain ⟨w,p⟩ := spare_parts h
  unfold smooth
  rw [Draw.perm _ _ p,← mul_div_assoc]
  exact smooth_gain _ _ _ _ (smooth_const k _ x) a z

lemma smooth_two (h : Spare k v) (x : ZMod (rad k)) (a b z : ℕ) :
    |smooth v (diffStep b (diffStep a (spur x))) z| ≤ b * (a * (4096/((2:ℝ)^k)^2)) := by
  obtain ⟨w,p⟩ := spare_parts h
  unfold smooth
  rw [Draw.perm _ _ p]
  refine (smooth_gain _ _ _ _ (smooth_gain _ _ _ _ (smooth_const k w x) a) b z).trans_eq ?_
  ring

lemma smooth_zero (h : Spare k v) (x : ZMod (rad k)) (z : ℕ) :
    |smooth v (spur x) z| ≤ 4096 := by
  obtain ⟨w,p⟩ := spare_parts h
  unfold smooth
  rw [Draw.perm _ _ p]
  exact smooth_const k _ _ _

lemma smooth0 (v : List ℕ) (f : ℕ → ℝ) : smooth v f 0 = draw 0 v f := by
  simp [smooth]

lemma hbound (k : ℕ) : gauge (column k) Nat.cast ≤ 4096*(2:ℝ)^k := by
  have e := Nat.cast_le (α := ℝ) |>.mpr (col_width k)
  rw [rad_real] at e
  simpa [gauge] using e

lemma coord_bound (k : ℕ) (x : ZMod (rad k)) :
    |linear (column k) (spur x)| ≤ 4096^2 ∧
    |quad (column k) (spur x)| ≤ 4096^3 := by
  constructor
  · apply (slope_bound _ _ Nat.cast (4096/(2:ℝ)^k) ?_).trans
    · exact (mul_le_mul_of_nonneg_right (hbound k) (by positivity)).trans_eq (by field_simp)
    intro a v p
    rw [← smooth0]
    exact smooth_one (spare₁ p) x a 0
  · apply (curve_bound _ _ Nat.cast (4096/((2:ℝ)^k)^2)
      (fun _ => by positivity) (by positivity) ?_).trans
    · have nn : 0 ≤ gauge (column k) Nat.cast := by
        apply List.sum_nonneg
        intro i hi; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi; positivity
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nn (hbound k) 2)
        (by positivity)).trans_eq (by field_simp)
    intro a b v p
    rw [← smooth0]
    exact smooth_two (spare₂ p) x a b 0
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {k : ℕ} {ε t : ℝ}

lemma smooth_limit (v : List ℕ) (f : ℕ → ℝ) (D : ℝ)
    (e : ∀ i, |smooth v f i| ≤ D) (a i : ℕ) :
    |smooth v (diffStep a f) i| ≤ D := by
  rw [smooth_step,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  exact (abs_sub _ _).trans (by linarith [e (i+a),e i])

lemma diff_est (k h : ℕ) (x : ZMod (rad k)) :
    let f := diffStep h (spur x)
    let w := column k
    let d : ℝ := h * (4096 / (2:ℝ)^k)
    |draw 0 w f| ≤ d ∧ |linear w f| ≤ w.length*d ∧ |quad w f| ≤ (w.length:ℝ)^2*d ∧
    mag w f ≤ 4096 := by
  let f := diffStep h (spur x)
  let d : ℝ := h * (4096/(2:ℝ)^k)
  have e (v : List ℕ) (p : Spare k v) (i : ℕ) : |smooth v f i| ≤ d :=
    smooth_one p x h i
  have o : gauge (column k) (fun _ => 1) = (column k).length := by simp [gauge]
  refine ⟨by rw [← smooth0]; exact e _ (spare₀ _) _, ?_, ?_, ?_⟩
  · rw [← o]
    apply slope_bound
    intro a v p
    rw [one_mul,← smooth0]
    exact smooth_limit v f d (e v (spare₁ p)) a 0
  · rw [← o]
    apply curve_bound _ _ _ _ (by intro; norm_num) (by positivity)
    intro a b v p
    rw [one_mul,one_mul,← smooth0]
    exact smooth_limit v _ d (smooth_limit v f d (e v (spare₂ p)) a) b 0
  · unfold mag
    have g (i) : |diffStep h (spur x) i| ≤ symmStep h (spur x) i := by
      rw [diffStep,symmStep,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [abs_of_nonneg (spur_pos _ _),add_comm] using abs_sub (spur x (h+i)) (spur x i)
    apply (Draw.mono (t := 0) (by norm_num) (column k) g).trans
    change draw 0 (column k) (symmStep h (spur x)) ≤ 4096
    rw [symm_draw, draw]
    have h₁ := (abs_le.mp (smooth_zero (spare₀ k) x h)).2
    have h₂ := (abs_le.mp (smooth_zero (spare₀ k) x 0)).2
    rw [smooth0] at h₂
    unfold smooth at h₁
    linarith

structure Fine (k : ℕ) (t ε : ℝ) : Prop where
  scale : Step t ε
  size : (column k).length * |t| ≤ 1
  small : ((column k).length:ℝ)^3 * |t|^3 ≤ ε
  wide : 1 / (2:ℝ)^k ≤ ε

def driftC (H : ℕ) : ℝ := 8192*(3*H+1)

lemma drift_error (s : Fine k t ε) (H h : ℕ) (hh : h ≤ H) (x : ZMod (rad k)) :
    |localD (column k) t h x - localD (column k) t 0 x| ≤ driftC H * ε := by
  let w := column k
  let f := diffStep h (spur x)
  let d : ℝ := h * (4096/(2:ℝ)^k)
  have id : localD w t h x - localD w t 0 x = 2 * draw t w f := by
    have e : f = fun i => (1/2)*((rad k:ℝ)*hit ((h+i:ℕ):ZMod (rad k)) x -
        (rad k:ℝ)*hit (i:ZMod (rad k)) x) := by funext i; simp only [f,diffStep,spur];ring
    simp only [localD,e,Draw.mul,Draw.sub,zero_add];ring
  have q : (w.length:ℝ)*|t| ≤ 1 := s.size
  have nn : 0 ≤ d := by unfold d; positivity
  obtain ⟨ha,hb,hc,hm⟩ := diff_est k h x
  have le : |(expand w f).eval t| ≤ 3*d := by
    have y : |t * linear w f| ≤ d := by
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left hb (abs_nonneg t)).trans ?_
      rw [← mul_assoc,mul_comm |t|]
      exact mul_le_of_le_one_left nn q
    have z : |t^2 * quad w f| ≤ d := by
      rw [abs_mul,abs_pow]
      refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans ?_
      rw [← mul_assoc,← mul_pow,mul_comm |t|]
      exact mul_le_of_le_one_left nn (pow_le_one₀ (by positivity) q)
    unfold Jet.eval expand
    change |draw 0 w f + t*linear w f + t^2*quad w f| ≤ _
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))).trans ?_
    change |draw 0 w f| ≤ d at ha
    linarith
  have d1 : d ≤ H*4096*ε := by
    have h' : (h:ℝ) ≤ H := by exact_mod_cast hh
    unfold d
    rw [show (h:ℝ)*(4096/2^k) = (h:ℝ)*4096*(1/2^k) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h' (by norm_num : (0:ℝ) ≤ 4096))
      s.wide (by positivity) (by positivity)
  have u : |draw t w f - (expand w f).eval t| ≤ ε * 4096 :=
    (count_rem w t q f).trans (mul_le_mul s.small hm (mag_nn _ _) s.scale.nn)
  change |localD w t h x - localD w t 0 x| ≤ _
  rw [id,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have j := abs_add_le (draw t w f - (expand w f).eval t) ((expand w f).eval t)
  rw [sub_add_cancel] at j
  unfold driftC
  linarith only [u,le,d1,j]
end Overlap
end

noncomputable section
namespace Overlap
open Finset

abbrev Circle (k : ℕ) := ZMod (rad k)
def arm (k : ℕ) := 512*2^k
def rho (k : ℕ) : Circle k := (arm k:ℕ)
def lane (k : ℕ) : Circle k := (big k:ℕ)
def wideC : ℝ := 4096^3

variable {k : ℕ} {t ε : ℝ}
lemma big_arm (k : ℕ) : big k = 2*arm k := by rw [big_eq,arm];ring
lemma lane_rho (k : ℕ) : lane k = 2*rho k := by
  rw [lane,big_arm];push_cast; rfl
lemma lane_four (k : ℕ) : 4 * lane k = 0 := by
  change 4*(big k:Circle k) = 0
  have e := ZMod.natCast_self (rad k)
  rw [show ((rad k:ℕ):Circle k) = 4 * (big k : Circle k) by
    change ((4*big k:ℕ):Circle k) = _
    push_cast; rfl] at e
  exact e
lemma rho_eight (k : ℕ) : 8*rho k = 0 := by
  have e := lane_four k
  rw [lane_rho] at e
  linear_combination e

def raw (y : Circle k) := expand (column k) (spur y)
def trueD (t : ℝ) (y : Circle k) := localD (column k) t 0 y

def mixA (u v : Jet) : Jet := ⟨(u.a+v.a)/2,(u.b+v.b)/2,(u.c+v.c)/2⟩
def mixG (u v : Jet) : Jet := ⟨(u.a-v.a)/2,(u.b-v.b)/2,(u.c-v.c)/2⟩
def slow (y : Circle k) := mixA (raw y) (raw (y+4*rho k))
def fast (y : Circle k) := mixG (raw y) (raw (y+4*rho k))

lemma trueD_def (y : Circle k) (t : ℝ) :
    trueD t y = draw t (column k) (spur y) := by
  unfold trueD localD spur
  simp only [Draw.mul,zero_add]

lemma raw_cap (y : Circle k) :
    |(raw y).a| ≤ wideC ∧ |(raw y).b| ≤ wideC ∧ |(raw y).c| ≤ wideC := by
  have a := smooth_zero (spare₀ k) y 0
  rw [smooth0] at a
  have h := coord_bound k y
  exact ⟨a.trans (by norm_num [wideC]),h.1.trans (by norm_num [wideC]),h.2⟩

lemma true_near (s : Fine k t ε) (y : Circle k) :
    Near t ε wideC (trueD t y) (raw y) := by
  obtain ⟨a,b,c⟩ := raw_cap y
  refine ⟨by norm_num [wideC],a,b,c,?_⟩
  rw [trueD_def]
  have g : mag (column k) (spur y) ≤ wideC := by
    unfold mag
    simp only [abs_of_nonneg (spur_pos y _)]
    exact (le_abs_self _).trans a
  rw [mul_comm wideC]
  exact (count_rem _ _ s.size _).trans (mul_le_mul s.small g (mag_nn _ _) s.scale.nn)

lemma half_bound {a b C : ℝ} (x : |a| ≤ C) (y : |b| ≤ C) :
    |(a+b)/2| ≤ C ∧ |(a-b)/2| ≤ C := by
  rw [abs_le,abs_le]
  rw [abs_le] at x y
  constructor <;> constructor <;> linarith

lemma jet_near {C x y : ℝ} {p q : Jet} (u : Near t ε C x p) (v : Near t ε C y q) :
    Near t ε C ((x+y)/2) (mixA p q) ∧ Near t ε C ((x-y)/2) (mixG p q) := by
  obtain ⟨a,b⟩ := half_bound u.a v.a
  obtain ⟨c,d⟩ := half_bound u.b v.b
  obtain ⟨e,f⟩ := half_bound u.c v.c
  obtain ⟨g,h⟩ := half_bound u.err v.err
  refine ⟨⟨u.one,a,c,e,?_⟩,⟨u.one,b,d,f,?_⟩⟩
  · apply le_trans _ g
    apply le_of_eq; congr 1; simp only [mixA,Jet.eval]; ring
  · apply le_trans _ h
    apply le_of_eq; congr 1; simp only [mixG,Jet.eval]; ring

lemma half_near (s : Fine k t ε) (y : Circle k) :
    Near t ε wideC (halfA (trueD t) (rho k) y) (slow y) ∧
    Near t ε wideC (halfG (trueD t) (rho k) y) (fast y) :=
  jet_near (true_near s y) (true_near s (y+4*rho k))

lemma jet_flip (x : Circle k) :
    slow (x+4*rho k) = slow x ∧ fast (x+4*rho k) = (fast x).scale (-1) := by
  have e : x+4*rho k+4*rho k=x := by linear_combination rho_eight k
  simp only [slow,fast,e,mixA,mixG,Jet.scale,Jet.mk.injEq]
  exact ⟨⟨by ring,by ring,by ring⟩,by ring,by ring,by ring⟩
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {k : ℕ}

lemma spur_move (y : Circle k) (i j : ℕ) : spur y (i+j) = spur (y-(i:Circle k)) j := by
  simp only [spur, hit, Nat.cast_add, eq_sub_iff_add_eq, add_comm (i:Circle k)]

lemma tape_cancel (k : ℕ) (f : ℕ → ℝ) (h : ∀ i, f (big k+i)=f i) (a z : ℕ) :
    draw 0 (tape (k+10)) (fun j => diffStep a f (z+j)) = 0 := by
  rw [tape_fair]
  have e := move_range (fun i => f (z+i)) (big k) a
  have l (i : ℕ) : f (z+(big k+i)) = f (z+i) := by rw [add_left_comm,h]
  simp only [l, sub_self, sum_const_zero] at e
  simp only [diffStep,add_left_comm a z,← sum_div]
  change ((∑ i ∈ range (big k), (f (z+(a+i))-f (z+i)))/2)/_=0
  rw [e]
  simp

lemma tail_cancel (k : ℕ) (f : ℕ → ℝ) (h : ∀ i, f (big k+i)=f i) :
    linear (tailT k) f = 0 := by
  have u : |linear (tailT k) f| ≤ gauge (tailT k) (fun _ => 1) * 0 := by
    apply slope_bound
    intro a v hv
    obtain ⟨l,hl⟩ := unbroken k a v hv
    rw [Draw.perm _ _ (hl.trans List.perm_append_comm),Draw.append]
    simp only [tape_cancel k f h,Draw.norm,abs_zero,mul_zero,le_refl]
  rwa [mul_zero,abs_nonpos_iff] at u

lemma half_shift (y : Circle k) (i : ℕ) :
    spur y (big k+(big k+i)) = spur (y+4*rho k) i := by
  rw [spur_move,spur_move]
  change spur (y-lane k-lane k) i = _
  have e : ∀ {R : Type} [CommRing R] (x a : R), 8*a=0 → x-2*a-2*a=x+4*a := by
    intro R _ x a h
    linear_combination -h
  rw [lane_rho,e y _ (rho_eight k)]

lemma half_slope (y : Circle k) :
    (slow y).b = (draw 0 (tailT k) (diffStep (big k) (spur y)) +
      draw 0 (tailT k) (diffStep (big k) (spur (y+4*rho k))))/2 := by
  let f := symmStep (big k) (spur y)
  let g := symmStep (big k) (spur (y+4*rho k))
  have h : linear (tailT k) (fun i => f i + g i) = 0 := by
    apply tail_cancel
    intro i
    simp only [f,g,symmStep,half_shift,show y+4*rho k+4*rho k = y by linear_combination rho_eight k]
    ring
  rw [(spin_add _ f g).1] at h
  change (linear (big k :: tailT k) (spur y) + linear (big k :: tailT k) (spur (y+4*rho k)))/2 = _
  rw [linear,linear]
  dsimp [f,g] at h
  linarith
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {k : ℕ}

def peak (y : Circle k) := draw 0 (pairT k) (spur y)
def radius (m s : ℕ) := min m (s+1) - (s+1-m)
lemma peak_row {s i : ℕ} (hs : s < rad k) (hi : i < big k) :
    (∑ j ∈ range (big k), spur (s:Circle k) (i+j)) =
    if i ≤ s ∧ s < i+big k then (rad k:ℝ) else 0 := by
  have u (j : ℕ) (hj : j ∈ range (big k)) :
      ((i+j:ℕ):Circle k) = (s:Circle k) ↔ i+j=s := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show i+j < rad k by
      rw [mem_range] at hj; unfold rad;omega),Nat.mod_eq_of_lt hs]
  split_ifs with h
  · rw [sum_eq_single_of_mem (s-i) (mem_range.mpr (by omega))]
    · simp only [spur,hit,Nat.add_sub_of_le h.1,if_true,mul_one]
    intro j hj e
    rw [spur,hit,if_neg (mt (u j hj).mp (by omega)),mul_zero]
  apply sum_eq_zero
  intro j hj
  rw [spur,hit,if_neg (mt (u j hj).mp (by rw [mem_range] at hj; omega)),mul_zero]

lemma peak_nat (k s : ℕ) (hs : s < rad k) :
    peak (s:Circle k) = 4*(radius (big k) s:ℝ)/(big k:ℝ) := by
  simp only [peak,pairT,Draw.append,tape_fair,← sum_div]
  have h : (∑ i ∈ range (big k), ∑ j ∈ range (big k), spur (s:Circle k) (i+j)) =
      (radius (big k) s:ℝ)*(rad k:ℝ) := by
    rw [sum_congr rfl (fun i hi => peak_row hs (mem_range.mp hi)), ← sum_filter]
    have e : {i ∈ range (big k) | i ≤ s ∧ s < i+big k} =
        Ico (s+1-big k) (min (big k) (s+1)) := by
      ext i; simp only [mem_filter,mem_range,mem_Ico];omega
    rw [e,sum_const,Nat.card_Ico,nsmul_eq_mul]
    rfl
  have m : (2:ℝ)^(k+10)=(big k:ℝ) := by simp [big]
  rw [show (2:ℕ)^(k+10)=big k by rfl,h,m,rad]
  push_cast
  have u : 0 < (big k:ℝ) := by exact_mod_cast big_pos k
  field_simp
def center (k : ℕ) : Circle k := ((big k-1:ℕ):Circle k)
def zone (k a : ℕ) : Circle k := center k+(a:Circle k)
def frac (k a : ℕ) := (a:ℝ)/(big k:ℝ)

lemma peak_front {a : ℕ} (ha : a ≤ big k) :
    peak (zone k a) = 4*(1-frac k a) ∧ peak (zone k a+lane k) = 0 ∧
    peak (zone k a+2*lane k) = 0 ∧ peak (zone k a-lane k) = 4*frac k a := by
  have hm := big_pos k
  have hm' : 0 < (big k:ℝ) := by exact_mod_cast hm
  have z : zone k a = ((big k-1+a:ℕ):Circle k) := by rw [Nat.cast_add];rfl
  have r : rad k = 4*big k := rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [z,peak_nat k _ (by omega),show radius (big k) (big k-1+a) = big k-a by
      unfold radius;omega,Nat.cast_sub ha,frac]
    field_simp

  · rw [z,lane,← Nat.cast_add,peak_nat k _ (by omega),show
      radius (big k) (big k-1+a+big k) = 0 by unfold radius;omega]
    simp
  · have e : 2*lane k = ((2*big k:ℕ):Circle k) := by simp [lane]
    rw [z,e,← Nat.cast_add,
      peak_nat k _ (by omega),show radius (big k) (big k-1+a+2*big k) = 0 by unfold radius;omega]
    simp
  · cases a with
    | zero =>
      have h : zone k 0 - lane k = ((rad k-1:ℕ):Circle k) := by
        rw [z,Nat.add_zero,lane,Nat.cast_sub hm,Nat.cast_sub (rad_pos k),ZMod.natCast_self]
        ring
      rw [h,peak_nat k _ (by omega),show radius (big k) (rad k-1) = 0 by
          unfold radius;omega]
      simp [frac]
    | succ a =>
      have h : zone k (a+1) - lane k = (a:Circle k) := by
        rw [z,show big k-1+(a+1) = a+big k by omega,Nat.cast_add,lane,add_sub_cancel_right]
      rw [h,peak_nat k _ (by omega),show radius (big k) a = a+1 by unfold radius;omega,frac]
      ring

end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {k : ℕ}

def level (y : Circle k) :=
  (peak y + peak (y-lane k)+peak (y+2*lane k)+peak (y+lane k))/4
def wave (y : Circle k) :=
  (peak y + peak (y-lane k)-peak (y+2*lane k)-peak (y+lane k))/4
def zig (y : Circle k) :=
  (peak (y-lane k)-peak y+peak (y+lane k)-peak (y+2*lane k))/4

lemma level_shift (y : Circle k) : level (y+lane k) = level y ∧
    zig (y+lane k) = -zig y ∧
    wave (y+lane k) =
      (peak (y+lane k)+peak y-peak (y-lane k)-peak (y+2*lane k))/4 := by
  have u (x : Circle k) : x+lane k+2*lane k=x-lane k := by linear_combination lane_four k
  have v (x : Circle k) : x+lane k+lane k=x+2*lane k := by ring
  simp only [level,zig,wave,u,v,add_sub_cancel_right]
  exact ⟨by ring,by ring,True.intro⟩

lemma wave_flip (y : Circle k) : wave (y+2*lane k) = -wave y := by
  have u : y+2*lane k+2*lane k=y := by linear_combination lane_four k
  have v : y+2*lane k+lane k=y-lane k := by linear_combination lane_four k
  have w : y+2*lane k-lane k=y+lane k := by ring
  simp only [wave,u,v,w]
  ring

lemma zone_shape {a : ℕ} (ha : a ≤ big k) :
    level (zone k a) = 1 ∧ zig (zone k a) = 2*frac k a - 1 ∧
    wave (zone k a) = 1 ∧ wave (zone k a+lane k) = 1-2*frac k a := by
  obtain ⟨u,v,w,x⟩ := peak_front ha
  rw [(level_shift _).2.2]
  simp only [level,zig,wave,u,v,w,x]
  exact ⟨by ring,by ring,by ring,by ring⟩

lemma circle_ind {B : ℕ} [NeZero B] (c : ZMod B) {m : ℕ} (hm : 0 < m) (P : ZMod B → Prop)
    (base : ∀ a < m, P (c+(a:ZMod B))) (step : ∀ x, P x → P (x+(m:ZMod B))) :
    ∀ y, P y := by
  have ind (a n : ℕ) (ha : a < m) : P (c+((a+m*n:ℕ):ZMod B)) := by
    induction n with
    | zero => simpa using base a ha
    | succ n ih =>
      rw [Nat.mul_succ,← add_assoc,Nat.cast_add,← add_assoc]
      exact step _ ih
  intro y
  let b := (y-c).val
  have h := ind _ (b/m) (Nat.mod_lt b hm)
  rw [Nat.mod_add_div,show (b:ZMod B)=y-c from ZMod.natCast_zmod_val _,add_sub_cancel] at h
  exact h

lemma cycle_prop {m : ℕ} (hm : 0 < m) (P : Circle k → Prop)
    (base : ∀ a < m, P (zone k a)) (step : ∀ x, P x → P (x+(m:Circle k))) :
    ∀ y, P y := circle_ind (center k) hm P base step

lemma level_one (y : Circle k) : level y = 1 := by
  apply cycle_prop (big_pos k) (fun z => level z = 1) _ _ y
  · exact fun a ha => (zone_shape ha.le).1
  · exact fun x h => (level_shift x).1.trans h
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {k : ℕ}

def edge (f : Circle k → ℝ) (x : Circle k) : Prop :=
  |f x| ≤ 1 ∧ |f (x+1) - f x| ≤ 2/(big k:ℝ)

lemma edge_neg {f : Circle k → ℝ} {a x : Circle k} (e : ∀ z, f (z+a) = -f z)
    (h : edge f x) : edge f (x+a) := by
  unfold edge
  rw [add_right_comm x a 1,e,e,abs_neg,neg_sub_neg,abs_sub_comm]
  exact h

lemma frac_bound {a : ℕ} (ha : a ≤ big k) :
    0 ≤ frac k a ∧ frac k a ≤ 1 := by
  have u : 0 < (big k:ℝ) := by exact_mod_cast big_pos k
  exact ⟨by unfold frac; positivity, (div_le_one u).mpr (by exact_mod_cast ha)⟩

lemma base_edge {a : ℕ} (ha : a < big k) :
    edge zig (zone k a) ∧ edge wave (zone k a) ∧ edge wave (zone k a + lane k) := by
  have e : zone k a + 1 = zone k (a+1) := by simp [zone,add_assoc]
  obtain ⟨_,s,v,w⟩ := zone_shape ha.le
  obtain ⟨_,s',v',w'⟩ := zone_shape (show a+1 ≤ big k from ha)
  obtain ⟨r,t⟩ := frac_bound ha.le
  have h : 0 ≤ 2/(big k:ℝ) := by positivity
  have b : frac k (a+1) = frac k a + 1/(big k:ℝ) := by
    simp only [frac,Nat.cast_add,Nat.cast_one,add_div]
  unfold edge
  rw [add_right_comm (zone k a) (lane k) 1,e,s,s',v,v',w,w',b]
  simp only [abs_le]
  have aux (x d : ℝ) (a : 0 ≤ x) (b : x ≤ 1) (c : 0 ≤ 2*d) :
      ((-1 ≤ 2*x-1 ∧ 2*x-1 ≤ 1) ∧
        (-(2*d) ≤ 2*(x+d)-1-(2*x-1) ∧ 2*(x+d)-1-(2*x-1) ≤ 2*d)) ∧
      ((-1 ≤ (1:ℝ) ∧ (1:ℝ) ≤ 1) ∧ (-(2*d) ≤ 1-1 ∧ 1-1 ≤ 2*d)) ∧
      ((-1 ≤ 1-2*x ∧ 1-2*x ≤ 1) ∧
        (-(2*d) ≤ 1-2*(x+d)-(1-2*x) ∧ 1-2*(x+d)-(1-2*x) ≤ 2*d)) := by
    clear * - a b c
    (repeat' apply And.intro) <;> linarith
  have hh : 2/(big k:ℝ)=2*(1/(big k:ℝ)) := by ring
  rw [hh] at h ⊢
  exact aux _ _ r t h

lemma zig_edge (y : Circle k) : edge zig y := by
  refine cycle_prop (big_pos k) (edge zig) (fun a h => (base_edge h).1) ?_ y
  exact fun _ h => edge_neg (fun x => (level_shift x).2.1) h

lemma wave_more {x : Circle k} (h : edge wave (x+lane k)) (g : edge wave x) :
    edge wave (x+lane k) ∧ edge wave (x+lane k+lane k) := by
  rw [show x+lane k+lane k=x+2*lane k by ring]
  exact ⟨h,edge_neg (a:=2*lane k) wave_flip g⟩

lemma wave_edge (y : Circle k) : edge wave y := by
  have h := cycle_prop (big_pos k) (fun z : Circle k => edge wave z ∧ edge wave (z+lane k))
    (fun a ha => (base_edge ha).2) (by
      intro x hx
      rw [← show lane k=(big k:Circle k) from rfl]
      exact wave_more (x:=x) hx.2 hx.1) y
  exact h.1
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {k : ℕ}
def blur (f : Circle k → ℝ) (y : Circle k) :=
  draw 0 (smallT k) fun i => f (y-(i:Circle k))

lemma tail_fair (y : Circle k) :
    draw 0 (tailT k) (spur y) = blur peak y := by
  simp only [tailT,Draw.append,spur_move,blur,peak]

lemma tail_up (y : Circle k) :
    draw 0 (tailT k) (fun i => spur y (big k+i)) = blur peak (y-lane k) := by
  simp only [spur_move,tail_fair,lane]

lemma raw_fair (y : Circle k) :
    (raw y).a = (blur peak y + blur peak (y-lane k))/2 := by
  change draw 0 (big k::tailT k) (spur y) = _
  rw [draw,tail_up,tail_fair]
  ring

lemma blur_shift (f : Circle k → ℝ) (x a : Circle k) :
    blur (fun y => f (y+a)) x = blur f (x+a) ∧
    blur (fun y => f (y-a)) x = blur f (x-a) := by
  have h (i : ℕ) : x-(i:Circle k)+a=x+a-(i:Circle k) := by abel
  have h' (i : ℕ) : x-(i:Circle k)-a=x-a-(i:Circle k) := by abel
  simp only [blur,h,h',and_self]

lemma blur_sum (f g : Circle k → ℝ) (y : Circle k) :
    blur (fun x => f x + g x) y = blur f y + blur g y := Draw.add _ _ _
lemma blur_diff (f g : Circle k → ℝ) (y : Circle k) :
    blur (fun x => f x - g x) y = blur f y - blur g y := Draw.sub _ _ _
lemma blur_four (f : Circle k → ℝ) (y : Circle k) :
    blur (fun x => f x/4) y = blur f y/4 := by
  simp only [blur,div_eq_inv_mul,Draw.mul]

lemma blur_all (y : Circle k) :
    (slow y).a = 1 ∧ (fast y).a = blur wave y ∧ (slow y).b = blur zig y := by
  have h : y+4*rho k=y+2*lane k := by rw [lane_rho];ring
  have e : y+2*lane k-lane k=y+lane k := by ring
  have a : (slow y).a = blur level y := by
    change ((raw y).a + (raw (y+4*rho k)).a)/2 = _
    rw [raw_fair,raw_fair,h,e]
    unfold level
    simp only [blur_four,blur_sum,(blur_shift _ _ _).1,(blur_shift _ _ _).2]
    ring
  rw [a,half_slope]
  refine ⟨?_,?_,?_⟩
  · simp only [blur,level_one,Draw.norm]
  · change ((raw y).a - (raw (y+4*rho k)).a)/2 = _
    rw [raw_fair,raw_fair,h,e]
    unfold wave
    simp only [blur_four,blur_diff,blur_sum,(blur_shift _ _ _).1,(blur_shift _ _ _).2]
    ring
  · simp only [diff_draw,tail_up,tail_fair,h,e]
    unfold zig
    simp only [blur_four,blur_sum,blur_diff,(blur_shift _ _ _).1,(blur_shift _ _ _).2]
    ring

lemma zig_again (y : Circle k) : (slow (y+lane k)).b = -(slow y).b := by
  rw [(blur_all _).2.2,(blur_all _).2.2,← (blur_shift _ _ _).1]
  simp only [blur,(level_shift _).2.1,Draw.neg]
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {R : Type} [CommRing R]

def shift4 (r : R) (j : Fin 4) := (j.val : R)*r
def band (r : R) (f : R → ℝ) (x : R) :=
  av fun j => f (x+shift4 r j)

lemma band_def (r : R) (f : R → ℝ) (x : R) :
    band r f x = (f x + f (x+r) + f (x+2*r) + f (x+3*r))/4 := by
  rw [band,av_four]
  norm_num [shift4]

lemma band_next {r : R} {f : R → ℝ} (h : ∀ y, f (y+4*r) = f y) (x : R) :
    band r f (x+r) = band r f x := by
  rw [band_def,band_def,show x+r+r=x+2*r by ring,show x+r+2*r=x+3*r by ring,
    show x+r+3*r=x+4*r by ring,h]
  ring

lemma av_shift [Fintype R] (f : R → ℝ) (a : R) :
    av (fun x => f (x+a)) = av f := av_move (Equiv.addRight a) f

lemma band_mean [Fintype R] (r : R) (f : R → ℝ) :
    av (band r f) = av f := by
  unfold band
  rw [av_comm]
  simp only [av_shift,av_const]

lemma band_err {f g : R → ℝ} {c : ℝ} (h : ∀ x, |f x - g x| ≤ c) (r x : R) :
    |band r f x - band r g x| ≤ c := by
  unfold band
  rw [← av_sub]
  exact (av_abs _).trans (av_bound fun _ => h _)
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {k : ℕ}

lemma edge_many {f : Circle k → ℝ} (h : ∀ x, edge f x) (y : Circle k) (n : ℕ) :
    |f (y-(n:Circle k))-f y| ≤ n * (2/(big k:ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := (h (y-((n+1:ℕ):Circle k))).2
    rw [Nat.cast_add,Nat.cast_one,← sub_sub,sub_add_cancel,abs_sub_comm] at e
    rw [Nat.cast_add,Nat.cast_one,← sub_sub,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (2/_)]
    exact (abs_sub_le _ _ _).trans (add_le_add e ih)

lemma blur_bounds {f : Circle k → ℝ} (h : ∀ x, edge f x) (y : Circle k) :
    |blur f y| ≤ 1 ∧ |blur f y - f y| ≤ 1/128 := by
  have b (g : ℕ → ℝ) (C : ℝ) (e : ∀ i ≤ (smallT k).sum, |g i| ≤ C) :
      |draw 0 (smallT k) g| ≤ C := by
    apply (abs_mag _ _).trans
    unfold mag
    exact (Draw.support (by norm_num : |(0:ℝ)| ≤ 1) _ (g := fun _ => C) e).trans_eq (Draw.norm _ _)
  constructor
  · exact b _ _ (fun i _ => (h _).1)
  have u : blur f y - f y =
      draw 0 (smallT k) (fun i => f (y-(i:Circle k))-f y) := by
    rw [Draw.sub,Draw.norm]; rfl
  rw [u]
  apply b
  intro i hi
  refine (edge_many h y i).trans ?_
  rw [small_width] at hi
  have m : (i:ℝ) ≤ 4 * (2:ℝ)^k := by exact_mod_cast show i ≤ 4*2^k by omega
  rw [big_eq,Nat.cast_mul,Nat.cast_pow]
  norm_num
  field_simp
  linarith
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {k : ℕ}

lemma arm_pos (k : ℕ) : 0 < arm k := by unfold arm;positivity
lemma lane_pair (y : Circle k) : y+2*rho k=y+lane k ∧ y+3*rho k=y+rho k+lane k ∧
    y+4*rho k=y+2*lane k := by
  rw [lane_rho]
  exact ⟨rfl,by ring,by ring⟩

lemma zone_pair {a : ℕ} (ha : a < arm k) :
    ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧ wave (zone k a) = 1 ∧ wave (zone k a + rho k) = 1 ∧
      wave (zone k a + lane k) = 1-z ∧ wave (zone k a + rho k + lane k) = -z ∧
      zig (zone k a) = z-1 ∧ zig (zone k a + rho k) = z := by
  have m := big_arm k
  have e : zone k a + rho k = zone k (a+arm k) := by
    simp only [zone,rho,Nat.cast_add,add_assoc]
  obtain ⟨_,s,g,v⟩ := zone_shape (show a ≤ big k by omega)
  obtain ⟨_,s',g',v'⟩ := zone_shape (show a+arm k ≤ big k by omega)
  have q : 2 * frac k a ≤ 1 := by
    have hm : 0 < (big k:ℝ) := by exact_mod_cast big_pos k
    rw [frac,← mul_div_assoc,div_le_one hm]
    exact_mod_cast show 2*a ≤ big k by omega
  have r : 2 * frac k (a+arm k) = 2 * frac k a + 1 := by
    have hm : 0 < (arm k:ℝ) := by exact_mod_cast arm_pos k
    simp only [frac,m,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    field_simp

  rw [e]
  exact ⟨2 * frac k a,mul_nonneg (by norm_num) (frac_bound (show a ≤ big k by omega)).1,
    q,g,g',v,by rw [v',r];ring,s,by rw [s',r];ring⟩

def tone (x : Circle k) := zig (x+rho k)*wave x^2

lemma tone_base {a : ℕ} (ha : a < arm k) :
    band (rho k) (fun x => |wave x|) (zone k a) = 3/4 ∧
    1/2 ≤ band (rho k) (fun x => wave x^2) (zone k a) ∧
    3/16 ≤ band (rho k) tone (zone k a) := by
  obtain ⟨z,hz,hz',g,g',v,v',s,s'⟩ := zone_pair ha
  obtain ⟨p,q,_⟩ := lane_pair (zone k a)
  have r (x : Circle k) : x+lane k+rho k=x+rho k+lane k := by ring
  have t (x : Circle k) : x+rho k+rho k=x+lane k := by rw [lane_rho];ring
  simp only [band_def,p,q,tone,r,t,(level_shift _).2.1,g,g',v,v',s,s',abs_one,abs_neg,
    abs_of_nonneg hz,abs_of_nonneg (sub_nonneg.mpr hz')]
  refine ⟨by ring,?_,?_⟩
  · nlinarith only [sq_nonneg z,sq_nonneg (1-z)]
  · nlinarith only [sq_nonneg (2*z-1)]
end Overlap
end

noncomputable section
namespace Overlap
open Finset
variable {k : ℕ}

set_option maxHeartbeats 600000 in
lemma tone_cycle (y : Circle k) :
    band (rho k) (fun x => |wave x|) y = 3/4 ∧
    1/2 ≤ band (rho k) (fun x => wave x^2) y ∧
    3/16 ≤ band (rho k) tone y := by
  have w (x : Circle k) : wave (x+4*rho k) = - wave x := by
    rw [(lane_pair x).2.2,wave_flip]
  have z (x : Circle k) : zig (x+4*rho k) = zig x := by
    rw [(lane_pair x).2.2,show x+2*lane k=x+lane k+lane k by ring,
      (level_shift _).2.1,(level_shift _).2.1,neg_neg]
  have f (x : Circle k) : |wave (x+4*rho k)| = |wave x| := by rw [w,abs_neg]
  have g (x : Circle k) : wave (x+4*rho k)^2 = wave x^2 := by rw [w,neg_sq]
  have h (x : Circle k) : tone (x+4*rho k) = tone x := by
    unfold tone;rw [add_right_comm x _ (rho k),z,g]
  refine cycle_prop (arm_pos k) (fun x => band (rho k) (fun u => |wave u|) x = 3/4 ∧
      1/2 ≤ band (rho k) (fun u => wave u^2) x ∧
      3/16 ≤ band (rho k) tone x) (fun a ha => tone_base ha) ?_ y
  intro x hx
  rw [← show rho k=(arm k:Circle k) from rfl,band_next (f:=fun u => |wave u|) f,
    band_next (f:=fun u => wave u^2) g,band_next h]
  exact hx

lemma fast_shape (y : Circle k) :
    |(fast y).a| ≤ 1 ∧ |(fast y).a - wave y| ≤ 1/128 := by
  rw [(blur_all _).2.1]; exact blur_bounds wave_edge y

lemma slow_shape (y : Circle k) :
    |(slow y).b| ≤ 1 ∧ |(slow y).b - zig y| ≤ 1/128 := by
  rw [(blur_all _).2.2]; exact blur_bounds zig_edge y

lemma prod_err {x x' y y' b c : ℝ} (hx : |x| ≤ 1) (hy : |y'| ≤ 1)
    (ex : |x-x'| ≤ b) (ey : |y-y'| ≤ c) : |x*y-x'*y'| ≤ b+c := by
  rw [show x*y-x'*y' = (x-x')*y' + x*(y-y') by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hy).trans ex)
    ((mul_le_of_le_one_left (abs_nonneg _) hx).trans ey)

lemma square_close (x : Circle k) :
    |(fast x).a^2 - wave x^2| ≤ 1/128+1/128 := by
  rw [sq,sq]
  exact prod_err (fast_shape x).1 (wave_edge x).1 (fast_shape x).2 (fast_shape x).2

lemma signal_close (x : Circle k) :
    |(slow (x+rho k)).b*(fast x).a^2 - tone x| ≤ 1/128+(1/128+1/128) := by
  have w : |wave x^2| ≤ 1 := by
    rw [abs_pow];exact pow_le_one₀ (abs_nonneg _) (wave_edge x).1
  exact prod_err (slow_shape _).1 w (slow_shape _).2 (square_close x)
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {R : Type} [Fintype R]

lemma gram_raw (f g h : R → ℝ) (b c : ℝ)
    (e : av (fun x => f x ^ 2) = b) (p : av (fun x => g x ^ 2) = b)
    (q : av (fun x => h x ^ 2) = b) (r : av (fun x => f x * g x) = c)
    (s : av (fun x => g x * h x) = c) (t : av (fun x => f x * h x) = 0) :
    |c| ≤ 3/4*b := by
  have u : 0 ≤ av (fun x => f x^2 + g x^2 + h x^2 + 2*(f x*g x) + 2*(g x*h x) +
        2*(f x*h x)) := by
    apply av_nn; intro x
    nlinarith only [sq_nonneg (f x+g x+h x)]
  have v : 0 ≤ av (fun x => f x^2 + g x^2 + h x^2 - 2*(f x*g x) - 2*(g x*h x) +
        2*(f x*h x)) := by
    apply av_nn; intro x
    nlinarith only [sq_nonneg (f x-g x+h x)]
  simp only [av_add,av_sub,av_mul,e,p,q,r,s,t] at u v
  rw [abs_le]
  constructor <;> linarith only [u,v]

variable [CommRing R]
lemma gram_sep {f : R → ℝ} {a : R} (hf : ∀ x, f (x+4*a) = -f x) (j : Fin 4)
    (hj : j ≠ 0) : |av (fun x => f x * f (x+shift4 a j))| ≤
      3/4*av (fun x => f x^2) := by
  have h : av (fun x => f x * f (x+2*a)) = 0 := by
    have q := av_shift (fun x => f x * f (x+2*a)) (2*a)
    have z (x : R) : f (x+2*a) * f (x+2*a+2*a) = -(f x * f (x+2*a)) := by
      rw [show x+2*a+2*a=x+4*a by ring,hf];ring
    simp only [z,av_neg] at q
    linarith
  have t (x : R) : x+a+a=x+2*a := by ring
  have v := av_shift (fun x => f x*f (x+a)) a
  simp only [t] at v
  have b := gram_raw f (fun x => f (x+a)) (fun x => f (x+2*a)) _ _ rfl
    (av_shift (fun x => f x^2) a) (av_shift (fun x => f x^2) (2*a)) rfl v h
  fin_cases j
  · exact False.elim (hj rfl)
  · norm_num [shift4];exact b
  · simpa [shift4,h] using (abs_nonneg _).trans b
  · have q := av_shift (fun x => f x * f (x+3*a)) a
    have z (x : R) : f (x+a) * f (x+a+3*a) = -(f x * f (x+a)) := by
      rw [show x+a+3*a=x+4*a by ring,hf];ring
    simp only [z,av_neg] at q
    norm_num [shift4]
    rw [← q,abs_neg]
    exact b
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {k : ℕ}

lemma spur_reflect {B : ℕ} (s : ℕ) (x : ZMod B) (i : ℕ) (h : i ≤ s) :
    spur x i = spur ((s:ZMod B)-x) (s-i) := by
  simp only [spur,hit,Nat.cast_sub h,sub_right_inj]

def back (k : ℕ) (x : Circle k) := ((column k).sum:Circle k) - x

lemma raw_reflect (x : Circle k) :
    (raw x).a = (raw (back k x)).a ∧ (raw x).b = -(raw (back k x)).b :=
  reflected (column k) (spur x) (spur (back k x)) (spur_reflect _ x)

lemma fast_reflect (x : Circle k) :
    (fast (back k x)).a = (fast x).a ∧ (fast (back k x)).b = -(fast x).b := by
  have h : back k (x+4*rho k) = back k x+4*rho k := by
    unfold back
    linear_combination -rho_eight k
  obtain ⟨a,b⟩ := raw_reflect x
  obtain ⟨c,d⟩ := raw_reflect (x+4*rho k)
  rw [h] at c d
  simp only [fast,mixG,← a,← c,b,d]
  exact ⟨True.intro,by ring⟩

lemma av_odd {A : Type} [Fintype A] (e : A ≃ A) (u : A → Jet)
    (h : ∀ x, (u (e x)).a = (u x).a ∧ (u (e x)).b = -(u x).b) : m01 u = 0 := by
  have q := av_move e (fun x => (u x).a * (u x).b)
  simp only [(h _).1,(h _).2,mul_neg,av_neg] at q
  unfold m01
  linarith

set_option maxHeartbeats 650000 in
lemma fast_orth (k : ℕ) : m01 (fast (k:=k)) = 0 := by
  let e : Circle k ≃ Circle k :=
    ⟨back k,back k,fun x => sub_sub_cancel _ _,fun x => sub_sub_cancel _ _⟩
  apply av_odd e
  intro x
  exact fast_reflect x
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {k : ℕ}

lemma band_lower {R : Type} [CommRing R] [Fintype R] (r : R) (f g : R → ℝ)
    {c b u : ℝ} (h : ∀ x, b ≤ band r g x) (e : ∀ x, |f x - g x| ≤ c) (a : u+c ≤ b) :
    u ≤ av f := by
  rw [← band_mean r f,← av_const (α:=R) u]
  apply av_le
  intro x
  linarith only [(abs_le.mp (band_err e r x)).1,h x,a]

lemma fast_energy (k : ℕ) : 1/4 ≤ m0 (fast (k:=k)) ∧ m0 (fast (k:=k)) ≤ 1 := by
  constructor
  · exact band_lower (rho k) (fun x => (fast x).a^2) (fun x => wave x^2)
      (fun x => (tone_cycle x).2.1) square_close (by norm_num)
  · apply av_bound
    intro x
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (fast_shape x).1

lemma fast_signal (k : ℕ) :
    1/16 ≤ av (fun x : Circle k => (slow (x+rho k)).b*(fast x).a^2) :=
  band_lower (rho k) (fun x => (slow (x+rho k)).b*(fast x).a^2) tone
    (fun x => (tone_cycle x).2.2) signal_close (by norm_num)

lemma fast_small (y : Circle k) : band (rho k) (fun x => |(fast x).a|) y ≤ 9/10 := by
  have e (x : Circle k) : abs (|(fast x).a| - |wave x|) ≤ 1/128 :=
    (abs_abs_sub_abs_le_abs_sub _ _).trans (fast_shape x).2
  have h := (abs_le.mp (band_err e (rho k) y)).2
  rw [(tone_cycle y).1] at h
  linarith

lemma slow_cancel (y : Circle k) : band (rho k) (fun x => (slow x).b) y = 0 := by
  rw [band_def,(lane_pair y).1,(lane_pair y).2.1,zig_again,zig_again]
  ring
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {k : ℕ} {t ε D : ℝ}

set_option maxHeartbeats 560000 in
lemma cap_modes (x : Circle k) :
    |(slow x).c| ≤ wideC ∧ |(fast x).b| ≤ wideC ∧ |(fast x).c| ≤ wideC := by
  simp only [slow,fast,mixA,mixG]
  obtain ⟨_,b,c⟩ := raw_cap x
  obtain ⟨_,b',c'⟩ := raw_cap (x+4*rho k)
  exact ⟨(half_bound c c').1,(half_bound b b').2,(half_bound c c').2⟩

lemma fast_change (x : Circle k) : (fast (x+4*rho k)).a = -(fast x).a := by
  rw [(jet_flip x).2]
  simp [Jet.scale]

lemma shift_first {R : Type} [CommRing R] (x : R) :
    shift4 x 0 = 0 ∧ shift4 x 1 = x := by norm_num [shift4]

lemma both_modes {R : Type} [CommRing R] {r : R} {u v : R → Jet}
    (h : ∀ x, u (x+4*r) = u x ∧ v (x+4*r) = (v x).scale (-1)) (j : Fin 4) (x : R) :
    u (Equiv.addRight (4*r) x+shift4 r j) = u (x+shift4 r j) ∧
    v (Equiv.addRight (4*r) x+shift4 r j) = (v (x+shift4 r j)).scale (-1) := by
  simp only [Equiv.coe_addRight,add_right_comm x (4*r)]
  exact h _

set_option maxHeartbeats 950000 in
def actual (k : ℕ) : Frame (Circle k) wideC where
  u j x := slow (x+shift4 (rho k) j)
  v j x := fast (x+shift4 (rho k) j)
  d := m0 (fast (k:=k))
  hd := (fast_energy k).1
  hd' := (fast_energy k).2
  hC := by norm_num [wideC]
  ua _ _ := (blur_all _).1
  ub _ _ := (slow_shape _).1
  uc _ _ := (cap_modes _).1
  cancel := slow_cancel
  va _ _ := (fast_shape _).1
  vb _ _ := (cap_modes _).2.1
  vc _ _ := (cap_modes _).2.2
  small := fast_small
  norm j := av_shift (fun x => (fast x).a^2) (shift4 (rho k) j)
  orth j := (av_shift (fun x => (fast x).a*(fast x).b) (shift4 (rho k) j)).trans (fast_orth k)
  sep j hj := by
    simp only [(shift_first _).1,add_zero]
    exact gram_sep (a:=rho k) (f:=fun y => (fast y).a) fast_change j hj
  signal := by
    simp only [(shift_first _).1,(shift_first _).2,add_zero]
    exact fast_signal k
  flip := Equiv.addRight (4*rho k)
  pos j x := (both_modes (r:=rho k) (u:=slow) (v:=fast) jet_flip j x).1
  neg j x := (both_modes (r:=rho k) (u:=slow) (v:=fast) jet_flip j x).2

lemma actual_u (k : ℕ) :
    (actual k).u = fun j x => slow (x+shift4 (rho k) j) := rfl
lemma actual_v (k : ℕ) :
    (actual k).v = fun j x => fast (x+shift4 (rho k) j) := rfl

lemma lift_halves {B : ℕ} {d : ZMod B → ℝ} {r : ZMod B} {u v : ZMod B → Jet}
    (s : Step t ε) (h : wideC ≤ D)
    (e : ∀ y, Near t ε wideC (halfA d r y) (u y) ∧ Near t ε wideC (halfG d r y) (v y)) :
    ∀ (j : Fin 4) (y : ZMod B),
      Near t ε D (halfA d r (y+j.val*r)) (u (y+shift4 r j)) ∧
      Near t ε D (halfG d r (y+j.val*r)) (v (y+shift4 r j)) := by
  intro j y
  obtain ⟨p,q⟩ := e (y+shift4 r j)
  exact ⟨p.up s h,q.up s h⟩

lemma fits_actual (s : Fine k t ε) (d : wideC ≤ D) :
    Fits (actual k) (trueD t) (rho k) t ε D := by
  unfold Fits
  rw [actual_u,actual_v]
  exact lift_halves (r:=rho k) (d:=trueD t) (u:=slow) (v:=fast) s.scale d (half_near s)
end Overlap
end

noncomputable section
namespace Overlap
open Finset

variable {n k : ℕ}

def room (n : ℕ) := 24*(n+2)
def loadMax (n B : ℕ) := 12*(n+2)*B
def tilt (k : ℕ) := 7*arm k

lemma rad_arm (k : ℕ) : rad k = 8*arm k := by rw [rad,big_arm];ring
lemma turn_tilt (k : ℕ) : rho k = -(tilt k:Circle k) := by
  rw [tilt,Nat.cast_mul,Nat.cast_ofNat,← show rho k=(arm k:Circle k) from rfl]
  linear_combination rho_eight k

lemma load_jump (q : ℕ) (j : Fin n) (i : Fin (n+1)) : jump q j i ≤ 4*q := by
  cases i using Fin.cases with
  | zero => simp [jump]
  | succ i => simp [jump]; split <;> omega

lemma sum_vec_bound (m : ℕ) (i : Fin n) (w : List (Vec ℕ n))
    (h : ∀ v ∈ w, v i ≤ m) : w.sum i ≤ w.length*m := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have u := h a List.mem_cons_self
    have v := ih (fun b hb => h _ (List.mem_cons_of_mem _ hb))
    rw [List.sum_cons,Pi.add_apply,List.length_cons,add_mul,one_mul]
    omega

lemma tags_fit (n k : ℕ) (i : Fin (n+1)) :
    (tags n (tilt k)).sum i ≤ loadMax n (rad k) := by
  let q := tilt k
  have ql : q ≤ rad k := by rw [rad_arm];unfold q tilt;omega
  have e : (masks n q).sum i ≤ (n+2)*(4*(rad k)) := by
    have p : (masks n q).length=n+2 := by simp [masks]
    rw [← p]
    apply sum_vec_bound
    intro v hv
    simp only [masks,List.mem_cons,List.mem_ofFn] at hv
    rcases hv with rfl|rfl|⟨j,rfl⟩
    · unfold flat;omega
    · unfold flat;omega
    · exact (load_jump q j i).trans (Nat.mul_le_mul_left 4 ql)
  change (tags n q).sum i ≤ _
  simp only [tags,List.sum_append,Pi.add_apply,loadMax]
  nlinarith only [e]

lemma room_fit (n k : ℕ) : Width (rad k) (room n) (loadMax n (rad k)) (column k) := by
  have hb : 3 ≤ rad k := by rw [rad];have := big_pos k;omega
  intro h hh v hv i hi
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (rad_pos k)]
  have a := hi.trans (col_width k)
  unfold room at hh ⊢
  unfold loadMax at hv
  rw [Nat.succ_eq_add_one]
  nlinarith only [hh,hv,a,Nat.mul_le_mul_left (12*(n+2)) hb]
end Overlap
end

noncomputable section
namespace Overlap
open Finset

open Filter Topology

lemma pick_n (c : ℝ) : ∃ n : ℕ, Even (n+1) ∧ (3/4:ℝ)^n ≤ 1/96 ∧ c ≤ (n:ℝ)+1 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have p := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/96))
  have q : ∀ᶠ n : ℕ in atTop, c ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)
  obtain ⟨m,hm⟩ := eventually_atTop.1 (p.and q)
  obtain ⟨a,b⟩ := hm (m+m+1) (by omega)
  exact ⟨m+m+1,⟨m+1,by omega⟩,a.le,by linarith⟩

lemma pick_k {g : ℝ} (hg : 0 < g) (c : ℝ) :
    ∃ k : ℕ, (27:ℝ)^3 ≤ k ∧ 1/(2:ℝ)^k ≤ 1/(k:ℝ)^11 ∧
      c*(1/(k:ℝ)^11) < (1/(k:ℝ)^5)^2*g := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 11 (by norm_num : (1:ℝ) < 2)
  have p := h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  have q : ∀ᶠ k : ℕ in atTop, (27:ℝ)^3 ≤ k :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have r : ∀ᶠ k : ℕ in atTop, c/g < k :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨k,a,b,d⟩ := (p.and (q.and r)).exists
  have u : 0 < (k:ℝ) := by linarith only [b]
  change (k:ℝ)^11 / 2^k < 1 at a
  rw [div_lt_one (by positivity)] at a
  rw [div_lt_iff₀ hg] at d
  refine ⟨k,b,one_div_le_one_div_of_le (by positivity) a.le,?_⟩
  field_simp
  linarith only [d]

lemma fine_tiny {k : ℕ} {t : ℝ} (h : (27:ℝ)^3 ≤ k)
    (p : 1/(2:ℝ)^k ≤ 1/(k:ℝ)^11) (e : |t| ≤ |1/(k:ℝ)^5|) :
    Fine k t (1/(k:ℝ)^11) := by
  have l : 1 ≤ (k:ℝ) := by linarith
  have u : 0 < (k:ℝ) := by linarith
  rw [abs_of_pos (by positivity : (0:ℝ) < 1/(k:ℝ)^5)] at e
  have a : ((column k).length:ℝ) ≤ 27*k := by
    rw [col_size];push_cast;linarith
  have h1 : 27 ≤ (k:ℝ)^4 := by
    have y : (k:ℝ) ≤ (k:ℝ)^4 := by simpa using pow_le_pow_right₀ l (by decide : 1 ≤ 4)
    linarith
  have b := pow_le_pow_left₀ (abs_nonneg _) e 3
  refine ⟨⟨e.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ l)),?_,
    (div_le_one (by positivity)).mpr (one_le_pow₀ l)⟩,?_,?_,p⟩
  · refine b.trans ?_
    rw [div_pow,one_pow,← pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ l (by decide))
  · refine (mul_le_mul a e (abs_nonneg _) (by positivity)).trans ?_
    field_simp
    exact h1
  · refine (mul_le_mul (pow_le_pow_left₀ (by positivity) a 3) b (by positivity) (by positivity)).trans ?_
    field_simp
    exact h
end Overlap
end

noncomputable section
namespace Overlap
open Finset

def reserve (n : ℕ) : ℝ := max (4*wideC) (driftC (room n))

lemma block_estimate {k n : ℕ} {t ε : ℝ} (hn : Even (n+1)) (s : Fine k t ε)
    (h : ℕ) (hh : h ≤ room n) (x : Vec (Circle k) (n+1)) :
    Near t ε (blockC (reserve n) n)
      (den ((rad k)^(n+1)) (block n (rad k) (tilt k) (column k)) t h (packEquiv (rad k) (n+1) x))
      ((actual k).prof x) := by
  have a : 4*wideC ≤ reserve n := le_max_left _ _
  have b : wideC ≤ reserve n := le_trans (by norm_num [wideC]) a
  have d (y : Circle k) : |trueD t y| ≤ reserve n := ((true_near s y).abs_le s.scale).trans a
  have e (l : ℕ) (hl : l ≤ room n) (y : Circle k) :
      |localD (column k) t l y - trueD t y| ≤ reserve n * ε :=
    (drift_error s _ l hl y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) s.scale.nn)
  exact block_near s.scale (room_fit n k) (tags_fit n k) (turn_tilt k)
    (rho_eight k) hn (fits_actual s b) d e h hh x

theorem not_concave : ¬ Overlap.Target := by
  obtain ⟨n,hn,p,c⟩ := pick_n (bigC wideC * 131072)
  obtain ⟨k,hk,w,h⟩ := pick_k (by positivity : 0 < (1/4:ℝ)^(n+1))
    (4 * errC (blockC (reserve n) n))
  have u : 0 < (k:ℝ) := by linarith only [hk]
  have s := fine_tiny hk w le_rfl
  refine transfer (actual k) (packEquiv (rad k) (n+1))
    (block_carry (room_fit n k) (tags_fit n k))
    (block_one (col_one k) n (rad k) (tilt k)) p c s.scale (by positivity) h ?_
  intro z hz
  exact block_estimate hn (fine_tiny hk w hz)
end Overlap
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514729.main) := by
  exact Overlap.not_concave
