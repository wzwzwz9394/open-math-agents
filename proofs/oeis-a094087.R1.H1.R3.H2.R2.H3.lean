import OMAReductions.R_oeis_a094087_R1_H1_R3_H2_R2

/-!
Credit: @mjkang-estrella

Richard Bean's conjecture at https://oeis.org/A094087 .
Statement by Sudharsan Rajendiran, initial reduction by @Hiphex.
The winding system, first-arrival ranks, gap strategy and predicted
two- and three-skip ranks are from @billylubanski's reduction
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a094087.R1.H1.R3.H2.R2.lean .
This proof of the rigid-column bound is self-contained. It shares
the height-flux argument with our sibling solution of R2.H2
(https://lefttosolve.com/p/oeis-a094087.R1.H1.R3.H2.R2.H2).

In each column, count incoming marks strictly below a height and add the
flux carried across that height. Private neighbors rule out crossings.
The tick function counts occurrences of one rank in a half-open interval
of integers. The winding fixes its change over a period.

For H3 we need sharper local information than H2. Service at distance two
uses a long drop or a vertical move in an identifiable rank. Thus both
neighboring skips appear individually in the gap inequality. At a rigid
column it is an equality, there are no omissions in the three columns,
and each column has one skip. The cost congruences allow only three units
of total slack. The neighboring inequalities then put the skips in
successive ranks. Exactly two ranks have cost zero, carrying five skips
between them. A second rigid column anywhere within the period has to
place its skip in one of these ranks, by splicing its two zero-cost
intervals at the two-rank shift.
-/

open OMA.S_oeis_a094087

open Finset
namespace LoomLock
variable {m n : ℕ} [NeZero m] [NeZero n]

def hit (k : ℕ) (i : ZMod n) : ℕ := if (k : ZMod n) = i then 1 else 0

omit [NeZero n] in
lemma hit_le (k : ℕ) (i : ZMod n) : hit k i ≤ 1 := by unfold hit; split <;> omega

omit [NeZero n] in
lemma hit_next (k : ℕ) (i : ZMod n) : hit (k+1) i = hit k (i-1) := by
  simp [hit,eq_sub_iff_add_eq]

omit [NeZero n] in
lemma hit_shift (k : ℕ) (i : ZMod n) : hit (k+n) i = hit k i := by simp [hit]

lemma hits (k : ℕ) : ∑ i : ZMod n, hit k i = 1 := by simp [hit]

def tick (k : ℕ) (i : ZMod n) : ℕ := ∑ j ∈ range k, hit j i

omit [NeZero n] in
lemma tick_next (k : ℕ) (i : ZMod n) : tick (k+1) i = tick k i + hit k i := by
  exact sum_range_succ _ _

lemma tick_small (k c : ℕ) (i : ZMod n) (hc : c ≤ 1) :
    tick (k+c) i = tick k i + c * hit k i := by
  interval_cases c <;> simp [tick_next]

lemma tick_shift (k : ℕ) (i : ZMod n) : tick (k+n) i = tick k i + 1 := by
  induction k with
  | zero =>
    have : (∑ j ∈ range n, hit j i) = ∑ j : ZMod n, hit j.val i := by
      refine sum_bij' (fun a _ => (a : ZMod n)) (fun b _ => b.val)
        (fun _ _ => mem_univ _) (fun b _ => mem_range.mpr b.val_lt)
        (fun a ha => (ZMod.val_natCast n a).trans (Nat.mod_eq_of_lt (mem_range.mp ha)))
        (fun b _ => ZMod.natCast_zmod_val b) ?_
      intro a ha
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp ha)]
    simp [tick,hit] at *
    assumption
  | succ k ih =>
    rw [show k+1+n=k+n+1 by omega,tick_next,ih,hit_shift,tick_next]
    omega

def Lift (n : ℕ) (R I : ZMod m → ℕ) : Prop :=
  ∀ y, R (y+1) + (if y+1=0 then n else 0) = R y + I y

lemma sum_step (A : ZMod m → ℕ) : ∑ y, A (y+1) = ∑ y, A y :=
  Equiv.sum_comp (Equiv.addRight 1) A

lemma sum_back (A : ZMod m → ℕ) : ∑ y, A (y-1) = ∑ y, A y := by
  have h := sum_step (fun y => A (y-1))
  simp only [add_sub_cancel_right] at h
  exact h.symm

lemma sum_hit_of_lift {R I : ZMod m → ℕ} (h : Lift n R I) (hi : ∀ y, I y ≤ 1)
    (i : ZMod n) : ∑ y, I y * hit (R y) i = 1 := by
  have ha (y : ZMod m) :
      tick (R (y+1)) i + (if y+1=0 then 1 else 0) =
      tick (R y) i + I y * hit (R y) i := by
    rw [← tick_small _ _ _ (hi y),← h y]
    split <;> simp [tick_shift]
  have hb := sum_congr (s₁ := univ) rfl (fun y _ => ha y)
  simp only [sum_add_distrib] at hb
  rw [sum_step (fun y => tick (R y) i),sum_step (fun y => if y=0 then 1 else 0)] at hb
  simpa using hb.symm

def start (I : ZMod m → ℕ) (y : ZMod m) := ∑ k ∈ range y.val, I k

lemma full (I : ZMod m → ℕ) :
    ∑ k ∈ range m, I k = ∑ y, I y := by
  refine sum_bij' (fun a _ => (a : ZMod m)) (fun b _ => b.val)
    (fun _ _ => mem_univ _) (fun b _ => mem_range.mpr b.val_lt)
    (fun a ha => (ZMod.val_natCast m a).trans (Nat.mod_eq_of_lt (mem_range.mp ha)))
    (fun b _ => ZMod.natCast_zmod_val b) (fun _ _ => rfl)

omit [NeZero n] in
lemma lift_start (I : ZMod m → ℕ) (hh : ∑ y, I y = n) : Lift n (start I) I := by
  intro y
  unfold start
  have ha : (y+1).val=(y.val+1)%m := by
    simpa using (ZMod.val_natCast m (y.val+1))
  have hy := y.val_lt
  have hb : (∑ k ∈ range (y.val+1), I k) = (∑ k ∈ range y.val, I k) + I y := by
    rw [sum_range_succ,ZMod.natCast_zmod_val]
  rw [← hb]
  by_cases hz : y.val+1=m
  · have he : y+1=0 := by
      have := congrArg (fun k : ℕ => (k : ZMod m)) hz
      simpa using this
    rw [ha,hz,full,hh,if_pos he]
    simp
  · have he : y+1≠0 := by
      intro he
      rw [he,ZMod.val_zero,Nat.mod_eq_of_lt (by omega)] at ha
      omega
    rw [ha,if_neg he,Nat.mod_eq_of_lt (by omega),add_zero]

/-- K is a two-column jump, L a two-row drop, D a diagonal, H and V unit moves.
The jump is split at a temporary vertex at the source height. -/
structure Grid (m : ℕ) [NeZero m] where
  H : ZMod m → ZMod m → ℕ
  V : ZMod m → ZMod m → ℕ
  D : ZMod m → ZMod m → ℕ
  L : ZMod m → ZMod m → ℕ
  K : ZMod m → ZMod m → ℕ
  bal : ∀ x y, H x y + V x y + D x y + L x y + K x y =
    H (x-1) y + D (x-1) (y+1) + L (x-1) (y+1+1) + K (x-1-1) (y+1) + V x (y+1)
  cap : ∀ x y, H x y + V x y + D x y + L x y + K x y + K (x-1) y ≤ 1
  back : ∀ x y, 0 < K (x-1) y →
    H x (y-1) + V x (y-1) + D x (y-1) + L x (y-1) + K x (y-1) = 0
  order : ∀ x y, 0 < L x (y+1) → H x y + K x y = 0

namespace Grid
variable (G : Grid m)

def S (x : ZMod m) := G.K (x-1)
def F (x y : ZMod m) := G.H x y + G.V x y + G.D x y + G.L x y + G.K x y
def U (x y : ZMod m) := G.H (x-1) y + G.D (x-1) (y+1) + G.L (x-1) (y+1+1) + G.K (x-1-1) (y+1)
def I (x y : ZMod m) := G.U x y + G.S x y
def B (x y : ZMod m) := G.D x y + G.S x y + G.L x y
def O (x y : ZMod m) := G.H x y + G.K x y + G.B x y

lemma flow (x y : ZMod m) : G.F x y = G.U x y + G.V x (y+1) := G.bal x y
lemma free (x y : ZMod m) : G.F x y + G.S x y ≤ 1 := G.cap x y
lemma vin (x y : ZMod m) : G.V x y ≤ 1 := by have := G.cap x y; omega
lemma lin (x y : ZMod m) : G.L x y ≤ 1 := by have := G.cap x y; omega

lemma i_le (x y : ZMod m) : G.I x y ≤ 1 := by
  have := G.free x y; rw [G.flow] at this; unfold I; omega

lemma o_le (x y : ZMod m) : G.O x y ≤ 1 := by
  unfold O B S; have := G.cap x y; omega

lemma b_le (x y : ZMod m) : G.B x y ≤ 1 := by
  have := G.o_le x y; unfold O at this; omega

lemma vo (x y : ZMod m) :
    G.I x y + G.V x (y+1) = G.O x y + G.V x y := by
  have := G.flow x y
  unfold F at this
  unfold I O B; omega

lemma ho (x y : ZMod m) :
    G.O x y + G.B x (y+1) + G.L x (y+1+1) =
      G.I (x+1) y + G.B x y + G.L x (y+1) := by
  simp only [I,O,B,U,S,add_sub_cancel_right]; omega

def Q (x : ZMod m) (R : ZMod m → ℕ) (y : ZMod m) := R y + G.V x y
def advance (x : ZMod m) (R : ZMod m → ℕ) (y : ZMod m) :=
  G.Q x R y + G.B x y + G.L x (y+1)

lemma lift_Q {x : ZMod m} {R : ZMod m → ℕ} (h : Lift n R (G.I x)) :
    Lift n (G.Q x R) (G.O x) := by
  intro y
  unfold Q
  have := h y
  have := G.vo x y
  omega

lemma lift_advance {x : ZMod m} {R : ZMod m → ℕ} (h : Lift n R (G.I x)) :
    Lift n (G.advance x R) (G.I (x+1)) := by
  intro y
  unfold advance
  have := G.lift_Q h y
  have := G.ho x y
  omega

lemma lift_hit {R I : ZMod m → ℕ} (h : Lift n R I) (i : ZMod n) (y : ZMod m) :
    hit (R (y+1)) i = hit (R y + I y) i := by
  rw [← h y]
  split <;> simp [hit_shift]

lemma point (x : ZMod m) (R : ZMod m → ℕ) (h : Lift n R (G.I x))
    (i : ZMod n) (y : ZMod m) :
    tick (G.advance x R y) i =
      tick (R y) i + G.V x y * hit (R y) i + G.B x y * hit (G.Q x R y) i +
        G.L x (y+1) * hit (G.Q x R (y+1)) i := by
  rw [advance,tick_small _ _ _ (G.lin _ _),tick_small _ _ _ (G.b_le _ _)]
  have hv : tick (G.Q x R y) i = tick (R y) i + G.V x y * hit (R y) i :=
    tick_small _ _ _ (G.vin _ _)
  rw [hv]
  by_cases hL : 0 < G.L x (y+1)
  · rw [lift_hit (G.lift_Q h) i y, O,G.order x y hL,zero_add]
  · simp [show G.L x (y+1) = 0 by omega]

def skipped (x : ZMod m) (R : ZMod m → ℕ) (i : ZMod n) :=
  ∑ y, G.S x y * hit (R y) i

lemma jump (x : ZMod m) (R : ZMod m → ℕ) (i : ZMod n) :
    G.skipped (x+1) (G.advance x R) i = ∑ y, G.K x y * hit (G.Q x R y) i := by
  simp only [skipped,S,add_sub_cancel_right]
  apply sum_congr rfl
  intro y _
  by_cases hk : G.K x y = 0
  · simp [hk]
  have hb : G.B x y = 0 := by unfold B S; have := G.cap x y; omega
  have hl : G.L x (y+1) = 0 := by
    by_contra! he
    have := G.order x y (by omega)
    omega
  simp [advance,hb,hl]

lemma skipQ (x : ZMod m) (R : ZMod m → ℕ) (i : ZMod n) :
    G.skipped x R i = ∑ y, G.S x y * hit (G.Q x R y) i := by
  apply sum_congr rfl
  intro y _
  by_cases hs : G.S x y = 0
  · simp [hs]
  have hv : G.V x y = 0 := by unfold S at hs; have := G.cap x y; omega
  simp [Q,hv]

def charge (x : ZMod m) := ∑ y, G.V x y + ∑ y, (G.H x y + 2*G.D x y)
def drop (x : ZMod m) := ∑ y, G.V x y + ∑ y, (G.B x y + G.L x y)
def time (R : ZMod m → ℕ) (i : ZMod n) := ∑ y, tick (R y) i

lemma advance_sum (x : ZMod m) (R : ZMod m → ℕ) :
    ∑ y, G.advance x R y = ∑ y, R y + G.drop x := by
  unfold advance Q drop
  simp only [sum_add_distrib,sum_step]; omega

lemma close {I R W : ZMod m → ℕ} (hr : Lift n R I) (hw : Lift n W I)
    (d : ℕ) (hs : (∑ y, W y) = (∑ y, R y) + m*d) :
    ∀ y, W y = R y + d := by
  have ha (k : ℕ) : W k + R 0 = R k + W 0 := by
    induction k with
    | zero => simp [add_comm]
    | succ k ih =>
      rw [Nat.cast_succ]
      have := hr k
      have := hw k
      omega
  have hb (y : ZMod m) : W y + R 0 = R y + W 0 := by
    simpa using ha y.val
  have hc := sum_congr (s₁ := univ) rfl (fun y _ => hb y)
  simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,hs] at hc
  have he : d + R 0 = W 0 := Nat.eq_of_mul_eq_mul_left (NeZero.pos m)
    (by rw [mul_add]; omega)
  intro y
  have := hb y
  omega
def width (R : ZMod m → ℕ) (i : ZMod n) := ∑ y, hit (R y) i
def surplus (R E : ZMod m → ℕ) (i : ZMod n) := ∑ y, E y * hit (R y) i
lemma wrap_hit (r k : ℕ) (i : ZMod (r+1)) :
    hit (k+2*r) i = hit k (i+1+1) := by
  simpa only [add_sub_cancel_right] using
    (show hit (k+2*r) (i+1+1-1-1) = hit k (i+1+1) from by
      rw [← hit_next,← hit_next,show k+2*r+1+1 = k+(r+1)+(r+1) by omega,hit_shift,hit_shift])

lemma wrap_tick (r k : ℕ) (i : ZMod (r+1)) :
    tick (k+2*r) i + hit k (i+1) + hit k (i+1+1) = tick k i + 2 := by
  have h : tick (k+2*r+1+1) i = tick k i + 2 := by
    rw [show k+2*r+1+1 = k+(r+1)+(r+1) by omega,tick_shift,tick_shift]
  rw [tick_next,tick_next,wrap_hit,hit_next,wrap_hit,
    sub_add_cancel] at h
  omega

lemma distance (x : ZMod m) (f : ZMod m → ℕ) :
    ∑ t ∈ range m, f (x+t) = ∑ y, f y := by
  rw [full (fun y => f (x+y))]
  exact Equiv.sum_comp (Equiv.addLeft x) f

end Grid

namespace Grid
variable (G : Grid m)

/-- Rank-specific service. Center y, center one up, and non-jump mark one
down are the three central terms. A long drop, or a vertical move at the
appropriate height, accounts for each further possible service. -/
def Tight (x : ZMod m) (C : ZMod m → ℕ) : Prop :=
  ∀ y, 1 ≤ C y + G.I x y + G.U x (y-1) + G.I x (y+1) +
    G.V x (y+1+1) + G.L (x-1) y + G.V (x-1) y + G.L x (y+1+1) + G.V (x+1) (y+1)

def VC (x : ZMod m) (R : ZMod m → ℕ) (i : ZMod n) :=
  ∑ y, G.V x y * hit (R y) i

def LC (x : ZMod m) (R : ZMod m → ℕ) (i : ZMod n) :=
  ∑ y, G.L x y * hit (G.Q x R y) i

def HC (x : ZMod m) (R : ZMod m → ℕ) (i : ZMod n) :=
  ∑ y, G.H x y * hit (G.Q x R y) i

def DC (x : ZMod m) (R : ZMod m → ℕ) (i : ZMod n) :=
  ∑ y, G.D x y * hit (G.Q x R y) i

lemma modes (x : ZMod m) (R : ZMod m → ℕ) (h : Lift n R (G.I x)) (i : ZMod n) :
    G.LC x R i + G.skipped x R i + G.skipped (x+1) (G.advance x R) i +
      G.HC x R i + G.DC x R i = 1 := by
  have ho := sum_hit_of_lift (G.lift_Q h) (G.o_le x) i
  rw [G.jump,G.skipQ]
  simp only [LC,HC,DC,O,B,add_mul,sum_add_distrib] at ho ⊢
  omega

lemma service (l : ZMod m) (P : ZMod m → ℕ)
    (x : ZMod m) (R : ZMod m → ℕ) (C : ZMod m → ℕ)
    (hx : l = x-1) (hr : R = G.advance l P)
    (h : Lift n R (G.I x)) (he : G.Tight x C) (i : ZMod n) (y : ZMod m) :
    hit (R y) i ≤ C y * hit (R y) i +
      G.I x y * hit (R y) i +
      G.U x (y-1) * hit (R (y-1)) (i-1) +
      G.I x (y+1) * hit (R (y+1)) i +
      G.V x (y+1+1) * hit (R (y+1+1)) i +
      G.L l y * hit (G.Q l P y) (i-1) +
      G.V l y * hit (P y) (i-1) +
      G.L x (y+1+1) * hit (G.Q x R (y+1+1)) i +
      G.V (x+1) (y+1) * hit (G.advance x R (y+1)) i := by
  have pos (a : ℕ) (u : 0 < a) (v : ℕ) : v ≤ a*v := Nat.le_mul_of_pos_left v u
  by_cases e : 0 < C y
  · have := pos _ e (hit (R y) i); omega
  by_cases a : 0 < G.I x y
  · have := pos _ a (hit (R y) i); omega
  have ay : hit (R (y+1)) i = hit (R y) i := by
    rw [lift_hit h,show G.I x y = 0 by omega,add_zero]
  by_cases b : 0 < G.I x (y+1)
  · have := pos _ b (hit (R (y+1)) i); omega
  have az := lift_hit h i (y+1)
  rw [show G.I x (y+1) = 0 by omega,add_zero] at az
  by_cases d : 0 < G.U x (y-1)
  · have hi : G.I x (y-1) = 1 := by have := G.i_le x (y-1); unfold I at *; omega
    have ht := lift_hit h i (y-1)
    rw [sub_add_cancel,hi,hit_next] at ht
    have := pos _ d (hit (R (y-1)) (i-1)); omega
  by_cases c : 0 < G.V x (y+1+1)
  · have := pos _ c (hit (R (y+1+1)) i); omega
  have hl : G.L l (y+1) = 0 := by
    subst l
    simp only [U,sub_add_cancel] at d
    omega
  by_cases f : 0 < G.L l y
  · have hm : G.B l y = 1 := by have := G.b_le l y; unfold B at *; omega
    have ht : hit (R y) i = hit (G.Q l P y) (i-1) := by
      rw [hr,advance,hl,add_zero,hm,hit_next]
    have := pos _ f (hit (G.Q l P y) (i-1)); omega
  by_cases g : 0 < G.V l y
  · have hm : G.B l y = 0 := by unfold B S; have := G.cap l y; omega
    have hv : G.V l y = 1 := by have := G.vin l y; omega
    have ht : hit (R y) i = hit (P y) (i-1) := by
      rw [hr,advance,hl,add_zero,hm,add_zero,Q,hv,hit_next]
    have := pos _ g (hit (P y) (i-1)); omega
  by_cases u : 0 < G.L x (y+1+1)
  · have hv : G.V x (y+1+1) = 0 := by omega
    have ht : hit (G.Q x R (y+1+1)) i = hit (R (y+1+1)) i := by rw [Q,hv,add_zero]
    have := pos _ u (hit (G.Q x R (y+1+1)) i); omega
  have t : 0 < G.V (x+1) (y+1) := by have := he y; rw [← hx] at this; omega
  have hv : G.V x (y+1) + G.B x (y+1) = 0 := by
    have := G.vo x (y+1)
    unfold O at this
    omega
  have ht : G.advance x R (y+1) = R (y+1) := by unfold advance Q; omega
  have := pos _ t (hit (G.advance x R (y+1)) i)
  rw [ht] at this
  rw [ht]; omega

lemma serve_all (l : ZMod m) (P : ZMod m → ℕ) (x : ZMod m)
    (R : ZMod m → ℕ) (C : ZMod m → ℕ) (hx : l = x-1) (hr : R = G.advance l P)
    (h : Lift n R (G.I x)) (he : G.Tight x C) (i : ZMod n) :
    width R i + G.skipped x R (i-1) ≤ surplus R C i + 3 + G.VC x R i +
      G.LC l P (i-1) + G.VC l P (i-1) + G.LC x R i +
      G.VC (x+1) (G.advance x R) i := by
  have eq : (∑ y, G.U x y * hit (R y) (i-1)) + G.skipped x R (i-1) = 1 := by
    simpa only [I,add_mul,sum_add_distrib,skipped] using sum_hit_of_lift h (G.i_le x) (i-1)
  have H := sum_le_sum (s := univ) fun y _ => G.service l P x R C hx hr h he i y
  simp only [sum_add_distrib] at H
  rw [sum_back (fun y => G.U x y * hit (R y) (i-1)),
    sum_step (fun y => G.I x y * hit (R y) i),
    sum_step (fun y => G.V x (y+1) * hit (R (y+1)) i),
    sum_step (fun y => G.V x y * hit (R y) i),
    sum_step (fun y => G.L x (y+1) * hit (G.Q x R (y+1)) i),
    sum_step (fun y => G.L x y * hit (G.Q x R y) i),
    sum_step (fun y => G.V (x+1) y * hit (G.advance x R y) i),
    sum_hit_of_lift h (G.i_le x) i] at H
  unfold width surplus VC LC
  omega

lemma tick_flow (x : ZMod m) (R : ZMod m → ℕ) (h : Lift n R (G.I x)) (i : ZMod n) :
    time (G.advance x R) i + 2*G.skipped (x+1) (G.advance x R) i +
      G.skipped x R i + 2*G.HC x R i + G.DC x R i = time R i + 2 + G.VC x R i := by
  have ht : time (G.advance x R) i =
      time R i + ∑ y, G.V x y * hit (R y) i +
      (∑ y, G.B x y * hit (G.Q x R y) i) + ∑ y, G.L x y * hit (G.Q x R y) i := by
    unfold time
    simp only [G.point x R h i,sum_add_distrib]
    rw [sum_step (fun y => G.L x y * hit (G.Q x R y) i)]
  have he := G.modes x R h i
  rw [G.skipQ x R] at he ⊢
  simp only [LC,HC,DC,VC,B,add_mul,sum_add_distrib] at ht he ⊢
  omega

lemma tick_hits (k : ℕ) (i : ZMod n) : tick k i + hit k i = tick k (i-1) + hit 0 i := by
  induction k with
  | zero => simp [tick]
  | succ k ih => rw [tick_next,hit_next,tick_next]; omega

lemma time_width (R : ZMod m → ℕ) (i : ZMod n) :
    time R i + width R i = time R (i-1) + m * hit 0 i := by
  have hh := sum_congr (s₁ := univ) rfl (fun y => fun _ => tick_hits (R y) i)
  simpa only [time,width,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] using hh

def track : ℕ → ZMod m → ℕ
  | 0 => start (G.I 0)
  | t+1 => G.advance t (track t)

lemma track_lift (hn : ∑ y, G.I 0 y = n) (t : ℕ) : Lift n (G.track t) (G.I t) := by
  induction t with
  | zero => simpa [track] using lift_start _ hn
  | succ t ih =>
    rw [track,Nat.cast_succ]
    exact G.lift_advance ih

lemma track_sum (t k : ℕ) : (∑ y, G.track (t+k) y) =
    (∑ y, G.track t y) + (∑ j ∈ range k, G.drop ((t:ZMod m)+j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc,track,G.advance_sum,ih,sum_range_succ,add_assoc,Nat.cast_add]

lemma track_period (r : ℕ) (hn : ∑ y, G.I 0 y = r+1) (hd : ∑ x, G.drop x = m*(2*r))
    (t : ℕ) (y : ZMod m) : G.track (t+m) y = G.track t y + 2*r := by
  have hh := G.track_lift hn (t+m)
  rw [Nat.cast_add,ZMod.natCast_self,add_zero] at hh
  apply close (G.track_lift hn t) hh _ _ y
  rw [G.track_sum,distance,hd]

end Grid

abbrev P (m : ℕ) := ZMod m × ZMod m
abbrev Family (m : ℕ) := P m → ℕ

def Norm (D : Finset (P m)) : Prop :=
  ∀ p ∈ D, (∃ q ∈ D, Adj p q) →
    ∃ a b : P m, a ≠ b ∧ Adj p a ∧ Adj p b ∧
      (∀ q ∈ D, q = a ∨ Adj q a → q = p) ∧
      (∀ q ∈ D, q = b ∨ Adj q b → q = p)

lemma force {D : Finset (P m)} (hm : 3 ≤ m) (h : Norm D) (x y : ZMod m)
    (hp : (x,y) ∈ D) (hq : (x+1,y-1) ∈ D) :
    (x-1,y) ∉ D ∧ (x,y+1) ∉ D := by
  have one : (1 : ZMod m) ≠ 0 := by
    have ht : Fact (1 < m) := ⟨by omega⟩
    exact one_ne_zero
  have obs (a : P m) (ha : Adj (x,y) a)
      (hu : ∀ q ∈ D, q = a ∨ Adj q a → q = (x,y)) :
      (a = (x-1,y) ∧ (x-1,y) ∉ D) ∨ (a = (x,y+1) ∧ (x,y+1) ∉ D) := by
    have ne : a ∈ D → a = (x,y) := fun h => hu a h (.inl rfl)
    rcases a with ⟨u,v⟩
    simp only [Adj,Prod.mk.injEq] at ha ne hu
    rcases ha with ⟨rfl,hv|hv⟩|⟨rfl,hv|hv⟩
    · have hf := hu (x+1,y-1) hq (Or.inr (Or.inr ⟨by dsimp; linear_combination hv,Or.inl rfl⟩))
      exact (one (add_left_cancel (((congrArg Prod.fst hf)).trans (add_zero x).symm))).elim
    · have he : v=y+1 := by linear_combination -hv
      subst v
      exact .inr ⟨rfl,fun hv => one (add_left_cancel ((ne hv).2.trans (add_zero _).symm))⟩
    · have he : u=x-1 := by linear_combination -hv
      subst u
      exact .inl ⟨rfl,fun hu => one (sub_eq_self.mp (ne hu).1)⟩
    · have hf := hu (x+1,y-1) hq (Or.inr (Or.inl ⟨by dsimp; linear_combination hv,Or.inr rfl⟩))
      exact (one (add_left_cancel (((congrArg Prod.fst hf)).trans (add_zero x).symm))).elim
  have no (a : P m) (ha : a ∈ D) (hadj : Adj (x,y) a) :
      (x-1,y) ∉ D ∧ (x,y+1) ∉ D := by
    obtain ⟨b,c,hbc,hb,hc,h1,h2⟩ := h _ hp ⟨a,ha,hadj⟩
    rcases obs b hb h1 with ⟨hb,k⟩|⟨hb,k⟩ <;>
      rcases obs c hc h2 with ⟨hc,l⟩|⟨hc,l⟩
    · exact (hbc (hb.trans hc.symm)).elim
    · exact ⟨k,l⟩
    · exact ⟨l,k⟩
    · exact (hbc (hb.trans hc.symm)).elim
  exact ⟨fun ha => (no _ ha (.inr ⟨rfl,.inl (sub_add_cancel x 1).symm⟩)).1 ha,
    fun ha => (no _ ha (.inl ⟨rfl,.inr (add_sub_cancel_right y 1).symm⟩)).2 ha⟩

lemma swapAdj (p q : P m) : Adj p.swap q.swap ↔ Adj p q := or_comm

lemma swapNorm {D : Finset (P m)} (h : Norm D) : Norm (D.image Prod.swap) := by
  intro p hp hq
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨q,hq,hadj⟩ := hq
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
  obtain ⟨u,v,huv,h1,h2,h3,h4⟩ := h _ ha ⟨b,hb,(swapAdj a b).mp hadj⟩
  have go (s : P m) (hs : ∀ q ∈ D, q = s ∨ Adj q s → q = a)
      (q : P m) (hq : q ∈ D.image Prod.swap) (hh : q = s.swap ∨ Adj q s.swap) :
      q = a.swap := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
    have he := hs b hb (hh.imp (fun h => Prod.swap_injective h) (swapAdj _ _).mp)
    rw [he]
  exact ⟨_,_,fun h => huv (Prod.swap_injective h),(swapAdj _ _).mpr h1,
    (swapAdj _ _).mpr h2,go u h3,go v h4⟩

def dest (f g : Family m) (p : P m) := (p.1 + (f p : ZMod m),p.2 - (g p : ZMod m))

structure Arrows (m : ℕ) [NeZero m] where
  large : 3 ≤ m
  D : Finset (P m)
  cv : ∀ z, ∃ p ∈ D, p = z ∨ Adj p z
  good : Norm D
  T : Finset (P m)
  f : Family m
  g : Family m
  inc : T ⊆ D
  moves : ∀ p ∈ T, (f p = 1 ∧ g p = 0) ∨ (f p = 0 ∧ g p = 1) ∨
    (f p = 1 ∧ g p = 1) ∨ (f p = 1 ∧ g p = 2) ∨ (f p = 2 ∧ g p = 1)
  perm : Set.BijOn (dest f g) ↑T ↑T

namespace Arrows
variable (A : Arrows m)

def flag (a b : ℕ) (x y : ZMod m) :=
  if (x,y) ∈ A.T ∧ A.f (x,y) = a ∧ A.g (x,y) = b then 1 else 0

lemma get {a b : ℕ} {x y : ZMod m} (h : 0 < A.flag a b x y) :
    (x,y) ∈ A.D ∧ (x + a,y - b) ∈ A.D := by
  unfold flag at h
  split at h <;> rename_i hh
  case isFalse => omega
  have ht : dest A.f A.g (x,y) ∈ A.T := A.perm.mapsTo hh.1
  exact ⟨A.inc hh.1,A.inc (by simpa [dest,hh.2.1,hh.2.2] using ht)⟩

lemma outgoing (x y : ZMod m) :
    A.flag 1 0 x y + A.flag 0 1 x y + A.flag 1 1 x y + A.flag 1 2 x y +
    A.flag 2 1 x y = if (x,y) ∈ A.T then 1 else 0 := by
  by_cases h : (x,y) ∈ A.T
  · rcases A.moves (x,y) h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp [flag,h,a,b]
  · simp [flag,h]

lemma incoming (x y : ZMod m) :
    A.flag 1 0 (x-1) y + A.flag 1 1 (x-1) (y+1) + A.flag 1 2 (x-1) (y+1+1) +
    A.flag 2 1 (x-1-1) (y+1) + A.flag 0 1 x (y+1) =
      if (x,y) ∈ A.T then 1 else 0 := by
  let w (q : P m) : ℕ := if q = (x,y) then 1 else 0
  have eq (a b : ℕ) :
      (∑ p ∈ A.T, (if A.f p = a ∧ A.g p = b then 1 else 0) * w (dest A.f A.g p)) =
        A.flag a b (x-a) (y+b) := by
    let p : P m := (x-a,y+b)
    have h0 (q : P m) (h : q ≠ p) :
        (if A.f q = a ∧ A.g q = b then 1 else 0) * w (dest A.f A.g q) = 0 := by
      split
      · next e =>
          have hn : dest A.f A.g q ≠ (x,y) := by
            intro he
            rw [dest,e.1,e.2] at he
            apply h
            exact Prod.ext (eq_sub_iff_add_eq.mpr (congrArg Prod.fst he))
              (sub_eq_iff_eq_add.mp (congrArg Prod.snd he))
          simp [w,hn]
      · simp
    by_cases hp : p ∈ A.T
    · rw [sum_eq_single_of_mem p hp (fun q _ h => h0 q h)]
      change _ = if p ∈ A.T ∧ A.f p = a ∧ A.g p = b then 1 else 0
      by_cases hh : A.f p = a ∧ A.g p = b
      · have hd : dest A.f A.g p = (x,y) := by
          rw [dest,hh.1,hh.2]
          simp only [p,sub_add_cancel,add_sub_cancel_right]
        simp [w,hd,hp,hh]
      · simp [hp,hh]
    · rw [sum_eq_zero (fun q h => h0 q (by rintro rfl; contradiction))]
      unfold flag
      simp [show (x-(a:ZMod m),y+(b:ZMod m)) ∉ A.T from hp]
  have ht : (∑ p ∈ A.T, w (dest A.f A.g p)) = ∑ p ∈ A.T, w p :=
    sum_bij (fun p _ => dest A.f A.g p) (fun _ hp => A.perm.mapsTo hp)
      (fun _ ha _ hb he => A.perm.injOn ha hb he)
      (fun _ hp => by obtain ⟨u,hu,he⟩ := A.perm.surjOn hp; exact ⟨u,hu,he⟩) (fun _ _ => rfl)
  rw [show (∑ p ∈ A.T, w p) = (if (x,y) ∈ A.T then 1 else 0) by simp [w]] at ht
  rw [← ht]
  have h2 : (2:ZMod m) = 1+1 := by ring
  have ee := eq 1 2
  have ee' := eq 2 1
  simp only [Nat.cast_ofNat,h2,← add_assoc,← sub_sub,Nat.cast_one] at ee ee'
  have e1 := eq 1 0
  have e2 := eq 1 1
  have e3 := eq 0 1
  simp only [Nat.cast_one,Nat.cast_zero,add_zero,sub_zero] at e1 e2 e3
  rw [← ee,← ee',← e1,← e2,← e3]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rcases A.moves p hp with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]

lemma hole (x y : ZMod m) (h : 0 < A.flag 2 1 (x-1) y) :
    (x,y) ∉ A.D ∧ (x,y-1) ∉ A.D := by
  obtain ⟨hp,hq⟩ := A.get h
  have hq' : (x+1,y-1) ∈ A.D := by
    simpa only [Nat.cast_ofNat,show (2 : ZMod m) = 1+1 by ring,
      ← add_assoc,sub_add_cancel,Nat.cast_one] using hq
  constructor
  · intro ha
    exact (force A.large A.good x y ha hq').1 hp
  · intro ha
    have ht := force A.large (swapNorm A.good) (y-1) x (mem_image_of_mem Prod.swap ha)
      (by rw [sub_add_cancel]; exact mem_image_of_mem Prod.swap hp)
    exact ht.2 (mem_image_of_mem Prod.swap hq')

lemma lock (x y : ZMod m) (h : 0 < A.flag 1 2 x (y+1)) :
    A.flag 1 0 x y + A.flag 2 1 x y = 0 := by
  obtain ⟨hp,hq⟩ := A.get h
  have he : (x+1,y-1) ∈ A.D := by
    simpa only [Nat.cast_ofNat,show (2 : ZMod m) = 1+1 by ring,
      ← sub_sub,add_sub_cancel_right,Nat.cast_one] using hq
  have hn : (x,y) ∉ A.T := fun ha => (force A.large A.good x y (A.inc ha) he).2 hp
  simp [flag,hn]

def grid : Grid m where
  H := A.flag 1 0
  V := A.flag 0 1
  D := A.flag 1 1
  L := A.flag 1 2
  K := A.flag 2 1
  bal := fun x y => (A.outgoing x y).trans (A.incoming x y).symm
  cap := by
    intro x y
    rw [A.outgoing]
    by_cases h : 0 < A.flag 2 1 (x-1) y
    · rw [if_neg (fun hp => (A.hole x y h).1 (A.inc hp))]
      unfold flag; split <;> omega
    · split <;> omega
  back := by
    intro x y h
    rw [A.outgoing,if_neg (fun hp => (A.hole x y h).2 (A.inc hp))]
  order := A.lock

def C (x y : ZMod m) := if (x,y) ∈ A.D \ A.T then 1 else 0

lemma ind (x y : ZMod m) : A.grid.F x y = if (x,y) ∈ A.T then 1 else 0 :=
  A.outgoing x y

lemma pos (x y : ZMod m) (h : (x,y) ∈ A.D) :
    1 ≤ A.C x y + A.grid.F x y := by
  rw [A.ind]
  by_cases he : (x,y) ∈ A.T <;> simp [C,h,he]

lemma matrix_sum (T : Finset (P m)) (u : Family m) :
    (∑ x, ∑ y, if (x,y) ∈ T then u (x,y) else 0) = ∑ p ∈ T, u p := by
  have h := Fintype.sum_prod_type (fun p : ZMod m × ZMod m => if p ∈ T then u p else 0)
  rw [← h,← sum_filter]
  congr 1
  ext p
  simp

lemma slice (T : Finset (P m)) (x : ZMod m) (u : Family m) :
    (∑ p ∈ T, if p.1 = x then u p else 0) =
    ∑ y, if (x,y) ∈ T then u (x,y) else 0 := by
  rw [← matrix_sum]
  rw [sum_eq_single x]
  · simp
  · intro z _ hn
    simp [hn]
  · simp

lemma vertical (x : ZMod m) :
    (∑ p ∈ A.T, if p.1 = x ∧ A.f p = 0 then 1 else 0) = ∑ y, A.grid.V x y := by
  simp only [ite_and]
  rw [slice A.T x (fun p => if A.f p = 0 then 1 else 0)]
  apply sum_congr rfl
  intro y _
  change _ = A.flag 0 1 x y
  by_cases h : (x,y) ∈ A.T
  · rcases A.moves (x,y) h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp [flag,h,a,b]
  · simp [flag,h]

lemma jumps (x : ZMod m) :
    (∑ p ∈ A.T, if p.1 + 1 = x ∧ A.f p = 2 then 1 else 0) = ∑ y, A.grid.S x y := by
  simp only [← eq_sub_iff_add_eq,ite_and]
  rw [slice A.T (x-1) (fun p => if A.f p = 2 then 1 else 0)]
  apply sum_congr rfl
  intro y _
  change _ = A.flag 2 1 (x-1) y
  by_cases h : (x-1,y) ∈ A.T
  · rcases A.moves (x-1,y) h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp [flag,h,a,b]
  · simp [flag,h]

lemma omitted (x : ZMod m) :
    (∑ p ∈ A.D \ A.T, if p.1 = x then 1 else 0) = ∑ y, A.C x y :=
  slice _ x (fun _ => 1)

lemma score :
    (∑ x, A.grid.charge x) =
      ∑ p ∈ A.T, if A.f p + A.g p = 1 then 1 else if A.f p + A.g p = 2 then 2 else 0 := by
  rw [← matrix_sum]
  apply sum_congr rfl
  intro x _
  unfold Grid.charge
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : (x,y) ∈ A.T
  · rcases A.moves (x,y) h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp [grid,flag,h,a,b]
  · simp [grid,flag,h]

lemma total_S : (∑ x, ∑ y, A.grid.S x y) = ∑ x, ∑ y, A.grid.K x y :=
  sum_back (fun x => ∑ y, A.grid.K x y)

lemma drops : (∑ x, A.grid.drop x) = ∑ p ∈ A.T, A.g p := by
  rw [← matrix_sum]
  simp only [Grid.drop,Grid.B,sum_add_distrib,A.total_S]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : (x,y) ∈ A.T
  · rcases A.moves (x,y) h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp [grid,flag,h,a,b]
  · simp [grid,flag,h]

lemma steps : (∑ x, ∑ y, A.grid.O x y) = ∑ p ∈ A.T, A.f p := by
  rw [← matrix_sum]
  simp only [Grid.O,Grid.B,sum_add_distrib,A.total_S]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : (x,y) ∈ A.T
  · rcases A.moves (x,y) h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;> simp [grid,flag,h,a,b]
  · simp [grid,flag,h]

lemma count (x : ZMod m) (r : ℕ) (h : ∑ p ∈ A.T, A.f p = m*(r+1)) :
    (∑ y, A.grid.I x y) = r+1 := by
  have h1 (z : ZMod m) : (∑ y, A.grid.I z y) = ∑ y, A.grid.O z y := by
    have he := sum_congr (s₁ := univ) rfl (fun y _ => A.grid.vo z y)
    rw [sum_add_distrib,sum_add_distrib,sum_step] at he
    omega
  have h2 (z : ZMod m) : (∑ y, A.grid.I (z+1) y) = ∑ y, A.grid.I z y := by
    have he := sum_congr (s₁ := univ) rfl (fun y _ => A.grid.ho z y)
    simp only [sum_add_distrib] at he
    rw [sum_step (A.grid.B z),sum_step (fun y => A.grid.L z (y+1))] at he
    rw [h1 z]
    omega
  have const (t : ℕ) : (∑ y, A.grid.I t y) = ∑ y, A.grid.I 0 y := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.cast_succ,h2,ih]
  have eq (z : ZMod m) : (∑ y, A.grid.O z y) = ∑ y, A.grid.I x y := by
    rw [← h1]
    simpa using (const z.val).trans (const x.val).symm
  rw [← A.steps] at h
  simp only [eq,sum_const,card_univ,ZMod.card,smul_eq_mul] at h
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) h

end Arrows

abbrev Counts (n : ℕ) := ℕ → ZMod n → ℕ
def total (q : Counts n) (t : ℕ) := ∑ i, q t i
def win (m : ℕ) (q : Counts n) (t : ℕ) (i : ZMod n) :=
  ∑ k ∈ range m, q (t+k) i

/-- All indices i refer to the incoming mark, before any vertical move.
Column t+1 is flanked by columns t and t+2. -/
structure Book (m n A : ℕ) [NeZero n] where
  s : Counts n
  v : Counts n
  h : Counts n
  d : Counts n
  e : Counts n
  w : Counts n
  q : Counts n
  c : ℕ → ℕ
  small : A+7 ≤ 2*n
  size : m+4 = 5*n
  net : ∀ t, total w t = m
  omitted : ∀ t, total e (t+1) = c t + 3*c (t+1) + c (t+2)
  gaps : ∀ t i, w (t+1) i + 2*s (t+1) (i-1) + s (t+1) i +
    s t (i-1) + s (t+2) i + h t (i-1) + d t (i-1) + h (t+1) i + d (t+1) i ≤
    5 + v t (i-1) + v (t+1) i + v (t+2) i + e (t+1) i
  lag : ∀ t i, q t i + w t i = q t (i-1) + m*hit 0 i
  rate : ∀ t i, q (t+1) i + 2*s (t+1) i + s t i + 2*h t i + d t i = q t i + 2 + v t i
  lap : ∀ t i, q (t+m) i + w t (i+1) + w t (i+1+1) = q t i + 2*m
  cycle : ∀ t i, s (t+m) i = s t (i+1+1)
  cycleCost : ∀ t i, v (t+m) i + h (t+m) i + 2*d (t+m) i =
    v t (i+1+1) + h t (i+1+1) + 2*d t (i+1+1)
  score : ∀ t, (∑ i, (win m v t i + win m h t i + 2*win m d t i)) = A

namespace Arrows
variable (A : Arrows m)

def waste (x y : ZMod m) :=
  A.C (x-1) y + A.C (x+1) y + A.C x (y-1) + A.C x y + A.C x (y+1)

lemma tight (x : ZMod m) : A.grid.Tight x (A.waste x) := by
  intro y
  have hf (z : ZMod m) : A.grid.V x z ≤ A.grid.F x z := by unfold Grid.F; omega
  have h0 := hf y
  have h1 := hf (y+1)
  have h3 := A.grid.flow x (y-1)
  rw [sub_add_cancel] at h3
  have h4 := A.grid.flow x y
  have h5 := A.grid.flow x (y+1)
  have hl : A.grid.F (x-1) y ≤ A.grid.V (x-1) y + A.grid.L (x-1) y + A.grid.U x (y-1) +
      A.grid.U x y + A.grid.S x y := by
    simp only [Grid.F,Grid.U,Grid.S,sub_add_cancel]; omega
  have hr : A.grid.F (x+1) y ≤ A.grid.V (x+1) (y+1) + A.grid.F x y + A.grid.F x (y+1) +
      A.grid.L x (y+1+1) + A.grid.S x (y+1) := by
    rw [A.grid.flow]; simp only [Grid.F,Grid.U,Grid.S,add_sub_cancel_right]; omega
  unfold waste Grid.I
  obtain ⟨⟨a,b⟩,hp,hp'⟩ := A.cv (x,y)
  have hc := A.pos a b hp
  rcases hp' with he|he
  · cases he; omega
  · change (a=x ∧ (b=y+1 ∨ b=y-1)) ∨ (b=y ∧ (a=x+1 ∨ a=x-1)) at he
    rcases he with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> omega

lemma waste_sum (x : ZMod m) : ∑ y, A.waste x y =
    (∑ y, A.C (x-1) y) + 3*(∑ y, A.C x y) + ∑ y, A.C (x+1) y := by
  simp only [waste,sum_add_distrib]
  rw [sum_back,sum_step (A.C x)]
  omega

end Arrows
namespace Grid
variable (G : Grid m)

def Sc (t : ℕ) : ZMod n → ℕ := G.skipped t (G.track t)
def Vc (t : ℕ) : ZMod n → ℕ := G.VC t (G.track t)
def Hc (t : ℕ) : ZMod n → ℕ := G.HC t (G.track t)
def Dc (t : ℕ) : ZMod n → ℕ := G.DC t (G.track t)
def Wc (t : ℕ) : ZMod n → ℕ := width (G.track t)
def Qc (t : ℕ) : ZMod n → ℕ := time (G.track t)

lemma sc_sum (t : ℕ) : total (G.Sc (n := n)) t = ∑ y, G.S t y := by
  unfold total Sc skipped
  rw [sum_comm]
  simp only [← mul_sum,hits,mul_one]

lemma vc_sum (t : ℕ) : total (G.Vc (n := n)) t = ∑ y, G.V t y := by
  unfold total Vc VC
  rw [sum_comm]
  simp only [← mul_sum,hits,mul_one]

lemma wc_sum (t : ℕ) : total (G.Wc (n := n)) t = m := by
  unfold total Wc width
  rw [sum_comm]
  simp only [hits,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one]

lemma col_score (t : ℕ) :
    ∑ i : ZMod n, (G.Vc t i + G.Hc t i + 2 * G.Dc t i) = G.charge t := by
  simp only [Vc,Hc,Dc,VC,HC,DC,mul_sum,← mul_assoc,← sum_add_distrib]
  rw [sum_comm]
  simp only [sum_add_distrib,← mul_sum,hits,mul_one,charge,add_assoc]

lemma lap_score (t : ℕ) :
    ∑ i : ZMod n, (win m G.Vc t i + win m G.Hc t i + 2*win m G.Dc t i) =
      ∑ x, G.charge x := by
  simp only [win,mul_sum,← sum_add_distrib]
  rw [sum_comm,← distance (t:ZMod m) G.charge]
  apply sum_congr rfl
  intro k _
  rw [G.col_score,Nat.cast_add]

lemma lap_width (r : ℕ) (hn : ∑ y, G.I 0 y = r+1) (hd : ∑ x, G.drop x = m*(2*r))
    (t : ℕ) (i : ZMod (r+1)) :
    G.Qc (t+m) i + G.Wc t (i+1) + G.Wc t (i+1+1) = G.Qc t i + 2*m := by
  have hh := sum_congr (s₁ := univ) rfl fun y _ => wrap_tick r (G.track t y) i
  simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] at hh
  simp only [Qc,Wc,time,width,G.track_period r hn hd,mul_comm 2 m]
  exact hh

lemma lap_charge (r : ℕ) (hn : ∑ y, G.I 0 y = r+1) (hd : ∑ x, G.drop x = m*(2*r))
    (t : ℕ) (i : ZMod (r+1)) :
    G.Vc (t+m) i + G.Hc (t+m) i + 2*G.Dc (t+m) i =
      G.Vc t (i+1+1) + G.Hc t (i+1+1) + 2*G.Dc t (i+1+1) := by
  simp only [Vc,Hc,Dc,VC,HC,DC,Q,Nat.cast_add,ZMod.natCast_self,add_zero,
    G.track_period r hn hd,show ∀ a b : ℕ, a + 2*r + b = a+b+2*r by intros; omega,wrap_hit]

lemma enough (C : ZMod m → ZMod m → ℕ) (he : ∀ x, G.Tight x (C x))
    (hn : ∑ y, G.I 0 y = n) (t : ℕ) (i : ZMod n) :
    G.Wc (t+1) i + 2*G.Sc (t+1) (i-1) + G.Sc (t+1) i +
    G.Sc t (i-1) + G.Sc (t+2) i + G.Hc t (i-1) + G.Dc t (i-1) +
      G.Hc (t+1) i + G.Dc (t+1) i ≤
    5 + G.Vc t (i-1) + G.Vc (t+1) i + G.Vc (t+2) i + surplus (G.track (t+1)) (C (t+1)) i := by
  have ht := G.track_lift hn t
  have hh := G.lift_advance ht
  have hs := G.serve_all t (G.track t) ((t:ZMod m)+1) _ _ (add_sub_cancel_right _ _).symm
    rfl hh (he _) i
  have h1 := G.modes _ _ ht (i-1)
  have h2 := G.modes _ _ hh i
  simp only [Wc,Sc,Hc,Dc,Vc,Nat.cast_succ,show t+2=t+1+1 by omega,track]
  omega

end Grid

namespace Arrows
variable (A : Arrows m)

def book (r a : ℕ) (hm : m = 5*r+1)
    (hf : ∑ p ∈ A.T, A.f p = m*(r+1)) (hg : ∑ p ∈ A.T, A.g p = m*(2*r))
    (ha : (∑ x, A.grid.charge x) = a) (hsmall : a+7 ≤ 2*(r+1)) : Book m (r+1) a :=
  let hn := A.count 0 r hf
  let hd := A.drops.trans hg
  { s := A.grid.Sc
    v := A.grid.Vc
    h := A.grid.Hc
    d := A.grid.Dc
    e := fun t => Grid.surplus (A.grid.track t) (A.waste t)
    w := A.grid.Wc
    q := A.grid.Qc
    c := fun t => ∑ y, A.C t y
    small := hsmall
    size := by omega
    net := A.grid.wc_sum
    omitted := by
      intro t
      unfold total Grid.surplus
      rw [sum_comm]
      simp only [← mul_sum,hits,mul_one]
      rw [A.waste_sum]
      simp only [Nat.cast_succ,add_sub_cancel_right,show t+2=t+1+1 by omega]
    gaps := by
      intro t i
      simpa only [Nat.cast_succ] using A.grid.enough A.waste A.tight hn t i
    lag := fun t i => Grid.time_width (A.grid.track t) i
    rate := by
      intro t i
      simp only [Grid.Qc,Grid.Sc,Grid.Hc,Grid.Dc,Grid.Vc,Nat.cast_succ,Grid.track]
      exact A.grid.tick_flow _ _ (A.grid.track_lift hn t) i
    lap := A.grid.lap_width r hn hd
    cycle := by
      intro t i
      simp only [Grid.Sc,Grid.skipped,Nat.cast_add,ZMod.natCast_self,add_zero,
        A.grid.track_period r hn hd,Grid.wrap_hit]
    cycleCost := A.grid.lap_charge r hn hd
    score := fun t => (A.grid.lap_score t).trans ha }

end Arrows

namespace Book
variable {A : ℕ} (B : Book m n A)

def rigid (t : ℕ) : Prop :=
  0 < total B.s (t+1) - B.c (t+1) ∧
  0 < total B.s (t+2) - B.c (t+2) ∧
  0 < total B.s (t+3) - B.c (t+3) ∧
  total B.v (t+1) + B.c (t+1) + (total B.v (t+2) + B.c (t+2)) +
    (total B.v (t+3) + B.c (t+3)) = 1 ∧
  total B.v t + B.c t + (total B.v (t+4) + B.c (t+4)) ≤ 1

def left (t : ℕ) (i : ZMod n) :=
  B.w (t+1) i + 2*B.s (t+1) (i-1) + B.s (t+1) i +
    B.s t (i-1) + B.s (t+2) i + B.h t (i-1) + B.d t (i-1) + B.h (t+1) i + B.d (t+1) i
def right (t : ℕ) (i : ZMod n) :=
  5 + B.v t (i-1) + B.v (t+1) i + B.v (t+2) i + B.e (t+1) i

lemma counts (t : ℕ) (hr : B.rigid t) :
    total B.s (t+1) = 1 ∧ total B.s (t+2) = 1 ∧ total B.s (t+3) = 1 ∧
    B.c (t+1) = 0 ∧ B.c (t+2) = 0 ∧ B.c (t+3) = 0 ∧
    total B.h (t+1) = 0 ∧ total B.d (t+1) = 0 ∧
    total B.h (t+2) = 0 ∧ total B.d (t+2) = 0 ∧
    total B.e (t+2) = 0 ∧
    ∀ i, B.left (t+1) i = B.right (t+1) i := by
  have hp (i : ZMod n) (_ : i ∈ (univ : Finset (ZMod n))) :
      B.left (t+1) i ≤ B.right (t+1) i := B.gaps _ _
  have hle := sum_le_sum hp
  have hs := B.size
  have hw := B.net (t+2)
  have he := B.omitted (t+1)
  unfold rigid at hr
  have hl : ∑ i, B.left (t+1) i = ∑ i, B.right (t+1) i := by
    simp only [left,right,sum_add_distrib,sum_const,card_univ,ZMod.card,
      smul_eq_mul,← mul_sum,sum_back] at hle ⊢
    simp only [total,Nat.add_assoc,Nat.reduceAdd] at hr hw he hle ⊢
    omega
  have hh := (sum_eq_sum_iff_of_le hp).mp hl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun i => hh i (mem_univ _)⟩ <;>
    simp only [left,right,sum_add_distrib,sum_const,card_univ,ZMod.card,
      smul_eq_mul,← mul_sum,sum_back] at hle <;>
    simp only [total,Nat.add_assoc,Nat.reduceAdd] at hr hw he hle ⊢ <;> omega

lemma single {f : ZMod n → ℕ} {k : ℕ} (h : ∑ i, f i ≤ k) (i : ZMod n) : f i ≤ k :=
  (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h

lemma vanish {f : ZMod n → ℕ} (h : ∑ i, f i = 0) (i : ZMod n) : f i = 0 :=
  Nat.eq_zero_of_le_zero (single h.le i)

lemma paired {f : ZMod n → ℕ} (i j : ZMod n) (hne : i ≠ j) :
    f i + f j ≤ ∑ u, f u := by
  calc
    _ = ∑ u ∈ ({i,j} : Finset (ZMod n)), f u := by simp [hne]
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

def bonus (t : ℕ) (i : ZMod n) := B.s (t+1) (i-1) + B.s (t+3) i
def exc (t : ℕ) (i : ZMod n) := B.v (t+1) (i-1) + B.v (t+2) i + B.v (t+3) i
def cost (t : ℕ) (i : ZMod n) := win m B.v t i + win m B.h t i + 2*win m B.d t i

lemma exact_gap (t : ℕ) (hr : B.rigid t) (i : ZMod n) :
    B.w (t+2) i + 2*B.s (t+2) (i-1) + B.s (t+2) i + B.bonus t i = 5 + B.exc t i := by
  obtain ⟨_,_,_,_,_,_,h,d,k,l,e,hg⟩ := B.counts t hr
  have hh := hg i
  unfold left right at hh
  rw [vanish h,vanish d,vanish k,vanish l,vanish e] at hh
  unfold bonus exc
  simp only [Nat.add_assoc,Nat.reduceAdd] at hh
  omega

lemma wins (t : ℕ) (i : ZMod n) :
    B.w t (i+1) + B.w t (i+1+1) + B.cost t i + 2*B.s t i =
    3*win m B.s t i + 2*B.s t (i+1+1) + 3*win m B.h t i + 3*win m B.d t i := by
  have he (q : Counts n) :
      (∑ k ∈ range m, q (t+k+1) i) + q t i = (∑ k ∈ range m, q (t+k) i) + q (t+m) i := by
    have h : (∑ k ∈ range (m+1), q (t+k) i) =
        (∑ k ∈ range m, q (t+k) i) + q (t+m) i := sum_range_succ _ _
    rw [sum_range_succ'] at h
    simpa only [add_zero,← add_assoc] using h
  have hr := sum_congr (s₁ := range m) rfl (fun k _ => B.rate (t+k) i)
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum] at hr
  have hq := he B.q
  have hs := he B.s
  have hl := B.lap t i
  have hc := B.cycle t i
  unfold cost win
  omega

lemma exc_sum (t : ℕ) (hr : B.rigid t) : ∑ i, B.exc t i = 1 := by
  obtain ⟨_,_,_,h1,h2,h3,_⟩ := B.counts t hr
  unfold rigid total at hr
  simp only [exc,sum_add_distrib,sum_back]
  omega

lemma bonus_sum (t : ℕ) (hr : B.rigid t) : ∑ i, B.bonus t i = 2 := by
  obtain ⟨h,_,k,_⟩ := B.counts t hr
  simp only [bonus,sum_add_distrib,sum_back]
  unfold total at h k
  omega

def pay (t : ℕ) (i : ZMod n) :=
  B.cost (t+2) i + B.exc t (i+1) + B.exc t (i+1+1) + 2*B.bonus t (i+1) + 2*B.bonus t (i+1+1)

def slack (t : ℕ) (i : ZMod n) := B.pay t i - 2

lemma budget (t : ℕ) (hr : B.rigid t) (i : ZMod n) :
    B.pay t i + 10 =
      3*(win m B.s (t+2) i + win m B.h (t+2) i + win m B.d (t+2) i +
        B.s (t+2) (i+1) + B.s (t+2) (i+1+1) + B.bonus t (i+1) + B.bonus t (i+1+1)) := by
  have h := B.wins (t+2) i
  have hh := B.exact_gap t hr (i+1)
  have hj := B.exact_gap t hr (i+1+1)
  rw [add_sub_cancel_right] at hh hj
  unfold pay
  omega

lemma low (t : ℕ) (hr : B.rigid t) (i : ZMod n) :
    B.slack t i + 2 = B.pay t i ∧ (B.slack t i = 0 ∨ 3 ≤ B.slack t i) := by
  have := B.budget t hr i
  unfold slack
  omega

lemma slack_sum (t : ℕ) (hr : B.rigid t) :
    (∑ i, B.slack t i) + 2*n = A + 10 := by
  have h := sum_congr (s₁ := univ) rfl (fun i _ => (B.low t hr i).1)
  unfold pay at h
  simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,← mul_sum] at h
  rw [sum_step (B.exc t),sum_step (fun i => B.exc t (i+1)),sum_step (B.exc t),
    sum_step (B.bonus t),sum_step (fun i => B.bonus t (i+1)),sum_step (B.bonus t),
    B.exc_sum t hr,B.bonus_sum t hr] at h
  have ha : ∑ i, B.cost (t+2) i = A := B.score (t+2)
  omega

lemma one_pos (B : Book m n A) (i : ZMod n) : i+1 ≠ i := by
  have h := B.small
  have : Fact (1 < n) := ⟨by omega⟩
  exact fun h => one_ne_zero (add_left_cancel (h.trans (add_zero _).symm))

lemma only_one (t : ℕ) (hr : B.rigid t) (i j : ZMod n) (hne : i ≠ j) :
    B.pay t i ≤ 2 ∨ B.pay t j ≤ 2 := by
  have hh := B.slack_sum t hr
  have hb := B.small
  have hi := B.low t hr i
  have hj := B.low t hr j
  have := paired (f := B.slack t) i j hne
  omega

lemma unique (t : ℕ) (hr : B.rigid t) (i : ZMod n) : B.bonus t i ≤ 1 := by
  have he : i-1 ≠ i-1-1 := by simpa only [sub_add_cancel] using B.one_pos (i-1-1)
  have hh := B.only_one t hr _ _ he
  unfold pay at hh
  simp only [sub_add_cancel] at hh
  omega

lemma shifts (t : ℕ) (hr : B.rigid t) (i : ZMod n) :
    B.s (t+1) (i-1) ≤ B.s (t+2) i ∧ B.s (t+3) i ≤ B.s (t+2) (i-1) := by
  have he := B.exact_gap t hr i
  unfold bonus exc at he
  have hu := B.unique t hr i
  unfold bonus at hu
  obtain ⟨_,_,_,h1,h2,h3,h,d,k,l,_,_⟩ := B.counts t hr
  have outer := hr.2.2.2.2
  unfold total at outer
  constructor
  · have hp := B.gaps t i
    have hq := B.lag (t+1) i
    have hq' := B.lag (t+2) i
    have hw := B.rate (t+1) i
    have hw' := B.rate (t+1) (i-1)
    rw [vanish h,vanish d] at hw hw'
    have hv := single (le_refl (∑ i, B.v t i)) (i-1)
    have hc := single (B.omitted t).le i
    simp only [Nat.add_assoc,Nat.reduceAdd] at hw hw'
    omega
  · have hp := B.gaps (t+2) i
    have hq := B.lag (t+2) i
    have hq' := B.lag (t+3) i
    have hw := B.rate (t+2) i
    have hw' := B.rate (t+2) (i-1)
    rw [vanish k,vanish l] at hw hw'
    have hv := single (le_refl (∑ i, B.v (t+4) i)) i
    have hc := single (B.omitted (t+2)).le i
    simp only [Nat.add_assoc,Nat.reduceAdd] at hw hw' hp hc
    omega

lemma cmp {a b : ZMod n → ℕ} (h : ∀ i, a i ≤ b i) (he : ∑ i, a i = ∑ i, b i) :
    ∀ i, a i = b i := fun i =>
  (sum_eq_sum_iff_of_le (fun j _ => h j)).mp he i (mem_univ _)

lemma neighbors (t : ℕ) (hr : B.rigid t) (i : ZMod n) :
    B.bonus t i = B.s (t+2) i + B.s (t+2) (i-1) := by
  obtain ⟨a,b,c,_⟩ := B.counts t hr
  unfold total at a b c
  have h1 := B.shifts t hr
  have h2 := cmp (a := fun j => B.s (t+1) (j-1)) (b := B.s (t+2))
    (fun j => (h1 j).1) (by rw [sum_back,a,b]) i
  have h3 := cmp (a := B.s (t+3)) (b := fun j => B.s (t+2) (j-1))
    (fun j => (h1 j).2) (by rw [sum_back,c,b]) i
  exact congrArg₂ (·+·) h2 h3

lemma two_pos (B : Book m n A) (i : ZMod n) : i+1+1 ≠ i := by
  have h := B.small
  have hn : (2:ZMod n) ≠ 0 := by
    have hv := ZMod.val_natCast n 2
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    intro e
    rw [Nat.cast_ofNat,e,ZMod.val_zero] at hv
    omega
  intro he
  exact hn (add_left_cancel (a := i) (by rw [show (2:ZMod n) = 1+1 by ring,← add_assoc,he,add_zero]))

lemma mark (t : ℕ) (hr : B.rigid t) (p : ZMod n) (hp : 0 < B.s (t+2) p) :
    (∀ i, i ≠ p → B.s (t+2) i = 0) ∧ B.s (t+2) p = 1 := by
  have h := (B.counts t hr).2.1
  unfold total at h
  exact ⟨fun i hi => by have := paired (f := B.s (t+2)) i p hi; omega,
    by have := single h.le p; omega⟩

lemma pick (t : ℕ) (hr : B.rigid t) : ∃ p, 0 < B.s (t+2) p := by
  by_contra! he
  have hh := sum_eq_zero (s := univ) (fun i _ => Nat.eq_zero_of_le_zero (he i))
  have hx := (B.counts t hr).2.1
  unfold total at hx
  omega

lemma rigid_data (t : ℕ) (hr : B.rigid t) (p : ZMod n) (hp : 0 < B.s (t+2) p) :
    2*n = A+7 ∧ B.cost (t+2) p = 0 ∧ B.cost (t+2) (p-1-1) = 0 ∧
    win m B.s (t+2) p = 3 ∧ win m B.s (t+2) (p-1-1) = 2 ∧
    ∀ i, B.cost (t+2) i = 0 → i = p ∨ i = p-1-1 := by
  obtain ⟨h0,hp1⟩ := B.mark t hr p hp
  have hsp : p-1 ≠ p := by
    intro he
    exact B.one_pos p (by have hh := congrArg (· + 1) he.symm; simp only [sub_add_cancel] at hh; exact hh)
  have hpp : p-1-1 ≠ p := by
    intro he
    exact B.two_pos p (by have hh := congrArg (fun x => x+1+1) he.symm; simp only [sub_add_cancel] at hh; exact hh)
  have h1 : B.bonus t p = 1 := by rw [B.neighbors t hr,h0 _ hsp,hp1,add_zero]
  have h2 : B.bonus t (p+1) = 1 := by
    rw [B.neighbors t hr,add_sub_cancel_right,h0 _ (B.one_pos p),hp1,zero_add]
  have h3 : B.bonus t (p+1+1) = 0 := by
    rw [B.neighbors t hr,add_sub_cancel_right,h0 _ (B.two_pos p),h0 _ (B.one_pos p)]
  have h4 : B.bonus t (p-1) = 0 := by rw [B.neighbors t hr,h0 _ hsp,h0 _ hpp]
  have hpay : 4 ≤ B.pay t (p-1) := by
    unfold pay
    rw [sub_add_cancel,h1,h2]; omega
  have other (i : ZMod n) (hi : i ≠ p-1) : B.pay t i ≤ 2 := by
    have := B.only_one t hr i (p-1) hi
    omega
  have u := other p hsp.symm
  have v := other (p-1-1) (by
    intro he; apply hsp; have hh := congrArg (· + 1) he; simp only [sub_add_cancel] at hh; exact hh)
  unfold pay at u v
  rw [sub_add_cancel,sub_add_cancel,h1,h4] at v
  rw [h2,h3] at u
  have hc : B.cost (t+2) p = 0 := by omega
  have hd : B.cost (t+2) (p-1-1) = 0 := by omega
  have hs := B.slack_sum t hr
  have hl := B.low t hr (p-1)
  have hv := single (le_refl (∑ i, B.slack t i)) (p-1)
  have ha := B.small
  refine ⟨by omega,hc,hd,?_,?_,?_⟩
  · have hh := B.budget t hr p
    unfold pay at hh
    rw [h2,h3,h0 _ (B.one_pos p),h0 _ (B.two_pos p)] at hh
    unfold cost at *
    omega
  · have hh := B.budget t hr (p-1-1)
    unfold pay at hh
    rw [sub_add_cancel,sub_add_cancel,h4,h1,h0 _ hsp,hp1] at hh
    unfold cost at *
    omega
  · intro i hi
    by_cases hic : i = p-1
    · subst i
      have ht := B.low t hr (p-1)
      unfold pay at ht
      rw [sub_add_cancel,h1,h2] at ht
      omega
    have ht := (B.low t hr i).1
    have hx := paired (f := B.exc t) (i+1+1) (i+1) (B.one_pos (i+1))
    rw [B.exc_sum t hr] at hx
    unfold pay at ht
    rw [B.neighbors t hr,B.neighbors t hr,add_sub_cancel_right,add_sub_cancel_right] at ht
    by_contra! he
    have hn : i+1 ≠ p := fun h => hic (eq_sub_iff_add_eq.mpr h)
    have hn' : i+1+1 ≠ p := fun h => he.2 (eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr h))
    rw [h0 _ hn,h0 _ he.1,h0 _ hn'] at ht
    omega

def unitCost (t : ℕ) (i : ZMod n) := B.v t i + B.h t i + 2*B.d t i

lemma cost_iff (t : ℕ) (i : ZMod n) :
    B.cost t i = 0 ↔ ∀ j < m, B.unitCost (t+j) i = 0 := by
  simp only [unitCost,cost,win,mul_sum,← sum_add_distrib,sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _),mem_range]

lemma transfer (t j : ℕ) (hj : j < m) (i : ZMod n)
    (hf : B.cost (t+j) i = 0) (hb : B.cost (t+j) (i-1-1) = 0) :
    B.cost t i = 0 := by
  rw [B.cost_iff] at hf hb ⊢
  intro k hk
  by_cases h : k < j
  · have hh := hb (k+m-j) (by omega)
    rw [show t+j+(k+m-j)=t+k+m by omega] at hh
    unfold unitCost at hh
    rw [B.cycleCost,sub_add_cancel,sub_add_cancel] at hh
    exact hh
  · have hh := hf (k-j) (by omega)
    rwa [show t+j+(k-j)=t+k by omega] at hh

lemma count_rigid (t : ℕ) (hr : B.rigid t) [DecidablePred B.rigid] :
    (∑ j ∈ range m, if B.rigid (t+j) then 1 else 0) ≤ 5 ∧ 2*n = A+7 := by
  obtain ⟨p,hp⟩ := B.pick t hr
  obtain ⟨ha,_,_,h3,h2,hz⟩ := B.rigid_data t hr p hp
  refine ⟨?_,ha⟩
  have h (j : ℕ) (hj : j ∈ range m) :
      (if B.rigid (t+j) then 1 else 0) ≤ B.s (t+2+j) p + B.s (t+2+j) (p-1-1) := by
    split
    · next he =>
        obtain ⟨q,hq⟩ := B.pick (t+j) he
        obtain ⟨_,hf,hb,_⟩ := B.rigid_data _ he q hq
        rw [show t+j+2=t+2+j by omega] at hf hb hq
        rcases hz q (B.transfer (t+2) j (mem_range.mp hj) q hf hb) with rfl|rfl <;> omega
    · omega
  have hs := sum_le_sum h
  rw [sum_add_distrib] at hs
  unfold win at h3 h2
  omega

end Book

lemma count_flags {A : ℕ} (B : Book m n A) (f : ZMod m → ℕ)
    [DecidablePred B.rigid]
    (he : ∀ t : ℕ, f (t+1+1) = if B.rigid t then 1 else 0) :
    (∑ x, f x) ≤ 5 ∧ (0 < (∑ x, f x) → 2*n ≤ A+7) := by
  have hs (t : ℕ) : (∑ x, f x) =
      ∑ j ∈ range m, if B.rigid (t+j) then 1 else 0 := by
    rw [← Grid.distance ((t:ZMod m)+1+1) f]
    apply sum_congr rfl
    intro j _
    rw [← he,Nat.cast_add]
    congr 1
    abel
  by_cases h : ∃ t, B.rigid t
  · obtain ⟨t,ht⟩ := h
    rw [hs t]
    exact ⟨(B.count_rigid t ht).1,fun _ => (B.count_rigid t ht).2.le⟩
  · push Not at h
    rw [hs 0]
    simp [h]

end LoomLock
open LoomLock
theorem OMA.solution : OMA.R_oeis_a094087_R1_H1_R3_H2_R2.H3 := by
  classical
  intro r m inst hr hm D hD hN T f g hsub ht
  rcases ht with ⟨hmove,hperm,hf,hg⟩
  let X : Arrows m := ⟨by omega,D,hD,hN,T,f,g,hsub,hmove,hperm⟩
  intro v j c cost hsmall v' j' p
  let B := X.book r cost hm hf hg X.score hsmall
  let flag := fun x : ZMod m =>
    if 0 < j' (x-1) ∧ 0 < j' x ∧ 0 < j' (x+1) ∧
        v' (x-1) + v' x + v' (x+1) = 1 ∧
        v' (x-1-1) + v' (x+1+1) ≤ 1 then 1 else 0
  have hv (t : ℕ) : total B.v t = v t := (X.grid.vc_sum t).trans (X.vertical t).symm
  have hj (t : ℕ) : total B.s t = j t := (X.grid.sc_sum t).trans (X.jumps t).symm
  have hc (t : ℕ) : B.c t = c t := (X.omitted t).symm
  apply count_flags B flag
  intro t
  have h3 : t+3 = t+1+1+1 := by omega
  have h4 : t+4 = t+1+1+1+1 := by omega
  simp only [flag,Book.rigid,hv,hj,hc,j',v',h4,h3,show t+2=t+1+1 by omega,
    Nat.cast_succ,add_sub_cancel_right]
