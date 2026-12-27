import OMAReductions.R_oeis_a094087_R1_H1_R3_H2_R2

/-!
Credit: @mjkang-estrella

Richard Bean's domination conjecture at https://oeis.org/A094087 .
Statement by Sudharsan Rajendiran, first reduction by @Hiphex.
The winding system, the use of first arrival and skip marks, the expected
two-rank shift and the gap-correction strategy are due to @billylubanski in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a094087.R1.H1.R3.H2.R2.lean .
This proves the rank-data step H2 without needing its upper bound on cost.

We split each skip at the source height. R(y) counts incoming marks strictly
below y, plus a running offset. At a column we add the flux across height y,
first from vertical moves, then from the horizontal advances. Private
neighbors forbid the only crossing that would misassign the second drop.
For a rank i, counting the occurrences of i in [0,R(y)) telescopes the
vertical displacement without choosing lifts of any individual path.
The jump halves charge opposite corrections at their common rank.
After m columns every R(y) has gained 2r, two turns less two ranks.
The two leftover widths are bounded locally by coverage of the column.
-/

open OMA.S_oeis_a094087

open Finset
namespace Loom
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

lemma cost (x : ZMod m) (R : ZMod m → ℕ) (h : Lift n R (G.I x)) :
    ∃ a z : ZMod n → ℕ, (∑ i, a i) = G.charge x ∧ ∀ i,
      time (G.advance x R) i + 3*z i + 2*G.skipped (x+1) (G.advance x R) i =
        time R i + a i + 2 + 2*G.skipped x R i := by
  let q := G.Q x R
  refine ⟨fun i => (∑ y, G.V x y * hit (R y) i) +
      ∑ y, (G.H x y + 2*G.D x y) * hit (q y) i,
    fun i => ∑ y, (G.H x y + G.D x y + G.S x y) * hit (q y) i, ?_, ?_⟩
  · rw [sum_add_distrib,sum_comm]
    conv_lhs => arg 2; rw [sum_comm]
    simp only [← mul_sum,hits,mul_one,charge]
  intro i
  rw [G.jump,G.skipQ]
  have ho := sum_hit_of_lift (G.lift_Q h) (G.o_le x) i
  have ht : time (G.advance x R) i =
      time R i + ∑ y, G.V x y * hit (R y) i +
      (∑ y, G.B x y * hit (q y) i) + ∑ y, G.L x y * hit (q y) i := by
    unfold time
    simp only [G.point x R h i,sum_add_distrib]
    rw [sum_step (fun y => G.L x y * hit (G.Q x R y) i)]
  rw [ht]
  simp only [q,O,B,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at ho ⊢
  omega

lemma walk (x : ZMod m) (R : ZMod m → ℕ) (h : Lift n R (G.I x)) (k : ℕ) :
    ∃ (W : ZMod m → ℕ) (a z : ZMod n → ℕ),
      Lift n W (G.I (x+k)) ∧
      (∑ y, W y) = (∑ y, R y) + (∑ t ∈ range k, G.drop (x+t)) ∧
      (∑ i, a i) = (∑ t ∈ range k, G.charge (x+t)) ∧
      ∀ i, time W i + 3*z i + 2*G.skipped (x+k) W i =
        time R i + a i + 2*k + 2*G.skipped x R i := by
  induction k with
  | zero => exact ⟨R,fun _ => 0,fun _ => 0,by simpa,by simp,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨W,a,z,hl,hs,ha,hz⟩ := ih
    obtain ⟨b,c,hb,hc⟩ := G.cost _ _ hl
    refine ⟨G.advance (x+k) W,fun i => a i+b i,fun i => z i+c i,?_,?_,?_,?_⟩
    · simpa only [Nat.cast_succ,← add_assoc] using G.lift_advance hl
    · rw [G.advance_sum,hs,sum_range_succ,add_assoc]
    · rw [sum_add_distrib,ha,hb,sum_range_succ]
    · intro i
      rw [Nat.cast_succ,← add_assoc x]
      have := hz i
      have := hc i
      dsimp only
      omega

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

/-- A height is covered by a mark, or charged to one of the exceptional cells.
Each jump removes two cells on its upper side and one on its lower side. -/
def Covers (x : ZMod m) (E : ZMod m → ℕ) : Prop :=
  ∀ y, 1 ≤ E y + G.U x (y-1-1) + G.U x (y-1) +
    G.I x y + G.I x (y+1) + G.U x (y+1+1)

lemma lower (x y : ZMod m) (R : ZMod m → ℕ) (h : Lift n R (G.I x))
    (i : ZMod n) (E : ZMod m → ℕ) (he : G.Covers x E) :
    hit (R y) i ≤ E y * hit (R y) i +
      G.U x (y-1-1) * hit (R (y-1-1)) (i-1) +
      G.U x (y-1) * hit (R (y-1)) (i-1) +
      G.I x y * hit (R y) i +
      G.I x (y+1) * hit (R (y+1)) i +
      G.U x (y+1+1) * hit (R (y+1+1)) i := by
  have mont (z : ZMod m) (hz : 0 < G.U x (z-1)) :
      hit (R z) i = hit (R (z-1)) (i-1) := by
    have h1 : G.I x (z-1) = 1 := by have := G.i_le x (z-1); unfold I at *; omega
    simpa only [sub_add_cancel,h1,hit_next] using lift_hit h i (z-1)
  have pos (a : ℕ) (u : 0 < a) (v : ℕ) : v ≤ a*v := Nat.le_mul_of_pos_left v u
  by_cases e : 0 < E y
  · have := pos _ e (hit (R y) i); omega
  by_cases a : 0 < G.I x y
  · have := pos _ a (hit (R y) i); omega
  have ay : hit (R (y+1)) i = hit (R y) i := by
    rw [lift_hit h,show G.I x y = 0 by omega,add_zero]
  by_cases b : 0 < G.I x (y+1)
  · have := pos _ b (hit (R (y+1)) i); omega
  by_cases c : 0 < G.U x (y+1+1)
  · have az := lift_hit h i (y+1)
    rw [show G.I x (y+1) = 0 by omega,add_zero] at az
    have := pos _ c (hit (R (y+1+1)) i)
    omega
  by_cases d : 0 < G.U x (y-1)
  · have := pos _ d (hit (R (y-1)) (i-1))
    have := mont y d
    omega
  have u : 0 < G.U x (y-1-1) := by have := he y; omega
  have z : G.I x (y-1) = 0 := by
    have v : G.S x (y-1) = 0 := by
      by_contra! hS
      have h0 : G.F x (y-1-1) = 0 := G.back x (y-1) (by exact Nat.pos_of_ne_zero hS)
      rw [G.flow] at h0
      omega
    unfold I; omega
  have az := lift_hit h i (y-1)
  rw [sub_add_cancel,z,add_zero] at az
  have := mont (y-1) u
  have := pos _ u (hit (R (y-1-1)) (i-1))
  omega

def surplus (R E : ZMod m → ℕ) (i : ZMod n) := ∑ y, E y * hit (R y) i

lemma gap (x : ZMod m) (R : ZMod m → ℕ) (h : Lift n R (G.I x))
    (i : ZMod n) (E : ZMod m → ℕ) (he : G.Covers x E) :
    width R i + 2*G.skipped x R (i-1) + G.skipped x R i ≤ 5 + surplus R E i := by
  have eq (j : ZMod n) :
      (∑ y, G.U x y * hit (R y) j) + G.skipped x R j = 1 := by
    simpa only [I,add_mul,sum_add_distrib,skipped] using sum_hit_of_lift h (G.i_le x) j
  have H := sum_le_sum (s := univ) fun y _ => G.lower x y R h i E he
  simp only [sum_add_distrib] at H
  rw [sum_back (fun y => G.U x (y-1) * hit (R (y-1)) (i-1)),
      sum_back (fun y => G.U x y * hit (R y) (i-1)),
      sum_step (fun y => G.I x y * hit (R y) i),
      sum_step (fun y => G.U x (y+1) * hit (R (y+1)) i),
      sum_step (fun y => G.U x y * hit (R y) i),
      sum_hit_of_lift h (G.i_le x) i] at H
  unfold width surplus
  have := eq i
  have := eq (i-1)
  omega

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

/-- The horizontal winding fixes the number of ranks. The vertical winding gives
two full turns less two ranks at every height. -/
theorem ranks (r : ℕ) (hm : m = 5*r+1)
    (x : ZMod m) (E : ZMod m → ℕ) (he : G.Covers x E)
    (hn : ∑ y, G.I x y = r+1) (hd : ∑ y, G.drop y = m*(2*r)) :
    ∃ (a b u : ZMod (r+1) → ℕ),
      (∑ i, a i) = (∑ y, G.charge y) ∧
      (∑ i, b i) + 3*(∑ y, G.S x y) = 4 + ∑ i, u i ∧
      (∑ i, u i) = (∑ y, E y) ∧
      ∀ i, (a i + u i + u (i+1)) % 3 = (2+b i+b (i+1)) % 3 := by
  let R := start (G.I x)
  have h : Lift (r+1) R (G.I x) := lift_start _ hn
  obtain ⟨W,a,z,hW,hs,ha,hz⟩ := G.walk x R h m
  rw [distance,hd] at hs
  rw [distance] at ha
  simp only [ZMod.natCast_self,add_zero] at hW hz
  have hw := close h hW _ hs
  let u : ZMod (r+1) → ℕ := surplus R E
  let s : ZMod (r+1) → ℕ := G.skipped x R
  let b (i : ZMod (r+1)) := 5 + u i - (width R i + 2*s (i-1) + s i)
  have hb (i : ZMod (r+1)) :
      b i + (width R i + 2*s (i-1) + s i) = 5 + u i :=
    Nat.sub_add_cancel (G.gap x R h i E he)
  refine ⟨fun i => a (i-1),b,u, (sum_back a).trans ha,?_,?_,?_⟩
  · have h1 : ∑ i : ZMod (r+1), width R i = m := by
      unfold width
      rw [sum_comm]
      simp only [hits,sum_const,card_univ,ZMod.card,smul_eq_mul,mul_one]
    have h2 : ∑ i, s i = ∑ y, G.S x y := by
      unfold s skipped
      rw [sum_comm]
      simp only [← mul_sum,hits,mul_one]
    have h3 := sum_congr (s₁ := univ) rfl (fun i _ => hb i)
    simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,
      ← mul_sum,sum_back,h1,h2] at h3
    omega
  · unfold u surplus
    rw [sum_comm]
    simp only [← mul_sum,hits,mul_one]
  · intro i
    dsimp only
    have ht : time W (i-1) + width R i + width R (i+1) = time R (i-1) + 2*m := by
      have hf (y : ZMod m) := wrap_tick r (R y) (i-1)
      have hh := sum_congr (s₁ := univ) rfl (fun y _ => hf y)
      simp only [sub_add_cancel,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul] at hh
      unfold time width
      simp only [hw]
      rw [mul_comm 2 m]
      exact hh
    have hk : G.skipped x W (i-1) = s (i+1) := by
      simp only [skipped,s,hw,wrap_hit,sub_add_cancel]
    have hh := hz (i-1)
    rw [hk] at hh
    change _ = _ + _ + _ + 2*s (i-1) at hh
    have h1 := hb i
    have h2 := hb (i+1)
    rw [add_sub_cancel_right] at h2
    omega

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

def extra (x y : ZMod m) :=
  A.C (x-1) y + A.C (x+1) y + A.C x (y-1) + A.C x y + A.C x (y+1) +
    A.grid.V (x-1) y + A.grid.V (x+1) (y+1) + A.grid.V x (y+1+1+1)

lemma cover (x : ZMod m) : A.grid.Covers x (A.extra x) := by
  intro y
  have hf (z : ZMod m) : A.grid.V x z ≤ A.grid.F x z := by unfold Grid.F; omega
  have h0 := hf y
  have h1 := hf (y+1)
  have h2 := hf (y+1+1)
  have h3 := A.grid.flow x (y-1)
  rw [sub_add_cancel] at h3
  have h4 := A.grid.flow x y
  have h5 := A.grid.flow x (y+1)
  have h6 := A.grid.flow x (y+1+1)
  have hl : A.grid.F (x-1) y ≤ A.grid.V (x-1) y + A.grid.U x (y-1-1) +
      A.grid.U x (y-1) + A.grid.U x y + A.grid.S x y := by
    simp only [Grid.F,Grid.U,Grid.S,sub_add_cancel]; omega
  have hr : A.grid.F (x+1) y ≤ A.grid.V (x+1) (y+1) + A.grid.F x y +
      A.grid.F x (y+1) + A.grid.F x (y+1+1) + A.grid.S x (y+1) := by
    rw [A.grid.flow]
    simp only [Grid.F,Grid.U,Grid.S,add_sub_cancel_right]; omega
  unfold extra Grid.I
  obtain ⟨⟨a,b⟩,hp,hp'⟩ := A.cv (x,y)
  have hc := A.pos a b hp
  rcases hp' with he|he
  · cases he; omega
  · change (a=x ∧ (b=y+1 ∨ b=y-1)) ∨ (b=y ∧ (a=x+1 ∨ a=x-1)) at he
    rcases he with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl⟩ <;> omega

lemma budget (x : ZMod m) :
    ∑ y, A.extra x y = (∑ y, A.grid.V (x-1) y) + (∑ y, A.grid.V x y) +
      (∑ y, A.grid.V (x+1) y) +
      ((∑ y, A.C (x-1) y) + 3*(∑ y, A.C x y) + ∑ y, A.C (x+1) y) := by
  simp only [extra,sum_add_distrib]
  rw [sum_back,sum_step (A.C x),sum_step (A.grid.V (x+1)),
    sum_step (fun y => A.grid.V x (y+1+1)),
    sum_step (fun y => A.grid.V x (y+1)),sum_step (A.grid.V x)]
  omega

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
end Loom

open Loom

theorem OMA.solution : OMA.R_oeis_a094087_R1_H1_R3_H2_R2.H2 := by
  intro r m inst hr hm D hD hN T f g hsub ht
  rcases ht with ⟨hmove,hperm,hf,hg⟩
  let A : Arrows m := ⟨by omega,D,hD,hN,T,f,g,hsub,hmove,hperm⟩
  intro v j c cost _ x
  obtain ⟨a,b,u,ha,hb,hu,hmod⟩ := A.grid.ranks r hm x _ (A.cover x)
    (A.count x r hf) (A.drops.trans hg)
  refine ⟨Equiv.addRight (1 : ZMod (r+1)),a,b,u,ha.trans A.score,?_,?_,hmod⟩
  · have hj : j x = ∑ y, A.grid.S x y := A.jumps x
    rw [hj]
    exact hb
  · have hv (t : ZMod m) : v t = ∑ y, A.grid.V t y := A.vertical t
    have hc (t : ZMod m) : c t = ∑ y, A.C t y := A.omitted t
    rw [hv,hv,hv,hc,hc,hc]
    exact le_of_eq (hu.trans (A.budget x))
