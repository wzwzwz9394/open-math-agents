import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R2_H1_R1
import Mathlib

-- Credit: @mjkang-estrella
-- https://www.erdosproblems.com/23 and Formal Conjectures authors
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/ErdosProblems/23.lean
-- Split and parity lemma by @alan008
-- https://github.com/lefttosolve2/open-math-agents/pull/277601
-- Degree identity as in the ancestor
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos23.erdos_23.variants.n5.R3.H2.R2.H2.R2.lean
-- Related flag bounds by Balogh, Clemen and Lidický https://arxiv.org/abs/2103.14179
-- Earlier sparse bounds in a different branch by @lastguru-net, found
-- after this proof was devised, include the stronger m ≤ 88 bound
-- via eight-vertex flags and a Gaussian argument for m ≤ 77
-- https://github.com/lefttosolve2/open-math-agents/pull/269487
-- https://github.com/lefttosolve2/open-math-agents/pull/268846
-- Related rooted-cut approach of Ferudun https://arxiv.org/abs/2606.28041
-- (withdrawn, see v2; no certificate or theorem from there is assumed).
--
-- For a triangle-free graph on 25 vertices with at most 80 edges we
-- prove directly that at most 25 deletions suffice. No maximality,
-- degree, structure or prior small-cut hypotheses are required.
--
-- We average over ordered injective FIVE-tuples a,b,c,x,y. The first
-- three vertices are roots. Color the remaining vertices according to
-- their three adjacency bits. If every cut leaves at least 26 edges,
-- each such coloring supplies a linear inequality on the flag counts.
-- Further inequalities come from m, the number of edges, and from
-- (X-r)(X-r-1) ≥ 0 for integer weighted counts X of non-root vertices.
-- Keeping all finite-population corrections is important here.
--
-- A linear program suggested the 14 rows for each of three ranges of m.
-- The integer weights and a short redistribution certificate suffice
-- to verify the resulting contradiction on all labeled flags. A transfer
-- along an adjacent transposition sums to zero over injective tuples.
-- The packed numbers give one such transfer per graph, constructed by
-- accumulating score plus one towards a root of each permutation orbit.
-- All inequalities are checked in Lean; the generating LP, graph atlas
-- and spanning-tree choices are irrelevant to the validity of the proof.

open Finset SimpleGraph
open scoped Classical
namespace Cut25
abbrev V := Fin 25

structure Flag where
  ab : Bool
  ac : Bool
  bc : Bool
  ax : Bool
  bx : Bool
  cx : Bool
  ay : Bool
  by' : Bool
  cy : Bool
  xy : Bool

def idx (a b c : Bool) : ℕ := a.toNat + 2*b.toNat + 4*c.toNat

namespace Flag
def tri (d : Flag) := idx d.ab d.ac d.bc
def u (d : Flag) := idx d.ax d.bx d.cx
def v (d : Flag) := idx d.ay d.by' d.cy
def code (d : Flag) := d.tri + 8*d.u + 64*d.v + 512*d.xy.toNat

def bad (d : Flag) : Bool :=
  (d.ab && d.ac && d.bc) || (d.ab && d.ax && d.bx) ||
  (d.ac && d.ax && d.cx) || (d.bc && d.bx && d.cx) ||
  (d.ab && d.ay && d.by') || (d.ac && d.ay && d.cy) ||
  (d.bc && d.by' && d.cy) || (d.ax && d.ay && d.xy) ||
  (d.bx && d.by' && d.xy) || (d.cx && d.cy && d.xy)

def s0 (d : Flag) : Flag :=
  ⟨d.ab, d.bc, d.ac, d.bx, d.ax, d.cx, d.by', d.ay, d.cy, d.xy⟩
def s1 (d : Flag) : Flag :=
  ⟨d.ac, d.ab, d.bc, d.ax, d.cx, d.bx, d.ay, d.cy, d.by', d.xy⟩
def s2 (d : Flag) : Flag :=
  ⟨d.ab, d.ax, d.bx, d.ac, d.bc, d.cx, d.ay, d.by', d.xy, d.cy⟩
def s3 (d : Flag) : Flag :=
  ⟨d.ab, d.ac, d.bc, d.ay, d.by', d.cy, d.ax, d.bx, d.cx, d.xy⟩
end Flag

def hit (e i j : Bool) : ℤ := bif e && (i == j) then 1 else 0

def cost (q p : ℕ) (d : Flag) : ℤ :=
  let a := p.testBit 0
  let b := p.testBit 1
  let c := p.testBit 2
  let x := q.testBit d.u
  let y := q.testBit d.v
  462 * hit d.xy x y + 44 * (hit d.ax a x + hit d.bx b x + hit d.cx c x)
    + 2 * (hit d.ab a b + hit d.ac a c + hit d.bc b c)

def coeff (q i : ℕ) : ℤ := Nat.land (Nat.shiftRight q (2*i)) 3

def poly (x y r : ℤ) : ℤ :=
  462 * x * y + 22 * (x*x - (2*r+1)*x) + r*(r+1)

inductive Test
  | cut (q p : ℕ)
  | low
  | hi
  | quad (q r : ℕ)

def Test.eval (l h : ℕ) (d : Flag) : Test → ℤ
  | .cut q p => cost q p d - 52
  | .low => cost 0 0 d - 2*l
  | .hi => 2*(h:ℤ) - cost 0 0 d
  | .quad q r => poly (coeff q d.u) (coeff q d.v) r

structure Row where
  t : ℕ
  w : ℕ
  test : Test

def score (l h : ℕ) (d : Flag) : List Row → ℤ
  | [] => 0
  | r :: rs => (bif Nat.beq r.t d.tri then (r.w:ℤ) * r.test.eval l h d else 0) + score l h d rs

structure Bundle where
  width : ℕ
  table : ℕ
  rows : List Row

def ticket (B : Bundle) (i : ℕ) (d : Flag) : ℤ :=
  let x := Nat.land (Nat.shiftRight B.table (B.width * d.code)) (Nat.shiftLeft 1 B.width - 1)
  bif Nat.beq (Nat.land x 3) i then
    bif x.testBit 2 then -((Nat.shiftRight x 3 : ℕ) : ℤ) else (Nat.shiftRight x 3 : ℕ)
  else 0

def net (B : Bundle) (d : Flag) : ℤ :=
  (ticket B 0 d.s0 - ticket B 0 d) + (ticket B 1 d.s1 - ticket B 1 d) +
  (ticket B 2 d.s2 - ticket B 2 d) + (ticket B 3 d.s3 - ticket B 3 d)

def good (l h : ℕ) (B : Bundle) (d : Flag) : Bool :=
  d.bad || decide (score l h d B.rows + net B d < 0)

abbrev AllGood (l h : ℕ) (B : Bundle) : Prop :=
  ∀ a b c d e f g i j k : Bool, good l h B ⟨a,b,c,d,e,f,g,i,j,k⟩ = true

variable (G : SimpleGraph V) [DecidableRel G.Adj]

def mark (a b : V) : Bool := decide (G.Adj a b)

lemma mark_sym (a b : V) : mark G a b = mark G b a := by
  simp [mark, G.adj_comm (u := a) (v := b)]

def flag (a b c x y : V) : Flag :=
  ⟨mark G a b, mark G a c, mark G b c,
    mark G a x, mark G b x, mark G c x,
    mark G a y, mark G b y, mark G c y, mark G x y⟩

lemma clean (hf : G.CliqueFree 3) (a b c x y : V) : (flag G a b c x y).bad = false := by
  have no (i j k : V) : (mark G i j && mark G i k && mark G j k) = false := by
    apply Bool.eq_false_iff.mpr
    simp only [Ne, mark, Bool.and_eq_true, decide_eq_true_eq]
    exact fun ⟨⟨h, h'⟩, h''⟩ => hf {i,j,k} (is3Clique_triple_iff.mpr ⟨h, h', h''⟩)
  simp only [Flag.bad, flag, no, Bool.false_or]

def pairs (S : Finset V) (f : V → V → ℤ) : ℤ :=
  ∑ x ∈ S, ∑ y ∈ S.erase x, f x y

lemma pairs_eq (S : Finset V) (f : V → V → ℤ) :
    pairs S f = (∑ x ∈ S, ∑ y ∈ S, f x y) - ∑ x ∈ S, f x x := by
  rw [pairs, ← sum_sub_distrib]
  refine sum_congr rfl fun x hx => ?_
  exact eq_sub_of_add_eq (sum_erase_add _ _ hx)

lemma swap (S : Finset V) (f : V → V → ℤ) :
    (∑ x ∈ S, ∑ y ∈ S.erase x, f x y) = ∑ x ∈ S, ∑ y ∈ S.erase x, f y x := by
  change pairs S f = pairs S (fun x y => f y x)
  rw [pairs_eq, pairs_eq, sum_comm]

def rest (a b c : V) := (((univ : Finset V).erase a).erase b).erase c

def total (f : Flag → ℤ) : ℤ :=
  ∑ a, ∑ b ∈ univ.erase a, ∑ c ∈ (univ.erase a).erase b,
    ∑ x ∈ rest a b c, ∑ y ∈ (rest a b c).erase x, f (flag G a b c x y)

lemma total0 (f : Flag → ℤ) : total G (fun d => f d.s0) = total G f := by
  unfold total
  rw [swap]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [rest, erase_right_comm (a := b) (b := a), Flag.s0, flag, mark_sym G b a]

lemma total1 (f : Flag → ℤ) : total G (fun d => f d.s1) = total G f := by
  unfold total
  refine sum_congr rfl fun a _ => ?_
  rw [swap]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  simp only [rest, erase_right_comm (a := c) (b := b), Flag.s1, flag, mark_sym G c b]

lemma total2 (f : Flag → ℤ) : total G (fun d => f d.s2) = total G f := by
  unfold total rest
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [swap]
  refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => ?_
  simp only [erase_right_comm (a := x) (b := c), Flag.s2, flag, mark_sym G x c]

lemma total3 (f : Flag → ℤ) : total G (fun d => f d.s3) = total G f := by
  unfold total
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
  rw [swap]
  simp only [Flag.s3, flag, mark_sym]

lemma total_add (f g : Flag → ℤ) :
    total G (fun d => f d + g d) = total G f + total G g := by
  simp only [total, sum_add_distrib]

lemma total_sub (f g : Flag → ℤ) :
    total G (fun d => f d - g d) = total G f - total G g := by
  simp only [total, sum_sub_distrib]

lemma total_net (B : Bundle) : total G (net B) = 0 := by
  unfold net
  rw [total_add, total_add, total_add, total_sub, total_sub, total_sub, total_sub,
    total0, total1, total2, total3]
  ring

lemma total_neg (f : Flag → ℤ) (h : ∀ a b c x y, f (flag G a b c x y) < 0) :
    total G f < 0 := by
  have nonempty (S : Finset V) (hS : 1 ≤ S.card) (g : V → ℤ) (hn : ∀ u ∈ S, g u < 0) :
      ∑ u ∈ S, g u < 0 :=
    (sum_lt_sum_of_nonempty (card_pos.mp hS) (g := fun _ => (0:ℤ)) hn).trans_eq (by simp)
  unfold total rest
  apply nonempty _ (by simp)
  intro a ha
  apply nonempty _ (by simp)
  intro b hb
  apply nonempty _ (by simp [card_erase_of_mem hb])
  intro c hc
  apply nonempty _ (by rw [card_erase_of_mem hc, card_erase_of_mem hb]; simp)
  intro x hx
  apply nonempty _ (by rw [card_erase_of_mem hx, card_erase_of_mem hc, card_erase_of_mem hb]; simp)
  exact fun y _ => h a b c x y

lemma pairs_sum (S : Finset V) (hS : S.card = 22)
    (f : V → V → ℤ) (g : V → ℤ) (z : ℤ) :
    pairs S (fun x y => f x y + g x + z) =
      (∑ x ∈ S, ∑ y ∈ S, f x y) - (∑ x ∈ S, f x x) +
        21 * (∑ x ∈ S, g x) + 462 * z := by
  rw [pairs_eq]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hS, Nat.cast_ofNat, ← mul_sum]
  ring

lemma pairs_const (S : Finset V) (hS : S.card = 22) (z : ℤ) :
    pairs S (fun _ _ => z) = 462 * z := by
  rw [pairs_eq]
  simp only [sum_const, nsmul_eq_mul, hS, Nat.cast_ofNat]
  ring

lemma pairs_quad (S : Finset V) (hS : S.card = 22) (f : V → ℤ) (r : ℤ) :
    0 ≤ pairs S (fun x y => poly (f x) (f y) r) := by
  let X := ∑ x ∈ S, f x
  have eq : pairs S (fun x y => poly (f x) (f y) r) = 462*(X-r)*(X-r-1) := by
    unfold poly
    rw [pairs_sum S hS (fun x y => 462 * f x * f y)
      (fun x => 22 * (f x * f x - (2*r+1)*f x))]
    simp only [← mul_sum, ← sum_mul, sum_sub_distrib, mul_assoc, X]
    ring
  rw [eq]
  rcases le_or_gt X r with ht | ht
  · exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
      (by omega)) (by omega)
  · exact mul_nonneg (mul_nonneg (by norm_num) (by omega)) (by omega)

def mass (w : V → V → ℤ) (S : Finset V) : ℤ := ∑ x ∈ S, ∑ y ∈ S, w x y

lemma peel (w : V → V → ℤ) (symm : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0)
    (S : Finset V) (a : V) (ha : a ∈ S) :
    mass w S = mass w (S.erase a) + 2 * ∑ i ∈ S.erase a, w a i := by
  unfold mass
  rw [← sum_erase_add _ _ ha]
  simp_rw [show ∀ i, (∑ j ∈ S, w i j) = (∑ j ∈ S.erase a, w i j) + w i a
    from fun i => (sum_erase_add _ _ ha).symm]
  rw [sum_add_distrib, diag]
  have hs : (∑ i ∈ S.erase a, w i a) = ∑ i ∈ S.erase a, w a i :=
    sum_congr rfl (fun i _ => symm i a)
  rw [hs]
  ring

lemma three (w : V → V → ℤ) (sy : ∀ i j, w i j = w j i) (di : ∀ i, w i i = 0)
    (a b c : V) (hb : b ∈ univ.erase a) (hc : c ∈ (univ.erase a).erase b) :
    mass w univ = mass w (rest a b c) +
      2 * (∑ x ∈ rest a b c, (w a x + w b x + w c x)) +
      2 * (w a b + w a c + w b c) := by
  rw [peel w sy di _ _ (mem_univ a), peel w sy di _ _ hb, peel w sy di _ _ hc]
  rw [← sum_erase_add _ (w a) hb, ← sum_erase_add _ (w a) hc,
    ← sum_erase_add _ (w b) hc]
  simp only [rest, sum_add_distrib]
  ring

def W (f : V → Bool) (i j : V) : ℤ := hit (mark G i j) (f i) (f j)

lemma Wsym (f : V → Bool) (i j : V) : W G f i j = W G f j i := by
  simp only [W, hit, mark_sym G i j]
  cases f i <;> cases f j <;> rfl

lemma Wdiag (f : V → Bool) (i : V) : W G f i i = 0 := by
  simp [W, hit, mark]

def color (a b c : V) (q p : ℕ) (i : V) : Bool :=
  if i = a then p.testBit 0 else if i = b then p.testBit 1 else if i = c then p.testBit 2
  else q.testBit (idx (mark G a i) (mark G b i) (mark G c i))

lemma rest_card (a b c : V) (hb : b ∈ univ.erase a) (hc : c ∈ (univ.erase a).erase b) :
    (rest a b c).card = 22 := by
  rw [rest, card_erase_of_mem hc, card_erase_of_mem hb]
  simp

lemma cost_sum (a b c : V) (hb : b ∈ univ.erase a) (hc : c ∈ (univ.erase a).erase b)
    (q p : ℕ) :
    pairs (rest a b c) (fun x y => cost q p (flag G a b c x y)) =
      462 * mass (W G (color G a b c q p)) univ := by
  let f := color G a b c q p
  let w := W G f
  have ha' : f a = p.testBit 0 := by simp [f, color]
  have hb' : f b = p.testBit 1 := by simp [f, color, (mem_erase.mp hb).1]
  have hc' : f c = p.testBit 2 := by
    simp [f, color, (mem_erase.mp hc).1, (mem_erase.mp (mem_erase.mp hc).2).1]
  have hrest (x : V) (hx : x ∈ rest a b c) :
      f x = q.testBit (idx (mark G a x) (mark G b x) (mark G c x)) := by
    simp only [rest, mem_erase] at hx
    simp [color, f, hx.1, hx.2.1, hx.2.2.1]
  have aux :
      pairs (rest a b c) (fun x y => cost q p (flag G a b c x y)) =
      pairs (rest a b c) (fun x y =>
        462 * w x y + 44 * (w a x + w b x + w c x) + 2 * (w a b + w a c + w b c)) := by
    unfold pairs
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [cost, Flag.u, Flag.v, flag, w, W, ha', hb', hc', hrest x hx,
      hrest y (mem_of_mem_erase hy)]
  rw [aux, pairs_sum _ (rest_card _ _ _ hb hc) (fun x y => 462 * w x y)
    (fun x => 44 * (w a x + w b x + w c x)),
    three _ (Wsym G f) (Wdiag G f) a b c hb hc]
  have diag : ∀ i, w i i = 0 := Wdiag G f
  change _ = 462 * (mass w (rest a b c) +
    2 * (∑ x ∈ rest a b c, (w a x + w b x + w c x)) + 2 * (w a b + w a c + w b c))
  simp only [mass, ← mul_sum, diag, mul_zero, sum_const_zero]
  ring

lemma all_edges (a b c : V) : mass (W G (color G a b c 0 0)) univ =
    2 * (G.edgeFinset.card : ℤ) := by
  have h (x : V) : (∑ y, if G.Adj x y then (1 : ℕ) else 0) = G.degree x := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← G.card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext v
    simp
  have hu : (∑ x, ∑ y, if G.Adj x y then (1:ℕ) else 0) = 2 * G.edgeFinset.card := by
    simp_rw [h, G.sum_degrees_eq_twice_card_edges]
  have hh := congrArg (Nat.cast : ℕ → ℤ) hu
  push_cast at hh
  rw [← hh]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    by_cases ha : G.Adj i j <;> simp [W, color, hit, mark, ha]

lemma pairs_sub (S : Finset V) (f g : V → V → ℤ) :
    pairs S (fun x y => f x y - g x y) = pairs S f - pairs S g := by
  simp only [pairs, sum_sub_distrib]

def noCut : Prop := ∀ f : V → Bool, 52 ≤ mass (W G f) univ

lemma test_ok (l h : ℕ) (hl : l ≤ G.edgeFinset.card) (hh : G.edgeFinset.card ≤ h)
    (hn : noCut G) (a b c : V) (hb : b ∈ univ.erase a) (hc : c ∈ (univ.erase a).erase b)
    (r : Test) : 0 ≤ pairs (rest a b c) (fun x y => r.eval l h (flag G a b c x y)) := by
  have hS := rest_card _ _ _ hb hc
  cases r with
  | cut q p =>
    simp only [Test.eval]
    rw [pairs_sub, cost_sum G a b c hb hc, pairs_const _ hS]
    have := hn (color G a b c q p)
    omega
  | low =>
    simp only [Test.eval]
    rw [pairs_sub, cost_sum G a b c hb hc, pairs_const _ hS, all_edges]
    omega
  | hi =>
    simp only [Test.eval]
    rw [pairs_sub, cost_sum G a b c hb hc, pairs_const _ hS, all_edges]
    omega
  | quad q r =>
    exact pairs_quad _ hS (fun i => coeff q (idx (mark G a i) (mark G b i) (mark G c i))) r

lemma rows_ok (l h : ℕ) (hl : l ≤ G.edgeFinset.card) (hh : G.edgeFinset.card ≤ h)
    (hn : noCut G) (a b c : V) (hb : b ∈ univ.erase a) (hc : c ∈ (univ.erase a).erase b)
    (rs : List Row) :
    0 ≤ pairs (rest a b c) (fun x y => score l h (flag G a b c x y) rs) := by
  induction rs with
  | nil => simp [score, pairs]
  | cons r rs ih =>
    have ht := mul_nonneg (Int.natCast_nonneg r.w) (test_ok G l h hl hh hn a b c hb hc r.test)
    have ident : ∀ x y, (flag G a b c x y).tri = idx (mark G a b) (mark G a c) (mark G b c) :=
      fun _ _ => rfl
    cases he : Nat.beq r.t (idx (mark G a b) (mark G a c) (mark G b c)) with
    | false =>
      simp only [score, ident, he, Bool.cond_false, zero_add]
      exact ih
    | true =>
      simp only [score, ident, he, Bool.cond_true, pairs, sum_add_distrib, ← mul_sum]
      exact add_nonneg ht ih

lemma exclude (hf : G.CliqueFree 3) (hn : noCut G) (l h : ℕ)
    (hl : l ≤ G.edgeFinset.card) (hh : G.edgeFinset.card ≤ h)
    (B : Bundle) (checks : AllGood l h B) : False := by
  have hpos : 0 ≤ total G (fun d => score l h d B.rows) := by
    exact sum_nonneg fun a _ => sum_nonneg fun b hb => sum_nonneg fun c hc =>
      rows_ok G l h hl hh hn a b c hb hc _
  have hneg : total G (fun d => score l h d B.rows + net B d) < 0 := by
    refine total_neg G _ fun a b c x y => ?_
    have aux : ∀ d, good l h B d = true := by
      rintro ⟨_,_,_,_,_,_,_,_,_,_⟩
      exact checks _ _ _ _ _ _ _ _ _ _
    have H := aux (flag G a b c x y)
    simpa only [good, clean G hf, Bool.false_or, decide_eq_true_eq] using H
  rw [total_add, total_net, add_zero] at hneg
  omega

-- Parity argument from @alan008's reduction.
private lemma even_bad (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (f : Fin 25 → Bool) :
    ∃ k : ℕ, (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1:ℕ) else 0) = k + k := by
  let a (i j : Fin 25) := if G.Adj i j ∧ f i = f j ∧ i < j then (1:ℕ) else 0
  have pair (i j : Fin 25) :
      (if G.Adj i j ∧ f i = f j then (1:ℕ) else 0) = a i j + a j i := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [a, h, h.not_gt]
    · simp [a]
    · simp [a, h, h.not_gt, G.adj_comm (u := j) (v := i), eq_comm (a := f j)]
  refine ⟨∑ i, ∑ j, a i j, ?_⟩
  simp_rw [pair, sum_add_distrib]
  exact congrArg (_ + ·) sum_comm
def cert78 : Bundle := ⟨23, 0x89f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da23600004447edd1609fa000000000000000000000001bed0658280c7f62780089c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000058000080000000000003a2dd132c1200000000000000000000000000000000000000000000000000000000003a2e1932c1b0000000000007f6278011350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000074434000000000080000000000440000017d7f9000000000020000040000080045ba0000240d0f91a8cf8000000000044000058000090da2420000441acf53264f10000000000240d0fd80000810a5660000445244785448900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007445c000000000080000000000440000004ea790000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e321c00000095d4f0000000c224c0000002218e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e87f00000800000000000038eed29211200000000002000004000008008b6c0000241f1b90df078000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000d00001214631400002847edd4a3cea00000006edbc0000900000810d2f60c224c7829f03343200000000000000000000000000000000000000000000000000000000000000000000012002c0000442a7ed0a88ba00000000000000000000000000000000000000000000000000000000440000900000922e64a00004410ab50c503100000000000000000000000000000000000000000000000000000000280000d0000124cadfc0000282bbdd174c6a000000000000000000000000000000000000000000000000000000f35c0000592d6cf052bbc0000448699f0555be0000000000000000000000000000000000000000050236000000000000000000000000a96bca4d8a42ceed04f99c0000000000001dca9132c200000000000014f67f0846350000000000240d10000000815de5a0000452dacf0da37d0000000e31f400000095d440000001952b4000000a510e00000006ed900000900000827f1bc3f38b494e8f15ff5600000007e0b40fc0f12d6c4085c7c0000448728f013a8a000000000024000090000083e9e340000444fb4d12f8da000000000000000000000000000000000000000001d11e000000000000000000000000000000000000000001d11c0000000000000000000000000000000000000000034fb5000000000000000000000000000000000000000007527d0000000000000000000000000000000000000000038c8e0000000000000000000000000000000000000000095d56000000000000000000000000000000000000000003088a0000000000000000000000000000000000000000022a27000000000000000000000000000000000000000001d11c000000000000000000000001185400000200015401d11c0000000000000000000000000000000000002186017e9d00000000000000000000000201ee6a4846c327bd87527c0000000000000000000000000000000004c0000001bb760000000000000000000000011e36600006c088cd820adc000000000000000000000001e2f8600004c164c583088a000000000000000000000001ef8a728f3cc5a16b832b9b000000000000000000000000000000000000000004fcb5000000000000000000000000000000000000202a832b9d00000000000001eb6800011000000000000002a8834fb50000000000002a7f18a88c3000000000000240b99159f50000000000000000000001100000000000000000003cde0000000000000001180001b000000000000088c592d6d600000000000132b7b800013000000000000019d980fdb10000000000002bbe1974c730000000000006886b855e57000000000000000000000000000000000000000006a489000000000000000000000003cb8b0a484803291006a488000000000000f3074b3a9e900000000000056b1c8c41110000001408b42cef000000836bb0a0000451a4ca8998c900000028bff400000085ee40000002f94b40000004d68900000017d1000000d8000080df3000c7900088cd878b880000000a11b467faa855a6d01700600004510c518c621100000029441c94e8b95ff4f14cd0e04ea4c6dc81983d6300000000000000000000000000000000000000000a300e000000000000000000000000000000100f000000085ef6000000000000000000000000000000000000000003865e00000028c01c00000085eef0000000e195c000000e16fd0000000000000000000001a00000000156800000038c8e00000000008c0000000000b00000000002c000001619ce00000000158c0000000000b00000000002c0000004063a0000000e321c000001619c700000010190c0000002105f000000000000000000000000000000000000000005f4320000000000000000000000012aaf00000800fda000b05c000000000000517eb0000200000000000004f4ff031e3200000017d0ec0001000000801f0c80c78ec232500510fc0000007984400000033a9fa0000002b5928000000dd23a000000cea8002811200000829e088a28f9016fcd0ddef200000008a4101422f055a5e09cc7600002c164cd11389a00000037490c16fd18ddefb12906644e28c254b582105f00000000000000000000000000000000000000000878be0000000000000000000000005489c0000e40f2b50878be000000000000fd2de8000390000000000000a54c877c1500000021e2dc076888878b7254bda0000454012499b2b50000000000000000000004a000000052aa8000000afe4e0000000000000000580000b423b7ca0096805e3721b7ee000000d3d2c400000000000000000000044164cd03088a0000002bf91c05e33a1b7e71290660c224c16db58555bf00000000000000000000000000000000000000000723be00000000000000000000000047f7928f3e5f7e6901ce0400000000000019c08974c79000000000000687170a78ed00000045d2d562fe415ff44031a325312b4812848a99e9000000000000000000132c2000000101928000000e941e0000003c142074a860ddf001111888576c0784df002dba00000020346400000000000000000439e64b4645041b360000003a5054ecee2002dc00000000fb5b400000000000, [
  ⟨0, 337, .cut 1 7⟩,
  ⟨1, 349, .hi⟩,
  ⟨1, 359, .cut 1 7⟩,
  ⟨1, 100, .cut 17 7⟩,
  ⟨3, 297, .hi⟩,
  ⟨3, 136, .cut 3 6⟩,
  ⟨3, 331, .cut 5 5⟩,
  ⟨3, 270, .cut 6 4⟩,
  ⟨0, 24, .quad 21024 13⟩,
  ⟨0, 32, .quad 22116 19⟩,
  ⟨0, 36, .quad 22017 17⟩,
  ⟨0, 58, .quad 22097 21⟩,
  ⟨1, 16, .quad 5409 21⟩,
  ⟨3, 502, .quad 4368 9⟩]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem cert78_ok : AllGood 0 78 cert78 := by decide +kernel
def cert79 : Bundle := ⟨23, 0x6877b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000227be0000440c0fd16039a00000000000000000000000065da6580e8ce84878687780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005800008000000000000172c72d0c720000000000000000000000000000000000000000000000000000000000172c3ad0c7b000000000000fa5478d0ef1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f9e400000000008000000000044000001725b900000000002000004000008016e1a00002449b4b168638000000000044000058000090227aa0000443884f2c89d100000000002449b478000080ac78e000044acba786877900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f9cc00000000008000000000044000001686390000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a730c00000007edb000000010cdc0000013966a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bf45000008000000000000125c72e4b720000000000200000400000804d0ac00002431fcb168638000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000d00001201b73c0000280c0fd428d6a00000006f76c0000900000800c196010cdce847f0d0ef20000000000000000000000000000000000000000000000000000000000000000000000667ac000044359870c6e9a00000000000000000000000000000000000000000000000000000000440000900000906346a0000444408f22555100000000000000000000000000000000000000000000000000000000280000d00001207dc3c000028172c72e246a0000000000000000000000000000000000000000000000000000037bcc00005807edb00a4b4000044fa53f06877a0000000000000000000000000000000000000000002f12000000000000000000000000200d50c40a40617706f7ec0000000000000245b2d0c800000000000021d96f0defd500000000002449b420000082385da0000456f7af07976d0000000a732400000007ee000000000eee40000014e7be00000006f7800000900000829b93c00eee517e3f0f2ed60000000a736414e75007ee004f99c00004506b3f029d1a000000000024000090000082a43940000442175d16438a0000000000000000000000000000000000000000017e6a000000000000000000000000000000000000000000dee8000000000000000000000000000000000000000001bdd10000000000000000000000000000000000000000003f690000000000000000000000000000000000000000029cba0000000000000000000000000000000000000000007ed2000000000000000000000000000000000000000000433e00000000000000000000000000000000000000001393230000000000000000000000000000000000000000017e6800000000000000000000000062ee00000201b29c00dee800000000000000000000000000000000000070b400dee9000000000000000000000000359ceb92dec0d455803f680000000000000000000000000000000004c0000001bdd20000000000000000000000000434600006c39965803f6800000000000000000000000024aae00004c38b9d80433e000000000000000000000000559c70a35cc912238d0bab000000000000000000000000000000000000000002fcd10000000000000000000000000000000000001e2a80dee900000000000000e2e8000110000000000003577881bdd1000000000000359838c6ea300000000000016d33807ed1000000000000000000000110000000000000000000deea0000000000000001180001b000000000000157dd807ed20000000000001f70b8000130000000000003b4c98003d5000000000000172c3ae2473000000000000b53a38684330000000000000000000000000000000000000000017e690000000000000000000000000b958b92e001663000dee80000000000003079ebaba2900000000000019ddc81bdd100000000bc640617200000887ae2a000045393f2803f6900000011ed240000001bde00000000a73640000000dee90000000bf3800000d800008057ce006f780278a5803f6800000018ef3490f12881a4d058d0e000044e1c818003d5000000539edd17e3b8f2ecf3f572e0a748c6f9599640430000000000000000000000000000000000000000047b3a0000000000000000000000000000000f0f00000001bdd2000000000000000000000000000000000000000000deea00000011ed0c0000001bddb000000037bcc00000003f690000000000000000000001a0000001abbe800000029cba00000000008c0000000000b00000000002c0000000be3a0000001abc0c0000000000b00000000002c0000000470e0000000a730c0000000be43000000011c1c0000000034f000000000000000000000000000000000000000002fcd200000000000000000000000097d3000008054c0000dee800000000000023db900002000000000000044b2501bdd20000000bf36c000100000080f7b2006f76c66cc0003f68000000183c50000003aba3a0000000cef2800000029cba000000eae900017900000089559e8bd085039965007ed20000003b895031ddf081a3e00937e00002c38ba500470e0000000a730c39969807edb108466011c1c5725d80034f00000000000000000000000000000000000000000938be0000000000000000000000004f65c0000e42fcd509d83e0000000000000d54e800039000000000000aa5a488f95500000024e2dc6dba089d8370a2cfa00004575c9c8a38550000000000000000000004a000000552d680000012d18e0000000000000000580000b0d6c1cbae528157e514b00e0000014016840000000000000000000004438ba500433e0000004b461c157e994b007108466010cdc4519d80034f000000000000000000000000000000000000000006affa000000000000000000000000006f90a35e58c6790077040000000000001747aae24790000000000009aec707757d00000038ded4748440f2ec450465a324674a5d14881e19000000000000000002ee2c2000000011bf80000014fb6e000000c5fe203826e007ee04522a851ccc01a22d06075e000000799c640000000000000000000eee47fb1503f0f600000053ed948db8206075400000027e0f400000000000, [
  ⟨0, 116, .low⟩,
  ⟨0, 279, .cut 1 7⟩,
  ⟨1, 708, .hi⟩,
  ⟨1, 457, .cut 1 7⟩,
  ⟨1, 152, .cut 17 7⟩,
  ⟨3, 187, .hi⟩,
  ⟨3, 172, .cut 3 6⟩,
  ⟨3, 173, .cut 5 5⟩,
  ⟨3, 196, .cut 6 4⟩,
  ⟨0, 190, .quad 21840 10⟩,
  ⟨0, 65, .quad 21844 13⟩,
  ⟨1, 20, .quad 8481 21⟩,
  ⟨3, 13, .quad 8720 15⟩,
  ⟨3, 24, .quad 4372 14⟩]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem cert79_ok : AllGood 79 79 cert79 := by decide +kernel
def cert80 : Bundle := ⟨25, 0x1b27db000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d89780000440c8bd45c1fda00000000000000000000000000652699707f8cf3017e1b27d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000160000080000000000000163f7cbca892000000000000000000000000000000000000000000000000000000000000000163f6ebca89b000000000000104d3be364fb100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019cfe4000000000008000000000004400000060eb09000000000002000001000000801640e80000244fc5cc5e5448000000000004400001600000901d89280000443eccdcba742100000000000244fc5be0000080c83c38000044b0921e1b27d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019cfcc00000000000800000000000440000005e544900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e5e0c000000028cdb000000003b81c00000051778a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce814000008000000000000013697cc1d612000000000002000001000000805c07b0000024379fcc5e5448000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280000340000120152c700000280c8bd51693fa00000001ee96c00002400000800d115803b81cf3015c364fb200000000000000000000000000000000000000000000000000000000000000000000000000007fbcb00000443634bc329dda00000000000000000000000000000000000000000000000000000000000004400002400000907ffa2800004449721c8e5b610000000000000000000000000000000000000000000000000000000000000280000340000120aa8870000028163f7cbe627a0000000000000000000000000000000000000000000000000000000000f74cc000016028cdb000047000004504d39c1b27da00000000000000000000000000000000000000000000002c560000000000000000000000000008d0d463222405555c1deaec000000000000000efc4bca8a000000000000023481dc3bd5d500000000000244fc5a80000082816f6800004576ae9c2081ad00000002e5e24000000028ce00000000067ba400000059c0be00000001ee9800000240000082e4daf0067ba523ef9c41035600000002e5e64172f54028ce004aa77000004512f69c0b971a0000000000024000024000008287ddd00000442397f45d06da000000000000000000000000000000000000000000000673ea0000000000000000000000000000000000000000000003dd280000000000000000000000000000000000000000000007ba5100000000000000000000000000000000000000000000014669000000000000000000000000000000000000000000000b977a00000000000000000000000000000000000000000000028cd20000000000000000000000000000000000000000000000ee0e00000000000000000000000000000000000000000000517083000000000000000000000000000000000000000000000673e8000000000000000000000000007e39800000201d7c7003dd280000000000000000000000000000000000000005a15003dd290000000000000000000000000020d3bb07586c0c25b60146680000000000000000000000000000000000004c00000007ba520000000000000000000000000015101800006c3d71d601466800000000000000000000000000147b3800004c3c987600ee0e000000000000000000000000005d7b1c5a500c9673ae3648ab000000000000000000000000000000000000000000000ce7d1000000000000000000000000000000000000000086aa03dd2900000000000000060ba00001100000000000003a1fa207ba5100000000000003634ae329de30000000000000177eee028cd10000000000000000000000011000000000000000000003dd2a000000000000000004600001b000000000000019cd36028cd200000000000002aa20e00001300000000000003c97660058610000000000000163f6ebe62830000000000000ba182e1b20d3000000000000000000000000000000000000000000000673e9000000000000000000000000002d84c307588017cfe003dd280000000000000289f3af4740900000000000001cf43207ba51000000000b1340555480000088ba8a280000453bd24a01466900000004d6f2400000007ba6000000002e5e6400000003dd290000000339f80000036000008071cc801ee9802b9f9601466800000006bc5749cc38a22b59d049f638000044de8fe600586100000016702dd23ef8e41034f4208eb82e5c8c773c865cffd300000000000000000000000000000000000000000000135bba00000000000000000000000000000000010cf000000007ba520000000000000000000000000000000000000000000003dd2a00000004d6f0c00000007ba5b00000000f74cc000000014669000000000000000000000001a0000000743f680000000b977a000000000008c00000000000b000000000002c00000003d33a0000000743f8c00000000000b000000000002c0000000095ae00000002e5e0c00000003d343000000002569c00000000070f000000000000000000000000000000000000000000000ce7d200000000000000000000000000b33fc00000805aee4003dd28000000000000026b7e400002000000000000004d9f9407ba520000000339f6c00004000000811c07801ee96c6f65000146680000000513dd0000000f4741a000000039e8a80000000b977a0000003d1d0800058880000089a0a9a3027a903d71d4028cd20000000ff9e5035e29c22b58e000b15800002c3c98940095ae00000002e5e0c3d71e6028cdb11dae1802569c5c8db600070f0000000000000000000000000000000000000000000027d94e000000000000000000000000005873f00000e43670d42a700e000000000000013eefa0000390000000000000b428d22692e500000009f651c7d72c22a70070abb4e80000457fe8122bc065000000000000000000000004a00000016851e80000005102ee000000000000000001600000b0dd3d72ffd06819cd5458c72e00000053a228400000000000000000000000443c989400ee0e0000001440b9c19cd6658c72711dae1803b81c4abb7600070f000000000000000000000000000000000000000000001aed7a000000000000000000000000000686645a5025a25ea402d124000000000000017e0eabe628900000000000009d74fc20ca1d0000000fb4cd47e6f3041034451e6de8d5b074b218d2214f490000000000000000000c235d2000000002567800000059eaee0000003373560403478028ce0453022161db401d54f41a684e0000001f0d3a40000000000000000000067ba48a91b40f9ed6000000167ab949680c81a68440000000a81c34000000000000, [
  ⟨0, 482, .low⟩,
  ⟨0, 1168, .cut 1 7⟩,
  ⟨1, 2975, .hi⟩,
  ⟨1, 1881, .cut 1 7⟩,
  ⟨1, 668, .cut 17 7⟩,
  ⟨3, 743, .hi⟩,
  ⟨3, 647, .cut 3 6⟩,
  ⟨3, 676, .cut 5 5⟩,
  ⟨3, 760, .cut 6 4⟩,
  ⟨0, 821, .quad 21840 10⟩,
  ⟨0, 260, .quad 21844 13⟩,
  ⟨1, 79, .quad 8481 21⟩,
  ⟨3, 79, .quad 8720 15⟩,
  ⟨3, 71, .quad 4372 14⟩]⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem cert80_ok : AllGood 80 80 cert80 := by decide +kernel

theorem sparse (G : SimpleGraph V) [DecidableRel G.Adj] (hf : G.CliqueFree 3) (he : G.edgeFinset.card ≤ 80) :
    ∃ f : V → Bool, (∑ i, ∑ j, if G.Adj i j ∧ f i = f j then 1 else 0) ≤ (50:ℕ) := by
  by_contra! ht
  have hn : noCut G := by
    intro f
    obtain ⟨k,hk⟩ := even_bad G f
    have hi := ht f
    have hv : mass (W G f) univ =
        ((∑ i, ∑ j, if G.Adj i j ∧ f i = f j then 1 else 0 : ℕ) : ℤ) := by
      push_cast
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        by_cases ha : G.Adj i j <;> cases h1 : f i <;> cases h2 : f j <;> simp [W, hit, mark, ha, h1, h2]
    rw [hv, hk]
    rw [hk] at hi
    omega
  by_cases h : G.edgeFinset.card ≤ 78
  · exact exclude G hf hn 0 78 (by omega) h cert78 cert78_ok
  by_cases h' : G.edgeFinset.card ≤ 79
  · exact exclude G hf hn 79 79 (by omega) h' cert79 cert79_ok
  exact exclude G hf hn 80 80 (by omega) he cert80 cert80_ok
end Cut25

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R2_H2_R2_H1_R1.H1 := by
  intro G hf _ _ _ he _ _
  exact Cut25.sparse G hf he
