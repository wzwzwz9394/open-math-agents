import OMAStatements.S_oeis_a299911
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A299911.

Method: an explicit distance certificate. Every vertex outside the origin cell lies on one of the
rays through the vertices of the growth polygon or in one of the cones between them (split into a
finite corner, two boundary strips and an interior), and is written as base + k T + j U with a base
from a finite list. The certificate gives the distance of each code as v + lT k + lU j, with step
costs lT, lU read off the growth polygon in each region. A Boolean
checker, evaluated by the kernel, verifies that every neighbour of a coded vertex has a code of
value at most one more, that every coded vertex other than the base vertex has a neighbour of value
exactly one less, and that codes are injective. So the ball of radius n is the image of the codes
of value at most n, and the coordination sequence is a sum of explicit quasi-linear counts, which
satisfies both conjectures. The certificate data was produced by a script.
-/

namespace GalCert

/-- A target code given by affine forms in two free variables `k1 j1`. -/
structure Tgt where
  r : ℕ
  b : ℕ
  ka : ℕ
  kb : ℕ
  kc : ℕ
  ja : ℕ
  jb : ℕ
  jc : ℕ
  e : ℕ

def Tgt.dflt : Tgt := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- A rule: `s b e` is a target in the same region at base `b` (offsets derived by the checker),
`f t` an explicit target. -/
inductive Rule where
  | s (b e : ℕ)
  | f (t : Tgt)

structure Base (m : ℕ) where
  x : ℤ
  y : ℤ
  i : Fin m
  v : ℕ
  out : List (List Rule)
  pred : List Rule

structure Region (m : ℕ) where
  kind : ℕ
  Tx : ℤ
  Ty : ℤ
  Ux : ℤ
  Uy : ℤ
  tests : List (ℤ × ℤ × ℤ)
  px : ℤ
  py : ℤ
  pc : ℤ
  pM : ℤ
  qx : ℤ
  qy : ℤ
  qc : ℤ
  qM : ℤ
  lT : ℕ
  lU : ℕ
  al : ℕ
  be : ℕ
  bases : List (Base m)

structure Cfg (m : ℕ) where
  adj : Fin m → List (ℤ × ℤ × Fin m)
  x0 : ℤ × ℤ × Fin m
  L : ℕ
  regs : List (Region m)
  certs : List (List (List (Bool × ℕ × ℕ)))
  r0 : ℕ
  b0 : ℕ

variable {m : ℕ} [NeZero m]

def Base.dflt : Base m := ⟨0, 0, 0, 0, [], []⟩
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, []⟩
def edflt : ℤ × ℤ × Fin m := (0, 0, 0)

def nbrs (adj : Fin m → List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m) : Finset (ℤ × ℤ × Fin m) :=
  ((adj v.2.2).map (fun d => (v.1 + d.1, v.2.1 + d.2.1, d.2.2))).toFinset

def ball (adj : Fin m → List (ℤ × ℤ × Fin m)) (x0 : ℤ × ℤ × Fin m) : ℕ → Finset (ℤ × ℤ × Fin m)
  | 0 => {x0}
  | n + 1 => ball adj x0 n ∪ (ball adj x0 n).biUnion (nbrs adj)

def sh (p d : ℤ × ℤ × Fin m) : ℤ × ℤ × Fin m := (p.1 + d.1, p.2.1 + d.2.1, d.2.2)

namespace Cfg
variable (C : Cfg m)

def reg (r : ℕ) : Region m := C.regs.getD r Region.dflt
def bas (r b : ℕ) : Base m := (C.reg r).bases.getD b Base.dflt

def dec (r b k j : ℕ) : ℤ × ℤ × Fin m :=
  ((C.bas r b).x + (k : ℤ) * (C.reg r).Tx + (j : ℤ) * (C.reg r).Ux,
   (C.bas r b).y + (k : ℤ) * (C.reg r).Ty + (j : ℤ) * (C.reg r).Uy, (C.bas r b).i)

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + (C.reg r).lT * k + (C.reg r).lU * j

def Valid (r b k j : ℕ) : Prop :=
  r < C.regs.length ∧ b < (C.reg r).bases.length ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
    (2 ≤ (C.reg r).kind ∨ j = 0)

def ncases (kind : ℕ) : ℕ := if kind = 0 then 1 else if kind = 1 then 2 else 4

/-- Closure/Lipschitz rule check for source base `B` in region `R`, edge `d`, case `(kk, jj)`. -/
def okOut (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux = B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy = B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (B'.i = d.2.2) &&
  decide (R'.lT * t.ka + R'.lU * t.ja ≤ R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb ≤ R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc ≤ B.v + R.lT * kk + R.lU * jj + 1)

/-- Descending rule check: the target code is a neighbour one step closer. -/
def okPred (R : Region m) (B : Base m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  let d := (C.adj B'.i).getD t.e edflt
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  decide (t.e < (C.adj B'.i).length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux + d.1 = B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy + d.2.1 = B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (d.2.2 = B.i) &&
  decide (R'.lT * t.ka + R'.lU * t.ja = R.lT * kk) && decide (R'.lT * t.kb + R'.lU * t.jb = R.lU * jj) &&
  decide (B'.v + R'.lT * t.kc + R'.lU * t.jc + 1 = B.v + R.lT * kk + R.lU * jj)

def tst (f : ℤ × ℤ × ℤ) (x y : ℤ) : Prop := f.2.2 ≤ f.1 * x + f.2.1 * y

/-- Zone membership of a base, and invariance of the zone under the region's translations. -/
def okZone (R : Region m) (B : Base m) : Bool :=
  R.tests.all (fun f => decide (f.2.2 ≤ f.1 * B.x + f.2.1 * B.y) &&
    (decide (R.kind = 0) || decide (0 ≤ f.1 * R.Tx + f.2.1 * R.Ty)) &&
    (decide (R.kind ≤ 1) || decide (0 ≤ f.1 * R.Ux + f.2.1 * R.Uy)))

def okCoord (R : Region m) (B : Base m) : Bool :=
  (decide (R.kind = 0) ||
    (decide (R.pc ≤ R.px * B.x + R.py * B.y) && decide (R.px * B.x + R.py * B.y < R.pc + R.pM))) &&
  (decide (R.kind ≤ 1) ||
    (decide (R.qc ≤ R.qx * B.x + R.qy * B.y) && decide (R.qx * B.x + R.qy * B.y < R.qc + R.qM)))

def okRegCoord (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.pM) && decide (R.px * R.Tx + R.py * R.Ty = R.pM))) &&
  (decide (R.kind ≤ 1) || (decide (R.px * R.Ux + R.py * R.Uy = 0) && decide (0 < R.qM) &&
    decide (R.qx * R.Ux + R.qy * R.Uy = R.qM) && decide (R.qx * R.Tx + R.qy * R.Ty = 0)))

/-- Step costs: a `T` step costs `lT`, a `U` step costs `lU`; `al` `T` steps and `be` `U` steps both cost
`al * lT`, which divides the global period `L`. -/
def okCost (L : ℕ) (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.lT) && decide (L % R.lT = 0))) &&
  (decide (R.kind ≤ 1) || (decide (0 < R.lU) && decide (0 < R.al) && decide (0 < R.be) &&
    decide (R.al * R.lT = R.be * R.lU) && decide (L % (R.al * R.lT) = 0)))

/-- Strict lexicographic order on base coordinates `(x, y, i)`. -/
def blt (a b : Base m) : Bool :=
  decide (a.x < b.x) || (decide (a.x = b.x) && (decide (a.y < b.y) ||
    (decide (a.y = b.y) && decide (a.i.val < b.i.val))))

/-- The bases of a region are listed in strictly increasing order, hence are distinct. -/
def sortedB : List (Base m) → Bool
  | a :: b :: l => blt a b && sortedB (b :: l)
  | _ => true

/-- Offsets `(kc, jc)` with `kc T + jc U = (dx, dy)` in region `R`, read off by the coordinate functionals. -/
def offs (R : Region m) (dx dy : ℤ) : ℕ × ℕ :=
  (if R.kind = 0 then 0 else ((R.px * dx + R.py * dy) / R.pM).toNat,
   if R.kind ≤ 1 then 0 else ((R.qx * dx + R.qy * dy) / R.qM).toNat)

def expOut (r : ℕ) (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let o := offs R (B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x)
      (B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def expPred (r : ℕ) (R : Region m) (B : Base m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let d := (C.adj B'.i).getD e edflt
    let o := offs R (B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x - d.1)
      (B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y - d.2.1)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def okBase (r b : ℕ) : Bool :=
  let R := C.reg r
  let B := C.bas r b
  okZone R B && okCoord R B && decide (R.kind ≤ 2) &&
  (!decide (B.v = 0) || decide (C.dec r b 0 0 = C.x0)) &&
  (List.range (C.adj B.i).length).all (fun e => (List.range (ncases R.kind)).all (fun c =>
    C.okOut R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c)
      (expOut r R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c) ((B.out.getD e []).getD c (.f Tgt.dflt))))) &&
  (List.range (ncases R.kind)).all (fun c =>
    (decide (kkOf c = 0 ∧ jjOf c = 0 ∧ B.v = 0)) ||
      C.okPred R B (kkOf c) (jjOf c) (C.expPred r R B (kkOf c) (jjOf c) (B.pred.getD c (.f Tgt.dflt))))

def testOf (r : ℕ) (s : Bool) (r2 idx : ℕ) : ℤ × ℤ × ℤ :=
  (C.reg (if s then r2 else r)).tests.getD idx (0, 0, 0)

def okCert (r1 r2 : ℕ) (l : List (Bool × ℕ × ℕ)) : Bool :=
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).1)).sum = 0) &&
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.1)).sum = 0) &&
  decide (0 < (l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.2)).sum)

def hasCert (r1 r2 : ℕ) : Bool :=
  C.okCert r1 r2 ((C.certs.getD r1 []).getD r2 [])

def check : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0) &&
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) && okCost C.L (C.reg r) && sortedB (C.reg r).bases &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)) &&
  (List.range C.regs.length).all (fun r1 => (List.range C.regs.length).all (fun r2 =>
    decide (r1 ≤ r2) || C.hasCert r1 r2))

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

theorem all_range {p : ℕ → Bool} {n : ℕ} (h : (List.range n).all p = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem kk_ci (k j : ℕ) : kkOf (ci k j) = if k = 0 then 0 else 1 := by
  unfold kkOf ci; split_ifs <;> simp_all

theorem jj_ci (k j : ℕ) : jjOf (ci k j) = if j = 0 then 0 else 1 := by
  unfold jjOf ci; split_ifs <;> simp_all

theorem ci_lt {K k j : ℕ} (hK : K ≤ 2) (h1 : 1 ≤ K ∨ k = 0) (h2 : 2 ≤ K ∨ j = 0) :
    ci k j < ncases K := by
  unfold ci ncases; split_ifs <;> omega

theorem kk_eq (k : ℕ) : ((k : ℤ)) = ((if k = 0 then 0 else 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) +
    ((if k = 0 then 0 else 1 : ℕ) : ℤ) := by
  split_ifs with h
  · simp [h]
  · have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h
    push_cast [Nat.cast_sub this]; ring

theorem kk_eqN (k : ℕ) : k = (if k = 0 then 0 else 1) * (k - 1) + (if k = 0 then 0 else 1) := by
  split_ifs with h <;> omega

theorem aff_le {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja ≤ a * kk)
    (h2 : a' * kb + b' * jb ≤ b * jj) (h3 : vB' + a' * kc + b' * jc ≤ vB + a * kk + b * jj + 1) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) ≤
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) =
      (vB' + a' * kc + b' * jc) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) + 1 =
      (vB + a * kk + b * jj + 1) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' a b a' b' ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : a' * ka + b' * ja = a * kk)
    (h2 : a' * kb + b' * jb = b * jj) (h3 : vB' + a' * kc + b' * jc + 1 = vB + a * kk + b * jj) :
    vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) := by
  have e1 : vB' + a' * (ka * K1 + kb * J1 + kc) + b' * (ja * K1 + jb * J1 + jc) + 1 =
      (vB' + a' * kc + b' * jc + 1) + K1 * (a' * ka + b' * ja) + J1 * (a' * kb + b' * jb) := by ring
  have e2 : vB + a * (kk * K1 + kk) + b * (jj * J1 + jj) =
      (vB + a * kk + b * jj) + K1 * (a * kk) + J1 * (b * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  cost : ∀ r < C.regs.length, okCost C.L (C.reg r) = true
  sorted : ∀ r < C.regs.length, sortedB (C.reg r).bases = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, ¬ r1 ≤ r2 → C.hasCert r1 r2 = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.1.2
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1.2
  · intro r hr b hb
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact all_range this.2 hb
  · intro r1 h1' r2 h2' hne
    have := all_range (all_range h7 h1') h2'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left hne

section
variable {C}

theorem okBase_parts {r b : ℕ} (h : C.okBase r b = true) :
    okZone (C.reg r) (C.bas r b) = true ∧ okCoord (C.reg r) (C.bas r b) = true ∧ (C.reg r).kind ≤ 2 ∧
    ((C.bas r b).v = 0 → C.dec r b 0 0 = C.x0) ∧
    (∀ e < (C.adj (C.bas r b).i).length, ∀ c < ncases (C.reg r).kind,
      C.okOut (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
        (expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
          (((C.bas r b).out.getD e []).getD c (.f Tgt.dflt))) = true) ∧
    (∀ c < ncases (C.reg r).kind, (kkOf c = 0 ∧ jjOf c = 0 ∧ (C.bas r b).v = 0) ∨
      C.okPred (C.reg r) (C.bas r b) (kkOf c) (jjOf c)
        (C.expPred r (C.reg r) (C.bas r b) (kkOf c) (jjOf c) ((C.bas r b).pred.getD c (.f Tgt.dflt))) = true) ∧
    True := by
  unfold okBase at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩ := h
  refine ⟨hz, hco, hk, ?_, ?_, ?_, ?_⟩
  · intro hv; rcases h0 with h0 | h0
    · exact absurd hv h0
    · exact h0
  · intro e he c hc
    exact all_range (all_range ho he) hc
  · intro c hc
    have := all_range hp hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this
  · trivial

theorem blt_trans {a b c : Base m} (h1 : blt a b = true) (h2 : blt b c = true) : blt a c = true := by
  unfold blt at *
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

theorem blt_ne {a b : Base m} (h : blt a b = true) (hx : a.x = b.x) (hy : a.y = b.y) (hi : a.i = b.i) :
    False := by
  have hv : a.i.val = b.i.val := by rw [hi]
  unfold blt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem sortedB_pairwise : ∀ l : List (Base m), sortedB l = true → l.Pairwise (fun a b => blt a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    have h' : blt a b = true ∧ sortedB (b :: l) = true := by simpa [sortedB] using h
    have ih := sortedB_pairwise (b :: l) h'.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h'.1
    · exact blt_trans h'.1 (List.rel_of_pairwise_cons ih hc)

theorem out_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) {e : ℕ}
    (he : e < (C.adj (C.bas r b).i).length) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧
      C.dec r' b' k' j' = sh (C.dec r b k j) ((C.adj (C.bas r b).i).getD e edflt) ∧
      C.val r' b' k' j' ≤ C.val r b k j + 1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, ho, -, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := ho e he (ci k j) hci
  set t := expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf (ci k j))
    (jjOf (ci k j)) (((C.bas r b).out.getD e []).getD (ci k j) (.f Tgt.dflt))
  set d := (C.adj (C.bas r b).i).getD e edflt
  rw [kk_ci, jj_ci] at h
  unfold okOut at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eq k
    have ej := kk_eq j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold dec sh
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
    · exact hi
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_le (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this

theorem pred_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (hpos : 0 < C.val r b k j) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧ C.val r' b' k' j' + 1 = C.val r b k j ∧
      C.dec r b k j ∈ nbrs C.adj (C.dec r' b' k' j') := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, -, hp, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := hp (ci k j) hci
  set t := C.expPred r (C.reg r) (C.bas r b) (kkOf (ci k j)) (jjOf (ci k j))
    ((C.bas r b).pred.getD (ci k j) (.f Tgt.dflt))
  rw [kk_ci, jj_ci] at h
  rcases h with ⟨h1, h2, h3⟩ | h
  · exfalso
    unfold val at hpos
    split_ifs at h1 h2 with hk0 hj0 <;> simp_all
  unfold okPred at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, he⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_eq (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this
  · unfold nbrs
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(C.adj (C.bas t.r t.b).i).getD t.e edflt, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
    · have ek := kk_eq k
      have ej := kk_eq j
      set kk := (if k = 0 then 0 else 1 : ℕ)
      set jj := (if j = 0 then 0 else 1 : ℕ)
      unfold dec
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
      · exact hi

end
end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem zone_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) :
    ∀ f ∈ (C.reg r).tests, f.2.2 ≤ f.1 * (C.dec r b k j).1 + f.2.1 * (C.dec r b k j).2.1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨hz, -, -, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  intro f hf
  unfold okZone at hz
  rw [List.all_eq_true] at hz
  have h := hz f hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have t1 : 0 ≤ (k : ℤ) * (f.1 * (C.reg r).Tx + f.2.1 * (C.reg r).Ty) := by
    rcases h1 with h1 | h1
    · rcases hk1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h1
  have t2 : 0 ≤ (j : ℤ) * (f.1 * (C.reg r).Ux + f.2.1 * (C.reg r).Uy) := by
    rcases h2 with h2 | h2
    · rcases hj1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h2
  unfold dec
  linarith

theorem cert_sum (x y : ℤ) (l : List (Bool × ℕ × ℕ)) (tf : Bool → ℕ → ℤ × ℤ × ℤ)
    (h : ∀ t ∈ l, (tf t.1 t.2.1).2.2 ≤ (tf t.1 t.2.1).1 * x + (tf t.1 t.2.1).2.1 * y) :
    (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.2)).sum ≤
      x * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).1)).sum +
      y * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have : (a.2.2 : ℤ) * (tf a.1 a.2.1).2.2 ≤ (a.2.2 : ℤ) * ((tf a.1 a.2.1).1 * x + (tf a.1 a.2.1).2.1 * y) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    nlinarith [this, hl]

theorem getD_test {l : List (ℤ × ℤ × ℤ)} {x y : ℤ}
    (h : ∀ f ∈ l, f.2.2 ≤ f.1 * x + f.2.1 * y) (i : ℕ) :
    (l.getD i (0, 0, 0)).2.2 ≤ (l.getD i (0, 0, 0)).1 * x + (l.getD i (0, 0, 0)).2.1 * y := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; simp

theorem zones_lt (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : ¬ r1 ≤ r2) (x y : ℤ)
    (z1 : ∀ f ∈ (C.reg r1).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  have F := facts C hc
  have hh := F.cert r1 h1 r2 h2 hne
  unfold hasCert okCert at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨s1, s2⟩, s3⟩ := hh
  set c2 := (C.certs.getD r1 []).getD r2 []
  have := cert_sum x y c2 (fun s i => C.testOf r1 s r2 i) (by
    intro t _
    unfold testOf
    split_ifs
    · exact getD_test z2 _
    · exact getD_test z1 _)
  beta_reduce at this
  rw [s1, s2] at this
  linarith

theorem no_two_zones (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : r1 ≠ r2) (x y : ℤ)
    (z1 : ∀ f ∈ (C.reg r1).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact zones_lt (C := C) hc h2 h1 (not_le.mpr h) x y z2 z1
  · exact zones_lt (C := C) hc h1 h2 (not_le.mpr h) x y z1 z2

theorem coord_unique {a a' c M : ℤ} {k k' : ℕ} (hM : 0 < M) (ha : c ≤ a) (ha' : a < c + M)
    (hb : c ≤ a') (hb' : a' < c + M) (h : a + k * M = a' + k' * M) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hl
    nlinarith
  · have : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hl
    nlinarith

theorem distinct_idx (hc : C.check = true) {r b b2 : ℕ} (hr : r < C.regs.length)
    (hb : b < (C.reg r).bases.length) (hb2 : b2 < (C.reg r).bases.length)
    (hx : (C.bas r b2).x = (C.bas r b).x) (hy : (C.bas r b2).y = (C.bas r b).y)
    (hi : (C.bas r b2).i = (C.bas r b).i) : b2 = b := by
  have hp := sortedB_pairwise _ ((facts C hc).sorted r hr)
  rw [List.pairwise_iff_getElem] at hp
  unfold bas at hx hy hi
  rw [List.getD_eq_getElem _ _ hb, List.getD_eq_getElem _ _ hb2] at hx hy hi
  rcases Nat.lt_trichotomy b2 b with h | h | h
  · exact (blt_ne (hp b2 b hb2 hb h) hx hy hi).elim
  · exact h
  · exact (blt_ne (hp b b2 hb hb2 h) hx.symm hy.symm hi.symm).elim

theorem dec_inj (hc : C.check = true) {r b k j r' b' k' j' : ℕ} (hv : C.Valid r b k j)
    (hv' : C.Valid r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hr, hb, hk1, hj1⟩ := hv
    obtain ⟨-, hb', hk1', hj1'⟩ := hv'
    obtain ⟨-, hco, hK, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
    obtain ⟨-, hco', -, -, -, -, -⟩ := okBase_parts (F.base r hr b' hb')
    have hrc := F.reg r hr
    unfold okRegCoord at hrc
    unfold okCoord at hco hco'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrc hco hco'
    unfold dec at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy, hi⟩ := h
    have hkk : k = k' := by
      rcases hrc.1 with h0 | ⟨hM, hT⟩
      · rcases hk1 with h | h
        · omega
        · rcases hk1' with h' | h'
          · omega
          · omega
      · rcases hco.1 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.1 with h0 | ⟨q1, q2⟩
        · omega
        have hU : (j : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) =
            (j' : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) := by
          rcases hrc.2 with h2 | ⟨⟨⟨hU0, -⟩, -⟩, -⟩
          · rcases hj1 with h | h
            · omega
            rcases hj1' with h' | h'
            · omega
            simp [h, h']
          · rw [hU0]; simp
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hT]
        have := congrArg (fun z => (C.reg r).px * z) hx
        have h2 := congrArg (fun z => (C.reg r).py * z) hy
        linear_combination this + h2 - hU
    subst hkk
    have hjj : j = j' := by
      rcases hrc.2 with h0 | ⟨⟨⟨hU0, hM⟩, hQ⟩, hT0⟩
      · rcases hj1 with h | h
        · omega
        · rcases hj1' with h' | h'
          · omega
          · omega
      · rcases hco.2 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.2 with h0 | ⟨q1, q2⟩
        · omega
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hQ]
        have := congrArg (fun z => (C.reg r).qx * z) hx
        have h2 := congrArg (fun z => (C.reg r).qy * z) hy
        linear_combination this + h2 - (k : ℤ) * hT0 + (k : ℤ) * hT0
    subst hjj
    refine ⟨?_, rfl, rfl⟩
    exact (distinct_idx hc hr hb hb' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc hv
    have z2 := zone_sound hc hv'
    rw [← h] at z2
    exact no_two_zones hc hv.1 hv'.1 hr _ _ z1 z2

theorem cost_parts {L : ℕ} {R : Region m} (h : okCost L R = true) :
    (R.kind = 0 ∨ (0 < R.lT ∧ L % R.lT = 0)) ∧
    (R.kind ≤ 1 ∨ (0 < R.lU ∧ 0 < R.al ∧ 0 < R.be ∧ R.al * R.lT = R.be * R.lU ∧
      L % (R.al * R.lT) = 0)) := by
  unfold okCost at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  tauto

theorem cost_of (hc : C.check = true) (r : ℕ) : okCost C.L (C.reg r) = true := by
  rcases Nat.lt_or_ge r C.regs.length with h | h
  · exact (facts C hc).cost r h
  · have e : C.reg r = Region.dflt := by unfold reg; exact List.getD_eq_default _ _ h
    rw [e]
    simp [okCost, Region.dflt]

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hk : k = 0 := by
    rcases hk1 with h | h
    · rcases c1 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lT * k = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  have hj : j = 0 := by
    rcases hj1 with h | h
    · rcases c2 with h' | ⟨h', -⟩
      · omega
      · have e : (C.reg r).lU * j = 0 := by omega
        rcases Nat.mul_eq_zero.mp e with h'' | h''
        · omega
        · exact h''
    · exact h
  subst hk hj
  exact hz hv0

theorem mem_nbrs {adj : Fin m → List (ℤ × ℤ × Fin m)} {x y : ℤ × ℤ × Fin m} :
    y ∈ nbrs adj x ↔ ∃ e < (adj x.2.2).length, y = sh x ((adj x.2.2).getD e edflt) := by
  unfold nbrs sh
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hd
    exact ⟨e, he, by rw [List.getD_eq_getElem _ _ he]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he, rfl⟩

theorem ball_iff (hc : C.check = true) (n : ℕ) (x : ℤ × ℤ × Fin m) :
    x ∈ ball C.adj C.x0 n ↔ ∃ r b k j, C.Valid r b k j ∧ C.val r b k j ≤ n ∧ C.dec r b k j = x := by
  have F := facts C hc
  induction n generalizing x with
  | zero =>
    simp only [ball, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      refine ⟨C.r0, C.b0, 0, 0, ⟨F.r0, F.b0, Or.inr rfl, Or.inr rfl⟩, ?_, F.d0⟩
      unfold val; rw [F.v0]; simp
    · rintro ⟨r, b, k, j, hv, h0, rfl⟩
      exact val_zero hc hv h0
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨z, hz, hxz⟩)
      · obtain ⟨r, b, k, j, hv, hle, hd⟩ := (ih x).mp h
        exact ⟨r, b, k, j, hv, by omega, hd⟩
      · obtain ⟨r, b, k, j, hv, hle, rfl⟩ := (ih z).mp hz
        obtain ⟨e, he, rfl⟩ := mem_nbrs.mp hxz
        have he' : e < (C.adj (C.bas r b).i).length := he
        obtain ⟨r', b', k', j', hv', hd', hval⟩ := out_sound hc hv he'
        exact ⟨r', b', k', j', hv', by omega, hd'⟩
    · rintro ⟨r, b, k, j, hv, hle, rfl⟩
      rcases Nat.lt_or_ge n (C.val r b k j) with hlt | hge
      · right
        obtain ⟨r', b', k', j', hv', hval, hmem⟩ := pred_sound hc hv (by omega)
        exact ⟨C.dec r' b' k' j', (ih _).mpr ⟨r', b', k', j', hv', by omega, rfl⟩, hmem⟩
      · left
        exact (ih _).mpr ⟨r, b, k, j, hv, hge, rfl⟩

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m]

/-- The number of `(k, j)` with `w + M * (k + j) = n`. -/
def gcnt (M w n : ℕ) : ℕ := if w ≤ n ∧ M ∣ (n - w) then (n - w) / M + 1 else 0

/-- The number of codes of value `n` with base `B` in region `R`. -/
def pcB (R : Region m) (B : Base m) (n : ℕ) : ℕ :=
  if R.kind = 0 then (if B.v = n then 1 else 0)
  else if R.kind = 1 then
    (if B.v ≤ n ∧ R.lT ∣ (n - B.v) then 1 else 0)
  else ((List.range R.al).map (fun ρ => ((List.range R.be).map (fun σ =>
    gcnt (R.al * R.lT) (B.v + R.lT * ρ + R.lU * σ) n)).sum)).sum

def pcard (C : Cfg m) (r b n : ℕ) : ℕ := pcB (C.reg r) (C.bas r b) n

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

/-- The same count, by a single pass over the data. -/
def Af (C : Cfg m) (n : ℕ) : ℕ :=
  (C.regs.map (fun R => (R.bases.map (fun B => pcB R B n)).sum)).sum

/-- The size of the contribution of a base depends only on the shape, the two
periods, the two residue bounds and the distance of the base. -/
abbrev Shape := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def shape (R : Region m) (B : Base m) : Shape :=
  (R.kind, R.lT, R.lU, R.al, R.be, B.v)

def contribution (n : ℕ) (s : Shape) : ℕ :=
  let (k, t, u, a, b, v) := s
  if k = 0 then (if v = n then 1 else 0)
  else if k = 1 then (if v ≤ n ∧ t ∣ (n - v) then 1 else 0)
  else ((List.range a).map fun i => ((List.range b).map fun j =>
    gcnt (a * t) (v + t * i + u * j) n).sum).sum

def bump (s : Shape) : List (Shape × ℕ) → List (Shape × ℕ)
  | [] => [(s, 1)]
  | (t, w) :: l => if s = t then (t, w + 1) :: l else (t, w) :: bump s l

def weighted (n : ℕ) (l : List (Shape × ℕ)) : ℕ :=
  (l.map fun p => p.2 * contribution n p.1).sum

lemma weighted_bump (n : ℕ) (s : Shape) (l : List (Shape × ℕ)) :
    weighted n (bump s l) = contribution n s + weighted n l := by
  unfold weighted
  induction l with
  | nil => simp [bump]
  | cons p l ih =>
    obtain ⟨t, w⟩ := p
    by_cases h : s = t
    · subst s
      simp [bump, Nat.add_mul, Nat.add_assoc, Nat.add_comm]
    · simp [bump, h, ih, Nat.add_left_comm]

def frequencies (C : Cfg m) : List (Shape × ℕ) :=
  C.regs.foldr (fun R l => R.bases.foldr (fun B z => bump (shape R B) z) l) []

omit [NeZero m] in
lemma weighted_bases (R : Region m) (n : ℕ) (bs : List (Base m)) (l : List (Shape × ℕ)) :
    weighted n (bs.foldr (fun B z => bump (shape R B) z) l) =
      (bs.map fun B => pcB R B n).sum + weighted n l := by
  induction bs with
  | nil => simp
  | cons B bs ih =>
    have eq : contribution n (shape R B) = pcB R B n := rfl
    rw [List.foldr_cons, weighted_bump, eq, ih, List.map_cons, List.sum_cons, Nat.add_assoc]

omit [NeZero m] in
lemma weighted_eq (C : Cfg m) (n : ℕ) : weighted n (frequencies C) = C.Af n := by
  unfold frequencies Af
  induction C.regs with
  | nil => rfl
  | cons R rs ih =>
    rw [List.foldr_cons, weighted_bases, ih, List.map_cons, List.sum_cons]


theorem map_range_getD {α β : Type} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have h3 : i < l.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ h3]

theorem Af_eq (C : Cfg m) (n : ℕ) : C.Af n = C.A n := by
  unfold Af A pcard bas reg
  rw [← map_range_getD C.regs Region.dflt]
  congr 1
  apply List.map_congr_left
  intro r _
  try dsimp only
  rw [← map_range_getD (C.regs.getD r Region.dflt).bases Base.dflt]

/-- Codes `(r, b, al * p + ρ, be * q + σ)` of value `n`, for one residue pair `(ρ, σ)`. -/
def sub (C : Cfg m) (r b n ρ σ : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ ≤ n ∧
      (C.reg r).al * (C.reg r).lT ∣ (n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) then
    (Finset.HasAntidiagonal.antidiagonal ((n - ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ)) /
      ((C.reg r).al * (C.reg r).lT)) : Finset (ℕ × ℕ)).image
      (fun p => (r, b, (C.reg r).al * p.1 + ρ, (C.reg r).be * p.2 + σ))
  else ∅

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.reg r).kind = 1 then
    (if (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v) then
      {(r, b, (n - (C.bas r b).v) / (C.reg r).lT, 0)} else ∅)
  else (Finset.range (C.reg r).al).biUnion fun ρ => (Finset.range (C.reg r).be).biUnion fun σ =>
    C.sub r b n ρ σ

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

/-- The largest value `v + lT ρ + lU σ` of a residue class start. -/
def vtop (C : Cfg m) (r b : ℕ) : ℕ :=
  if (C.reg r).kind ≤ 1 then (C.bas r b).v
  else (C.bas r b).v + (C.reg r).lT * ((C.reg r).al - 1) + (C.reg r).lU * ((C.reg r).be - 1)

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem split_val {lT lU al be v k j : ℕ} (hM : al * lT = be * lU) :
    v + lT * k + lU * j = (v + lT * (k % al) + lU * (j % be)) + al * lT * (k / al + j / be) := by
  have e1 : lT * k = lT * (k % al) + al * lT * (k / al) := by
    conv_lhs => rw [← Nat.mod_add_div k al]
    ring
  have e2 : lU * j = lU * (j % be) + al * lT * (j / be) := by
    conv_lhs => rw [← Nat.mod_add_div j be]
    rw [hM]; ring
  rw [e1, e2]; ring

theorem arith_fwd {v lT lU al be ρ σ p1 p2 n : ℕ} (hM : al * lT = be * lU) (hMp : 0 < al * lT)
    (hw : v + lT * ρ + lU * σ ≤ n ∧ al * lT ∣ n - (v + lT * ρ + lU * σ))
    (hp : p1 + p2 = (n - (v + lT * ρ + lU * σ)) / (al * lT)) :
    v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) = n := by
  have h2 : lU * (be * p2) = al * lT * p2 := by rw [hM]; ring
  have e : v + lT * (al * p1 + ρ) + lU * (be * p2 + σ) =
      (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by
    calc v + lT * (al * p1 + ρ) + lU * (be * p2 + σ)
        = (v + lT * ρ + lU * σ) + al * lT * p1 + lU * (be * p2) := by ring
      _ = (v + lT * ρ + lU * σ) + al * lT * (p1 + p2) := by rw [h2]; ring
  rw [e]
  exact (val_iff hMp).mpr ⟨hw.1, hw.2, hp⟩

theorem kind2_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) (h1 : ¬ (C.reg r).kind = 1) :
    0 < (C.reg r).lT ∧ 0 < (C.reg r).al ∧ 0 < (C.reg r).be ∧
      (C.reg r).al * (C.reg r).lT = (C.reg r).be * (C.reg r).lU ∧ C.L % ((C.reg r).al * (C.reg r).lT) = 0 := by
  obtain ⟨c1, c2⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | ⟨hT, -⟩
  · exact absurd h h0
  rcases c2 with h | ⟨-, ha, hb, hM, hL⟩
  · omega
  exact ⟨hT, ha, hb, hM, hL⟩

theorem kind1_facts (hc : C.check = true) {r : ℕ} (h0 : ¬ (C.reg r).kind = 0) :
    0 < (C.reg r).lT ∧ C.L % (C.reg r).lT = 0 := by
  obtain ⟨c1, -⟩ := cost_parts (cost_of hc r)
  rcases c1 with h | h
  · exact absurd h h0
  · exact h

theorem mem_piece (hc : C.check = true) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0]
    by_cases h1 : (C.bas r b).v = n
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp [h1]⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  rw [if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · obtain ⟨hT, -⟩ := kind1_facts hc h0
    rw [if_pos h2]
    by_cases h1 : (C.bas r b).v ≤ n ∧ (C.reg r).lT ∣ (n - (C.bas r b).v)
    · rw [if_pos h1, Finset.mem_singleton]
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
        rw [mul_zero, add_zero]
        exact (val_iff hT).mpr ⟨h1.1, h1.2, rfl⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hj' : j = 0 := by omega
        subst hj'
        rw [mul_zero, add_zero] at hv
        exact ⟨rfl, rfl, ((val_iff hT).mp hv).2.2, rfl⟩
    · rw [if_neg h1]
      simp only [Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, hj, hv⟩
      have hj' : j = 0 := by omega
      subst hj'
      rw [mul_zero, add_zero] at hv
      have := (val_iff hT).mp hv
      exact h1 ⟨this.1, this.2.1⟩
  rw [if_neg h2]
  obtain ⟨hT, hal, hbe, hM, -⟩ := kind2_facts hc h0 h2
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨ρ, hρ, σ, hσ, hmem⟩
    unfold sub at hmem
    split_ifs at hmem with hw
    · rw [Finset.mem_image] at hmem
      obtain ⟨⟨p1, p2⟩, hp, he⟩ := hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), arith_fwd hM hMp hw hp⟩
    · simp at hmem
  · rintro ⟨h1, h2, -, -, hv⟩
    rw [h1, h2]
    refine ⟨k % (C.reg r).al, Nat.mod_lt _ hal, j % (C.reg r).be, Nat.mod_lt _ hbe, ?_⟩
    rw [split_val hM] at hv
    have hb := (val_iff hMp).mp hv
    unfold sub
    rw [if_pos (And.intro hb.1 hb.2.1), Finset.mem_image]
    refine ⟨(k / (C.reg r).al, j / (C.reg r).be), Finset.HasAntidiagonal.mem_antidiagonal.mpr hb.2.2, ?_⟩
    simp only [Nat.div_add_mod]

theorem mem_Sph (hc : C.check = true) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hc).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hc).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hc : C.check = true) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hc).mp h
  exact ⟨this.1, this.2.1⟩

theorem mem_sub {r b n ρ σ : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (hρ : ρ < (C.reg r).al) (hσ : σ < (C.reg r).be)
    (h : c ∈ C.sub r b n ρ σ) : c.2.2.1 % (C.reg r).al = ρ ∧ c.2.2.2 % (C.reg r).be = σ := by
  unfold sub at h
  split_ifs at h
  · rw [Finset.mem_image] at h
    obtain ⟨p, -, rfl⟩ := h
    simp only
    constructor
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hσ]
  · simp at h

theorem card_sub {r b n ρ σ : ℕ} (hal : 0 < (C.reg r).al) (hbe : 0 < (C.reg r).be) :
    (C.sub r b n ρ σ).card = gcnt ((C.reg r).al * (C.reg r).lT)
      ((C.bas r b).v + (C.reg r).lT * ρ + (C.reg r).lU * σ) n := by
  unfold sub gcnt
  split_ifs with hw
  · rw [Finset.card_image_of_injective]
    · simp
    · intro p q h
      have h1 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) h
      have h2 := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) h
      simp only at h1 h2
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hal (Nat.add_right_cancel h1))
        (Nat.eq_of_mul_eq_mul_left hbe (Nat.add_right_cancel h2))
  · rfl

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_piece (hc : C.check = true) (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0]
    split_ifs <;> simp
  rw [if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2]
    split_ifs <;> simp
  rw [if_neg h2, if_neg h2]
  obtain ⟨-, hal, hbe, -, -⟩ := kind2_facts hc h0 h2
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Finset.mem_range] at hρ
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro σ _
      exact card_sub hal hbe
    · intro s1 hs1 s2 hs2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      have hs1' : s1 < (C.reg r).be := by simpa using hs1
      have hs2' : s2 < (C.reg r).be := by simpa using hs2
      exact hne ((mem_sub hρ hs1' h1).2.symm.trans (mem_sub hρ hs2' h2).2)
  · intro r1 hr1 r2 hr2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    have hr1' : r1 < (C.reg r).al := by simpa using hr1
    have hr2' : r2 < (C.reg r).al := by simpa using hr2
    simp only [Finset.mem_biUnion, Finset.mem_range] at h1 h2
    obtain ⟨s1, hs1, h1⟩ := h1
    obtain ⟨s2, hs2, h2⟩ := h2
    exact hne ((mem_sub hr1' hs1 h1).1.symm.trans (mem_sub hr2' hs2 h2).1)

theorem card_Sph (hc : C.check = true) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece hc r b n
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hc h1).2.symm.trans (piece_fst hc h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hc h1).1.symm.trans (piece_fst hc h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph hc).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph hc).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph hc]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph hc).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph hc).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem gcnt_rec {M w L n : ℕ} (hM : 0 < M) (hML : M ∣ L) (hw : w ≤ n) :
    gcnt M w (n + 2 * L) + gcnt M w n = 2 * gcnt M w (n + L) := by
  obtain ⟨c, rfl⟩ := hML
  unfold gcnt
  have e2 : n + 2 * (M * c) - w = (n - w) + M * (2 * c) := by
    rw [show M * (2 * c) = 2 * (M * c) by ring]; omega
  have e1 : n + M * c - w = (n - w) + M * c := by omega
  rw [e2, e1]
  have d2 : M ∣ (n - w) + M * (2 * c) ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have d1 : M ∣ (n - w) + M * c ↔ M ∣ (n - w) := Nat.dvd_add_left (Dvd.intro _ rfl)
  have q2 : ((n - w) + M * (2 * c)) / M = (n - w) / M + 2 * c := Nat.add_mul_div_left _ _ hM
  have q1 : ((n - w) + M * c) / M = (n - w) / M + c := Nat.add_mul_div_left _ _ hM
  have t2 : w ≤ n + 2 * (M * c) := by omega
  have t1 : w ≤ n + M * c := by omega
  simp only [d2, d1, q2, q1, t2, t1, hw, true_and]
  split_ifs <;> omega

theorem v_le_vtop (r b : ℕ) : (C.bas r b).v ≤ C.vtop r b := by
  unfold vtop; split_ifs <;> omega

theorem pcard_rec (hc : C.check = true) {r b n : ℕ} (hv : C.vtop r b < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  have hvn : (C.bas r b).v < n := lt_of_le_of_lt (v_le_vtop r b) hv
  unfold pcard pcB
  by_cases h0 : (C.reg r).kind = 0
  · rw [if_pos h0, if_pos h0, if_pos h0]
    split_ifs <;> omega
  rw [if_neg h0, if_neg h0, if_neg h0]
  by_cases h2 : (C.reg r).kind = 1
  · rw [if_pos h2, if_pos h2, if_pos h2]
    obtain ⟨hT, hL⟩ := kind1_facts hc h0
    have hd : (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
    have e2 : n + 2 * C.L - (C.bas r b).v = (n - (C.bas r b).v) + 2 * C.L := by omega
    have e1 : n + C.L - (C.bas r b).v = (n - (C.bas r b).v) + C.L := by omega
    rw [e2, e1]
    have d2 : (C.reg r).lT ∣ (n - (C.bas r b).v) + 2 * C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left (Dvd.dvd.mul_left hd 2)
    have d1 : (C.reg r).lT ∣ (n - (C.bas r b).v) + C.L ↔ (C.reg r).lT ∣ (n - (C.bas r b).v) :=
      Nat.dvd_add_left hd
    have t2 : (C.bas r b).v ≤ n + 2 * C.L := by omega
    have t1 : (C.bas r b).v ≤ n + C.L := by omega
    have t0 : (C.bas r b).v ≤ n := by omega
    simp only [d2, d1, t2, t1, t0, true_and]
    split_ifs <;> omega
  rw [if_neg h2, if_neg h2, if_neg h2]
  obtain ⟨hT, hal, hbe, -, hL⟩ := kind2_facts hc h0 h2
  have hd : (C.reg r).al * (C.reg r).lT ∣ C.L := Nat.dvd_of_mod_eq_zero hL
  have hMp : 0 < (C.reg r).al * (C.reg r).lT := Nat.mul_pos hal hT
  have hk1 : ¬ (C.reg r).kind ≤ 1 := by omega
  unfold vtop at hv
  rw [if_neg hk1] at hv
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro ρ hρ
  rw [List.mem_range] at hρ
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro σ hσ
  rw [List.mem_range] at hσ
  apply gcnt_rec hMp hd
  have a1 : (C.reg r).lT * ρ ≤ (C.reg r).lT * ((C.reg r).al - 1) := Nat.mul_le_mul_left _ (by omega)
  have a2 : (C.reg r).lU * σ ≤ (C.reg r).lU * ((C.reg r).be - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  unfold A
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [List.mem_range] at hb
  exact pcard_rec hc (lt_of_le_of_lt (hV r hr b hb) hn)

end Cfg

theorem zero_of_window {g : ℕ → ℤ} {L N : ℕ} (hL0 : 0 < L) (hrec : ∀ n, N ≤ n → g (n + 2 * L) + g n = 2 * g (n + L))
    (hw : ∀ n, N ≤ n → n < N + 2 * L → g n = 0) : ∀ n, N ≤ n → g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n (N + 2 * L) with h | h
    · exact hw n hn h
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 * L := ⟨n - 2 * L, by omega⟩
      have h1 := hrec n' (by omega)
      rw [ih n' (by omega) (by omega), ih (n' + L) (by omega) (by omega)] at h1
      linarith

open PowerSeries in
noncomputable def polyOf : List ℤ → PowerSeries ℤ
  | [] => 0
  | c :: l => PowerSeries.C c + PowerSeries.X * polyOf l

def conv (a : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: l, 0 => c * a 0
  | c :: l, n + 1 => c * a (n + 1) + conv a l n

open PowerSeries in
theorem coeff_mul_polyOf (a : ℕ → ℤ) (l : List ℤ) (n : ℕ) :
    coeff n (mk a * polyOf l) = conv a l n := by
  induction l generalizing n with
  | nil => simp [polyOf, conv]
  | cons c l ih =>
    rw [polyOf, mul_add, mul_comm (mk a) (C c), mul_left_comm, map_add, coeff_C_mul, coeff_mk]
    cases n with
    | zero => simp [conv]
    | succ n => rw [coeff_succ_X_mul, ih]; simp [conv]

open PowerSeries in
theorem coeff_polyOf (l : List ℤ) (n : ℕ) : coeff n (polyOf l) = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [polyOf]
  | cons c l ih =>
    cases n with
    | zero => simp [polyOf]
    | succ n => rw [polyOf, map_add, coeff_C, coeff_succ_X_mul, ih]; simp

open PowerSeries in
theorem gf_of_conv (a : ℕ → ℤ) (dl pl : List ℤ) (h : ∀ n, conv a dl n = pl.getD n 0) :
    mk a * polyOf dl = polyOf pl := by
  ext n
  rw [coeff_mul_polyOf, coeff_polyOf, h]

end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

def vbound (C : Cfg m) (V : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r =>
    (List.range (C.reg r).bases.length).all (fun b => decide (C.vtop r b ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.vtop r b ≤ V := by
  intro r hr b hb
  have := all_range (all_range h hr) hb
  simpa using this

theorem lin_rec (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2) (n : ℕ) (hn : V ≤ n) :
    (cs.map fun p => p.1 * (C.A (n + 2 * C.L + p.2) : ℤ)).sum +
      (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum =
      2 * (cs.map fun p => p.1 * (C.A (n + C.L + p.2) : ℤ)).sum := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    have hp := hs p (List.mem_cons_self ..)
    have h2 := A_rec hc (vbound_spec hV) (n := n + p.2) (by omega)
    rw [show n + p.2 + 2 * C.L = n + 2 * C.L + p.2 by omega,
      show n + p.2 + C.L = n + C.L + p.2 by omega] at h2
    have h3 : (C.A (n + 2 * C.L + p.2) : ℤ) + C.A (n + p.2) = 2 * C.A (n + C.L + p.2) := by
      exact_mod_cast h2
    linear_combination h1 + p.1 * h3

theorem lin_zero (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2)
    (hw : ∀ n < V + 2 * C.L, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0) :
    ∀ n, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  have F := facts C hc
  intro n
  rcases Nat.lt_or_ge n (V + 2 * C.L) with h | h
  · exact hw n h
  · refine zero_of_window (g := fun n => (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum)
      (L := C.L) (N := V) F.Lpos (fun n hn => lin_rec hc hV cs hs n hn) (fun n _ h2 => hw n h2) n
      (by omega)

end Cfg
end GalCert

namespace GalCert

theorem conv_cs (a : ℕ → ℤ) (l : List ℤ) (k : ℕ) :
    conv a l (k + l.length) = ((List.range l.length).map fun i => l.getD i 0 * a (k + l.length - i)).sum := by
  induction l generalizing k with
  | nil => simp [conv]
  | cons c l ih =>
    rw [List.length_cons, show k + (l.length + 1) = (k + l.length) + 1 by omega, conv, ih,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero, Nat.sub_zero, Function.comp_def, List.getD_cons_succ]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    congr 2
    omega

def csOf (l : List ℤ) (M : ℕ) : List (ℤ × ℕ) := (List.range l.length).map fun i => (l.getD i 0, M - i)

theorem csOf_pos (l : List ℤ) (M : ℕ) (hM : l.length ≤ M) : ∀ p ∈ csOf l M, 1 ≤ p.2 := by
  intro p hp
  unfold csOf at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem gf_from (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (M : ℕ) (hM : dl.length ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOf dl M).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + M := ⟨n - M, by omega⟩
    rw [List.getD_eq_default _ _ (by omega),
      show k + M = (k + (M - dl.length)) + dl.length by omega, conv_cs]
    have hz := lin_zero hc hV (csOf dl M) (csOf_pos dl M hM) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + (M - dl.length) + dl.length - i = k + (M - i) by omega]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem A_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) {n : ℕ} (hn : n < N) :
    C.A n = Av.getD n 0 := by
  have h3 : n < ((List.range N).map C.Af).length := by simpa using hn
  rw [← hAv, ← Af_eq, List.getD_eq_getElem _ _ h3]
  simp

theorem window_of_list {N : ℕ} {Av : List ℕ} (hAv : (List.range N).map C.Af = Av) (cs : List (ℤ × ℕ))
    (W : ℕ) (hN : ∀ p ∈ cs, W + p.2 ≤ N)
    (hw : ∀ n < W, (cs.map fun p => p.1 * (Av.getD (n + p.2) 0 : ℤ)).sum = 0) :
    ∀ n < W, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  intro n hn
  refine Eq.trans ?_ (hw n hn)
  congr 1
  apply List.map_congr_left
  intro p hp
  have hlt : n + p.2 < N := by have := hN p hp; omega
  rw [A_of_list hAv hlt]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

/-- The global part of `check`. -/
def head : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0)

/-- The part of `check` for one region. -/
def regOk (r : ℕ) : Bool :=
  okRegCoord (C.reg r) && okCost C.L (C.reg r) && sortedB (C.reg r).bases &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)

/-- The zone certificates for one source region. -/
def certRow (r1 : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r2 => decide (r1 ≤ r2) || C.hasCert r1 r2)

theorem check_eq : C.check =
    (C.head && (List.range C.regs.length).all C.regOk && (List.range C.regs.length).all C.certRow) := rfl

/-- `check` from its parts, so that the kernel can evaluate each part in its own declaration. -/
theorem check_of_parts (hh : C.head = true) (hr : ∀ r < C.regs.length, C.regOk r = true)
    (hc : ∀ r < C.regs.length, C.certRow r = true) : C.check = true := by
  rw [check_eq]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨⟨hh, fun r h => hr r h⟩, fun r h => hc r h⟩

/-- Two consecutive blocks of a mapped range, for evaluating `Af` table chunks in separate declarations. -/
theorem rmap_app (f : ℕ → ℕ) (a b c : ℕ) {l1 l2 : List ℕ} (h1 : (List.range' a b).map f = l1)
    (h2 : (List.range' (a + b) c).map f = l2) : (List.range' a (b + c)).map f = l1 ++ l2 := by
  subst h1 h2
  rw [← List.map_append, List.range'_append_1]

end Cfg
end GalCert


namespace P299911
open OMA.S_oeis_a299911

/-- The same rule in both boundary cases or in all four cone cases. -/
def pair (b : ℕ) (e : ℕ := 0) : List GalCert.Rule := [.s b e, .s b e]
def quad (b : ℕ) (e : ℕ := 0) : List GalCert.Rule := [.s b e, .s b e, .s b e, .s b e]

/-- The destination region, base and edge, followed by the two affine coordinate maps.
All omitted coefficients are zero. -/
def hop (r b : ℕ) (e : ℕ := 0) (ka : ℕ := 0) (kb : ℕ := 0) (kc : ℕ := 0)
    (ja : ℕ := 0) (jb : ℕ := 0) (jc : ℕ := 0) : GalCert.Rule :=
  .f ⟨r, b, ka, kb, kc, ja, jb, jc, e⟩

/- For a row of same-region edges, only the destination bases vary. -/
def ray (bs : List ℕ) : List (List GalCert.Rule) := bs.map fun b => pair b
def cone (bs : List ℕ) : List (List GalCert.Rule) := bs.map fun b => quad b
def tip (bs : List ℕ) : List (List GalCert.Rule) := bs.map fun b => [.s b 0]

/- Common affine targets for the nonzero coordinate cases. -/
def keepK (r b : ℕ) (e : ℕ := 0) := hop r b e 1 0 1
def unitK (r b : ℕ) (e : ℕ := 0) := hop r b e 0 0 1
def jToK (r b : ℕ) (e : ℕ := 0) := hop r b e 0 1 1
def kToJ (r b : ℕ) (e : ℕ := 0) := hop r b e 0 0 0 1 0 1
def nextK (r b : ℕ) (e : ℕ := 0) := hop r b e 1 0 2
def nextJToK (r b : ℕ) (e : ℕ := 0) := hop r b e 0 1 2
def downKToJ (r b : ℕ) (e : ℕ := 0) := hop r b e 0 0 0 1
def downK (r b : ℕ) (e : ℕ := 0) := hop r b e 1

def across (r b : ℕ) (e : ℕ := 0) : List GalCert.Rule :=
  [hop r b e, keepK r b e]

/- Rule lists at boundaries between regions. -/
def goTo (r b : ℕ) (e : ℕ := 0) : List GalCert.Rule :=
  [hop r b e]
def turnK (r b : ℕ) (e : ℕ := 0) : List GalCert.Rule :=
  [hop r b e, kToJ r b e]
def advanceK (r b : ℕ) (e : ℕ := 0) : List GalCert.Rule :=
  [unitK r b e, nextK r b e]
def joinK (r b c : ℕ) (e : ℕ := 0) (f : ℕ := 0) : List GalCert.Rule :=
  [hop r b e, keepK r b e, .s c f, .s c f]
def joinJ (r b c : ℕ) (e : ℕ := 0) (f : ℕ := 0) : List GalCert.Rule :=
  [hop r b e, .s c f, jToK r b e, .s c f]
def startK (r b c : ℕ) (e : ℕ := 0) (f : ℕ := 0) : List GalCert.Rule :=
  [unitK r b e, nextK r b e, .s c f, .s c f]
def startJ (r b c : ℕ) (e : ℕ := 0) (f : ℕ := 0) : List GalCert.Rule :=
  [unitK r b e, .s c f, nextJToK r b e, .s c f]

/- Outgoing edge lists grouped by vertex. Parameters are the entries that change across regions. -/
def out0A (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [[.s r0 0],[.s r1 0],[.s r2 0],goTo r3 r4,goTo r3 r5]
def out2A (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [goTo r0 r1,[.s r2 0],[.s r3 0],[.s r4 0],[.s r5 0]]
def out4A (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [goTo r0 r1,goTo r0 r2,[.s r3 0],[.s r4 0],[.s r5 0]]
def out7A (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [[.s r0 0],[.s r1 0],[.s r2 0],goTo r3 r4,goTo r3 r5]
def out9A (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [[.s r0 0],[.s r1 0],[.s r2 0],[.s r3 0],goTo r4 r5]
def out11A (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [goTo r0 r1,goTo r0 r2,[.s r3 0],[.s r4 0],[.s r5 0]]
def out5A (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [goTo r0 r1,goTo r2 r3,goTo r4 r5,[.s 4 0],[.s 10 0]]
def out0B (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [pair r0,pair r1,pair r2,across r3 r4,across r3 r5]
def out2B (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [across r0 r1,pair r2,pair r3,pair r4,pair r5]
def out4B (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [across r0 r1,across r0 r2,pair r3,pair r4,pair r5]
def out11B (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [across r0 r1,across r0 r2,pair r3,pair r4,pair r5]
def out7B (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [pair r0,pair r1,pair r2,across r3 r4,across r3 r5]
def out9B (r0 r1 r2 r3 r4 r5 : ℕ) : List (List GalCert.Rule) :=
  [pair r0,pair r1,pair r2,pair r3,across r4 r5]

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 13) := [
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨0,0,0,0,out0A 1 2 8 19 3 11,goTo 0 0⟩,
⟨0,0,1,1,[goTo 23 20,[.s 0 0],[.s 2 0],goTo 19 5,goTo 19 11],[.s 0 0]⟩,
⟨0,0,2,1,out2A 23 20 0 1 4 8,[.s 0 1]⟩,
⟨0,0,3,4,[goTo 7 13,goTo 7 19,[.s 9 0],goTo 11 4,goTo 11 5],[.s 9 0]⟩,
⟨0,0,4,2,out4A 23 16 22 2 5 10,[.s 2 3]⟩,
⟨0,0,5,3,out5A 3 19 23 16 7 14,[.s 4 3]⟩,
⟨0,0,6,2,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 19 3,goTo 15 5],[.s 8 2]⟩,
⟨0,0,7,3,out7A 6 9 12 11 1 2,[.s 6 0]⟩,
⟨0,0,8,1,tip [0, 2, 6, 10, 12],[.s 0 2]⟩,
⟨0,0,9,3,out9A 3 7 11 12 11 4,[.s 12 3]⟩,
⟨0,0,10,2,tip [4, 5, 8, 11, 12],[.s 8 3]⟩,
⟨0,0,11,3,out11A 7 13 14 9 10 12,[.s 10 3]⟩,
⟨0,0,12,2,tip [6, 7, 8, 9, 10, 11],[.s 8 4]⟩]⟩,
⟨0,0,0,0,0,[(1,-2,0),(-1,2,0),(-2,-1,1),(2,1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-2,-1,0,7,out0A 1 2 8 23 3 11,goTo 23 3⟩,
⟨-2,-1,1,8,[goTo 57 7,[.s 0 0],[.s 2 0],goTo 23 5,goTo 23 11],[.s 0 0]⟩,
⟨-2,-1,2,8,out2A 57 7 0 1 4 8,[.s 0 1]⟩,
⟨-2,-1,3,7,[goTo 3 0,goTo 3 6,[.s 9 0],goTo 3 17,goTo 3 18],goTo 3 17⟩,
⟨-2,-1,4,9,out4A 57 3 9 2 5 10,[.s 2 3]⟩,
⟨-2,-1,5,9,out5A 25 6 57 3 3 1,[.s 10 1]⟩,
⟨-2,-1,6,6,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 23 3,goTo 23 18],goTo 23 18⟩,
⟨-2,-1,7,6,out7A 6 9 12 3 14 15,goTo 3 14⟩,
⟨-2,-1,8,7,tip [0, 2, 6, 10, 12],[.s 6 1]⟩,
⟨-2,-1,9,7,out9A 3 7 11 12 3 17,[.s 7 1]⟩,
⟨-2,-1,10,8,tip [4, 5, 8, 11, 12],[.s 8 3]⟩,
⟨-2,-1,11,8,out11A 3 0 1 9 10 12,[.s 9 2]⟩,
⟨-2,-1,12,7,tip [6, 7, 8, 9, 10, 11],[.s 6 2]⟩]⟩,
⟨1,-2,-1,0,0,[(1,-2,0),(-1,2,0),(-2,-1,10)],-2,-1,10,5,0,0,0,0,7,0,0,0,
[⟨-4,-2,0,14,[pair 1,pair 2,pair 8,[hop 58 16,downKToJ 60 16],[hop 58 24,downKToJ 60 24]],[hop 58 16,downKToJ 60 16]⟩,
⟨-4,-2,1,15,[across 59 7,pair 0,pair 2,[hop 58 18,downKToJ 60 18],[hop 58 24,downKToJ 60 24]],pair 0⟩,
⟨-4,-2,2,15,out2B 59 7 0 1 4 8,pair 0 1⟩,
⟨-4,-2,3,14,[[hop 27 13,downK 28 13],[hop 27 19,downK 28 19],pair 9,[hop 25 4,downK 26 4],[hop 25 5,downK 26 5]],[hop 25 4,downK 26 4]⟩,
⟨-4,-2,4,16,out4B 59 3 9 2 5 10,pair 2 3⟩,
⟨-4,-2,5,16,[across 26 6,across 59 3,[hop 27 14,downK 28 14],pair 4,pair 10],pair 10 1⟩,
⟨-4,-2,6,13,[pair 7,pair 8,pair 12,[hop 58 16,downKToJ 60 16],[hop 57 5,downK 59 5]],[hop 57 5,downK 59 5]⟩,
⟨-4,-2,7,13,[pair 6,pair 9,pair 12,[hop 25 1,downK 26 1],[hop 25 2,downK 26 2]],[hop 25 1,downK 26 1]⟩,
⟨-4,-2,8,14,ray [0, 2, 6, 10, 12],pair 6 1⟩,
⟨-4,-2,9,14,[pair 3,pair 7,pair 11,pair 12,[hop 25 4,downK 26 4]],pair 7 1⟩,
⟨-4,-2,10,15,ray [4, 5, 8, 11, 12],pair 8 3⟩,
⟨-4,-2,11,15,[[hop 27 13,downK 28 13],[hop 27 14,downK 28 14],pair 9,pair 10,pair 12],pair 9 2⟩,
⟨-4,-2,12,14,ray [6, 7, 8, 9, 10, 11],pair 6 2⟩]⟩,
⟨0,0,0,0,0,[(1,-1,0),(-1,1,0),(-1,-1,1),(1,1,-4)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-2,-2,0,8,out0A 1 2 8 1 3 11,goTo 1 3⟩,
⟨-2,-2,1,9,[goTo 25 7,[.s 0 0],[.s 2 0],goTo 1 5,goTo 1 11],[.s 0 0]⟩,
⟨-2,-2,2,9,out2A 25 7 0 1 4 8,[.s 0 1]⟩,
⟨-2,-2,3,10,[goTo 29 0,goTo 29 6,[.s 9 0],goTo 5 4,goTo 5 5],[.s 9 0]⟩,
⟨-2,-2,4,10,out4A 25 3 9 2 5 10,[.s 2 3]⟩,
⟨-2,-2,5,11,out5A 4 19 25 3 29 1,[.s 4 3]⟩,
⟨-2,-2,6,8,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 1 3,[.s 18 0]],goTo 1 3 1⟩,
⟨-2,-2,7,8,out7A 6 9 12 5 1 2,goTo 5 1⟩,
⟨-2,-2,8,9,tip [0, 2, 6, 10, 12],[.s 0 2]⟩,
⟨-2,-2,9,9,out9A 3 7 11 12 5 4,[.s 7 1]⟩,
⟨-2,-2,10,10,tip [4, 5, 8, 11, 12],[.s 8 3]⟩,
⟨-2,-2,11,10,out11A 29 0 1 9 10 12,[.s 9 2]⟩,
⟨-2,-2,12,9,tip [6, 7, 8, 9, 10, 11],[.s 6 2]⟩,
⟨-1,-1,0,4,out0A 14 15 21 23 16 24,goTo 23 16⟩,
⟨-1,-1,1,5,[goTo 1 7,[.s 13 0],[.s 15 0],goTo 23 18,goTo 23 24],[.s 13 0]⟩,
⟨-1,-1,2,5,out2A 1 7 13 14 17 21,[.s 13 1]⟩,
⟨-1,-1,3,7,[goTo 5 0,goTo 5 6,[.s 22 0],goTo 7 17,goTo 7 18],[.s 22 0]⟩,
⟨-1,-1,4,6,out4A 1 3 9 15 18 23,[.s 15 3]⟩,
⟨-1,-1,5,7,[[.s 6 0],goTo 1 3,goTo 5 1,[.s 17 0],[.s 23 0]],[.s 17 3]⟩,
⟨-1,-1,6,4,[[.s 20 0],[.s 21 0],[.s 25 0],goTo 23 16,goTo 0 5],goTo 23 16 1⟩,
⟨-1,-1,7,5,out7A 19 22 25 7 14 15,[.s 19 0]⟩,
⟨-1,-1,8,5,tip [13, 15, 19, 23, 25],[.s 13 2]⟩,
⟨-1,-1,9,6,out9A 16 20 24 25 7 17,[.s 20 1]⟩,
⟨-1,-1,10,6,tip [17, 18, 21, 24, 25],[.s 21 3]⟩,
⟨-1,-1,11,6,out11A 5 0 1 22 23 25,[.s 25 5]⟩,
⟨-1,-1,12,5,tip [19, 20, 21, 22, 23, 24],[.s 19 2]⟩]⟩,
⟨1,-2,-2,0,0,[(1,-1,0),(-1,1,0),(-1,-1,6)],-1,-1,6,4,0,0,0,0,8,0,0,0,
[⟨-4,-4,0,16,out0B 1 2 8 27 16 24,across 27 16⟩,
⟨-4,-4,1,17,[across 27 7,pair 0,pair 2,across 27 18,across 27 24],pair 0⟩,
⟨-4,-4,2,17,out2B 27 7 0 1 4 8,pair 0 1⟩,
⟨-4,-4,3,18,[across 30 0,across 30 6,pair 9,across 30 17,across 30 18],pair 9⟩,
⟨-4,-4,4,18,out4B 27 3 9 2 5 10,pair 2 3⟩,
⟨-4,-4,5,19,[pair 19,across 27 3,across 30 1,pair 4,pair 10],pair 4 3⟩,
⟨-4,-4,6,16,[pair 7,pair 8,pair 12,across 27 16,pair 18],across 27 16 1⟩,
⟨-4,-4,7,16,out7B 6 9 12 30 14 15,across 30 14⟩,
⟨-4,-4,8,17,ray [0, 2, 6, 10, 12],pair 0 2⟩,
⟨-4,-4,9,17,out9B 3 7 11 12 30 17,pair 7 1⟩,
⟨-4,-4,10,18,ray [4, 5, 8, 11, 12],pair 8 3⟩,
⟨-4,-4,11,18,out11B 30 0 1 9 10 12,pair 9 2⟩,
⟨-4,-4,12,17,ray [6, 7, 8, 9, 10, 11],pair 6 2⟩,
⟨-3,-3,0,12,[pair 14,pair 15,pair 21,[hop 25 3,downK 27 3],[hop 25 11,downK 27 11]],[hop 25 3,downK 27 3]⟩,
⟨-3,-3,1,13,[across 27 20,pair 13,pair 15,[hop 25 5,downK 27 5],[hop 25 11,downK 27 11]],pair 13⟩,
⟨-3,-3,2,13,out2B 27 20 13 14 17 21,pair 13 1⟩,
⟨-3,-3,3,14,[across 30 13,across 30 19,pair 22,[hop 29 4,downK 30 4],[hop 29 5,downK 30 5]],pair 22⟩,
⟨-3,-3,4,14,out4B 27 16 22 15 18 23,pair 15 3⟩,
⟨-3,-3,5,15,[pair 6,across 27 16,across 30 14,pair 17,pair 23],pair 17 3⟩,
⟨-3,-3,6,12,[pair 20,pair 21,pair 25,[hop 25 3,downK 27 3],[hop 3 5,.s 5 0]],[hop 25 3 1,downK 27 3 1]⟩,
⟨-3,-3,7,12,[pair 19,pair 22,pair 25,[hop 29 1,downK 30 1],[hop 29 2,downK 30 2]],[hop 29 1,downK 30 1]⟩,
⟨-3,-3,8,13,ray [13, 15, 19, 23, 25],pair 13 2⟩,
⟨-3,-3,9,13,[pair 16,pair 20,pair 24,pair 25,[hop 29 4,downK 30 4]],pair 20 1⟩,
⟨-3,-3,10,14,ray [17, 18, 21, 24, 25],pair 21 3⟩,
⟨-3,-3,11,14,out11B 30 13 14 22 23 25,pair 22 2⟩,
⟨-3,-3,12,13,ray [19, 20, 21, 22, 23, 24],pair 19 2⟩]⟩,
⟨0,0,0,0,0,[(2,-1,0),(-2,1,0),(-1,-2,1),(1,2,-5)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-1,-2,0,7,out0A 1 2 8 3 16 24,goTo 3 24⟩,
⟨-1,-2,1,7,[goTo 3 7,[.s 0 0],[.s 2 0],goTo 3 18,goTo 3 24],goTo 3 24 1⟩,
⟨-1,-2,2,8,out2A 3 7 0 1 4 8,[.s 0 1]⟩,
⟨-1,-2,3,11,[goTo 33 0,goTo 33 6,[.s 9 0],goTo 7 4,goTo 7 5],[.s 9 0]⟩,
⟨-1,-2,4,9,out4A 3 3 9 2 5 10,[.s 2 3]⟩,
⟨-1,-2,5,10,out5A 29 6 3 3 33 1,[.s 4 3]⟩,
⟨-1,-2,6,8,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 3 16,goTo 7 18],goTo 3 16 1⟩,
⟨-1,-2,7,9,out7A 6 9 12 7 1 2,[.s 6 0]⟩,
⟨-1,-2,8,8,tip [0, 2, 6, 10, 12],[.s 0 2]⟩,
⟨-1,-2,9,10,out9A 3 7 11 12 7 4,[.s 7 1]⟩,
⟨-1,-2,10,9,tip [4, 5, 8, 11, 12],[.s 8 3]⟩,
⟨-1,-2,11,10,out11A 33 0 1 9 10 12,[.s 10 3]⟩,
⟨-1,-2,12,9,tip [6, 7, 8, 9, 10, 11],[.s 6 2]⟩]⟩,
⟨1,-1,-2,0,0,[(2,-1,0),(-2,1,0),(-1,-2,10)],-1,-2,10,5,0,0,0,0,7,0,0,0,
[⟨-2,-4,0,14,[pair 1,pair 2,pair 8,[hop 29 3,downK 31 3],[hop 29 11,downK 31 11]],[hop 29 11,downK 31 11]⟩,
⟨-2,-4,1,14,[[hop 30 20,downKToJ 32 20],pair 0,pair 2,[hop 29 5,downK 31 5],[hop 29 11,downK 31 11]],[hop 29 11 1,downK 31 11 1]⟩,
⟨-2,-4,2,15,[[hop 30 20,downKToJ 32 20],pair 0,pair 1,pair 4,pair 8],pair 0 1⟩,
⟨-2,-4,3,18,[across 34 0,across 34 6,pair 9,[hop 35 17,downK 36 17],[hop 35 18,downK 36 18]],pair 9⟩,
⟨-2,-4,4,16,[[hop 30 16,downKToJ 32 16],[hop 30 22,downKToJ 32 22],pair 2,pair 5,pair 10],pair 2 3⟩,
⟨-2,-4,5,17,[across 31 6,[hop 30 16,downKToJ 32 16],across 34 1,pair 4,pair 10],pair 4 3⟩,
⟨-2,-4,6,15,[pair 7,pair 8,pair 12,[hop 29 3,downK 31 3],[hop 33 5,downK 34 5]],[hop 29 3 1,downK 31 3 1]⟩,
⟨-2,-4,7,16,[pair 6,pair 9,pair 12,[hop 35 14,downK 36 14],[hop 35 15,downK 36 15]],pair 6⟩,
⟨-2,-4,8,15,ray [0, 2, 6, 10, 12],pair 0 2⟩,
⟨-2,-4,9,17,[pair 3,pair 7,pair 11,pair 12,[hop 35 17,downK 36 17]],pair 7 1⟩,
⟨-2,-4,10,16,ray [4, 5, 8, 11, 12],pair 8 3⟩,
⟨-2,-4,11,17,out11B 34 0 1 9 10 12,pair 10 3⟩,
⟨-2,-4,12,16,ray [6, 7, 8, 9, 10, 11],pair 6 2⟩]⟩,
⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,-1,1),(0,1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨0,-2,0,8,tip [1, 2, 8, 16, 24],[.s 24 0]⟩,
⟨0,-2,1,8,[goTo 5 7,[.s 0 0],[.s 2 0],[.s 18 0],[.s 24 0]],[.s 18 2]⟩,
⟨0,-2,2,9,out2A 5 7 0 1 4 8,[.s 0 1]⟩,
⟨0,-2,3,12,[goTo 8 13,goTo 8 19,[.s 9 0],goTo 37 17,goTo 37 18],[.s 9 0]⟩,
⟨0,-2,4,10,out4A 5 3 9 2 5 10,[.s 2 3]⟩,
⟨0,-2,5,11,out5A 33 6 5 3 8 14,[.s 4 3]⟩,
⟨0,-2,6,9,[[.s 7 0],[.s 8 0],[.s 12 0],[.s 16 0],goTo 9 5],[.s 16 1]⟩,
⟨0,-2,7,10,out7A 6 9 12 37 14 15,[.s 6 0]⟩,
⟨0,-2,8,9,tip [0, 2, 6, 10, 12],[.s 0 2]⟩,
⟨0,-2,9,11,out9A 3 7 11 12 37 17,[.s 7 1]⟩,
⟨0,-2,10,10,tip [4, 5, 8, 11, 12],[.s 8 3]⟩,
⟨0,-2,11,11,out11A 8 13 14 9 10 12,[.s 10 3]⟩,
⟨0,-2,12,10,tip [6, 7, 8, 9, 10, 11],[.s 6 2]⟩,
⟨0,-1,0,4,out0A 14 15 21 0 3 11,goTo 0 11⟩,
⟨0,-1,1,4,[goTo 3 20,[.s 13 0],[.s 15 0],goTo 0 5,goTo 0 11],goTo 0 5 2⟩,
⟨0,-1,2,5,out2A 3 20 13 14 17 21,[.s 13 1]⟩,
⟨0,-1,3,8,[[.s 0 0],[.s 6 0],[.s 22 0],goTo 9 4,goTo 9 5],[.s 22 0]⟩,
⟨0,-1,4,6,out4A 3 16 22 15 18 23,[.s 15 3]⟩,
⟨0,-1,5,7,[goTo 5 6,goTo 3 16,[.s 1 0],[.s 17 0],[.s 23 0]],[.s 17 3]⟩,
⟨0,-1,6,5,[[.s 20 0],[.s 21 0],[.s 25 0],goTo 0 3,goTo 11 5],goTo 0 3 1⟩,
⟨0,-1,7,6,out7A 19 22 25 9 1 2,[.s 19 0]⟩,
⟨0,-1,8,5,tip [13, 15, 19, 23, 25],[.s 13 2]⟩,
⟨0,-1,9,7,out9A 16 20 24 25 9 4,[.s 20 1]⟩,
⟨0,-1,10,6,tip [17, 18, 21, 24, 25],[.s 21 3]⟩,
⟨0,-1,11,7,tip [0, 1, 22, 23, 25],[.s 23 3]⟩,
⟨0,-1,12,6,tip [19, 20, 21, 22, 23, 24],[.s 19 2]⟩]⟩,
⟨1,0,-2,0,0,[(1,0,0),(-1,0,0),(0,-1,3)],0,-1,3,2,0,0,0,0,8,0,0,0,
[⟨0,-4,0,16,ray [1, 2, 8, 16, 24],pair 24⟩,
⟨0,-4,1,16,[across 35 20,pair 0,pair 2,pair 18,pair 24],pair 18 2⟩,
⟨0,-4,2,17,out2B 35 20 0 1 4 8,pair 0 1⟩,
⟨0,-4,3,20,[pair 13,pair 19,pair 9,advanceK 37 17,advanceK 37 18],pair 9⟩,
⟨0,-4,4,18,out4B 35 16 22 2 5 10,pair 2 3⟩,
⟨0,-4,5,19,[across 35 6,across 35 16,pair 14,pair 4,pair 10],pair 4 3⟩,
⟨0,-4,6,17,[pair 7,pair 8,pair 12,pair 16,across 37 5],pair 16 1⟩,
⟨0,-4,7,18,[pair 6,pair 9,pair 12,advanceK 37 14,advanceK 37 15],pair 6⟩,
⟨0,-4,8,17,ray [0, 2, 6, 10, 12],pair 0 2⟩,
⟨0,-4,9,19,[pair 3,pair 7,pair 11,pair 12,advanceK 37 17],pair 7 1⟩,
⟨0,-4,10,18,ray [4, 5, 8, 11, 12],pair 8 3⟩,
⟨0,-4,11,19,ray [13, 14, 9, 10, 12],pair 10 3⟩,
⟨0,-4,12,18,ray [6, 7, 8, 9, 10, 11],pair 6 2⟩,
⟨0,-3,0,12,[pair 14,pair 15,pair 21,[hop 7 3,.s 3 0],[hop 7 11,.s 11 0]],[hop 7 11,.s 11 0]⟩,
⟨0,-3,1,12,[[hop 33 7,downK 35 7],pair 13,pair 15,[hop 7 5,.s 5 0],[hop 7 11,.s 11 0]],[hop 7 5 2,.s 5 2]⟩,
⟨0,-3,2,13,[[hop 33 7,downK 35 7],pair 13,pair 14,pair 17,pair 21],pair 13 1⟩,
⟨0,-3,3,16,[pair 0,pair 6,pair 22,across 37 4,across 37 5],pair 22⟩,
⟨0,-3,4,14,[[hop 33 3,downK 35 3],[hop 33 9,downK 35 9],pair 15,pair 18,pair 23],pair 15 3⟩,
⟨0,-3,5,15,[across 35 19,[hop 33 3,downK 35 3],pair 1,pair 17,pair 23],pair 17 3⟩,
⟨0,-3,6,13,[pair 20,pair 21,pair 25,[hop 7 3,.s 3 0],across 37 18],[hop 7 3 1,.s 3 1]⟩,
⟨0,-3,7,14,out7B 19 22 25 37 1 2,pair 19⟩,
⟨0,-3,8,13,ray [13, 15, 19, 23, 25],pair 13 2⟩,
⟨0,-3,9,15,out9B 16 20 24 25 37 4,pair 20 1⟩,
⟨0,-3,10,14,ray [17, 18, 21, 24, 25],pair 21 3⟩,
⟨0,-3,11,15,ray [0, 1, 22, 23, 25],pair 23 3⟩,
⟨0,-3,12,14,ray [19, 20, 21, 22, 23, 24],pair 19 2⟩]⟩,
⟨0,0,0,0,0,[(1,1,0),(-1,-1,0),(1,-1,1),(-1,1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨1,-1,0,7,out0A 1 2 8 11 3 11,[.s 1 1]⟩,
⟨1,-1,1,6,[goTo 7 20,[.s 0 0],[.s 2 0],goTo 11 5,goTo 11 11],goTo 11 5 2⟩,
⟨1,-1,2,7,out2A 7 20 0 1 4 8,goTo 7 20 4⟩,
⟨1,-1,3,11,[goTo 37 13,goTo 37 19,[.s 9 0],goTo 38 4,goTo 38 5],[.s 9 0]⟩,
⟨1,-1,4,8,out4A 7 16 22 2 5 10,goTo 7 22 4⟩,
⟨1,-1,5,9,out5A 7 6 7 16 37 14,goTo 7 16 4⟩,
⟨1,-1,6,9,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 11 3,goTo 11 18],[.s 8 2]⟩,
⟨1,-1,7,10,out7A 6 9 12 38 1 2,[.s 6 0]⟩,
⟨1,-1,8,8,tip [0, 2, 6, 10, 12],[.s 0 2]⟩,
⟨1,-1,9,10,out9A 3 7 11 12 38 4,[.s 12 3]⟩,
⟨1,-1,10,9,tip [4, 5, 8, 11, 12],[.s 4 4]⟩,
⟨1,-1,11,10,out11A 37 13 14 9 10 12,[.s 10 3]⟩,
⟨1,-1,12,9,tip [6, 7, 8, 9, 10, 11],[.s 8 4]⟩]⟩,
⟨1,1,-1,0,0,[(1,1,0),(-1,-1,0),(1,-1,4)],1,-1,4,2,0,0,0,0,7,0,0,0,
[⟨2,-2,0,14,[pair 1,pair 2,pair 8,[hop 38 3,downK 39 3],[hop 38 11,downK 39 11]],pair 1 1⟩,
⟨2,-2,1,13,[turnK 37 20,pair 0,pair 2,[hop 38 5,downK 39 5],[hop 38 11,downK 39 11]],[hop 38 5 2,downK 39 5 2]⟩,
⟨2,-2,2,14,[turnK 37 20,pair 0,pair 1,pair 4,pair 8],turnK 37 20 4⟩,
⟨2,-2,3,18,[[hop 37 13 0 0 0 0 0 0 1,hop 37 13 0 0 0 0 1 0 2],[hop 37 19 0 0 0 0 0 0 1,hop 37 19 0 0 0 0 1 0 2],pair 9,across 39 4,across 39 5],pair 9⟩,
⟨2,-2,4,15,[turnK 37 16,turnK 37 22,pair 2,pair 5,pair 10],turnK 37 22 4⟩,
⟨2,-2,5,16,[turnK 37 6,turnK 37 16,[hop 37 14 0 0 0 0 0 0 1,hop 37 14 0 0 0 0 1 0 2],pair 4,pair 10],turnK 37 16 4⟩,
⟨2,-2,6,16,[pair 7,pair 8,pair 12,[hop 38 3,downK 39 3],[hop 40 5,downK 41 5]],pair 8 2⟩,
⟨2,-2,7,17,out7B 6 9 12 39 1 2,pair 6⟩,
⟨2,-2,8,15,ray [0, 2, 6, 10, 12],pair 0 2⟩,
⟨2,-2,9,17,out9B 3 7 11 12 39 4,pair 12 3⟩,
⟨2,-2,10,16,ray [4, 5, 8, 11, 12],pair 4 4⟩,
⟨2,-2,11,17,[[hop 37 13 0 0 0 0 0 0 1,hop 37 13 0 0 0 0 1 0 2],[hop 37 14 0 0 0 0 0 0 1,hop 37 14 0 0 0 0 1 0 2],pair 9,pair 10,pair 12],pair 10 3⟩,
⟨2,-2,12,16,ray [6, 7, 8, 9, 10, 11],pair 8 4⟩]⟩,
⟨0,0,0,0,0,[(0,1,0),(0,-1,0),(1,0,1),(-1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨1,0,0,4,out0A 1 2 8 15 3 11,[.s 1 1]⟩,
⟨1,0,1,3,[goTo 0 7,[.s 0 0],[.s 2 0],goTo 15 5,goTo 15 11],goTo 15 5 2⟩,
⟨1,0,2,4,out2A 0 7 0 1 4 8,goTo 0 7 4⟩,
⟨1,0,3,8,[goTo 9 0,goTo 9 6,[.s 9 0],[.s 17 0],[.s 18 0]],goTo 9 0 3⟩,
⟨1,0,4,4,out4A 0 3 9 2 5 10,goTo 0 9 4⟩,
⟨1,0,5,5,out5A 7 19 0 3 9 1,goTo 0 3 4⟩,
⟨1,0,6,6,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 15 3,goTo 13 5],[.s 8 2]⟩,
⟨1,0,7,7,tip [6, 9, 12, 14, 15],[.s 6 0]⟩,
⟨1,0,8,5,tip [0, 2, 6, 10, 12],[.s 0 2]⟩,
⟨1,0,9,7,tip [3, 7, 11, 12, 17],[.s 11 2]⟩,
⟨1,0,10,5,tip [4, 5, 8, 11, 12],[.s 4 4]⟩,
⟨1,0,11,6,out11A 9 0 1 9 10 12,[.s 10 3]⟩,
⟨1,0,12,6,tip [6, 7, 8, 9, 10, 11],[.s 8 4]⟩,
⟨2,0,0,8,out0A 14 15 21 13 3 11,[.s 14 1]⟩,
⟨2,0,1,7,[[.s 7 0],[.s 13 0],[.s 15 0],goTo 13 5,goTo 13 11],goTo 13 5 2⟩,
⟨2,0,2,8,tip [7, 13, 14, 17, 21],[.s 7 4]⟩,
⟨2,0,3,12,[goTo 38 0,goTo 38 6,[.s 22 0],goTo 12 4,goTo 12 5],goTo 38 0 3⟩,
⟨2,0,4,8,tip [3, 9, 15, 18, 23],[.s 9 4]⟩,
⟨2,0,5,9,[goTo 9 6,[.s 3 0],goTo 38 1,[.s 17 0],[.s 23 0]],[.s 3 4]⟩,
⟨2,0,6,10,[[.s 20 0],[.s 21 0],[.s 25 0],goTo 13 3,goTo 42 5],[.s 21 2]⟩,
⟨2,0,7,11,out7A 19 22 25 12 1 2,[.s 19 0]⟩,
⟨2,0,8,9,tip [13, 15, 19, 23, 25],[.s 13 2]⟩,
⟨2,0,9,11,out9A 16 20 24 25 12 4,[.s 24 2]⟩,
⟨2,0,10,9,tip [17, 18, 21, 24, 25],[.s 17 4]⟩,
⟨2,0,11,10,out11A 38 0 1 22 23 25,[.s 23 3]⟩,
⟨2,0,12,10,tip [19, 20, 21, 22, 23, 24],[.s 21 4]⟩]⟩,
⟨1,2,0,0,0,[(0,1,0),(0,-1,0),(1,0,3)],1,0,3,2,0,0,0,0,8,0,0,0,
[⟨3,0,0,12,out0B 1 2 8 42 3 11,pair 1 1⟩,
⟨3,0,1,11,[[hop 11 20,.s 20 0],pair 0,pair 2,across 42 5,across 42 11],across 42 5 2⟩,
⟨3,0,2,12,[[hop 11 20,.s 20 0],pair 0,pair 1,pair 4,pair 8],[hop 11 20 4,.s 20 4]⟩,
⟨3,0,3,16,[across 40 0,across 40 6,pair 9,pair 17,pair 18],across 40 0 3⟩,
⟨3,0,4,12,[[hop 11 16,.s 16 0],[hop 11 22,.s 22 0],pair 2,pair 5,pair 10],[hop 11 22 4,.s 22 4]⟩,
⟨3,0,5,13,[[hop 38 6,downK 40 19],[hop 11 16,.s 16 0],across 40 1,pair 4,pair 10],[hop 11 16 4,.s 16 4]⟩,
⟨3,0,6,14,[pair 7,pair 8,pair 12,across 42 3,across 42 18],pair 8 2⟩,
⟨3,0,7,15,ray [6, 9, 12, 14, 15],pair 6⟩,
⟨3,0,8,13,ray [0, 2, 6, 10, 12],pair 0 2⟩,
⟨3,0,9,15,ray [3, 7, 11, 12, 17],pair 11 2⟩,
⟨3,0,10,13,ray [4, 5, 8, 11, 12],pair 4 4⟩,
⟨3,0,11,14,out11B 40 0 1 9 10 12,pair 10 3⟩,
⟨3,0,12,14,ray [6, 7, 8, 9, 10, 11],pair 8 4⟩,
⟨4,0,0,16,out0B 14 15 21 42 16 24,pair 14 1⟩,
⟨4,0,1,15,[pair 7,pair 13,pair 15,across 42 18,across 42 24],across 42 18 2⟩,
⟨4,0,2,16,ray [7, 13, 14, 17, 21],pair 7 4⟩,
⟨4,0,3,20,[across 40 13,across 40 19,pair 22,pair 4,pair 5],across 40 13 3⟩,
⟨4,0,4,16,ray [3, 9, 15, 18, 23],pair 9 4⟩,
⟨4,0,5,17,[across 40 6,pair 3,across 40 14,pair 17,pair 23],pair 3 4⟩,
⟨4,0,6,18,[pair 20,pair 21,pair 25,across 42 16,advanceK 42 5],pair 21 2⟩,
⟨4,0,7,19,ray [19, 22, 25, 1, 2],pair 19⟩,
⟨4,0,8,17,ray [13, 15, 19, 23, 25],pair 13 2⟩,
⟨4,0,9,19,ray [16, 20, 24, 25, 4],pair 24 2⟩,
⟨4,0,10,17,ray [17, 18, 21, 24, 25],pair 17 4⟩,
⟨4,0,11,18,out11B 40 13 14 22 23 25,pair 23 3⟩,
⟨4,0,12,18,ray [19, 20, 21, 22, 23, 24],pair 21 4⟩]⟩,
⟨0,0,0,0,0,[(-1,2,0),(1,-2,0),(2,1,1),(-2,-1,-5)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨2,1,0,7,out0A 1 2 8 15 16 24,[.s 1 1]⟩,
⟨2,1,1,6,[goTo 15 7,[.s 0 0],[.s 2 0],goTo 15 18,goTo 15 24],goTo 15 7 3⟩,
⟨2,1,2,6,out2A 15 7 0 1 4 8,goTo 15 7 4⟩,
⟨2,1,3,9,[goTo 11 13,goTo 11 19,[.s 9 0],goTo 42 4,goTo 42 5],goTo 11 13 3⟩,
⟨2,1,4,6,out4A 15 3 9 2 5 10,goTo 15 3 3⟩,
⟨2,1,5,6,out5A 11 6 15 3 11 14,goTo 15 3 4⟩,
⟨2,1,6,8,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 15 16,goTo 43 5],[.s 8 2]⟩,
⟨2,1,7,9,out7A 6 9 12 42 1 2,[.s 6 0]⟩,
⟨2,1,8,7,tip [0, 2, 6, 10, 12],[.s 2 4]⟩,
⟨2,1,9,9,out9A 3 7 11 12 42 4,[.s 11 2]⟩,
⟨2,1,10,7,tip [4, 5, 8, 11, 12],[.s 4 4]⟩,
⟨2,1,11,8,out11A 11 13 14 9 10 12,goTo 11 14 4⟩,
⟨2,1,12,8,tip [6, 7, 8, 9, 10, 11],[.s 8 4]⟩]⟩,
⟨1,2,1,0,0,[(-1,2,0),(1,-2,0),(2,1,10)],2,1,10,5,0,0,0,0,7,0,0,0,
[⟨4,2,0,14,[pair 1,pair 2,pair 8,[hop 45 3,downK 46 3],[hop 45 11,downK 46 11]],pair 1 1⟩,
⟨4,2,1,13,[[hop 43 7,downK 44 7],pair 0,pair 2,[hop 45 5,downK 46 5],[hop 45 11,downK 46 11]],[hop 43 7 3,downK 44 7 3]⟩,
⟨4,2,2,13,[[hop 43 7,downK 44 7],pair 0,pair 1,pair 4,pair 8],[hop 43 7 4,downK 44 7 4]⟩,
⟨4,2,3,16,[turnK 42 13,turnK 42 19,pair 9,[hop 42 4 0 0 0 0 0 0 1,hop 42 4 0 0 0 0 1 0 2],[hop 42 5 0 0 0 0 0 0 1,hop 42 5 0 0 0 0 1 0 2]],turnK 42 13 3⟩,
⟨4,2,4,13,[[hop 43 3,downK 44 3],[hop 43 9,downK 44 9],pair 2,pair 5,pair 10],[hop 43 3 3,downK 44 3 3]⟩,
⟨4,2,5,13,[turnK 42 6,[hop 43 3,downK 44 3],turnK 42 14,pair 4,pair 10],turnK 42 6 4⟩,
⟨4,2,6,15,[pair 7,pair 8,pair 12,[hop 45 3,downK 46 3],across 44 5],pair 8 2⟩,
⟨4,2,7,16,[pair 6,pair 9,pair 12,[hop 42 1 0 0 0 0 0 0 1,hop 42 1 0 0 0 0 1 0 2],[hop 42 2 0 0 0 0 0 0 1,hop 42 2 0 0 0 0 1 0 2]],pair 6⟩,
⟨4,2,8,14,ray [0, 2, 6, 10, 12],pair 2 4⟩,
⟨4,2,9,16,[pair 3,pair 7,pair 11,pair 12,[hop 42 4 0 0 0 0 0 0 1,hop 42 4 0 0 0 0 1 0 2]],pair 11 2⟩,
⟨4,2,10,14,ray [4, 5, 8, 11, 12],pair 4 4⟩,
⟨4,2,11,15,[turnK 42 13,turnK 42 14,pair 9,pair 10,pair 12],turnK 42 14 4⟩,
⟨4,2,12,15,ray [6, 7, 8, 9, 10, 11],pair 8 4⟩]⟩,
⟨0,0,0,0,0,[(-1,1,0),(1,-1,0),(1,1,1),(-1,-1,-4)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨1,1,0,4,out0A 1 2 8 17 3 11,[.s 2 1]⟩,
⟨1,1,1,4,[goTo 19 7,[.s 0 0],[.s 2 0],goTo 17 5,goTo 17 11],goTo 19 7 3⟩,
⟨1,1,2,3,out2A 19 7 0 1 4 8,[.s 4 2]⟩,
⟨1,1,3,5,[goTo 11 0,goTo 11 6,[.s 9 0],goTo 13 4,goTo 13 5],goTo 11 0 3⟩,
⟨1,1,4,2,out4A 19 3 9 2 5 10,goTo 19 3 3⟩,
⟨1,1,5,2,out5A 0 6 19 3 11 1,goTo 19 3 4⟩,
⟨1,1,6,5,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 17 3,[.s 18 0]],[.s 8 2]⟩,
⟨1,1,7,5,out7A 6 9 12 13 1 2,[.s 12 1]⟩,
⟨1,1,8,4,tip [0, 2, 6, 10, 12],[.s 2 4]⟩,
⟨1,1,9,5,out9A 3 7 11 12 13 4,[.s 11 2]⟩,
⟨1,1,10,3,tip [4, 5, 8, 11, 12],[.s 4 4]⟩,
⟨1,1,11,4,out11A 11 0 1 9 10 12,goTo 11 1 4⟩,
⟨1,1,12,4,tip [6, 7, 8, 9, 10, 11],[.s 10 4]⟩,
⟨2,2,0,8,out0A 14 15 21 47 3 11,[.s 15 1]⟩,
⟨2,2,1,8,[goTo 17 7,[.s 13 0],[.s 15 0],goTo 47 5,goTo 47 11],goTo 17 7 3⟩,
⟨2,2,2,7,out2A 17 7 13 14 17 21,[.s 17 2]⟩,
⟨2,2,3,8,[goTo 13 0,goTo 13 6,[.s 22 0],goTo 43 4,goTo 43 5],goTo 13 0 3⟩,
⟨2,2,4,6,out4A 17 3 9 15 18 23,goTo 17 3 3⟩,
⟨2,2,5,6,[[.s 6 0],goTo 17 3,goTo 13 1,[.s 17 0],[.s 23 0]],[.s 6 4]⟩,
⟨2,2,6,9,[[.s 20 0],[.s 21 0],[.s 25 0],goTo 47 3,goTo 16 5],[.s 21 2]⟩,
⟨2,2,7,9,out7A 19 22 25 43 1 2,[.s 22 1]⟩,
⟨2,2,8,8,tip [13, 15, 19, 23, 25],[.s 15 4]⟩,
⟨2,2,9,8,out9A 16 20 24 25 43 4,[.s 24 2]⟩,
⟨2,2,10,7,tip [17, 18, 21, 24, 25],[.s 17 4]⟩,
⟨2,2,11,7,out11A 13 0 1 22 23 25,goTo 13 1 4⟩,
⟨2,2,12,8,tip [19, 20, 21, 22, 23, 24],[.s 23 4]⟩]⟩,
⟨1,2,2,0,0,[(-1,1,0),(1,-1,0),(1,1,6)],1,1,6,4,0,0,0,0,8,0,0,0,
[⟨3,3,0,12,out0B 1 2 8 47 16 24,pair 2 1⟩,
⟨3,3,1,12,[across 47 7,pair 0,pair 2,across 47 18,across 47 24],across 47 7 3⟩,
⟨3,3,2,11,out2B 47 7 0 1 4 8,pair 4 2⟩,
⟨3,3,3,12,[[hop 43 0,downK 45 13],[hop 43 6,downK 45 19],pair 9,across 45 4,across 45 5],[hop 43 0 3,downK 45 13 3]⟩,
⟨3,3,4,10,out4B 47 3 9 2 5 10,across 47 3 3⟩,
⟨3,3,5,10,[[hop 15 19,.s 19 0],across 47 3,[hop 43 1,downK 45 14],pair 4,pair 10],[hop 15 19 4,.s 19 4]⟩,
⟨3,3,6,13,[pair 7,pair 8,pair 12,across 47 16,pair 18],pair 8 2⟩,
⟨3,3,7,13,out7B 6 9 12 45 1 2,pair 9 1⟩,
⟨3,3,8,12,ray [0, 2, 6, 10, 12],pair 2 4⟩,
⟨3,3,9,12,out9B 3 7 11 12 45 4,pair 11 2⟩,
⟨3,3,10,11,ray [4, 5, 8, 11, 12],pair 4 4⟩,
⟨3,3,11,11,[[hop 43 0,downK 45 13],[hop 43 1,downK 45 14],pair 9,pair 10,pair 12],[hop 43 1 4,downK 45 14 4]⟩,
⟨3,3,12,12,ray [6, 7, 8, 9, 10, 11],pair 10 4⟩,
⟨4,4,0,16,[pair 14,pair 15,pair 21,advanceK 47 3,advanceK 47 11],pair 15 1⟩,
⟨4,4,1,16,[across 47 20,pair 13,pair 15,advanceK 47 5,advanceK 47 11],across 47 20 3⟩,
⟨4,4,2,15,out2B 47 20 13 14 17 21,pair 17 2⟩,
⟨4,4,3,16,[across 45 0,across 45 6,pair 22,across 45 17,across 45 18],across 45 0 3⟩,
⟨4,4,4,14,out4B 47 16 22 15 18 23,across 47 16 3⟩,
⟨4,4,5,14,[pair 6,across 47 16,across 45 1,pair 17,pair 23],pair 6 4⟩,
⟨4,4,6,17,[pair 20,pair 21,pair 25,advanceK 47 3,pair 5],pair 21 2⟩,
⟨4,4,7,17,out7B 19 22 25 45 14 15,pair 22 1⟩,
⟨4,4,8,16,ray [13, 15, 19, 23, 25],pair 15 4⟩,
⟨4,4,9,16,out9B 16 20 24 25 45 17,pair 24 2⟩,
⟨4,4,10,15,ray [17, 18, 21, 24, 25],pair 17 4⟩,
⟨4,4,11,15,out11B 45 0 1 22 23 25,across 45 1 4⟩,
⟨4,4,12,16,ray [19, 20, 21, 22, 23, 24],pair 23 4⟩]⟩,
⟨0,0,0,0,0,[(-2,1,0),(2,-1,0),(1,2,1),(-1,-2,-5)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨1,2,0,7,out0A 1 2 8 48 3 11,[.s 2 1]⟩,
⟨1,2,1,7,[goTo 19 20,[.s 0 0],[.s 2 0],goTo 48 5,goTo 48 11],goTo 19 20 3⟩,
⟨1,2,2,6,out2A 19 20 0 1 4 8,[.s 4 2]⟩,
⟨1,2,3,5,[goTo 15 0,goTo 15 6,[.s 9 0],goTo 15 17,goTo 15 18],goTo 15 0 3⟩,
⟨1,2,4,5,out4A 19 16 22 2 5 10,goTo 19 16 3⟩,
⟨1,2,5,4,out5A 19 6 19 16 15 1,goTo 19 6 4⟩,
⟨1,2,6,7,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 48 3,goTo 47 5],[.s 8 2]⟩,
⟨1,2,7,7,out7A 6 9 12 15 14 15,[.s 9 1]⟩,
⟨1,2,8,6,tip [0, 2, 6, 10, 12],[.s 10 2]⟩,
⟨1,2,9,6,out9A 3 7 11 12 15 17,[.s 3 2]⟩,
⟨1,2,10,5,tip [4, 5, 8, 11, 12],[.s 5 4]⟩,
⟨1,2,11,5,out11A 15 0 1 9 10 12,goTo 15 0 4⟩,
⟨1,2,12,6,tip [6, 7, 8, 9, 10, 11],[.s 10 4]⟩]⟩,
⟨1,1,2,0,0,[(-2,1,0),(2,-1,0),(1,2,10)],1,2,10,5,0,0,0,0,7,0,0,0,
[⟨2,4,0,14,out0B 1 2 8 49 3 11,pair 2 1⟩,
⟨2,4,1,14,[[hop 50 7,downK 51 7],pair 0,pair 2,across 49 5,across 49 11],[hop 50 7 3,downK 51 7 3]⟩,
⟨2,4,2,13,[[hop 50 7,downK 51 7],pair 0,pair 1,pair 4,pair 8],pair 4 2⟩,
⟨2,4,3,12,[turnK 47 0,turnK 47 6,pair 9,turnK 47 17,turnK 47 18],turnK 47 0 3⟩,
⟨2,4,4,12,[[hop 50 3,downK 51 3],[hop 50 9,downK 51 9],pair 2,pair 5,pair 10],[hop 50 3 3,downK 51 3 3]⟩,
⟨2,4,5,11,[[hop 48 6,downK 49 6],[hop 50 3,downK 51 3],turnK 47 1,pair 4,pair 10],[hop 48 6 4,downK 49 6 4]⟩,
⟨2,4,6,14,[pair 7,pair 8,pair 12,across 49 3,[hop 47 5 0 0 0 0 0 0 1,hop 47 5 0 0 0 0 1 0 2]],pair 8 2⟩,
⟨2,4,7,14,[pair 6,pair 9,pair 12,turnK 47 14,turnK 47 15],pair 9 1⟩,
⟨2,4,8,13,ray [0, 2, 6, 10, 12],pair 10 2⟩,
⟨2,4,9,13,[pair 3,pair 7,pair 11,pair 12,turnK 47 17],pair 3 2⟩,
⟨2,4,10,12,ray [4, 5, 8, 11, 12],pair 5 4⟩,
⟨2,4,11,12,[turnK 47 0,turnK 47 1,pair 9,pair 10,pair 12],turnK 47 0 4⟩,
⟨2,4,12,13,ray [6, 7, 8, 9, 10, 11],pair 10 4⟩]⟩,
⟨0,0,0,0,0,[(-1,0,0),(1,0,0),(0,1,1),(0,-1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨0,1,0,4,tip [1, 2, 8, 16, 24],[.s 8 0]⟩,
⟨0,1,1,5,[goTo 21 7,[.s 0 0],[.s 2 0],[.s 18 0],[.s 24 0]],[.s 0 0]⟩,
⟨0,1,2,4,out2A 21 7 0 1 4 8,[.s 4 2]⟩,
⟨0,1,3,1,[goTo 0 0,goTo 0 6,[.s 9 0],goTo 15 4,goTo 15 5],goTo 0 0 3⟩,
⟨0,1,4,3,out4A 21 3 9 2 5 10,[.s 5 3]⟩,
⟨0,1,5,2,out5A 23 19 21 3 0 1,goTo 0 1 3⟩,
⟨0,1,6,3,[[.s 7 0],[.s 8 0],[.s 12 0],[.s 16 0],goTo 17 5],[.s 12 0]⟩,
⟨0,1,7,3,out7A 6 9 12 15 1 2,[.s 9 1]⟩,
⟨0,1,8,3,tip [0, 2, 6, 10, 12],[.s 10 2]⟩,
⟨0,1,9,2,out9A 3 7 11 12 15 4,[.s 3 2]⟩,
⟨0,1,10,2,tip [4, 5, 8, 11, 12],[.s 11 3]⟩,
⟨0,1,11,1,out11A 0 0 1 9 10 12,goTo 0 0 4⟩,
⟨0,1,12,2,tip [6, 7, 8, 9, 10, 11],[.s 11 4]⟩,
⟨0,2,0,8,out0A 14 15 21 20 3 11,[.s 21 0]⟩,
⟨0,2,1,9,[goTo 52 7,[.s 13 0],[.s 15 0],goTo 20 5,goTo 20 11],[.s 13 0]⟩,
⟨0,2,2,8,out2A 52 7 13 14 17 21,[.s 17 2]⟩,
⟨0,2,3,4,[[.s 0 0],[.s 6 0],[.s 22 0],goTo 17 4,goTo 17 5],[.s 6 3]⟩,
⟨0,2,4,7,out4A 52 3 9 15 18 23,[.s 18 3]⟩,
⟨0,2,5,6,[goTo 21 6,goTo 52 3,[.s 1 0],[.s 17 0],[.s 23 0]],[.s 1 3]⟩,
⟨0,2,6,7,[[.s 20 0],[.s 21 0],[.s 25 0],goTo 20 3,goTo 48 5],[.s 20 0]⟩,
⟨0,2,7,6,out7A 19 22 25 17 1 2,[.s 22 1]⟩,
⟨0,2,8,7,tip [13, 15, 19, 23, 25],[.s 23 2]⟩,
⟨0,2,9,5,out9A 16 20 24 25 17 4,[.s 16 2]⟩,
⟨0,2,10,6,tip [17, 18, 21, 24, 25],[.s 24 3]⟩,
⟨0,2,11,5,tip [0, 1, 22, 23, 25],[.s 0 4]⟩,
⟨0,2,12,6,tip [19, 20, 21, 22, 23, 24],[.s 22 3]⟩]⟩,
⟨1,0,2,0,0,[(-1,0,0),(1,0,0),(0,1,3)],0,1,3,2,0,0,0,0,8,0,0,0,
[⟨0,3,0,12,ray [1, 2, 8, 16, 24],pair 8⟩,
⟨0,3,1,13,[across 52 20,pair 0,pair 2,pair 18,pair 24],pair 0⟩,
⟨0,3,2,12,out2B 52 20 0 1 4 8,pair 4 2⟩,
⟨0,3,3,8,[[hop 19 13,.s 13 0],[hop 19 19,.s 19 0],pair 9,[hop 48 4,downK 50 17],[hop 48 5,downK 50 18]],[hop 19 19 3,.s 19 3]⟩,
⟨0,3,4,11,out4B 52 16 22 2 5 10,pair 5 3⟩,
⟨0,3,5,10,[across 52 6,across 52 16,[hop 19 14,.s 14 0],pair 4,pair 10],[hop 19 14 3,.s 14 3]⟩,
⟨0,3,6,11,[pair 7,pair 8,pair 12,pair 16,across 50 5],pair 7⟩,
⟨0,3,7,10,[pair 6,pair 9,pair 12,[hop 48 1,downK 50 14],[hop 48 2,downK 50 15]],pair 9 1⟩,
⟨0,3,8,11,ray [0, 2, 6, 10, 12],pair 10 2⟩,
⟨0,3,9,9,[pair 3,pair 7,pair 11,pair 12,[hop 48 4,downK 50 17]],pair 3 2⟩,
⟨0,3,10,10,ray [4, 5, 8, 11, 12],pair 11 3⟩,
⟨0,3,11,9,[[hop 19 13,.s 13 0],[hop 19 14,.s 14 0],pair 9,pair 10,pair 12],[hop 19 13 4,.s 13 4]⟩,
⟨0,3,12,10,ray [6, 7, 8, 9, 10, 11],pair 9 3⟩,
⟨0,4,0,16,ray [14, 15, 21, 3, 11],pair 21⟩,
⟨0,4,1,17,[advanceK 52 7,pair 13,pair 15,pair 5,pair 11],pair 13⟩,
⟨0,4,2,16,[advanceK 52 7,pair 13,pair 14,pair 17,pair 21],pair 17 2⟩,
⟨0,4,3,12,[pair 0,pair 6,pair 22,across 50 4,across 50 5],pair 6 3⟩,
⟨0,4,4,15,[advanceK 52 3,advanceK 52 9,pair 15,pair 18,pair 23],pair 18 3⟩,
⟨0,4,5,14,[across 52 19,advanceK 52 3,pair 1,pair 17,pair 23],pair 1 3⟩,
⟨0,4,6,15,[pair 20,pair 21,pair 25,pair 3,across 50 18],pair 20⟩,
⟨0,4,7,14,out7B 19 22 25 50 1 2,pair 22 1⟩,
⟨0,4,8,15,ray [13, 15, 19, 23, 25],pair 23 2⟩,
⟨0,4,9,13,out9B 16 20 24 25 50 4,pair 16 2⟩,
⟨0,4,10,14,ray [17, 18, 21, 24, 25],pair 24 3⟩,
⟨0,4,11,13,ray [0, 1, 22, 23, 25],pair 0 4⟩,
⟨0,4,12,14,ray [19, 20, 21, 22, 23, 24],pair 22 3⟩]⟩,
⟨0,0,0,0,0,[(-1,-1,0),(1,1,0),(-1,1,1),(1,-1,-2)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-1,1,0,7,out0A 1 2 8 52 3 11,[.s 8 0]⟩,
⟨-1,1,1,8,[goTo 53 7,[.s 0 0],[.s 2 0],goTo 52 5,goTo 52 11],[.s 0 0]⟩,
⟨-1,1,2,7,out2A 53 7 0 1 4 8,[.s 8 1]⟩,
⟨-1,1,3,3,[goTo 23 13,goTo 23 19,[.s 9 0],goTo 19 4,goTo 19 5],goTo 19 5 1⟩,
⟨-1,1,4,7,out4A 53 3 9 2 5 10,[.s 5 3]⟩,
⟨-1,1,5,6,out5A 23 6 53 3 23 14,goTo 23 14 3⟩,
⟨-1,1,6,6,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 52 3,goTo 19 18],[.s 7 0]⟩,
⟨-1,1,7,5,out7A 6 9 12 19 1 2,[.s 9 1]⟩,
⟨-1,1,8,6,tip [0, 2, 6, 10, 12],[.s 12 2]⟩,
⟨-1,1,9,4,out9A 3 7 11 12 19 4,[.s 3 2]⟩,
⟨-1,1,10,6,tip [4, 5, 8, 11, 12],[.s 11 3]⟩,
⟨-1,1,11,5,out11A 23 13 14 9 10 12,goTo 23 13 4⟩,
⟨-1,1,12,5,tip [6, 7, 8, 9, 10, 11],[.s 9 3]⟩]⟩,
⟨1,-1,1,0,0,[(-1,-1,0),(1,1,0),(-1,1,4)],-1,1,4,2,0,0,0,0,7,0,0,0,
[⟨-2,2,0,14,[pair 1,pair 2,pair 8,[hop 52 3 0 0 0 0 0 0 1,hop 52 3 0 0 0 0 1 0 2],[hop 52 11 0 0 0 0 0 0 1,hop 52 11 0 0 0 0 1 0 2]],pair 8⟩,
⟨-2,2,1,15,[across 54 7,pair 0,pair 2,[hop 52 5 0 0 0 0 0 0 1,hop 52 5 0 0 0 0 1 0 2],[hop 52 11 0 0 0 0 0 0 1,hop 52 11 0 0 0 0 1 0 2]],pair 0⟩,
⟨-2,2,2,14,out2B 54 7 0 1 4 8,pair 8 1⟩,
⟨-2,2,3,10,[[hop 53 0,downK 54 0],[hop 53 6,downK 54 6],pair 9,turnK 52 4,turnK 52 5],[hop 53 6 3,downK 54 6 3]⟩,
⟨-2,2,4,14,out4B 54 3 9 2 5 10,pair 5 3⟩,
⟨-2,2,5,13,[[hop 55 19,downK 56 19],across 54 3,[hop 53 1,downK 54 1],pair 4,pair 10],[hop 53 1 3,downK 54 1 3]⟩,
⟨-2,2,6,13,[pair 7,pair 8,pair 12,[hop 52 3 0 0 0 0 0 0 1,hop 52 3 0 0 0 0 1 0 2],turnK 52 18],pair 7⟩,
⟨-2,2,7,12,[pair 6,pair 9,pair 12,turnK 52 1,turnK 52 2],pair 9 1⟩,
⟨-2,2,8,13,ray [0, 2, 6, 10, 12],pair 12 2⟩,
⟨-2,2,9,11,[pair 3,pair 7,pair 11,pair 12,turnK 52 4],pair 3 2⟩,
⟨-2,2,10,13,ray [4, 5, 8, 11, 12],pair 11 3⟩,
⟨-2,2,11,12,[[hop 53 0,downK 54 0],[hop 53 1,downK 54 1],pair 9,pair 10,pair 12],[hop 53 0 4,downK 54 0 4]⟩,
⟨-2,2,12,12,ray [6, 7, 8, 9, 10, 11],pair 9 3⟩]⟩,
⟨0,0,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1),(1,0,-2)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-2,0,0,8,out0A 1 2 8 53 3 11,goTo 53 3⟩,
⟨-2,0,1,9,[goTo 24 20,[.s 0 0],[.s 2 0],goTo 53 5,goTo 53 11],[.s 0 0]⟩,
⟨-2,0,2,9,out2A 24 20 0 1 4 8,[.s 0 1]⟩,
⟨-2,0,3,6,[goTo 1 0,goTo 1 6,[.s 9 0],[.s 17 0],[.s 18 0]],[.s 17 0]⟩,
⟨-2,0,4,9,out4A 24 16 22 2 5 10,[.s 10 0]⟩,
⟨-2,0,5,9,out5A 57 6 24 16 1 1,goTo 1 1 3⟩,
⟨-2,0,6,7,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 53 3,goTo 21 5],[.s 7 0]⟩,
⟨-2,0,7,6,tip [6, 9, 12, 14, 15],[.s 14 0]⟩,
⟨-2,0,8,8,tip [0, 2, 6, 10, 12],[.s 6 1]⟩,
⟨-2,0,9,6,tip [3, 7, 11, 12, 17],[.s 17 1]⟩,
⟨-2,0,10,8,tip [4, 5, 8, 11, 12],[.s 11 3]⟩,
⟨-2,0,11,7,out11A 1 0 1 9 10 12,[.s 9 2]⟩,
⟨-2,0,12,7,tip [6, 7, 8, 9, 10, 11],[.s 7 2]⟩,
⟨-1,0,0,4,out0A 14 15 21 21 3 11,goTo 21 3⟩,
⟨-1,0,1,5,[[.s 7 0],[.s 13 0],[.s 15 0],goTo 21 5,goTo 21 11],[.s 13 0]⟩,
⟨-1,0,2,5,tip [7, 13, 14, 17, 21],[.s 13 1]⟩,
⟨-1,0,3,3,[goTo 3 13,goTo 3 19,[.s 22 0],goTo 0 4,goTo 0 5],goTo 0 4⟩,
⟨-1,0,4,5,tip [3, 9, 15, 18, 23],[.s 23 0]⟩,
⟨-1,0,5,5,[goTo 1 6,[.s 3 0],goTo 3 14,[.s 17 0],[.s 23 0]],[.s 23 1]⟩,
⟨-1,0,6,3,[[.s 20 0],[.s 21 0],[.s 25 0],goTo 21 3,goTo 19 5],[.s 20 0]⟩,
⟨-1,0,7,2,out7A 19 22 25 0 1 2,goTo 0 1⟩,
⟨-1,0,8,4,tip [13, 15, 19, 23, 25],[.s 19 1]⟩,
⟨-1,0,9,3,out9A 16 20 24 25 0 4,[.s 20 1]⟩,
⟨-1,0,10,4,tip [17, 18, 21, 24, 25],[.s 25 4]⟩,
⟨-1,0,11,4,out11A 3 13 14 22 23 25,[.s 22 2]⟩,
⟨-1,0,12,3,tip [19, 20, 21, 22, 23, 24],[.s 20 2]⟩]⟩,
⟨1,-2,0,0,0,[(0,-1,0),(0,1,0),(-1,0,3)],-1,0,3,2,0,0,0,0,8,0,0,0,
[⟨-4,0,0,16,out0B 1 2 8 55 3 11,across 55 3⟩,
⟨-4,0,1,17,[pair 20,pair 0,pair 2,across 55 5,across 55 11],pair 0⟩,
⟨-4,0,2,17,ray [20, 0, 1, 4, 8],pair 0 1⟩,
⟨-4,0,3,14,[across 58 13,across 58 19,pair 9,pair 17,pair 18],pair 17⟩,
⟨-4,0,4,17,ray [16, 22, 2, 5, 10],pair 10⟩,
⟨-4,0,5,17,[across 58 6,pair 16,across 58 14,pair 4,pair 10],across 58 14 3⟩,
⟨-4,0,6,15,[pair 7,pair 8,pair 12,across 55 3,across 55 18],pair 7⟩,
⟨-4,0,7,14,ray [6, 9, 12, 14, 15],pair 14⟩,
⟨-4,0,8,16,ray [0, 2, 6, 10, 12],pair 6 1⟩,
⟨-4,0,9,14,ray [3, 7, 11, 12, 17],pair 17 1⟩,
⟨-4,0,10,16,ray [4, 5, 8, 11, 12],pair 11 3⟩,
⟨-4,0,11,15,out11B 58 13 14 9 10 12,pair 9 2⟩,
⟨-4,0,12,15,ray [6, 7, 8, 9, 10, 11],pair 7 2⟩,
⟨-3,0,0,12,out0B 14 15 21 55 16 24,across 55 16⟩,
⟨-3,0,1,13,[pair 7,pair 13,pair 15,across 55 18,across 55 24],pair 13⟩,
⟨-3,0,2,13,ray [7, 13, 14, 17, 21],pair 13 1⟩,
⟨-3,0,3,10,[[hop 57 0,downK 58 0],[hop 57 6,downK 58 6],pair 22,[hop 23 4,.s 4 0],[hop 23 5,.s 5 0]],[hop 23 4,.s 4 0]⟩,
⟨-3,0,4,13,ray [3, 9, 15, 18, 23],pair 23⟩,
⟨-3,0,5,13,[across 58 19,pair 3,[hop 57 1,downK 58 1],pair 17,pair 23],[hop 57 1 3,downK 58 1 3]⟩,
⟨-3,0,6,11,[pair 20,pair 21,pair 25,across 55 16,[hop 53 5,downK 55 5]],pair 20⟩,
⟨-3,0,7,10,[pair 19,pair 22,pair 25,[hop 23 1,.s 1 0],[hop 23 2,.s 2 0]],[hop 23 1,.s 1 0]⟩,
⟨-3,0,8,12,ray [13, 15, 19, 23, 25],pair 19 1⟩,
⟨-3,0,9,10,[pair 16,pair 20,pair 24,pair 25,[hop 23 4,.s 4 0]],[hop 23 4 1,.s 4 1]⟩,
⟨-3,0,10,12,ray [17, 18, 21, 24, 25],pair 24 3⟩,
⟨-3,0,11,11,[[hop 57 0,downK 58 0],[hop 57 1,downK 58 1],pair 22,pair 23,pair 25],pair 22 2⟩,
⟨-3,0,12,11,ray [19, 20, 21, 22, 23, 24],pair 20 2⟩]⟩,
⟨0,0,0,0,0,[(-2,2,1),(1,-2,1),(2,-2,-2),(-1,2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-3,-2,0,11,out0A 1 2 8 57 3 11,goTo 57 3⟩,
⟨-3,-2,1,12,[goTo 2 7,[.s 0 0],[.s 2 0],goTo 57 5,goTo 57 11],[.s 0 0]⟩,
⟨-3,-2,2,12,out2A 2 7 0 1 4 8,[.s 0 1]⟩,
⟨-3,-2,3,11,[goTo 4 13,goTo 4 19,[.s 9 0],goTo 3 4,goTo 3 5],goTo 3 4⟩,
⟨-3,-2,4,13,out4A 2 3 9 2 5 10,[.s 2 3]⟩,
⟨-3,-2,5,13,out5A 27 19 2 3 4 14,[.s 10 1]⟩,
⟨-3,-2,6,10,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 57 3,goTo 1 5],goTo 1 5⟩,
⟨-3,-2,7,10,out7A 6 9 12 3 1 2,goTo 3 1⟩,
⟨-3,-2,8,11,tip [0, 2, 6, 10, 12],[.s 6 1]⟩,
⟨-3,-2,9,11,out9A 3 7 11 12 3 4,[.s 7 1]⟩,
⟨-3,-2,10,12,tip [4, 5, 8, 11, 12],[.s 8 3]⟩,
⟨-3,-2,11,12,out11A 4 13 14 9 10 12,[.s 9 2]⟩,
⟨-3,-2,12,11,tip [6, 7, 8, 9, 10, 11],[.s 6 2]⟩]⟩,
⟨1,-2,-1,0,0,[(-2,2,3),(1,-2,1),(-1,2,-1)],-2,2,3,2,0,0,0,0,7,0,0,0,
[⟨-5,-3,0,18,out0B 1 2 8 59 3 11,across 59 3⟩,
⟨-5,-3,1,19,[advanceK 2 7,pair 0,pair 2,across 59 5,across 59 11],pair 0⟩,
⟨-5,-3,2,19,[advanceK 2 7,pair 0,pair 1,pair 4,pair 8],pair 0 1⟩,
⟨-5,-3,3,18,[[hop 27 0,downK 28 0],[hop 27 6,downK 28 6],pair 9,[hop 27 17,downK 28 17],[hop 27 18,downK 28 18]],[hop 27 17,downK 28 17]⟩,
⟨-5,-3,4,20,[advanceK 2 3,advanceK 2 9,pair 2,pair 5,pair 10],pair 2 3⟩,
⟨-5,-3,5,20,[across 28 19,advanceK 2 3,[hop 27 1,downK 28 1],pair 4,pair 10],pair 10 1⟩,
⟨-5,-3,6,17,[pair 7,pair 8,pair 12,across 59 3,across 2 5],across 2 5⟩,
⟨-5,-3,7,17,[pair 6,pair 9,pair 12,[hop 27 14,downK 28 14],[hop 27 15,downK 28 15]],[hop 27 14,downK 28 14]⟩,
⟨-5,-3,8,18,ray [0, 2, 6, 10, 12],pair 6 1⟩,
⟨-5,-3,9,18,[pair 3,pair 7,pair 11,pair 12,[hop 27 17,downK 28 17]],pair 7 1⟩,
⟨-5,-3,10,19,ray [4, 5, 8, 11, 12],pair 8 3⟩,
⟨-5,-3,11,19,[[hop 27 0,downK 28 0],[hop 27 1,downK 28 1],pair 9,pair 10,pair 12],pair 9 2⟩,
⟨-5,-3,12,18,ray [6, 7, 8, 9, 10, 11],pair 6 2⟩]⟩,
⟨1,-2,-2,0,0,[(1,-2,2),(-2,2,1),(2,-2,-2)],1,-2,2,2,0,0,0,0,8,0,0,0,
[⟨-5,-4,0,19,[pair 1,pair 2,pair 8,[hop 26 3,downKToJ 28 3],[hop 26 11,downKToJ 28 11]],[hop 26 3,downKToJ 28 3]⟩,
⟨-5,-4,1,20,[turnK 28 20,pair 0,pair 2,[hop 26 5,downKToJ 28 5],[hop 26 11,downKToJ 28 11]],pair 0⟩,
⟨-5,-4,2,20,[turnK 28 20,pair 0,pair 1,pair 4,pair 8],pair 0 1⟩,
⟨-5,-4,3,19,[advanceK 4 13,advanceK 4 19,pair 9,across 4 4,across 4 5],across 4 4⟩,
⟨-5,-4,4,21,[turnK 28 16,turnK 28 22,pair 2,pair 5,pair 10],pair 2 3⟩,
⟨-5,-4,5,21,[pair 19,turnK 28 16,advanceK 4 14,pair 4,pair 10],pair 10 1⟩,
⟨-5,-4,6,18,[pair 7,pair 8,pair 12,[hop 26 3,downKToJ 28 3],pair 18],pair 18⟩,
⟨-5,-4,7,18,out7B 6 9 12 4 1 2,across 4 1⟩,
⟨-5,-4,8,19,ray [0, 2, 6, 10, 12],pair 6 1⟩,
⟨-5,-4,9,19,out9B 3 7 11 12 4 4,pair 7 1⟩,
⟨-5,-4,10,20,ray [4, 5, 8, 11, 12],pair 8 3⟩,
⟨-5,-4,11,20,[advanceK 4 13,advanceK 4 14,pair 9,pair 10,pair 12],pair 9 2⟩,
⟨-5,-4,12,19,ray [6, 7, 8, 9, 10, 11],pair 6 2⟩,
⟨-4,-3,0,15,[pair 14,pair 15,pair 21,[hop 2 3,downKToJ 28 16],[hop 2 11,downKToJ 28 24]],[hop 2 3,downKToJ 28 16]⟩,
⟨-4,-3,1,16,[[hop 26 7,downKToJ 28 7],pair 13,pair 15,[hop 2 5,downKToJ 28 18],[hop 2 11,downKToJ 28 24]],pair 13⟩,
⟨-4,-3,2,16,[[hop 26 7,downKToJ 28 7],pair 13,pair 14,pair 17,pair 21],pair 13 1⟩,
⟨-4,-3,3,15,[across 4 0,across 4 6,pair 22,across 4 17,across 4 18],across 4 17⟩,
⟨-4,-3,4,17,[[hop 26 3,downKToJ 28 3],[hop 26 9,downKToJ 28 9],pair 15,pair 18,pair 23],pair 15 3⟩,
⟨-4,-3,5,17,[pair 6,[hop 26 3,downKToJ 28 3],across 4 1,pair 17,pair 23],pair 23 1⟩,
⟨-4,-3,6,14,[pair 20,pair 21,pair 25,[hop 2 3,downKToJ 28 16],[hop 25 5,.s 5 0]],[hop 25 5,.s 5 0]⟩,
⟨-4,-3,7,14,out7B 19 22 25 4 14 15,across 4 14⟩,
⟨-4,-3,8,15,ray [13, 15, 19, 23, 25],pair 19 1⟩,
⟨-4,-3,9,15,out9B 16 20 24 25 4 17,pair 20 1⟩,
⟨-4,-3,10,16,ray [17, 18, 21, 24, 25],pair 21 3⟩,
⟨-4,-3,11,16,out11B 4 0 1 22 23 25,pair 22 2⟩,
⟨-4,-3,12,15,ray [19, 20, 21, 22, 23, 24],pair 19 2⟩]⟩,
⟨2,-2,-1,-2,-2,[(-2,2,3),(1,-2,2)],-2,2,3,2,1,-2,2,2,7,8,8,7,
[⟨-7,-5,0,26,[quad 1,quad 2,quad 8,startK 26 3 3,startK 26 11 11],startK 26 3 3⟩,
⟨-7,-5,1,27,[quad 20,quad 0,quad 2,startK 26 5 5,startK 26 11 11],quad 0⟩,
⟨-7,-5,2,27,cone [20, 0, 1, 4, 8],quad 0 1⟩,
⟨-7,-5,3,26,[startJ 27 0 0,startJ 27 6 6,quad 9,startJ 27 17 17,startJ 27 18 18],startJ 27 17 17⟩,
⟨-7,-5,4,28,cone [16, 22, 2, 5, 10],quad 2 3⟩,
⟨-7,-5,5,28,[quad 19,quad 16,startJ 27 1 1,quad 4,quad 10],quad 10 1⟩,
⟨-7,-5,6,25,[quad 7,quad 8,quad 12,startK 26 3 3,quad 18],quad 18⟩,
⟨-7,-5,7,25,[quad 6,quad 9,quad 12,startJ 27 14 14,startJ 27 15 15],startJ 27 14 14⟩,
⟨-7,-5,8,26,cone [0, 2, 6, 10, 12],quad 6 1⟩,
⟨-7,-5,9,26,[quad 3,quad 7,quad 11,quad 12,startJ 27 17 17],quad 7 1⟩,
⟨-7,-5,10,27,cone [4, 5, 8, 11, 12],quad 8 3⟩,
⟨-7,-5,11,27,[startJ 27 0 0,startJ 27 1 1,quad 9,quad 10,quad 12],quad 9 2⟩,
⟨-7,-5,12,26,cone [6, 7, 8, 9, 10, 11],quad 6 2⟩,
⟨-6,-4,0,22,[quad 14,quad 15,quad 21,startK 2 3 16,startK 2 11 24],startK 2 3 16⟩,
⟨-6,-4,1,23,[startK 26 7 7,quad 13,quad 15,startK 2 5 18,startK 2 11 24],quad 13⟩,
⟨-6,-4,2,23,[startK 26 7 7,quad 13,quad 14,quad 17,quad 21],quad 13 1⟩,
⟨-6,-4,3,22,[startJ 27 13 13,startJ 27 19 19,quad 22,joinJ 27 4 4,joinJ 27 5 5],joinJ 27 4 4⟩,
⟨-6,-4,4,24,[startK 26 3 3,startK 26 9 9,quad 15,quad 18,quad 23],quad 15 3⟩,
⟨-6,-4,5,24,[quad 6,startK 26 3 3,startJ 27 14 14,quad 17,quad 23],quad 23 1⟩,
⟨-6,-4,6,21,[quad 20,quad 21,quad 25,startK 2 3 16,joinK 26 5 5],joinK 26 5 5⟩,
⟨-6,-4,7,21,[quad 19,quad 22,quad 25,joinJ 27 1 1,joinJ 27 2 2],joinJ 27 1 1⟩,
⟨-6,-4,8,22,cone [13, 15, 19, 23, 25],quad 19 1⟩,
⟨-6,-4,9,22,[quad 16,quad 20,quad 24,quad 25,joinJ 27 4 4],quad 20 1⟩,
⟨-6,-4,10,23,cone [17, 18, 21, 24, 25],quad 21 3⟩,
⟨-6,-4,11,23,[startJ 27 13 13,startJ 27 14 14,quad 22,quad 23,quad 25],quad 22 2⟩,
⟨-6,-4,12,22,cone [19, 20, 21, 22, 23, 24],quad 19 2⟩]⟩,
⟨0,0,0,0,0,[(-2,1,1),(2,-2,1),(2,-1,-1),(-2,2,-2)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-2,-3,0,11,out0A 1 2 8 3 3 11,goTo 3 3⟩,
⟨-2,-3,1,11,[goTo 4 20,[.s 0 0],[.s 2 0],goTo 3 5,goTo 3 11],goTo 3 11 1⟩,
⟨-2,-3,2,12,out2A 4 20 0 1 4 8,[.s 0 1]⟩,
⟨-2,-3,3,14,[goTo 6 0,goTo 6 6,[.s 9 0],goTo 33 4,goTo 33 5],[.s 9 0]⟩,
⟨-2,-3,4,13,out4A 4 16 22 2 5 10,[.s 2 3]⟩,
⟨-2,-3,5,14,out5A 30 19 4 16 6 1,[.s 4 3]⟩,
⟨-2,-3,6,11,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 3 3,goTo 5 5],goTo 3 3 1⟩,
⟨-2,-3,7,12,out7A 6 9 12 33 1 2,[.s 6 0]⟩,
⟨-2,-3,8,12,tip [0, 2, 6, 10, 12],[.s 0 2]⟩,
⟨-2,-3,9,13,out9A 3 7 11 12 33 4,[.s 7 1]⟩,
⟨-2,-3,10,13,tip [4, 5, 8, 11, 12],[.s 8 3]⟩,
⟨-2,-3,11,13,out11A 6 0 1 9 10 12,[.s 12 5]⟩,
⟨-2,-3,12,12,tip [6, 7, 8, 9, 10, 11],[.s 6 2]⟩]⟩,
⟨1,-2,-2,0,0,[(-2,1,2),(2,-2,1),(-2,2,-2)],-2,1,2,2,0,0,0,0,8,0,0,0,
[⟨-4,-5,0,19,out0B 1 2 8 4 3 11,across 4 3⟩,
⟨-4,-5,1,19,[advanceK 4 20,pair 0,pair 2,across 4 5,across 4 11],across 4 11 1⟩,
⟨-4,-5,2,20,[advanceK 4 20,pair 0,pair 1,pair 4,pair 8],pair 0 1⟩,
⟨-4,-5,3,21,[across 32 13,across 32 19,pair 9,[hop 31 4,downK 32 4],[hop 31 5,downK 32 5]],pair 9⟩,
⟨-4,-5,4,21,[advanceK 4 16,advanceK 4 22,pair 2,pair 5,pair 10],pair 2 3⟩,
⟨-4,-5,5,22,[pair 19,advanceK 4 16,across 32 14,pair 4,pair 10],pair 4 3⟩,
⟨-4,-5,6,19,[pair 7,pair 8,pair 12,across 4 3,pair 18],across 4 3 1⟩,
⟨-4,-5,7,19,[pair 6,pair 9,pair 12,[hop 31 1,downK 32 1],[hop 31 2,downK 32 2]],[hop 31 1,downK 32 1]⟩,
⟨-4,-5,8,20,ray [0, 2, 6, 10, 12],pair 0 2⟩,
⟨-4,-5,9,20,[pair 3,pair 7,pair 11,pair 12,[hop 31 4,downK 32 4]],pair 7 1⟩,
⟨-4,-5,10,21,ray [4, 5, 8, 11, 12],pair 8 3⟩,
⟨-4,-5,11,21,out11B 32 13 14 9 10 12,pair 9 2⟩,
⟨-4,-5,12,20,ray [6, 7, 8, 9, 10, 11],pair 6 2⟩,
⟨-3,-4,0,15,out0B 14 15 21 4 16 24,across 4 16⟩,
⟨-3,-4,1,15,[across 4 7,pair 13,pair 15,across 4 18,across 4 24],across 4 24 1⟩,
⟨-3,-4,2,16,out2B 4 7 13 14 17 21,pair 13 1⟩,
⟨-3,-4,3,17,[[hop 31 0,downK 32 0],[hop 31 6,downK 32 6],pair 22,[hop 6 4,downK 32 17],[hop 6 5,downK 32 18]],pair 22⟩,
⟨-3,-4,4,17,out4B 4 3 9 15 18 23,pair 15 3⟩,
⟨-3,-4,5,18,[pair 6,across 4 3,[hop 31 1,downK 32 1],pair 17,pair 23],pair 17 3⟩,
⟨-3,-4,6,15,[pair 20,pair 21,pair 25,across 4 16,[hop 29 5,.s 5 0]],across 4 16 1⟩,
⟨-3,-4,7,15,[pair 19,pair 22,pair 25,[hop 6 1,downK 32 14],[hop 6 2,downK 32 15]],[hop 6 1,downK 32 14]⟩,
⟨-3,-4,8,16,ray [13, 15, 19, 23, 25],pair 13 2⟩,
⟨-3,-4,9,16,[pair 16,pair 20,pair 24,pair 25,[hop 6 4,downK 32 17]],pair 20 1⟩,
⟨-3,-4,10,17,ray [17, 18, 21, 24, 25],pair 21 3⟩,
⟨-3,-4,11,17,[[hop 31 0,downK 32 0],[hop 31 1,downK 32 1],pair 22,pair 23,pair 25],pair 22 2⟩,
⟨-3,-4,12,16,ray [19, 20, 21, 22, 23, 24],pair 19 2⟩]⟩,
⟨1,-1,-2,0,0,[(2,-2,3),(-2,1,1),(2,-1,-1)],2,-2,3,2,0,0,0,0,7,0,0,0,
[⟨-3,-5,0,18,[pair 1,pair 2,pair 8,[hop 30 16,downKToJ 32 16],[hop 30 24,downKToJ 32 24]],[hop 30 16,downKToJ 32 16]⟩,
⟨-3,-5,1,18,[[hop 30 7,downKToJ 32 7],pair 0,pair 2,[hop 30 18,downKToJ 32 18],[hop 30 24,downKToJ 32 24]],[hop 30 24 1,downKToJ 32 24 1]⟩,
⟨-3,-5,2,19,[[hop 30 7,downKToJ 32 7],pair 0,pair 1,pair 4,pair 8],pair 0 1⟩,
⟨-3,-5,3,21,[advanceK 6 0,advanceK 6 6,pair 9,across 34 4,across 34 5],pair 9⟩,
⟨-3,-5,4,20,[[hop 30 3,downKToJ 32 3],[hop 30 9,downKToJ 32 9],pair 2,pair 5,pair 10],pair 2 3⟩,
⟨-3,-5,5,21,[turnK 32 19,[hop 30 3,downKToJ 32 3],advanceK 6 1,pair 4,pair 10],pair 4 3⟩,
⟨-3,-5,6,18,[pair 7,pair 8,pair 12,[hop 30 16,downKToJ 32 16],across 6 5],[hop 30 16 1,downKToJ 32 16 1]⟩,
⟨-3,-5,7,19,out7B 6 9 12 34 1 2,pair 6⟩,
⟨-3,-5,8,19,ray [0, 2, 6, 10, 12],pair 0 2⟩,
⟨-3,-5,9,20,out9B 3 7 11 12 34 4,pair 7 1⟩,
⟨-3,-5,10,20,ray [4, 5, 8, 11, 12],pair 8 3⟩,
⟨-3,-5,11,20,[advanceK 6 0,advanceK 6 1,pair 9,pair 10,pair 12],pair 12 5⟩,
⟨-3,-5,12,19,ray [6, 7, 8, 9, 10, 11],pair 6 2⟩]⟩,
⟨2,-2,-2,-1,-2,[(-2,1,2),(2,-2,3)],-2,1,2,2,2,-2,3,2,8,7,7,8,
[⟨-5,-7,0,26,[quad 1,quad 2,quad 8,startK 30 16 16,startK 30 24 24],startK 30 16 16⟩,
⟨-5,-7,1,26,[startK 30 7 7,quad 0,quad 2,startK 30 18 18,startK 30 24 24],startK 30 24 24 1 1⟩,
⟨-5,-7,2,27,[startK 30 7 7,quad 0,quad 1,quad 4,quad 8],quad 0 1⟩,
⟨-5,-7,3,28,[quad 13,quad 19,quad 9,startJ 31 4 4,startJ 31 5 5],quad 9⟩,
⟨-5,-7,4,28,[startK 30 3 3,startK 30 9 9,quad 2,quad 5,quad 10],quad 2 3⟩,
⟨-5,-7,5,29,[quad 19,startK 30 3 3,quad 14,quad 4,quad 10],quad 4 3⟩,
⟨-5,-7,6,26,[quad 7,quad 8,quad 12,startK 30 16 16,quad 18],startK 30 16 16 1 1⟩,
⟨-5,-7,7,26,[quad 6,quad 9,quad 12,startJ 31 1 1,startJ 31 2 2],startJ 31 1 1⟩,
⟨-5,-7,8,27,cone [0, 2, 6, 10, 12],quad 0 2⟩,
⟨-5,-7,9,27,[quad 3,quad 7,quad 11,quad 12,startJ 31 4 4],quad 7 1⟩,
⟨-5,-7,10,28,cone [4, 5, 8, 11, 12],quad 8 3⟩,
⟨-5,-7,11,28,cone [13, 14, 9, 10, 12],quad 9 2⟩,
⟨-5,-7,12,27,cone [6, 7, 8, 9, 10, 11],quad 6 2⟩,
⟨-4,-6,0,22,[quad 14,quad 15,quad 21,joinK 30 3 3,joinK 30 11 11],joinK 30 3 3⟩,
⟨-4,-6,1,22,[startK 30 20 20,quad 13,quad 15,joinK 30 5 5,joinK 30 11 11],joinK 30 11 11 1 1⟩,
⟨-4,-6,2,23,[startK 30 20 20,quad 13,quad 14,quad 17,quad 21],quad 13 1⟩,
⟨-4,-6,3,24,[startJ 31 0 0,startJ 31 6 6,quad 22,startJ 6 4 17,startJ 6 5 18],quad 22⟩,
⟨-4,-6,4,24,[startK 30 16 16,startK 30 22 22,quad 15,quad 18,quad 23],quad 15 3⟩,
⟨-4,-6,5,25,[quad 6,startK 30 16 16,startJ 31 1 1,quad 17,quad 23],quad 17 3⟩,
⟨-4,-6,6,22,[quad 20,quad 21,quad 25,joinK 30 3 3,joinJ 31 5 5],joinK 30 3 3 1 1⟩,
⟨-4,-6,7,22,[quad 19,quad 22,quad 25,startJ 6 1 14,startJ 6 2 15],startJ 6 1 14⟩,
⟨-4,-6,8,23,cone [13, 15, 19, 23, 25],quad 13 2⟩,
⟨-4,-6,9,23,[quad 16,quad 20,quad 24,quad 25,startJ 6 4 17],quad 20 1⟩,
⟨-4,-6,10,24,cone [17, 18, 21, 24, 25],quad 21 3⟩,
⟨-4,-6,11,24,[startJ 31 0 0,startJ 31 1 1,quad 22,quad 23,quad 25],quad 22 2⟩,
⟨-4,-6,12,23,cone [19, 20, 21, 22, 23, 24],quad 19 2⟩]⟩,
⟨0,0,0,0,0,[(-2,0,1),(2,-1,1),(2,0,-2),(-2,1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-1,-3,0,11,out0A 1 2 8 5 3 11,goTo 5 11⟩,
⟨-1,-3,1,11,[goTo 29 7,[.s 0 0],[.s 2 0],goTo 5 5,goTo 5 11],goTo 5 5 2⟩,
⟨-1,-3,2,12,out2A 29 7 0 1 4 8,[.s 0 1]⟩,
⟨-1,-3,3,15,[goTo 35 13,goTo 35 19,[.s 9 0],goTo 8 17,goTo 8 18],[.s 9 0]⟩,
⟨-1,-3,4,13,out4A 29 3 9 2 5 10,[.s 2 3]⟩,
⟨-1,-3,5,14,out5A 6 6 29 3 35 14,[.s 4 3]⟩,
⟨-1,-3,6,12,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 5 3,goTo 7 5],goTo 5 3 1⟩,
⟨-1,-3,7,13,out7A 6 9 12 8 14 15,[.s 6 0]⟩,
⟨-1,-3,8,12,tip [0, 2, 6, 10, 12],[.s 0 2]⟩,
⟨-1,-3,9,14,out9A 3 7 11 12 8 17,[.s 7 1]⟩,
⟨-1,-3,10,13,tip [4, 5, 8, 11, 12],[.s 8 3]⟩,
⟨-1,-3,11,14,out11A 35 13 14 9 10 12,[.s 10 3]⟩,
⟨-1,-3,12,13,tip [6, 7, 8, 9, 10, 11],[.s 6 2]⟩]⟩,
⟨1,-1,-2,0,0,[(-2,0,3),(2,-1,1),(-2,1,-1)],-2,0,3,2,0,0,0,0,7,0,0,0,
[⟨-2,-5,0,18,out0B 1 2 8 6 3 11,across 6 11⟩,
⟨-2,-5,1,18,[across 31 7,pair 0,pair 2,across 6 5,across 6 11],across 6 5 2⟩,
⟨-2,-5,2,19,out2B 31 7 0 1 4 8,pair 0 1⟩,
⟨-2,-5,3,22,[across 36 13,across 36 19,pair 9,[hop 35 4,downK 36 4],[hop 35 5,downK 36 5]],pair 9⟩,
⟨-2,-5,4,20,out4B 31 3 9 2 5 10,pair 2 3⟩,
⟨-2,-5,5,21,[advanceK 6 6,across 31 3,across 36 14,pair 4,pair 10],pair 4 3⟩,
⟨-2,-5,6,19,[pair 7,pair 8,pair 12,across 6 3,[hop 35 18,downK 36 18]],across 6 3 1⟩,
⟨-2,-5,7,20,[pair 6,pair 9,pair 12,[hop 35 1,downK 36 1],[hop 35 2,downK 36 2]],pair 6⟩,
⟨-2,-5,8,19,ray [0, 2, 6, 10, 12],pair 0 2⟩,
⟨-2,-5,9,21,[pair 3,pair 7,pair 11,pair 12,[hop 35 4,downK 36 4]],pair 7 1⟩,
⟨-2,-5,10,20,ray [4, 5, 8, 11, 12],pair 8 3⟩,
⟨-2,-5,11,21,out11B 36 13 14 9 10 12,pair 10 3⟩,
⟨-2,-5,12,20,ray [6, 7, 8, 9, 10, 11],pair 6 2⟩]⟩,
⟨1,0,-2,0,0,[(2,-1,2),(-2,0,1),(2,0,-2)],2,-1,2,2,0,0,0,0,8,0,0,0,
[⟨-1,-5,0,19,ray [1, 2, 8, 16, 24],pair 24⟩,
⟨-1,-5,1,19,[[hop 34 7,downKToJ 36 7],pair 0,pair 2,pair 18,pair 24],pair 18 2⟩,
⟨-1,-5,2,20,[[hop 34 7,downKToJ 36 7],pair 0,pair 1,pair 4,pair 8],pair 0 1⟩,
⟨-1,-5,3,23,[pair 13,pair 19,pair 9,advanceK 8 17,advanceK 8 18],pair 9⟩,
⟨-1,-5,4,21,[[hop 34 3,downKToJ 36 3],[hop 34 9,downKToJ 36 9],pair 2,pair 5,pair 10],pair 2 3⟩,
⟨-1,-5,5,22,[turnK 36 19,[hop 34 3,downKToJ 36 3],pair 14,pair 4,pair 10],pair 4 3⟩,
⟨-1,-5,6,20,[pair 7,pair 8,pair 12,pair 16,across 8 5],pair 16 1⟩,
⟨-1,-5,7,21,[pair 6,pair 9,pair 12,advanceK 8 14,advanceK 8 15],pair 6⟩,
⟨-1,-5,8,20,ray [0, 2, 6, 10, 12],pair 0 2⟩,
⟨-1,-5,9,22,[pair 3,pair 7,pair 11,pair 12,advanceK 8 17],pair 7 1⟩,
⟨-1,-5,10,21,ray [4, 5, 8, 11, 12],pair 8 3⟩,
⟨-1,-5,11,22,ray [13, 14, 9, 10, 12],pair 10 3⟩,
⟨-1,-5,12,21,ray [6, 7, 8, 9, 10, 11],pair 6 2⟩,
⟨-1,-4,0,15,[pair 14,pair 15,pair 21,[hop 33 3,.s 3 0],[hop 33 11,.s 11 0]],[hop 33 11,.s 11 0]⟩,
⟨-1,-4,1,15,[[hop 6 7,downKToJ 36 20],pair 13,pair 15,[hop 33 5,.s 5 0],[hop 33 11,.s 11 0]],[hop 33 5 2,.s 5 2]⟩,
⟨-1,-4,2,16,[[hop 6 7,downKToJ 36 20],pair 13,pair 14,pair 17,pair 21],pair 13 1⟩,
⟨-1,-4,3,19,[pair 0,pair 6,pair 22,across 8 4,across 8 5],pair 22⟩,
⟨-1,-4,4,17,[[hop 6 3,downKToJ 36 16],[hop 6 9,downKToJ 36 22],pair 15,pair 18,pair 23],pair 15 3⟩,
⟨-1,-4,5,18,[[hop 34 6,downKToJ 36 6],[hop 6 3,downKToJ 36 16],pair 1,pair 17,pair 23],pair 17 3⟩,
⟨-1,-4,6,16,[pair 20,pair 21,pair 25,[hop 33 3,.s 3 0],across 8 18],[hop 33 3 1,.s 3 1]⟩,
⟨-1,-4,7,17,out7B 19 22 25 8 1 2,pair 19⟩,
⟨-1,-4,8,16,ray [13, 15, 19, 23, 25],pair 13 2⟩,
⟨-1,-4,9,18,out9B 16 20 24 25 8 4,pair 20 1⟩,
⟨-1,-4,10,17,ray [17, 18, 21, 24, 25],pair 21 3⟩,
⟨-1,-4,11,18,ray [0, 1, 22, 23, 25],pair 23 3⟩,
⟨-1,-4,12,17,ray [19, 20, 21, 22, 23, 24],pair 19 2⟩]⟩,
⟨2,-1,-2,0,-2,[(-2,0,3),(2,-1,2)],-2,0,3,2,2,-1,2,2,7,8,8,7,
[⟨-2,-7,0,26,cone [1, 2, 8, 16, 24],quad 24⟩,
⟨-2,-7,1,26,[startK 34 7 7,quad 0,quad 2,quad 18,quad 24],quad 18 2⟩,
⟨-2,-7,2,27,[startK 34 7 7,quad 0,quad 1,quad 4,quad 8],quad 0 1⟩,
⟨-2,-7,3,30,[quad 13,quad 19,quad 9,startJ 35 4 4,startJ 35 5 5],quad 9⟩,
⟨-2,-7,4,28,[startK 34 3 3,startK 34 9 9,quad 2,quad 5,quad 10],quad 2 3⟩,
⟨-2,-7,5,29,[quad 19,startK 34 3 3,quad 14,quad 4,quad 10],quad 4 3⟩,
⟨-2,-7,6,27,[quad 7,quad 8,quad 12,quad 16,startJ 35 18 18],quad 16 1⟩,
⟨-2,-7,7,28,[quad 6,quad 9,quad 12,startJ 35 1 1,startJ 35 2 2],quad 6⟩,
⟨-2,-7,8,27,cone [0, 2, 6, 10, 12],quad 0 2⟩,
⟨-2,-7,9,29,[quad 3,quad 7,quad 11,quad 12,startJ 35 4 4],quad 7 1⟩,
⟨-2,-7,10,28,cone [4, 5, 8, 11, 12],quad 8 3⟩,
⟨-2,-7,11,29,cone [13, 14, 9, 10, 12],quad 10 3⟩,
⟨-2,-7,12,28,cone [6, 7, 8, 9, 10, 11],quad 6 2⟩,
⟨-2,-6,0,22,[quad 14,quad 15,quad 21,joinK 34 3 3,joinK 34 11 11],joinK 34 11 11⟩,
⟨-2,-6,1,22,[startK 6 7 20,quad 13,quad 15,joinK 34 5 5,joinK 34 11 11],joinK 34 5 5 2 2⟩,
⟨-2,-6,2,23,[startK 6 7 20,quad 13,quad 14,quad 17,quad 21],quad 13 1⟩,
⟨-2,-6,3,26,[quad 0,quad 6,quad 22,startJ 35 17 17,startJ 35 18 18],quad 22⟩,
⟨-2,-6,4,24,[startK 6 3 16,startK 6 9 22,quad 15,quad 18,quad 23],quad 15 3⟩,
⟨-2,-6,5,25,[startK 34 6 6,startK 6 3 16,quad 1,quad 17,quad 23],quad 17 3⟩,
⟨-2,-6,6,23,[quad 20,quad 21,quad 25,joinK 34 3 3,joinJ 35 5 5],joinK 34 3 3 1 1⟩,
⟨-2,-6,7,24,[quad 19,quad 22,quad 25,startJ 35 14 14,startJ 35 15 15],quad 19⟩,
⟨-2,-6,8,23,cone [13, 15, 19, 23, 25],quad 13 2⟩,
⟨-2,-6,9,25,[quad 16,quad 20,quad 24,quad 25,startJ 35 17 17],quad 20 1⟩,
⟨-2,-6,10,24,cone [17, 18, 21, 24, 25],quad 21 3⟩,
⟨-2,-6,11,25,cone [0, 1, 22, 23, 25],quad 23 3⟩,
⟨-2,-6,12,24,cone [19, 20, 21, 22, 23, 24],quad 19 2⟩]⟩,
⟨2,0,-2,1,-1,[(-1,-1,1),(2,0,1)],-1,-1,1,2,2,0,1,2,8,7,7,8,
[⟨1,-3,0,15,cone [1, 2, 8, 16, 24],quad 1 1⟩,
⟨1,-3,1,14,[joinK 8 20 20,quad 0,quad 2,quad 18,quad 24],quad 18 2⟩,
⟨1,-3,2,15,[joinK 8 20 20,quad 0,quad 1,quad 4,quad 8],joinK 8 20 20 4 4⟩,
⟨1,-3,3,19,cone [13, 19, 9, 17, 18],quad 9⟩,
⟨1,-3,4,16,[joinK 8 16 16,joinK 8 22 22,quad 2,quad 5,quad 10],joinK 8 22 22 4 4⟩,
⟨1,-3,5,17,[joinK 8 6 6,joinK 8 16 16,quad 14,quad 4,quad 10],joinK 8 16 16 4 4⟩,
⟨1,-3,6,16,[quad 7,quad 8,quad 12,quad 16,joinJ 10 5 5],quad 16 1⟩,
⟨1,-3,7,17,cone [6, 9, 12, 14, 15],quad 6⟩,
⟨1,-3,8,16,cone [0, 2, 6, 10, 12],quad 0 2⟩,
⟨1,-3,9,18,cone [3, 7, 11, 12, 17],quad 7 1⟩,
⟨1,-3,10,17,cone [4, 5, 8, 11, 12],quad 4 4⟩,
⟨1,-3,11,18,cone [13, 14, 9, 10, 12],quad 10 3⟩,
⟨1,-3,12,17,cone [6, 7, 8, 9, 10, 11],quad 6 2⟩,
⟨1,-2,0,11,[quad 14,quad 15,quad 21,[hop 9 3,.s 3 0,hop 10 3 0 0 1,.s 3 0],[hop 9 11,.s 11 0,hop 10 11 0 0 1,.s 11 0]],quad 14 1⟩,
⟨1,-2,1,10,[[hop 7 7,downK 8 7,.s 7 0,.s 7 0],quad 13,quad 15,[hop 9 5,.s 5 0,hop 10 5 0 0 1,.s 5 0],[hop 9 11,.s 11 0,hop 10 11 0 0 1,.s 11 0]],[hop 9 5 2,.s 5 2,hop 10 5 2 0 1,.s 5 2]⟩,
⟨1,-2,2,11,[[hop 7 7,downK 8 7,.s 7 0,.s 7 0],quad 13,quad 14,quad 17,quad 21],[hop 7 7 4,downK 8 7 4,.s 7 4,.s 7 4]⟩,
⟨1,-2,3,15,[quad 0,quad 6,quad 22,joinJ 10 4 4,joinJ 10 5 5],quad 22⟩,
⟨1,-2,4,12,[[hop 7 3,downK 8 3,.s 3 0,.s 3 0],[hop 7 9,downK 8 9,.s 9 0,.s 9 0],quad 15,quad 18,quad 23],[hop 7 9 4,downK 8 9 4,.s 9 4,.s 9 4]⟩,
⟨1,-2,5,13,[joinK 8 19 19,[hop 7 3,downK 8 3,.s 3 0,.s 3 0],quad 1,quad 17,quad 23],[hop 7 3 4,downK 8 3 4,.s 3 4,.s 3 4]⟩,
⟨1,-2,6,12,[quad 20,quad 21,quad 25,[hop 9 3,.s 3 0,hop 10 3 0 0 1,.s 3 0],[hop 38 5,.s 18 0,hop 39 5 0 0 1,.s 18 0]],[hop 9 3 1,.s 3 1,hop 10 3 1 0 1,.s 3 1]⟩,
⟨1,-2,7,13,[quad 19,quad 22,quad 25,joinJ 10 1 1,joinJ 10 2 2],quad 19⟩,
⟨1,-2,8,12,cone [13, 15, 19, 23, 25],quad 13 2⟩,
⟨1,-2,9,14,[quad 16,quad 20,quad 24,quad 25,joinJ 10 4 4],quad 20 1⟩,
⟨1,-2,10,13,cone [17, 18, 21, 24, 25],quad 17 4⟩,
⟨1,-2,11,14,cone [0, 1, 22, 23, 25],quad 23 3⟩,
⟨1,-2,12,13,cone [19, 20, 21, 22, 23, 24],quad 19 2⟩]⟩,
⟨0,0,0,0,0,[(0,-2,1),(1,1,1),(0,2,-2),(-1,-1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨2,-1,0,11,out0A 1 2 8 11 16 24,[.s 1 1]⟩,
⟨2,-1,1,10,[goTo 9 7,[.s 0 0],[.s 2 0],goTo 11 18,goTo 11 24],goTo 11 18 2⟩,
⟨2,-1,2,11,out2A 9 7 0 1 4 8,goTo 9 7 4⟩,
⟨2,-1,3,15,[goTo 10 0,goTo 10 6,[.s 9 0],goTo 40 4,goTo 40 5],goTo 10 0 3⟩,
⟨2,-1,4,11,out4A 9 3 9 2 5 10,goTo 9 9 4⟩,
⟨2,-1,5,12,out5A 37 19 9 3 10 1,goTo 9 3 4⟩,
⟨2,-1,6,13,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 11 16,goTo 12 5],[.s 8 2]⟩,
⟨2,-1,7,14,out7A 6 9 12 40 1 2,[.s 6 0]⟩,
⟨2,-1,8,12,tip [0, 2, 6, 10, 12],[.s 0 2]⟩,
⟨2,-1,9,14,out9A 3 7 11 12 40 4,[.s 11 2]⟩,
⟨2,-1,10,12,tip [4, 5, 8, 11, 12],[.s 4 4]⟩,
⟨2,-1,11,13,out11A 10 0 1 9 10 12,[.s 10 3]⟩,
⟨2,-1,12,13,tip [6, 7, 8, 9, 10, 11],[.s 8 4]⟩]⟩,
⟨1,1,-1,0,0,[(0,-2,3),(1,1,1),(-1,-1,-1)],0,-2,3,2,0,0,0,0,7,0,0,0,
[⟨3,-2,0,18,[pair 1,pair 2,pair 8,[hop 40 3,downK 41 3],[hop 40 11,downK 41 11]],pair 1 1⟩,
⟨3,-2,1,17,[across 10 7,pair 0,pair 2,[hop 40 5,downK 41 5],[hop 40 11,downK 41 11]],[hop 40 5 2,downK 41 5 2]⟩,
⟨3,-2,2,18,out2B 10 7 0 1 4 8,across 10 7 4⟩,
⟨3,-2,3,22,[advanceK 10 0,advanceK 10 6,pair 9,across 41 4,across 41 5],advanceK 10 0 3⟩,
⟨3,-2,4,18,out4B 10 3 9 2 5 10,across 10 9 4⟩,
⟨3,-2,5,19,[[hop 37 19 0 0 0 0 0 0 1,hop 37 19 0 0 0 0 1 0 2],across 10 3,advanceK 10 1,pair 4,pair 10],across 10 3 4⟩,
⟨3,-2,6,20,[pair 7,pair 8,pair 12,[hop 40 3,downK 41 3],[hop 40 18,downK 41 18]],pair 8 2⟩,
⟨3,-2,7,21,out7B 6 9 12 41 1 2,pair 6⟩,
⟨3,-2,8,19,ray [0, 2, 6, 10, 12],pair 0 2⟩,
⟨3,-2,9,21,out9B 3 7 11 12 41 4,pair 11 2⟩,
⟨3,-2,10,19,ray [4, 5, 8, 11, 12],pair 4 4⟩,
⟨3,-2,11,20,[advanceK 10 0,advanceK 10 1,pair 9,pair 10,pair 12],pair 10 3⟩,
⟨3,-2,12,20,ray [6, 7, 8, 9, 10, 11],pair 8 4⟩]⟩,
⟨1,2,0,0,0,[(1,1,2),(0,-2,1),(0,2,-2)],1,1,2,2,0,0,0,0,8,0,0,0,
[⟨3,-1,0,15,out0B 1 2 8 12 3 11,pair 1 1⟩,
⟨3,-1,1,14,[[hop 38 7,.s 20 0],pair 0,pair 2,across 12 5,across 12 11],across 12 5 2⟩,
⟨3,-1,2,15,[[hop 38 7,.s 20 0],pair 0,pair 1,pair 4,pair 8],[hop 38 7 4,.s 20 4]⟩,
⟨3,-1,3,19,[[hop 39 0,downKToJ 41 13],[hop 39 6,downKToJ 41 19],pair 9,pair 17,pair 18],[hop 39 0 3,downKToJ 41 13 3]⟩,
⟨3,-1,4,15,[[hop 38 3,.s 16 0],[hop 38 9,.s 22 0],pair 2,pair 5,pair 10],[hop 38 9 4,.s 22 4]⟩,
⟨3,-1,5,16,[[hop 10 6,downKToJ 41 6],[hop 38 3,.s 16 0],[hop 39 1,downKToJ 41 14],pair 4,pair 10],[hop 38 3 4,.s 16 4]⟩,
⟨3,-1,6,17,[pair 7,pair 8,pair 12,across 12 3,across 12 18],pair 8 2⟩,
⟨3,-1,7,18,ray [6, 9, 12, 14, 15],pair 6⟩,
⟨3,-1,8,16,ray [0, 2, 6, 10, 12],pair 0 2⟩,
⟨3,-1,9,18,ray [3, 7, 11, 12, 17],pair 11 2⟩,
⟨3,-1,10,16,ray [4, 5, 8, 11, 12],pair 4 4⟩,
⟨3,-1,11,17,[[hop 39 0,downKToJ 41 13],[hop 39 1,downKToJ 41 14],pair 9,pair 10,pair 12],pair 10 3⟩,
⟨3,-1,12,17,ray [6, 7, 8, 9, 10, 11],pair 8 4⟩,
⟨4,-1,0,19,out0B 14 15 21 12 16 24,pair 14 1⟩,
⟨4,-1,1,18,[pair 7,pair 13,pair 15,across 12 18,across 12 24],across 12 18 2⟩,
⟨4,-1,2,19,ray [7, 13, 14, 17, 21],pair 7 4⟩,
⟨4,-1,3,23,[turnK 41 0,turnK 41 6,pair 22,pair 4,pair 5],turnK 41 0 3⟩,
⟨4,-1,4,19,ray [3, 9, 15, 18, 23],pair 9 4⟩,
⟨4,-1,5,20,[[hop 39 6,downKToJ 41 19],pair 3,turnK 41 1,pair 17,pair 23],pair 3 4⟩,
⟨4,-1,6,21,[pair 20,pair 21,pair 25,across 12 16,advanceK 12 5],pair 21 2⟩,
⟨4,-1,7,22,ray [19, 22, 25, 1, 2],pair 19⟩,
⟨4,-1,8,20,ray [13, 15, 19, 23, 25],pair 13 2⟩,
⟨4,-1,9,22,ray [16, 20, 24, 25, 4],pair 24 2⟩,
⟨4,-1,10,20,ray [17, 18, 21, 24, 25],pair 17 4⟩,
⟨4,-1,11,21,[turnK 41 0,turnK 41 1,pair 22,pair 23,pair 25],pair 23 3⟩,
⟨4,-1,12,21,ray [19, 20, 21, 22, 23, 24],pair 21 4⟩]⟩,
⟨2,1,-1,2,0,[(0,-2,3),(1,1,2)],0,-2,3,2,1,1,2,2,7,8,8,7,
[⟨4,-2,0,22,[quad 1,quad 2,quad 8,joinJ 40 16 16,joinJ 40 24 24],quad 1 1⟩,
⟨4,-2,1,21,[joinK 39 7 20,quad 0,quad 2,joinJ 40 18 18,joinJ 40 24 24],joinJ 40 18 18 2 2⟩,
⟨4,-2,2,22,[joinK 39 7 20,quad 0,quad 1,quad 4,quad 8],joinK 39 7 20 4 4⟩,
⟨4,-2,3,26,[startK 39 0 13,startK 39 6 19,quad 9,quad 17,quad 18],startK 39 0 13 3 3⟩,
⟨4,-2,4,22,[joinK 39 3 16,joinK 39 9 22,quad 2,quad 5,quad 10],joinK 39 9 22 4 4⟩,
⟨4,-2,5,23,[startK 10 6 6,joinK 39 3 16,startK 39 1 14,quad 4,quad 10],joinK 39 3 16 4 4⟩,
⟨4,-2,6,24,[quad 7,quad 8,quad 12,joinJ 40 16 16,startJ 40 5 5],quad 8 2⟩,
⟨4,-2,7,25,cone [6, 9, 12, 14, 15],quad 6⟩,
⟨4,-2,8,23,cone [0, 2, 6, 10, 12],quad 0 2⟩,
⟨4,-2,9,25,cone [3, 7, 11, 12, 17],quad 11 2⟩,
⟨4,-2,10,23,cone [4, 5, 8, 11, 12],quad 4 4⟩,
⟨4,-2,11,24,[startK 39 0 13,startK 39 1 14,quad 9,quad 10,quad 12],quad 10 3⟩,
⟨4,-2,12,24,cone [6, 7, 8, 9, 10, 11],quad 8 4⟩,
⟨5,-2,0,26,[quad 14,quad 15,quad 21,startJ 40 3 3,startJ 40 11 11],quad 14 1⟩,
⟨5,-2,1,25,[quad 7,quad 13,quad 15,startJ 40 5 5,startJ 40 11 11],startJ 40 5 5 2 2⟩,
⟨5,-2,2,26,cone [7, 13, 14, 17, 21],quad 7 4⟩,
⟨5,-2,3,30,cone [0, 6, 22, 4, 5],quad 0 3⟩,
⟨5,-2,4,26,cone [3, 9, 15, 18, 23],quad 9 4⟩,
⟨5,-2,5,27,[startK 39 6 19,quad 3,quad 1,quad 17,quad 23],quad 3 4⟩,
⟨5,-2,6,28,[quad 20,quad 21,quad 25,startJ 40 3 3,startJ 40 18 18],quad 21 2⟩,
⟨5,-2,7,29,cone [19, 22, 25, 1, 2],quad 19⟩,
⟨5,-2,8,27,cone [13, 15, 19, 23, 25],quad 13 2⟩,
⟨5,-2,9,29,cone [16, 20, 24, 25, 4],quad 24 2⟩,
⟨5,-2,10,27,cone [17, 18, 21, 24, 25],quad 17 4⟩,
⟨5,-2,11,28,cone [0, 1, 22, 23, 25],quad 23 3⟩,
⟨5,-2,12,28,cone [19, 20, 21, 22, 23, 24],quad 21 4⟩]⟩,
⟨2,2,0,2,1,[(1,-2,1),(0,2,1)],1,-2,1,2,0,2,1,2,8,7,7,8,
[⟨3,1,0,11,[quad 1,quad 2,quad 8,[hop 43 3,.s 3 0,hop 44 3 0 0 1,.s 3 0],[hop 43 11,.s 11 0,hop 44 11 0 0 1,.s 11 0]],quad 1 1⟩,
⟨3,1,1,10,[[hop 13 7,.s 20 0,hop 14 7 0 0 1,.s 20 0],quad 0,quad 2,[hop 43 5,.s 5 0,hop 44 5 0 0 1,.s 5 0],[hop 43 11,.s 11 0,hop 44 11 0 0 1,.s 11 0]],[hop 13 7 3,.s 20 3,hop 14 7 3 0 1,.s 20 3]⟩,
⟨3,1,2,10,[[hop 13 7,.s 20 0,hop 14 7 0 0 1,.s 20 0],quad 0,quad 1,quad 4,quad 8],[hop 13 7 4,.s 20 4,hop 14 7 4 0 1,.s 20 4]⟩,
⟨3,1,3,13,[joinK 12 0 0,joinK 12 6 6,quad 9,quad 17,quad 18],joinK 12 0 0 3 3⟩,
⟨3,1,4,10,[[hop 13 3,.s 16 0,hop 14 3 0 0 1,.s 16 0],[hop 13 9,.s 22 0,hop 14 9 0 0 1,.s 22 0],quad 2,quad 5,quad 10],[hop 13 3 3,.s 16 3,hop 14 3 3 0 1,.s 16 3]⟩,
⟨3,1,5,10,[[hop 11 19,downK 12 19,.s 19 0,.s 19 0],[hop 13 3,.s 16 0,hop 14 3 0 0 1,.s 16 0],joinK 12 1 1,quad 4,quad 10],[hop 13 3 4,.s 16 4,.s 19 4,.s 19 4]⟩,
⟨3,1,6,12,[quad 7,quad 8,quad 12,[hop 43 3,.s 3 0,hop 44 3 0 0 1,.s 3 0],joinJ 14 5 18],quad 8 2⟩,
⟨3,1,7,13,cone [6, 9, 12, 14, 15],quad 6⟩,
⟨3,1,8,11,cone [0, 2, 6, 10, 12],quad 2 4⟩,
⟨3,1,9,13,cone [3, 7, 11, 12, 17],quad 11 2⟩,
⟨3,1,10,11,cone [4, 5, 8, 11, 12],quad 4 4⟩,
⟨3,1,11,12,[joinK 12 0 0,joinK 12 1 1,quad 9,quad 10,quad 12],joinK 12 1 1 4 4⟩,
⟨3,1,12,12,cone [6, 7, 8, 9, 10, 11],quad 8 4⟩,
⟨4,1,0,15,[quad 14,quad 15,quad 21,joinJ 14 3 16,joinJ 14 11 24],quad 14 1⟩,
⟨4,1,1,14,[quad 7,quad 13,quad 15,joinJ 14 5 18,joinJ 14 11 24],quad 7 3⟩,
⟨4,1,2,14,cone [7, 13, 14, 17, 21],quad 7 4⟩,
⟨4,1,3,17,[joinK 12 13 13,joinK 12 19 19,quad 22,quad 4,quad 5],joinK 12 13 13 3 3⟩,
⟨4,1,4,14,cone [3, 9, 15, 18, 23],quad 3 3⟩,
⟨4,1,5,14,[joinK 12 6 6,quad 3,joinK 12 14 14,quad 17,quad 23],[.s 3 4,.s 3 4,.s 6 4,.s 6 4]⟩,
⟨4,1,6,16,[quad 20,quad 21,quad 25,joinJ 14 3 16,quad 5],quad 21 2⟩,
⟨4,1,7,17,cone [19, 22, 25, 1, 2],quad 19⟩,
⟨4,1,8,15,cone [13, 15, 19, 23, 25],quad 15 4⟩,
⟨4,1,9,17,cone [16, 20, 24, 25, 4],quad 24 2⟩,
⟨4,1,10,15,cone [17, 18, 21, 24, 25],quad 17 4⟩,
⟨4,1,11,16,[joinK 12 13 13,joinK 12 14 14,quad 22,quad 23,quad 25],joinK 12 14 14 4 4⟩,
⟨4,1,12,16,cone [19, 20, 21, 22, 23, 24],quad 21 4⟩]⟩,
⟨0,0,0,0,0,[(2,-2,1),(-1,2,1),(-2,2,-2),(1,-2,-1)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨3,2,0,11,out0A 1 2 8 16 3 11,[.s 1 1]⟩,
⟨3,2,1,10,[goTo 15 20,[.s 0 0],[.s 2 0],goTo 16 5,goTo 16 11],goTo 15 20 3⟩,
⟨3,2,2,10,out2A 15 20 0 1 4 8,goTo 15 20 4⟩,
⟨3,2,3,12,[goTo 42 0,goTo 42 6,[.s 9 0],goTo 14 4,goTo 14 5],goTo 42 0 3⟩,
⟨3,2,4,9,out4A 15 16 22 2 5 10,goTo 15 16 3⟩,
⟨3,2,5,9,out5A 13 6 15 16 42 1,goTo 13 6 4⟩,
⟨3,2,6,12,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 16 3,goTo 45 5],[.s 8 2]⟩,
⟨3,2,7,12,out7A 6 9 12 14 1 2,[.s 12 1]⟩,
⟨3,2,8,11,tip [0, 2, 6, 10, 12],[.s 2 4]⟩,
⟨3,2,9,12,out9A 3 7 11 12 14 4,[.s 11 2]⟩,
⟨3,2,10,10,tip [4, 5, 8, 11, 12],[.s 4 4]⟩,
⟨3,2,11,11,out11A 42 0 1 9 10 12,goTo 42 1 4⟩,
⟨3,2,12,11,tip [6, 7, 8, 9, 10, 11],[.s 10 4]⟩]⟩,
⟨1,2,1,0,0,[(2,-2,3),(-1,2,1),(1,-2,-1)],2,-2,3,2,0,0,0,0,7,0,0,0,
[⟨5,3,0,18,[pair 1,pair 2,pair 8,[hop 45 16,downK 46 16],[hop 45 24,downK 46 24]],pair 1 1⟩,
⟨5,3,1,17,[[hop 45 7,downK 46 7],pair 0,pair 2,[hop 45 18,downK 46 18],[hop 45 24,downK 46 24]],[hop 45 7 3,downK 46 7 3]⟩,
⟨5,3,2,17,[[hop 45 7,downK 46 7],pair 0,pair 1,pair 4,pair 8],[hop 45 7 4,downK 46 7 4]⟩,
⟨5,3,3,19,[[hop 42 0 0 0 0 0 0 0 1,hop 42 0 0 0 0 0 1 0 2],[hop 42 6 0 0 0 0 0 0 1,hop 42 6 0 0 0 0 1 0 2],pair 9,advanceK 14 4,advanceK 14 5],[hop 42 0 3 0 0 0 0 0 1,hop 42 0 3 0 0 0 1 0 2]⟩,
⟨5,3,4,16,[[hop 45 3,downK 46 3],[hop 45 9,downK 46 9],pair 2,pair 5,pair 10],[hop 45 3 3,downK 46 3 3]⟩,
⟨5,3,5,16,[across 14 6,[hop 45 3,downK 46 3],[hop 42 1 0 0 0 0 0 0 1,hop 42 1 0 0 0 0 1 0 2],pair 4,pair 10],across 14 6 4⟩,
⟨5,3,6,19,[pair 7,pair 8,pair 12,[hop 45 16,downK 46 16],across 46 5],pair 8 2⟩,
⟨5,3,7,19,[pair 6,pair 9,pair 12,advanceK 14 1,advanceK 14 2],pair 12 1⟩,
⟨5,3,8,18,ray [0, 2, 6, 10, 12],pair 2 4⟩,
⟨5,3,9,19,[pair 3,pair 7,pair 11,pair 12,advanceK 14 4],pair 11 2⟩,
⟨5,3,10,17,ray [4, 5, 8, 11, 12],pair 4 4⟩,
⟨5,3,11,18,[[hop 42 0 0 0 0 0 0 0 1,hop 42 0 0 0 0 0 1 0 2],[hop 42 1 0 0 0 0 0 0 1,hop 42 1 0 0 0 0 1 0 2],pair 9,pair 10,pair 12],[hop 42 1 4 0 0 0 0 0 1,hop 42 1 4 0 0 0 1 0 2]⟩,
⟨5,3,12,18,ray [6, 7, 8, 9, 10, 11],pair 10 4⟩]⟩,
⟨1,2,2,0,0,[(-1,2,2),(2,-2,1),(-2,2,-2)],-1,2,2,2,0,0,0,0,8,0,0,0,
[⟨4,3,0,15,out0B 1 2 8 16 16 24,pair 1 1⟩,
⟨4,3,1,14,[across 16 7,pair 0,pair 2,across 16 18,across 16 24],across 16 7 3⟩,
⟨4,3,2,14,out2B 16 7 0 1 4 8,across 16 7 4⟩,
⟨4,3,3,15,[[hop 14 0,downKToJ 46 0],[hop 14 6,downKToJ 46 6],pair 9,[hop 44 4,downKToJ 46 17],[hop 44 5,downKToJ 46 18]],[hop 14 0 3,downKToJ 46 0 3]⟩,
⟨4,3,4,13,out4B 16 3 9 2 5 10,across 16 3 3⟩,
⟨4,3,5,13,[[hop 43 6,.s 19 0],across 16 3,[hop 14 1,downKToJ 46 1],pair 4,pair 10],[hop 43 6 4,.s 19 4]⟩,
⟨4,3,6,16,[pair 7,pair 8,pair 12,across 16 16,pair 18],pair 8 2⟩,
⟨4,3,7,16,[pair 6,pair 9,pair 12,[hop 44 1,downKToJ 46 14],[hop 44 2,downKToJ 46 15]],pair 9 1⟩,
⟨4,3,8,15,ray [0, 2, 6, 10, 12],pair 2 4⟩,
⟨4,3,9,15,[pair 3,pair 7,pair 11,pair 12,[hop 44 4,downKToJ 46 17]],pair 11 2⟩,
⟨4,3,10,14,ray [4, 5, 8, 11, 12],pair 4 4⟩,
⟨4,3,11,14,[[hop 14 0,downKToJ 46 0],[hop 14 1,downKToJ 46 1],pair 9,pair 10,pair 12],[hop 14 1 4,downKToJ 46 1 4]⟩,
⟨4,3,12,15,ray [6, 7, 8, 9, 10, 11],pair 10 4⟩,
⟨5,4,0,19,[pair 14,pair 15,pair 21,advanceK 16 3,advanceK 16 11],pair 14 1⟩,
⟨5,4,1,18,[across 16 20,pair 13,pair 15,advanceK 16 5,advanceK 16 11],across 16 20 3⟩,
⟨5,4,2,18,out2B 16 20 13 14 17 21,across 16 20 4⟩,
⟨5,4,3,19,[[hop 44 0,downKToJ 46 13],[hop 44 6,downKToJ 46 19],pair 22,turnK 46 4,turnK 46 5],[hop 44 0 3,downKToJ 46 13 3]⟩,
⟨5,4,4,17,out4B 16 16 22 15 18 23,across 16 16 3⟩,
⟨5,4,5,17,[pair 6,across 16 16,[hop 44 1,downKToJ 46 14],pair 17,pair 23],pair 6 4⟩,
⟨5,4,6,20,[pair 20,pair 21,pair 25,advanceK 16 3,pair 5],pair 21 2⟩,
⟨5,4,7,20,[pair 19,pair 22,pair 25,turnK 46 1,turnK 46 2],pair 22 1⟩,
⟨5,4,8,19,ray [13, 15, 19, 23, 25],pair 15 4⟩,
⟨5,4,9,19,[pair 16,pair 20,pair 24,pair 25,turnK 46 4],pair 24 2⟩,
⟨5,4,10,18,ray [17, 18, 21, 24, 25],pair 17 4⟩,
⟨5,4,11,18,[[hop 44 0,downKToJ 46 13],[hop 44 1,downKToJ 46 14],pair 22,pair 23,pair 25],[hop 44 1 4,downKToJ 46 14 4]⟩,
⟨5,4,12,19,ray [19, 20, 21, 22, 23, 24],pair 23 4⟩]⟩,
⟨2,2,1,2,2,[(2,-2,3),(-1,2,2)],2,-2,3,2,-1,2,2,2,7,8,8,7,
[⟨6,4,0,22,[quad 1,quad 2,quad 8,startJ 45 3 3,startJ 45 11 11],quad 1 1⟩,
⟨6,4,1,21,[joinJ 45 20 20,quad 0,quad 2,startJ 45 5 5,startJ 45 11 11],joinJ 45 20 20 3 3⟩,
⟨6,4,2,21,[joinJ 45 20 20,quad 0,quad 1,quad 4,quad 8],joinJ 45 20 20 4 4⟩,
⟨6,4,3,22,[startK 14 0 0,startK 14 6 6,quad 9,startK 44 4 17,startK 44 5 18],startK 14 0 0 3 3⟩,
⟨6,4,4,20,[joinJ 45 16 16,joinJ 45 22 22,quad 2,quad 5,quad 10],joinJ 45 16 16 3 3⟩,
⟨6,4,5,20,[joinK 44 6 19,joinJ 45 16 16,startK 14 1 1,quad 4,quad 10],joinK 44 6 19 4 4⟩,
⟨6,4,6,23,[quad 7,quad 8,quad 12,startJ 45 3 3,quad 18],quad 8 2⟩,
⟨6,4,7,23,[quad 6,quad 9,quad 12,startK 44 1 14,startK 44 2 15],quad 9 1⟩,
⟨6,4,8,22,cone [0, 2, 6, 10, 12],quad 2 4⟩,
⟨6,4,9,22,[quad 3,quad 7,quad 11,quad 12,startK 44 4 17],quad 11 2⟩,
⟨6,4,10,21,cone [4, 5, 8, 11, 12],quad 4 4⟩,
⟨6,4,11,21,[startK 14 0 0,startK 14 1 1,quad 9,quad 10,quad 12],startK 14 1 1 4 4⟩,
⟨6,4,12,22,cone [6, 7, 8, 9, 10, 11],quad 10 4⟩,
⟨7,5,0,26,[quad 14,quad 15,quad 21,startJ 45 16 16,startJ 45 24 24],quad 14 1⟩,
⟨7,5,1,25,[startJ 45 7 7,quad 13,quad 15,startJ 45 18 18,startJ 45 24 24],startJ 45 7 7 3 3⟩,
⟨7,5,2,25,[startJ 45 7 7,quad 13,quad 14,quad 17,quad 21],startJ 45 7 7 4 4⟩,
⟨7,5,3,26,[startK 44 0 13,startK 44 6 19,quad 22,quad 4,quad 5],startK 44 0 13 3 3⟩,
⟨7,5,4,24,[startJ 45 3 3,startJ 45 9 9,quad 15,quad 18,quad 23],startJ 45 3 3 3 3⟩,
⟨7,5,5,24,[quad 6,startJ 45 3 3,startK 44 1 14,quad 17,quad 23],quad 6 4⟩,
⟨7,5,6,27,[quad 20,quad 21,quad 25,startJ 45 16 16,quad 5],quad 21 2⟩,
⟨7,5,7,27,cone [19, 22, 25, 1, 2],quad 22 1⟩,
⟨7,5,8,26,cone [13, 15, 19, 23, 25],quad 15 4⟩,
⟨7,5,9,26,cone [16, 20, 24, 25, 4],quad 24 2⟩,
⟨7,5,10,25,cone [17, 18, 21, 24, 25],quad 17 4⟩,
⟨7,5,11,25,[startK 44 0 13,startK 44 1 14,quad 22,quad 23,quad 25],startK 44 1 14 4 4⟩,
⟨7,5,12,26,cone [19, 20, 21, 22, 23, 24],quad 23 4⟩]⟩,
⟨2,2,2,1,2,[(2,-1,1),(-2,2,1)],2,-1,1,2,-2,2,1,2,8,7,7,8,
[⟨2,3,0,11,[quad 1,quad 2,quad 8,joinJ 18 3 16,joinJ 18 11 24],quad 2 1⟩,
⟨2,3,1,11,[[hop 48 7,.s 7 0,hop 49 7 0 0 1,.s 7 0],quad 0,quad 2,joinJ 18 5 18,joinJ 18 11 24],[hop 48 7 3,.s 7 3,hop 49 7 3 0 1,.s 7 3]⟩,
⟨2,3,2,10,[[hop 48 7,.s 7 0,hop 49 7 0 0 1,.s 7 0],quad 0,quad 1,quad 4,quad 8],quad 4 2⟩,
⟨2,3,3,9,[[hop 15 13,downK 16 13,.s 13 0,.s 13 0],[hop 15 19,downK 16 19,.s 19 0,.s 19 0],quad 9,joinK 16 4 4,joinK 16 5 5],[hop 15 13 3,downK 16 13 3,.s 13 3,.s 13 3]⟩,
⟨2,3,4,9,[[hop 48 3,.s 3 0,hop 49 3 0 0 1,.s 3 0],[hop 48 9,.s 9 0,hop 49 9 0 0 1,.s 9 0],quad 2,quad 5,quad 10],[hop 48 3 3,.s 3 3,hop 49 3 3 0 1,.s 3 3]⟩,
⟨2,3,5,8,[[hop 17 6,.s 19 0,hop 18 6 0 0 1,.s 19 0],[hop 48 3,.s 3 0,hop 49 3 0 0 1,.s 3 0],[hop 15 14,downK 16 14,.s 14 0,.s 14 0],quad 4,quad 10],[hop 17 6 4,.s 19 4,hop 18 6 4 0 1,.s 19 4]⟩,
⟨2,3,6,11,[quad 7,quad 8,quad 12,joinJ 18 3 16,quad 18],quad 8 2⟩,
⟨2,3,7,11,[quad 6,quad 9,quad 12,joinK 16 1 1,joinK 16 2 2],quad 9 1⟩,
⟨2,3,8,10,cone [0, 2, 6, 10, 12],quad 10 2⟩,
⟨2,3,9,10,[quad 3,quad 7,quad 11,quad 12,joinK 16 4 4],quad 3 2⟩,
⟨2,3,10,9,cone [4, 5, 8, 11, 12],quad 5 4⟩,
⟨2,3,11,9,[[hop 15 13,downK 16 13,.s 13 0,.s 13 0],[hop 15 14,downK 16 14,.s 14 0,.s 14 0],quad 9,quad 10,quad 12],[hop 15 13 4,downK 16 13 4,.s 13 4,.s 13 4]⟩,
⟨2,3,12,10,cone [6, 7, 8, 9, 10, 11],quad 10 4⟩,
⟨3,4,0,15,cone [14, 15, 21, 3, 11],quad 15 1⟩,
⟨3,4,1,15,[joinJ 18 7 20,quad 13,quad 15,quad 5,quad 11],joinJ 18 7 20 3 3⟩,
⟨3,4,2,14,[joinJ 18 7 20,quad 13,quad 14,quad 17,quad 21],quad 17 2⟩,
⟨3,4,3,13,[joinK 16 0 0,joinK 16 6 6,quad 22,joinK 16 17 17,joinK 16 18 18],joinK 16 0 0 3 3⟩,
⟨3,4,4,13,[joinJ 18 3 16,joinJ 18 9 22,quad 15,quad 18,quad 23],joinJ 18 3 16 3 3⟩,
⟨3,4,5,12,[quad 6,joinJ 18 3 16,joinK 16 1 1,quad 17,quad 23],quad 6 4⟩,
⟨3,4,6,15,cone [20, 21, 25, 3, 5],quad 21 2⟩,
⟨3,4,7,15,[quad 19,quad 22,quad 25,joinK 16 14 14,joinK 16 15 15],quad 22 1⟩,
⟨3,4,8,14,cone [13, 15, 19, 23, 25],quad 23 2⟩,
⟨3,4,9,14,[quad 16,quad 20,quad 24,quad 25,joinK 16 17 17],quad 16 2⟩,
⟨3,4,10,13,cone [17, 18, 21, 24, 25],quad 18 4⟩,
⟨3,4,11,13,[joinK 16 0 0,joinK 16 1 1,quad 22,quad 23,quad 25],joinK 16 0 0 4 4⟩,
⟨3,4,12,14,cone [19, 20, 21, 22, 23, 24],quad 23 4⟩]⟩,
⟨0,0,0,0,0,[(2,0,1),(-2,1,1),(-2,0,-2),(2,-1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨1,3,0,11,out0A 1 2 8 50 3 11,[.s 2 1]⟩,
⟨1,3,1,11,[goTo 20 7,[.s 0 0],[.s 2 0],goTo 50 5,goTo 50 11],goTo 20 7 3⟩,
⟨1,3,2,10,out2A 20 7 0 1 4 8,[.s 4 2]⟩,
⟨1,3,3,8,[goTo 17 0,goTo 17 6,[.s 9 0],goTo 47 4,goTo 47 5],goTo 17 0 3⟩,
⟨1,3,4,9,out4A 20 3 9 2 5 10,goTo 20 3 3⟩,
⟨1,3,5,8,out5A 19 19 20 3 17 1,goTo 19 19 4⟩,
⟨1,3,6,10,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 50 3,goTo 18 5],[.s 12 0]⟩,
⟨1,3,7,10,out7A 6 9 12 47 1 2,[.s 9 1]⟩,
⟨1,3,8,10,tip [0, 2, 6, 10, 12],[.s 10 2]⟩,
⟨1,3,9,9,out9A 3 7 11 12 47 4,[.s 3 2]⟩,
⟨1,3,10,9,tip [4, 5, 8, 11, 12],[.s 5 4]⟩,
⟨1,3,11,8,out11A 17 0 1 9 10 12,goTo 17 0 4⟩,
⟨1,3,12,9,tip [6, 7, 8, 9, 10, 11],[.s 11 4]⟩]⟩,
⟨1,1,2,0,0,[(2,0,3),(-2,1,1),(2,-1,-1)],2,0,3,2,0,0,0,0,7,0,0,0,
[⟨2,5,0,18,out0B 1 2 8 51 3 11,pair 2 1⟩,
⟨2,5,1,18,[[hop 50 20,downK 51 20],pair 0,pair 2,across 51 5,across 51 11],[hop 50 20 3,downK 51 20 3]⟩,
⟨2,5,2,17,[[hop 50 20,downK 51 20],pair 0,pair 1,pair 4,pair 8],pair 4 2⟩,
⟨2,5,3,15,[across 18 0,across 18 6,pair 9,[hop 47 4 0 0 0 0 0 0 1,hop 47 4 0 0 0 0 1 0 2],[hop 47 5 0 0 0 0 0 0 1,hop 47 5 0 0 0 0 1 0 2]],across 18 0 3⟩,
⟨2,5,4,16,[[hop 50 16,downK 51 16],[hop 50 22,downK 51 22],pair 2,pair 5,pair 10],[hop 50 16 3,downK 51 16 3]⟩,
⟨2,5,5,15,[[hop 50 6,downK 51 6],[hop 50 16,downK 51 16],across 18 1,pair 4,pair 10],[hop 50 6 4,downK 51 6 4]⟩,
⟨2,5,6,17,[pair 7,pair 8,pair 12,across 51 3,advanceK 18 5],pair 12⟩,
⟨2,5,7,17,[pair 6,pair 9,pair 12,[hop 47 1 0 0 0 0 0 0 1,hop 47 1 0 0 0 0 1 0 2],[hop 47 2 0 0 0 0 0 0 1,hop 47 2 0 0 0 0 1 0 2]],pair 9 1⟩,
⟨2,5,8,17,ray [0, 2, 6, 10, 12],pair 10 2⟩,
⟨2,5,9,16,[pair 3,pair 7,pair 11,pair 12,[hop 47 4 0 0 0 0 0 0 1,hop 47 4 0 0 0 0 1 0 2]],pair 3 2⟩,
⟨2,5,10,16,ray [4, 5, 8, 11, 12],pair 5 4⟩,
⟨2,5,11,15,out11B 18 0 1 9 10 12,across 18 0 4⟩,
⟨2,5,12,16,ray [6, 7, 8, 9, 10, 11],pair 11 4⟩]⟩,
⟨1,0,2,0,0,[(-2,1,2),(2,0,1),(-2,0,-2)],-2,1,2,2,0,0,0,0,8,0,0,0,
[⟨1,4,0,15,ray [1, 2, 8, 16, 24],pair 2 1⟩,
⟨1,4,1,15,[across 20 20,pair 0,pair 2,pair 18,pair 24],across 20 20 3⟩,
⟨1,4,2,14,out2B 20 20 0 1 4 8,pair 4 2⟩,
⟨1,4,3,11,[[hop 48 0,.s 13 0],[hop 48 6,.s 19 0],pair 9,[hop 18 4,downKToJ 51 4],[hop 18 5,downKToJ 51 5]],[hop 48 6 3,.s 19 3]⟩,
⟨1,4,4,13,out4B 20 16 22 2 5 10,across 20 16 3⟩,
⟨1,4,5,12,[across 20 6,across 20 16,[hop 48 1,.s 14 0],pair 4,pair 10],across 20 6 4⟩,
⟨1,4,6,14,[pair 7,pair 8,pair 12,pair 16,[hop 49 5,downKToJ 51 18]],pair 7⟩,
⟨1,4,7,13,[pair 6,pair 9,pair 12,[hop 18 1,downKToJ 51 1],[hop 18 2,downKToJ 51 2]],pair 9 1⟩,
⟨1,4,8,14,ray [0, 2, 6, 10, 12],pair 10 2⟩,
⟨1,4,9,12,[pair 3,pair 7,pair 11,pair 12,[hop 18 4,downKToJ 51 4]],pair 3 2⟩,
⟨1,4,10,13,ray [4, 5, 8, 11, 12],pair 5 4⟩,
⟨1,4,11,12,[[hop 48 0,.s 13 0],[hop 48 1,.s 14 0],pair 9,pair 10,pair 12],[hop 48 0 4,.s 13 4]⟩,
⟨1,4,12,13,ray [6, 7, 8, 9, 10, 11],pair 9 3⟩,
⟨1,5,0,19,ray [14, 15, 21, 3, 11],pair 15 1⟩,
⟨1,5,1,19,[advanceK 20 7,pair 13,pair 15,pair 5,pair 11],advanceK 20 7 3⟩,
⟨1,5,2,18,[advanceK 20 7,pair 13,pair 14,pair 17,pair 21],pair 17 2⟩,
⟨1,5,3,15,[pair 0,pair 6,pair 22,[hop 49 4,downKToJ 51 17],[hop 49 5,downKToJ 51 18]],pair 6 3⟩,
⟨1,5,4,17,[advanceK 20 3,advanceK 20 9,pair 15,pair 18,pair 23],advanceK 20 3 3⟩,
⟨1,5,5,16,[across 20 19,advanceK 20 3,pair 1,pair 17,pair 23],across 20 19 4⟩,
⟨1,5,6,18,[pair 20,pair 21,pair 25,pair 3,turnK 51 5],pair 20⟩,
⟨1,5,7,17,[pair 19,pair 22,pair 25,[hop 49 1,downKToJ 51 14],[hop 49 2,downKToJ 51 15]],pair 22 1⟩,
⟨1,5,8,18,ray [13, 15, 19, 23, 25],pair 23 2⟩,
⟨1,5,9,16,[pair 16,pair 20,pair 24,pair 25,[hop 49 4,downKToJ 51 17]],pair 16 2⟩,
⟨1,5,10,17,ray [17, 18, 21, 24, 25],pair 18 4⟩,
⟨1,5,11,16,ray [0, 1, 22, 23, 25],pair 0 4⟩,
⟨1,5,12,17,ray [19, 20, 21, 22, 23, 24],pair 22 3⟩]⟩,
⟨2,1,2,0,2,[(2,0,3),(-2,1,2)],2,0,3,2,-2,1,2,2,7,8,8,7,
[⟨2,6,0,22,cone [1, 2, 8, 16, 24],quad 2 1⟩,
⟨2,6,1,22,[startJ 50 7 7,quad 0,quad 2,quad 18,quad 24],startJ 50 7 7 3 3⟩,
⟨2,6,2,21,[startJ 50 7 7,quad 0,quad 1,quad 4,quad 8],quad 4 2⟩,
⟨2,6,3,18,[joinK 49 0 13,joinK 49 6 19,quad 9,startK 18 4 4,startK 18 5 5],joinK 49 6 19 3 3⟩,
⟨2,6,4,20,[startJ 50 3 3,startJ 50 9 9,quad 2,quad 5,quad 10],startJ 50 3 3 3 3⟩,
⟨2,6,5,19,[joinJ 50 19 19,startJ 50 3 3,joinK 49 1 14,quad 4,quad 10],joinJ 50 19 19 4 4⟩,
⟨2,6,6,21,[quad 7,quad 8,quad 12,quad 16,startK 49 5 18],quad 7⟩,
⟨2,6,7,20,[quad 6,quad 9,quad 12,startK 18 1 1,startK 18 2 2],quad 9 1⟩,
⟨2,6,8,21,cone [0, 2, 6, 10, 12],quad 10 2⟩,
⟨2,6,9,19,[quad 3,quad 7,quad 11,quad 12,startK 18 4 4],quad 3 2⟩,
⟨2,6,10,20,cone [4, 5, 8, 11, 12],quad 5 4⟩,
⟨2,6,11,19,[joinK 49 0 13,joinK 49 1 14,quad 9,quad 10,quad 12],joinK 49 0 13 4 4⟩,
⟨2,6,12,20,cone [6, 7, 8, 9, 10, 11],quad 9 3⟩,
⟨2,7,0,26,cone [14, 15, 21, 3, 11],quad 15 1⟩,
⟨2,7,1,26,[startJ 50 20 20,quad 13,quad 15,quad 5,quad 11],startJ 50 20 20 3 3⟩,
⟨2,7,2,25,[startJ 50 20 20,quad 13,quad 14,quad 17,quad 21],quad 17 2⟩,
⟨2,7,3,22,[quad 0,quad 6,quad 22,startK 49 4 17,startK 49 5 18],quad 6 3⟩,
⟨2,7,4,24,[startJ 50 16 16,startJ 50 22 22,quad 15,quad 18,quad 23],startJ 50 16 16 3 3⟩,
⟨2,7,5,23,[startJ 50 6 6,startJ 50 16 16,quad 1,quad 17,quad 23],startJ 50 6 6 4 4⟩,
⟨2,7,6,25,cone [20, 21, 25, 3, 5],quad 20⟩,
⟨2,7,7,24,[quad 19,quad 22,quad 25,startK 49 1 14,startK 49 2 15],quad 22 1⟩,
⟨2,7,8,25,cone [13, 15, 19, 23, 25],quad 23 2⟩,
⟨2,7,9,23,[quad 16,quad 20,quad 24,quad 25,startK 49 4 17],quad 16 2⟩,
⟨2,7,10,24,cone [17, 18, 21, 24, 25],quad 18 4⟩,
⟨2,7,11,23,cone [0, 1, 22, 23, 25],quad 0 4⟩,
⟨2,7,12,24,cone [19, 20, 21, 22, 23, 24],quad 22 3⟩]⟩,
⟨2,0,2,-1,1,[(1,1,1),(-2,0,1)],1,1,1,2,-2,0,1,2,8,7,7,8,
[⟨-1,2,0,11,cone [1, 2, 8, 16, 24],quad 8⟩,
⟨-1,2,1,12,[joinJ 22 7 20,quad 0,quad 2,quad 18,quad 24],quad 0⟩,
⟨-1,2,2,11,[joinJ 22 7 20,quad 0,quad 1,quad 4,quad 8],quad 4 2⟩,
⟨-1,2,3,7,[[hop 21 0,.s 13 0,hop 22 0 0 0 1,.s 13 0],[hop 21 6,.s 19 0,hop 22 6 0 0 1,.s 19 0],quad 9,[hop 19 17,downK 20 17,.s 17 0,.s 17 0],[hop 19 18,downK 20 18,.s 18 0,.s 18 0]],[hop 21 6 3,.s 19 3,hop 22 6 3 0 1,.s 19 3]⟩,
⟨-1,2,4,10,[joinJ 22 3 16,joinJ 22 9 22,quad 2,quad 5,quad 10],quad 5 3⟩,
⟨-1,2,5,9,[[hop 53 6,.s 6 0,hop 54 6 0 0 1,.s 6 0],joinJ 22 3 16,[hop 21 1,.s 14 0,hop 22 1 0 0 1,.s 14 0],quad 4,quad 10],[hop 21 1 3,.s 14 3,hop 22 1 3 0 1,.s 14 3]⟩,
⟨-1,2,6,10,[quad 7,quad 8,quad 12,quad 16,joinK 20 5 5],quad 7⟩,
⟨-1,2,7,9,[quad 6,quad 9,quad 12,[hop 19 14,downK 20 14,.s 14 0,.s 14 0],[hop 19 15,downK 20 15,.s 15 0,.s 15 0]],quad 9 1⟩,
⟨-1,2,8,10,cone [0, 2, 6, 10, 12],quad 10 2⟩,
⟨-1,2,9,8,[quad 3,quad 7,quad 11,quad 12,[hop 19 17,downK 20 17,.s 17 0,.s 17 0]],quad 3 2⟩,
⟨-1,2,10,9,cone [4, 5, 8, 11, 12],quad 11 3⟩,
⟨-1,2,11,8,[[hop 21 0,.s 13 0,hop 22 0 0 0 1,.s 13 0],[hop 21 1,.s 14 0,hop 22 1 0 0 1,.s 14 0],quad 9,quad 10,quad 12],[hop 21 0 4,.s 13 4,hop 22 0 4 0 1,.s 13 4]⟩,
⟨-1,2,12,9,cone [6, 7, 8, 9, 10, 11],quad 9 3⟩,
⟨-1,3,0,15,cone [14, 15, 21, 3, 11],quad 21⟩,
⟨-1,3,1,16,cone [7, 13, 15, 5, 11],quad 13⟩,
⟨-1,3,2,15,cone [7, 13, 14, 17, 21],quad 17 2⟩,
⟨-1,3,3,11,[quad 0,quad 6,quad 22,joinK 20 4 4,joinK 20 5 5],quad 6 3⟩,
⟨-1,3,4,14,cone [3, 9, 15, 18, 23],quad 18 3⟩,
⟨-1,3,5,13,[joinJ 22 6 19,quad 3,quad 1,quad 17,quad 23],quad 1 3⟩,
⟨-1,3,6,14,[quad 20,quad 21,quad 25,quad 3,joinK 20 18 18],quad 20⟩,
⟨-1,3,7,13,[quad 19,quad 22,quad 25,joinK 20 1 1,joinK 20 2 2],quad 22 1⟩,
⟨-1,3,8,14,cone [13, 15, 19, 23, 25],quad 23 2⟩,
⟨-1,3,9,12,[quad 16,quad 20,quad 24,quad 25,joinK 20 4 4],quad 16 2⟩,
⟨-1,3,10,13,cone [17, 18, 21, 24, 25],quad 24 3⟩,
⟨-1,3,11,12,cone [0, 1, 22, 23, 25],quad 0 4⟩,
⟨-1,3,12,13,cone [19, 20, 21, 22, 23, 24],quad 22 3⟩]⟩,
⟨0,0,0,0,0,[(0,2,1),(-1,-1,1),(0,-2,-2),(1,1,-1)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-2,1,0,11,out0A 1 2 8 22 3 11,[.s 8 0]⟩,
⟨-2,1,1,12,[goTo 55 20,[.s 0 0],[.s 2 0],goTo 22 5,goTo 22 11],[.s 0 0]⟩,
⟨-2,1,2,11,out2A 55 20 0 1 4 8,[.s 8 1]⟩,
⟨-2,1,3,7,[goTo 23 0,goTo 23 6,[.s 9 0],goTo 21 4,goTo 21 5],goTo 21 5 1⟩,
⟨-2,1,4,11,out4A 55 16 22 2 5 10,[.s 5 3]⟩,
⟨-2,1,5,10,out5A 24 19 55 16 23 1,goTo 23 1 3⟩,
⟨-2,1,6,9,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 22 3,goTo 52 5],[.s 7 0]⟩,
⟨-2,1,7,8,out7A 6 9 12 21 1 2,goTo 21 2⟩,
⟨-2,1,8,10,tip [0, 2, 6, 10, 12],[.s 6 1]⟩,
⟨-2,1,9,8,out9A 3 7 11 12 21 4,[.s 3 2]⟩,
⟨-2,1,10,10,tip [4, 5, 8, 11, 12],[.s 11 3]⟩,
⟨-2,1,11,9,out11A 23 0 1 9 10 12,goTo 23 0 4⟩,
⟨-2,1,12,9,tip [6, 7, 8, 9, 10, 11],[.s 7 2]⟩]⟩,
⟨1,-1,1,0,0,[(0,2,3),(-1,-1,1),(1,1,-1)],0,2,3,2,0,0,0,0,7,0,0,0,
[⟨-3,2,0,18,[pair 1,pair 2,pair 8,advanceK 22 3,advanceK 22 11],pair 8⟩,
⟨-3,2,1,19,[across 56 20,pair 0,pair 2,advanceK 22 5,advanceK 22 11],pair 0⟩,
⟨-3,2,2,18,out2B 56 20 0 1 4 8,pair 8 1⟩,
⟨-3,2,3,14,[[hop 55 13,downK 56 13],[hop 55 19,downK 56 19],pair 9,across 22 4,across 22 5],[hop 55 19 3,downK 56 19 3]⟩,
⟨-3,2,4,18,out4B 56 16 22 2 5 10,pair 5 3⟩,
⟨-3,2,5,17,[[hop 55 6,downK 56 6],across 56 16,[hop 55 14,downK 56 14],pair 4,pair 10],[hop 55 14 3,downK 56 14 3]⟩,
⟨-3,2,6,16,[pair 7,pair 8,pair 12,advanceK 22 3,[hop 52 5 0 0 0 0 0 0 1,hop 52 5 0 0 0 0 1 0 2]],pair 7⟩,
⟨-3,2,7,15,out7B 6 9 12 22 1 2,across 22 2⟩,
⟨-3,2,8,17,ray [0, 2, 6, 10, 12],pair 6 1⟩,
⟨-3,2,9,15,out9B 3 7 11 12 22 4,pair 3 2⟩,
⟨-3,2,10,17,ray [4, 5, 8, 11, 12],pair 11 3⟩,
⟨-3,2,11,16,[[hop 55 13,downK 56 13],[hop 55 14,downK 56 14],pair 9,pair 10,pair 12],[hop 55 13 4,downK 56 13 4]⟩,
⟨-3,2,12,16,ray [6, 7, 8, 9, 10, 11],pair 7 2⟩]⟩,
⟨1,-2,0,0,0,[(-1,-1,2),(0,2,1),(0,-2,-2)],-1,-1,2,2,0,0,0,0,8,0,0,0,
[⟨-4,1,0,19,[pair 1,pair 2,pair 8,turnK 56 16,turnK 56 24],pair 8⟩,
⟨-4,1,1,20,[pair 20,pair 0,pair 2,turnK 56 18,turnK 56 24],pair 0⟩,
⟨-4,1,2,19,ray [20, 0, 1, 4, 8],pair 8 1⟩,
⟨-4,1,3,15,[across 24 0,across 24 6,pair 9,pair 17,pair 18],pair 18 1⟩,
⟨-4,1,4,19,ray [16, 22, 2, 5, 10],pair 5 3⟩,
⟨-4,1,5,18,[advanceK 24 19,pair 16,across 24 1,pair 4,pair 10],across 24 1 3⟩,
⟨-4,1,6,17,[pair 7,pair 8,pair 12,turnK 56 16,[hop 54 5,downKToJ 56 5]],pair 7⟩,
⟨-4,1,7,16,ray [6, 9, 12, 14, 15],pair 15⟩,
⟨-4,1,8,18,ray [0, 2, 6, 10, 12],pair 6 1⟩,
⟨-4,1,9,16,ray [3, 7, 11, 12, 17],pair 3 2⟩,
⟨-4,1,10,18,ray [4, 5, 8, 11, 12],pair 11 3⟩,
⟨-4,1,11,17,out11B 24 0 1 9 10 12,across 24 0 4⟩,
⟨-4,1,12,17,ray [6, 7, 8, 9, 10, 11],pair 7 2⟩,
⟨-3,1,0,15,[pair 14,pair 15,pair 21,[hop 54 3,downKToJ 56 3],[hop 54 11,downKToJ 56 11]],pair 21⟩,
⟨-3,1,1,16,[pair 7,pair 13,pair 15,[hop 54 5,downKToJ 56 5],[hop 54 11,downKToJ 56 11]],pair 13⟩,
⟨-3,1,2,15,ray [7, 13, 14, 17, 21],pair 21 1⟩,
⟨-3,1,3,11,[across 24 13,across 24 19,pair 22,[hop 53 4,.s 4 0],[hop 53 5,.s 5 0]],[hop 53 5 1,.s 5 1]⟩,
⟨-3,1,4,15,ray [3, 9, 15, 18, 23],pair 18 3⟩,
⟨-3,1,5,14,[across 24 6,pair 3,across 24 14,pair 17,pair 23],across 24 14 3⟩,
⟨-3,1,6,13,[pair 20,pair 21,pair 25,[hop 54 3,downKToJ 56 3],[hop 22 5,downKToJ 56 18]],pair 20⟩,
⟨-3,1,7,12,[pair 19,pair 22,pair 25,[hop 53 1,.s 1 0],[hop 53 2,.s 2 0]],[hop 53 2,.s 2 0]⟩,
⟨-3,1,8,14,ray [13, 15, 19, 23, 25],pair 19 1⟩,
⟨-3,1,9,12,[pair 16,pair 20,pair 24,pair 25,[hop 53 4,.s 4 0]],pair 16 2⟩,
⟨-3,1,10,14,ray [17, 18, 21, 24, 25],pair 24 3⟩,
⟨-3,1,11,13,out11B 24 13 14 22 23 25,across 24 13 4⟩,
⟨-3,1,12,13,ray [19, 20, 21, 22, 23, 24],pair 20 2⟩]⟩,
⟨2,-1,1,-2,0,[(0,2,3),(-1,-1,2)],0,2,3,2,-1,-1,2,2,7,8,8,7,
[⟨-5,2,0,26,cone [1, 2, 8, 16, 24],quad 8⟩,
⟨-5,2,1,27,cone [20, 0, 2, 18, 24],quad 0⟩,
⟨-5,2,2,26,cone [20, 0, 1, 4, 8],quad 8 1⟩,
⟨-5,2,3,22,[startJ 55 13 13,startJ 55 19 19,quad 9,quad 17,quad 18],startJ 55 19 19 3 3⟩,
⟨-5,2,4,26,cone [16, 22, 2, 5, 10],quad 5 3⟩,
⟨-5,2,5,25,[startJ 55 6 6,quad 16,startJ 55 14 14,quad 4,quad 10],startJ 55 14 14 3 3⟩,
⟨-5,2,6,24,[quad 7,quad 8,quad 12,quad 16,startK 54 5 5],quad 7⟩,
⟨-5,2,7,23,cone [6, 9, 12, 14, 15],quad 15⟩,
⟨-5,2,8,25,cone [0, 2, 6, 10, 12],quad 6 1⟩,
⟨-5,2,9,23,cone [3, 7, 11, 12, 17],quad 3 2⟩,
⟨-5,2,10,25,cone [4, 5, 8, 11, 12],quad 11 3⟩,
⟨-5,2,11,24,[startJ 55 13 13,startJ 55 14 14,quad 9,quad 10,quad 12],startJ 55 13 13 4 4⟩,
⟨-5,2,12,24,cone [6, 7, 8, 9, 10, 11],quad 7 2⟩,
⟨-4,2,0,22,[quad 14,quad 15,quad 21,startK 54 3 3,startK 54 11 11],quad 21⟩,
⟨-4,2,1,23,[quad 7,quad 13,quad 15,startK 54 5 5,startK 54 11 11],quad 13⟩,
⟨-4,2,2,22,cone [7, 13, 14, 17, 21],quad 21 1⟩,
⟨-4,2,3,18,[joinJ 55 0 0,joinJ 55 6 6,quad 22,joinK 54 4 4,joinK 54 5 5],joinJ 55 6 6 3 3⟩,
⟨-4,2,4,22,cone [3, 9, 15, 18, 23],quad 18 3⟩,
⟨-4,2,5,21,[startJ 55 19 19,quad 3,joinJ 55 1 1,quad 17,quad 23],joinJ 55 1 1 3 3⟩,
⟨-4,2,6,20,[quad 20,quad 21,quad 25,startK 54 3 3,startK 22 5 18],quad 20⟩,
⟨-4,2,7,19,[quad 19,quad 22,quad 25,joinK 54 1 1,joinK 54 2 2],joinK 54 2 2⟩,
⟨-4,2,8,21,cone [13, 15, 19, 23, 25],quad 19 1⟩,
⟨-4,2,9,19,[quad 16,quad 20,quad 24,quad 25,joinK 54 4 4],quad 16 2⟩,
⟨-4,2,10,21,cone [17, 18, 21, 24, 25],quad 24 3⟩,
⟨-4,2,11,20,[joinJ 55 0 0,joinJ 55 1 1,quad 22,quad 23,quad 25],joinJ 55 0 0 4 4⟩,
⟨-4,2,12,20,cone [19, 20, 21, 22, 23, 24],quad 20 2⟩]⟩,
⟨0,0,0,0,0,[(-1,2,1),(0,-2,1),(1,-2,-1),(0,2,-2)],0,0,0,0,0,0,0,0,0,0,0,0,
[⟨-3,-1,0,11,out0A 1 2 8 24 16 24,goTo 24 16⟩,
⟨-3,-1,1,12,[goTo 58 20,[.s 0 0],[.s 2 0],goTo 24 18,goTo 24 24],[.s 0 0]⟩,
⟨-3,-1,2,12,out2A 58 20 0 1 4 8,[.s 0 1]⟩,
⟨-3,-1,3,10,[goTo 25 0,goTo 25 6,[.s 9 0],goTo 1 4,goTo 1 5],goTo 1 4⟩,
⟨-3,-1,4,12,out4A 58 16 22 2 5 10,[.s 10 0]⟩,
⟨-3,-1,5,12,out5A 2 6 58 16 25 1,[.s 10 1]⟩,
⟨-3,-1,6,10,[[.s 7 0],[.s 8 0],[.s 12 0],goTo 24 16,goTo 23 5],[.s 7 0]⟩,
⟨-3,-1,7,9,out7A 6 9 12 1 1 2,goTo 1 1⟩,
⟨-3,-1,8,11,tip [0, 2, 6, 10, 12],[.s 6 1]⟩,
⟨-3,-1,9,10,out9A 3 7 11 12 1 4,[.s 7 1]⟩,
⟨-3,-1,10,11,tip [4, 5, 8, 11, 12],[.s 12 4]⟩,
⟨-3,-1,11,11,out11A 25 0 1 9 10 12,[.s 9 2]⟩,
⟨-3,-1,12,10,tip [6, 7, 8, 9, 10, 11],[.s 7 2]⟩]⟩,
⟨1,-2,0,0,0,[(-1,2,2),(0,-2,1),(0,2,-2)],-1,2,2,2,0,0,0,0,8,0,0,0,
[⟨-5,-1,0,19,[pair 1,pair 2,pair 8,advanceK 24 16,advanceK 24 24],advanceK 24 16⟩,
⟨-5,-1,1,20,[pair 20,pair 0,pair 2,advanceK 24 18,advanceK 24 24],pair 0⟩,
⟨-5,-1,2,20,ray [20, 0, 1, 4, 8],pair 0 1⟩,
⟨-5,-1,3,17,[[hop 59 0,downK 60 0],[hop 59 6,downK 60 6],pair 9,pair 17,pair 18],pair 17⟩,
⟨-5,-1,4,20,ray [16, 22, 2, 5, 10],pair 10⟩,
⟨-5,-1,5,20,[across 60 19,pair 16,[hop 59 1,downK 60 1],pair 4,pair 10],[hop 59 1 3,downK 60 1 3]⟩,
⟨-5,-1,6,18,[pair 7,pair 8,pair 12,advanceK 24 16,across 24 5],pair 7⟩,
⟨-5,-1,7,17,ray [6, 9, 12, 14, 15],pair 14⟩,
⟨-5,-1,8,19,ray [0, 2, 6, 10, 12],pair 6 1⟩,
⟨-5,-1,9,17,ray [3, 7, 11, 12, 17],pair 17 1⟩,
⟨-5,-1,10,19,ray [4, 5, 8, 11, 12],pair 11 3⟩,
⟨-5,-1,11,18,[[hop 59 0,downK 60 0],[hop 59 1,downK 60 1],pair 9,pair 10,pair 12],pair 9 2⟩,
⟨-5,-1,12,18,ray [6, 7, 8, 9, 10, 11],pair 7 2⟩,
⟨-4,-1,0,15,out0B 14 15 21 24 3 11,across 24 3⟩,
⟨-4,-1,1,16,[pair 7,pair 13,pair 15,across 24 5,across 24 11],pair 13⟩,
⟨-4,-1,2,16,ray [7, 13, 14, 17, 21],pair 13 1⟩,
⟨-4,-1,3,13,[[hop 2 0,downK 60 13],[hop 2 6,downK 60 19],pair 22,[hop 57 4,.s 4 0],[hop 57 5,.s 5 0]],[hop 57 4,.s 4 0]⟩,
⟨-4,-1,4,16,ray [3, 9, 15, 18, 23],pair 23⟩,
⟨-4,-1,5,16,[[hop 59 6,downK 60 6],pair 3,[hop 2 1,downK 60 14],pair 17,pair 23],[hop 2 1 3,downK 60 14 3]⟩,
⟨-4,-1,6,14,[pair 20,pair 21,pair 25,across 24 3,across 24 18],pair 20⟩,
⟨-4,-1,7,13,[pair 19,pair 22,pair 25,[hop 57 1,.s 1 0],[hop 57 2,.s 2 0]],[hop 57 1,.s 1 0]⟩,
⟨-4,-1,8,15,ray [13, 15, 19, 23, 25],pair 19 1⟩,
⟨-4,-1,9,13,[pair 16,pair 20,pair 24,pair 25,[hop 57 4,.s 4 0]],[hop 57 4 1,.s 4 1]⟩,
⟨-4,-1,10,15,ray [17, 18, 21, 24, 25],pair 24 3⟩,
⟨-4,-1,11,14,[[hop 2 0,downK 60 13],[hop 2 1,downK 60 14],pair 22,pair 23,pair 25],pair 22 2⟩,
⟨-4,-1,12,14,ray [19, 20, 21, 22, 23, 24],pair 20 2⟩]⟩,
⟨1,-2,-1,0,0,[(0,-2,3),(-1,2,1),(1,-2,-1)],0,-2,3,2,0,0,0,0,7,0,0,0,
[⟨-5,-2,0,18,[pair 1,pair 2,pair 8,[hop 58 3,downKToJ 60 3],[hop 58 11,downKToJ 60 11]],[hop 58 3,downKToJ 60 3]⟩,
⟨-5,-2,1,19,[turnK 60 20,pair 0,pair 2,[hop 58 5,downKToJ 60 5],[hop 58 11,downKToJ 60 11]],pair 0⟩,
⟨-5,-2,2,19,[turnK 60 20,pair 0,pair 1,pair 4,pair 8],pair 0 1⟩,
⟨-5,-2,3,17,[across 26 0,across 26 6,pair 9,across 2 4,across 2 5],across 2 4⟩,
⟨-5,-2,4,19,[turnK 60 16,turnK 60 22,pair 2,pair 5,pair 10],pair 10⟩,
⟨-5,-2,5,19,[advanceK 2 6,turnK 60 16,across 26 1,pair 4,pair 10],pair 10 1⟩,
⟨-5,-2,6,17,[pair 7,pair 8,pair 12,[hop 58 3,downKToJ 60 3],[hop 58 18,downKToJ 60 18]],pair 7⟩,
⟨-5,-2,7,16,out7B 6 9 12 2 1 2,across 2 1⟩,
⟨-5,-2,8,18,ray [0, 2, 6, 10, 12],pair 6 1⟩,
⟨-5,-2,9,17,out9B 3 7 11 12 2 4,pair 7 1⟩,
⟨-5,-2,10,18,ray [4, 5, 8, 11, 12],pair 12 4⟩,
⟨-5,-2,11,18,out11B 26 0 1 9 10 12,pair 9 2⟩,
⟨-5,-2,12,17,ray [6, 7, 8, 9, 10, 11],pair 7 2⟩]⟩,
⟨2,-2,0,-2,-1,[(-1,2,2),(0,-2,3)],-1,2,2,2,0,-2,3,2,8,7,7,8,
[⟨-7,-2,0,26,[quad 1,quad 2,quad 8,startK 58 3 3,startK 58 11 11],startK 58 3 3⟩,
⟨-7,-2,1,27,[quad 20,quad 0,quad 2,startK 58 5 5,startK 58 11 11],quad 0⟩,
⟨-7,-2,2,27,cone [20, 0, 1, 4, 8],quad 0 1⟩,
⟨-7,-2,3,24,[startJ 59 0 0,startJ 59 6 6,quad 9,quad 17,quad 18],quad 17⟩,
⟨-7,-2,4,27,cone [16, 22, 2, 5, 10],quad 10⟩,
⟨-7,-2,5,27,[quad 19,quad 16,startJ 59 1 1,quad 4,quad 10],startJ 59 1 1 3 3⟩,
⟨-7,-2,6,25,[quad 7,quad 8,quad 12,startK 58 3 3,startK 58 18 18],quad 7⟩,
⟨-7,-2,7,24,cone [6, 9, 12, 14, 15],quad 14⟩,
⟨-7,-2,8,26,cone [0, 2, 6, 10, 12],quad 6 1⟩,
⟨-7,-2,9,24,cone [3, 7, 11, 12, 17],quad 17 1⟩,
⟨-7,-2,10,26,cone [4, 5, 8, 11, 12],quad 11 3⟩,
⟨-7,-2,11,25,[startJ 59 0 0,startJ 59 1 1,quad 9,quad 10,quad 12],quad 9 2⟩,
⟨-7,-2,12,25,cone [6, 7, 8, 9, 10, 11],quad 7 2⟩,
⟨-6,-2,0,22,[quad 14,quad 15,quad 21,startK 58 16 16,startK 58 24 24],startK 58 16 16⟩,
⟨-6,-2,1,23,[quad 7,quad 13,quad 15,startK 58 18 18,startK 58 24 24],quad 13⟩,
⟨-6,-2,2,23,cone [7, 13, 14, 17, 21],quad 13 1⟩,
⟨-6,-2,3,20,[startJ 2 0 13,startJ 2 6 19,quad 22,joinJ 59 4 4,joinJ 59 5 5],joinJ 59 4 4⟩,
⟨-6,-2,4,23,cone [3, 9, 15, 18, 23],quad 23⟩,
⟨-6,-2,5,23,[startJ 59 6 6,quad 3,startJ 2 1 14,quad 17,quad 23],startJ 2 1 14 3 3⟩,
⟨-6,-2,6,21,[quad 20,quad 21,quad 25,startK 58 16 16,joinK 58 5 5],quad 20⟩,
⟨-6,-2,7,20,[quad 19,quad 22,quad 25,joinJ 59 1 1,joinJ 59 2 2],joinJ 59 1 1⟩,
⟨-6,-2,8,22,cone [13, 15, 19, 23, 25],quad 19 1⟩,
⟨-6,-2,9,20,[quad 16,quad 20,quad 24,quad 25,joinJ 59 4 4],joinJ 59 4 4 1 1⟩,
⟨-6,-2,10,22,cone [17, 18, 21, 24, 25],quad 24 3⟩,
⟨-6,-2,11,21,[startJ 2 0 13,startJ 2 1 14,quad 22,quad 23,quad 25],quad 22 2⟩,
⟨-6,-2,12,21,cone [19, 20, 21, 22, 23, 24],quad 20 2⟩]⟩]

/- A separating combination takes one or two inequalities from the first region
and one from the second. The indices come first and missing weights are one. -/
def gap (i j : ℕ) (u : ℕ := 1) (v : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (true, j, v)]

def wedge (i j k : ℕ) (u : ℕ := 1) (v : ℕ := 1) (w : ℕ := 1) : List (Bool × ℕ × ℕ) :=
  [(false, i, u), (false, j, v), (true, k, w)]

/- Row i contains only the certificates separating i from regions j < i.
   For the reverse ordering, swap the hypotheses in no_two_zones. -/
set_option maxRecDepth 100000 in
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [],
  [wedge 0 2 2 2 1 5],
  [wedge 0 2 2 2 1 5,gap 2 3],
  [wedge 0 2 2 1 1 2,wedge 0 2 1 3 1 2,wedge 0 2 1 3 1 2],
  [wedge 0 2 2 1 1 2,wedge 0 2 1 3 1 2,wedge 0 2 1 3 1 2,gap 2 3],
  [wedge 0 2 2 1 2 5,wedge 0 2 1 4 3 5,wedge 0 2 1 4 3 5,wedge 0 2 1 3 1 5,wedge 0 2 1 3 1 5],
  [wedge 0 2 2 1 2 5,wedge 0 2 1 4 3 5,wedge 0 2 1 4 3 5,wedge 0 2 1 3 1 5,wedge 0 2 1 3 1 5,gap 2 3],
  [gap 2 2,wedge 0 2 1 1 2,wedge 0 2 1 1 2,wedge 0 2 1,wedge 0 2 1,wedge 0 2 1 2,wedge 0 2 1 2],
  [gap 2 2,wedge 0 2 1 1 2,wedge 0 2 1 1 2,wedge 0 2 1,wedge 0 2 1,wedge 0 2 1 2,wedge 0 2 1 2,gap 2 3],
  [wedge 0 2 1 1 1 2,wedge 0 2 2 3 1 2,wedge 0 2 2 3 1 2,gap 0 2,gap 0 2,wedge 0 2 1 1 3 2,wedge 0 2 1 1 3 2,wedge 0 2 1 1 1 2,wedge 0 2 1 1 1 2],
  [wedge 0 2 1 1 1 2,wedge 0 2 2 3 1 2,wedge 0 2 2 3 1 2,gap 0 2,gap 0 2,wedge 0 2 1 1 3 2,wedge 0 2 1 1 3 2,wedge 0 2 1 1 1 2,wedge 0 2 1 1 1 2,gap 2 3],
  [gap 2 1,wedge 0 2 2 1 2,wedge 0 2 2 1 2,wedge 0 2 2,wedge 0 2 2,wedge 0 2 2 2,wedge 0 2 2 2,gap 0 2,gap 0 2,wedge 0 2 1,wedge 0 2 1],
  [gap 2 1,wedge 0 2 2 1 2,wedge 0 2 2 1 2,wedge 0 2 2,wedge 0 2 2,wedge 0 2 2 2,wedge 0 2 2 2,gap 0 2,gap 0 2,wedge 0 2 1,wedge 0 2 1,gap 2 3],
  [wedge 0 2 3 2 1 5,gap 2 2,gap 2 2,wedge 0 2 2 1 3 5,wedge 0 2 2 1 3 5,wedge 0 2 2 3 4 5,wedge 0 2 2 3 4 5,wedge 0 2 2 2 1 5,wedge 0 2 2 2 1 5,wedge 0 2 1 1 3 5,wedge 0 2 1 1 3 5,wedge 0 2 1 2 1 5,wedge 0 2 1 2 1 5],
  [wedge 0 2 3 2 1 5,gap 2 2,gap 2 2,wedge 0 2 2 1 3 5,wedge 0 2 2 1 3 5,wedge 0 2 2 3 4 5,wedge 0 2 2 3 4 5,wedge 0 2 2 2 1 5,wedge 0 2 2 2 1 5,wedge 0 2 1 1 3 5,wedge 0 2 1 1 3 5,wedge 0 2 1 2 1 5,wedge 0 2 1 2 1 5,gap 2 3],
  [wedge 0 2 3 1 1 2,wedge 0 2 0 3 1 2,wedge 0 2 0 3 1 2,gap 2 2,gap 2 2,wedge 0 2 2 1 3 2,wedge 0 2 2 1 3 2,wedge 0 2 2 1 1 2,wedge 0 2 2 1 1 2,gap 0 2,gap 0 2,wedge 0 2 1 1 1 2,wedge 0 2 1 1 1 2,wedge 0 2 1 3 1 2,wedge 0 2 1 3 1 2],
  [wedge 0 2 3 1 1 2,wedge 0 2 0 3 1 2,wedge 0 2 0 3 1 2,gap 2 2,gap 2 2,wedge 0 2 2 1 3 2,wedge 0 2 2 1 3 2,wedge 0 2 2 1 1 2,wedge 0 2 2 1 1 2,gap 0 2,gap 0 2,wedge 0 2 1 1 1 2,wedge 0 2 1 1 1 2,wedge 0 2 1 3 1 2,wedge 0 2 1 3 1 2,gap 2 3],
  [wedge 0 2 3 1 2 5,wedge 0 2 0 4 3 5,wedge 0 2 0 4 3 5,wedge 0 2 0 3 1 5,wedge 0 2 0 3 1 5,gap 2 2,gap 2 2,wedge 0 2 2 1 2 5,wedge 0 2 2 1 2 5,wedge 0 2 2 3 1 5,wedge 0 2 2 3 1 5,wedge 0 2 1 1 2 5,wedge 0 2 1 1 2 5,wedge 0 2 1 4 3 5,wedge 0 2 1 4 3 5,wedge 0 2 1 3 1 5,wedge 0 2 1 3 1 5],
  [wedge 0 2 3 1 2 5,wedge 0 2 0 4 3 5,wedge 0 2 0 4 3 5,wedge 0 2 0 3 1 5,wedge 0 2 0 3 1 5,gap 2 2,gap 2 2,wedge 0 2 2 1 2 5,wedge 0 2 2 1 2 5,wedge 0 2 2 3 1 5,wedge 0 2 2 3 1 5,wedge 0 2 1 1 2 5,wedge 0 2 1 1 2 5,wedge 0 2 1 4 3 5,wedge 0 2 1 4 3 5,wedge 0 2 1 3 1 5,wedge 0 2 1 3 1 5,gap 2 3],
  [gap 2 3,wedge 0 2 0 1 2,wedge 0 2 0 1 2,wedge 0 2 0,wedge 0 2 0,wedge 0 2 0 2,wedge 0 2 0 2,gap 2 2,gap 2 2,wedge 0 2 2,wedge 0 2 2,gap 0 2,gap 0 2,wedge 0 2 1 1 2,wedge 0 2 1 1 2,wedge 0 2 1,wedge 0 2 1,wedge 0 2 1 2,wedge 0 2 1 2],
  [gap 2 3,wedge 0 2 0 1 2,wedge 0 2 0 1 2,wedge 0 2 0,wedge 0 2 0,wedge 0 2 0 2,wedge 0 2 0 2,gap 2 2,gap 2 2,wedge 0 2 2,wedge 0 2 2,gap 0 2,gap 0 2,wedge 0 2 1 1 2,wedge 0 2 1 1 2,wedge 0 2 1,wedge 0 2 1,wedge 0 2 1 2,wedge 0 2 1 2,gap 2 3],
  [wedge 0 2 0 1 1 2,wedge 1 2 0 1 3 2,wedge 1 2 0 1 3 2,gap 1 2,gap 1 2,wedge 0 2 0 1 3 2,wedge 0 2 0 1 3 2,wedge 0 2 0 1 1 2,wedge 0 2 0 1 1 2,gap 2 2,gap 2 2,wedge 0 2 2 1 1 2,wedge 0 2 2 1 1 2,wedge 0 2 2 3 1 2,wedge 0 2 2 3 1 2,gap 0 2,gap 0 2,wedge 0 2 1 1 3 2,wedge 0 2 1 1 3 2,wedge 0 2 1 1 1 2,wedge 0 2 1 1 1 2],
  [wedge 0 2 0 1 1 2,wedge 1 2 0 1 3 2,wedge 1 2 0 1 3 2,gap 1 2,gap 1 2,wedge 0 2 0 1 3 2,wedge 0 2 0 1 3 2,wedge 0 2 0 1 1 2,wedge 0 2 0 1 1 2,gap 2 2,gap 2 2,wedge 0 2 2 1 1 2,wedge 0 2 2 1 1 2,wedge 0 2 2 3 1 2,wedge 0 2 2 3 1 2,gap 0 2,gap 0 2,wedge 0 2 1 1 3 2,wedge 0 2 1 1 3 2,wedge 0 2 1 1 1 2,wedge 0 2 1 1 1 2,gap 2 3],
  [gap 2 0,wedge 1 2 0 2,wedge 1 2 0 2,wedge 1 2 0,wedge 1 2 0,wedge 1 2 0 1 2,wedge 1 2 0 1 2,gap 1 2,gap 1 2,wedge 0 2 0,wedge 0 2 0,gap 2 2,gap 2 2,wedge 0 2 2 1 2,wedge 0 2 2 1 2,wedge 0 2 2,wedge 0 2 2,wedge 0 2 2 2,wedge 0 2 2 2,gap 0 2,gap 0 2,wedge 0 2 1,wedge 0 2 1],
  [gap 2 0,wedge 0 2 3 1 2,wedge 1 2 0 2,wedge 1 2 0,wedge 1 2 0,wedge 1 2 0 1 2,wedge 1 2 0 1 2,gap 1 2,gap 1 2,wedge 0 2 0,wedge 0 2 0,gap 2 2,gap 2 2,wedge 0 2 2 1 2,wedge 0 2 2 1 2,wedge 0 2 2,wedge 0 2 2,wedge 0 2 2 2,wedge 0 2 2 2,gap 0 2,gap 0 2,wedge 0 2 1,wedge 0 2 1,gap 2 3],
  [wedge 0 1 0,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0,wedge 0 1 0,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 1 3 4 2,gap 2 2 1 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2],
  [wedge 0 1 0,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0,wedge 0 1 0,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 0 2],
  [wedge 0 1 0,gap 0 1,gap 0 1,gap 1 0 1 2,gap 1 0 1 2,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,wedge 0 1 0,wedge 0 1 0,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,gap 0 0,gap 0 0,gap 1 1 1 2,gap 1 1 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 1 4 3 2,gap 2 2 1 2,wedge 0 1 1 2 1 2,wedge 0 1 1 2 1 2,gap 0 3,gap 0 2],
  [wedge 0 1 0,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0,wedge 0 1 0,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 0 2,gap 1 2,gap 0 2],
  [wedge 0 1 0 2 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 0,gap 0 0,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,wedge 0 1 0 4 3 2,gap 3 2 1 2,wedge 0 1 0,wedge 0 1 0,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1,gap 0 1,wedge 0 1 1 2 1 2,wedge 0 1 1 2 1 2,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 1,wedge 0 1 1,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [wedge 0 1 0 2 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 0,gap 0 0,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,wedge 0 1 0 4 3 2,gap 2 2 1 2,wedge 0 1 0,wedge 0 1 0,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1,gap 0 1,wedge 0 1 1 2 1 2,wedge 0 1 1 2 1 2,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 1,wedge 0 1 1,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2],
  [wedge 0 1 0 1 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,gap 0 1 1 2,gap 0 1 1 2,gap 1 0,gap 1 0,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 0,wedge 0 1 0,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,gap 0 0 1 2,gap 0 0 1 2,gap 1 1,gap 1 1,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 1,wedge 0 1 1,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2],
  [wedge 0 1 0 2 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 0,gap 0 0,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 0,wedge 0 1 0,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1,gap 0 1,wedge 0 1 1 2 1 2,wedge 0 1 1 2 1 2,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 1,wedge 0 1 1,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2,gap 1 2,gap 0 2],
  [gap 0 0 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1,gap 2 2 1 2,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [gap 0 0 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2],
  [gap 1 0 1 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 1 2 1 2,wedge 0 1 1 2 1 2,gap 0 1,gap 0 1,gap 1 0 1 2,gap 1 0 1 2,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,gap 0 0,gap 0 0,gap 1 1 1 2,gap 1 1 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,wedge 0 1 1,gap 2 2 1 2,wedge 0 1 0 2,wedge 0 1 0 2,wedge 0 1 1 2,wedge 0 1 0 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2],
  [gap 0 0 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2,gap 1 2,gap 0 2],
  [gap 1 1 1 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 0,gap 0 0,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,gap 0 2,gap 0 2,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1,gap 0 1,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,wedge 0 1 1 2 3 2,wedge 0 1 0 2 3 2,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [gap 0 2 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,gap 1 2,gap 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,gap 2 2 1 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0,gap 3 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,gap 0 2 1 2,gap 0 2 1 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0],
  [gap 0 2 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,gap 1 2,gap 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0,gap 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,gap 0 2 1 2,gap 0 2 1 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0,gap 0 2],
  [gap 1 2 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,gap 0 2,gap 0 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 1 2 1 2,gap 2 2 1 2,gap 0 1,gap 0 1,gap 1 0 1 2,gap 1 0 1 2,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,wedge 0 1 0,wedge 0 1 0,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,gap 1 2 1 2,gap 1 2 1 2,gap 0 0,gap 0 0,gap 1 1 1 2,gap 1 1 1 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 0 2,wedge 0 1 0 2,wedge 0 1 1 2,wedge 0 1 0 2,gap 0 0,gap 0 3,gap 0 2],
  [gap 0 2 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,gap 1 2,gap 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0,wedge 0 1 0,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,gap 0 2 1 2,gap 0 2 1 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0,gap 0 2,gap 1 2,gap 0 2],
  [gap 1 3 1 2,gap 0 1,gap 0 1,wedge 0 1 1 2 1 2,wedge 0 1 1 2 1 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 0,gap 0 0,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 0,wedge 0 1 0,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 1 0 1 2,gap 1 0 1 2,wedge 0 1 0 2,wedge 0 1 0 2,wedge 0 1 1 2,wedge 0 1 0 2,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 3 2,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [wedge 0 1 1,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 1 3 4 2,gap 2 2 1 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0,wedge 0 1 0,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,gap 2 0,gap 2 1,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0],
  [wedge 0 1 1,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0,wedge 0 1 0,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2,wedge 0 1 1 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0,gap 0 2],
  [wedge 0 1 1,gap 0 0,gap 0 0,gap 1 1 1 2,gap 1 1 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 1 4 3 2,gap 2 2 1 2,wedge 0 1 1 2 1 2,wedge 0 1 1 2 1 2,gap 0 1,gap 0 1,gap 1 0 1 2,gap 1 0 1 2,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,wedge 0 1 0,wedge 0 1 0,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,gap 0 1,gap 0 1,gap 0 0,gap 0 1,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 2 0,gap 2 1,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 4 3 2,wedge 0 1 0 2,wedge 0 1 0 2,wedge 0 1 1 2,wedge 0 1 0 2,gap 0 0,gap 0 3,gap 0 2],
  [wedge 0 1 1,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0,wedge 0 1 0,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2,wedge 0 1 1 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0,gap 0 2,gap 1 2,gap 0 2],
  [wedge 0 1 1 2 1 2,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1,gap 0 1,wedge 0 1 1 2 1 2,wedge 0 1 1 2 1 2,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 0,gap 0 0,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 0,wedge 0 1 0,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,wedge 0 1 0 2 3 2,wedge 0 1 1 2 3 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,wedge 0 1 0 2,wedge 0 1 0 2,wedge 0 1 1 2,wedge 0 1 0 2,wedge 0 1 0 4 3 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 3 2,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [gap 0 1 1 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1,gap 2 2 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2,gap 3 0,wedge 0 1 0 1 2,gap 3 0,gap 0 0,gap 0 0,gap 0 1,gap 0 0,wedge 0 1 0 3 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0],
  [gap 0 1 1 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2,gap 2 0,wedge 0 1 0 1 2,gap 2 0,gap 0 0,gap 0 0,gap 0 1,gap 0 0,wedge 0 1 0 3 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0,gap 0 2],
  [gap 1 1 1 2,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,gap 0 0,gap 0 0,gap 1 1 1 2,gap 1 1 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,wedge 0 1 1,gap 2 2 1 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 1 2 1 2,wedge 0 1 1 2 1 2,gap 0 1,gap 0 1,gap 1 0 1 2,gap 1 0 1 2,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 1 4 3 2,gap 0 2,wedge 0 1 1 2,gap 0 2,wedge 0 1 1 2,gap 0 1,gap 0 1,gap 0 0,gap 0 1,wedge 0 1 0 2 3 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 4 3 2,wedge 0 1 0 2,wedge 0 1 0 2,wedge 0 1 1 2,wedge 0 1 0 2,gap 0 0,gap 0 3,gap 0 2],
  [gap 0 1 1 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 1 3 4 2,gap 1 2,wedge 0 1 1 1 2,gap 1 2,wedge 0 1 1 1 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,wedge 0 1 0 3 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0,gap 0 2,gap 1 2,gap 0 2],
  [gap 1 0 1 2,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,gap 0 2,gap 0 2,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1,gap 0 1,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 1,wedge 0 1 1,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 0,gap 0 0,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 1 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,wedge 0 1 0 2 3 2,wedge 0 1 1 2 3 2,gap 0 0,wedge 0 1 0 2,wedge 0 1 0 2,wedge 0 1 1 2,wedge 0 1 0 2,wedge 0 1 0 4 3 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 3 2,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [gap 0 3 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0,gap 3 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,gap 0 2 1 2,gap 0 2 1 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,gap 1 2,gap 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,gap 2 2 1 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,wedge 0 1 0 3 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0],
  [gap 0 3 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0,gap 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,gap 0 2 1 2,gap 0 2 1 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,gap 1 2,gap 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,wedge 0 1 0 3 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0,gap 0 2],
  [gap 1 3 1 2,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,wedge 0 1 0,wedge 0 1 0,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,gap 1 2 1 2,gap 1 2 1 2,gap 0 0,gap 0 0,gap 1 1 1 2,gap 1 1 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,gap 0 2,gap 0 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 1 2 1 2,gap 2 2 1 2,gap 0 1,gap 0 1,gap 1 0 1 2,gap 1 0 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,wedge 0 1 0 2 3 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 1 2,gap 0 1,gap 0 1,gap 0 0,gap 0 1,wedge 0 1 0 2 3 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 4 3 2,wedge 0 1 0 2,wedge 0 1 0 2,wedge 0 1 1 2,wedge 0 1 0 2,gap 0 0,gap 0 3,gap 0 2],
  [gap 0 3 1 2,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 0,wedge 0 1 0,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,gap 0 2 1 2,gap 0 2 1 2,gap 1 0,gap 1 0,gap 0 1 1 2,gap 0 1 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,gap 1 2,gap 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,gap 1 1,gap 1 1,gap 0 0 1 2,gap 0 0 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 0 3 2 2,wedge 0 1 1 3 2 2,wedge 0 1 1 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 1 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,wedge 0 1 0 3 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,gap 1 0,gap 0 2,gap 1 2,gap 0 2],
  [gap 1 2 1 2,gap 0 0,gap 0 0,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 0,gap 3 2 1 2,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1,gap 0 1,wedge 0 1 1 2 1 2,wedge 0 1 1 2 1 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 1,gap 0 1,gap 0 0,gap 0 1,wedge 0 1 1 2,wedge 0 1 1 2,wedge 0 1 0 2,wedge 0 1 1 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 1 2 2,wedge 0 1 1 2 3 2,gap 3 0,wedge 0 1 0 2 3 2,gap 3 0,gap 0 0,wedge 0 1 0 2,wedge 0 1 0 2,gap 2 0,gap 2 1,wedge 0 1 0 4 3 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 3 2,gap 1 0,gap 1 0,gap 1 1,gap 1 0],
  [gap 1 2 1 2,gap 0 0,gap 0 0,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 0,gap 2 2 1 2,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1,gap 0 1,wedge 0 1 1 2 1 2,wedge 0 1 1 2 1 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 1,gap 0 1,gap 0 0,gap 0 1,wedge 0 1 1 2,wedge 0 1 1 2,wedge 0 1 0 2,wedge 0 1 1 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 1 2 2,wedge 0 1 1 2 3 2,gap 2 0,wedge 0 1 0 2 3 2,gap 2 0,gap 0 0,gap 0 3,gap 0 2,wedge 0 1 1 2,wedge 0 1 0 2,wedge 0 1 0 4 3 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 3 2,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2],
  [gap 0 2 1 2,gap 1 0,gap 1 0,wedge 0 1 0 1 2 2,wedge 0 1 0 1 2 2,wedge 0 1 0 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 0,wedge 0 1 0,wedge 0 1 0 3 2 2,wedge 0 1 0 3 2 2,gap 0 0 1 2,gap 0 0 1 2,gap 1 1,gap 1 1,wedge 0 1 1 1 2 2,wedge 0 1 1 1 2 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,gap 0 2 1 2,gap 0 2 1 2,wedge 0 1 1 3 2 2,wedge 0 1 1 3 2 2,gap 0 1 1 2,gap 0 1 1 2,gap 1 1,gap 1 1,gap 1 0,gap 1 1,wedge 0 1 1 1 2,wedge 0 1 1 1 2,wedge 0 1 0 1 2,wedge 0 1 1 1 2,wedge 0 1 1 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 0 3 4 2,wedge 0 1 1 3 4 2,wedge 0 1 1 2 2,gap 0 2,wedge 0 1 1 3 2 2,gap 0 2,wedge 0 1 1 3 2 2,gap 0 1,wedge 0 1 0 1 2,wedge 0 1 0 1 2,gap 2 0,gap 2 1,wedge 0 1 0 3 4 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 3 2 2,gap 0 0,gap 0 0,gap 0 1,gap 0 0,gap 0 3,gap 0 2],
  [gap 1 2 1 2,gap 0 0,gap 0 0,wedge 0 1 0 2 1 2,wedge 0 1 0 2 1 2,wedge 0 1 0 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 0,wedge 0 1 0,wedge 0 1 0 2 3 2,wedge 0 1 0 2 3 2,gap 1 0 1 2,gap 1 0 1 2,gap 0 1,gap 0 1,wedge 0 1 1 2 1 2,wedge 0 1 1 2 1 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,gap 1 2 1 2,gap 1 2 1 2,wedge 0 1 1 2 3 2,wedge 0 1 1 2 3 2,gap 1 1 1 2,gap 1 1 1 2,gap 0 1,gap 0 1,gap 0 0,gap 0 1,wedge 0 1 1 2,wedge 0 1 1 2,wedge 0 1 0 2,wedge 0 1 1 2,wedge 0 1 1 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 0 4 3 2,wedge 0 1 1 4 3 2,wedge 0 1 1 2 2,gap 1 2,wedge 0 1 1 2 3 2,gap 1 2,wedge 0 1 1 2 3 2,gap 0 0,gap 0 3,gap 0 2,wedge 0 1 1 2,wedge 0 1 0 2,wedge 0 1 0 4 3 2,wedge 0 1 0 2 2,wedge 0 1 0 2 2,wedge 0 1 1 2 2,wedge 0 1 0 2 2,wedge 0 1 0 2 3 2,gap 1 0,gap 1 0,gap 1 1,gap 1 0,gap 0 2,gap 1 2,gap 0 2]]

def cfg : GalCert.Cfg 13 := ⟨adj, (0, 0, 0), 56, regsData, certsData, 0, 0⟩

set_option maxRecDepth 100000 in
theorem hh : cfg.head = true := by decide +kernel

/- Each region satisfies the local conditions and is separated from every other region. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok0 : cfg.regOk 0 = true ∧ cfg.certRow 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok1 : cfg.regOk 1 = true ∧ cfg.certRow 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok2 : cfg.regOk 2 = true ∧ cfg.certRow 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok3 : cfg.regOk 3 = true ∧ cfg.certRow 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok4 : cfg.regOk 4 = true ∧ cfg.certRow 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok5 : cfg.regOk 5 = true ∧ cfg.certRow 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok6 : cfg.regOk 6 = true ∧ cfg.certRow 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok7 : cfg.regOk 7 = true ∧ cfg.certRow 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok8 : cfg.regOk 8 = true ∧ cfg.certRow 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok9 : cfg.regOk 9 = true ∧ cfg.certRow 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok10 : cfg.regOk 10 = true ∧ cfg.certRow 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok11 : cfg.regOk 11 = true ∧ cfg.certRow 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok12 : cfg.regOk 12 = true ∧ cfg.certRow 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok13 : cfg.regOk 13 = true ∧ cfg.certRow 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok14 : cfg.regOk 14 = true ∧ cfg.certRow 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok15 : cfg.regOk 15 = true ∧ cfg.certRow 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok16 : cfg.regOk 16 = true ∧ cfg.certRow 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok17 : cfg.regOk 17 = true ∧ cfg.certRow 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok18 : cfg.regOk 18 = true ∧ cfg.certRow 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok19 : cfg.regOk 19 = true ∧ cfg.certRow 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok20 : cfg.regOk 20 = true ∧ cfg.certRow 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok21 : cfg.regOk 21 = true ∧ cfg.certRow 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok22 : cfg.regOk 22 = true ∧ cfg.certRow 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok23 : cfg.regOk 23 = true ∧ cfg.certRow 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok24 : cfg.regOk 24 = true ∧ cfg.certRow 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok25 : cfg.regOk 25 = true ∧ cfg.certRow 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok26 : cfg.regOk 26 = true ∧ cfg.certRow 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok27 : cfg.regOk 27 = true ∧ cfg.certRow 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok28 : cfg.regOk 28 = true ∧ cfg.certRow 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok29 : cfg.regOk 29 = true ∧ cfg.certRow 29 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok30 : cfg.regOk 30 = true ∧ cfg.certRow 30 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok31 : cfg.regOk 31 = true ∧ cfg.certRow 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok32 : cfg.regOk 32 = true ∧ cfg.certRow 32 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok33 : cfg.regOk 33 = true ∧ cfg.certRow 33 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok34 : cfg.regOk 34 = true ∧ cfg.certRow 34 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok35 : cfg.regOk 35 = true ∧ cfg.certRow 35 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok36 : cfg.regOk 36 = true ∧ cfg.certRow 36 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok37 : cfg.regOk 37 = true ∧ cfg.certRow 37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok38 : cfg.regOk 38 = true ∧ cfg.certRow 38 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok39 : cfg.regOk 39 = true ∧ cfg.certRow 39 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok40 : cfg.regOk 40 = true ∧ cfg.certRow 40 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok41 : cfg.regOk 41 = true ∧ cfg.certRow 41 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok42 : cfg.regOk 42 = true ∧ cfg.certRow 42 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok43 : cfg.regOk 43 = true ∧ cfg.certRow 43 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok44 : cfg.regOk 44 = true ∧ cfg.certRow 44 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok45 : cfg.regOk 45 = true ∧ cfg.certRow 45 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok46 : cfg.regOk 46 = true ∧ cfg.certRow 46 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok47 : cfg.regOk 47 = true ∧ cfg.certRow 47 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok48 : cfg.regOk 48 = true ∧ cfg.certRow 48 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok49 : cfg.regOk 49 = true ∧ cfg.certRow 49 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok50 : cfg.regOk 50 = true ∧ cfg.certRow 50 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok51 : cfg.regOk 51 = true ∧ cfg.certRow 51 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok52 : cfg.regOk 52 = true ∧ cfg.certRow 52 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok53 : cfg.regOk 53 = true ∧ cfg.certRow 53 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok54 : cfg.regOk 54 = true ∧ cfg.certRow 54 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok55 : cfg.regOk 55 = true ∧ cfg.certRow 55 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok56 : cfg.regOk 56 = true ∧ cfg.certRow 56 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok57 : cfg.regOk 57 = true ∧ cfg.certRow 57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok58 : cfg.regOk 58 = true ∧ cfg.certRow 58 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok59 : cfg.regOk 59 = true ∧ cfg.certRow 59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem ok60 : cfg.regOk 60 = true ∧ cfg.certRow 60 = true := by decide +kernel

theorem hc : cfg.check = true := by
  have e : cfg.regs.length = 61 := by decide +kernel
  refine GalCert.Cfg.check_of_parts cfg hh (fun r hr => ?_) (fun r hr => ?_) <;> rw [e] at hr <;> interval_cases r
  exacts [ok0.1, ok1.1, ok2.1, ok3.1, ok4.1, ok5.1, ok6.1, ok7.1, ok8.1, ok9.1, ok10.1, ok11.1, ok12.1, ok13.1, ok14.1, ok15.1, ok16.1, ok17.1, ok18.1, ok19.1, ok20.1, ok21.1, ok22.1, ok23.1, ok24.1, ok25.1, ok26.1, ok27.1, ok28.1, ok29.1, ok30.1, ok31.1, ok32.1, ok33.1, ok34.1, ok35.1, ok36.1, ok37.1, ok38.1, ok39.1, ok40.1, ok41.1, ok42.1, ok43.1, ok44.1, ok45.1, ok46.1, ok47.1, ok48.1, ok49.1, ok50.1, ok51.1, ok52.1, ok53.1, ok54.1, ok55.1, ok56.1, ok57.1, ok58.1, ok59.1, ok60.1, ok0.2, ok1.2, ok2.2, ok3.2, ok4.2, ok5.2, ok6.2, ok7.2, ok8.2, ok9.2, ok10.2, ok11.2, ok12.2, ok13.2, ok14.2, ok15.2, ok16.2, ok17.2, ok18.2, ok19.2, ok20.2, ok21.2, ok22.2, ok23.2, ok24.2, ok25.2, ok26.2, ok27.2, ok28.2, ok29.2, ok30.2, ok31.2, ok32.2, ok33.2, ok34.2, ok35.2, ok36.2, ok37.2, ok38.2, ok39.2, ok40.2, ok41.2, ok42.2, ok43.2, ok44.2, ok45.2, ok46.2, ok47.2, ok48.2, ok49.2, ok50.2, ok51.2, ok52.2, ok53.2, ok54.2, ok55.2, ok56.2, ok57.2, ok58.2, ok59.2, ok60.2]

set_option maxHeartbeats 0 in
theorem hV : cfg.vbound 127 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

set_option maxRecDepth 100000 in
def Avals : List ℕ := [1,5,11,16,22,29,35,38,43,51,56,60,67,75,78,81,89,96,100,105,113,118,121,127,134,140,145,151,156,161,167,172,178,185,191,194,199,207,212,216,223,231,234,237,245,252,256,261,269,274,277,283,290,296,301,307,312,317,323,328,334,341,347,350,355,363,368,372,379,387,390,393,401,408,412,417,425,430,433,439,446,452,457,463,468,473,479,484,490,497,503,506,511,519,524,528,535,543,546,549,557,564,568,573,581,586,589,595,602,608,613,619,624,629,635,640,646,653,659,662,667,675,680,684,691,699,702,705,713,720,724,729,737,742,745,751,758,764,769,775,780,785,791,796,802,809,815,818,823,831,836,840,847,855,858,861,869,876,880,885,893,898,901,907,914,920,925,931,936,941,947,952,958,965,971,974,979,987,992,996,1003,1011,1014,1017,1025,1032,1036,1041,1049,1054,1057,1063,1070,1076,1081,1087,1092,1097,1103,1108,1114,1121,1127,1130,1135,1143,1148,1152,1159,1167,1170,1173,1181,1188,1192,1197,1205,1210,1213,1219,1226,1232,1237,1243,1248,1253,1259,1264,1270,1277,1283,1286,1291,1299,1304,1308,1315,1323,1326,1329,1337,1344,1348,1353,1361,1366,1369,1375,1382,1388,1393]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
def weights : List (GalCert.Cfg.Shape × ℕ) := [
  ((2, 8, 7, 7, 8, 21), 3),
  ((2, 8, 7, 7, 8, 22), 7),
  ((2, 8, 7, 7, 8, 20), 3),
  ((2, 8, 7, 7, 8, 23), 8),
  ((2, 8, 7, 7, 8, 25), 4),
  ((2, 8, 7, 7, 8, 26), 7),
  ((2, 8, 7, 7, 8, 24), 7),
  ((2, 8, 7, 7, 8, 27), 8),
  ((1, 7, 0, 0, 0, 17), 23),
  ((1, 7, 0, 0, 0, 18), 28),
  ((1, 7, 0, 0, 0, 16), 23),
  ((1, 7, 0, 0, 0, 19), 23),
  ((1, 8, 0, 0, 0, 14), 36),
  ((1, 8, 0, 0, 0, 15), 45),
  ((1, 8, 0, 0, 0, 13), 32),
  ((1, 8, 0, 0, 0, 16), 47),
  ((1, 8, 0, 0, 0, 18), 33),
  ((1, 8, 0, 0, 0, 19), 35),
  ((1, 8, 0, 0, 0, 17), 43),
  ((1, 8, 0, 0, 0, 20), 23),
  ((0, 0, 0, 0, 0, 10), 34),
  ((0, 0, 0, 0, 0, 11), 34),
  ((0, 0, 0, 0, 0, 9), 41),
  ((0, 0, 0, 0, 0, 12), 25),
  ((2, 7, 8, 8, 7, 20), 9),
  ((2, 7, 8, 8, 7, 21), 13),
  ((2, 7, 8, 8, 7, 19), 5),
  ((2, 7, 8, 8, 7, 22), 22),
  ((2, 7, 8, 8, 7, 18), 2),
  ((2, 7, 8, 8, 7, 23), 18),
  ((2, 7, 8, 8, 7, 24), 18),
  ((2, 7, 8, 8, 7, 25), 18),
  ((2, 7, 8, 8, 7, 26), 22),
  ((2, 7, 8, 8, 7, 27), 13),
  ((1, 8, 0, 0, 0, 12), 25),
  ((1, 8, 0, 0, 0, 11), 12),
  ((1, 7, 0, 0, 0, 15), 18),
  ((1, 7, 0, 0, 0, 14), 20),
  ((0, 0, 0, 0, 0, 8), 39),
  ((0, 0, 0, 0, 0, 7), 37),
  ((2, 8, 7, 7, 8, 13), 15),
  ((2, 8, 7, 7, 8, 12), 10),
  ((2, 8, 7, 7, 8, 14), 14),
  ((2, 8, 7, 7, 8, 11), 12),
  ((2, 8, 7, 7, 8, 15), 12),
  ((2, 8, 7, 7, 8, 16), 7),
  ((2, 8, 7, 7, 8, 9), 8),
  ((2, 8, 7, 7, 8, 8), 3),
  ((2, 8, 7, 7, 8, 10), 12),
  ((2, 8, 7, 7, 8, 7), 1),
  ((2, 8, 7, 7, 8, 17), 7),
  ((2, 7, 8, 8, 7, 28), 9),
  ((2, 7, 8, 8, 7, 29), 5),
  ((2, 7, 8, 8, 7, 30), 2),
  ((1, 8, 0, 0, 0, 21), 13),
  ((1, 8, 0, 0, 0, 22), 6),
  ((1, 8, 0, 0, 0, 23), 2),
  ((1, 7, 0, 0, 0, 20), 13),
  ((1, 7, 0, 0, 0, 21), 7),
  ((1, 7, 0, 0, 0, 22), 2),
  ((0, 0, 0, 0, 0, 13), 13),
  ((0, 0, 0, 0, 0, 14), 7),
  ((0, 0, 0, 0, 0, 15), 2),
  ((2, 8, 7, 7, 8, 18), 2),
  ((2, 8, 7, 7, 8, 19), 1),
  ((2, 8, 7, 7, 8, 28), 4),
  ((2, 8, 7, 7, 8, 29), 1),
  ((1, 8, 0, 0, 0, 10), 9),
  ((0, 0, 0, 0, 0, 3), 16),
  ((0, 0, 0, 0, 0, 4), 22),
  ((0, 0, 0, 0, 0, 2), 11),
  ((0, 0, 0, 0, 0, 5), 29),
  ((0, 0, 0, 0, 0, 6), 35),
  ((1, 7, 0, 0, 0, 12), 7),
  ((1, 7, 0, 0, 0, 13), 15),
  ((1, 7, 0, 0, 0, 11), 2),
  ((1, 7, 0, 0, 0, 10), 1),
  ((1, 8, 0, 0, 0, 9), 2),
  ((1, 8, 0, 0, 0, 8), 1),
  ((0, 0, 0, 0, 0, 1), 5),
  ((0, 0, 0, 0, 0, 0), 1)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 512 in
theorem freq_eq : GalCert.Cfg.frequencies cfg = weights := by decide +kernel

def measure (n : ℕ) : ℕ := GalCert.Cfg.weighted n weights

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum0 : (List.range' 0 12).map measure = [1, 5, 11, 16, 22, 29, 35, 38, 43, 51, 56, 60] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum12 : (List.range' 12 12).map measure = [67, 75, 78, 81, 89, 96, 100, 105, 113, 118, 121, 127] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum24 : (List.range' 24 12).map measure = [134, 140, 145, 151, 156, 161, 167, 172, 178, 185, 191, 194] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum36 : (List.range' 36 12).map measure = [199, 207, 212, 216, 223, 231, 234, 237, 245, 252, 256, 261] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum48 : (List.range' 48 12).map measure = [269, 274, 277, 283, 290, 296, 301, 307, 312, 317, 323, 328] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum60 : (List.range' 60 12).map measure = [334, 341, 347, 350, 355, 363, 368, 372, 379, 387, 390, 393] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum72 : (List.range' 72 12).map measure = [401, 408, 412, 417, 425, 430, 433, 439, 446, 452, 457, 463] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum84 : (List.range' 84 12).map measure = [468, 473, 479, 484, 490, 497, 503, 506, 511, 519, 524, 528] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum96 : (List.range' 96 12).map measure = [535, 543, 546, 549, 557, 564, 568, 573, 581, 586, 589, 595] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum108 : (List.range' 108 12).map measure = [602, 608, 613, 619, 624, 629, 635, 640, 646, 653, 659, 662] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum120 : (List.range' 120 12).map measure = [667, 675, 680, 684, 691, 699, 702, 705, 713, 720, 724, 729] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum132 : (List.range' 132 12).map measure = [737, 742, 745, 751, 758, 764, 769, 775, 780, 785, 791, 796] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum144 : (List.range' 144 12).map measure = [802, 809, 815, 818, 823, 831, 836, 840, 847, 855, 858, 861] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum156 : (List.range' 156 12).map measure = [869, 876, 880, 885, 893, 898, 901, 907, 914, 920, 925, 931] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum168 : (List.range' 168 12).map measure = [936, 941, 947, 952, 958, 965, 971, 974, 979, 987, 992, 996] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum180 : (List.range' 180 12).map measure = [1003, 1011, 1014, 1017, 1025, 1032, 1036, 1041, 1049, 1054, 1057, 1063] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum192 : (List.range' 192 12).map measure = [1070, 1076, 1081, 1087, 1092, 1097, 1103, 1108, 1114, 1121, 1127, 1130] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum204 : (List.range' 204 12).map measure = [1135, 1143, 1148, 1152, 1159, 1167, 1170, 1173, 1181, 1188, 1192, 1197] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum216 : (List.range' 216 12).map measure = [1205, 1210, 1213, 1219, 1226, 1232, 1237, 1243, 1248, 1253, 1259, 1264] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum228 : (List.range' 228 12).map measure = [1270, 1277, 1283, 1286, 1291, 1299, 1304, 1308, 1315, 1323, 1326, 1329] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem sum240 : (List.range' 240 11).map measure = [1337, 1344, 1348, 1353, 1361, 1366, 1369, 1375, 1382, 1388, 1393] := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem hAv : (List.range 251).map cfg.Af = Avals := by
  have h : cfg.Af = measure := by
    funext n
    rw [← GalCert.Cfg.weighted_eq, freq_eq]
    rfl
  rw [h, List.range_eq_range']
  exact GalCert.Cfg.rmap_app measure 0 12 239 sum0 (GalCert.Cfg.rmap_app measure 12 12 227 sum12 (GalCert.Cfg.rmap_app measure 24 12 215 sum24 (GalCert.Cfg.rmap_app measure 36 12 203 sum36 (GalCert.Cfg.rmap_app measure 48 12 191 sum48 (GalCert.Cfg.rmap_app measure 60 12 179 sum60 (GalCert.Cfg.rmap_app measure 72 12 167 sum72 (GalCert.Cfg.rmap_app measure 84 12 155 sum84 (GalCert.Cfg.rmap_app measure 96 12 143 sum96 (GalCert.Cfg.rmap_app measure 108 12 131 sum108 (GalCert.Cfg.rmap_app measure 120 12 119 sum120 (GalCert.Cfg.rmap_app measure 132 12 107 sum132 (GalCert.Cfg.rmap_app measure 144 12 95 sum144 (GalCert.Cfg.rmap_app measure 156 12 83 sum156 (GalCert.Cfg.rmap_app measure 168 12 71 sum168 (GalCert.Cfg.rmap_app measure 180 12 59 sum180 (GalCert.Cfg.rmap_app measure 192 12 47 sum192 (GalCert.Cfg.rmap_app measure 204 12 35 sum204 (GalCert.Cfg.rmap_app measure 216 12 23 sum216 (GalCert.Cfg.rmap_app measure 228 12 11 sum228 (sum240))))))))))))))))))))

set_option maxHeartbeats 0 in
theorem hrec : ∀ k, (([(1, 11), (-1, 10), (1, 9), (-1, 8), (-1, 4), (1, 3), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel))

set_option maxHeartbeats 0 in
theorem hgfw : ∀ n < 127 + 2 * cfg.L, ((GalCert.csOf [1, -1, 1, -1, 0, 0, 0, -1, 1, -1, 1] 11).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.window_of_list hAv _ _ (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 0 in
theorem hsmall : ∀ n < 11, GalCert.conv a [1, -1, 1, -1, 0, 0, 0, -1, 1, -1, 1] n = ([1, 4, 7, 9, 12, 12, 12, 9, 7, 4, 1] : List ℤ).getD n 0 := by
  have e : a = fun n => if n = 0 then 1 else if n < 251 then (Avals.getD n 0 : ℤ) else (cfg.A n : ℤ) := by
    funext n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rfl
    · have h0 : n ≠ 0 := by omega
      rw [if_neg h0]
      split_ifs with h2
      · rw [ha n h, GalCert.Cfg.A_of_list hAv h2]
      · exact ha n h
  rw [e]
  decide +kernel

end P299911

open PowerSeries OMA.S_oeis_a299911 in
theorem OMA.solution : type_of% @OMA.S_oeis_a299911.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 11 := ⟨n - 11, by omega⟩
    have h := P299911.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 11 - 1 = k + 10 by omega,
      show k + 11 - 2 = k + 9 by omega,
      show k + 11 - 3 = k + 8 by omega,
      show k + 11 - 7 = k + 4 by omega,
      show k + 11 - 8 = k + 3 by omega,
      show k + 11 - 9 = k + 2 by omega,
      show k + 11 - 10 = k + 1 by omega,
      P299911.ha (k + 11) (by omega),
      P299911.ha (k + 10) (by omega),
      P299911.ha (k + 9) (by omega),
      P299911.ha (k + 8) (by omega),
      P299911.ha (k + 4) (by omega),
      P299911.ha (k + 3) (by omega),
      P299911.ha (k + 2) (by omega),
      P299911.ha (k + 1) (by omega)]
    linarith
  · have hD : (X^10 - X^9 + X^8 - X^7 - X^3 + X^2 - X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 1, -1, 0, 0, 0, -1, 1, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : ((X^2 + X + 1)*(X^8 + 3*X^7 + 3*X^6 + 3*X^5 + 6*X^4 + 3*X^3 + 3*X^2 + 3*X + 1) : PowerSeries ℤ) = GalCert.polyOf [1, 4, 7, 9, 12, 12, 12, 9, 7, 4, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P299911.hc P299911.hV a P299911.ha _ _ 11 (by decide) (by decide) P299911.hgfw P299911.hsmall
