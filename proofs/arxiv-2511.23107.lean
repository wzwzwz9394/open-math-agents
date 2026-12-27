import OMAStatements.S_arxiv_2511_23107
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
noncomputable section
namespace LCP
open Set Filter Topology ComplexConjugate
open scoped ContDiff

/-!
A counterexample to simple connectivity of the reduced characteristic group.
The Euclidean factor has dimension one. The remaining open manifold has two
real coordinates and four nonzero complex pairs. At its base point we can
read off the axial translation, two circle parameters and four log radii.

The dense lattice twist and the topological obstruction are due to d7.
We implement the torus lift explicitly using quaternion multiplication on
complex pairs. The weights of the four pairs are u, v, u+v, u-v. The key
acts on the last pair so that its new weight is 2u+v. This realizes a
Fibonacci step, whose square implements the required lattice automorphism.
-/

abbrev H := ℂ × ℂ

def sq (p : H) := Complex.normSq p.1 + Complex.normSq p.2
def sc (a : ℂ) (p : H) : H := (a*p.1,a*p.2)
def act (p x : H) : H := (p.1*x.1 - p.2*conj x.2, p.1*x.2+p.2*conj x.1)
def rev (p : H) : H := (conj p.1,-p.2)
def bar (p : H) : H := (p.1,conj p.2)
def cube (p : H) : H := ((sq p : ℂ)*p.1,p.2^3)
def unit (p : H) := sc (Real.sqrt (sq p) : ℂ)⁻¹ p
def key (y z : H) : H := unit (cube (bar (act y (bar z))))

theorem sq_nn (p : H) : 0 ≤ sq p :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem sq_pos {p : H} (hp : p ≠ 0) : 0 < sq p := by
  by_contra! h
  exact hp (Prod.ext (Complex.normSq_eq_zero.mp (by
    unfold sq at h; linarith [Complex.normSq_nonneg p.1,Complex.normSq_nonneg p.2]))
    (Complex.normSq_eq_zero.mp (by
    unfold sq at h; linarith [Complex.normSq_nonneg p.1,Complex.normSq_nonneg p.2])))

@[simp] theorem sq_zero : sq 0 = 0 := by simp [sq]
theorem ne_of_sq {p : H} (hp : 0 < sq p) : p ≠ 0 := by
  rintro rfl
  simp at hp

theorem sq_sc (a : ℂ) (p : H) : sq (sc a p) = Complex.normSq a * sq p := by
  simp [sq,sc,mul_add]

theorem sq_act (p x : H) : sq (act p x) = sq p * sq x := by
  apply Complex.ofReal_injective
  simp only [sq,act, Complex.ofReal_add,Complex.ofReal_mul,← Complex.mul_conj,
    map_mul,map_add,map_sub, starRingEnd_self_apply]
  ring

@[simp] theorem sq_bar (p : H) : sq (bar p) = sq p := by simp [bar,sq]
@[simp] theorem sq_rev (p : H) : sq (rev p) = sq p := by simp [rev,sq]

theorem act_inv (p x : H) (hp : sq p = 1) : act (rev p) (act p x) = x := by
  have h := congrArg Complex.ofReal hp
  simp only [sq,Complex.ofReal_add, ← Complex.mul_conj, Complex.ofReal_one] at h
  ext1 <;> simp only [act,rev,map_add,map_sub,map_mul,starRingEnd_self_apply]
  · linear_combination x.1 * h
  · linear_combination x.2 * h

@[simp] theorem rev_rev (p : H) : rev (rev p) = p := by simp [rev]

theorem cube_ne {p : H} (hp : p ≠ 0) : cube p ≠ 0 := by
  intro h
  have ht : (sq p : ℂ) ≠ 0 := by exact_mod_cast (sq_pos hp).ne'
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  simp [cube,ht] at a b
  exact hp (Prod.ext a b)

theorem sq_unit {p : H} (hp : p ≠ 0) : sq (unit p) = 1 := by
  rw [unit,sq_sc, map_inv₀,Complex.normSq_ofReal,Real.mul_self_sqrt (sq_nn p),
      inv_mul_cancel₀ (sq_pos hp).ne']

theorem sq_key {y z : H} (hy : y ≠ 0) (hz : z ≠ 0) : sq (key y z) = 1 := by
  apply sq_unit
  apply cube_ne
  apply ne_of_sq
  rw [sq_bar,sq_act,sq_bar]
  exact mul_pos (sq_pos hy) (sq_pos hz)

theorem sc_mul (a b : ℂ) (x : H) : sc a (sc b x) = sc (a*b) x := by
  simp [sc,mul_assoc]
@[simp] theorem sc_one (x : H) : sc 1 x = x := by simp [sc]

theorem unit_sc (p : H) (r : ℝ) (hr : 0 < r) : unit (sc r p) = unit p := by
  have hn : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [unit, sq_sc, Complex.normSq_ofReal, ← pow_two, Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq hr.le, Complex.ofReal_mul, mul_inv_rev,sc_mul,mul_assoc,
    inv_mul_cancel₀ hn,mul_one]
  rfl

def bi (a b : ℂ) (x : H) : H := (a*x.1,b*x.2)
def aux (y z : H) := bar (act y (bar z))

theorem aux_formula (y z : H) : aux y z =
    (y.1*z.1 - y.2*z.2, conj y.1*z.2 + conj y.2*z.1) := by
  simp [aux,bar,act]

theorem aux_sc (a b : ℂ) (y z : H) :
    aux (sc a y) (sc b z) = bi (a*b) (conj a*b) (aux y z) := by
  rw [aux_formula,aux_formula]
  ext1 <;> simp only [sc,bi,map_mul] <;> ring

theorem key_sc (y z : H) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    key (sc r y) (sc s z) = key y z := by
  change unit (cube (aux _ _)) = unit (cube (aux _ _))
  rw [aux_sc,Complex.conj_ofReal,← Complex.ofReal_mul]
  change unit (cube (sc ((r*s:ℝ):ℂ) (aux y z))) = _
  have eq (p : H) (c : ℝ) : cube (sc c p) = sc (↑(c^3:ℝ)) (cube p) := by
    rw [cube,sq_sc,Complex.normSq_ofReal]
    ext1 <;> simp only [cube,sc,Complex.ofReal_mul,Complex.ofReal_pow] <;> ring
  rw [eq,unit_sc _ _ (by positivity)]

theorem key_bi (y z : H) (a b : ℂ) (ha : Complex.normSq a = 1)
    (hb : Complex.normSq b = 1) :
    key (sc a y) (sc b z) = bi (a*b) ((conj a*b)^3) (key y z) := by
  change unit (cube (aux _ _)) = bi _ _ (unit (cube (aux _ _)))
  rw [aux_sc]
  have hs (p : H) (c d : ℂ) (hc : Complex.normSq c = 1) (hd : Complex.normSq d = 1) :
      sq (bi c d p) = sq p := by simp [sq,bi,hc,hd]
  have hc : Complex.normSq (a*b) = 1 := by simp [ha,hb]
  have hd : Complex.normSq (conj a*b) = 1 := by simp [ha,hb]
  have eq (p : H) : cube (bi (a*b) (conj a*b) p) =
      bi (a*b) ((conj a*b)^3) (cube p) := by
    rw [cube, hs _ _ _ hc hd]
    ext1 <;> simp only [bi,cube] <;> ring
  rw [eq,unit,hs _ _ _ hc (by simp [hd])]
  ext1 <;> simp only [unit,bi,sc] <;> ring

theorem w_phase (y z w : H) (a b : ℂ) (ha : Complex.normSq a = 1)
    (hb : Complex.normSq b = 1) :
    act (key (sc b y) (sc (a*b) z)) (sc (a*conj b) w) =
      sc (a^2*b) (act (key y z) w) := by
  rw [key_bi _ _ b (a*b) hb (by simp [ha,hb])]
  have hb' : b * conj b = 1 := by rw [Complex.mul_conj,hb,Complex.ofReal_one]
  have ha' : a * conj a = 1 := by rw [Complex.mul_conj,ha,Complex.ofReal_one]
  rw [show conj b * (a*b) = a by rw [mul_comm, mul_assoc,hb',mul_one]]
  ext1 <;> simp only [act,bi,sc,map_mul,starRingEnd_self_apply]
  · linear_combination (a^2*b*(key y z).1*w.1) * hb' -
      (a^2*b*(key y z).2*conj w.2) * ha'
  · linear_combination (a^2*b*(key y z).1*w.2) * hb' +
      (a^2*b*(key y z).2*conj w.1) * ha'

theorem act_real (p w : H) (r : ℝ) : act p (sc r w) = sc r (act p w) := by
  ext1 <;> simp only [act,sc,map_mul,Complex.conj_ofReal] <;> ring

section Smooth
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}
theorem cd_ofReal {f : V → ℝ} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun t => (f t : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x h
theorem cd_conj {f : V → ℂ} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun t => conj (f t)) x :=
  Complex.conjCLE.contDiff.contDiffAt.comp x h
theorem cd_normSq {f : V → ℂ} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun t => Complex.normSq (f t)) x := by
  have a : ContDiffAt ℝ ∞ (fun t => (f t).re) x :=
    Complex.reCLM.contDiff.contDiffAt.comp x h
  have b : ContDiffAt ℝ ∞ (fun t => (f t).im) x :=
    Complex.imCLM.contDiff.contDiffAt.comp x h
  exact (a.mul a).add (b.mul b)
variable {p q : V → H}
theorem cd_sq (h : ContDiffAt ℝ ∞ p x) : ContDiffAt ℝ ∞ (fun t => sq (p t)) x :=
  (cd_normSq h.fst).add (cd_normSq h.snd)
theorem cd_act (h : ContDiffAt ℝ ∞ p x) (k : ContDiffAt ℝ ∞ q x) :
    ContDiffAt ℝ ∞ (fun t => act (p t) (q t)) x :=
  ((h.fst.mul k.fst).sub (h.snd.mul (cd_conj k.snd))).prodMk
    ((h.fst.mul k.snd).add (h.snd.mul (cd_conj k.fst)))
theorem cd_rev (h : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun t => rev (p t)) x :=
  (cd_conj h.fst).prodMk h.snd.neg
theorem cd_bar (h : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun t => bar (p t)) x :=
  h.fst.prodMk (cd_conj h.snd)
theorem cd_cube (h : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun t => cube (p t)) x :=
  ((cd_ofReal (cd_sq h)).mul h.fst).prodMk (h.snd.pow 3)
theorem cd_sc {f : V → ℂ} (hf : ContDiffAt ℝ ∞ f x) (h : ContDiffAt ℝ ∞ p x) :
    ContDiffAt ℝ ∞ (fun t => sc (f t) (p t)) x :=
  (hf.mul h.fst).prodMk (hf.mul h.snd)
theorem cd_unit (h : ContDiffAt ℝ ∞ p x) (hp : p x ≠ 0) :
    ContDiffAt ℝ ∞ (fun t => unit (p t)) x := by
  have hs := sq_pos hp
  apply cd_sc _ h
  have hne : (Real.sqrt (sq (p x)) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hs).ne'
  exact (cd_ofReal ((cd_sq h).sqrt hs.ne')).inv hne
theorem cd_key (h : ContDiffAt ℝ ∞ p x) (k : ContDiffAt ℝ ∞ q x)
    (hp : p x ≠ 0) (hq : q x ≠ 0) :
    ContDiffAt ℝ ∞ (fun t => key (p t) (q t)) x := by
  apply cd_unit (cd_cube (cd_bar (cd_act h (cd_bar k))))
  apply cube_ne
  apply ne_of_sq
  rw [sq_bar,sq_act,sq_bar]
  exact mul_pos (sq_pos hp) (sq_pos hq)
end Smooth

abbrev I := Fin 4
abbrev B := I → H

def ok (z : B) := ∀ i, z i ≠ 0
def turn (z : B) : B := ![z 2,z 0,act (key (z 1) (z 2)) (z 3),z 1]
def back (z : B) : B := ![z 1,z 3,z 0,act (rev (key (z 3) (z 0))) (z 2)]
def perm : Equiv.Perm I where
  toFun := ![2,0,3,1]
  invFun := ![1,3,0,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

theorem sq_turn {z : B} (hz : ok z) (i : I) :
    sq (turn z i) = sq (z (perm i)) := by
  fin_cases i
  · rfl
  · rfl
  · change sq (act (key (z 1) (z 2)) (z 3)) = sq (z 3)
    rw [sq_act,sq_key (hz _) (hz _),one_mul]
  · rfl

theorem ok.turn_ok {z : B} (hz : ok z) : ok (turn z) := by
  intro i
  apply ne_of_sq
  rw [sq_turn hz]
  exact sq_pos (hz _)

theorem ok.back_ok {z : B} (hz : ok z) : ok (back z) := by
  intro i
  fin_cases i
  · exact hz 1
  · exact hz 3
  · exact hz 0
  · apply ne_of_sq
    change 0 < sq (act (rev (key (z 3) (z 0))) (z 2))
    rw [sq_act,sq_rev,sq_key (hz _) (hz _),one_mul]
    exact sq_pos (hz _)

theorem back_turn {z : B} (hz : ok z) : back (turn z) = z := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact act_inv _ _ (sq_key (hz 1) (hz 2))

theorem turn_back {z : B} (hz : ok z) : turn (back z) = z := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · have h := act_inv (rev (key (z 3) (z 0))) (z 2) (by rw [sq_rev,sq_key (hz _) (hz _)])
    rw [rev_rev] at h
    exact h
  · rfl

theorem cd_turn {z : B} (hz : ok z) : ContDiffAt ℝ ∞ turn z := by
  have h (i : I) : ContDiffAt ℝ ∞ (fun t : B => t i) z := by fun_prop
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact h 2
  · exact h 0
  · exact cd_act (cd_key (h 1) (h 2) (hz _) (hz _)) (h 3)
  · exact h 1

theorem cd_back {z : B} (hz : ok z) : ContDiffAt ℝ ∞ back z := by
  have h (i : I) : ContDiffAt ℝ ∞ (fun t : B => t i) z := by fun_prop
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact h 1
  · exact h 3
  · exact h 0
  · exact cd_act (cd_rev (cd_key (h 3) (h 0) (hz _) (hz _))) (h 2)

def spin (a b : ℂ) (z : B) : B := fun i => sc (![a,b,a*b,a*conj b] i) (z i)
def zoom (r : I → ℝ) (z : B) : B := fun i => sc (Real.exp (r i)) (z i)

theorem turn_zoom (r : I → ℝ) (z : B) : turn (zoom r z) = zoom (r ∘ perm) (turn z) := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change act (key (sc (Real.exp (r 1)) (z 1)) (sc (Real.exp (r 2)) (z 2)))
      (sc (Real.exp (r 3)) (z 3)) = sc (Real.exp (r 3)) (act (key (z 1) (z 2)) (z 3))
    rw [key_sc _ _ _ _ (Real.exp_pos _) (Real.exp_pos _),act_real]
  · rfl

theorem turn_spin (z : B) {a b : ℂ} (ha : Complex.normSq a = 1)
    (hb : Complex.normSq b = 1) : turn (spin a b z) = spin (a*b) a (turn z) := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change act (key (sc b (z 1)) (sc (a*b) (z 2))) (sc (a*conj b) (z 3)) =
      sc (a*b*a) (act (key (z 1) (z 2)) (z 3))
    rw [w_phase _ _ _ a b ha hb,show a*b*a = a^2*b by ring]
  · change sc b (z 1) = sc (a*b*conj a) (z 1)
    rw [mul_comm a b,mul_assoc,Complex.mul_conj,ha,Complex.ofReal_one,mul_one]

/-!
Translations of the second real coordinate, the two Hopf phases and
independent positive scalings of the four complex pairs act together.
-/

abbrev Circle1 := AddCircle (1 : ℝ)
abbrev Tor := Circle1 × Circle1
abbrev Radii := I → ℝ
abbrev Par := ℝ × Tor × Radii
abbrev V := ℝ × ℝ × B
def dom : Set V := {x | ok x.2.2}
theorem dom_open : IsOpen dom := by
  convert isOpen_iInter_of_finite (fun i : I =>
    isOpen_ne_fun (show Continuous (fun x : V => x.2.2 i) by fun_prop) (continuous_const (y := (0:H)))) using 1
  ext x
  simp [dom,ok]

def phase (a : Circle1) : ℂ := a.toCircle
@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
theorem phase_add (a b : Circle1) : phase (a+b) = phase a * phase b := by
  simp [phase,AddCircle.toCircle_add]
theorem phase_inj : Function.Injective phase := fun _ _ h =>
  AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)
theorem phase_cont : Continuous phase :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle
@[simp] theorem phase_sq (a : Circle1) : Complex.normSq (phase a) = 1 := by
  rw [← Complex.sq_norm]
  rw [show ‖phase a‖ = 1 from mem_sphere_zero_iff_norm.mp a.toCircle.property,one_pow]

def co (u : Tor) : I → ℂ := ![phase u.1,phase u.2,phase u.1*phase u.2,phase u.1*conj (phase u.2)]
theorem co_add (u v : Tor) (i : I) : co (u+v) i = co u i * co v i := by
  fin_cases i <;> simp [co,phase_add] <;> ring
@[simp] theorem co_sq (u : Tor) (i : I) : Complex.normSq (co u i) = 1 := by
  fin_cases i <;> simp [co]
@[simp] theorem co_zero (i : I) : co 0 i = 1 := by fin_cases i <;> simp [co]
theorem co_cont (i : I) : Continuous (fun u => co u i) := by
  have h := phase_cont
  fin_cases i <;> simp only [co,Fin.zero_eta,Fin.mk_one] <;> dsimp <;> fun_prop

def coeff (p : Par) (i : I) : ℂ := Real.exp (p.2.2 i) * co p.2.1 i
def slide (p : Par) (x : V) : V := (x.1,x.2.1+p.1,fun i => sc (coeff p i) (x.2.2 i))
theorem slide_eq (p : Par) (x : V) : slide p x =
    (x.1,x.2.1+p.1,zoom p.2.2 (spin (phase p.2.1.1) (phase p.2.1.2) x.2.2)) := by
  unfold slide zoom spin
  simp only [sc_mul]
  rfl

theorem coeff_add (p q : Par) (i : I) : coeff (p+q) i = coeff p i * coeff q i := by
  simp only [coeff,Prod.snd_add,Prod.fst_add,Pi.add_apply,co_add,Real.exp_add,Complex.ofReal_mul]
  ring

theorem slide_add (p q : Par) (x : V) : slide (p+q) x = slide p (slide q x) := by
  simp only [slide, sc_mul, coeff_add,Prod.fst_add,add_assoc,add_comm p.1 q.1]

@[simp] theorem slide_zero (x : V) : slide 0 x = x := by
  simp [slide,coeff]

theorem sq_slide (p : Par) (x : V) (i : I) :
    sq ((slide p x).2.2 i) = Real.exp (2*p.2.2 i) * sq (x.2.2 i) := by
  simp only [slide,sq_sc,coeff,two_mul,Real.exp_add,map_mul,Complex.normSq_ofReal,co_sq,mul_one]

theorem slide_mem (p : Par) {x : V} (hx : x ∈ dom) : slide p x ∈ dom := by
  intro i
  apply ne_of_sq
  rw [sq_slide]
  exact mul_pos (Real.exp_pos _) (sq_pos (hx i))

theorem cd_slide (p : Par) : ContDiff ℝ ∞ (slide p) := by
  unfold slide sc
  fun_prop

theorem slide_cont : Continuous (fun w : Par × V => slide w.1 w.2) := by
  have h (i : I) : Continuous (fun p : Par => coeff p i) :=
    ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_apply i).comp continuous_snd.snd)))).mul ((co_cont i).comp continuous_snd.fst)
  unfold slide sc
  fun_prop

def scale := Real.goldenRatio ^ 2
theorem scale_gt : 1 < scale := one_lt_pow₀ Real.one_lt_goldenRatio (by decide)
theorem scale_pos : 0 < scale := zero_lt_one.trans scale_gt
theorem scale_ne : scale ≠ 0 := scale_pos.ne'

def forward (x : V) : V := (x.1+1,x.2.1/scale,turn (turn x.2.2))
def reverseD (x : V) : V := (x.1-1,x.2.1*scale,back (back x.2.2))

theorem forward_mem {x : V} (hx : x ∈ dom) : forward x ∈ dom :=
  ok.turn_ok (ok.turn_ok hx)
theorem reverse_mem {x : V} (hx : x ∈ dom) : reverseD x ∈ dom :=
  ok.back_ok (ok.back_ok hx)

theorem cd_forward {x : V} (hx : x ∈ dom) : ContDiffAt ℝ ∞ forward x :=
  (show ContDiffAt ℝ ∞ (fun a : V => a.1+1) x by fun_prop).prodMk
  ((show ContDiffAt ℝ ∞ (fun a : V => a.2.1/scale) x by fun_prop).prodMk
    ((cd_turn (ok.turn_ok hx)).comp x ((cd_turn hx).comp x contDiffAt_id.snd.snd)))

theorem cd_reverse {x : V} (hx : x ∈ dom) : ContDiffAt ℝ ∞ reverseD x :=
  (show ContDiffAt ℝ ∞ (fun a : V => a.1-1) x by fun_prop).prodMk
  ((show ContDiffAt ℝ ∞ (fun a : V => a.2.1*scale) x by fun_prop).prodMk
    ((cd_back (ok.back_ok hx)).comp x ((cd_back hx).comp x contDiffAt_id.snd.snd)))

open Classical in
def delta : Equiv.Perm V where
  toFun x := if x ∈ dom then forward x else x
  invFun x := if x ∈ dom then reverseD x else x
  left_inv := by
    intro x
    by_cases hx : x ∈ dom
    · simp only [hx,forward_mem hx,if_true]
      simp [forward,reverseD,back_turn (ok.turn_ok hx),back_turn (show ok x.2.2 from hx),
        div_mul_cancel₀ _ scale_ne]
    simp [hx]
  right_inv := by
    intro x
    by_cases hx : x ∈ dom
    · simp only [hx,reverse_mem hx,if_true]
      simp [forward,reverseD,turn_back (ok.back_ok hx),turn_back (show ok x.2.2 from hx),
        mul_div_cancel_right₀ _ scale_ne]
    simp [hx]

theorem delta_apply {x : V} (h : x ∈ dom) : delta x = forward x := if_pos h
theorem delta_inv {x : V} (h : x ∈ dom) : delta⁻¹ x = reverseD x := if_pos h

def rho : Equiv.Perm I := perm * perm
def autom : Equiv.Perm Par where
  toFun p := (p.1/scale,(p.2.1.1+p.2.1.2+p.2.1.1,p.2.1.1+p.2.1.2),p.2.2 ∘ rho)
  invFun p := (p.1*scale,(p.2.1.1-p.2.1.2,p.2.1.2+p.2.1.2-p.2.1.1),p.2.2 ∘ rho.symm)
  left_inv := by
    rintro ⟨y,⟨u,v⟩,r⟩
    simp [div_mul_cancel₀ _ scale_ne,Function.comp_def]
  right_inv := by
    rintro ⟨y,⟨u,v⟩,r⟩
    simp [mul_div_cancel_right₀ _ scale_ne,Function.comp_def]

theorem forward_slide (p : Par) (x : V) : forward (slide p x) = slide (autom p) (forward x) := by
  rw [slide_eq,slide_eq]
  simp only [forward, turn_zoom,turn_spin _ (phase_sq _) (phase_sq _),autom,
    Equiv.coe_fn_mk,add_div,phase_add]
  rw [turn_spin _ (a := phase p.2.1.1 * phase p.2.1.2) (by simp) (phase_sq _)]
  rfl

theorem ziter {A : Type*} (f : Equiv.Perm A) (P : Equiv.Perm A → Prop)
    (base : P 1) (step : ∀ g, P g → P (f*g)) (down : ∀ g, P g → P (f⁻¹*g))
    (k : ℤ) : P (f^k) := by
  induction k using Int.induction_on with
  | zero => simpa using base
  | succ n ih => rw [zpow_add, zpow_one, (Commute.self_zpow f (n:ℤ)).eq.symm]; exact step _ ih
  | pred n ih => rw [sub_eq_neg_add,zpow_add,zpow_neg_one]; exact down _ ih

theorem power_data (k : ℤ) {x : V} (hx : x ∈ dom) :
    (delta^k) x ∈ dom ∧ ContDiffAt ℝ ∞ (⇑(delta^k)) x := by
  apply ziter delta (fun f => f x ∈ dom ∧ ContDiffAt ℝ ∞ (⇑f) x)
  · exact ⟨hx,contDiffAt_id⟩
  · rintro g ⟨h,hg⟩
    have hd : ContDiffAt ℝ ∞ (⇑delta) (g x) :=
      (cd_forward h).congr_of_eventuallyEq (by
        filter_upwards [dom_open.mem_nhds h] with a ha using delta_apply ha)
    rw [Equiv.Perm.mul_apply,delta_apply h]
    exact ⟨forward_mem h,hd.comp x hg⟩
  · rintro g ⟨h,hg⟩
    have hd : ContDiffAt ℝ ∞ (⇑delta⁻¹) (g x) :=
      (cd_reverse h).congr_of_eventuallyEq (by
        filter_upwards [dom_open.mem_nhds h] with a ha using delta_inv ha)
    rw [Equiv.Perm.mul_apply,delta_inv h]
    exact ⟨reverse_mem h,hd.comp x hg⟩

theorem mem_pow (k : ℤ) {x : V} (hx : x ∈ dom) : (delta^k) x ∈ dom :=
  (power_data k hx).1

theorem int_all (P : ℤ → Prop) (h : P 0) (step : ∀ k, P (k+1) ↔ P k) (k : ℤ) : P k := by
  induction k using Int.induction_on with
  | zero => exact h
  | succ n ih => exact (step _).mpr ih
  | pred n ih => exact (step _).mp (by rwa [sub_add_cancel])

theorem pow_next {A : Type*} (f : Equiv.Perm A) (k : ℤ) (x : A) :
    (f^(k+1)) x = f ((f^k) x) := by rw [add_comm,zpow_add,zpow_one]; rfl

theorem pow_slide (k : ℤ) (p : Par) {x : V} (hx : x ∈ dom) :
    (delta^k) (slide p x) = slide ((autom^k) p) ((delta^k) x) := by
  refine int_all (fun j => (delta^j) (slide p x) = slide ((autom^j) p) ((delta^j) x))
    (by simp) ?_ k
  intro j
  rw [pow_next,pow_next,pow_next]
  conv_lhs => rhs; rw [delta_apply (mem_pow j hx),← forward_slide,
    ← delta_apply (slide_mem _ (mem_pow j hx))]
  exact delta.injective.eq_iff

theorem pow_ht (k : ℤ) {x : V} (hx : x ∈ dom) : ((delta^k) x).1 = x.1+k := by
  refine int_all (fun j => ((delta^j) x).1 = x.1+j) (by simp) ?_ k
  intro j
  rw [pow_next, delta_apply (mem_pow j hx)]
  simp [forward,← add_assoc]

theorem pow_y (k : ℤ) {x : V} (hx : x ∈ dom) : ((delta^k) x).2.1 = x.2.1 / scale^k := by
  refine int_all (fun j => ((delta^j) x).2.1 = x.2.1 / scale^j) (by simp) ?_ k
  intro j
  rw [pow_next, delta_apply (mem_pow j hx),zpow_add₀ scale_ne,zpow_one,div_mul_eq_div_div]
  exact div_left_inj' scale_ne

theorem pow_sq (k : ℤ) {x : V} (hx : x ∈ dom) (i : I) :
    sq (((delta^k) x).2.2 i) = sq (x.2.2 ((rho^k) i)) := by
  revert i
  refine int_all (fun j => ∀ i, sq (((delta^j) x).2.2 i) = sq (x.2.2 ((rho^j) i)))
    (by simp) ?_ k
  intro j
  rw [zpow_add,zpow_one, (Commute.self_zpow delta j).eq.symm]
  simp only [Equiv.Perm.mul_apply,delta_apply (mem_pow j hx), forward,
    sq_turn (ok.turn_ok (mem_pow j hx)),sq_turn (show ok ((delta^j) x).2.2 from mem_pow j hx),
    zpow_add,zpow_one]
  constructor
  · intro h i; obtain ⟨i,rfl⟩ := rho.surjective i; exact h i
  · intro h i; exact h (rho i)

theorem pow_autom (k : ℤ) (p : Par) :
    ((autom^k) p).1 = p.1/scale^k ∧ ((autom^k) p).2.2 = p.2.2 ∘ ⇑(rho^k) := by
  refine int_all (fun j => ((autom^j) p).1 = p.1/scale^j ∧
    ((autom^j) p).2.2 = p.2.2 ∘ ⇑(rho^j)) (by simp) ?_ k
  intro j
  rw [pow_next,zpow_add₀ scale_ne,zpow_one,zpow_add,zpow_one]
  change (((autom^j) p).1/scale = _ ∧ ((autom^j) p).2.2 ∘ rho = (p.2.2 ∘ ⇑(rho^j)) ∘ rho) ↔ _
  rw [div_mul_eq_div_div,div_left_inj' scale_ne, rho.surjective.injective_comp_right.eq_iff]

abbrev Form (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] := X →L[ℝ] X →L[ℝ] ℝ

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def pull (a : Form Y) (f : X →L[ℝ] Y) : Form X :=
  ((ContinuousLinearMap.compL ℝ X Y ℝ).flip f).comp (a.comp f)

theorem pull_apply (a : Form Y) (f : X →L[ℝ] Y) (v w : X) :
    pull a f v w = a (f v) (f w) := rfl

theorem cd_pull {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {x : W} {a : W → Form Y} {f : W → X →L[ℝ] Y}
    (ha : ContDiffAt ℝ ∞ a x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun x => pull (a x) (f x)) x :=
  by
    let L : (X →L[ℝ] Y) →L[ℝ] (Y →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ X Y ℝ).flip
    have hl : ContDiff ℝ ∞ (fun a => L a) := by
      exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := X →L[ℝ] Y) (F := (Y →L[ℝ] ℝ) →L[ℝ] (X →L[ℝ] ℝ)) L
    have hc := hl.contDiffAt.comp x hf
    exact hc.clm_comp (ha.clm_comp hf)

theorem cd_smul_form {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {x : W}
    {u : W → ℝ} {f : W → Z} (hu : ContDiffAt ℝ ∞ u x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun a => u a • f a) x := hu.smul hf

theorem form_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Form X) (v w : X) :
    (∑ i ∈ s, f i) v w = ∑ i ∈ s, f i v w := by
  simp

end

open ContinuousLinearMap in
def htForm : Form V :=
  pull (innerSL ℝ (E := ℝ)) (fst ℝ ℝ (ℝ × B)) +
  pull (innerSL ℝ (E := ℝ)) ((fst ℝ ℝ B).comp (snd ℝ ℝ (ℝ × B)))

open ContinuousLinearMap in
def coord (i : I) : V →L[ℝ] H :=
  (proj i).comp ((snd ℝ ℝ B).comp (snd ℝ ℝ (ℝ × B)))

open ContinuousLinearMap in
def partForm (i : I) : Form V :=
  pull (innerSL ℝ (E := ℂ)) ((fst ℝ ℂ ℂ).comp (coord i)) +
  pull (innerSL ℝ (E := ℂ)) ((snd ℝ ℂ ℂ).comp (coord i))

def base (x : V) : Form V := htForm + ∑ i : I, (sq (x.2.2 i))⁻¹ • partForm i

theorem cd_base {x : V} (hx : x ∈ dom) : ContDiffAt ℝ ∞ base x := by
  unfold base
  apply contDiffAt_const.add
  apply ContDiffAt.sum
  intro i _
  exact cd_smul_form ((cd_sq (show ContDiffAt ℝ ∞ (fun v : V => v.2.2 i) x by fun_prop)).inv
    (sq_pos (hx i)).ne') contDiffAt_const

open scoped InnerProductSpace

theorem base_eval (x v w : V) : base x v w =
    ⟪v.1,w.1⟫_ℝ + ⟪v.2.1,w.2.1⟫_ℝ + ∑ i : I, (sq (x.2.2 i))⁻¹ *
    (⟪(v.2.2 i).1,(w.2.2 i).1⟫_ℝ + ⟪(v.2.2 i).2,(w.2.2 i).2⟫_ℝ) := by
  simp only [base,htForm,partForm,add_apply,form_sum_apply,smul_apply,smul_eq_mul]
  rfl

theorem base_symm (x v w : V) : base x v w = base x w v := by
  rw [base_eval,base_eval,real_inner_comm w.1,real_inner_comm w.2.1]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (w.2.2 i).1,real_inner_comm (w.2.2 i).2]

theorem base_diag (x v : V) : base x v v =
    v.1^2 + v.2.1^2 + ∑ i : I, sq (v.2.2 i) / sq (x.2.2 i) := by
  simp only [base_eval,real_inner_self_eq_norm_sq,
    Real.norm_eq_abs,sq_abs,Complex.sq_norm,sq,div_eq_inv_mul]

theorem base_pos {x : V} (hx : x ∈ dom) {v : V} (hv : v ≠ 0) : 0 < base x v v := by
  rw [base_diag]
  have nn (i : I) : 0 ≤ sq (v.2.2 i) / sq (x.2.2 i) := div_nonneg (sq_nn _) (sq_nn _)
  have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nn i)
  by_contra! h
  apply hv
  refine Prod.ext (by change v.1 = 0; nlinarith [sq_nonneg v.2.1]) (Prod.ext ?_ ?_)
  · change v.2.1 = 0
    nlinarith [sq_nonneg v.1]
  funext i
  by_contra hne
  have hp : 0 < sq (v.2.2 i) / sq (x.2.2 i) := div_pos (sq_pos hne) (sq_pos (hx i))
  have hh := Finset.single_le_sum (f := fun i => sq (v.2.2 i) / sq (x.2.2 i))
    (fun j _ => nn j) (Finset.mem_univ i)
  linarith [sq_nonneg v.1,sq_nonneg v.2.1]

def tangentSlide (p : Par) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => (v.1,v.2.1,(slide p v).2.2)
    map_add' := by
      intro v w
      simp only [slide,sc,Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add]
      rfl
    map_smul' := by
      intro c v
      simp only [slide,sc,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Complex.real_smul,
        RingHom.id_apply]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext i
      ext1 <;> simp [Complex.real_smul] <;> ring }

theorem fd_slide (p : Par) (x : V) : fderiv ℝ (slide p) x = tangentSlide p := by
  have h : slide p = fun y => tangentSlide p y + (0,p.1,0) := by
    funext y
    change (y.1,y.2.1+p.1,(slide p y).2.2) = (y.1,y.2.1,(slide p y).2.2) + (0,p.1,0)
    simp
  rw [h]
  exact ((tangentSlide p).hasFDerivAt.add_const _).fderiv

theorem base_slide (p : Par) (x v : V) :
    base (slide p x) (fderiv ℝ (slide p) x v) (fderiv ℝ (slide p) x v) = base x v v := by
  rw [fd_slide,base_diag,base_diag]
  refine congrArg (v.1^2 + v.2.1^2 + ·) (Finset.sum_congr rfl ?_)
  intro i _
  change sq ((slide p v).2.2 i) / sq ((slide p x).2.2 i) = _
  rw [sq_slide,sq_slide,mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-!
Average the pulled back background forms with a smooth cutoff in
height. Near each point the sum reduces to a fixed finite window. Shifting
the indices gives the exact dilation identity.
-/

def bump : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
def weight (k : ℤ) (x : V) := bump (x.1-k) * (scale^k)^2
def derivD (k : ℤ) (x : V) := fderiv ℝ (⇑(delta^k)) x
def term (k : ℤ) (x : V) : Form V :=
  weight k x • pull (base ((delta^(-k)) x)) (derivD (-k) x)
def metric (x : V) : Form V := ∑ᶠ k : ℤ, term k x

theorem weight_nn (k : ℤ) (x : V) : 0 ≤ weight k x :=
  mul_nonneg bump.nonneg (sq_nonneg _)
theorem weight_pos (x : V) : 0 < weight ⌊x.1⌋ x := by
  have ht : x.1 - ⌊x.1⌋ ∈ Metric.closedBall (0:ℝ) bump.rIn := by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    change _ ≤ (1:ℝ)
    linarith [Int.lt_floor_add_one x.1]
  rw [weight,bump.one_of_mem_closedBall ht,one_mul]
  exact sq_pos_of_ne_zero (zpow_ne_zero _ scale_ne)

def window (x : V) := Finset.Icc (⌊x.1⌋ - 4) (⌊x.1⌋ + 4)

theorem term_zero {k : ℤ} {y : V} (hh : bump (y.1-k) = 0) : term k y = 0 := by
  apply DFunLike.ext
  intro u
  apply DFunLike.ext
  intro v
  simp [term,weight,hh,smul_apply]

theorem in_window {x y : V} (hy : |y.1 - x.1| < 1) :
    Function.support (fun i => term i y) ⊆ (window x : Set ℤ) := by
  intro k h
  have ht : |y.1 - k| < 2 := by
    by_contra! h'
    have hh : bump (y.1 - k) = 0 := bump.zero_of_le_dist (by
      rw [Real.dist_eq,sub_zero]; exact h')
    exact h (term_zero hh)
  simp only [abs_lt] at hy ht
  rw [window,Finset.mem_coe,Finset.mem_Icc]
  constructor
  · rw [← Int.cast_le (R := ℝ)]
    push_cast
    linarith [Int.floor_le x.1]
  · rw [← Int.cast_le (R := ℝ)]
    push_cast
    linarith [Int.lt_floor_add_one x.1]

theorem metric_sum (x : V) : metric x = ∑ k ∈ window x, term k x :=
  finsum_eq_sum_of_support_subset _ (in_window (x := x) (y := x) (by simp))

theorem cd_term (k : ℤ) {x : V} (hx : x ∈ dom) : ContDiffAt ℝ ∞ (term k) x := by
  have h := (power_data (-k) hx).2
  have hd : ContDiffAt ℝ ∞ (derivD (-k)) x := h.fderiv_right (by simp)
  have hb : ContDiff ℝ ∞ (⇑bump) := bump.contDiff
  have hw : ContDiffAt ℝ ∞ (weight k) x := by
    exact (hb.contDiffAt.comp x (show ContDiffAt ℝ ∞ (fun x : V => x.1 - k) x by fun_prop)).mul
      contDiffAt_const
  exact cd_smul_form hw (cd_pull ((cd_base (mem_pow _ hx)).comp x h) hd)

theorem cd_metric {x : V} (hx : x ∈ dom) : ContDiffAt ℝ ∞ metric x := by
  have h : ContDiffAt ℝ ∞ (fun y => ∑ k ∈ window x, term k y) x :=
    ContDiffAt.sum (fun i _ => cd_term i hx)
  apply h.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto x) (Metric.ball_mem_nhds x.1 zero_lt_one)] with y hy
  exact finsum_eq_sum_of_support_subset _ (in_window (by rwa [Set.mem_preimage,Metric.mem_ball,Real.dist_eq] at hy))

theorem pow_differentiable (k : ℤ) {x : V} (hx : x ∈ dom) :
    DifferentiableAt ℝ (⇑(delta^k)) x := (power_data k hx).2.differentiableAt (by simp)

theorem pow_comp (j k : ℤ) (x : V) : (delta^j) ((delta^k) x) = (delta^(j+k)) x := by
  rw [zpow_add]; rfl

theorem deriv_comp (j k : ℤ) {x : V} (hx : x ∈ dom) (v : V) :
    derivD j ((delta^k) x) (derivD k x v) = derivD (j+k) x v := by
  have h : (⇑(delta^(j+k))) = (⇑(delta^j)) ∘ (⇑(delta^k)) := funext fun x => (pow_comp _ _ x).symm
  unfold derivD
  rw [h, fderiv_comp x (pow_differentiable _ (mem_pow _ hx)) (pow_differentiable _ hx)]
  rfl

theorem deriv_ne (k : ℤ) {x : V} (hx : x ∈ dom) {v : V} (hv : v ≠ 0) :
    derivD k x v ≠ 0 := by
  intro h
  have ht := deriv_comp (-k) k hx v
  rw [h,map_zero,neg_add_cancel] at ht
  have he : (⇑(delta^(0:ℤ))) = id := by simp
  rw [derivD,he,fderiv_id] at ht
  exact hv ht.symm

theorem deriv_slide (k : ℤ) {x : V} (hx : x ∈ dom) (p : Par) (v : V) :
    derivD k (slide p x) (fderiv ℝ (slide p) x v) =
      fderiv ℝ (slide ((autom^k) p)) ((delta^k) x) (derivD k x v) := by
  have h : (⇑(delta^k)) ∘ slide p =ᶠ[𝓝 x] slide ((autom^k) p) ∘ (⇑(delta^k)) := by
    filter_upwards [dom_open.mem_nhds hx] with y hy using pow_slide _ _ hy
  have hs (q : Par) (y : V) := (cd_slide q).contDiffAt (x := y) |>.differentiableAt (by simp)
  have hh := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (pow_differentiable _ (slide_mem _ hx)) (hs _ _),
      fderiv_comp x (hs _ _) (pow_differentiable _ hx)] at hh
  exact DFunLike.congr_fun hh v

theorem metric_symm (x v w : V) : metric x v w = metric x w v := by
  rw [metric_sum,form_sum_apply,form_sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [term,smul_apply,pull_apply]
  rw [base_symm]

theorem metric_pos {x : V} (hx : x ∈ dom) {v : V} (hv : v ≠ 0) :
    0 < metric x v v := by
  rw [metric_sum,form_sum_apply]
  simp only [term,smul_apply,smul_eq_mul,pull_apply]
  apply Finset.sum_pos'
  · exact fun i _ => mul_nonneg (weight_nn _ _) (base_pos (mem_pow _ hx) (deriv_ne _ hx hv)).le
  exact ⟨⌊x.1⌋,by simp [window],mul_pos (weight_pos _) (base_pos (mem_pow _ hx) (deriv_ne _ hx hv))⟩

theorem metric_slide {x : V} (hx : x ∈ dom) (p : Par) (v : V) :
    metric (slide p x) (fderiv ℝ (slide p) x v) (fderiv ℝ (slide p) x v) = metric x v v := by
  rw [metric_sum,metric_sum,form_sum_apply,form_sum_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [term,smul_apply,pull_apply]
  rw [deriv_slide _ hx,pow_slide _ _ hx,base_slide]
  rfl

theorem metric_pow (j : ℤ) {x : V} (hx : x ∈ dom) (v : V) :
    metric ((delta^j) x) (derivD j x v) (derivD j x v) = (scale^j)^2 * metric x v v := by
  have hb (k : ℤ) : ((delta^j) x).1 - ((k+j:ℤ):ℝ) = x.1-k := by
    rw [pow_ht _ hx,Int.cast_add]; ring
  have h : metric ((delta^j) x) = ∑ k ∈ window x, term (k+j) ((delta^j) x) := by
    unfold metric
    rw [← finsum_comp_equiv (Equiv.addRight j)]
    apply finsum_eq_sum_of_support_subset
    intro k hk
    have hl : |x.1 - k| < 2 := by
      by_contra! h'
      apply hk
      apply term_zero
      rw [show Equiv.addRight j k = k+j by rfl,hb]
      exact bump.zero_of_le_dist (by rw [Real.dist_eq,sub_zero];exact h')
    rw [window,Finset.mem_coe,Finset.mem_Icc]
    rw [abs_lt] at hl
    constructor
    · rw [← Int.cast_le (R := ℝ)]
      push_cast
      linarith [Int.floor_le x.1]
    · rw [← Int.cast_le (R := ℝ)]
      push_cast
      linarith [Int.lt_floor_add_one x.1]
  rw [h,metric_sum,form_sum_apply,form_sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [term,smul_apply,pull_apply,smul_eq_mul,weight,hb,zpow_add₀ scale_ne,
    pow_comp,deriv_comp _ _ hx,show -(k+j)+j = -k by omega]
  ring

/-!
Realize the form on a single open chart. We compare path lengths
in these coordinates to transfer the metric identities to distances.
-/

open Bundle Manifold
open scoped Manifold
section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : Type*} [TopologicalSpace N] [Nonempty N] {c : N → F}

theorem vonN [FiniteDimensional ℝ F] (A : (F →L[ℝ] F →L[ℝ] ℝ)) (h : ∀ v : F, v ≠ 0 → 0 < A v v) :
    Bornology.IsVonNBounded ℝ {v : F | A v v < 1} := by
  have hc : Continuous (fun v => A v v) := A.continuous.clm_apply continuous_id
  by_cases hs : (Metric.sphere (0:F) 1).Nonempty
  · obtain ⟨z,hz,hm⟩ := (isCompact_sphere _ _).exists_isMinOn hs hc.continuousOn
    have hz' := h z (by rintro rfl; simp at hz)
    refine (NormedSpace.isVonNBounded_ball ℝ F (1 + 1 / A z z)).subset ?_
    intro v hv
    change A v v < 1 at hv
    rw [Metric.mem_ball,dist_zero_right]
    by_cases hv' : v = 0
    · rw [hv',norm_zero]; positivity
    have hn := norm_pos_iff.mpr hv'
    have ht : ‖v‖⁻¹ • v ∈ Metric.sphere (0:F) 1 := by
      simp [norm_smul,inv_mul_cancel₀ hn.ne']
    have ha : A z z ≤ A (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hm ht
    rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,
        ← mul_inv,← div_eq_inv_mul,le_div_iff₀ (by positivity)] at ha
    have hh : ‖v‖ * ‖v‖ < 1 / A z z := (lt_div_iff₀ hz').mpr (by linarith)
    nlinarith [sq_nonneg (‖v‖ - 1)]
  refine (NormedSpace.isVonNBounded_ball ℝ F 1).subset ?_
  intro v _
  by_cases hv : v = 0
  · simp [hv]
  exact (hs ⟨‖v‖⁻¹ • v,by simp [norm_smul,inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']⟩).elim

variable (hc : IsOpenEmbedding c)
def chartMetric [FiniteDimensional ℝ F] (g : F → (F →L[ℝ] F →L[ℝ] ℝ))
    (hs : ∀ x : N, ∀ v w, g (c x) v w = g (c x) w v)
    (hp : ∀ x : N, ∀ v, v ≠ 0 → 0 < g (c x) v v)
    (hd : ∀ x : N, ContDiffAt ℝ ∞ g (c x)) :
    letI := hc.singletonChartedSpace
    letI : IsManifold 𝓘(ℝ,F) ∞ N := hc.isManifold_singleton
    ContMDiffRiemannianMetric 𝓘(ℝ,F) ∞ F (fun x : N => TangentSpace 𝓘(ℝ,F) x) := by
  letI := hc.singletonChartedSpace
  letI : IsManifold 𝓘(ℝ,F) ∞ N := hc.isManifold_singleton
  refine { inner := fun x => g (c x), symm := hs, pos := hp, isVonNBounded := fun x => vonN (F := F) (g (c x)) (hp x), contMDiff := ?_ }
  intro x
  let A : ∀ x : N, TangentSpace 𝓘(ℝ,F) x →L[ℝ] TangentSpace 𝓘(ℝ,F) x →L[ℝ] ℝ := fun x => g (c x)
  refine (contMDiffAt_section (IB := 𝓘(ℝ,F)) (F := (F →L[ℝ] F →L[ℝ] ℝ)) (E := fun y : N => TangentSpace 𝓘(ℝ,F) y →L[ℝ] TangentSpace 𝓘(ℝ,F) y →L[ℝ] ℝ) (n := ∞) (s := A) x).mpr ?_
  have h : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ c x := contMDiffAt_extChartAt
  have hm : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,(F →L[ℝ] F →L[ℝ] ℝ)) ∞ (g ∘ c) x := (hd x).contMDiffAt.comp x h
  convert! hm using 1
  funext y
  apply DFunLike.ext
  intro v
  apply DFunLike.ext
  intro w
  erw [hom_trivializationAt_apply (RingHom.id ℝ) (F₁ := F) (F₂ := F →L[ℝ] ℝ)
    (E₁ := fun y : N => TangentSpace 𝓘(ℝ,F) y) (E₂ := fun y : N => TangentSpace 𝓘(ℝ,F) y →L[ℝ] ℝ)]
  simp only [ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply]
  have hbase : y ∈ (chartAt F x).source := mem_univ y
  have ht : y ∈ (trivializationAt F (fun z : N => TangentSpace 𝓘(ℝ,F) z) x).baseSet := hbase
  have ht' : y ∈ (trivializationAt (F →L[ℝ] ℝ) (fun z : N => TangentSpace 𝓘(ℝ,F) z →L[ℝ] ℝ) x).baseSet :=
    ⟨ht,mem_univ y⟩
  have hs' (a : F) : (trivializationAt F (fun z : N => TangentSpace 𝓘(ℝ,F) z) x).symmL ℝ y a = a := by
    erw [TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ,F)) hbase]
    exact tangentCoordChange_self (I := 𝓘(ℝ,F)) (v := a) (mem_extChartAt_source y)
  rw [Trivialization.continuousLinearMapAt_apply_of_mem _ _ ht']
  erw [hom_trivializationAt_apply (RingHom.id ℝ) (F₁ := F) (F₂ := ℝ)
    (E₁ := fun y : N => TangentSpace 𝓘(ℝ,F) y) (E₂ := Bundle.Trivial N ℝ)]
  simp only [ContinuousLinearMap.inCoordinates,ContinuousLinearMap.comp_apply,hs']
  simp [A]
  rfl
end

open MeasureTheory
theorem finite_edist {X : Type*} [EMetricSpace X] [PreconnectedSpace X] (x y : X) :
    edist x y ≠ ⊤ := by
  let s := Metric.eball y ⊤
  have hc : IsClopen s := by
    refine ⟨isOpen_compl_iff.mp ?_, Metric.isOpen_eball⟩
    apply EMetric.isOpen_iff.mpr
    intro a ha
    refine ⟨⊤,by simp,?_⟩
    intro b hb h
    apply ha
    exact (edist_triangle a b y).trans_lt (ENNReal.add_lt_top.mpr
      ⟨by rw [edist_comm]; exact hb,h⟩)
  have hx : x ∈ s := by rw [hc.eq_univ ⟨y,by simp [s]⟩];trivial
  exact ne_of_lt hx

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
variable [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ,F) x)]

theorem dist_bound {f : N → N} (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) 1 f) {r : ℝ} (hr : 0 < r)
    (hd : ∀ (x : N) (v : TangentSpace 𝓘(ℝ,F) x), ‖mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) f x v‖ = r * ‖v‖)
    (x y : N) : riemannianEDist 𝓘(ℝ,F) (f x) (f y) ≤ ENNReal.ofReal r * riemannianEDist 𝓘(ℝ,F) x y := by
  have hn := (ENNReal.ofReal_pos.mpr hr).ne'
  rw [riemannianEDist_def,riemannianEDist_def, ENNReal.mul_iInf_of_ne hn ENNReal.ofReal_ne_top]
  refine le_iInf fun γ => ?_
  rw [ENNReal.mul_iInf_of_ne hn ENNReal.ofReal_ne_top]
  refine le_iInf fun hγ => ?_
  let η := γ.map hf.continuous
  have hm : ContMDiff (𝓡∂ 1) 𝓘(ℝ,F) 1 η := hf.comp hγ
  refine (iInf₂_le η hm).trans_eq ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro z
  have he : ⇑η = f ∘ γ := rfl
  rw [he,mfderiv_comp z (hf.mdifferentiable one_ne_zero _) (hγ.mdifferentiable one_ne_zero _),
    ContinuousLinearMap.comp_apply,← ofReal_norm, hd, ENNReal.ofReal_mul hr.le, ofReal_norm]
end

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : Type*} [TopologicalSpace N] [Nonempty N] {c : N → F} (hc : IsOpenEmbedding c)

theorem in_chart {f : N → N} {a : F → F} (h : ∀ x, c (f x) = a (c x))
    (ha : ∀ x, ContDiffAt ℝ ∞ a (c x)) :
    letI := hc.singletonChartedSpace
    ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) 1 f ∧ ∀ (x : N) (v : F), mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) f x v = fderiv ℝ a (c x) v := by
  let := hc.singletonChartedSpace
  have eq (x : N) : writtenInExtChartAt 𝓘(ℝ,F) 𝓘(ℝ,F) x f =ᶠ[𝓝 (c x)] a := by
    have hmem : (extChartAt 𝓘(ℝ,F) x).target ∈ 𝓝 (c x) :=
      extChartAt_target_mem_nhds (I := 𝓘(ℝ,F)) x
    filter_upwards [hmem] with y hy
    change c (f ((extChartAt 𝓘(ℝ,F) x).symm y)) = a y
    rw [h]
    exact congrArg a ((extChartAt 𝓘(ℝ,F) x).right_inv hy)
  have hm : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,F) 1 f := by
    intro x
    refine contMDiffAt_iff.mpr ⟨?_,?_⟩
    · apply hc.tendsto_nhds_iff.mpr
      rw [show c ∘ f = a ∘ c from funext h,h]
      exact (ha x).continuousAt.tendsto.comp (hc.continuous.tendsto _)
    · exact (((ha x).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).congr_of_eventuallyEq (eq x)).contDiffWithinAt
  refine ⟨hm,fun x v => ?_⟩
  unfold mfderiv
  erw [if_pos (hm.mdifferentiable one_ne_zero x)]
  have he : range (⇑𝓘(ℝ,F)) = univ := range_id
  have ht : fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ,F) 𝓘(ℝ,F) x f) (range (⇑𝓘(ℝ,F))) (c x) =
      fderiv ℝ a (c x) := by
    rw [he,fderivWithin_univ]
    exact (eq x).fderiv_eq
  exact DFunLike.congr_fun ht v

variable [FiniteDimensional ℝ F] [T3Space N] [PreconnectedSpace N]

def GiveMetric {X : Type*} (c : X → F) (g : F → (F →L[ℝ] F →L[ℝ] ℝ)) (P : Prop) : Prop :=
    ∀ [MetricSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
      [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,F) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun x : X => TangentSpace 𝓘(ℝ,F) x)]
      [IsRiemannianManifold 𝓘(ℝ,F) X], IsOpenEmbedding c →
      (∀ (f : X → X) (a : F → F) (r : ℝ), 0 < r →
        (∀ x, c (f x) = a (c x)) → (∀ x, ContDiffAt ℝ ∞ a (c x)) →
        (∀ x v, g (a (c x)) (fderiv ℝ a (c x) v) (fderiv ℝ a (c x) v) =
          r^2 * g (c x) v v) → ∀ x y, dist (f x) (f y) ≤ r * dist x y) → P

include hc in
theorem realize (g : F → (F →L[ℝ] F →L[ℝ] ℝ))
    (hs : ∀ x : N, ∀ v w, g (c x) v w = g (c x) w v)
    (hp : ∀ x : N, ∀ v, v ≠ 0 → 0 < g (c x) v v)
    (hd : ∀ x : N, ContDiffAt ℝ ∞ g (c x))
    (P : Prop)
    (finish : GiveMetric c g P) : P := by
  let := hc.singletonChartedSpace
  let : IsManifold 𝓘(ℝ,F) ∞ N := hc.isManifold_singleton
  let G := chartMetric hc g hs hp hd
  let : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ,F) x) := ⟨G.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun x : N => TangentSpace 𝓘(ℝ,F) x) :=
    ⟨G.inner,G.contMDiff,fun _ _ _ => rfl⟩
  let : IsContinuousRiemannianBundle F (fun x : N => TangentSpace 𝓘(ℝ,F) x) :=
    ⟨G.inner,G.contMDiff.continuous,fun _ _ _ => rfl⟩
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric 𝓘(ℝ,F) N
  let : MetricSpace N := EMetricSpace.toMetricSpace finite_edist
  let : IsRiemannianManifold 𝓘(ℝ,F) N := ⟨fun _ _ => rfl⟩
  unfold GiveMetric at finish
  apply finish hc
  intro f a r hr h ha hb x y
  obtain ⟨hm,he⟩ := in_chart hc h ha
  have H (z : N) (v : TangentSpace 𝓘(ℝ,F) z) : ‖mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) f z v‖ = r * ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hr.le (norm_nonneg _))).mp
    rw [mul_pow,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    change g (c (f z)) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) f z v) (mfderiv 𝓘(ℝ,F) 𝓘(ℝ,F) f z v) = r^2 * g (c z) v v
    erw [he z v,h]
    exact hb z v
  have hh : edist (f x) (f y) ≤ ENNReal.ofReal r * edist x y := dist_bound hm hr H x y
  rw [edist_dist,edist_dist,← ENNReal.ofReal_mul hr.le] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr.le dist_nonneg)).mp hh
end

structure Space (N : Type*) [MetricSpace N] where
  c : N → V
  emb : IsOpenEmbedding c
  ran : range c = dom
  bound : ∀ (f : N → N) (a : V → V) (r : ℝ), 0 < r →
    (∀ x, c (f x) = a (c x)) → (∀ x ∈ dom, ContDiffAt ℝ ∞ a x) →
    (∀ x ∈ dom, ∀ v, metric (a x) (fderiv ℝ a x v) (fderiv ℝ a x v) =
      r^2 * metric x v v) → ∀ x y, dist (f x) (f y) ≤ r * dist x y

abbrev Model := EuclideanSpace ℝ (Fin 18)

def coordIso : V ≃L[ℝ] Model :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simp [Model,V,B,I,H,Module.finrank_prod,Module.finrank_pi_fintype,
      Complex.finrank_real_complex])

def Lifted (f : V → V) : Model → Model := coordIso ∘ f ∘ coordIso.symm
def geometric (x : Model) : Form Model :=
  pull (metric (coordIso.symm x)) coordIso.symm.toContinuousLinearMap

theorem cd_geometric {x : V} (hx : x ∈ dom) : ContDiffAt ℝ ∞ geometric (coordIso x) := by
  have h : ContDiffAt ℝ ∞ metric (coordIso.symm (coordIso x)) := by
    rw [coordIso.symm_apply_apply]
    exact cd_metric hx
  exact cd_pull (h.comp _ coordIso.symm.contDiff.contDiffAt) contDiffAt_const

theorem lift_fd {a : V → V} {x : V} (ha : ContDiffAt ℝ ∞ a x) (v : Model) :
    coordIso.symm (fderiv ℝ (Lifted a) (coordIso x) v) =
      fderiv ℝ a x (coordIso.symm v) := by
  have h : DifferentiableAt ℝ a (coordIso.symm (coordIso x)) :=
    by rw [coordIso.symm_apply_apply]; exact ha.differentiableAt (by simp)
  unfold Lifted
  rw [fderiv_comp _ coordIso.differentiableAt (h.comp _ coordIso.symm.differentiableAt),
    fderiv_comp _ h coordIso.symm.differentiableAt,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,coordIso.symm_apply_apply,coordIso.fderiv,coordIso.symm.fderiv]
  simp

theorem uncoord {X : Type*} [MetricSpace X] {c : X → V} (hc : IsOpenEmbedding (coordIso ∘ c)) :
    IsOpenEmbedding c := by
  convert coordIso.symm.toHomeomorph.isOpenEmbedding.comp hc using 1
  funext x
  exact (coordIso.symm_apply_apply (c x)).symm

section
variable {N : Type*} [TopologicalSpace N] [Nonempty N] [T3Space N] [PreconnectedSpace N]
def GiveSpace (X : Type*) (P : Prop) : Prop :=
  ∀ [MetricSpace X] [ChartedSpace Model X] [IsManifold 𝓘(ℝ,Model) ∞ X]
      [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Model) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ,Model) ∞ Model (fun x : X => TangentSpace 𝓘(ℝ,Model) x)]
      [IsRiemannianManifold 𝓘(ℝ,Model) X], Space X → P

theorem makeSpace {c : N → V} (hc : IsOpenEmbedding c) (h : range c = dom)
    (P : Prop)
    (finish : GiveSpace N P) : P := by
  have hc' : IsOpenEmbedding (coordIso ∘ c) := coordIso.toHomeomorph.isOpenEmbedding.comp hc
  have hmem (x : N) : c x ∈ dom := h ▸ mem_range_self x
  refine realize hc' geometric ?_ ?_ (fun x => cd_geometric (hmem x)) P ?_
  · intro x v w; exact metric_symm _ _ _
  · intro x v hv
    rw [Function.comp_apply,geometric,pull_apply,coordIso.symm_apply_apply]
    exact metric_pos (hmem x) (by simpa using hv)
  unfold GiveMetric
  intro mn ch im rb ib ir hc'' bd
  unfold GiveSpace at finish
  refine finish ⟨c,@uncoord N mn c hc'',h,?_⟩
  intro f a r hr hf ha hg
  refine bd f (Lifted a) r hr ?_ ?_ ?_
  · intro x
    simp [Lifted,hf]
  · intro x
    have ht := ha (c x) (hmem x)
    have ha' : ContDiffAt ℝ ∞ a (coordIso.symm ((coordIso ∘ c) x)) := by simpa using ht
    exact coordIso.contDiff.contDiffAt.comp _ (ha'.comp _ coordIso.symm.contDiff.contDiffAt)
  · intro x v
    simp only [geometric,pull_apply,Function.comp_apply,
      ContinuousLinearEquiv.coe_coe,coordIso.symm_apply_apply,lift_fd (ha (c x) (hmem x))]
    simp only [Lifted,Function.comp_apply,coordIso.symm_apply_apply]
    exact hg _ (hmem x) _
end

/-!
Fill loops while avoiding the four zero coordinates. A perturbation
of a smooth map from the plane into a real four-dimensional space can
avoid a point. We keep the prescribed compact boundary fixed.
-/

abbrev Plane := ℝ × ℝ

theorem avoid {f : Plane → H} (hf : Continuous f) {s : Set Plane} (hs : IsCompact s)
    (hne : ∀ x ∈ s, f x ≠ 0) :
    ∃ g : Plane → H, Continuous g ∧ EqOn g f s ∧ ∀ x, g x ≠ 0 := by
  obtain ⟨d,hd,hm⟩ := hs.exists_forall_le' hf.norm.continuousOn
    (fun x hx => norm_pos_iff.mpr (hne x hx))
  have he : 0 < d/4 := by positivity
  obtain ⟨g,hg,hclose,_⟩ := hf.exists_contDiff_approx 1 (ε := fun _ => d/4)
    continuous_const (fun _ => he)
  have hdense := (show ContDiff ℝ 1 g from hg).dense_compl_range_of_finrank_lt_finrank
    (by simp [Plane,H,Module.finrank_prod,Complex.finrank_real_complex])
  obtain ⟨z,hz,hz'⟩ := hdense.exists_dist_lt 0 he
  rw [dist_zero_left] at hz'
  let S := {x | ‖f x‖ ≤ d/2}
  have hc : IsClosed S := isClosed_le hf.norm continuous_const
  obtain ⟨b,hb,hb',hb''⟩ := exists_continuous_zero_one_of_isClosed hs.isClosed hc
    (Set.disjoint_left.mpr fun x hx hx' => by change ‖f x‖ ≤ d/2 at hx'; linarith [hm x hx])
  refine ⟨fun x => f x + b x • (g x - f x - z),by fun_prop,?_,?_⟩
  · intro x hx
    simp [show b x = 0 from hb hx]
  intro x
  dsimp only
  by_cases h : x ∈ S
  · rw [show b x = 1 from hb' h,one_smul,← add_sub_assoc,add_sub_cancel]
    exact sub_ne_zero.mpr (fun h => hz ⟨x,h⟩)
  have ht : d/2 < ‖f x‖ := not_le.mp h
  have hsub := norm_sub_le (g x - f x) z
  have hc' := hclose x
  rw [dist_eq_norm] at hc'
  intro heq
  have H := congrArg norm (eq_neg_of_add_eq_zero_left heq)
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hb'' x).1] at H
  linarith [mul_le_of_le_one_left (norm_nonneg (g x - f x - z)) (hb'' x).2]

theorem avoid_dom {f : Plane → V} (hf : Continuous f) {s : Set Plane} (hs : IsCompact s)
    (hne : ∀ x ∈ s, f x ∈ dom) :
    ∃ g : Plane → V, Continuous g ∧ EqOn g f s ∧ ∀ x, g x ∈ dom := by
  have h (i : I) := avoid (show Continuous (fun x => (f x).2.2 i) by fun_prop) hs
    (fun x hx => hne x hx i)
  choose g h₁ h₂ h₃ using h
  refine ⟨fun x => ((f x).1,(f x).2.1,fun i => g i x),?_,?_,fun x i => h₃ i x⟩
  · exact hf.fst.prodMk (hf.snd.fst.prodMk (continuous_pi fun i => h₁ i))
  intro x hx
  exact Prod.ext rfl (Prod.ext rfl (funext fun i => h₂ i hx))

def origin : V := (0,0,fun _ => (1,0))
theorem origin_mem : origin ∈ dom := by
  intro i
  simp [origin]

theorem dom_path : IsPathConnected dom := by
  refine ⟨origin,origin_mem,?_⟩
  intro y hy
  let f (t : Plane) := (1-t.1) • origin + t.1 • y
  have a : f (0,0) = origin := by simp [f]
  have b : f (1,0) = y := by simp [f]
  let s : Set Plane := {(0,0),(1,0)}
  have hs : IsCompact s := isCompact_singleton.insert _
  have hf : ∀ t ∈ s, f t ∈ dom := by
    rintro t (rfl|ht)
    · rw [a]; exact origin_mem
    rw [mem_singleton_iff.mp ht,b]
    exact hy
  obtain ⟨g,hg,he,h⟩ := avoid_dom (f := f) (by unfold f; fun_prop) hs hf
  refine ⟨⟨⟨fun t => g (t,0),by fun_prop⟩,?_,?_⟩,fun _ => h _⟩
  · exact (he (show ((0,0) : Plane) ∈ s by simp [s])).trans a
  · exact (he (show ((1,0) : Plane) ∈ s by simp [s])).trans b

theorem dom_simple : IsSimplyConnected dom := by
  refine isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mpr ⟨dom_path,?_⟩
  intro x p hp
  let f (t : Plane) := (1-t.1) • p.extend t.2 + t.1 • x
  have a (t : unitInterval) : f (0,t) = p t := by simp [f,p.extend_apply t.2]
  have b (t : unitInterval) : f (1,t) = x := by simp [f]
  have c (t : ℝ) : (1-t) • x + t • x = x := by rw [← add_smul,sub_add_cancel,one_smul]
  have l (t : unitInterval) : f (t,0) = x := by simpa [f] using c t
  have r (t : unitInterval) : f (t,1) = x := by simpa [f] using c t
  let s : Set Plane := range (fun t : unitInterval => ((0:ℝ),(t:ℝ))) ∪
    range (fun t : unitInterval => ((1:ℝ),(t:ℝ))) ∪
    range (fun t : unitInterval => ((t:ℝ),(0:ℝ))) ∪
    range (fun t : unitInterval => ((t:ℝ),(1:ℝ)))
  have hs : IsCompact s := by
    unfold s
    repeat' first | apply IsCompact.union | apply isCompact_range; fun_prop
  have hx : x ∈ dom := by simpa using hp 0
  have hf : ∀ t ∈ s, f t ∈ dom := by
    rintro t (((⟨u,rfl⟩|⟨u,rfl⟩)|⟨u,rfl⟩)|⟨u,rfl⟩)
    · rw [a]; exact hp u
    · rw [b]; exact hx
    · rw [l]; exact hx
    · rw [r]; exact hx
  obtain ⟨g,hg,he,h⟩ := avoid_dom (f := f) (by unfold f; fun_prop) hs hf
  refine ⟨{ toFun := fun t => g (t.1,t.2)
            continuous_toFun := by fun_prop
            map_zero_left := fun t => (he (Or.inl (Or.inl (Or.inl ⟨t,rfl⟩)))).trans (a t)
            map_one_left := fun t => (he (Or.inl (Or.inl (Or.inr ⟨t,rfl⟩)))).trans (b t)
            prop' := ?_ },fun _ => h _⟩
  intro t u hu
  rcases hu with h0|h1
  · rw [show u = 0 from h0]
    exact ((he (Or.inl (Or.inr ⟨t,rfl⟩))).trans (l t)).trans p.source.symm
  rw [mem_singleton_iff.mp h1]
  exact ((he (Or.inr ⟨t,rfl⟩)).trans (r t)).trans p.target.symm

/-!
Rigidity in flat charts. The four-point expression detects the
ratios of lengths of differences of displacements to lengths of chords.
For small isometries these ratios propagate across overlapping charts.
The dilation conjugates consecutive translations, forcing the ratios
to vanish and then contradicting convergence to the identity.
-/

open scoped InnerProductSpace

def quad {N : Type*} [MetricSpace N] (a b c d : N) (t : ℝ) :=
  dist a b ^ 2 + t^2 * dist c d ^ 2 -
    t * (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2)

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem quad_eq (a b c d : E) (t : ℝ) :
    quad a b c d t = ‖(a-b) - t • (c-d)‖^2 := by
  simp only [quad,dist_eq_norm, norm_sub_sq_real,real_inner_smul_right,inner_sub_left,
    inner_sub_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring
end

section
variable {N E : Type*} [MetricSpace N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
structure Patch (U : Set N) (C : N → E) : Prop where
  openU : IsOpen U
  image : IsOpen (C '' U)
  iso : ∀ x ∈ U, ∀ y ∈ U, dist (C x) (C y) = dist x y

def Gap (T : N → N) (x y : N) := quad (T x) (T y) x y 1
def witnesses (T : N → N) (s : Set N) (r : ℝ) :=
  ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ Gap T x y = r * (dist x y)^2

def ratios (T : N → N) (x : N) : Set ℝ :=
  {r | ∀ s ∈ 𝓝 x, witnesses T s r}

namespace Patch
variable {U : Set N} {C : N → E} (h : Patch U C)
include h

omit [InnerProductSpace ℝ E] in
theorem around {z : N} (hz : z ∈ U) {s : Set N} (hs : s ∈ 𝓝 z) :
    ∃ l : ℝ, 0 < l ∧ ∀ a, dist a (C z) = l → ∃ w ∈ s ∩ U, C w = a := by
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨d,hd,hd'⟩ := Metric.isOpen_iff.mp h.image (C z) ⟨z,hz,rfl⟩
  obtain ⟨l,hl,hle⟩ := exists_between (lt_min hb hd)
  refine ⟨l,hl,fun a ha => ?_⟩
  obtain ⟨w,hw,rfl⟩ := hd' (show a ∈ Metric.ball (C z) d by
    rw [Metric.mem_ball,ha]; exact hle.trans_le (min_le_right _ _))
  rw [h.iso _ hw _ hz] at ha
  exact ⟨w,⟨hb' (by rw [Metric.mem_ball,ha];exact hle.trans_le (min_le_left _ _)),hw⟩,rfl⟩

theorem gap {T : N → N} {x y : N} (hx : x ∈ U) (hy : y ∈ U)
    (hX : T x ∈ U) (hY : T y ∈ U) :
    Gap T x y = ‖(C (T x) - C x) - (C (T y) - C y)‖^2 := by
  have hw := quad_eq (C (T x)) (C (T y)) (C x) (C y) 1
  rw [one_smul,show C (T x) - C (T y) - (C x - C y) =
    C (T x) - C x - (C (T y) - C y) by abel] at hw
  rw [← hw]
  unfold Gap quad
  rw [h.iso _ hX _ hY,h.iso _ hx _ hy,h.iso _ hX _ hy,h.iso _ hY _ hx,
      h.iso _ hX _ hx,h.iso _ hY _ hy]

theorem transport {T : N → N} (hi : Isometry T) {s : Set N} (hu : s ⊆ U)
    (ht : MapsTo T s U) {r : ℝ} (hr : witnesses T s r) {z : N} (hz : z ∈ s)
    {v : Set N} (hv : v ⊆ s) {l : ℝ} (hl : 0 < l)
    (hball : ∀ a, dist a (C z) = l → ∃ w ∈ v ∩ U, C w = a) :
    ∃ w ∈ v, dist w z = l ∧ Gap T w z = r * l^2 := by
  obtain ⟨x,hx,y,hy,hne,he⟩ := hr
  let t := l / dist x y
  have hp := dist_pos.mpr hne
  have hp' : 0 < t := div_pos hl hp
  let a := t • (C x - C y) + C z
  have ha : dist a (C z) = l := by
    rw [dist_eq_norm,show a - C z = t • (C x - C y) from add_sub_cancel_right _ _,
      norm_smul,Real.norm_eq_abs,abs_of_pos hp',← dist_eq_norm,h.iso _ (hu hx) _ (hu hy)]
    exact div_mul_cancel₀ _ hp.ne'
  obtain ⟨w,⟨hw,hwu⟩,hw'⟩ := hball a ha
  have hd : dist w z = l := by rwa [← h.iso _ hwu _ (hu hz),hw']
  have hww := hv hw
  have heq : C w - C z = t • (C x - C y) := by rw [hw']; exact add_sub_cancel_right _ _
  have heq' : C (T w) - C (T z) = t • (C (T x) - C (T y)) := by
    rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,← quad_eq]
    have hq := quad_eq (C w) (C z) (C x) (C y) t
    rw [heq,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hq
    have hs (p : N) (h₁ : p ∈ s) (q : N) (h₂ : q ∈ s) :
        dist (C (T p)) (C (T q)) = dist (C p) (C q) := by
      rw [h.iso _ (ht h₁) _ (ht h₂),hi.dist_eq,h.iso _ (hu h₁) _ (hu h₂)]
    unfold quad
    rw [hs _ hww _ hz, hs _ hx _ hy, hs _ hww _ hy, hs _ hz _ hx,
      hs _ hww _ hx,hs _ hz _ hy]
    exact hq
  refine ⟨w,hw,hd,?_⟩
  have hu' : C (T w) - C w - (C (T z) - C z) =
      t • (C (T x) - C x - (C (T y) - C y)) := by
    rw [show C (T w) - C w - (C (T z) - C z) =
      C (T w) - C (T z) - (C w - C z) by abel,heq,heq',← smul_sub]
    congr 1
    abel
  rw [h.gap hwu (hu hz) (ht hww) (ht hz),hu',norm_smul,Real.norm_eq_abs,mul_pow,
      sq_abs,← h.gap (hu hx) (hu hy) (ht hx) (ht hy),he]
  unfold t
  field_simp
end Patch
end

section
variable {N E : Type*} [MetricSpace N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Patch.ratios {U : Set N} {C : N → E} (h : Patch U C) {s : Set N}
    (ho : IsOpen s) (hu : s ⊆ U) {T : N → N} (hi : Isometry T)
    (ht : MapsTo T s U) {z : N} (hz : z ∈ s) {r : ℝ} :
    r ∈ ratios T z ↔ witnesses T s r := by
  refine ⟨fun a => a _ (ho.mem_nhds hz),fun hr t htz => ?_⟩
  obtain ⟨l,hl,hball⟩ := h.around (hu hz) (inter_mem htz (ho.mem_nhds hz))
  obtain ⟨w,⟨hw,_⟩,hd,he⟩ := h.transport hi hu ht hr hz inter_subset_right hl hball
  exact ⟨w,hw,z,mem_of_mem_nhds htz,dist_pos.mp (hd.symm ▸ hl),by rwa [hd]⟩

def same (T : N → N) (x y : N) : Prop :=
  ratios T x = ratios T y ∧
    ((∀ r ∈ ratios T x, r = 0) → dist (T x) x = dist (T y) y)

theorem same.self (T : N → N) (x : N) : same T x x := ⟨rfl,fun _ => rfl⟩
theorem same.trans {T : N → N} {x y z : N} (h : same T x y) (k : same T y z) :
    same T x z := ⟨h.1.trans k.1,fun a => (h.2 a).trans (k.2 (h.1 ▸ a))⟩
theorem same.symm {T : N → N} {x y : N} (h : same T x y) : same T y x :=
  ⟨h.1.symm,fun a => (h.2 (h.1.symm ▸ a)).symm⟩

theorem Patch.same {U : Set N} {C : N → E} (h : Patch U C) {s : Set N}
    (ho : IsOpen s) (hu : s ⊆ U) {T : N → N} (hi : Isometry T)
    (ht : MapsTo T s U) {x y : N} (hx : x ∈ s) (hy : y ∈ s) : same T x y := by
  refine ⟨Set.ext fun r => (h.ratios ho hu hi ht hx).trans (h.ratios ho hu hi ht hy).symm,?_⟩
  intro hz
  by_cases hxy : x = y
  · rw [hxy]
  have hn := (pow_ne_zero 2 (dist_ne_zero.mpr hxy))
  have he := hz (Gap T x y / dist x y ^ 2) ((h.ratios ho hu hi ht hx).mpr
    ⟨x,hx,y,hy,hxy,(div_mul_cancel₀ _ hn).symm⟩)
  rw [div_eq_zero_iff] at he
  have he' := he.resolve_right hn
  rw [h.gap (hu hx) (hu hy) (ht hx) (ht hy),sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at he'
  rw [← h.iso _ (ht hx) _ (hu hx),← h.iso _ (ht hy) _ (hu hy),dist_eq_norm,dist_eq_norm,he']

variable (T : ℕ → N → N)
def Eucl (N E : Type*) [MetricSpace N] [NormedAddCommGroup E] : Prop :=
  ∀ x : N, ∃ (U : Set N) (C : N → E), x ∈ U ∧ Patch U C

omit [InnerProductSpace ℝ E] in
theorem chart_near (he : Eucl N E) (hi : ∀ n, Isometry (T n))
    (ht : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 x)) (x : N) :
    ∃ (U : Set N) (C : N → E) (s : Set N), Patch U C ∧ x ∈ s ∧ IsOpen s ∧
      s ⊆ U ∧ ∀ᶠ n in atTop, MapsTo (T n) s U := by
  obtain ⟨U,C,hx,h⟩ := he x
  obtain ⟨d,hd,hd'⟩ := Metric.isOpen_iff.mp h.openU _ hx
  have hp := half_pos hd
  refine ⟨U,C,Metric.ball x (d/2),h,Metric.mem_ball_self hp,Metric.isOpen_ball,
    (Metric.ball_subset_ball (half_le_self hd.le)).trans hd',?_⟩
  filter_upwards [(ht x).eventually (Metric.ball_mem_nhds _ hp)] with n hn
  intro y hy
  apply hd'
  rw [Metric.mem_ball]
  exact (dist_triangle _ (T n x) _).trans_lt (by
    rw [(hi n).dist_eq]
    exact add_halves d ▸ add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball.mp hn))

theorem same_late [PreconnectedSpace N] (he : Eucl N E) (hi : ∀ n, Isometry (T n))
    (ht : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 x)) (x y : N) :
    ∀ᶠ n in atTop, same (T n) x y := by
  let S := {z | ∀ᶠ n in atTop, same (T n) x z}
  have H (z : N) : ∀ᶠ w in 𝓝 z, (w ∈ S ↔ z ∈ S) := by
    obtain ⟨U,C,s,h,hz,ho,hu,hm⟩ := chart_near T he hi ht z
    filter_upwards [ho.mem_nhds hz] with w hw
    constructor
    · intro ha
      filter_upwards [ha,hm] with n hn ht'
      exact hn.trans (h.same ho hu (hi n) ht' hw hz)
    intro ha
    filter_upwards [ha,hm] with n hn ht'
    exact hn.trans (h.same ho hu (hi n) ht' hz hw)
  have hc : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun z hz => ?_),
      isOpen_iff_mem_nhds.mpr fun z hz => ?_⟩
    · filter_upwards [H z] with w hw using mt hw.mp hz
    filter_upwards [H z] with w hw using hw.mpr hz
  change y ∈ S
  rw [hc.eq_univ ⟨x,Eventually.of_forall fun _ => same.self _ _⟩]
  trivial
end

section
variable {N E : Type*} [MetricSpace N] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : ℕ → N → N)

theorem displacement (hi : ∀ n, Isometry (T n)) (ht : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 x))
    {K : Set N} (hc : IsCompact K) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ K, dist (T n x) x < ε := by
  refine hc.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ x ∈ s, dist (T n x) x < ε)
    (by simp) ?_ ?_ ?_
  · intro s t h a
    filter_upwards [a] with n hn x hx using hn x (h hx)
  · intro s t a b
    filter_upwards [a,b] with n ha hb x hx using hx.elim (ha x) (hb x)
  intro x _
  have he : 0 < ε/3 := by positivity
  refine ⟨Metric.ball x (ε/3),mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ he),?_⟩
  filter_upwards [(ht x).eventually (Metric.ball_mem_nhds _ he)] with n hn y hy
  have hh := dist_triangle (T n y) (T n x) y
  rw [(hi n).dist_eq] at hh
  have ha := dist_triangle (T n x) x y
  rw [dist_comm x y] at ha
  linarith [Metric.mem_ball.mp hn,Metric.mem_ball.mp hy]

theorem vanishing [LocallyCompactSpace N] (he : Eucl N E) (hi : ∀ n, Isometry (T n))
    (ht : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 x)) {x : N} {r : ℝ}
    (hr : ∀ᶠ n in atTop, r ∈ ratios (T n) x) : r = 0 := by
  obtain ⟨U,C,s,h,hx,ho,hu,hm⟩ := chart_near T he hi ht x
  obtain ⟨K,hc,hK⟩ := exists_compact_mem_nhds x
  obtain ⟨l,hl,hb⟩ := h.around (hu hx) (inter_mem hK (ho.mem_nhds hx))
  have hh (ε : ℝ) (hp : 0 < ε) : 0 ≤ r * l^2 ∧ r * l^2 < ε := by
    have hp' := half_pos (Real.sqrt_pos.mpr hp)
    obtain ⟨n,hn,h₁,h₂⟩ := (hr.and (hm.and (displacement T hi ht hc hp'))).exists
    obtain ⟨a,⟨ha,ha'⟩,_,heq⟩ := h.transport (hi n) hu h₁ (hn s (ho.mem_nhds hx))
      hx inter_subset_right hl hb
    rw [← heq,h.gap (hu ha') (hu hx) (h₁ ha') (h₁ hx)]
    refine ⟨sq_nonneg _,?_⟩
    have hu' := norm_sub_le (C (T n a) - C a) (C (T n x) - C x)
    rw [← dist_eq_norm (C (T n a)) (C a),← dist_eq_norm (C (T n x)) (C x),h.iso _ (h₁ ha') _ (hu ha'),h.iso _ (h₁ hx) _ (hu hx)] at hu'
    have hv := hu'.trans_lt (add_lt_add (h₂ a ha) (h₂ x (mem_of_mem_nhds hK)))
    rw [add_halves] at hv
    exact (pow_lt_pow_left₀ hv (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)).trans_eq (Real.sq_sqrt hp.le)
  have hn := (hh 1 zero_lt_one).1
  by_contra hne
  have hp := hn.lt_of_ne (mul_ne_zero hne (pow_ne_zero 2 hl.ne')).symm
  exact lt_irrefl _ (hh _ hp).2

variable (D : N → N) {r : ℝ}
theorem carry (hr : 1 < r) (hd : ∀ x y, dist (D x) (D y) = r * dist x y)
    (hc : Continuous D) (hcj : ∀ n x, T (n+1) (D x) = D (T n x))
    (n : ℕ) (x : N) : ratios (T n) x ⊆ ratios (T (n+1)) (D x) := by
  intro a ha s hs
  obtain ⟨u,hu,v,hv,hn,h⟩ := ha _ (hc.continuousAt.preimage_mem_nhds hs)
  have hp := zero_lt_one.trans hr
  refine ⟨D u,hu,D v,hv,dist_pos.mp (by rw [hd]; exact mul_pos hp (dist_pos.mpr hn)),?_⟩
  unfold Gap quad at *
  simp only [hcj,hd]
  linear_combination r^2*h

theorem not_eucl [PreconnectedSpace N] [LocallyCompactSpace N]
    (he : Eucl N E) (hi : ∀ n, Isometry (T n))
    (ht : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 x))
    (hr : 1 < r) (hd : ∀ x y, dist (D x) (D y) = r * dist x y)
    (hc : Continuous D) (hcj : ∀ n x, T (n+1) (D x) = D (T n x))
    (x : N) (hne : ∀ n, T n x ≠ x) : False := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (same_late T he hi ht x (D x))
  have hz (n : ℕ) (hn : k ≤ n) : ∀ a ∈ ratios (T n) x, a = 0 := by
    intro a ha
    apply vanishing T he hi ht (x := x)
    filter_upwards [eventually_ge_atTop n] with m hm
    induction m,hm using Nat.le_induction with
    | base => exact ha
    | succ m hm ih =>
      rw [(hk (m+1) (by omega)).1]
      exact carry T D hr hd hc hcj m x ih
  have hp := dist_pos.mpr (hne k)
  have hlim : Tendsto (fun n => dist (T n x) x) atTop (𝓝 0) := by
    simpa using (ht x).dist (tendsto_const_nhds (x := x))
  obtain ⟨n,hn,hs⟩ := ((eventually_ge_atTop k).and (hlim.eventually (gt_mem_nhds hp))).exists
  apply not_le.mpr hs
  clear hs
  induction n,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [(hk (n+1) (by omega)).2 (hz _ (by omega)),hcj,hd]
    exact ih.trans (le_mul_of_one_le_left dist_nonneg hr.le)
end

/-!
Use a compact coordinate box to control distances on a height slab.
The sequence descending by inverse dilations is Cauchy and escapes.
If an isometry could take the base point arbitrarily high, we could
compress the escaping sequence into a compact neighborhood of the box.
This bounds isometry orbits and rules out translations along a line.
-/

namespace Space
variable {N : Type*} [MetricSpace N] (S : Space N)
theorem mem (x : N) : S.c x ∈ dom := S.ran ▸ mem_range_self _
theorem inj : Function.Injective S.c := S.emb.injective
theorem onto {v : V} (hv : v ∈ dom) : ∃ x : N, S.c x = v := by change v ∈ range S.c; rwa [S.ran]

def atV (v : V) (h : v ∈ dom) : N := (S.onto h).choose
@[simp] theorem atV_eq (v : V) (h : v ∈ dom) : S.c (S.atV v h) = v := (S.onto h).choose_spec

def tr (p : Par) (x : N) := S.atV _ (slide_mem p (S.mem x))
def dil (k : ℤ) (x : N) := S.atV _ (mem_pow k (S.mem x))
@[simp] theorem tr_eq (p : Par) (x : N) : S.c (S.tr p x) = slide p (S.c x) := S.atV_eq _ _
@[simp] theorem dil_eq (k : ℤ) (x : N) : S.c (S.dil k x) = (delta^k) (S.c x) := S.atV_eq _ _

@[simp] theorem tr_zero (x : N) : S.tr 0 x = x := S.inj (by simp)
@[simp] theorem dil_zero (x : N) : S.dil 0 x = x := S.inj (by simp)
theorem tr_add (p q : Par) (x : N) : S.tr (p+q) x = S.tr p (S.tr q x) :=
  S.inj (by simp only [tr_eq,slide_add])
theorem dil_add (j k : ℤ) (x : N) : S.dil (j+k) x = S.dil j (S.dil k x) :=
  S.inj (by simp only [dil_eq,pow_comp])
theorem conj_tr (k : ℤ) (p : Par) (x : N) :
    S.dil k (S.tr p x) = S.tr ((autom^k) p) (S.dil k x) := by
  apply S.inj
  simp only [dil_eq,tr_eq]
  exact pow_slide _ _ (S.mem _)

theorem tr_cont : Continuous (fun z : Par × N => S.tr z.1 z.2) := by
  apply S.emb.isInducing.continuous_iff.mpr
  simp only [Function.comp_def,tr_eq]
  exact slide_cont.comp (continuous_fst.prodMk (S.emb.continuous.comp continuous_snd))

theorem tr_dist (p : Par) (x y : N) : dist (S.tr p x) (S.tr p y) = dist x y := by
  have h (a : Par) (z w : N) : dist (S.tr a z) (S.tr a w) ≤ dist z w := by
    simpa only [one_mul] using S.bound (S.tr a) (slide a) 1 zero_lt_one (S.tr_eq _)
      (fun _ _ => (cd_slide _).contDiffAt) (fun _ hu v => by
        rw [metric_slide hu,one_pow,one_mul]) z w
  refine le_antisymm (h _ _ _) ?_
  simpa only [← tr_add,neg_add_cancel,tr_zero] using h (-p) (S.tr p x) (S.tr p y)

theorem dil_dist (k : ℤ) (x y : N) :
    dist (S.dil k x) (S.dil k y) = scale^k * dist x y := by
  have h (j : ℤ) (z w : N) : dist (S.dil j z) (S.dil j w) ≤ scale^j * dist z w :=
    S.bound (S.dil j) (⇑(delta^j)) _ (zpow_pos scale_pos _) (S.dil_eq _)
      (fun _ hu => (power_data _ hu).2) (fun _ hu v => metric_pow _ hu v) z w
  refine le_antisymm (h _ _ _) ?_
  have t := h (-k) (S.dil k x) (S.dil k y)
  rw [← dil_add,← dil_add,neg_add_cancel,dil_zero,dil_zero,zpow_neg] at t
  exact (le_inv_mul_iff₀ (zpow_pos scale_pos k)).mp t

theorem dil_cont (k : ℤ) : Continuous (S.dil k) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply S.emb.tendsto_nhds_iff.mpr
  simp only [Function.comp_def,dil_eq]
  exact (power_data k (S.mem x)).2.continuousAt.tendsto.comp (S.emb.continuous.tendsto x)

def height (x : N) := (S.c x).1
def axis (x : N) := (S.c x).2.1
def logs (x : N) : Radii := fun i => Real.log (sq ((S.c x).2.2 i))/2
theorem height_cont : Continuous S.height := S.emb.continuous.fst
theorem axis_cont : Continuous S.axis := S.emb.continuous.snd.fst
theorem logs_cont : Continuous S.logs := by
  apply continuous_pi
  intro i
  have h : Continuous (fun x => sq ((S.c x).2.2 i)) :=
    (show Continuous sq from continuous_iff_continuousAt.mpr (fun _ =>
      (cd_sq contDiffAt_id).continuousAt)).comp ((continuous_apply i).comp S.emb.continuous.snd.snd)
  exact (h.log (fun x => (sq_pos (S.mem x i)).ne')).div_const _

@[simp] theorem height_tr (p : Par) (x : N) : S.height (S.tr p x) = S.height x := by
  simp [height,slide]
@[simp] theorem axis_tr (p : Par) (x : N) : S.axis (S.tr p x) = S.axis x + p.1 := by
  simp [axis,slide]
@[simp] theorem logs_tr (p : Par) (x : N) (i : I) :
    S.logs (S.tr p x) i = S.logs x i + p.2.2 i := by
  rw [logs,tr_eq,sq_slide,Real.log_mul (Real.exp_pos _).ne' (sq_pos (S.mem x i)).ne',
    Real.log_exp,logs]
  ring

@[simp] theorem height_dil (k : ℤ) (x : N) : S.height (S.dil k x) = S.height x + k := by
  simp only [height,dil_eq,pow_ht _ (S.mem _)]
@[simp] theorem axis_dil (k : ℤ) (x : N) : S.axis (S.dil k x) = S.axis x / scale^k := by
  simp only [axis,dil_eq,pow_y _ (S.mem _)]
@[simp] theorem logs_dil (k : ℤ) (x : N) (i : I) :
    S.logs (S.dil k x) i = S.logs x ((rho^k) i) := by
  simp only [logs,dil_eq,pow_sq _ (S.mem _)]
end Space

def ann (R : ℝ) : Set H := sq ⁻¹' Icc (Real.exp (-(2*R))) (Real.exp (2*R))
theorem compact_ann (R : ℝ) : IsCompact (ann R) := by
  have h : Continuous sq := continuous_iff_continuousAt.mpr fun _ =>
    (cd_sq contDiffAt_id).continuousAt
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_Icc.preimage h,?_⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (Real.exp (2*R)),fun p hp => ?_⟩
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  have hu : sq p ≤ Real.exp (2*R) := hp.2
  unfold sq at hu
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [Complex.sq_norm]
    linarith [Complex.normSq_nonneg p.2]
  apply Real.le_sqrt_of_sq_le
  rw [Complex.sq_norm]
  linarith [Complex.normSq_nonneg p.1]

namespace Space
variable {N : Type*} [MetricSpace N] (S : Space N)

def box (R : ℝ) : Set N :=
  {x | |S.height x| ≤ R ∧ |S.axis x| ≤ R ∧ ∀ i, |S.logs x i| ≤ R}

theorem box_compact (R : ℝ) : IsCompact (S.box R) := by
  apply S.emb.isEmbedding.isCompact_iff.mpr
  have hr : S.c '' S.box R = Icc (-R) R ×ˢ (Icc (-R) R ×ˢ {p : B | ∀ i, p i ∈ ann R}) := by
    ext v
    constructor
    · rintro ⟨x,⟨h₁,h₂,h₃⟩,rfl⟩
      refine ⟨abs_le.mp h₁,abs_le.mp h₂,fun i => ?_⟩
      have hp := sq_pos (S.mem x i)
      obtain ⟨h₄,h₅⟩ := abs_le.mp (h₃ i)
      unfold logs at h₄ h₅
      exact ⟨(Real.le_log_iff_exp_le hp).mp (by linarith),(Real.log_le_iff_le_exp hp).mp (by linarith)⟩
    rintro ⟨h₁,h₂,h₃⟩
    have hv (i : I) : 0 < sq (v.2.2 i) := (Real.exp_pos _).trans_le (h₃ i).1
    obtain ⟨x,rfl⟩ := S.onto (v := v) (fun i => ne_of_sq (hv i))
    refine ⟨x,?_,rfl⟩
    simp only [box,mem_ofPred_eq,height,axis,logs]
    refine ⟨abs_le.mpr h₁,abs_le.mpr h₂,fun i => abs_le.mpr ?_⟩
    have ht := (Real.le_log_iff_exp_le (hv i)).mpr (h₃ i).1
    have hu := (Real.log_le_iff_le_exp (hv i)).mpr (h₃ i).2
    constructor <;> linarith
  rw [hr]
  exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_pi_infinite (fun i => compact_ann R)))

theorem compact_bound {K : Set N} (h : IsCompact K) :
    ∃ R : ℝ, 0 ≤ R ∧ K ⊆ S.box R := by
  obtain ⟨a,ha⟩ := h.exists_bound_of_continuousOn S.height_cont.continuousOn
  obtain ⟨b,hb⟩ := h.exists_bound_of_continuousOn S.axis_cont.continuousOn
  obtain ⟨c,hc⟩ := h.exists_bound_of_continuousOn S.logs_cont.continuousOn
  refine ⟨max 0 (max a (max b c)),le_max_left _ _,fun x hx => ?_⟩
  specialize ha x hx
  specialize hb x hx
  specialize hc x hx
  rw [Real.norm_eq_abs] at ha hb
  refine ⟨ha.trans ?_,hb.trans ?_, fun i => ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (S.logs x) i).trans (hc.trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

def root := S.atV origin origin_mem
@[simp] theorem height_root : S.height S.root = 0 := by simp [height,root,origin]
@[simp] theorem axis_root : S.axis S.root = 0 := by simp [axis,root,origin]
@[simp] theorem logs_root (i : I) : S.logs S.root i = 0 := by simp [logs,root,origin,sq]
end Space

namespace Space
variable {N : Type*} [MetricSpace N] (S : Space N)

def cost := dist (S.dil 1 S.root) S.root / (scale - 1)
theorem cost_nn : 0 ≤ S.cost := div_nonneg dist_nonneg (sub_nonneg.mpr scale_gt.le)

theorem descend (n : ℕ) : dist (S.dil (-(n:ℤ)) S.root) S.root ≤ S.cost := by
  induction n with
  | zero => simpa using S.cost_nn
  | succ n ih =>
    apply le_of_mul_le_mul_left _ scale_pos
    rw [← zpow_one scale,← dil_dist,← dil_add]
    rw [show (1:ℤ) + -((n.succ:ℕ):ℤ) = -(n:ℤ) by omega,zpow_one]
    have h : S.cost * (scale - 1) = dist (S.dil 1 S.root) S.root :=
      div_mul_cancel₀ _ (sub_pos.mpr scale_gt).ne'
    linarith [dist_triangle (S.dil (-(n:ℤ)) S.root) S.root (S.dil 1 S.root),
      dist_comm S.root (S.dil 1 S.root)]

theorem box_bound (R : ℝ) : ∃ M, 0 ≤ M ∧ ∀ x ∈ S.box R, dist x S.root ≤ M := by
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall S.root).mp (S.box_compact R).isBounded
  exact ⟨max 0 M,le_max_left _ _,fun _ hx =>
    (Metric.mem_closedBall.mp (hM hx)).trans (le_max_right _ _)⟩

theorem orbit_bound (p : Par) : dist (S.tr p S.root) S.root ≤ 2 * S.cost + 1 := by
  let R := max |p.1| ‖p.2.2‖
  obtain ⟨M,hM,hm⟩ := S.box_bound R
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt scale_gt).eventually
    (eventually_ge_atTop M)).exists
  change M ≤ scale^n at hn
  let q := (autom^(n:ℤ)) p
  obtain ⟨ha,hb⟩ := pow_autom (n:ℤ) p
  have hq : S.tr q S.root ∈ S.box R := by
    refine ⟨?_,?_,?_⟩
    · rw [height_tr,height_root,abs_zero]
      exact (abs_nonneg p.1).trans (le_max_left _ _)
    · rw [axis_tr,axis_root,zero_add,show q.1 = _ from ha,zpow_natCast,abs_div,
        abs_of_pos (pow_pos scale_pos n)]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ scale_gt.le)).trans (le_max_left _ _)
    intro i
    rw [logs_tr,logs_root,zero_add,show q.2.2 = _ from hb,Function.comp_apply,← Real.norm_eq_abs]
    exact (norm_le_pi_norm p.2.2 _).trans (le_max_right _ _)
  let b := S.dil (-(n:ℤ)) S.root
  have h₁ : dist (S.tr p b) b ≤ 1 := by
    apply le_of_mul_le_mul_left _ (zpow_pos scale_pos (n:ℤ))
    rw [← dil_dist,conj_tr,show S.dil (n:ℤ) b = S.root by
      unfold b; rw [← dil_add,add_neg_cancel,dil_zero],mul_one,zpow_natCast]
    exact (hm _ hq).trans hn
  have h₂ := dist_triangle (S.tr p S.root) (S.tr p b) S.root
  rw [tr_dist,dist_comm] at h₂
  linarith [dist_triangle (S.tr p b) b S.root,show dist b S.root ≤ S.cost from S.descend n,
    dist_comm S.root (S.tr p S.root),dist_comm S.root b]

theorem center (x : N) (h : S.height x ∈ Icc 0 1) :
    ∃ p, S.tr p x ∈ S.box 1 := by
  refine ⟨(-S.axis x,0,-S.logs x),?_,?_,?_⟩
  · rw [height_tr,abs_of_nonneg h.1]
    exact h.2
  · simp
  intro i
  simp

theorem shell_bound :
    ∃ R, 0 < R ∧ ∀ x, S.height x ∈ Icc 0 1 → dist x S.root ≤ R := by
  obtain ⟨M,hM,hm⟩ := S.box_bound 1
  refine ⟨M + (2*S.cost+1),by linarith [S.cost_nn],fun x hx => ?_⟩
  obtain ⟨p,hp⟩ := S.center x hx
  rw [← S.tr_dist p]
  exact (dist_triangle _ S.root _).trans (add_le_add (hm _ hp) (by
    rw [dist_comm];exact S.orbit_bound p))
end Space

namespace Space
variable {N : Type*} [MetricSpace N] (S : Space N)

theorem vanish : Tendsto (fun n : ℕ => scale ^ (-(n:ℤ))) atTop (𝓝 0) := by
  simpa only [zpow_neg,zpow_natCast,inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr scale_pos).le
      (inv_lt_one_of_one_lt₀ scale_gt))

theorem end_nolimit (u : ℕ → N) (hu : ∀ n, S.height (u n) = -(n:ℝ))
    (x : N) (h : Tendsto u atTop (𝓝 x)) : False := by
  obtain ⟨n,ha,hb⟩ := (((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (-S.height x + 1))).and
      (((S.height_cont.tendsto _).comp h).eventually (lt_mem_nhds
        (show S.height x - 1 < S.height x by linarith)))).exists
  change S.height x - 1 < S.height (u n) at hb
  rw [hu] at hb
  linarith

include S in
theorem incomplete : ¬ CompleteSpace N := by
  intro h
  let u (n : ℕ) := S.dil (-(n:ℤ)) S.root
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    have ht : Tendsto (fun n : ℕ => scale ^ (-(n:ℤ)) * S.cost) atTop (𝓝 0) := by
      simpa using vanish.mul_const S.cost
    obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds he)).exists
    refine ⟨k,fun n hn => ?_⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    unfold u
    rw [Nat.cast_add,neg_add, dil_add, dil_dist]
    exact (mul_le_mul_of_nonneg_left (S.descend m) (zpow_pos scale_pos _).le).trans_lt hk
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  exact S.end_nolimit u (by intro n; simp [u]) x hx

theorem bounded_height {R : ℝ} (_hr : 0 < R) (hR : ∀ x, S.height x ∈ Icc 0 1 → dist x S.root ≤ R)
    (x : N) (hx : S.height x ≤ 0) : dist x S.root ≤ S.cost + R := by
  let n := ⌈-S.height x⌉₊
  have hn : S.height (S.dil (n:ℤ) x) ∈ Icc 0 1 := by
    rw [height_dil, Int.cast_natCast]
    have hl : -S.height x ≤ n := Nat.le_ceil _
    have hh : (n:ℝ) < -S.height x + 1 := Nat.ceil_lt_add_one (by linarith)
    constructor <;> linarith
  have hu := hR _ hn
  have ht := S.dil_dist (-(n:ℤ)) (S.dil n x) S.root
  rw [← dil_add,neg_add_cancel,dil_zero] at ht
  have hw : scale^(-(n:ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ scale_gt.le (by simp)
  have := mul_le_of_le_one_left (dist_nonneg (x := S.dil n x) (y := S.root)) hw
  linarith [S.descend n,dist_triangle x (S.dil (-(n:ℤ)) S.root) S.root]
end Space

namespace Space
variable {N : Type*} [MetricSpace N] (S : Space N)

theorem iso_ht_bound :
    ∃ k : ℕ, ∀ (f g : N → N), Isometry f → Continuous g → Function.LeftInverse g f →
      S.height (f S.root) ≤ k := by
  let : LocallyCompactSpace N := S.emb.locallyCompactSpace
  obtain ⟨δ,hδ,hK⟩ := (S.box_compact 1).exists_isCompact_cthickening
  have ht : Tendsto (fun n : ℕ => scale ^ (-(n:ℤ)) * S.cost) atTop (𝓝 0) := by
    simpa using vanish.mul_const S.cost
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine ⟨k,fun f g hf hg he => ?_⟩
  by_contra! ha
  let a := S.height (f S.root)
  let j : ℤ := ⌊a⌋
  have hj : (k:ℤ) ≤ j := Int.le_floor.mpr (by simpa using ha.le)
  have hsh : S.height (S.dil (-j) (f S.root)) ∈ Icc 0 1 := by
    rw [height_dil,Int.cast_neg]
    change a + -(⌊a⌋:ℝ) ∈ Icc (0:ℝ) 1
    constructor <;> linarith [Int.floor_le a,Int.lt_floor_add_one a]
  obtain ⟨p,hp⟩ := S.center _ hsh
  let q := fun z => S.height (g (S.dil j (S.tr (-p) z)))
  have hq : Continuous q := S.height_cont.comp (hg.comp ((S.dil_cont j).comp
    (S.tr_cont.comp (continuous_const.prodMk continuous_id))))
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hq.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt M
  let w := S.dil (-(n:ℤ)) S.root
  have hw : S.tr p (S.dil (-j) (f w)) ∈ Metric.cthickening δ (S.box 1) := by
    refine Metric.mem_cthickening_of_dist_le _ _ _ _ hp ?_
    rw [tr_dist,dil_dist,hf.dist_eq]
    exact (mul_le_mul (zpow_le_zpow_right₀ scale_gt.le (neg_le_neg hj))
      (S.descend n) dist_nonneg (zpow_pos scale_pos _).le).trans (le_of_lt hk)
  specialize hM _ hw
  unfold q at hM
  rw [← tr_add,neg_add_cancel,tr_zero,← dil_add,add_neg_cancel,dil_zero,he w] at hM
  simp [w] at hM
  linarith

theorem iso_bound :
    ∃ C : ℝ, ∀ (f g : N → N), Isometry f → Continuous g → Function.LeftInverse g f →
      dist (f S.root) S.root ≤ C := by
  obtain ⟨k,hk⟩ := S.iso_ht_bound
  obtain ⟨R,hr,hR⟩ := S.shell_bound
  refine ⟨(scale^(k:ℤ)) * (S.cost + R + S.cost),fun f g hf hg he => ?_⟩
  have ht : S.height (S.dil (-(k:ℤ)) (f S.root)) ≤ 0 := by
    rw [height_dil,Int.cast_neg,Int.cast_natCast]
    linarith [hk f g hf hg he]
  have hh := dist_triangle (S.dil (-(k:ℤ)) (f S.root)) S.root (S.dil (-(k:ℤ)) S.root)
  rw [dil_dist,dist_comm S.root,zpow_neg] at hh
  apply (inv_mul_le_iff₀ (zpow_pos scale_pos _)).mp
  exact hh.trans (add_le_add (S.bounded_height hr hR _ ht) (S.descend k))

include S in
theorem no_line {Y : Type*} [MetricSpace Y] (e : N ≃ ℝ × Y)
    (he : ∀ x y, dist x y ^ 2 =
      dist (e x).1 (e y).1 ^ 2 + dist (e x).2 (e y).2 ^ 2) : False := by
  obtain ⟨C,hC⟩ := S.iso_bound
  let f (a : ℝ) (x : N) := e.symm ((e x).1+a,(e x).2)
  have hi (a : ℝ) : Isometry (f a) := by
    refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    rw [he,he x y]
    simp [f]
  have hh := hC (f (C+1)) (f (-(C+1))) (hi _) (hi _).continuous (by intro x; simp only [f,Equiv.apply_symm_apply,add_neg_cancel_right,Prod.mk.eta,Equiv.symm_apply_apply])
  have hx : dist (f (C+1) S.root) S.root = |C+1| := by
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    rw [he]
    simp [f]
  linarith [le_abs_self (C+1)]
end Space

namespace Space
variable {N : Type*} [MetricSpace N] (S : Space N)
include S in
theorem nonflat [PreconnectedSpace N] (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ¬ Eucl N E := by
  intro he
  let : LocallyCompactSpace N := S.emb.locallyCompactSpace
  let p (n : ℕ) : Par := (scale ^ (-(n:ℤ)),0,0)
  refine not_eucl (fun n => S.tr (p n)) (S.dil 1) he
    (fun n => Isometry.of_dist_eq (S.tr_dist _)) ?_ scale_gt ?_ (S.dil_cont _) ?_ S.root ?_
  · intro x
    have ht : Tendsto p atTop (𝓝 (0:Par)) :=
      vanish.prodMk_nhds (tendsto_const_nhds (x := (0 : Tor × Radii)))
    simpa [Function.comp_def] using (S.tr_cont.tendsto (0,x)).comp (ht.prodMk_nhds (tendsto_const_nhds (x := x)))
  · intro x y; rw [dil_dist,zpow_one]
  · intro n x
    rw [conj_tr,zpow_one]
    have h : p (n+1) = autom (p n) := by
      ext <;> simp [p,autom,zpow_add₀ scale_ne,div_eq_mul_inv,mul_comm]
    rw [h]
  intro n hn
  have h := congrArg S.axis hn
  simp [p,scale_ne] at h
end Space

/-!
An irrational twist with a dense projected lattice, and the covering
space obstruction to simple connectivity of the parameter group.
-/

open TopologicalSpace
theorem hit (a : ℝ) (ha : Irrational a) (x ε : ℝ) (he : 0 < ε) :
    ∃ m n : ℤ, |(m:ℝ) - a * n - x| < ε := by
  have h : Dense (AddSubgroup.closure ({a,1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa)
  obtain ⟨z,hz,hd⟩ := h.exists_dist_lt x he
  obtain ⟨k,l,rfl⟩ := AddSubgroup.mem_closure_pair.mp hz
  refine ⟨l,-k,?_⟩
  rw [dist_comm, Real.dist_eq] at hd
  simp only [zsmul_eq_mul, mul_one] at hd
  rw [Int.cast_neg, mul_neg, sub_neg_eq_add, mul_comm a, add_comm]
  exact hd

theorem far_hit (a : ℝ) (ha : Irrational a) (x ε B : ℝ) (he : 0 < ε) :
    ∃ m n : ℤ, |(m:ℝ) - a * n - x| < ε ∧ B < |(n:ℝ)| := by
  obtain ⟨m,n,hm⟩ := hit a ha x (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := exists_int_gt (|B| + |(n:ℝ)| + 1)
  have kp : 0 < (K:ℝ) := by linarith [abs_nonneg B, abs_nonneg (n:ℝ)]
  let δ := min 1 (ε/(2*K))
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨u,v,hu⟩ := hit a ha (δ/2) (δ/2) (by positivity)
  rw [abs_lt] at hu
  have hh : 0 < (u:ℝ) - a*v ∧ (u:ℝ) - a*v < δ := by constructor <;> linarith
  have hv : v ≠ 0 := by
    intro h
    simp [h] at hh
    have h1 : (u:ℝ) < 1 := lt_of_lt_of_le hh.2 (min_le_left _ _)
    have h0 : 0 < (u:ℝ) := by exact_mod_cast hh.1
    have : u < 1 := by exact_mod_cast h1
    have : 0 < u := by exact_mod_cast h0
    omega
  have vg : 1 ≤ |(v:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |v| by have := abs_pos.mpr hv; omega)
  have hlow : B < |((n + K*v:ℤ):ℝ)| := by
    push_cast
    have hh' := abs_sub_le ((n:ℝ) + K*v) 0 n
    have hu' : |(K:ℝ) * v| ≤ |(n:ℝ) + K*v| + |(n:ℝ)| := by
      simpa only [add_sub_cancel_left, sub_zero, zero_sub, abs_neg] using hh'
    rw [abs_mul, abs_of_pos kp] at hu'
    linarith [le_abs_self B, mul_le_mul_of_nonneg_left vg kp.le]
  refine ⟨m+K*u,n+K*v,?_,hlow⟩
  have h2 := (lt_div_iff₀ (by positivity : 0 < 2*(K:ℝ))).mp
    (lt_of_lt_of_le hh.2 (min_le_right _ _))
  rw [abs_lt] at hm ⊢
  push_cast
  constructor <;> nlinarith [mul_pos kp hh.1]

abbrev Triple := ℝ × ℝ × ℝ
abbrev Quad := ℤ × ℤ × ℤ × ℤ

def twist (a t : ℝ) (mn : Quad) : Triple :=
  (mn.1 - a * mn.2.1, t * mn.1 + mn.2.2.1, t * mn.2.1 + mn.2.2.2)

theorem perturb (a : ℝ) (ha : Irrational a) (x y z e r : ℝ)
    (he : 0 < e) (hr : 0 < r) (q : ℚ) :
    ∃ t : ℝ, |t - q| < r ∧ ∃ mn, dist (twist a t mn) (x,y,z) < e := by
  let d : ℝ := q.den
  have hd : 0 < d := by unfold d; exact_mod_cast q.den_pos
  obtain ⟨k,l,hk⟩ := hit a ha (y-a*z) (e/2) (by positivity)
  let c := z - (l:ℝ)
  let B := |x/d| + e/d
  obtain ⟨u,v,hu,hv⟩ := far_hit a ha (x/d) (e/d)
    (max (|c|/(d*r)) (|c| * B/(e/2))) (by positivity)
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hv
  have vp : 0 < |(v:ℝ)| := lt_of_le_of_lt (by positivity) h1
  have vn : (v:ℝ) ≠ 0 := abs_pos.mp vp
  have hu' : |(u:ℝ)-a*v| < B := by
    unfold B
    linarith [abs_sub_abs_le_abs_sub ((u:ℝ)-a*v) (x/d)]
  let t := (q:ℝ) + c/(d*v)
  refine ⟨t,?_,((q.den:ℤ)*u,(q.den:ℤ)*v,k-q.num*u,l-q.num*v),?_⟩
  · unfold t
    rw [add_sub_cancel_left,abs_div,abs_mul,abs_of_pos hd,div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  have hi : |c * ((u:ℝ)-a*v) / v| < e/2 := by
    rw [abs_div, abs_mul, div_lt_iff₀ vp]
    rw [div_lt_iff₀ (by positivity)] at h2
    exact (mul_le_mul_of_nonneg_left hu'.le (abs_nonneg c)).trans_lt (by linarith)
  simp only [twist,Prod.dist_eq,max_lt_iff,Real.dist_eq]
  push_cast
  change |d * u - a * (d*v) - x| < e ∧
    |t * (d*u) + ((k:ℝ) - q.num*u) - y| < e ∧
    |t * (d*v) + ((l:ℝ) - q.num*v) - z| < e
  refine ⟨?_,?_,?_⟩
  · rw [show d * u - a * (d*v) - x = ((u:ℝ)-a*v-x/d)*d by field_simp,
        abs_mul, abs_of_pos hd]
    exact (lt_div_iff₀ hd).mp hu
  · have id : t * (d*u) + ((k:ℝ) - q.num*u) - y =
        ((k:ℝ) - a*l - (y-a*z)) + c * ((u:ℝ)-a*v) / v := by
      unfold t
      rw [show (q:ℝ) = q.num/d by exact Rat.cast_def _]
      unfold c
      field_simp
      ring
    rw [id]
    exact (abs_add_le _ _).trans_lt (by linarith)
  · have id : t * (d*v) + ((l:ℝ) - q.num*v) - z = 0 := by
      unfold t
      rw [show (q:ℝ) = q.num/d by exact Rat.cast_def _]
      unfold c
      field_simp
      ring
    rwa [id,abs_zero]

theorem dense_twist (a : ℝ) (ha : Irrational a) :
    Dense {t | DenseRange (twist a t)} := by
  let H (U : countableBasis Triple) := ⋃ mn : Quad, (fun t => twist a t mn) ⁻¹' U.val
  have ho (U : countableBasis Triple) : IsOpen (H U) := by
    apply isOpen_iUnion
    intro mn
    exact (isOpen_of_mem_countableBasis U.property).preimage (by unfold twist; fun_prop)
  have hd (U : countableBasis Triple) : Dense (H U) := by
    rw [dense_iff_inter_open]
    intro V hv hn
    obtain ⟨⟨x,y,z⟩,hx⟩ := nonempty_of_mem_countableBasis U.property
    obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp (isOpen_of_mem_countableBasis U.property)
      (x,y,z) hx
    obtain ⟨q,hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open hv hn
    obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hv _ hq
    obtain ⟨t,ht,mn,hmn⟩ := perturb a ha x y z e r he hr q
    exact ⟨t,hr' (by rwa [Metric.mem_ball,Real.dist_eq]),mem_iUnion.mpr ⟨mn,hball hmn⟩⟩
  have : Countable (countableBasis Triple) := (countable_countableBasis Triple).to_subtype
  apply (dense_iInter_of_isOpen ho hd).mono
  intro t ht
  apply (isBasis_countableBasis Triple).dense_iff.mpr
  intro U hu _
  obtain ⟨mn,hmn⟩ := mem_iUnion.mp (show t ∈ H ⟨U,hu⟩ from mem_iInter.mp ht ⟨U,hu⟩)
  exact ⟨_,hmn, mn,rfl⟩

theorem dense_golden : ∃ t, DenseRange (twist Real.goldenRatio t) :=
  (dense_twist _ Real.goldenRatio_irrational).nonempty

def hyperbolic : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (2*p.1 + p.2, p.1 + p.2)
  invFun p := (p.1-p.2,2*p.2-p.1)
  left_inv := by rintro ⟨m,n⟩; ext <;> dsimp <;> ring
  right_inv := by rintro ⟨m,n⟩; ext <;> dsimp <;> ring
  map_add' := by rintro ⟨m,n⟩ ⟨j,k⟩; ext <;> dsimp <;> ring

def xp (v : ℤ × ℤ) := (v.1:ℝ) + (Real.goldenRatio-1)*v.2
def yp (v : ℤ × ℤ) := (v.1:ℝ) - Real.goldenRatio*v.2

theorem lattice_scale (v : ℤ × ℤ) :
    xp (hyperbolic v) = Real.goldenRatio^2 * xp v ∧ Real.goldenRatio^2 * yp (hyperbolic v) = yp v := by
  rcases v with ⟨m,n⟩
  rw [show hyperbolic (m,n) = (2*m+n,m+n) from rfl]
  simp only [xp,yp]
  push_cast
  rw [Real.goldenRatio_sq]
  constructor
  · linear_combination -(n:ℝ) * Real.goldenRatio_sq
  · linear_combination -((m:ℝ)+n) * Real.goldenRatio_sq

abbrev C1 := AddCircle (1:ℝ)
abbrev Params := ℝ × C1 × C1

theorem not_simple_params : ¬ SimplyConnectedSpace Params := by
  intro h
  have : LocallyPathConnectedSpace C1 := (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).locallyPathConnectedSpace
  let c : ℝ → C1 := fun x => x
  have hc : Continuous c := AddCircle.continuous_mk' (1:ℝ)
  have cov : IsCoveringMap c := AddCircle.isCoveringMap_coe (1:ℝ)
  let p : C(Params, C1) := ⟨fun x => x.2.1,continuous_fst.comp continuous_snd⟩
  let i : ℝ → Params := fun x => (0,c x,0)
  have hi : Continuous i := continuous_const.prodMk (hc.prodMk continuous_const)
  obtain ⟨F,⟨h0,hp⟩,_⟩ := cov.existsUnique_continuousMap_lifts p (i 0) 0 rfl
  have he : F ∘ i = id :=
    cov.eq_of_comp_eq (F.continuous.comp hi) continuous_id
      (by rw [← Function.comp_assoc,hp]; rfl) 0 h0
  have hi1 : i 1 = i 0 := by
    have : c 1 = c 0 := by simpa only [c, AddCircle.coe_zero] using AddCircle.coe_period (1:ℝ)
    simp only [i,this]
  have h1 : F (i 1) = 1 := congrFun he 1
  rw [hi1,h0] at h1
  exact zero_ne_one h1

variable {Z : Type*} [TopologicalSpace Z]

theorem orbit_component (S : Set Z) (f : Params → Z) (e : Z) (he : f 0 = e)
    (hf : IsClosedEmbedding f) (hd : range f ⊆ closure S)
    (O : Set Z) (hop : IsOpen O) (hi : range f ⊆ O) (hcut : O ∩ S ⊆ range f) :
    connectedComponentIn (closure S) e = range f := by
  have hn : O ∩ closure S ⊆ range f := by
    rintro z ⟨hz,hS⟩
    by_contra hn
    obtain ⟨w,⟨hwo,hwn⟩,hws⟩ := mem_closure_iff.mp hS (O ∩ (range f)ᶜ)
      (hop.inter hf.isClosed_range.isOpen_compl) ⟨hz,hn⟩
    exact hwn (hcut ⟨hwo,hws⟩)
  have hm : range f ⊆ connectedComponentIn (closure S) e :=
    (isConnected_range hf.continuous).isPreconnected.subset_connectedComponentIn ⟨0,he⟩ hd
  refine Set.Subset.antisymm ?_ hm
  have hpre := isPreconnected_connectedComponentIn (F := closure S) (x := e)
  have hsub := connectedComponentIn_subset (closure S) e
  have hne : e ∈ connectedComponentIn (closure S) e := hm ⟨0,he⟩
  intro y hy
  by_contra hh
  have hall : connectedComponentIn (closure S) e ⊆ O ∪ (range f)ᶜ := by
    intro z hz
    by_cases hc : z ∈ range f
    · exact .inl (hi hc)
    exact .inr hc
  obtain ⟨z,hz,hzo,hzn⟩ := hpre O (range f)ᶜ hop hf.isClosed_range.isOpen_compl hall
    ⟨e,hne,hi ⟨0,he⟩⟩ ⟨y,hy,hh⟩
  exact hzn (hn ⟨hzo,hsub hz⟩)


theorem component_not_simple (S : Set Z) (f : Params → Z) (e : Z) (he : f 0 = e)
    (hf : IsClosedEmbedding f) (hd : range f ⊆ closure S)
    (O : Set Z) (hop : IsOpen O) (hi : range f ⊆ O) (hcut : O ∩ S ⊆ range f) :
    ¬ SimplyConnectedSpace (connectedComponentIn (closure S) e) := by
  rw [orbit_component S f e he hf hd O hop hi hcut]
  intro hc
  exact not_simple_params hf.isEmbedding.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

def parameter (t : ℝ) (v : ℤ × ℤ) : Params :=
  (yp v, ((t*v.1:ℝ) : C1), ((t*v.2:ℝ) : C1))

theorem joint_density : ∃ t, DenseRange (parameter t) := by
  obtain ⟨t,ht⟩ := dense_golden
  let q : Triple → Params := fun p => (p.1, p.2.1, p.2.2)
  have hc : Continuous q :=
    continuous_fst.prodMk (((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd.fst).prodMk
      ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd.snd))
  have hs : Function.Surjective q := by
    rintro ⟨x,u,v⟩
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective u
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective v
    exact ⟨(x,y,z),rfl⟩
  refine ⟨t,(hs.denseRange.comp ht hc).mono ?_⟩
  rintro _ ⟨⟨m,n,i,j⟩,rfl⟩
  have hz (k : ℤ) : ((k:ℝ) : C1) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨k,by simp⟩
  refine ⟨(m,n),?_⟩
  simp only [Function.comp_apply,twist,parameter,yp,q,AddCircle.coe_add,hz,add_zero]

/-!
The normal lattice consists of two coupled translations and four
integer log radii. The generator acts hyperbolically on the first pair
and permutes the remaining coordinates.
-/

abbrev Lat := (ℤ × ℤ) × (I → ℤ)
def shift : Lat ≃+ Lat where
  toFun l := (hyperbolic l.1,l.2 ∘ rho)
  invFun l := (hyperbolic.symm l.1,l.2 ∘ rho.symm)
  left_inv l := by simp [Function.comp_def]
  right_inv l := by simp [Function.comp_def]
  map_add' a b := by simp [Function.comp_def]; rfl

def gen : MulAut (Multiplicative Lat) := AddEquiv.toMultiplicative shift
def sigma : Multiplicative ℤ →* MulAut (Multiplicative Lat) where
  toFun z := gen ^ z.toAdd
  map_one' := zpow_zero _
  map_mul' a b := zpow_add gen a.toAdd b.toAdd

abbrev Gamma := Multiplicative Lat ⋊[sigma] Multiplicative ℤ
def deck (l : Lat) (k : ℤ) : Gamma := ⟨.ofAdd l,.ofAdd k⟩
def lat (g : Gamma) := g.left.toAdd
def lev (g : Gamma) := g.right.toAdd
@[simp] theorem lat_deck (l k) : lat (deck l k) = l := rfl
@[simp] theorem lev_deck (l k) : lev (deck l k) = k := rfl
theorem deck_eta (g : Gamma) : deck (lat g) (lev g) = g := rfl
def sh (k : ℤ) (l : Lat) : Lat := ((gen^k) (.ofAdd l)).toAdd
theorem sh_next (k : ℤ) (l : Lat) : sh (k+1) l = shift (sh k l) := by
  rw [sh,add_comm,zpow_add,zpow_one]
  rfl
theorem lat_mul (g h : Gamma) : lat (g*h) = lat g + sh (lev g) (lat h) := rfl
theorem lev_mul (g h : Gamma) : lev (g*h) = lev g + lev h := rfl

def X (l : Lat) := xp l.1
def P (t : ℝ) (l : Lat) : Par := ((parameter t l.1).1,(parameter t l.1).2,fun i => (l.2 i : ℝ))
@[simp] theorem X_zero : X 0 = 0 := by simp [X,xp]
@[simp] theorem P_zero (t : ℝ) : P t 0 = 0 := by ext <;> simp [P,parameter,yp]
theorem X_add (l m : Lat) : X (l+m) = X l + X m := by simp [X,xp]; ring
theorem P_add (t : ℝ) (l m : Lat) : P t (l+m) = P t l + P t m := by
  ext <;> simp [P,parameter,yp,mul_add]
  ring
theorem P_shift (t : ℝ) (l : Lat) : P t (shift l) = autom (P t l) := by
  have h : yp (hyperbolic l.1) = yp l.1 / scale :=
    (eq_div_iff scale_ne).mpr ((mul_comm _ _).trans (lattice_scale _).2)
  simp only [P,shift,AddEquiv.coe_mk,Equiv.coe_fn_mk,parameter,h,autom]
  rw [show hyperbolic l.1 = (2*l.1.1+l.1.2,l.1.1+l.1.2) from rfl]
  simp [two_mul,mul_add,add_comm,add_left_comm,Function.comp_def]

theorem X_sh (k : ℤ) (l : Lat) : X (sh k l) = scale^k * X l := by
  refine int_all (fun j => X (sh j l) = scale^j * X l) (by simp [sh]) ?_ k
  intro j
  rw [sh_next,show ∀ m, X (shift m) = scale * X m from fun m => (lattice_scale m.1).1,
    add_comm,zpow_add₀ scale_ne,zpow_one,mul_assoc,mul_right_inj' scale_ne]

theorem P_sh (t : ℝ) (k : ℤ) (l : Lat) : P t (sh k l) = (autom^k) (P t l) := by
  refine int_all (fun j => P t (sh j l) = (autom^j) (P t l)) (by simp [sh]) ?_ k
  intro j
  rw [sh_next,P_shift,pow_next]
  exact autom.injective.eq_iff

abbrev Line := EuclideanSpace ℝ (Fin 1)
def oneD : Line ≃ₗᵢ[ℝ] ℝ := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
def onLine (g : Gamma) (u : Line) : Line :=
  oneD.symm (X (lat g) + scale^lev g * oneD u)
@[simp] theorem coord_onLine (g u) :
    oneD (onLine g u) = X (lat g) + scale^lev g * oneD u := oneD.apply_symm_apply _

universe u v
abbrev Deck := ULift.{v} Gamma
abbrev lineAct : MulAction Deck.{v} Line where
  smul g u := onLine g.down u
  one_smul u := by
    apply oneD.injective
    change oneD (onLine (deck 0 0) u) = _
    simp
  mul_smul g h u := by
    apply oneD.injective
    change oneD (onLine (g.down*h.down) u) = oneD (onLine g.down (onLine h.down u))
    simp only [coord_onLine,lat_mul,lev_mul,X_add,X_sh,zpow_add₀ scale_ne]
    ring

theorem dist_line (g : Gamma) (x y : Line) :
    dist (onLine g x) (onLine g y) = scale^lev g * dist x y := by
  rw [← oneD.isometry.dist_eq (onLine _ _) (onLine _ _),← oneD.isometry.dist_eq x y,coord_onLine,coord_onLine,
    dist_add_left,Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (zpow_pos scale_pos _)]

namespace Space
variable {N : Type u} [MetricSpace N] (S : Space N) (t : ℝ)
def onN (g : Gamma) (x : N) := S.tr (P t (lat g)) (S.dil (lev g) x)

abbrev nAct : MulAction Deck.{v} N where
  smul g x := S.onN t g.down x
  one_smul x := by
    change S.onN t (deck 0 0) x = x
    simp [onN]
  mul_smul g h x := by
    change S.onN t (g.down*h.down) x = S.onN t g.down (S.onN t h.down x)
    simp only [onN,lat_mul,lev_mul,P_add,P_sh,tr_add,dil_add,conj_tr]

theorem dist_n (g : Gamma) (x y : N) :
    dist (S.onN t g x) (S.onN t g y) = scale^lev g * dist x y := by
  rw [onN,onN,tr_dist,dil_dist]
def act (g : Gamma) (z : Line × N) := (onLine g z.1,S.onN t g z.2)
@[simp] theorem ht_onN (g x) : S.height (S.onN t g x) = S.height x + lev g := by simp [onN]
@[simp] theorem axis_onN (g x) :
    S.axis (S.onN t g x) = S.axis x / scale^lev g + yp (lat g).1 := by
  simp [onN,P,parameter]
@[simp] theorem logs_onN (g x i) :
    S.logs (S.onN t g x) i = S.logs x ((rho^lev g) i) + (lat g).2 i := by simp [onN,P]
end Space

theorem lattice_bound (v : ℤ × ℤ) {R : ℝ} (hx : |xp v| ≤ R) (hy : |yp v| ≤ R) :
    |(v.1:ℝ)| ≤ 5*R ∧ |(v.2:ℝ)| ≤ 2*R := by
  have hp := Real.one_lt_goldenRatio
  have hn : |(v.2:ℝ)| ≤ 2*R := by
    have he : xp v - yp v = (2*Real.goldenRatio-1)*v.2 := by unfold xp yp; ring
    have hh := abs_sub (xp v) (yp v)
    rw [he,abs_mul,abs_of_pos (show 0 < 2*Real.goldenRatio-1 by linarith)] at hh
    linarith [mul_le_mul_of_nonneg_right (show 1 ≤ 2*Real.goldenRatio-1 by linarith) (abs_nonneg (v.2:ℝ))]
  refine ⟨?_,hn⟩
  have he : (v.1:ℝ) = yp v + Real.goldenRatio*v.2 := by unfold yp; ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos Real.goldenRatio_pos]
  linarith [mul_le_mul_of_nonneg_right Real.goldenRatio_lt_two.le (abs_nonneg (v.2:ℝ))]

theorem lattice_zero (v : ℤ × ℤ) (hx : xp v = 0) (hy : yp v = 0) : v = 0 := by
  have h := lattice_bound v (R := 0) (by simp [hx]) (by simp [hy])
  have h0 : v.1 = 0 ∧ v.2 = 0 := by simpa using h
  exact Prod.ext h0.1 h0.2

theorem approx_pair (x y : ℝ) : ∃ v, |x + xp v| ≤ 3 ∧ |y + yp v| ≤ 3 := by
  have hp := Real.one_lt_goldenRatio
  have hu := Real.goldenRatio_lt_two
  let b := (y-x)/(2*Real.goldenRatio-1)
  let a := Real.goldenRatio*b-y
  have hb : (2*Real.goldenRatio-1)*b = y-x := mul_div_cancel₀ _ (by linarith)
  have ha : x + (a + (Real.goldenRatio-1)*b) = 0 := by unfold a; linarith
  have hc : y + (a - Real.goldenRatio*b) = 0 := by unfold a; ring
  have hm := Int.floor_le a
  have hn := Int.lt_floor_add_one a
  have hp' := sub_pos.mpr hp
  refine ⟨(⌊a⌋,⌊b⌋),?_⟩
  simp only [xp,yp,abs_le]
  have h1 := mul_le_mul_of_nonneg_left (Int.floor_le b) hp'.le
  have h2 := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one b).le hp'.le
  have h3 := mul_le_mul_of_nonneg_left (Int.floor_le b) Real.goldenRatio_pos.le
  have h4 := mul_le_mul_of_nonneg_left (Int.lt_floor_add_one b).le Real.goldenRatio_pos.le
  constructor <;> constructor <;> linarith

theorem finite_abs (R : ℝ) : {n : ℤ | |(n:ℝ)| ≤ R}.Finite := by
  refine (Set.finite_Icc (-⌈R⌉) ⌈R⌉).subset fun n hn => ?_
  have h := abs_le.mp (le_trans (show |(n:ℝ)| ≤ R from hn) (Int.le_ceil R))
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem finite_logs (R : ℝ) : {l : I → ℤ | ∀ i, |(l i:ℝ)| ≤ R}.Finite := by
  let s := {n : ℤ | |(n:ℝ)| ≤ R}
  let := (finite_abs R).fintype
  refine (finite_range (fun l : I → s => fun i => (l i).val)).subset fun l hl => ?_
  exact ⟨fun i => ⟨l i,hl i⟩,rfl⟩

namespace Space
variable {N : Type u} [MetricSpace N] (S : Space N) (t : ℝ)
theorem free (g : Gamma) (z : Line × N) (h : S.act t g z = z) : g = 1 := by
  have e : S.onN t g z.2 = z.2 := congrArg Prod.snd h
  have ht := congrArg S.height e
  rw [ht_onN] at ht
  have hk : lev g = 0 := by simpa using ht
  have ha := congrArg S.axis e
  rw [axis_onN,hk,zpow_zero,div_one] at ha
  have hy : yp (lat g).1 = 0 := by simpa using ha
  have hu := congrArg oneD (show onLine g z.1 = z.1 from congrArg Prod.fst h)
  rw [coord_onLine,hk,zpow_zero,one_mul] at hu
  have hx : xp (lat g).1 = 0 := by simpa [X] using hu
  have hr : (lat g).2 = 0 := by
    funext i
    have hh := congrArg (fun x => S.logs x i) e
    simpa [hk] using hh
  have hl : lat g = 0 := Prod.ext (lattice_zero _ hx hy) hr
  rw [← deck_eta g,hl,hk]
  rfl

theorem cover :
    ∃ K : Set (Line × N), IsCompact K ∧ ∀ z, ∃ g, S.act t g z ∈ K := by
  refine ⟨(oneD.symm '' Icc (-3) 3) ×ˢ S.box 3,
    (isCompact_Icc.image oneD.symm.continuous).prod (S.box_compact 3),fun z => ?_⟩
  let k := -⌊S.height z.2⌋
  let x := S.dil k z.2
  let r (i : I) := -⌊S.logs x i⌋
  obtain ⟨v,hv,hw⟩ := approx_pair (scale^k*oneD z.1) (S.axis x)
  refine ⟨deck (v,r) k,?_,?_,?_,?_⟩
  · refine ⟨xp v + scale^k*oneD z.1,?_,rfl⟩
    rw [add_comm]
    exact abs_le.mp hv
  · change |S.height (S.tr (P t (v,r)) x)| ≤ 3
    simp only [height_tr,x,height_dil,k,Int.cast_neg,abs_le]
    constructor <;> linarith [Int.floor_le (S.height z.2),Int.lt_floor_add_one (S.height z.2)]
  · change |S.axis (S.tr (P t (v,r)) x)| ≤ 3
    rw [axis_tr]
    exact hw
  intro i
  change |S.logs (S.tr (P t (v,r)) x) i| ≤ 3
  rw [logs_tr]
  change |S.logs x i + (r i : ℝ)| ≤ 3
  rw [abs_le]
  simp only [r,Int.cast_neg]
  constructor <;> linarith [Int.floor_le (S.logs x i),Int.lt_floor_add_one (S.logs x i)]
end Space

def latticeSet (R : ℝ) := {g : Gamma | |(lev g:ℝ)| ≤ 2*R ∧
    (∀ i, |((lat g).2 i:ℝ)| ≤ 2*R) ∧
    |X (lat g)| ≤ R + scale^lev g*R ∧ |yp (lat g).1| ≤ R + R / scale^lev g}

theorem finite_latticeSet (R : ℝ) : (latticeSet R).Finite := by
  let B (k : ℤ) := max (R + scale^k*R) (R + R / scale^k)
  let A (k : ℤ) := {n : ℤ | |(n:ℝ)| ≤ 5*B k} ×ˢ {n : ℤ | |(n:ℝ)| ≤ 2*B k}
  let C := {r : I → ℤ | ∀ i, |(r i:ℝ)| ≤ 2*R}
  have h : (⋃ k ∈ {k : ℤ | |(k:ℝ)| ≤ 2*R}, (fun l => deck l k) '' (A k ×ˢ C)).Finite :=
    (finite_abs _).biUnion (fun k _ => (((finite_abs _).prod (finite_abs _)).prod
      (finite_logs _)).image _)
  refine h.subset ?_
  rintro g ⟨hk,hr,hx,hy⟩
  refine mem_iUnion₂.mpr ⟨lev g,hk,lat g,⟨?_,hr⟩,deck_eta _⟩
  exact lattice_bound (lat g).1 (R := B (lev g)) (hx.trans (le_max_left _ _))
    (hy.trans (le_max_right _ _))

theorem abs_shift {a b R : ℝ} (h : |a+b| ≤ R) (ha : |a| ≤ R) : |b| ≤ 2*R := by
  rw [abs_le] at *
  constructor <;> linarith

namespace Space
variable {N : Type u} [MetricSpace N] (S : Space N) (t : ℝ)

theorem proper (K : Set (Line × N)) (hK : IsCompact K) :
    {g : Gamma | ∃ z ∈ K, S.act t g z ∈ K}.Finite := by
  obtain ⟨a,ha⟩ := hK.exists_bound_of_continuousOn (oneD.continuous.comp continuous_fst).continuousOn
  obtain ⟨b,_,hb⟩ := S.compact_bound (hK.image continuous_snd)
  let R := max a b
  have bd (z : Line × N) (hz : z ∈ K) : |oneD z.1| ≤ R ∧ z.2 ∈ S.box R := by
    obtain ⟨h₁,h₂,h₃⟩ := hb (mem_image_of_mem _ hz)
    have h : |oneD z.1| ≤ a := by simpa only [Function.comp_apply,Real.norm_eq_abs] using ha z hz
    exact ⟨h.trans (le_max_left _ _),h₁.trans (le_max_right _ _),h₂.trans (le_max_right _ _),
      fun i => (h₃ i).trans (le_max_right _ _)⟩
  refine (finite_latticeSet R).subset ?_
  rintro g ⟨z,hz,hw⟩
  obtain ⟨hx,ht,hy,hr⟩ := bd z hz
  obtain ⟨hx',ht',hy',hr'⟩ := bd _ hw
  simp only [act,coord_onLine,ht_onN,axis_onN,logs_onN] at hx' ht' hy' hr'
  refine ⟨abs_shift ht' ht,fun i => abs_shift (hr' i) (hr _),?_,?_⟩
  · have hl := abs_sub (X (lat g)+scale^lev g*oneD z.1) (scale^lev g*oneD z.1)
    rw [add_sub_cancel_right,abs_mul,abs_of_pos (zpow_pos scale_pos _)] at hl
    exact hl.trans (add_le_add hx' (mul_le_mul_of_nonneg_left hx (zpow_pos scale_pos _).le))
  have hl := abs_sub (S.axis z.2 / scale^lev g + yp (lat g).1) (S.axis z.2 / scale^lev g)
  rw [add_sub_cancel_left,abs_div,abs_of_pos (zpow_pos scale_pos _)] at hl
  exact hl.trans (add_le_add hy' (div_le_div_of_nonneg_right hy (zpow_pos scale_pos _).le))
end Space

open OMA.S_arxiv_2511_23107

def ratio (g : Deck.{v}) := scale^lev g.down
theorem strict : ∃ g : Deck.{v}, ratio g ≠ 1 :=
  ⟨⟨deck 0 1⟩,by simpa [ratio] using scale_gt.ne'⟩

namespace Space
variable {N : Type u} [MetricSpace N] (S : Space N) (t : ℝ)

theorem deck_action :
    letI := lineAct.{v}
    letI := S.nAct.{u,v} t
    IsDeckAction (q := 1) N Deck.{v} := by
  let := lineAct.{v}
  let := S.nAct.{u,v} t
  refine ⟨fun g z h => ?_,fun K hK => ?_,?_⟩
  · exact ULift.ext _ _ (S.free t g.down z h)
  · exact (S.proper t K hK).preimage (f := (ULift.down : Deck.{v} → Gamma))
      (show Function.Injective (ULift.down : Deck.{v} → Gamma) from fun _ _ h => ULift.ext _ _ h).injOn
  obtain ⟨K,hK,h⟩ := S.cover t
  refine ⟨K,hK,fun z => ?_⟩
  obtain ⟨g,hg⟩ := h z
  exact ⟨⟨g⟩,hg⟩

theorem ratios_deck :
    letI := lineAct.{v}
    letI := S.nAct.{u,v} t
    ∀ g : Deck.{v}, PreservesDistancesUpTo (fun x : E 1 => g • x) (ratio g) ∧
        PreservesDistancesUpTo (fun x : N => g • x) (ratio g) :=
  fun g => ⟨⟨zpow_pos scale_pos _,dist_line g.down⟩,zpow_pos scale_pos _,S.dist_n t g.down⟩

end Space

/-!
Evaluation at the base point exhibits a closed copy of the parameter
group in the similarity space. Height and all log radii are integer-valued
there for deck transformations, so a neighborhood isolates this copy
in the closure.
-/

section
variable {N : Type u} [MetricSpace N]

theorem via_eval {P : Type*} [TopologicalSpace P] [T2Space P]
    (f : Params → Similarity N) (hf : Continuous f)
    (proj : Similarity N → ℝ × P) (hproj : Continuous proj)
    (orb : C1 × C1 → P) (hc : Continuous orb) (hinj : Function.Injective orb)
    (he : ∀ b t, proj (f (b,t)) = (b,orb t)) : IsClosedEmbedding f := by
  have hg : proj ∘ f = Prod.map id orb := funext fun ⟨b,t⟩ => he b t
  have hem : IsEmbedding (proj ∘ f) := by
    rw [hg]
    exact (IsClosedEmbedding.id.prodMap (hc.isClosedEmbedding hinj)).isEmbedding
  refine ⟨IsEmbedding.of_comp hf hproj hem, ?_⟩
  let W := {z : Similarity N × (C1 × C1) | f ((proj z.1).1,z.2) = z.1}
  have hw : IsClosed W :=
    isClosed_eq (hf.comp ((hproj.comp continuous_fst).fst.prodMk continuous_snd)) continuous_fst
  have hset : range f = Prod.fst '' W := by
    ext z
    constructor
    · rintro ⟨⟨b,t⟩,rfl⟩
      exact ⟨(f (b,t),t),show f ((proj (f (b,t))).1,t) = f (b,t) by rw [he], rfl⟩
    · rintro ⟨⟨w,t⟩,hw,rfl⟩
      exact ⟨_,hw⟩
  rw [hset]
  exact isClosedMap_fst_of_compactSpace _ hw

end

def inc (q : Params) : Par := (q.1,q.2,0)

namespace Space
variable {N : Type u} [MetricSpace N] (S : Space N)

def sims (q : Params) : Similarity N :=
  ⟨⟨S.tr (inc q),(Isometry.of_dist_eq (S.tr_dist (inc q))).continuous⟩,
    Function.bijective_iff_has_inverse.mpr ⟨S.tr (-(inc q)),
      fun x => by simp [← tr_add],fun x => by simp [← tr_add]⟩,
    1,zero_lt_one,fun x y => by simpa using S.tr_dist (inc q) x y⟩

theorem sims_apply (q x) : (S.sims q).val x = S.tr (inc q) x := rfl
theorem sims_id : S.sims 0 = identitySimilarity N := by
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  exact S.tr_zero x

theorem sims_cont : Continuous S.sims := by
  apply continuous_induced_rng.mpr
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact S.tr_cont.comp ((show Continuous (fun z : Params × N => inc z.1) by
    unfold inc; fun_prop).prodMk continuous_snd)

theorem sims_embed : IsClosedEmbedding S.sims := by
  let proj := fun g : Similarity N =>
    (S.axis (g.val S.root),((S.c (g.val S.root)).2.2 0).1,((S.c (g.val S.root)).2.2 1).1)
  let orb := fun p : Tor => (phase p.1,phase p.2)
  refine via_eval S.sims S.sims_cont proj ?_ orb ?_ ?_ ?_
  · have h : Continuous (fun g : Similarity N => g.val S.root) :=
      continuous_subtype_val.eval_const _
    have he := S.emb.continuous.comp h
    exact (S.axis_cont.comp h).prodMk ((((continuous_apply 0).comp he.snd.snd).fst).prodMk
      (((continuous_apply 1).comp he.snd.snd).fst))
  · exact (phase_cont.comp continuous_fst).prodMk (phase_cont.comp continuous_snd)
  · exact fun _ _ h => Prod.ext (phase_inj (congrArg Prod.fst h)) (phase_inj (congrArg Prod.snd h))
  intro b p
  simp [proj,orb,sims_apply,inc,root,slide,origin,coeff,co,sc,axis]
end Space

theorem abs_int_lt {k : ℤ} (h : |(k:ℝ)| < 1) : k = 0 := by
  have h' : |k| < 1 := by exact_mod_cast h
  rw [abs_lt] at h'
  omega

namespace Space
variable {N : Type u} [MetricSpace N] (S : Space N) (t : ℝ)
theorem obstruction (hd : DenseRange (parameter t)) :
    letI := S.nAct.{u,v} t
    ¬ SimplyConnectedSpace (ReducedCharacteristicGroup (N := N) Deck.{v}) := by
  let := S.nAct.{u,v} t
  let A := {g : Similarity N | ∃ γ : Deck.{v}, ∀ x : N, g.val x = γ • x}
  let U : Set N := {x | |S.height x| < 1} ∩ ⋂ i, {x | |S.logs x i| < 1}
  have ho : IsOpen U :=
    (isOpen_lt S.height_cont.abs continuous_const).inter (isOpen_iInter_of_finite
      (fun i => isOpen_lt ((continuous_apply i).comp S.logs_cont).abs continuous_const))
  let O := (fun g : Similarity N => g.val S.root) ⁻¹' U
  refine component_not_simple A S.sims _ S.sims_id S.sims_embed ?_ O
    (ho.preimage (continuous_subtype_val.eval_const S.root)) ?_ ?_
  · rintro _ ⟨p,rfl⟩
    refine hd.induction_on (p := fun a => S.sims a ∈ closure A) p
      (isClosed_closure.preimage S.sims_cont) (fun m => subset_closure ?_)
    refine ⟨⟨deck (m,0) 0⟩,fun x => ?_⟩
    change (S.sims _).val x = S.onN t (deck (m,0) 0) x
    simp [sims_apply,onN,P,inc]
    rfl
  · rintro _ ⟨p,rfl⟩
    simp [O,U,sims_apply,inc]
  rintro g ⟨hg,γ,hg'⟩
  change g.val S.root ∈ U at hg
  rw [hg'] at hg
  change S.onN t γ.down S.root ∈ U at hg
  have hk : lev γ.down = 0 := abs_int_lt (by simpa using hg.1)
  have hr : (lat γ.down).2 = 0 := by
    funext i
    apply abs_int_lt
    simpa using mem_iInter.mp hg.2 i
  refine ⟨parameter t (lat γ.down).1,Subtype.ext (ContinuousMap.ext fun x => ?_)⟩
  rw [hg']
  change (S.sims _).val x = S.onN t γ.down x
  simp [sims_apply,onN,hk,P,hr,inc]
  rfl
end Space

theorem build (P : Prop) (finish : ∀ N : Type u, GiveSpace N P) : P := by
  let e : ULift.{u} dom ≃ₜ dom := Homeomorph.ulift
  have : SimplyConnectedSpace dom := dom_simple.simplyConnectedSpace
  have : SimplyConnectedSpace (ULift.{u} dom) := e.toHomotopyEquiv.simplyConnectedSpace
  have he := dom_open.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  refine makeSpace he ?_ P (finish _)
  rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,Subtype.range_coe]

namespace Space
variable {N : Type u} [MetricSpace N] (S : Space N)
include S
theorem simple : SimplyConnectedSpace N := by
  have : SimplyConnectedSpace (range S.c) := by rw [S.ran]; exact dom_simple.simplyConnectedSpace
  exact S.emb.isEmbedding.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace

theorem non_euclidean [PreconnectedSpace N] : ¬ IsLocallyFlat 18 N := by
  intro h
  apply S.nonflat Model
  intro x
  obtain ⟨U,f,hu,hx,ho,hi⟩ := h x
  exact ⟨U,f,hx,hu,ho,hi⟩

theorem irreducible_line : ¬ HasEuclideanLineFactor N := by
  rintro ⟨Y,m,e,he⟩
  exact S.no_line e he
end Space
end LCP
end

open LCP in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2511_23107.main) := by
  intro h
  apply build
  intro N
  unfold GiveSpace
  intro m c im rb ib ir S
  have : SecondCountableTopology N := S.emb.isEmbedding.secondCountableTopology
  have : SimplyConnectedSpace N := S.simple
  obtain ⟨t,ht⟩ := joint_density
  let := lineAct
  let := S.nAct t
  exact S.obstruction t ht (h 1 18 (by decide) (by decide) N S.incomplete S.non_euclidean
    S.irreducible_line Deck (S.deck_action t) ratio (S.ratios_deck t) strict)
