import OMAReductions.R_mo_93972_R1_H1_R1

-- Credit: @gaogentleman-beep
/-!
# A nonzero integer permanent for the sparse signed matrix

This proves the matrix step of @dzako's reduction of MO 93972.
The support assumption alone suffices. See Wu and Yang, arXiv:2612.29378v2,
Theorem 1.3, for a stronger result over fields of characteristic zero.
The original conjectures are due to Saxton and Yu.

For the selection theorem we use the independent algebraic formalization
by Cinna Davis and OpenAI Codex. See https://itsdavis.com/solved-conjectures/results/saxton-yu/
and https://github.com/1337isnot1337/solved-conjectures/tree/main/lean/Conjectures .
Each included module is identified below. The selection lemmas share the
same Lean 4.33.1 port as our marked-pair proof for mo-93972.R3.H2.R2.H1.
That proof continues to weighted row powers and affine avoidance.
Here we pass directly from a coefficient of the column product to the
specified sum over all row maps, by reversing its bijections.

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Source: Conjectures/SaxtonCore.lean
/-! Coefficients for the weighted Saxton–Yu problem. A selected set of
columns contributes one linear factor per column in the row variables. -/

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
open scoped Classical
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

/-- The set of columns in D met by at least one row in R. -/
def hits (c : I → J → K) (D : Finset J) (R : Finset I) :=
  D.filter fun j => ∃ i ∈ R, c i j ≠ 0

def budget (a : I → ℕ) (R : Finset I) := ∑ i ∈ R, a i

def Expands (c : I → J → K) (a : I → ℕ) (R : Finset I) (D : Finset J) :=
  ∀ S ⊆ R, S.Nonempty → budget a S + S.card ≤ (hits c D S).card + 1

def Positive (a : I → ℕ) (R : Finset I) := ∀ i ∈ R, 0 < a i

def col (c : I → J → K) (R : Finset I) (j : J) : MvPolynomial I K :=
  ∑ i ∈ R, C (c i j) * X i

def product (c : I → J → K) (R : Finset I) (B : Finset J) :=
  ∏ j ∈ B, col c R j

def target (a : I → ℕ) (R : Finset I) : I →₀ ℕ :=
  ∑ i ∈ R, Finsupp.single i (a i)

def weight (c : I → J → K) (a : I → ℕ) (R : Finset I) (B : Finset J) :=
  (product c R B).coeff (target a R)

def Survives (c : I → J → K) (a : I → ℕ) (R : Finset I) (D : Finset J) :=
  ∃ B ⊆ D, B.card = budget a R ∧ weight c a R B ≠ 0

omit [DecidableEq I] [DecidableEq J] in
theorem in_hits {j : J} : j ∈ hits c D R ↔ j ∈ D ∧ ∃ i ∈ R, c i j ≠ 0 := by
  simp [hits]

omit [DecidableEq I] [DecidableEq J] in
theorem hits_sub (c : I → J → K) (D : Finset J) (R : Finset I) : hits c D R ⊆ D :=
  filter_subset _ _

omit [DecidableEq J] in
theorem target_apply (a : I → ℕ) (R : Finset I) (i : I) :
    target a R i = if i ∈ R then a i else 0 := by
  simp [target,Finsupp.finsetSum_apply,Finsupp.single_apply]

omit [DecidableEq I] [DecidableEq J] in
@[simp] theorem empty (c : I → J → K) (a : I → ℕ) (D : Finset J) :
    Survives c a ∅ D :=
  ⟨∅,empty_subset _,by simp [budget],by simp [weight,product,target]⟩

omit [DecidableEq I] [DecidableEq J] in
theorem Survives.mono (h : Survives c a R B) (hs : B ⊆ D) : Survives c a R D := by
  obtain ⟨X,hX,hc,hw⟩ := h
  exact ⟨X,hX.trans hs,hc,hw⟩

end
end Saxton

-- Source: Conjectures/SaxtonRaise.lean
namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

def lower (a : I → ℕ) (i : I) := fun k => if i = k then a i - 1 else a k

omit [DecidableEq J] in
theorem lower_budget {i : I} (hi : i ∈ R) (ha : 0 < a i) :
    budget (lower a i) R + 1 = budget a R := by
  rw [budget,budget,← add_sum_erase _ _ hi,← add_sum_erase _ a hi]
  have hs : ∑ j ∈ R.erase i, lower a i j = ∑ j ∈ R.erase i, a j :=
    sum_congr rfl fun j hj => if_neg (Ne.symm (mem_erase.mp hj).1)
  rw [hs,lower,if_pos rfl]
  omega

omit [DecidableEq J] in
theorem lower_target {i : I} (hi : i ∈ R) (ha : 0 < a i) :
    target a R = Finsupp.single i 1 + target (lower a i) R := by
  ext l
  rcases eq_or_ne i l with rfl|h
  · simp [target_apply,hi,lower];omega
  · simp [target_apply,lower,h]

end
end Saxton

-- Source: Conjectures/SaxtonDerivative.lean
namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

omit [DecidableEq I] [DecidableEq J] in
theorem col_deriv {i : I} (hi : i ∈ R) (c : I → J → K) (j : J) :
    pderiv i (col c R j) = C (c i j) := by
  classical
  rw [col,map_sum,sum_eq_single_of_mem _ hi]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro k _ hk;rw [pderiv_C_mul,pderiv_X_of_ne hk,mul_zero]

omit [DecidableEq I] in
theorem diff_product {i : I} (hi : i ∈ R) (c : I → J → K) (B : Finset J) :
    pderiv i (product c R B) = ∑ j ∈ B, C (c i j) * product c R (B.erase j) := by
  induction B using Finset.induction_on with
  | empty => simp [product]
  | @insert j B hj ih =>
    have he : product c R (insert j B) = col c R j * product c R B := prod_insert hj
    rw [he,pderiv_mul,col_deriv hi,ih,mul_sum,sum_insert hj,erase_insert hj]
    congr 1
    refine sum_congr rfl fun l hl => ?_
    have hlj : l ≠ j := by rintro rfl;contradiction
    rw [erase_insert_of_ne hlj.symm,product,product,prod_insert (by simpa [Ne.symm hlj] using hj)]
    ring

omit [DecidableEq I] in
theorem derivative_id {i : I} (hi : i ∈ R) (c : I → J → K) (B : Finset J) (d : I →₀ ℕ) :
    (product c R B).coeff (d+Finsupp.single i 1) * (↑(d i)+1) =
    ∑ j ∈ B, c i j * (product c R (B.erase j)).coeff d := by
  rw [← coeff_pderiv,diff_product hi,coeff_sum]
  exact sum_congr rfl fun j _ => coeff_C_mul _ _ _

def Vanishes (c : I → J → K) (R : Finset I) (D : Finset J) (n : ℕ) (d : I →₀ ℕ) :=
  ∀ B ⊆ D, B.card = n → (product c R B).coeff d = 0

omit [DecidableEq I] in
theorem Vanishes.raise [CharZero K] {i : I} (hi : i ∈ R) {n : ℕ} {d : I →₀ ℕ}
    (h : Vanishes c R D n d) : Vanishes c R D (n+1) (d+Finsupp.single i 1) := by
  intro B hb he
  have hh := derivative_id hi c B d
  rw [sum_eq_zero (fun j hj => by
    rw [h _ ((erase_subset j B).trans hb) (by rw [card_erase_of_mem hj,he];omega),mul_zero])] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast Nat.succ_ne_zero (d i))

end
end Saxton

-- Source: Conjectures/SaxtonForm.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
abbrev Pt (K V : Type) [Field K] [AddCommGroup V] [Module K V] := V →ₗ[K] K
abbrev Ω (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Pt K V → List (Pt K V) → K

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def un : Ω K V := fun _ d => if d = [] then 1 else 0

def tens (x : V) : Ω K V →ₗ[K] Ω K V where
  toFun f t d := t x * f t d
  map_add' f g := by ext; simp [mul_add]
  map_smul' a f := by ext; simp;ring

def remove (t : Pt K V) : Ω K V →ₗ[K] Ω K V where
  toFun f u d := f u (t::d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def project (P : V →ₗ[K] V) : Ω K V →ₗ[K] Ω K V where
  toFun f t d := f (t.comp P) (d.map (fun s => s.comp P))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def interior (P : V →ₗ[K] V) : Ω K V →ₗ[K] Ω K V where
  toFun f t d := f t (t.comp P :: d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def wedgeFn (x : V) (t : Pt K V) (f : Ω K V) : List (Pt K V) → K
  | [] => 0
  | a::l => a x * f t l - wedgeFn x t (remove a f) l

def wedge (x : V) : Ω K V →ₗ[K] Ω K V where
  toFun f t := wedgeFn x t f
  map_add' f g := by
    ext t l
    change wedgeFn x t (f+g) l = wedgeFn x t f l + wedgeFn x t g l
    induction l generalizing f g with
    | nil => simp [wedgeFn]
    | cons a l ih => simp only [wedgeFn,map_add,ih,Pi.add_apply];ring
  map_smul' c f := by
    ext t l
    change wedgeFn x t (c • f) l = c * wedgeFn x t f l
    induction l generalizing f with
    | nil => simp [wedgeFn]
    | cons a l ih => simp only [wedgeFn,map_smul,ih,Pi.smul_apply,smul_eq_mul];ring

theorem wedge_nil (x : V) (f : Ω K V) (t : Pt K V) : wedge x f t [] = 0 := rfl

theorem wedge_cons (x : V) (f : Ω K V) (t a : Pt K V) (l : List (Pt K V)) :
    wedge x f t (a::l) = a x * f t l - wedge x (remove a f) t l := rfl

theorem rem_wedge (a : Pt K V) (x : V) (f : Ω K V) :
    remove a (wedge x f) = a x • f - wedge x (remove a f) := rfl

theorem tens_apply (x : V) (f : Ω K V) (t : Pt K V) (l : List (Pt K V)) :
    tens x f t l = t x * f t l := rfl

theorem rem_tens (a : Pt K V) (x : V) (f : Ω K V) :
    remove a (tens x f) = tens x (remove a f) := rfl
end
end Saxton.Log

-- Source: Conjectures/SaxtonWedge.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

theorem tens_add (x y : V) (f : Ω K V) : tens (x+y) f = tens x f + tens y f := by
  ext t l; simp [tens_apply,add_mul]

theorem tens_smul (a : K) (x : V) (f : Ω K V) : tens (a • x) f = a • tens x f := by
  ext t l; simp [tens_apply,mul_assoc]

theorem wedge_add (x y : V) (f : Ω K V) : wedge (x+y) f = wedge x f + wedge y f := by
  ext t l
  induction l generalizing f with
  | nil => simp [wedge_nil]
  | cons a l ih => simp only [Pi.add_apply,wedge_cons,map_add,ih];ring

theorem wedge_smul (a : K) (x : V) (f : Ω K V) : wedge (a • x) f = a • wedge x f := by
  ext t l
  induction l generalizing f with
  | nil => simp [wedge_nil]
  | cons b l ih =>
    simp only [Pi.smul_apply,wedge_cons,map_smul,ih,smul_eq_mul];ring

theorem tens_zero (f : Ω K V) : tens (0:V) f = 0 := by ext; simp [tens_apply]

theorem wedge_zero (f : Ω K V) : wedge (0:V) f = 0 := by
  simpa using wedge_smul (0:K) (0:V) f

theorem tens_comm (x y : V) (f : Ω K V) :
    tens x (tens y f) = tens y (tens x f) := by
  ext t l; simp only [tens_apply];ring

theorem wedge_tens (x y : V) (f : Ω K V) :
    wedge x (tens y f) = tens y (wedge x f) := by
  ext t l
  induction l generalizing f with
  | nil => simp [wedge_nil,tens_apply]
  | cons a l ih =>
    simp only [wedge_cons,tens_apply,rem_tens]
    have h := ih (remove a f)
    rw [tens_apply] at h
    rw [h];ring

theorem wedge_twice (x : V) (f : Ω K V) : wedge x (wedge x f) = 0 := by
  ext t l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [wedge_cons,rem_wedge,map_sub,map_smul]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ih,Pi.zero_apply]
    ring

theorem wedge_swap (x y : V) (f : Ω K V) :
    wedge x (wedge y f) = -(wedge y (wedge x f)) := by
  have h := wedge_twice (y+x) f
  simpa [wedge_add,map_add,wedge_twice,← eq_neg_iff_add_eq_zero] using h
end
end Saxton.Log

-- Source: Conjectures/SaxtonProject.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

theorem rem_un (a : Pt K V) : remove a un = 0 := by ext;simp [remove,un]

theorem project_un (P : V →ₗ[K] V) : project P un = un := by ext;simp [project,un]

theorem project_comp (P Q : V →ₗ[K] V) (f : Ω K V) :
    project P (project Q f) = project (P.comp Q) f := by
  ext t l
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk,List.map_map]
  rfl

theorem project_tens (P : V →ₗ[K] V) (x : V) (f : Ω K V) :
    project P (tens x f) = tens (P x) (project P f) := rfl

theorem rem_project (P : V →ₗ[K] V) (a : Pt K V) (f : Ω K V) :
    remove a (project P f) = project P (remove (a.comp P) f) := rfl

theorem project_wedge (P : V →ₗ[K] V) (x : V) (f : Ω K V) :
    project P (wedge x f) = wedge (P x) (project P f) := by
  ext t l
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    change wedge x f (t.comp P) (a.comp P :: l.map _) = _
    rw [wedge_cons,wedge_cons,rem_project,← ih (remove (a.comp P) f)]
    rfl

theorem int_un (P : V →ₗ[K] V) : interior P un = 0 := by ext;simp [interior,un]

theorem int_tens (P : V →ₗ[K] V) (x : V) (f : Ω K V) :
    interior P (tens x f) = tens x (interior P f) := rfl

theorem int_wedge (P : V →ₗ[K] V) (x : V) (f : Ω K V) :
    interior P (wedge x f) = tens (P x) f - wedge x (interior P f) := by
  have h (t : Pt K V) (f g : Ω K V) (he : ∀ l, f t l = g t l) (l) :
      wedge x f t l = wedge x g t l := by
    induction l generalizing f g with
    | nil => rfl
    | cons a l ih =>
      rw [wedge_cons,wedge_cons,he,ih (remove a f) (remove a g) (fun _ => he _)]
  ext t l
  exact congrArg (t (P x) * f t l - ·) (h t (remove (t.comp P) f) (interior P f)
    (fun _ => rfl) l)
end
end Saxton.Log

-- Source: Conjectures/SaxtonOrder.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def wt (F : Submodule K V) (x : V) : ℕ := if x ∈ F then 1 else 0
def occ (F : Submodule K V) (L : List V) := (L.map (wt F)).sum

@[simp] theorem occ_nil (F : Submodule K V) : occ F [] = 0 := rfl

@[simp] theorem occ_cons (F : Submodule K V) (x : V) (L : List V) :
    occ F (x::L) = wt F x + occ F L := by simp [occ]

theorem wt_le (F : Submodule K V) (x : V) : wt F x ≤ 1 := by unfold wt;split <;> omega

theorem wt_mem (h : x ∈ F) : wt F x = 1 := by simp [wt,h]

theorem wt_out (h : x ∉ F) : wt F x = 0 := by simp [wt,h]

theorem wt_mono (h : x ∈ F → y ∈ G) : wt F x ≤ wt G y := by
  unfold wt;split <;> split <;> grind

/-- The total degree counts both linear forms and their differentials.
The last index counts the required number of factors from F. -/
inductive Fit (F : Submodule K V) : ℕ → ℕ → ℕ → Ω K V → Prop
  | unit : Fit F 0 0 0 un
  | times {N p q : ℕ} {f : Ω K V} (x : V) : Fit F N p q f → Fit F (N+1) p (wt F x + q) (tens x f)
  | out {N p q : ℕ} {f : Ω K V} (x : V) : Fit F N p q f → Fit F (N+1) (p+1) (wt F x + q) (wedge x f)
  | zero {N p q : ℕ} : Fit F N p q 0
  | add {N p q : ℕ} {f g : Ω K V} : Fit F N p q f → Fit F N p q g → Fit F N p q (f+g)
  | scale {N p q : ℕ} {f : Ω K V} (c : K) : Fit F N p q f → Fit F N p q (c • f)
  | relax {N p q r : ℕ} {f : Ω K V} : Fit F N p q f → r ≤ q → Fit F N p r f

def forms (F : Submodule K V) (N p q : ℕ) : Submodule K (Ω K V) where
  carrier := {f | Fit F N p q f}
  zero_mem' := Fit.zero
  add_mem' := Fit.add
  smul_mem' := fun c _ h => Fit.scale c h

theorem mem_forms : f ∈ forms F N p q ↔ Fit F N p q f := Iff.rfl

abbrev space (K V : Type) [Field K] [AddCommGroup V] [Module K V] (N p : ℕ) :=
  forms (⊥:Submodule K V) N p 0

abbrev Degree (N p : ℕ) (f : Ω K V) := Fit ⊥ N p 0 f

theorem Fit.neg (h : Fit F N p q f) : Fit F N p q (-f) :=
  (forms F N p q).neg_mem h

theorem Fit.sub (h : Fit F N p q f) (hg : Fit F N p q g) : Fit F N p q (f-g) :=
  (forms F N p q).sub_mem h hg

theorem Fit.free (G : Submodule K V) (h : Fit F N p q f) : Fit G N p 0 f := by
  induction h with
  | unit => exact .unit
  | times x _ ih => exact (Fit.times x ih).relax (Nat.zero_le _)
  | out x _ ih => exact (Fit.out x ih).relax (Nat.zero_le _)
  | zero => exact .zero
  | add _ _ i j => exact i.add j
  | scale c _ i => exact .scale c i
  | relax _ _ i => exact i

theorem Fit.degree (h : Fit F N p q f) : Degree N p f := h.free ⊥

theorem forms_le (F : Submodule K V) (N p q : ℕ) :
    forms F N p q ≤ space K V N p := fun _ h => (mem_forms.mp h).degree
end
end Saxton.Log

-- Source: Conjectures/SaxtonFiltered.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

theorem Fit.factor (x : V) {r : ℕ} (h : Fit F N p q f) (hr : r ≤ wt F x + q) :
    Fit F (N+1) p r (tens x f) := (Fit.times x h).relax hr

theorem Fit.differential (x : V) {r : ℕ} (h : Fit F N p q f) (hr : r ≤ wt F x + q) :
    Fit F (N+1) (p+1) r (wedge x f) := (Fit.out x h).relax hr

theorem Fit.map (h : Fit F N p q f) (hp : ∀ v ∈ F, P v ∈ G) :
    Fit G N p q (project P f) := by
  induction h with
  | unit => rw [project_un];exact .unit
  | times x _ ih =>
    rw [project_tens]
    exact ih.factor _ (Nat.add_le_add_right (wt_mono (hp x)) _)
  | out x _ ih =>
    rw [project_wedge]
    exact ih.differential _ (Nat.add_le_add_right (wt_mono (hp x)) _)
  | zero => rw [map_zero];exact .zero
  | add _ _ i j => rw [map_add];exact i.add j
  | scale c _ i => rw [map_smul];exact .scale c i
  | relax _ le i => exact i.relax le

theorem Degree.map' (P : V →ₗ[K] V) (h : Degree N p f) : Degree N p (project P f) :=
  h.map (by simp)

theorem Fit.none (h : Fit F N p q f) (hp : N < p ∨ N < q) : f = 0 := by
  induction h with
  | unit => omega
  | times x _ ih =>
    have := wt_le F x
    rw [ih (by omega),map_zero]
  | out x _ ih =>
    have := wt_le F x
    rw [ih (by omega),map_zero]
  | zero => rfl
  | add _ _ i j => rw [i hp,j hp,add_zero]
  | scale c _ i => rw [i hp,smul_zero]
  | relax _ le i => exact i (by omega)

theorem Fit.rem_zero (a : Pt K V) (h : Fit F N p q f) (hp : p = 0) :
    remove a f = 0 := by
  induction h with
  | unit => exact rem_un a
  | times x _ ih => rw [rem_tens,ih hp,map_zero]
  | out => omega
  | zero => rw [map_zero]
  | add _ _ i j => rw [map_add,i hp,j hp,add_zero]
  | scale c _ i => rw [map_smul,i hp,smul_zero]
  | relax _ _ i => exact i hp
end
end Saxton.Log

-- Source: Conjectures/SaxtonLines.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open Polynomial
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

theorem Fit.line (h : Fit F N p q f) (t b : Pt K V) (l : List (Pt K V)) :
    ∃ P : K[X], ∀ z : K, P.eval z = f (t + z • b) l := by
  induction h generalizing l with
  | unit => exact ⟨C (un t l),fun z => by rw [eval_C];rfl⟩
  | times x _ ih =>
    obtain ⟨P,hP⟩ := ih l
    exact ⟨(C (t x) + X * C (b x))*P,fun z => by simp [hP,tens_apply];exact Or.inl (mul_comm _ _)⟩
  | @out _ _ _ f x hf ih =>
    clear hf
    induction l generalizing f with
    | nil => exact ⟨0,fun z => by simp [wedge_nil]⟩
    | cons a l il =>
      obtain ⟨P,hP⟩ := ih l
      obtain ⟨Q,hQ⟩ := il (f:=remove a f) (fun u => ih (a::u))
      exact ⟨C (a x)*P-Q,fun z => by simp [hP,hQ,wedge_cons]⟩
  | zero => exact ⟨0,fun z => by simp⟩
  | add _ _ i j =>
    obtain ⟨P,hP⟩ := i l
    obtain ⟨Q,hQ⟩ := j l
    exact ⟨P+Q,fun z => by simp [hP,hQ]⟩
  | scale c _ i =>
    obtain ⟨P,hP⟩ := i l
    exact ⟨C c * P,fun z => by simp [hP]⟩
  | relax _ _ i => exact i l

theorem tens_injective [Infinite K] (hb : b x = 1) (hf : Degree N p f)
    (hg : Degree N p g) (he : tens x f = tens x g) : f = g := by
  ext t l
  obtain ⟨P,hP⟩ := hf.line t b l
  obtain ⟨Q,hQ⟩ := hg.line t b l
  have h : (C (t x)+X)*P = (C (t x)+X)*Q := by
    apply Polynomial.funext
    intro z
    have hh := congrFun (congrFun he (t + z • b)) l
    simpa [hP,hQ,tens_apply,hb] using hh
  have hn : (C (t x)+X:K[X]) ≠ 0 := by
    intro hz
    simpa using congrArg (fun p : K[X] => p.coeff 1) hz
  have hh := mul_left_cancel₀ hn h
  simpa [hP,hQ] using congrArg (eval (0:K)) hh

theorem separate (h : x ∉ F) : ∃ b : Pt K V, b x = 1 ∧ ∀ y ∈ F, b y = 0 := by
  have hx : F.mkQ x ≠ 0 := by simpa using h
  obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one K hx
  exact ⟨b.comp F.mkQ,hb,fun y hy => by rw [LinearMap.comp_apply,show F.mkQ y = 0 by simpa using hy,map_zero]⟩
end
end Saxton.Log

-- Source: Conjectures/SaxtonSlope.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open Polynomial
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def values (K : Type) [Field K] : K[X] →ₗ[K] (K → K) where
  toFun p x := p.eval x
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Polynomial.smul_eq_C_mul]

variable [Infinite K]

theorem inv_values : ∃ u : (K → K) →ₗ[K] K[X], u.comp (values K) = LinearMap.id := by
  refine LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr ?_)
  intro p q hp
  exact Polynomial.funext fun z => congrFun hp z

/-- On polynomial functions this extracts the linear coefficient. The
arbitrary extension only supplies a linear operator on the ambient space. -/
def slope (K : Type) [Field K] [Infinite K] : (K → K) →ₗ[K] K :=
  (Polynomial.lcoeff K 1).comp (Classical.choose inv_values)

theorem slope_eq (w : K → K) (P : K[X]) (h : ∀ z, P.eval z = w z) :
    slope K w = P.coeff 1 := by
  rw [show w = values K P from (_root_.funext h).symm]
  have he := congrArg (fun q : K[X] →ₗ[K] K[X] => q P) (Classical.choose_spec
    (inv_values (K:=K)))
  unfold slope
  rw [LinearMap.comp_apply]
  change Classical.choose (inv_values (K:=K)) (values K P) = P at he
  rw [he];rfl

theorem slope_const (a : K) : slope K (fun _ => a) = 0 := by
  rw [slope_eq _ (C a) (by simp)]
  simp

theorem slope_times (w : K → K) (a c : K) (P : K[X]) (h : ∀ z, P.eval z = w z) :
    slope K (fun z => (a + z*c) * w z) = c*w 0 + a*slope K w := by
  rw [slope_eq _ ((C a + C c * X)*P) (by intro z;simp [h];exact Or.inl (mul_comm _ _)),slope_eq w P h]
  rw [← h 0,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_C_mul]
  simp [coeff_X_mul,coeff_zero_eq_eval_zero,add_comm]

def along (b : Pt K V) : Ω K V →ₗ[K] Ω K V where
  toFun f t l := slope K (fun z => f (t+z • b) l)
  map_add' f g := by
    ext t l
    exact map_add _ (fun z => f (t+z • b) l) (fun z => g (t+z • b) l)
  map_smul' c f := by
    ext t l; exact map_smul _ c (fun z => f (t+z • b) l)
end
end Saxton.Log

-- Source: Conjectures/SaxtonExterior.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

def exteriorFn (t : Pt K V) (f : Ω K V) : List (Pt K V) → K
  | [] => 0
  | a::l => along a f t l - exteriorFn t (remove a f) l

def exterior : Ω K V →ₗ[K] Ω K V where
  toFun f t := exteriorFn t f
  map_add' f g := by
    ext t l
    change exteriorFn t (f+g) l = exteriorFn t f l + exteriorFn t g l
    induction l generalizing f g with
    | nil => simp [exteriorFn]
    | cons a l ih => simp only [exteriorFn,map_add,ih,Pi.add_apply];ring
  map_smul' c f := by
    ext t l
    change exteriorFn t (c • f) l = c * exteriorFn t f l
    induction l generalizing f with
    | nil => simp [exteriorFn]
    | cons a l ih => simp only [exteriorFn,map_smul,ih,Pi.smul_apply,smul_eq_mul];ring

theorem exterior_nil (t : Pt K V) (f : Ω K V) : exterior f t [] = 0 := rfl

theorem exterior_cons (t a : Pt K V) (f : Ω K V) (l : List (Pt K V)) :
    exterior f t (a::l) = along a f t l - exterior (remove a f) t l := rfl

theorem along_apply (a : Pt K V) (f : Ω K V) (t : Pt K V) (l : List (Pt K V)) :
    along a f t l = slope K (fun z => f (t+z • a) l) := rfl

theorem exterior_un : exterior (un : Ω K V) = 0 := by
  ext t l
  cases l with
  | nil => rfl
  | cons a l =>
    rw [exterior_cons,rem_un,map_zero,along_apply]
    simp only [un,slope_const,Pi.zero_apply,sub_zero]

theorem rem_along (a b : Pt K V) (f : Ω K V) :
    remove a (along b f) = along b (remove a f) := rfl

theorem along_wedge (x : V) (b : Pt K V) (f : Ω K V) :
    along b (wedge x f) = wedge x (along b f) := by
  ext t l
  induction l generalizing f with
  | nil =>
    rw [along_apply,wedge_nil]
    exact slope_const 0
  | cons a l ih =>
    change along b (remove a (wedge x f)) t l = _
    rw [rem_wedge,map_sub,map_smul,wedge_cons,rem_along]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ih]
end
end Saxton.Log

-- Source: Conjectures/SaxtonLeibniz.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

open Polynomial

def PolynomialLines (f : Ω K V) :=
  ∀ (t b : Pt K V) l, ∃ P : K[X], ∀ z : K, P.eval z = f (t + z • b) l

theorem exterior_wedge (x : V) (f : Ω K V) :
    exterior (wedge x f) = -(wedge x (exterior f)) := by
  ext t l
  induction l generalizing f with
  | nil => simp [exterior_nil,wedge_nil]
  | cons a l ih =>
    rw [exterior_cons,along_wedge,rem_wedge,map_sub,map_smul,Pi.neg_apply,Pi.neg_apply,wedge_cons]
    have he : remove a (exterior f) = along a f - exterior (remove a f) := rfl
    rw [he,map_sub]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,ih,Pi.neg_apply]
    ring

theorem along_tens (x : V) (a : Pt K V) (h : PolynomialLines f) :
    along a (tens x f) = a x • f + tens x (along a f) := by
  ext t l
  obtain ⟨P,hP⟩ := h t a l
  have he := slope_times (fun z => f (t + z • a) l) (t x) (a x) P hP
  simpa only [along_apply,tens_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    LinearMap.add_apply,LinearMap.smul_apply,zero_smul,add_zero] using he

theorem exterior_tens (x : V) (h : PolynomialLines f) :
    exterior (tens x f) = wedge x f + tens x (exterior f) := by
  ext t l
  induction l generalizing f with
  | nil => simp [wedge_nil,exterior_nil,tens_apply]
  | cons a l ih =>
    have hh : PolynomialLines (remove a f) := fun u b s => h u b (a::s)
    rw [exterior_cons,along_tens _ _ h,rem_tens,ih hh]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,wedge_cons,tens_apply,exterior_cons]
    ring

theorem Fit.exterior (h : Fit F N p q f) :
    Fit F N (p+1) q (Saxton.Log.exterior f) := by
  induction h with
  | unit => rw [exterior_un];exact .zero
  | times x h i =>
    rw [exterior_tens _ h.line]
    exact (Fit.out x h).add (Fit.times x i)
  | out x _ i => rw [exterior_wedge];exact (Fit.out x i).neg
  | zero => rw [map_zero];exact .zero
  | add _ _ i j => rw [map_add];exact i.add j
  | scale c _ i => rw [map_smul];exact .scale _ i
  | relax _ h i => exact i.relax h

theorem Fit.dd (h : Fit F N p q f) : Saxton.Log.exterior (Saxton.Log.exterior f) = 0 := by
  induction h with
  | unit => rw [exterior_un,map_zero]
  | times x h i =>
    rw [exterior_tens _ h.line,map_add,exterior_wedge,exterior_tens _ h.exterior.line,
      i,map_zero,add_zero,neg_add_cancel]
  | out x _ i => rw [exterior_wedge,map_neg,exterior_wedge,i,map_zero,neg_zero,neg_zero]
  | zero => rw [map_zero,map_zero]
  | add _ _ i j => rw [map_add,map_add,i,j,add_zero]
  | scale c _ i => rw [map_smul,map_smul,i,smul_zero]
  | relax _ _ i => exact i
end
end Saxton.Log

-- Source: Conjectures/SaxtonStock.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def stock : List V → (Ω K V →ₗ[K] Ω K V)
  | [] => LinearMap.id
  | x::L => (tens x).comp (stock L)

theorem stock_cons (x : V) (L : List V) (f : Ω K V) :
    stock (x::L) f = tens x (stock L f) := rfl

theorem stock_append (A B : List V) (f : Ω K V) :
    stock (A++B) f = stock A (stock B f) := by
  induction A with
  | nil => rfl
  | cons x A i => exact congrArg (tens x) i

theorem stock_tens (L : List V) (x : V) (f : Ω K V) :
    stock L (tens x f) = tens x (stock L f) := by
  induction L with
  | nil => rfl
  | cons y L i => rw [stock_cons,i,tens_comm,stock_cons]

theorem stock_wedge (L : List V) (x : V) (f : Ω K V) :
    stock L (wedge x f) = wedge x (stock L f) := by
  induction L with
  | nil => rfl
  | cons y L i => rw [stock_cons,i,stock_cons,wedge_tens]

theorem stock_interior (L : List V) (P : V →ₗ[K] V) (f : Ω K V) :
    stock L (interior P f) = interior P (stock L f) := by
  induction L with
  | nil => rfl
  | cons y L i => rw [stock_cons,i,stock_cons,int_tens]

theorem Fit.stock' (L : List V) (h : Fit F N p q f) :
    Fit F (N+L.length) p (q+occ F L) (stock L f) := by
  induction L with
  | nil => exact h
  | cons y L i =>
    rw [stock_cons,List.length_cons,← Nat.add_assoc,occ_cons]
    exact i.factor y (by omega)

theorem Fit.interior_zero (P : V →ₗ[K] V) (h : Fit F N p q f) (hp : p = 0) :
    interior P f = 0 := by
  ext t l
  exact congrFun (congrFun (h.rem_zero (t.comp P) hp) t) l

theorem Fit.contract (hP : ∀ v ∈ F, P v ∈ F) (h : Fit F N p q f) :
    Fit F N (p-1) q (interior P f) := by
  induction h with
  | unit => rw [int_un];exact .zero
  | times x _ i => rw [int_tens]; exact .times x i
  | @out N p q f x h i =>
    rw [int_wedge,Nat.succ_sub_one]
    apply Fit.sub (h.factor _ (Nat.add_le_add_right (wt_mono (hP x)) _))
    by_cases hp : p = 0
    · rw [h.interior_zero P hp,map_zero];exact .zero
    have he := Fit.out x i
    rwa [Nat.sub_add_cancel (show 1 ≤ p by omega)] at he
  | zero => rw [map_zero];exact .zero
  | add _ _ i j => rw [map_add];exact i.add j
  | scale c _ i => rw [map_smul];exact .scale _ i
  | relax _ h i => exact i.relax h
end
end Saxton.Log

-- Source: Conjectures/SaxtonTwist.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

variable {w : V → ℕ} {k : ℕ}

/-- If the denominator has exponent w(x)+k on the coordinate x, append
one copy of each coordinate when taking its differential. -/
def diff (w : V → ℕ) (k : ℕ) : List V → (Ω K V →ₗ[K] Ω K V)
  | [] => exterior
  | x::L => (tens x).comp (diff w k L) -
      (↑(w x+k):K) • (wedge x).comp (stock L)

theorem diff_cons (w : V → ℕ) (k : ℕ) (x : V) (L : List V) (f : Ω K V) :
    diff w k (x::L) f = tens x (diff w k L f) - (↑(w x+k):K) • wedge x (stock L f) := rfl

theorem Fit.diff' (w : V → ℕ) (k : ℕ) (L : List V) (h : Fit F N p q f) :
    Fit F (N+L.length) (p+1) (q+occ F L) (diff w k L f) := by
  induction L with
  | nil => exact h.exterior
  | cons x L i =>
    rw [diff_cons,occ_cons,List.length_cons,← Nat.add_assoc]
    exact (i.factor _ (by omega)).sub (Fit.scale _ ((h.stock' L).differential _ (by omega)))

theorem diff_wedge (w : V → ℕ) (k : ℕ) (L : List V) (x : V) (f : Ω K V) :
    diff w k L (wedge x f) = -(wedge x (diff w k L f)) := by
  induction L with
  | nil => exact exterior_wedge _ _
  | cons y L i =>
    rw [diff_cons,i,stock_wedge,diff_cons,map_sub,map_smul,wedge_tens,wedge_swap y x,
      map_neg,smul_neg]
    abel

theorem diff_tens (w : V → ℕ) (k : ℕ) (L : List V) (x : V) (h : Degree N p f) :
    diff w k L (tens x f) = wedge x (stock L f) + tens x (diff w k L f) := by
  induction L with
  | nil => exact exterior_tens _ h.line
  | cons y L i =>
    rw [diff_cons,i,stock_tens,wedge_tens,map_add,diff_cons,stock_cons,wedge_tens,
      map_sub,map_smul,tens_comm y x]
    abel
end
end Saxton.Log

-- Source: Conjectures/SaxtonEuler.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

def euler (P : V →ₗ[K] V) : Ω K V →ₗ[K] Ω K V :=
  exterior.comp (interior P) + (interior P).comp exterior

theorem euler_def (P : V →ₗ[K] V) (f : Ω K V) :
    euler P f = exterior (interior P f) + interior P (exterior f) := rfl

theorem euler_tens (P : V →ₗ[K] V) (x : V) (h : Degree N p f) :
    euler P (tens x f) = tens (P x) f + tens x (euler P f) := by
  have hi := h.contract (P:=P) (by simp)
  rw [euler_def,int_tens,exterior_tens _ hi.line,exterior_tens _ h.line,
    map_add,int_wedge,int_tens,euler_def,map_add]
  abel

theorem euler_wedge (P : V →ₗ[K] V) (x : V) (h : Degree N p f) :
    euler P (wedge x f) = wedge (P x) f + wedge x (euler P f) := by
  rw [euler_def,int_wedge,map_sub,exterior_tens _ h.line,exterior_wedge,
    exterior_wedge,map_neg,int_wedge,euler_def,map_add]
  abel

structure Projection (F : Submodule K V) (P : V →ₗ[K] V) : Prop where
  into : ∀ x, P x ∈ F
  fixes : ∀ x ∈ F, P x = x

omit [Infinite K] in
theorem Projection.preserve (hp : Projection F P) (h : G ≤ F ∨ F ≤ G) :
    ∀ x ∈ G, P x ∈ G := by
  intro x hx
  rcases h with h|h
  · rwa [hp.fixes x (h hx)]
  exact h (hp.into x)


end
end Saxton.Log

-- Source: Conjectures/SaxtonMultiplier.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

omit [Infinite K] in
theorem Fit.scale_error (h : Fit F N p q f) (hp : Projection F P) (x : V) :
    Fit F (N+1) p (wt F x + q + 1)
      (tens (P x) f - (↑(wt F x):K) • tens x f) := by
  by_cases hx : x ∈ F
  · rw [hp.fixes _ hx,wt_mem hx,Nat.cast_one,one_smul,sub_self];exact .zero
  rw [wt_out hx,Nat.cast_zero,zero_smul,sub_zero]
  exact h.factor _ (by rw [wt_mem (hp.into x)];omega)

omit [Infinite K] in
theorem Fit.wedge_error (h : Fit F N p q f) (hp : Projection F P) (x : V) :
    Fit F (N+1) (p+1) (wt F x + q + 1)
      (wedge (P x) f - (↑(wt F x):K) • wedge x f) := by
  by_cases hx : x ∈ F
  · rw [hp.fixes _ hx,wt_mem hx,Nat.cast_one,one_smul,sub_self];exact .zero
  rw [wt_out hx,Nat.cast_zero,zero_smul,sub_zero]
  exact h.differential _ (by rw [wt_mem (hp.into x)];omega)

theorem Fit.euler_error (hp : Projection F P) (h : Fit F N p q f) :
    Fit F N p (q+1) (euler P f - (↑q:K) • f) := by
  induction h with
  | unit =>
    rw [euler_def,int_un,exterior_un,map_zero,map_zero,add_zero,Nat.cast_zero,zero_smul,sub_zero]
    exact .zero
  | @times N p q f x h i =>
    rw [euler_tens P _ h.degree,Nat.cast_add,add_smul]
    have hh := (h.scale_error hp x).add (i.factor x (r:=wt F x + q + 1) (by omega))
    rw [map_sub,map_smul] at hh
    convert hh using 1
    abel
  | @out N p q f x h i =>
    rw [euler_wedge P _ h.degree,Nat.cast_add,add_smul]
    have hh := (h.wedge_error hp x).add (i.differential x (r:=wt F x + q + 1) (by omega))
    rw [map_sub,map_smul] at hh
    convert hh using 1
    abel
  | zero => rw [map_zero,smul_zero,sub_zero];exact .zero
  | add _ _ i j =>
    rw [map_add,smul_add]
    convert i.add j using 1
    abel
  | scale c _ i =>
    rw [map_smul,smul_comm _ c,← smul_sub]
    exact .scale _ i
  | @relax N p q r f h he i =>
    rcases lt_or_eq_of_le he with h₀|rfl
    · have hh := i.relax (Nat.succ_le_succ he)
      have ha := hh.add (Fit.scale (↑q:K) (h.relax h₀))
      rw [sub_add_cancel] at ha
      exact ha.sub (.scale _ (h.relax h₀))
    exact i
end
end Saxton.Log

-- Source: Conjectures/SaxtonComplex.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

variable {w : V → ℕ} {k : ℕ}

theorem diff_stock (w : V → ℕ) (k : ℕ) (L : List V) (h : Degree N p f) :
    diff w (k+1) L (stock L f) = stock L (diff w k L f) := by
  induction L with
  | nil => rfl
  | cons x L i =>
    rw [stock_cons,diff_cons,diff_tens _ _ _ _ (h.stock' L).degree,i,
      stock_tens,wedge_tens,diff_cons,stock_cons, map_sub (stock L),map_smul (stock L),
      stock_tens,stock_wedge,map_add,map_sub,map_smul]
    rw [← Nat.add_assoc,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    abel

theorem diff_square (w : V → ℕ) (k : ℕ) (L : List V) (h : Degree N p f) :
    diff w (k+1) L (diff w k L f) = 0 := by
  induction L with
  | nil => exact h.dd
  | cons x L i =>
    rw [diff_cons w k,map_sub,map_smul,diff_wedge,diff_cons,diff_tens _ _ _ _ (h.diff' w k L).degree,
      i,map_zero,add_zero,stock_tens,wedge_tens,diff_cons,diff_stock _ _ _ h,
      map_sub,map_smul,wedge_twice,smul_zero,sub_zero,wedge_tens]
    rw [← Nat.add_assoc,Nat.cast_add,Nat.cast_one,add_smul,one_smul,smul_neg]
    abel
end
end Saxton.Log

-- Source: Conjectures/SaxtonCartan.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

variable {w : V → ℕ} {k : ℕ}

def mass (w : V → ℕ) (F : Submodule K V) (L : List V) :=
  (L.map fun x => w x * wt F x).sum

omit [Infinite K] in
theorem mass_cons (w : V → ℕ) (F : Submodule K V) (L : List V) (x : V) :
    mass w F (x::L) = w x * wt F x + mass w F L := by simp [mass]

def action (w : V → ℕ) (k : ℕ) (L : List V) (P : V →ₗ[K] V) : Ω K V →ₗ[K] Ω K V :=
  (diff w k L).comp (interior P) + (interior P).comp (diff w k L)

theorem action_def (w : V → ℕ) (k : ℕ) (L : List V) (P : V →ₗ[K] V) (f : Ω K V) :
    action w k L P f = diff w k L (interior P f) + interior P (diff w k L f) := rfl

theorem action_cons (w : V → ℕ) (k : ℕ) (L : List V) (x : V)
    (P : V →ₗ[K] V) (f : Ω K V) :
    action w k (x::L) P f = tens x (action w k L P f) -
      (↑(w x+k):K) • tens (P x) (stock L f) := by
  rw [action_def,diff_cons,diff_cons,stock_interior,map_sub,int_tens,map_smul,
    int_wedge,smul_sub,action_def,map_add]
  abel

theorem Fit.action_error (w : V → ℕ) (k : ℕ) (L : List V)
    (hp : Projection F P) (h : Fit F N p q f) :
    Fit F (N+L.length) p (q+occ F L+1) (action w k L P f -
      ((↑q:K) - ↑(mass w F L + k * occ F L)) • stock L f) := by
  induction L with
  | nil =>
    change Fit F N p (q+0+1) (euler P f - ((↑q:K)-↑(0 + k*0)) • f)
    simpa using h.euler_error hp
  | cons x L i =>
    rw [action_cons,stock_cons,occ_cons,List.length_cons,← Nat.add_assoc,mass_cons]
    have ha := i.factor x (r:=q + (wt F x + occ F L) + 1) (by omega)
    have hb := (h.stock' L).scale_error hp x
    rw [map_sub,map_smul] at ha
    have hc := ha.sub (Fit.scale (↑(w x+k):K) (hb.relax (by omega)))
    rw [smul_sub,smul_smul] at hc
    rw [sub_sub_sub_comm] at hc
    have he : (↑q:K) - ↑(w x * wt F x + mass w F L + k * (wt F x + occ F L)) =
      (↑q:K) - ↑(mass w F L + k * occ F L) - ↑(w x+k) * (↑(wt F x):K) := by push_cast;ring
    rwa [he,sub_smul]
end
end Saxton.Log

-- Source: Conjectures/SaxtonVolume.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def volume : List V → Ω K V
  | [] => un
  | x :: L => wedge x (volume L)

theorem volume_fit (F : Submodule K V) (L : List V) :
    Fit F L.length L.length (occ F L) (volume L) := by
  induction L with
  | nil => exact .unit
  | cons x L i => rw [volume,occ_cons];exact .out x i

theorem wedge_mem (h : x ∈ L) : wedge x (volume L : Ω K V) = 0 := by
  induction L with
  | nil => contradiction
  | cons y L i =>
    rw [volume]
    rcases List.mem_cons.mp h with rfl|h
    · exact wedge_twice _ _
    rw [wedge_swap,i h,map_zero,neg_zero]

theorem volume_twice (P : List V) (hx : x ∈ L) :
    wedge x (stock P (volume L : Ω K V)) = 0 := by
  rw [← stock_wedge,wedge_mem hx,map_zero]

theorem occ_top (K : Type) [Field K] [Module K V] (L : List V) :
    occ (⊤:Submodule K V) L = L.length := by
  induction L with
  | nil => rfl
  | cons x L i => simp [i,wt,Nat.add_comm]

variable [Infinite K]

theorem volume_deriv (L : List V) : exterior (volume L : Ω K V) = 0 := by
  induction L with
  | nil => exact exterior_un
  | cons x L i => rw [volume,exterior_wedge,i,map_zero,neg_zero]

theorem stock_deriv (hs : A ⊆ L) : exterior (stock A (volume L : Ω K V)) = 0 := by
  induction A with
  | nil => exact volume_deriv _
  | cons x A i =>
    rw [stock_cons,exterior_tens _ ((volume_fit ⊥ L).stock' A).line,
      volume_twice _ (hs List.mem_cons_self),i (fun _ h => hs (List.mem_cons_of_mem _ h)),
      map_zero,add_zero]

theorem volume_closed (w : V → ℕ) (k : ℕ) (hs : A ⊆ L) (h : B ⊆ L) :
    diff w k B (stock A (volume L : Ω K V)) = 0 := by
  induction B with
  | nil => exact stock_deriv hs
  | cons x B i =>
    rw [diff_cons,i (fun _ h' => h (List.mem_cons_of_mem _ h')),map_zero,
      ← stock_append,volume_twice _ (h List.mem_cons_self),smul_zero,sub_zero]
end
end Saxton.Log

-- Source: Conjectures/SaxtonCentral.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable [Infinite K]

def central (L A : List V) : Ω K V := interior LinearMap.id (stock A (volume L))

theorem central_closed (w : V → ℕ) (hs : A ⊆ L)
    (hw : mass w (⊤ : Submodule K V) L = L.length + A.length) :
    diff w 0 L (central L A : Ω K V) = 0 := by
  let T : Submodule K V := ⊤
  have hp : Projection T LinearMap.id := ⟨fun _ => Submodule.mem_top,fun _ _ => rfl⟩
  have hf := (volume_fit (⊤:Submodule K V) L).stock' A
  rw [occ_top,occ_top] at hf
  have he := hf.action_error w 0 L hp
  rw [hw,zero_mul,add_zero,sub_self,zero_smul,sub_zero,action_def,volume_closed w 0 hs
    (List.Subset.refl _),map_zero,add_zero,occ_top] at he
  exact he.none (Or.inr (by omega))

omit [Infinite K] in
theorem central_order (h : Fit F L.length L.length q (volume L)) :
    Fit F (L.length + A.length) (L.length - 1) (q + occ F A) (central L A) :=
  (h.stock' A).contract (P:=LinearMap.id) (fun _ h => h)
end
end Saxton.Log

-- Source: Conjectures/SaxtonCut.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def cut (x : V) (b : Pt K V) : V →ₗ[K] V := LinearMap.id - b.smulRight x

theorem cut_apply (x : V) (b : Pt K V) (y : V) : cut x b y = y - b y • x := rfl

theorem cut_self (h : b x = 1) : cut x b x = 0 := by simp [cut_apply,h]

theorem cut_comp (b : Pt K V) (ht : b x = 1) (t : Pt K V) : (cut x b).comp (cut x t) = cut x b := by
  ext v
  change cut x b (v - t v • x) = _
  rw [map_sub,map_smul,cut_self ht,smul_zero,sub_zero]

theorem cut_diff (x y : V) (b : Pt K V) (f : Ω K V) :
    tens y f = tens (cut x b y) f + b y • tens x f := by
  conv_lhs => rw [show y = cut x b y + b y • x by rw [cut_apply,sub_add_cancel]]
  rw [tens_add,tens_smul]

theorem cut_wedge (x y : V) (b : Pt K V) (f : Ω K V) :
    wedge y f = wedge (cut x b y) f + b y • wedge x f := by
  conv_lhs => rw [show y = cut x b y + b y • x by rw [cut_apply,sub_add_cancel]]
  rw [wedge_add,wedge_smul]

def Adapt (x : V) (b : Pt K V) (F : Submodule K V) :=
  ∀ v ∈ F, b v ≠ 0 → x ∈ F

theorem Adapt.preserves (h : Adapt x b F) (v : V) (hv : v ∈ F) : cut x b v ∈ F := by
  rw [cut_apply]
  apply F.sub_mem hv
  by_cases hh : b v = 0
  · simp [hh]
  exact F.smul_mem _ (h v hv hh)

theorem Adapt.count (h : Adapt x b F) {v : V} (hv : b v ≠ 0) : wt F v ≤ wt F x :=
  wt_mono fun h' => h v h' hv

theorem adapt_bot (x : V) (b : Pt K V) : Adapt x b ⊥ := by simp [Adapt]
end
end Saxton.Log

-- Source: Conjectures/SaxtonRemoval.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

theorem Fit.rem (ha : Adapt x b F) (h : Fit F N p q f) :
    Fit F (N-1) (p-1) (q - wt F x) (remove b f) := by
  induction h with
  | unit => rw [rem_un];exact .zero
  | @times N p q f v hf ih =>
    rw [rem_tens]
    by_cases hn : N = 0
    · by_cases hp : p = 0
      · rw [hf.rem_zero _ hp,map_zero];exact .zero
      rw [hf.none (by omega),map_zero,map_zero];exact .zero
    rw [Nat.succ_sub_one,show N = N-1+1 by omega]
    exact ih.factor v (by omega)
  | @out N p q f v hf ih =>
    rw [rem_wedge,Nat.succ_sub_one,Nat.succ_sub_one]
    apply Fit.sub
    · by_cases hv : b v = 0
      · rw [hv,zero_smul];exact .zero
      exact Fit.scale _ (hf.relax (by have := ha.count hv;omega))
    by_cases hp : p = 0
    · rw [hf.rem_zero _ hp,map_zero];exact .zero
    by_cases hn : N = 0
    · rw [hf.none (by omega),map_zero,map_zero];exact .zero
    have hi := ih.differential v (r:=wt F v + q - wt F x) (by omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ N by omega),Nat.sub_add_cancel (show 1 ≤ p by omega)] at hi
  | zero => rw [map_zero];exact .zero
  | add _ _ i j => rw [map_add];exact i.add j
  | scale c _ i => rw [map_smul];exact .scale c i
  | relax _ le i => exact i.relax (Nat.sub_le_sub_right le _)

def residue (x : V) (b : Pt K V) : Ω K V →ₗ[K] Ω K V :=
  (project (cut x b)).comp (remove b)

theorem residue_def (x : V) (b : Pt K V) (f : Ω K V) :
    residue x b f = project (cut x b) (remove b f) := rfl

theorem Fit.res (ha : Adapt x b F) (h : Fit F N p q f) :
    Fit F (N-1) (p-1) (q - wt F x) (residue x b f) :=
  (Fit.rem ha h).map ha.preserves
end
end Saxton.Log

-- Source: Conjectures/SaxtonRemainder.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def extra (x : V) (b : Pt K V) : Ω K V →ₗ[K] Ω K V :=
  LinearMap.id - project (cut x b) - (wedge x).comp (residue x b)

theorem extra_def (x : V) (b : Pt K V) (f : Ω K V) :
    extra x b f = f - project (cut x b) f - wedge x (residue x b f) := rfl

theorem extra_tens (x y : V) (b : Pt K V) (f : Ω K V) :
    extra x b (tens y f) = tens (cut x b y) (extra x b f) + b y • tens x f := by
  simp only [extra_def,residue_def,rem_tens,project_tens,wedge_tens,map_sub]
  conv_lhs => lhs;lhs;rw [cut_diff x y b]
  abel

theorem extra_wedge (x y : V) (b : Pt K V) (f : Ω K V) :
    extra x b (wedge y f) = wedge y (extra x b f) := by
  simp only [extra_def,residue_def,rem_wedge,project_wedge,map_sub,map_smul]
  rw [wedge_swap x (cut x b y)]
  rw [cut_wedge x y b (project (cut x b) f),cut_wedge x y b (wedge x _),
    wedge_twice,smul_zero]
  abel

theorem extra_un (x : V) (b : Pt K V) : extra x b un = 0 := by
  rw [extra_def,project_un,residue_def,rem_un,map_zero,map_zero,sub_self,sub_zero]

theorem kill_tens (h : b x = 1) (f : Ω K V) : project (cut x b) (tens x f) = 0 := by
  rw [project_tens,cut_self h,tens_zero]

theorem kill_wedge (h : b x = 1) (f : Ω K V) : project (cut x b) (wedge x f) = 0 := by
  rw [project_wedge,cut_self h,wedge_zero]

theorem res_tens (h : b x = 1) (f : Ω K V) : residue x b (tens x f) = 0 := by
  rw [residue_def,rem_tens,kill_tens h]

theorem extra_self (h : b x = 1) (f : Ω K V) : extra x b (tens x f) = tens x f := by
  rw [extra_def,kill_tens h,res_tens h,map_zero,sub_zero,sub_zero]
end
end Saxton.Log

-- Source: Conjectures/SaxtonDivide.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

theorem Fit.divide (ha : Adapt x b F) (h : Fit F N p q f) :
    ∃ g, Fit F (N-1) p (q - wt F x) g ∧ (N = 0 → g = 0) ∧ extra x b f = tens x g := by
  induction h with
  | unit => exact ⟨0,.zero,fun _ => rfl,by rw [extra_un,map_zero]⟩
  | @times N p q f v hf ih =>
    obtain ⟨g,hg,h₀,he⟩ := ih
    refine ⟨tens (cut x b v) g + b v • f,?_,by simp,?_⟩
    · rw [Nat.succ_sub_one]
      apply Fit.add
      · by_cases hn : N = 0
        · rw [h₀ hn,map_zero];exact .zero
        have hm := wt_mono (ha.preserves v)
        have hh := hg.factor (cut x b v) (r:=wt F v + q - wt F x) (by omega)
        rwa [Nat.sub_add_cancel (show 1 ≤ N by omega)] at hh
      by_cases hv : b v = 0
      · rw [hv,zero_smul];exact .zero
      exact .scale _ (hf.relax (by have := ha.count hv;omega))
    · rw [extra_tens,he,tens_comm (cut x b v) x,map_add,map_smul]
  | @out N p q f v hf ih =>
    obtain ⟨g,hg,h₀,he⟩ := ih
    refine ⟨wedge v g,?_,by simp,by rw [extra_wedge,he,wedge_tens]⟩
    rw [Nat.succ_sub_one]
    by_cases hn : N = 0
    · rw [h₀ hn,map_zero];exact .zero
    have hh := hg.differential v (r:=wt F v + q - wt F x) (by omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ N by omega)] at hh
  | zero => exact ⟨0,.zero,fun _ => rfl,by rw [map_zero,map_zero]⟩
  | add _ _ i j =>
    obtain ⟨g,hg,h₀,he⟩ := i
    obtain ⟨g',hg',h₀',he'⟩ := j
    exact ⟨g+g',hg.add hg',fun h => by rw [h₀ h,h₀' h,add_zero],
        by rw [map_add,he,he',map_add]⟩
  | scale c _ i =>
    obtain ⟨g,hg,h₀,he⟩ := i
    exact ⟨c • g,.scale _ hg,fun h => by rw [h₀ h,smul_zero],
      by rw [map_smul,he,map_smul]⟩
  | relax _ le i =>
    obtain ⟨g,hg,h₀,he⟩ := i
    exact ⟨g,hg.relax (Nat.sub_le_sub_right le _),h₀,he⟩

end
end Saxton.Log

-- Source: Conjectures/SaxtonFlags.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
/-- Augmented cochains. Only nondecreasing lists of the specified
length are tested. Allowing repeated entries simplifies insertion maps. -/
def cob {A M : Type} [AddCommGroup M] (f : List A → M) : List A → M
  | [] => 0
  | s :: l => f l - cob (fun u => f (s :: u)) l

section
variable {A M N : Type} [AddCommGroup M] [AddCommGroup N]

@[simp] theorem cob_nil (f : List A → M) : cob f [] = 0 := rfl

theorem cob_cons (f : List A → M) (s : A) (l : List A) :
    cob f (s :: l) = f l - cob (fun u => f (s :: u)) l := rfl

theorem cob_map (f : List A → M) (p : M →+ N) (l : List A) :
    cob (fun u => p (f u)) l = p (cob f l) := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih => rw [cob_cons,cob_cons, map_sub];rw [← ih (fun u => f (a::u))]

theorem cob_sub (f g : List A → M) (l : List A) :
    cob (f-g) l = cob f l - cob g l := by
  induction l generalizing f g with
  | nil => simp
  | cons a l ih =>
    rw [cob_cons,cob_cons,cob_cons]
    have h := ih (fun u => f (a::u)) (fun u => g (a::u))
    change f l - g l - cob ((fun u => f (a::u)) - (fun u => g (a::u))) l = _
    rw [h];abel

theorem cob_cob (f : List A → M) (l : List A) : cob (cob f) l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [cob_cons]
    have he : (fun u => cob f (a::u)) = f - cob (fun u => f (a::u)) := rfl
    rw [he,cob_sub,ih,sub_zero,sub_self]
end
variable {K M A : Type} [Field K] [AddCommGroup M] [Module K M] [Preorder A]
  {W : A → Submodule K M} {s : A} {l : List A} {f g : List A → M} {n : ℕ}

def Flag (n : ℕ) (l : List A) := l.length = n ∧ l.Pairwise (· ≤ ·)

theorem Flag.head (h : Flag (n+1) (s::l)) : (∀ a ∈ l, s ≤ a) ∧ Flag n l := by
  simpa [Flag,List.pairwise_cons,and_left_comm,and_assoc] using h

theorem Flag.cons (h : Flag n l) (hs : ∀ a ∈ l, s ≤ a) : Flag (n+1) (s::l) :=
  ⟨by simp [h.1],List.pairwise_cons.mpr ⟨hs,h.2⟩⟩

omit [Preorder A]
def ideal (W : A → Submodule K M) : List A → Submodule K M
  | [] => ⊥
  | s::l => W s ⊔ ideal W l

theorem summand (W : A → Submodule K M) (h : s ∈ l) : W s ≤ ideal W l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [ideal]
    rcases List.mem_cons.mp h with rfl|h
    · exact le_sup_left
    exact (ih h).trans le_sup_right

theorem ideal_le {U : Submodule K M} (h : ∀ s ∈ l, W s ≤ U) : ideal W l ≤ U := by
  induction l with
  | nil => exact bot_le
  | cons s l ih =>
    rw [ideal]
    exact sup_le (h _ (by simp)) (ih fun a ha => h _ (List.mem_cons_of_mem _ ha))
end
end Saxton.Log

-- Source: Conjectures/SaxtonCochain.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K M A : Type} [Field K] [AddCommGroup M] [Module K M] [Preorder A]
  {W : A → Submodule K M} {s : A} {l : List A} {f g : List A → M} {n : ℕ}

variable {U : Submodule K M}

def On (U : Submodule K M) (n : ℕ) (f : List A → M) :=
  ∀ l, Flag n l → f l ∈ U

def Local (W : A → Submodule K M) (n : ℕ) (f : List A → M) :=
  ∀ l, Flag n l → f l ∈ ideal W l

theorem cob_mem (h : Flag (n+1) l)
    (hh : ∀ r, Flag n r → r ⊆ l → f r ∈ U) : cob f l ∈ U := by
  induction n generalizing f l with
  | zero =>
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp h.1
    rw [cob_cons,cob_nil,sub_zero]
    exact hh [] (by simp [Flag]) (by simp)
  | succ n ih =>
    cases l with
    | nil => simp [Flag] at h
    | cons a l =>
      obtain ⟨ha,hl⟩ := h.head
      rw [cob_cons]
      refine U.sub_mem (hh _ hl (List.subset_cons_of_subset _ (List.Subset.refl _))) ?_
      apply ih hl
      intro r hr hs
      exact hh _ (hr.cons fun x hx => ha _ (hs hx)) (List.cons_subset_cons a hs)

theorem Local.step (h : Local W n f) : Local W (n+1) (cob f) := by
  intro l hl
  refine cob_mem hl fun r hr hs => ?_
  exact ideal_le (fun _ hx => summand W (hs hx)) (h r hr)

theorem On.step (h : On U n f) : On U (n+1) (cob f) :=
  fun _ hl => cob_mem hl fun _ hr _ => h _ hr

theorem On.sub (h : On U n f) (h' : On U n g) : On U n (f - g) :=
  fun _ hl => U.sub_mem (h _ hl) (h' _ hl)

theorem Local.sub (h : Local W n f) (h' : Local W n g) : Local W n (f - g) :=
  fun _ hl => (ideal W _).sub_mem (h _ hl) (h' _ hl)

theorem Local.change (h : Local W (n+1) (cob f)) (hg : Local W n g) :
    Local W (n+1) (cob (f-g)) := by
  intro l hl
  rw [cob_sub]
  exact (ideal W _).sub_mem (h _ hl) (hg.step _ hl)

theorem Local.correct (h : Local W n (cob f)) (g : List A → M) :
    Local W n (cob (f-cob g)) := by
  intro l hl
  rw [cob_sub,cob_cob,sub_zero]
  exact h _ hl
end
end Saxton.Log

-- Source: Conjectures/SaxtonPrism.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {A M : Type} [AddCommGroup M] (u : A → A)

def pull (f : List A → M) := fun l : List A => f (l.map u)

def prism (f : List A → M) : List A → M
  | [] => 0
  | a::l => f (a :: u a :: l.map u) - prism (fun s => f (a::s)) l

theorem cob_pull (f : List A → M) (l : List A) : cob (pull u f) l = cob f (l.map u) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [cob_cons,List.map_cons,cob_cons]
    exact congrArg (f (l.map u) - ·) (ih fun s => f (u a::s))

theorem prism_sub (f g : List A → M) (l : List A) :
    prism u (f-g) l = prism u f l - prism u g l := by
  induction l generalizing f g with
  | nil => simp [prism]
  | cons a l ih =>
    rw [prism,prism,prism]
    have he : (fun s => (f-g) (a::s)) = (fun s => f (a::s)) - (fun s => g (a::s)) := rfl
    rw [he,ih,Pi.sub_apply]; abel

theorem prism_boundary (f : List A → M) (l : List A) :
    cob (prism u f) l + prism u (cob f) l = f (l.map u) - f l := by
  induction l generalizing f with
  | nil => simp [prism]
  | cons a l ih =>
    rw [cob_cons,prism]
    let g : List A → M := fun t => f (a::t)
    have he : (fun t => prism u f (a::t)) =
        pull u (fun t => g (u a::t)) - prism u g := rfl
    have hd : (fun t => cob f (a::t)) = f - cob g := rfl
    rw [he,cob_sub,cob_pull,hd,prism_sub,cob_cons,cob_cons,List.map_cons]
    change _ - (_ - cob (prism u g) l) +
      (f _ - (g (l.map u) - _) - (_ - prism u (cob g) l)) = _ - g l
    rw [eq_sub_of_add_eq (ih g)];abel
end
end Saxton.Log

-- Source: Conjectures/SaxtonSlide.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K M A : Type} [Field K] [AddCommGroup M] [Module K M] [Preorder A]
  {W : A → Submodule K M} {s : A} {l : List A} {f g : List A → M} {n : ℕ}

variable {u : A → A} {U : Submodule K M}

theorem Flag.shift (h : Flag n l) (hu : Monotone u) : Flag n (l.map u) :=
  ⟨by simp [h.1],List.pairwise_map.mpr (h.2.imp fun h => hu h)⟩

theorem prism_mem (hu : Monotone u) (hu' : ∀ s, s ≤ u s) (hl : Flag n l)
    (hh : ∀ r, Flag (n+1) r → (∀ z ∈ r, z ∈ l ∨ z ∈ l.map u) → f r ∈ U) :
    prism u f l ∈ U := by
  induction l generalizing n f with
  | nil => exact U.zero_mem
  | cons s l ih =>
    cases n with
    | zero => simp [Flag] at hl
    | succ n =>
      have he := (hl.shift hu)
      rw [List.map_cons] at he
      obtain ⟨hs,ht⟩ := hl.head
      have ha (x) (hx : x ∈ l.map u) : s ≤ x := by
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        exact (hs y hy).trans (hu' _)
      rw [prism]
      apply U.sub_mem
      · refine hh _ (he.cons ?_) ?_
        · intro x hx
          rcases List.mem_cons.mp hx with rfl|hx
          · exact hu' _
          exact ha x hx
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact Or.inl (by simp)
        exact Or.inr (by simpa only [List.map_cons] using hx)
      · apply ih ht
        intro r hr h
        refine hh _ (hr.cons ?_) ?_
        · exact fun x hx => (h x hx).elim (hs x) (ha x)
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact Or.inl (by simp)
        exact (h x hx).imp (List.mem_cons_of_mem _) (by rw [List.map_cons];exact List.mem_cons_of_mem _)

theorem On.prism_mem' (hu : Monotone u) (hu' : ∀ s, s ≤ u s)
    (h : On U (n+1) f) : On U n (prism u f) :=
  fun _ hl => prism_mem hu hu' hl fun _ hr _ => h _ hr
end
end Saxton.Log

-- Source: Conjectures/SaxtonCorrection.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K M A : Type} [Field K] [AddCommGroup M] [Module K M] [Preorder A]
  {W : A → Submodule K M} {s : A} {l : List A} {f g : List A → M} {n : ℕ}

variable {U G B : Submodule K M}

def answer (U G : Submodule K M) (W : A → Submodule K M) (n : ℕ) (f : List A → M) :=
  ∃ g, On U (n-1) g ∧ ∃ a ∈ G, (0 < n → a = 0) ∧
    ∀ l, Flag n l → f l - cob g l - a ∈ ideal W l

theorem zero_on (U : Submodule K M) (n : ℕ) : On U n (0 : List A → M) :=
  fun _ _ => U.zero_mem

theorem answer.of_local (hl : Local W n f) : answer U G W n f := by
  refine ⟨0,zero_on _ _,0,G.zero_mem,fun _ => rfl,?_⟩
  intro l hh
  have h₀ : cob (0:List A → M) l = 0 := by
    simpa using (cob_sub (0:List A → M) 0 l)
  simpa [h₀] using hl l hh

omit [Preorder A] in
theorem cob_add (f g : List A → M) (l : List A) :
    cob (f+g) l = cob f l + cob g l := by
  exact eq_add_of_sub_eq (by simpa using (cob_sub (f+g) g l).symm)

theorem answer.lift (hg : On U (n-1) g) {a : M} (ha : a ∈ G) (hn : 0 < n → a = 0)
    (hf : Local W (n+1) (cob f)) (hG : ∀ s, G ≤ W s)
    (hc : ∀ l, Flag n l → f l - cob g l - a ∈ ideal W l ⊔ B)
    (step : ∀ b, On B n b → Local W (n+1) (cob b) → answer U G W n b) :
    answer U G W n f := by
  have he (l : List A) : ∃ b ∈ B, Flag n l → f l - cob g l - a - b ∈ ideal W l := by
    by_cases hl : Flag n l
    · obtain ⟨x,hx,b,hb,h⟩ := Submodule.mem_sup.mp (hc l hl)
      exact ⟨b,hb,fun _ => by rwa [← h,add_sub_cancel_right]⟩
    exact ⟨0,B.zero_mem,fun h => (hl h).elim⟩
  choose b hb he using he
  have hl : Local W n (f - cob g - (fun _ => a) - b) := he
  have hx : Local W (n+1) (cob (fun _ => a)) := by
    intro l h
    cases l with
    | nil => simp [Flag] at h
    | cons s l =>
      refine cob_mem h fun r _ _ => ?_
      exact summand W (List.mem_cons_self) (hG s ha)
  have h₁ : Local W (n+1) (cob (f - cob g - fun _ => a)) := by
    intro l h
    rw [cob_sub]
    exact (ideal W l).sub_mem (hf.correct g l h) (hx _ h)
  have hh := h₁.change hl
  have hb' : Local W (n+1) (cob b) := by
    simpa only [sub_sub_cancel] using hh
  obtain ⟨g',hg',a',ha',hn',hc'⟩ := step b (fun l _ => hb l) hb'
  refine ⟨g+g',fun l h => U.add_mem (hg _ h) (hg' _ h),a+a',G.add_mem ha ha',
    fun h => by rw [hn h,hn' h,add_zero],?_⟩
  intro l h
  rw [cob_add]
  convert (ideal W l).add_mem (he l h) (hc' l h) using 1
  abel
end
end Saxton.Log

-- Source: Conjectures/SaxtonCone.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K M A : Type} [Field K] [AddCommGroup M] [Module K M] [Preorder A]
  {W : A → Submodule K M} {s : A} {l : List A} {f g : List A → M} {n : ℕ}

variable {U B G : Submodule K M} {u : A → A} {a : M}

theorem slide_to (hu : Monotone u) (hu' : ∀ s, s ≤ u s)
    (hshift : ∀ s, W (u s) ≤ W s ⊔ B)
    (hf : On U n f) (hc : Local W (n+1) (cob f))
    (hg : On U (n-1) g)
    (hp : ∀ l, Flag n l → f (l.map u) - cob g l - a ∈ ideal W l ⊔ B) :
    ∃ g', On U (n-1) g' ∧ ∀ l, Flag n l → f l - cob g' l - a ∈ ideal W l ⊔ B := by
  have h : On U (n-1) (prism u f) := by
    cases n with
    | zero =>
      intro l hl
      have he := List.eq_nil_of_length_eq_zero hl.1
      rw [he,prism]; exact U.zero_mem
    | succ n => exact On.prism_mem' hu hu' hf
  refine ⟨g - prism u f,hg.sub h,?_⟩
  intro l hl
  have hh : prism u (cob f) l ∈ ideal W l ⊔ B := by
    refine prism_mem hu hu' hl fun r hr hs => ideal_le ?_ (hc r hr)
    intro z hz
    rcases hs z hz with h₁|h₂
    · exact (summand W h₁).trans le_sup_left
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h₂
    exact (hshift y).trans (sup_le_sup (summand W hy) le_rfl)
  rw [cob_sub,eq_sub_of_add_eq (prism_boundary u f l)]
  convert (ideal W l ⊔ B : Submodule K M).sub_mem (hp l hl) hh using 1
  abel

theorem cone_to (hu : Monotone u) (hu' : ∀ s, s ≤ u s) (ha : ∀ z, s ≤ u z)
    (hshift : ∀ z, W (u z) ≤ W z ⊔ B) (hs : W s ≤ B)
    (hf : On U n f) (hc : Local W (n+1) (cob f)) :
    ∃ g, On U (n-1) g ∧ ∀ l, Flag n l → f l - cob g l - 0 ∈ ideal W l ⊔ B := by
  cases n with
  | zero =>
    refine ⟨0,zero_on _ _,?_⟩
    intro l hl
    obtain rfl := List.eq_nil_of_length_eq_zero hl.1
    have h := hc [s] (by simp [Flag])
    simp [cob_cons,ideal] at h ⊢
    exact hs h
  | succ n =>
    let g := fun l : List A => f (s :: l.map u)
    have h (l) (hl : Flag (n+1) l) : Flag (n+1+1) (s :: l.map u) :=
      (hl.shift hu).cons fun x hx => by obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx;exact ha y
    have hg : On U n g := by
      intro l hl
      exact hf _ ((hl.shift hu).cons fun x hx => by
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx;exact ha y)
    apply slide_to hu hu' hshift hf hc hg
    intro l hl
    have he := hc _ (h _ hl)
    rw [cob_cons,ideal] at he
    change _ - cob (pull u (fun l => f (s::l))) l - 0 ∈ _
    rw [sub_zero,cob_pull]
    refine (sup_le (hs.trans le_sup_right) (ideal_le ?_)) he
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (hshift y).trans (sup_le_sup (summand W hy) le_rfl)
end
end Saxton.Log

-- Source: Conjectures/SaxtonFlats.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

def flat (K : Type) [Field K] [Module K V] (a : E → V) (s : Finset E) :=
  Submodule.span K (a '' (s : Set E))

def regularAt (K : Type) [Field K] [Module K V] (a : E → V) (L : List V) (p : ℕ)
    (s : Finset E) := forms (flat K a s) L.length p (occ (flat K a s) L)

def valid (a : E → V) (L : List V) : Prop :=
  ∀ v ∈ L, v ≠ 0 ∧ v ∈ Set.range a

omit [DecidableEq E] in
theorem mem_flat (K : Type) [Field K] [Module K V] (h : i ∈ s) (a : E → V) :
    a i ∈ flat K a s := Submodule.subset_span ⟨i,h,rfl⟩

omit [DecidableEq E] in
theorem flat_mono {r : Finset E} (h : r ⊆ s) : flat K a r ≤ flat K a s :=
  Submodule.span_mono (Set.image_mono (show (r:Set E) ⊆ s from h))

theorem flat_insert (v : V) (hv : v ∈ flat K a (insert i s))
    (hi : a i = x) (b : Pt K V) (hb : b x = 1) (ha : Adapt x b (flat K a s)) :
    cut x b v ∈ flat K a s := by
  have hl : flat K a (insert i s) ≤ (flat K a s).comap (cut x b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    change j ∈ insert i s at hj
    change cut x b (a j) ∈ flat K a s
    rcases mem_insert.mp hj with rfl|h
    · rw [hi,cut_self hb];exact Submodule.zero_mem _
    exact ha.preserves _ (mem_flat K h _)
  exact hl hv

omit [DecidableEq E] in
theorem adapt_flag (a : E → V) (h : l.Pairwise (· ≤ ·)) (hx : x ≠ 0) :
    ∃ b : Pt K V, b x = 1 ∧ ∀ s ∈ l, Adapt x b (flat K a s) := by
  induction l with
  | nil =>
    obtain ⟨b,hb,_⟩ := separate (F:=(⊥:Submodule K V)) (x:=x) (by simpa using hx)
    exact ⟨b,hb,by simp⟩
  | cons s l ih =>
    obtain ⟨hs,hl⟩ := List.pairwise_cons.mp h
    by_cases hall : ∀ r ∈ l, x ∈ flat K a r
    · by_cases he : x ∈ flat K a s
      · obtain ⟨b,hb,_⟩ := ih hl
        refine ⟨b,hb,?_⟩
        intro r hr _ _ _
        rcases List.mem_cons.mp hr with rfl|hr
        · exact he
        exact hall _ hr
      obtain ⟨b,hb,h₀⟩ := separate he
      refine ⟨b,hb,?_⟩
      intro r hr v hv hn
      rcases List.mem_cons.mp hr with rfl|hr
      · exact (hn (h₀ v hv)).elim
      exact hall _ hr
    push Not at hall
    obtain ⟨r,hr,he⟩ := hall
    obtain ⟨b,hb,ha⟩ := ih hl
    refine ⟨b,hb,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact fun v hv hn => (he (ha _ hr v (flat_mono (hs _ hr) hv) hn)).elim
    exact ha _ hw
end
end Saxton.Log

-- Source: Conjectures/SaxtonParts.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

def xpart (K : Type) [Field K] [Module K V] (x : V) (N p : ℕ) :=
  (space K V N p).map (tens x)

def wpart (K : Type) [Field K] [Module K V] (x : V) (N p : ℕ) : Submodule K (Ω K V) :=
  if p = 0 then ⊥ else (space K V N (p-1)).map (wedge x)

def both (K : Type) [Field K] [Module K V] (x : V) (N p : ℕ) :=
  xpart K x N p ⊔ wpart K x N p

theorem both_le : both K x N p ≤ space K V (N+1) p := by
  apply sup_le
  · rintro _ ⟨f,hf,rfl⟩
    exact (Fit.times x (mem_forms.mp hf)).degree
  cases p with
  | zero => simp [wpart]
  | succ p =>
    rw [wpart,if_neg (by omega),Nat.succ_sub_one]
    rintro _ ⟨f,hf,rfl⟩
    exact (Fit.out x (mem_forms.mp hf)).degree

theorem w_mem (h : Degree N p f) : wedge x f ∈ both K x N (p+1) := by
  apply Submodule.mem_sup_right
  rw [wpart,if_neg (by omega),Nat.succ_sub_one]
  exact ⟨f,h,rfl⟩

theorem both_iff (hb : b x = 1) :
    f ∈ both K x N p ↔ Degree (N+1) p f ∧ project (cut x b) f = 0 := by
  constructor
  · intro h
    refine ⟨both_le h,?_⟩
    obtain ⟨_,⟨u,_,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add,kill_tens hb,zero_add]
    unfold wpart at hv
    split at hv
    · rw [show v = 0 by simpa using hv,map_zero]
    obtain ⟨g,_,rfl⟩ := hv
    exact kill_wedge hb g
  rintro ⟨hf,h₀⟩
  obtain ⟨g,hg,_,he⟩ := hf.divide (adapt_bot x b)
  rw [extra_def,h₀,sub_zero] at he
  refine Submodule.mem_sup.mpr ⟨_,⟨g,hg.degree,rfl⟩,_,?_,(eq_sub_iff_add_eq.mp he.symm)⟩
  rw [wpart]
  split
  · next h => rw [residue_def,hf.rem_zero b h,map_zero,map_zero];exact Submodule.zero_mem _
  · exact ⟨_,(hf.res (adapt_bot x b)).degree,rfl⟩

theorem project_idem (hb : b x = 1) (f : Ω K V) :
    project (cut x b) (project (cut x b) f) = project (cut x b) f := by
  rw [project_comp,cut_comp _ hb]

theorem left_over (hb : b x = 1) (hf : Degree (N+1) p f) :
    f - project (cut x b) f ∈ both K x N p := by
  rw [both_iff hb]
  exact ⟨hf.sub (Degree.map' _ hf),by rw [map_sub,project_idem hb,sub_self]⟩
end
end Saxton.Log

-- Source: Conjectures/SaxtonLocations.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

theorem Fit.killed (hf : Fit F N p q f) (h : ∀ v ∈ F, P v = 0)
    (hq : 0 < q) : project P f = 0 := by
  induction hf with
  | unit => omega
  | times v _ ih =>
    rw [project_tens]
    by_cases hv : v ∈ F
    · rw [h v hv,tens_zero]
    rw [wt_out hv] at hq
    rw [ih (by omega),map_zero]
  | out v _ ih =>
    rw [project_wedge]
    by_cases hv : v ∈ F
    · rw [h v hv,wedge_zero]
    rw [wt_out hv] at hq
    rw [ih (by omega),map_zero]
  | zero => rw [map_zero]
  | add _ _ i j => rw [map_add,i hq,j hq,add_zero]
  | scale c _ i => rw [map_smul,i hq,smul_zero]
  | relax _ _ i => exact i (by omega)

theorem occ_mono (h : F ≤ G) (L : List V) : occ F L ≤ occ G L := by
  induction L with
  | nil => exact le_rfl
  | cons v L ih =>
    rw [occ_cons,occ_cons]
    exact Nat.add_le_add (wt_mono fun hv => h hv) ih

theorem occ_map (P : V →ₗ[K] V) (h : ∀ v, v ∈ F ↔ P v ∈ G) (L : List V) :
    occ G (L.map P) = occ F L := by
  induction L with
  | nil => rfl
  | cons v L ih => simp [ih,wt,h]

theorem occ_ne (h : occ F L = 0) (hx : x ∈ L) : x ∉ F := by
  induction L with
  | nil => contradiction
  | cons v L ih =>
    rw [occ_cons] at h
    rcases List.mem_cons.mp hx with rfl|he
    · intro hh;rw [wt_mem hh] at h;omega
    exact ih (by omega) he

omit [DecidableEq E] in
theorem flat_map (P : V →ₗ[K] V) (a : E → V) (s : Finset E) :
    (flat K a s).map P = flat K (P ∘ a) s := by
  rw [flat,flat,Submodule.map_span,Set.image_image];rfl

omit [DecidableEq E] in
theorem flat_line (hi : a i = x) (hb : b x = 1) :
    ∀ v ∈ flat K a {i}, cut x b v = 0 := by
  have hl : flat K a {i} ≤ LinearMap.ker (cut x b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    have hh : j = i := by simpa using hj
    change cut x b (a j) = 0
    rw [hh,hi,cut_self hb]
  exact fun _ hv => hl hv

theorem projected_flat (hi : a i = x) (hb : b x = 1) (s : Finset E) :
    (flat K a (insert i s)).map (cut x b) = flat K (cut x b ∘ a) s := by
  rw [flat_map]
  simp [flat,Set.image_insert_eq,hi,cut_self hb]
end
end Saxton.Log

-- Source: Conjectures/SaxtonProjectFlat.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

theorem project_test (hi : a i = x) (hb : b x = 1) (s : Finset E) (v : V) :
    v ∈ flat K a (insert i s) ↔ cut x b v ∈ flat K (cut x b ∘ a) s := by
  rw [← projected_flat hi hb]
  refine ⟨fun hv => Submodule.mem_map_of_mem hv,?_⟩
  rintro ⟨w,hw,he⟩
  have hx : x ∈ flat K a (insert i s) := hi ▸ mem_flat K (mem_insert_self i s) a
  rw [cut_apply,cut_apply] at he
  have h := (flat K a (insert i s)).sub_mem hw ((flat K a _).smul_mem (b w) hx)
  rw [he] at h
  simpa using (flat K a _).add_mem h ((flat K a _).smul_mem (b v) hx)

theorem project_count (hi : a i = x) (hb : b x = 1) (s : Finset E) (L : List V) :
    occ (flat K (cut x b ∘ a) s) (L.map (cut x b)) = occ (flat K a (insert i s)) L :=
  occ_map _ (project_test hi hb s) _

omit [DecidableEq E] in
theorem project_valid (hi : a i = x) (b : Pt K V) (h : valid a L)
    (h₀ : occ (flat K a {i}) L = 0) :
    valid (cut x b ∘ a) (L.map (cut x b)) := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  obtain ⟨_,j,rfl⟩ := h _ hv
  refine ⟨fun he => occ_ne h₀ hv ?_,j,rfl⟩
  rw [cut_apply,sub_eq_zero] at he
  rw [he]
  exact (flat K a _).smul_mem _ (hi ▸ mem_flat K (mem_singleton_self i) a)

theorem single_adapt (hx : x ≠ 0) (F : Submodule K V) :
    ∃ b : Pt K V, b x = 1 ∧ Adapt x b F := by
  by_cases h : x ∈ F
  · obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one K hx
    exact ⟨b,hb,fun _ _ _ => h⟩
  obtain ⟨b,hb,h₀⟩ := separate h
  exact ⟨b,hb,fun y hy hn => (hn (h₀ y hy)).elim⟩
end
end Saxton.Log

-- Source: Conjectures/SaxtonBeta.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

omit [DecidableEq E] in
theorem reg_le : regularAt K a L p s ≤ space K V L.length p :=
  forms_le _ _ _ _

theorem reg_shift (hi : a i = x) (hx : x ≠ 0) (s : Finset E) :
    regularAt K a (x::L) p (insert i s) ≤ regularAt K a (x::L) p s ⊔ both K x L.length p := by
  intro f hf
  obtain ⟨b,hb,ha⟩ := single_adapt hx (flat K a s)
  have h₀ := left_over hb (show Degree (L.length+1) p f from reg_le hf)
  refine Submodule.mem_sup.mpr ⟨project (cut x b) f,?_,_,h₀,by abel⟩
  apply mem_forms.mpr
  have hv := (mem_forms.mp hf).map
    (fun v h => flat_insert v h hi b hb ha)
  exact hv.relax (occ_mono (flat_mono (subset_insert _ _)) _)

omit [DecidableEq E] in
theorem reg_cone (hi : a i = x) (hx : x ≠ 0) :
    regularAt K a (x::L) p {i} ≤ both K x L.length p := by
  intro f hf
  obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one K hx
  rw [both_iff hb]
  refine ⟨reg_le hf,(mem_forms.mp hf).killed (flat_line hi hb) ?_⟩
  have hm : x ∈ flat K a {i} := hi ▸ mem_flat K (mem_singleton_self i) a
  rw [occ_cons,wt_mem hm];omega

theorem beta (hi : a i = x) (hx : x ≠ 0) (hf : On (space K V (L.length+1) p) n u)
    (hc : Local (regularAt K a (x::L) p) (n+1) (cob u)) :
    ∃ g, On (space K V (L.length+1) p) (n-1) g ∧
      ∀ l, Flag n l → u l - cob g l - 0 ∈
        ideal (regularAt K a (x::L) p) l ⊔ both K x L.length p := by
  apply cone_to (u:=insert i) (s:={i}) _ _ _ (reg_shift hi hx) (reg_cone hi hx) hf hc
  · exact fun _ _ h => insert_subset_insert i h
  · exact fun _ => subset_insert _ _
  exact fun s => singleton_subset_iff.mpr (mem_insert_self _ _)
end
end Saxton.Log

-- Source: Conjectures/SaxtonPartLocal.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

section
variable {M T S : Type} [AddCommGroup M] [Module K M]
  [AddCommGroup T] [Module K T] {W : S → Submodule K M}

theorem ideal_map {c : List S} {Z : Submodule K T}
    (φ : M →ₗ[K] T) (h : ∀ s ∈ c, ∀ f ∈ W s, φ f ∈ Z)
    {v : M} (hv : v ∈ ideal W c) : φ v ∈ Z := by
  have hl : ideal W c ≤ Z.comap φ :=
    ideal_le fun s hs f hf => h s hs f hf
  exact hl hv

theorem ideal_incl {c : List S} {Z : S → Submodule K M} (h : ∀ s, W s ≤ Z s) :
    ideal W c ≤ ideal Z c := ideal_le fun s hs => (h s).trans (summand Z hs)
end

def withPart (K : Type) [Field K] [Module K V] (a : E → V) (x : V)
    (L : List V) (p : ℕ) (s : Finset E) :=
  regularAt K a (x::L) p s ⊓ both K x L.length p

omit [DecidableEq E] in
theorem with_part (hx : x ≠ 0) (hf : On (both K x L.length p) n u)
    (hc : Local (regularAt K a (x::L) p) (n+1) (cob u)) :
    Local (withPart K a x L p) (n+1) (cob u) := by
  intro l hl
  obtain ⟨b,hb,ha⟩ := adapt_flag (K:=K) a hl.2 hx
  have he := ((both_iff hb).mp (hf.step l hl)).2
  let φ : Ω K V →ₗ[K] Ω K V := LinearMap.id - project (cut x b)
  have hφ : φ (cob u l) = cob u l := by
    change cob u l - _ = _
    exact sub_eq_self.mpr he
  rw [← hφ]
  apply ideal_map φ _ (hc _ hl)
  intro s hs f h
  refine summand (withPart K a x L p) hs ⟨?_,left_over hb (reg_le h)⟩
  exact (regularAt K a (x::L) p s).sub_mem h ((mem_forms.mp h).map (ha s hs).preserves)

theorem wpart_remove (hb : b x = 1) (hh : f ∈ both K x N p) :
    f - wedge x (residue x b f) ∈ xpart K x N p := by
  obtain ⟨hf,h₀⟩ := (both_iff hb).mp hh
  obtain ⟨g,hg,_,he⟩ := hf.divide (adapt_bot x b)
  rw [extra_def,h₀,sub_zero] at he
  exact ⟨g,hg.degree,he.symm⟩
end
end Saxton.Log

-- Source: Conjectures/SaxtonResidue.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

omit [DecidableEq E] in
theorem reg_residue (h : f ∈ regularAt K a (x::L) (p+1) s)
    (hx : x ∈ flat K a s) (hm : ∀ v ∈ flat K a s, cut x b v ∈ F) :
    Fit F L.length p (occ (flat K a s) L) (residue x b f) := by
  have hg := ((mem_forms.mp h).rem (b:=b)
    (show Adapt x b (flat K a s) from fun _ _ _ => hx)).map hm
  rw [List.length_cons,occ_cons,Nat.succ_sub_one,Nat.succ_sub_one,Nat.add_sub_cancel_left] at hg
  exact hg

theorem part_shift (hi : a i = x) (hx : x ≠ 0) (s : Finset E) :
    withPart K a x L p (insert i s) ≤ withPart K a x L p s ⊔ xpart K x L.length p := by
  rintro f ⟨h,hf⟩
  obtain ⟨b,hb,ha⟩ := single_adapt hx (flat K a s)
  have h₀ := wpart_remove hb hf
  cases p with
  | zero =>
    have he := ((both_iff hb).mp hf).1.rem_zero b rfl
    rw [residue_def,he,map_zero,map_zero,sub_zero] at h₀
    exact Submodule.mem_sup_right h₀
  | succ p =>
    have hh := reg_residue h (hi ▸ mem_flat K (mem_insert_self i s) a)
      (fun v hv => flat_insert v hv hi b hb ha)
    refine Submodule.mem_sup.mpr ⟨_,⟨?_,w_mem hh.degree⟩,_,h₀,by abel⟩
    rw [regularAt,occ_cons]
    exact (Fit.out x hh).relax (Nat.add_le_add_left
      (occ_mono (flat_mono (subset_insert _ _)) L) _)

omit [DecidableEq E] in
theorem part_cone (hi : a i = x) (hx : x ≠ 0) (hr : 0 < occ (flat K a {i}) L) :
    withPart K a x L p {i} ≤ xpart K x L.length p := by
  rintro f ⟨h,hf⟩
  obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one K hx
  have hh := (mem_forms.mp h).rem (b:=b)
    (show Adapt x b (flat K a {i}) from fun _ _ _ => hi ▸ mem_flat K (mem_singleton_self i) a)
  have he := hh.killed (flat_line hi hb) (by rw [occ_cons,Nat.add_sub_cancel_left];exact hr)
  have h₀ := wpart_remove hb hf
  rwa [residue_def,he,map_zero,sub_zero] at h₀
end
end Saxton.Log

-- Source: Conjectures/SaxtonGlobal.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

/-- Choose for each atom either its linear form or its differential.
Combinations of the resulting products are global logarithmic forms
written with the common denominator suppressed. -/
inductive Global : List V → ℕ → Ω K V → Prop
  | unit : Global [] 0 (un : Ω K V)
  | times {L : List V} {p : ℕ} {f : Ω K V} (x : V) :
      Global L p f → Global (x::L) p (tens x f)
  | out {L : List V} {p : ℕ} {f : Ω K V} (x : V) :
      Global L p f → Global (x::L) (p+1) (wedge x f)
  | zero {L : List V} {p : ℕ} : Global L p (0 : Ω K V)
  | add {L : List V} {p : ℕ} {f g : Ω K V} :
      Global L p f → Global L p g → Global L p (f+g)
  | smul {L : List V} {p : ℕ} {f : Ω K V} (c : K) :
      Global L p f → Global L p (c • f)

def sections (K : Type) [Field K] [Module K V] (L : List V) (p : ℕ) :
    Submodule K (Ω K V) where
  carrier := {f | Global L p f}
  zero_mem' := Global.zero
  add_mem' := Global.add
  smul_mem' := fun c _ h => Global.smul c h

theorem mem_sections : f ∈ sections K L p ↔ Global L p f := Iff.rfl

theorem Global.fit (F : Submodule K V) (h : Global L p f) :
    Fit F L.length p (occ F L) f := by
  induction h with
  | unit => exact .unit
  | times x _ i => rw [occ_cons];exact Fit.times x i
  | out x _ i => rw [occ_cons];exact Fit.out x i
  | zero => exact .zero
  | add _ _ i j => exact i.add j
  | smul c _ i => exact .scale c i

omit [DecidableEq E] in
theorem section_le (s : Finset E) : sections K L p ≤ regularAt K a L p s :=
  fun _ h => (mem_sections.mp h).fit _

theorem Global.lift (P : V →ₗ[K] V) (h : Global (L.map P) p f) :
    ∃ g, Global L p g ∧ project P g = f := by
  generalize he : L.map P = A at h
  induction h generalizing L with
  | unit =>
    have := List.map_eq_nil_iff.mp he
    subst L
    exact ⟨un,.unit,project_un P⟩
  | times x _ i =>
    cases L with
    | nil => contradiction
    | cons y L =>
      obtain ⟨h₁,h₂⟩ := List.cons.inj he
      obtain ⟨g,hg,rfl⟩ := i h₂
      exact ⟨tens y g,.times y hg,by rw [project_tens,h₁]⟩
  | out x _ i =>
    cases L with
    | nil => contradiction
    | cons y L =>
      obtain ⟨h₁,h₂⟩ := List.cons.inj he
      obtain ⟨g,hg,rfl⟩ := i h₂
      exact ⟨wedge y g,.out y hg,by rw [project_wedge,h₁]⟩
  | zero => exact ⟨0,.zero,map_zero _⟩
  | add _ _ i j =>
    obtain ⟨g,hg,rfl⟩ := i he
    obtain ⟨g',hg',rfl⟩ := j he
    exact ⟨g+g',hg.add hg',map_add _ _ _⟩
  | smul c _ i =>
    obtain ⟨g,hg,rfl⟩ := i he
    exact ⟨c • g,.smul c hg,map_smul _ _ _⟩
end
end Saxton.Log

-- Source: Conjectures/SaxtonRestrict.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

def ClosedFamily (K : Type) [Field K] [Module K V] (a : E → V) (L : List V) :=
  ∀ (p n : ℕ) (u : List (Finset E) → Ω K V), On (space K V L.length p) n u →
    Local (regularAt K a L p) (n+1) (cob u) →
    answer (space K V L.length p) (sections K L p) (regularAt K a L p) n u

theorem residual_map (hi : a i = x) (hb : b x = 1)
    (h : f ∈ regularAt K a (x::L) (p+1) (insert i s)) :
    residue x b f ∈ regularAt K (cut x b ∘ a) (L.map (cut x b)) p s := by
  rw [regularAt,List.length_map,project_count hi hb]
  apply reg_residue h (hi ▸ mem_flat K (mem_insert_self i s) a)
  intro v hv
  rw [← project_test hi hb]
  exact hv

theorem residual_local (hi : a i = x) (hb : b x = 1)
    (h : f ∈ ideal (regularAt K a (x::L) (p+1)) (l.map (insert i))) :
    residue x b f ∈ ideal (regularAt K (cut x b ∘ a) (L.map (cut x b)) p) l := by
  refine ideal_map _ ?_ h
  intro s hs v hv
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact summand _ hr (residual_map hi hb hv)

theorem residual_cob (hi : a i = x) (hb : b x = 1)
    (hc : Local (regularAt K a (x::L) (p+1)) n (cob u)) :
    Local (regularAt K (cut x b ∘ a) (L.map (cut x b)) p) n
      (cob fun l => residue x b (u (l.map (insert i)))) := by
  intro l hl
  have he := cob_map (pull (insert i) u) (residue x b).toAddMonoidHom l
  rw [cob_pull] at he
  exact he.symm ▸ residual_local hi hb (hc _ (hl.shift (fun _ _ h => insert_subset_insert i h)))

theorem wedge_local (hi : a i = x) (hb : b x = 1)
    (h : f ∈ ideal (regularAt K (cut x b ∘ a) (L.map (cut x b)) p) l) :
    wedge x f ∈ ideal (withPart K a x L (p+1)) (l.map (insert i)) := by
  refine ideal_map (wedge x) ?_ h
  intro s hs v hv
  have hm : flat K (cut x b ∘ a) s ≤ flat K a (insert i s) := by
    rw [← projected_flat hi hb]
    exact Submodule.map_le_iff_le_comap.mpr
      (fun w hw => (show Adapt x b (flat K a (insert i s)) from
        fun _ _ _ => hi ▸ mem_flat K (mem_insert_self i s) a).preserves w hw)
  rw [regularAt,List.length_map,project_count hi hb] at hv
  refine summand _ (List.mem_map_of_mem hs) ⟨?_,w_mem (mem_forms.mp hv).degree⟩
  have hh := (mem_forms.mp hv).map (P:=LinearMap.id) (G:=flat K a (insert i s)) (fun _ h => hm h)
  have he : project (LinearMap.id : V →ₗ[K] V) v = v := by
    ext t l
    change v t (l.map _) = v t l
    rw [show (fun s : Pt K V => s.comp (LinearMap.id : V →ₗ[K] V)) = id from rfl,List.map_id]
  rw [he] at hh
  rw [regularAt,occ_cons]
  exact Fit.out x hh
end
end Saxton.Log

-- Source: Conjectures/SaxtonRecover.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

theorem xpart_sub (x : V) (f : Ω K V) (h : Degree N p f) :
    wedge x f - wedge x (project (cut x b) f) ∈ xpart K x N (p+1) := by
  obtain ⟨g,hg,h₀,he⟩ := h.divide (adapt_bot x b)
  have hh : Degree N (p+1) (wedge x g) := by
    by_cases hn : N = 0
    · rw [h₀ hn,map_zero];exact .zero
    have hf := (Fit.out x hg).degree
    rwa [Nat.sub_add_cancel (show 1 ≤ N by omega)] at hf
  refine ⟨_,hh,?_⟩
  rw [← wedge_tens,← he,extra_def,map_sub,map_sub,wedge_twice,sub_zero]

theorem shifted_sum (hshift : ∀ z, withPart K a x L p (insert i z) ≤
    withPart K a x L p z ⊔ xpart K x L.length p) :
    ideal (withPart K a x L p) (l.map (insert i)) ≤
      ideal (withPart K a x L p) l ⊔ xpart K x L.length p := by
  apply ideal_le
  intro s hs
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
  exact (hshift z).trans (sup_le_sup (summand _ hz) le_rfl)

theorem recover (hi : a i = x) (hx : x ≠ 0) (hb : b x = 1)
    (hf : f ∈ both K x L.length (p+1))
    (h₁ : Degree L.length p g)
    {v : Ω K V}
    (h : residue x b f - v - project (cut x b) g ∈
      ideal (regularAt K (cut x b ∘ a) (L.map (cut x b)) p) l) :
    f - wedge x v - wedge x g ∈ ideal (withPart K a x L (p+1)) l ⊔ xpart K x L.length (p+1) := by
  have hh := shifted_sum (l:=l) (part_shift hi hx) (wedge_local hi hb h)
  rw [map_sub,map_sub] at hh
  have h₀ := wpart_remove hb hf
  have h₂ := xpart_sub (b:=b) x g h₁
  have h₃ := (ideal (withPart K a x L (p+1)) l ⊔ xpart K x L.length (p+1) :
    Submodule K (Ω K V)).add_mem hh (Submodule.mem_sup_right
      ((xpart K x _ _).sub_mem h₀ h₂))
  convert h₃ using 1
  abel
end
end Saxton.Log

-- Source: Conjectures/SaxtonGamma.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

theorem lift_section (h : f ∈ sections K (L.map P) p) (hz : 0 < n → f = 0) :
    ∃ g, Global L p g ∧ (0 < n → g = 0) ∧ project P g = f := by
  by_cases hn : 0 < n
  · exact ⟨0,.zero,fun _ => rfl,by rw [map_zero,hz hn]⟩
  obtain ⟨g,hg,he⟩ := (mem_sections.mp h).lift P
  exact ⟨g,hg,fun h => (hn h).elim,he⟩

theorem gamma (hi : a i = x) (hx : x ≠ 0) (hb : b x = 1)
    (ih : ClosedFamily K (cut x b ∘ a) (L.map (cut x b)))
    (hf : On (both K x L.length (p+1)) n u)
    (hc : Local (regularAt K a (x::L) (p+1)) (n+1) (cob u)) :
    ∃ g, On (both K x L.length (p+1)) (n-1) g ∧ ∃ z ∈ sections K (x::L) (p+1),
      (0 < n → z = 0) ∧ ∀ l, Flag n l → u l - cob g l - z ∈
        ideal (withPart K a x L (p+1)) l ⊔ xpart K x L.length (p+1) := by
  have h' : On (space K V (L.map (cut x b)).length p) n
      (fun l => residue x b (u (l.map (insert i)))) := by
    rw [List.length_map]
    intro l hl
    have hu := (both_iff hb).mp (hf _ (hl.shift (fun _ _ h => insert_subset_insert i h)))
    exact (hu.1.res (adapt_bot x b)).degree
  obtain ⟨g,hg,z,hz,hn,h⟩ := ih p n _ h' (residual_cob hi hb hc)
  obtain ⟨v,hv,hv₀,rfl⟩ := lift_section hz hn
  rw [List.length_map] at hg
  let gg := fun l => wedge x (g l)
  have hgg : On (both K x L.length (p+1)) (n-1) gg := fun _ hl => w_mem (hg _ hl)
  have he (l) (hl : Flag n l) :
      u (l.map (insert i)) - cob gg l - wedge x v ∈
        ideal (withPart K a x L (p+1)) l ⊔ xpart K x L.length (p+1) := by
    have heq : cob gg l = wedge x (cob g l) := cob_map g (wedge x).toAddMonoidHom l
    rw [heq]
    exact recover hi hx hb (hf _ (hl.shift (fun _ _ h => insert_subset_insert i h)))
      (hv.fit ⊥).degree (h l hl)
  obtain ⟨g',h₁,h₂⟩ := slide_to (u:=insert i) (fun _ _ h => insert_subset_insert i h)
    (fun _ => subset_insert _ _) (part_shift hi hx) hf (with_part hx hf hc) hgg he
  exact ⟨g',h₁,_,Global.out x hv,fun h => by rw [hv₀ h,map_zero],h₂⟩
end
end Saxton.Log

-- Source: Conjectures/SaxtonDeleteAtom.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

omit [DecidableEq E] in
theorem tail_ideal (x : V) (h : f ∈ ideal (regularAt K a L p) l) :
    tens x f ∈ ideal (regularAt K a (x::L) p) l := by
  refine ideal_map (tens x) ?_ h
  intro s hs v hv
  apply summand _ hs
  rw [regularAt,occ_cons]
  exact Fit.times x (mem_forms.mp hv)

omit [DecidableEq E] in
theorem from_tail [Infinite K] (hl : l.Pairwise (· ≤ ·)) (hx : x ≠ 0)
    (hf : Degree L.length p f)
    (h : tens x f ∈ ideal (regularAt K a (x::L) p) l) :
    f ∈ ideal (regularAt K a L p) l := by
  obtain ⟨b,hb,ha⟩ := adapt_flag (K:=K) a hl hx
  have he : extra x b (tens x f) ∈ (ideal (regularAt K a L p) l).map (tens x) := by
    refine ideal_map (extra x b) ?_ h
    intro s hs v hv
    obtain ⟨g,hg,_,he⟩ := (mem_forms.mp hv).divide (ha _ hs)
    rw [occ_cons,Nat.add_sub_cancel_left,List.length_cons,Nat.succ_sub_one] at hg
    exact ⟨g,summand _ hs hg,he.symm⟩
  rw [extra_self hb] at he
  obtain ⟨v,hv,he⟩ := he
  have hd : Degree L.length p v := ideal_le (fun _ _ => reg_le) hv
  rwa [← tens_injective hb hd hf he]

omit [DecidableEq E] in
theorem delete_atom [Infinite K] (hx : x ≠ 0) (ih : ClosedFamily K a L)
    (hf : On (xpart K x L.length p) n u)
    (hc : Local (regularAt K a (x::L) p) (n+1) (cob u)) :
    answer (space K V (x::L).length p) (sections K (x::L) p) (regularAt K a (x::L) p) n u := by
  have hv (l) : ∃ v, Degree L.length p v ∧ (Flag n l → tens x v = u l) := by
    by_cases h : Flag n l
    · obtain ⟨v,hv,he⟩ := hf l h
      exact ⟨v,hv,fun _ => he⟩
    exact ⟨0,.zero,fun he => (h he).elim⟩
  choose v hv he using hv
  have h' : Local (regularAt K a L p) (n+1) (cob v) := by
    intro l hl
    refine from_tail hl.2 hx (On.step (U:=space K V L.length p) (f:=v) (fun r _ => hv r) l hl) ?_
    have hd : Local (regularAt K a (x::L) p) n (u - (fun r => tens x (v r))) :=
      fun r hr => by simp [he r hr]
    have hh := hc.change hd
    rw [sub_sub_cancel] at hh
    exact (cob_map v (tens x).toAddMonoidHom l) ▸ hh l hl
  obtain ⟨g,hg,z,hz,hn,h⟩ := ih _ n v (fun l _ => hv l) h'
  refine ⟨fun l => tens x (g l),fun l h => (Fit.times x (mem_forms.mp (hg _ h))).degree,
    tens x z,Global.times x (mem_sections.mp hz),fun hp => by rw [hn hp,map_zero],?_⟩
  intro l hl
  have heq : cob (fun l => tens x (g l)) l = tens x (cob g l) :=
    cob_map g (tens x).toAddMonoidHom l
  rw [← he l hl,heq,← map_sub,← map_sub]
  exact tail_ideal x (h _ hl)
end
end Saxton.Log

-- Source: Conjectures/SaxtonLayers.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

theorem inside_both (hi : a i = x) (hx : x ≠ 0)
    (ih : ∀ b : Pt K V, b x = 1 → occ (flat K a {i}) L = 0 →
      ClosedFamily K (cut x b ∘ a) (L.map (cut x b)))
    (hf : On (both K x L.length p) n u)
    (hc : Local (regularAt K a (x::L) p) (n+1) (cob u)) :
    ∃ g, On (both K x L.length p) (n-1) g ∧ ∃ z ∈ sections K (x::L) p,
      (0 < n → z = 0) ∧ ∀ l, Flag n l → u l - cob g l - z ∈
        ideal (withPart K a x L p) l ⊔ xpart K x L.length p := by
  rcases Nat.eq_zero_or_pos (occ (flat K a {i}) L) with h|h
  · cases p with
    | zero =>
      refine ⟨0,zero_on _ _,0,Submodule.zero_mem _,fun _ => rfl,?_⟩
      intro l hl
      have h₀ : cob (0:List (Finset E) → Ω K V) l = 0 := by
        simpa using (cob_sub (0:List (Finset E) → Ω K V) 0 l)
      rw [h₀,sub_zero,sub_zero]
      apply Submodule.mem_sup_right
      simpa [both,wpart] using hf _ hl
    | succ p =>
      obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one K hx
      exact gamma hi hx hb (ih b hb h) hf hc
  obtain ⟨g,hg,he⟩ := cone_to (u:=insert i) (s:={i}) (fun _ _ h => insert_subset_insert i h)
    (fun _ => subset_insert _ _) (fun _ => singleton_subset_iff.mpr (mem_insert_self _ _))
    (part_shift hi hx) (part_cone hi hx h) hf (with_part hx hf hc)
  exact ⟨g,hg,0,Submodule.zero_mem _,fun _ => rfl,he⟩

theorem add_atom [Infinite K] (hi : a i = x) (hx : x ≠ 0)
    (ht : ClosedFamily K a L)
    (ih : ∀ b : Pt K V, b x = 1 → occ (flat K a {i}) L = 0 →
      ClosedFamily K (cut x b ∘ a) (L.map (cut x b))) :
    ClosedFamily K a (x::L) := by
  intro p n f hf hc
  obtain ⟨g,hg,he⟩ := beta hi hx hf hc
  refine answer.lift hg (Submodule.zero_mem _) (fun _ => rfl) hc section_le he ?_
  intro u hu hl
  obtain ⟨g',hg',z,hz,hn,he'⟩ := inside_both hi hx ih hu hl
  have across (l : List (Finset E)) :
      ideal (withPart K a x L p) l ⊔ xpart K x L.length p ≤
      ideal (regularAt K a (x::L) p) l ⊔ xpart K x L.length p :=
    sup_le_sup (ideal_incl (fun _ => inf_le_left)) le_rfl
  refine answer.lift (g:=g') (fun l hh => both_le (hg' l hh)) hz hn hl section_le
    (fun l h => across l (he' l h)) ?_
  exact fun _ hf hc => delete_atom hx ht hf hc
end
end Saxton.Log

-- Source: Conjectures/SaxtonHorizontal.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} [DecidableEq E] {a : E → V} {i : E} {s : Finset E}
  {l : List (Finset E)} {n : ℕ} {u : List (Finset E) → Ω K V}

theorem Fit.constant (h : Fit F N p q f) (hN : N = 0) : Global [] p f := by
  induction h with
  | unit => exact .unit
  | times | out => contradiction
  | zero => exact .zero
  | add _ _ i j => exact (i hN).add (j hN)
  | scale c _ i => exact .smul c (i hN)
  | relax _ _ i => exact i hN

omit [DecidableEq E] in
theorem no_atoms (a : E → V) : ClosedFamily K a [] := by
  intro p n f hf _
  cases n with
  | zero =>
    refine ⟨0,zero_on _ _,f [],(mem_forms.mp (hf _ (by simp [Flag]))).constant rfl,
      fun h => by omega,?_⟩
    intro l hl
    rw [List.eq_nil_of_length_eq_zero hl.1,cob_nil,sub_zero,sub_self]
    exact Submodule.zero_mem _
  | succ n =>
    apply answer.of_local
    intro l hl
    cases l with
    | nil => simp [Flag] at hl
    | cons s l =>
      exact summand _ List.mem_cons_self ((mem_forms.mp (hf _ hl)).free _)

/-- Every positive-degree cocycle for these order conditions is a
coboundary. In degree zero the simultaneous conditions give precisely
the span of products with a differential in each selected position. -/
theorem horizontal [Infinite K] (h : valid a L) : ClosedFamily K a L := by
  induction hn : L.length generalizing L a with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hn]
    exact no_atoms a
  | succ n ih =>
    cases L with
    | nil => contradiction
    | cons x L =>
      obtain ⟨hx,i,hi⟩ := h x List.mem_cons_self
      have hv : valid a L := fun _ hv => h _ (List.mem_cons_of_mem _ hv)
      have he := Nat.succ.inj hn
      apply add_atom hi hx (ih hv he)
      intro b _ h₀
      exact ih (project_valid hi b hv h₀) (by rw [List.length_map,he])
end
end Saxton.Log

-- Source: Conjectures/SaxtonArrangement.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
structure Arrangement (K V E : Type) where
  a : E → V
  cols : List V
  coord : List V
  w : V → ℕ

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

omit [Field K] [Module K V] [AddCommGroup V] in
def Arrangement.size (d : Arrangement K V E) (k : ℕ) :=
  d.cols.length + k * d.coord.length

def Arrangement.floorAt (d : Arrangement K V E) (s : Finset E) :=
  mass d.w (flat K d.a s) d.coord

def Arrangement.goal (d : Arrangement K V E) (s : Finset E) :=
  occ (flat K d.a s) d.cols

def Arrangement.slab (d : Arrangement K V E) (k p : ℕ) := space K V (d.size k) p

def Arrangement.wall (d : Arrangement K V E) (r : Finset E → ℕ) (k p : ℕ) (s : Finset E) :=
  forms (flat K d.a s) (d.size k) p (r s + k * occ (flat K d.a s) d.coord)

def Arrangement.up (d : Arrangement K V E) : Ω K V →ₗ[K] Ω K V :=
  stock d.coord

omit [Module K V] [Field K] [AddCommGroup V] in
theorem size_succ (d : Arrangement K V E) (k : ℕ) :
    d.size (k+1) = d.size k + d.coord.length := by simp [Arrangement.size,Nat.add_mul,add_assoc]

theorem wall_le (d : Arrangement K V E) (r : Finset E → ℕ) (k p : ℕ) (s : Finset E) :
    d.wall r k p s ≤ d.slab k p := forms_le _ _ _ _

theorem wall_ideal : ideal (d.wall r k p) l ≤ d.slab k p :=
  ideal_le fun _ _ => wall_le _ _ _ _ _

theorem slab_up (h : f ∈ d.slab k p) : d.up f ∈ d.slab (k+1) p := by
  rw [Arrangement.slab,size_succ]
  exact ((mem_forms.mp h).stock' d.coord).degree

theorem wall_up (h : f ∈ d.wall r k p s) : d.up f ∈ d.wall r (k+1) p s := by
  rw [Arrangement.wall,size_succ,Nat.succ_mul,← Nat.add_assoc]
  exact (mem_forms.mp h).stock' d.coord

theorem ideal_up (h : f ∈ ideal (d.wall r k p) l) :
    d.up f ∈ ideal (d.wall r (k+1) p) l :=
  ideal_map d.up (fun _ hs _ h => summand _ hs (wall_up h)) h

variable [Infinite K]

def Arrangement.D (d : Arrangement K V E) (k : ℕ) : Ω K V →ₗ[K] Ω K V :=
  diff d.w k d.coord

theorem slab_D (h : f ∈ d.slab k p) : d.D k f ∈ d.slab (k+1) (p+1) := by
  rw [Arrangement.slab,size_succ]
  exact ((mem_forms.mp h).diff' _ _ _).degree

theorem wall_D (h : f ∈ d.wall r k p s) :
    d.D k f ∈ d.wall r (k+1) (p+1) s := by
  rw [Arrangement.wall,size_succ,Nat.succ_mul,← Nat.add_assoc]
  exact (mem_forms.mp h).diff' _ _ _

theorem ideal_D (h : f ∈ ideal (d.wall r k p) l) :
    d.D k f ∈ ideal (d.wall r (k+1) (p+1)) l :=
  ideal_map _ (fun _ hs _ h => summand _ hs (wall_D h)) h

theorem D_D (h : f ∈ d.slab k p) : d.D (k+1) (d.D k f) = 0 := diff_square _ _ _ h

theorem D_up (h : f ∈ d.slab k p) : d.D (k+1) (d.up f) = d.up (d.D k f) := diff_stock _ _ _ h
end
end Saxton.Log

-- Source: Conjectures/SaxtonRise.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

structure Rise (d : Arrangement K V E) (r z : Finset E → ℕ) (s : Finset E) : Prop where
  above : d.floorAt s < r s
  here : z s = r s + 1
  away : ∀ t, t ≠ s → z t = r t

theorem exists_projection (F : Submodule K V) : ∃ P, Projection F P := by
  obtain ⟨g,hg⟩ := F.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr F.subtype_injective)
  refine ⟨F.subtype.comp g,fun v => (g v).property,?_⟩
  intro v hv
  let w : F := ⟨v,hv⟩
  have hh : g v = w := congrArg (fun q : F →ₗ[K] F => q w) hg
  exact congrArg F.subtype hh

theorem Rise.mono (h : Rise d r z s) : r ≤ z := by
  intro t
  rcases eq_or_ne t s with rfl|he
  · rw [h.here];exact Nat.le_succ _
  rw [h.away _ he]

omit [Module K V] [Field K] [AddCommGroup V] in
theorem Flag.comparable {t : Finset E} (hl : Flag n l) (hs : s ∈ l) (ht : t ∈ l) :
    s ≤ t ∨ t ≤ s := by
  induction l generalizing n with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨ha,h⟩ := List.pairwise_cons.mp hl.2
    rcases List.mem_cons.mp hs with rfl|hs'
    · rcases List.mem_cons.mp ht with rfl|ht
      · exact Or.inl le_rfl
      exact Or.inl (ha _ ht)
    rcases List.mem_cons.mp ht with rfl|ht
    · exact Or.inr (ha _ hs')
    exact ih (n:=l.length) ⟨rfl,h⟩ hs' ht

theorem contract_ideal (hl : Flag n l) (hs : s ∈ l) (hp : Projection (flat K d.a s) P)
    (h : f ∈ ideal (d.wall r k p) l) : interior P f ∈ ideal (d.wall r k (p-1)) l := by
  refine ideal_map _ ?_ h
  intro t ht v hv
  refine summand _ ht ((mem_forms.mp hv).contract (hp.preserve ?_))
  exact (hl.comparable ht hs).imp (fun h => flat_mono h) (fun h => flat_mono h)

theorem wall_same (hr : Rise d r z s) (hs : s ∉ l)
    (h : f ∈ ideal (d.wall r k p) l) : f ∈ ideal (d.wall z k p) l := by
  refine ideal_le ?_ h
  intro t ht
  have hh : d.wall r k p t = d.wall z k p t := by
    rw [Arrangement.wall,Arrangement.wall,hr.away t (by rintro rfl;contradiction)]
  rw [hh]
  exact summand _ ht
end
end Saxton.Log

-- Source: Conjectures/SaxtonCompare.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

variable [Infinite K]

omit [Infinite K] in
def loss (d : Arrangement K V E) (r : Finset E → ℕ) (s : Finset E) : K :=
  (r s : K) - (d.floorAt s : K)

def discrepancy (d : Arrangement K V E) (k : ℕ) (P : V →ₗ[K] V) (c : K) :=
  action d.w k d.coord P - c • d.up

theorem discrepancy_eq (P : V →ₗ[K] V) (c : K) (f : Ω K V) :
    discrepancy d k P c f = d.D k (interior P f) + interior P (d.D k f) - c • d.up f :=
  rfl

theorem loss_wall (hr : Rise d r z s) (hP : Projection (flat K d.a s) P)
    (h : f ∈ d.wall r k p s) :
    discrepancy d k P (loss d r s) f ∈ d.wall z (k+1) p s := by
  have hh := (mem_forms.mp h).action_error d.w k d.coord hP
  have he : (↑(r s + k * occ (flat K d.a s) d.coord) : K) -
      ↑(mass d.w (flat K d.a s) d.coord + k * occ (flat K d.a s) d.coord) = loss d r s := by
    simp [loss,Arrangement.floorAt]
  rw [he] at hh
  rw [Arrangement.wall,size_succ,hr.here,Nat.succ_mul,mem_forms]
  convert hh using 1
  · omega
  rfl

theorem loss_ideal (hr : Rise d r z s) (hP : Projection (flat K d.a s) P)
    (hl : Flag n l) (hs : s ∈ l) (h : f ∈ ideal (d.wall r k p) l) :
    discrepancy d k P (loss d r s) f ∈ ideal (d.wall z (k+1) p) l := by
  refine ideal_map _ ?_ h
  intro t ht v hv
  refine summand _ ht ?_
  by_cases he : t = s
  · subst t;exact loss_wall hr hP hv
  have h₀ : d.wall z (k+1) p t = d.wall r (k+1) p t := by
    rw [Arrangement.wall,Arrangement.wall,hr.away t he]
  have hc := hP.preserve (G:=flat K d.a t)
    ((hl.comparable ht hs).imp (fun h => flat_mono h) (fun h => flat_mono h))
  rw [h₀,discrepancy_eq]
  apply Submodule.sub_mem _ _ (Submodule.smul_mem _ _ (wall_up hv))
  apply Submodule.add_mem
  · cases p with
    | zero =>
      rw [(mem_forms.mp hv).interior_zero P rfl,map_zero]
      exact Submodule.zero_mem _
    | succ p => exact wall_D (p:=p) (k:=k) (r:=r) (s:=t) (d:=d) ((mem_forms.mp hv).contract hc)
  exact (mem_forms.mp (wall_D hv)).contract hc
end
end Saxton.Log

-- Source: Conjectures/SaxtonStep.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

variable [CharZero K]

scoped instance (priority := 50) infiniteOfCharZero (K : Type) [Field K] [CharZero K] :
    Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective

theorem loss_ne (hr : Rise d r z s) : loss d r s ≠ 0 := by
  unfold loss
  apply sub_ne_zero.mpr
  exact_mod_cast (ne_of_gt hr.above)

/-- A flag with an increased order has a contracting operator given by
the radial derivative in that subspace divided by its positive weight. -/
theorem increase (hr : Rise d r z s) (hl : Flag n l)
    (h : f ∈ ideal (d.wall r k p) l) (hd : d.D k f ∈ ideal (d.wall z (k+1) (p+1)) l) :
    ∃ g ∈ ideal (d.wall r k (p-1)) l, (p = 0 → g = 0) ∧
      d.up f - d.D k g ∈ ideal (d.wall z (k+1) p) l := by
  by_cases hs : s ∈ l
  · obtain ⟨P,hP⟩ := exists_projection (flat K d.a s)
    let c := loss d r s
    have hn : c ≠ 0 := loss_ne hr
    have he := loss_ideal hr hP hl hs h
    rw [discrepancy_eq] at he
    have hi := contract_ideal hl hs hP hd
    rw [Nat.succ_sub_one] at hi
    have hv := (ideal (d.wall z (k+1) p) l).sub_mem hi he
    refine ⟨c⁻¹ • interior P f,Submodule.smul_mem _ _ (contract_ideal hl hs hP h),?_,?_⟩
    · intro hp
      rw [(mem_forms.mp (wall_ideal h)).interior_zero P hp,smul_zero]
    rw [map_smul]
    have hh : c • d.up f - d.D k (interior P f) ∈ ideal (d.wall z (k+1) p) l := by
      convert hv using 1
      unfold c
      abel
    have hq := (ideal (d.wall z (k+1) p) l).smul_mem c⁻¹ hh
    rwa [smul_sub,inv_smul_smul₀ hn] at hq
  exact ⟨0,Submodule.zero_mem _,fun _ => rfl,
    by rw [map_zero,sub_zero];exact ideal_up (wall_same hr hs h)⟩

theorem increase_zero (hr : Rise d r z s) (hl : Flag n l)
    (h : f ∈ ideal (d.wall r k 0) l) (hd : d.D k f ∈ ideal (d.wall z (k+1) 1) l) :
    d.up f ∈ ideal (d.wall z (k+1) 0) l := by
  obtain ⟨g,_,he,hg⟩ := increase hr hl h hd
  rwa [he rfl,map_zero,sub_zero] at hg
end
end Saxton.Log

-- Source: Conjectures/SaxtonTower.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

variable [Infinite K]

abbrev Co (K V E : Type) [Field K] [AddCommGroup V] [Module K V] :=
  List (Finset E) → Ω K V

omit [Infinite K] in
def push (T : Ω K V →ₗ[K] Ω K V) (u : Co K V E) : Co K V E := fun l => T (u l)

omit [Infinite K] in
theorem push_cob (T : Ω K V →ₗ[K] Ω K V) (u : Co K V E) (l) :
    cob (push T u) l = T (cob u l) := cob_map _ T.toAddMonoidHom _

omit [Infinite K] in
theorem On.up (h : On (d.slab k p) n u) : On (d.slab (k+1) p) n (push d.up u) :=
  fun _ h' => slab_up (h _ h')

theorem On.D (h : On (d.slab k p) n u) : On (d.slab (k+1) (p+1)) n (push (d.D k) u) :=
  fun _ h' => slab_D (h _ h')

def Agree (d : Arrangement K V E) (r : Finset E → ℕ) (k p n : ℕ) (u v : Co K V E) :=
  ∀ l, Flag (n+1) l → d.up (cob u l) - d.D k (v l) ∈ ideal (d.wall r (k+1) p) l

/-- A finite sequence of successive corrections. The flag length
increases at each stage and the differential degree decreases. -/
inductive Tower (d : Arrangement K V E) (r : Finset E → ℕ) (k : ℕ) :
    ℕ → ℕ → Co K V E → Prop
  | base {n : ℕ} {u : Co K V E} :
      On (d.slab k 0) n u → Local (d.wall r k 0) (n+1) (cob u) → Tower d r k 0 n u
  | next {p n : ℕ} {u v : Co K V E} :
      On (d.slab k (p+1)) n u → Tower d r k p (n+1) v →
      Agree d r k (p+1) n u v → Tower d r k (p+1) n u

theorem Tower.on (h : Tower d r k p n u) : On (d.slab k p) n u := by
  cases h with
  | base h | next h => exact h

theorem Agree.up (hv : On (d.slab k p) (n+1) v)
    (h : Agree d r k (p+1) n u v) :
    Agree d r (k+1) (p+1) n (push d.up u) (push d.up v) := by
  intro l hl
  rw [push_cob,push,D_up (hv _ hl),← map_sub]
  exact ideal_up (h _ hl)

theorem Tower.up (h : Tower d r k p n u) :
    Tower d r (k+1) p n (push d.up u) := by
  induction h with
  | base h hc =>
    apply Tower.base h.up
    intro l hl
    rw [push_cob]
    exact ideal_up (hc _ hl)
  | next h v h' i => exact .next h.up i (h'.up v.on)
end
end Saxton.Log

-- Source: Conjectures/SaxtonIteration.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

def shiftBy (d : Arrangement K V E) (j : ℕ) (u : Co K V E) :=
  (push d.up)^[j] u

theorem shift_succ (d : Arrangement K V E) (j : ℕ) (u : Co K V E) :
    shiftBy d (j+1) u = push d.up (shiftBy d j u) := Function.iterate_succ_apply' _ _ _

theorem shift_before (d : Arrangement K V E) (j : ℕ) (u : Co K V E) :
    shiftBy d j (push d.up u) = shiftBy d (j+1) u := rfl

theorem On.iterate (h : On (d.slab k p) n u) (j : ℕ) :
    On (d.slab (k+j) p) n (shiftBy d j u) := by
  induction j with
  | zero => exact h
  | succ j i => rw [shift_succ];exact i.up

theorem Local.band (h : Local (d.wall r k p) n u) : On (d.slab k p) n u :=
  fun l hl => wall_ideal (h l hl)

variable [Infinite K]

theorem Agree.iterate (hv : On (d.slab k p) (n+1) v)
    (h : Agree d r k (p+1) n u v) (j : ℕ) :
    Agree d r (k+j) (p+1) n (shiftBy d j u) (shiftBy d j v) := by
  induction j with
  | zero => exact h
  | succ j i =>
    rw [shift_succ,shift_succ]
    exact i.up (hv.iterate j)

theorem Agree.closed (h : Agree d r k (p+1) n u v) :
    Local (d.wall r (k+1) (p+1)) (n+2) (push (d.D k) (cob v)) := by
  have hh : Local (d.wall r (k+1) (p+1)) (n+1)
      (push d.up (cob u) - push (d.D k) v) := h
  intro l hl
  have he := hh.step _ hl
  rw [cob_sub,push_cob,cob_cob,map_zero,zero_sub,push_cob] at he
  exact neg_mem_iff.mp he

theorem Tower.plus (h : Tower d r k p n u) (e : Local (d.wall r k p) n v) :
    Tower d r k p n (u+v) := by
  have hu : On (d.slab k p) n (u+v) :=
    fun _ hl => Submodule.add_mem _ (h.on _ hl) (e.band _ hl)
  cases h with
  | base _ hc =>
    apply Tower.base hu
    intro l hl
    rw [cob_add]
    exact Submodule.add_mem _ (hc _ hl) (e.step _ hl)
  | next _ t hc =>
    refine Tower.next hu t ?_
    intro l hl
    rw [cob_add,map_add,add_sub_right_comm]
    exact Submodule.add_mem _ (hc _ hl) (ideal_up (e.step _ hl))
end
end Saxton.Log

-- Source: Conjectures/SaxtonImprove.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

variable [CharZero K]

theorem first_improvement (hr : Rise d r z s) (hu : On (d.slab k (p+1)) n u)
    (hv : Tower d r k p (n+1) v) (h : Agree d r k (p+1) n u v)
    (hd : Local (d.wall z (k+1) (p+2)) (n+1) (push (d.D k) (cob u))) :
    ∃ v', Tower d r (k+1) p (n+1) v' ∧ Agree d z (k+1) (p+1) n (push d.up u) v' := by
  let e := fun l => d.up (cob u l) - d.D k (v l)
  have he (l) (hl : Flag (n+1) l) :
      d.D (k+1) (e l) ∈ ideal (d.wall z (k+2) (p+2)) l := by
    dsimp only [e]
    rw [map_sub,D_up (hu.step _ hl),D_D (hv.on _ hl),sub_zero]
    exact ideal_up (hd _ hl)
  have ex (l) : ∃ g, Flag (n+1) l →
      g ∈ ideal (d.wall r (k+1) p) l ∧ d.up (e l) - d.D (k+1) g ∈
        ideal (d.wall z (k+2) (p+1)) l := by
    by_cases hl : Flag (n+1) l
    · obtain ⟨g,hg,_,heq⟩ := increase hr hl (h l hl) (he l hl)
      exact ⟨g,fun _ => ⟨hg,heq⟩⟩
    exact ⟨0,fun h => (hl h).elim⟩
  choose g hg using ex
  refine ⟨push d.up v + g,hv.up.plus (fun l hl => (hg l hl).1),?_⟩
  intro l hl
  rw [push_cob,Pi.add_apply,map_add,push,D_up (hv.on _ hl),← sub_sub,← map_sub]
  exact (hg l hl).2

theorem Tower.improve (hr : Rise d r z s) (h : Tower d r k p n u)
    (hd : Local (d.wall z (k+1) (p+1)) (n+1) (push (d.D k) (cob u))) :
    Tower d z (k+(p+1)) p n (shiftBy d (p+1) u) := by
  induction p generalizing n k u with
  | zero =>
    refine Tower.base (h.on.iterate 1) ?_
    cases h with
    | base _ hc =>
      intro l hl
      rw [shift_succ,push_cob]
      exact increase_zero hr hl (hc _ hl) (hd _ hl)
  | succ p ih =>
    have hu := h.on
    cases h with
    | next _ t a =>
      obtain ⟨v',hv',h'⟩ := first_improvement hr hu t a hd
      have ht := ih hv' h'.closed
      have hh := h'.iterate hv'.on (p+1)
      rw [Nat.add_assoc,show 1+(p+1)=p+1+1 by omega] at ht hh
      rw [shift_before] at hh
      exact Tower.next (hu.iterate _) ht hh
end
end Saxton.Log

-- Source: Conjectures/SaxtonPile.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

omit [Module K V] [Field K] [AddCommGroup V] in
def Arrangement.pile (d : Arrangement K V E) : ℕ → List V
  | 0 => d.cols
  | k+1 => d.coord ++ d.pile k

theorem occ_append (F : Submodule K V) (A B : List V) :
    occ F (A++B) = occ F A + occ F B := by simp [occ]

omit [Module K V] [Field K] [AddCommGroup V] in
theorem pile_size (d : Arrangement K V E) (k : ℕ) : (d.pile k).length = d.size k := by
  induction k with
  | zero => simp [Arrangement.pile,Arrangement.size]
  | succ k i => rw [Arrangement.pile,List.length_append,i,size_succ,Nat.add_comm]

theorem pile_occ (d : Arrangement K V E) (k : ℕ) (F : Submodule K V) :
    occ F (d.pile k) = occ F d.cols + k * occ F d.coord := by
  induction k with
  | zero => simp [Arrangement.pile]
  | succ k i => rw [Arrangement.pile,occ_append,i,Nat.succ_mul];omega

omit [Module K V] [Field K] in
theorem pile_valid (hd : valid d.a d.cols) (hc : valid d.a d.coord) (k : ℕ) :
    valid d.a (d.pile k) := by
  induction k with
  | zero => exact hd
  | succ k i =>
    intro v hv
    rw [Arrangement.pile,List.mem_append] at hv
    exact hv.elim (hc v) (i v)

theorem pile_wall (d : Arrangement K V E) (k p : ℕ) :
    regularAt K d.a (d.pile k) p = d.wall d.goal k p := by
  funext s
  rw [regularAt,pile_occ,pile_size]
  rfl

theorem complete [Infinite K] (hd : valid d.a d.cols) (hc : valid d.a d.coord)
    (hu : On (d.slab k p) n u) (h : Local (d.wall d.goal k p) (n+1) (cob u)) :
    answer (d.slab k p) (sections K (d.pile k) p) (d.wall d.goal k p) n u := by
  have he := horizontal (K:=K) (pile_valid hd hc k) p n u
  rw [pile_size,pile_wall] at he
  exact he hu h

theorem primitive [Infinite K] (hd : valid d.a d.cols) (hc : valid d.a d.coord)
    (hu : On (d.slab k p) (n+1) u)
    (h : Local (d.wall d.goal k p) (n+1+1) (cob u)) :
    ∃ g, On (d.slab k p) n g ∧ Local (d.wall d.goal k p) (n+1) (u - cob g) := by
  obtain ⟨g,hg,z,_,hz,he⟩ := complete hd hc hu h
  refine ⟨g,hg,fun l hl => ?_⟩
  simpa only [hz (by omega),sub_zero,Pi.sub_apply] using he l hl
end
end Saxton.Log

-- Source: Conjectures/SaxtonCollapse.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

variable [Infinite K]

theorem D_adjusted (h : On (d.slab k p) n u)
    (hg : On (d.slab k (p-1)) n v) (hne : p = 0 → v = 0) :
    On (d.slab (k+1) p) n (push d.up u - push (d.D k) v) := by
  cases p with
  | zero =>
    rw [hne rfl]
    intro l hl
    simp only [Pi.sub_apply,push,Pi.zero_apply,map_zero,sub_zero]
    exact slab_up (h _ hl)
  | succ p => exact h.up.sub (On.D (p:=p) hg)

theorem close_next (h : Agree d r k (p+1) n u v) (hv : On (d.slab k p) (n+1) v)
    {w g : Co K V E} (hw : On (d.slab k (p-1)) (n+1) w)
    (hh : Local (d.wall r (k+1) p) (n+1) (push d.up v - push (d.D k) w - cob g)) :
    Local (d.wall r (k+2) (p+1)) (n+1) (cob (push d.up (push d.up u) - push (d.D (k+1)) g)) := by
  intro l hl
  have h₁ := ideal_up (h l hl)
  have h₂ := ideal_D (hh l hl)
  simp only [Pi.sub_apply,push,map_sub,D_up (hv l hl),D_D (hw l hl),sub_zero] at h₂
  rw [map_sub] at h₁
  rw [cob_sub,push_cob,push_cob,push_cob]
  convert Submodule.add_mem _ h₁ h₂ using 1
  abel

theorem collapse (hd : valid d.a d.cols) (hc : valid d.a d.coord)
    (h : Tower d d.goal k p n u) :
    ∃ j v, On (d.slab (k+j) (p-1)) n v ∧ (p = 0 → v = 0) ∧
      Local (d.wall d.goal (k+j+1) p) (n+1)
        (cob (push d.up (shiftBy d j u) - push (d.D (k+j)) v)) := by
  induction h with
  | base _ h =>
    refine ⟨0,0,zero_on _ _,fun _ => rfl,?_⟩
    intro l hl
    have he : push (d.D k) (0 : Co K V E) = 0 := by funext u;exact map_zero _
    simp only [Nat.add_zero,he,sub_zero,push_cob]
    exact ideal_up (h _ hl)
  | @next p n u v _ hv ha ih =>
    obtain ⟨j,w,hw,hne,he⟩ := ih
    obtain ⟨g,hg,hh⟩ := primitive hd hc (D_adjusted (hv.on.iterate j) hw hne) he
    refine ⟨j+1,g,hg,by simp,?_⟩
    rw [shift_succ]
    exact close_next (ha.iterate hv.on j) (hv.on.iterate j) hw hh
end
end Saxton.Log

-- Source: Conjectures/SaxtonBegin.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

variable [Infinite K]

theorem Tower.zero (d : Arrangement K V E) (r : Finset E → ℕ) (k p n : ℕ) :
    Tower d r k p n 0 := by
  induction p generalizing n with
  | zero =>
    refine Tower.base (zero_on _ _) ?_
    intro l _
    have h : cob (0 : Co K V E) l = 0 := by simpa using cob_sub (0:Co K V E) 0 l
    rw [h];exact Submodule.zero_mem _
  | succ p ih =>
    refine Tower.next (zero_on _ _) (ih (n+1)) ?_
    intro l _
    have h : cob (0 : Co K V E) l = 0 := by simpa using cob_sub (0:Co K V E) 0 l
    rw [h,Pi.zero_apply,map_zero,map_zero,sub_zero]
    exact Submodule.zero_mem _

theorem first_tower (hf : ∀ s, f ∈ d.wall r k p s) :
    Tower d r k p 0 (fun _ => f) := by
  have hh : Local (d.wall r k p) 1 (cob (fun _ => f)) := by
    intro l hl
    obtain ⟨s,rfl⟩ := List.length_eq_one_iff.mp hl.1
    rw [cob_cons,cob_nil,sub_zero]
    exact summand _ List.mem_cons_self (hf s)
  have ho : On (d.slab k p) 0 (fun _ : List (Finset E) => f) := fun _ _ => wall_le _ _ _ _ _ (hf ∅)
  cases p with
  | zero => exact .base ho hh
  | succ p =>
    refine Tower.next ho (Tower.zero _ _ _ _ _) ?_
    intro l hl
    rw [Pi.zero_apply,map_zero,sub_zero]
    exact ideal_up (hh _ hl)

omit [Infinite K] in
theorem shifted_const (d : Arrangement K V E) (j : ℕ) (f : Ω K V) :
    shiftBy d j (fun _ => f) = (fun _ => (d.up^[j]) f) := by
  induction j with
  | zero => rfl
  | succ j i => rw [shift_succ,i,Function.iterate_succ_apply'];rfl

theorem bump_constant (h : Tower d r k p 0 (fun _ => f)) (hd : d.D k f = 0)
    (hr : Rise d r z s) [CharZero K] :
    Tower d z (k+(p+1)) p 0 (fun _ => (d.up^[p+1]) f) := by
  have he : Local (d.wall z (k+1) (p+1)) 1
      (push (d.D k) (cob (fun _ => f))) := by
    intro l hl
    obtain ⟨s,rfl⟩ := List.length_eq_one_iff.mp hl.1
    simp only [push,cob_cons,cob_nil,sub_zero,hd]
    exact Submodule.zero_mem _
  rw [← shifted_const]
  exact h.improve hr he

theorem up_closed (hf : f ∈ d.slab k p) (hd : d.D k f = 0) (j : ℕ) :
    (d.up^[j]) f ∈ d.slab (k+j) p ∧ d.D (k+j) ((d.up^[j]) f) = 0 := by
  induction j with
  | zero => exact ⟨hf,hd⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨slab_up ih.1,?_⟩
    rw [← Nat.add_assoc,D_up ih.1,ih.2,map_zero]
end
end Saxton.Log

-- Source: Conjectures/SaxtonAllWalls.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

variable [CharZero K]

def Arrangement.initial (d : Arrangement K V E) (s : Finset E) :=
  min (d.goal s) (d.floorAt s + 1)

omit [CharZero K] in
theorem increase_one [Fintype E] (hr : d.initial ≤ r) (ht : r ≤ d.goal)
    (hne : r ≠ d.goal) : ∃ s z, Rise d r z s ∧ z ≤ d.goal ∧
      (∑ i, (d.goal i - z i)) < ∑ i, (d.goal i - r i) := by
  obtain ⟨s,hs⟩ : ∃ s, r s < d.goal s := by
    by_contra! h
    exact hne (le_antisymm ht h)
  let z := Function.update r s (r s + 1)
  have he : z s = r s+1 := Function.update_self _ _ _
  have hb (t) (h : t ≠ s) : z t = r t := Function.update_of_ne h _ _
  have h : Rise d r z s := by
    refine ⟨?_,he,hb⟩
    have hh := hr s
    rw [Arrangement.initial] at hh
    exact (min_le_iff.mp hh).resolve_left (not_le.mpr hs)
  refine ⟨s,z,h,?_,?_⟩
  · intro t
    rcases eq_or_ne t s with rfl|hh
    · rw [he];exact hs
    rw [hb _ hh];exact ht _
  exact sum_lt_sum (fun i _ => Nat.sub_le_sub_left (h.mono i) _)
    ⟨s,mem_univ _,by rw [he];omega⟩

theorem all_walls [Fintype E]
    (hr : d.initial ≤ r) (ht : r ≤ d.goal)
    (h : Tower d r k p 0 (fun _ => (d.up^[k]) f))
    (hd : d.D k ((d.up^[k]) f) = 0) :
    ∃ t, Tower d d.goal t p 0 (fun _ => (d.up^[t]) f) := by
  induction hn : (∑ i, (d.goal i - r i)) using Nat.strong_induction_on generalizing r k with
  | h n ih =>
    by_cases he : r = d.goal
    · exact ⟨k,he ▸ h⟩
    obtain ⟨s,z,hz,hg,hlt⟩ := increase_one hr ht he
    rw [hn] at hlt
    have hb := bump_constant h hd hz
    have hd' := (up_closed (h.on [] (by simp [Flag])) hd (p+1)).2
    rw [← Function.iterate_add_apply, Nat.add_comm (p+1) k] at hb hd'
    exact ih _ hlt (hr.trans hz.mono) hg hb hd' rfl
end
end Saxton.Log

-- Source: Conjectures/SaxtonLogarithmic.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  {x y : V} {f g : Ω K V} {P Q : V →ₗ[K] V} {t b : Pt K V}
  {F G : Submodule K V} {L A B : List V} {p N q : ℕ}

variable {E : Type} {d : Arrangement K V E} {j k n : ℕ}
  {r z : Finset E → ℕ} {s : Finset E} {l : List (Finset E)}
  {u v : List (Finset E) → Ω K V}

variable [CharZero K]

omit [CharZero K] in
theorem answer_value (hd : valid d.a d.cols) (hc : valid d.a d.coord) [Infinite K]
    (hu : On (d.slab k p) 0 u) (h : Local (d.wall d.goal k p) 1 (cob u)) :
    Global (d.pile k) p (u []) := by
  obtain ⟨g,_,v,hv,_,he⟩ := complete hd hc hu h
  have hh := he [] (by simp [Flag])
  simp only [cob_nil,sub_zero,ideal] at hh
  have h' : u [] = v := by apply sub_eq_zero.mp;simpa using hh
  rw [h'];exact mem_sections.mp hv

/-- The algebraic logarithmic comparison. Suppressing coordinate
denominators, a closed form satisfying the weak order conditions equals
a linear combination of the selected products up to an exact form. -/
theorem logarithmic [Fintype E] (hd : valid d.a d.cols) (hc : valid d.a d.coord)
    (h : ∀ s, f ∈ d.wall d.initial 0 p s) (h₀ : d.D 0 f = 0) :
    ∃ k g, g ∈ d.slab k (p-1) ∧
      Global (d.pile (k+1)) p (d.up^[k+1] f - d.D k g) := by
  have h₁ : d.initial ≤ d.goal := fun _ => min_le_left _ _
  obtain ⟨k,ht⟩ := all_walls (k:=0) (p:=p) (f:=f) le_rfl h₁ (first_tower h) h₀
  obtain ⟨j,v,hv,hneq,he⟩ := collapse hd hc ht
  have ha := answer_value hd hc (D_adjusted (ht.on.iterate j) hv hneq) he
  refine ⟨k+j,v [],hv _ (by simp [Flag]),?_⟩
  rw [shifted_const] at ha
  simp only [Pi.sub_apply,push] at ha
  rw [Function.iterate_succ_apply',show d.up^[k+j] f = d.up^[j] (d.up^[k] f) by rw [← Function.iterate_add_apply,Nat.add_comm]]
  exact ha
end
end Saxton.Log

-- Source: Conjectures/SaxtonCoordinates.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

def unitAt (K : Type) [Field K] (i : I) : I →₀ K := Finsupp.single i 1

def dir (K : Type) [Field K] (i : I) : Pt K (I →₀ K) := Finsupp.lapply i

def atPoint (y : I → K) : Pt K (I →₀ K) := Finsupp.linearCombination K y

def linear (K : Type) [Field K] (I : Type) :
    (I →₀ K) →ₗ[K] MvPolynomial I K := Finsupp.linearCombination K X

@[simp] theorem unit_eq (y : I → K) (i : I) : atPoint y (unitAt K i) = y i := by
  simp [atPoint,unitAt]

@[simp] theorem linear_unit (K : Type) [Field K] (i : I) :
    linear K I (unitAt K i) = X i := by simp [linear,unitAt]

theorem dir_unit [DecidableEq I] (K : Type) [Field K] (i j : I) :
    dir K i (unitAt K j) = if j = i then 1 else 0 := by
  simp [dir,unitAt,Finsupp.single_apply]

theorem unit_ne (K : Type) [Field K] (i : I) : unitAt K i ≠ 0 := by simp [unitAt]

theorem unit_inj (K : Type) [Field K] : Function.Injective (unitAt (I:=I) K) := by
  intro i j h
  have he := congrArg (dir K i) h
  simpa [dir_unit,eq_comm] using he

theorem eval_linear (v : I →₀ K) (y : I → K) :
    eval y (linear K I v) = atPoint y v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x z h₁ h₂ => simp [h₁,h₂]
  | single i c => simp [linear,atPoint,smul_eq_C_mul]

def polyFun (I K : Type) [Field K] :
    MvPolynomial I K →ₗ[K] ((I → K) → K) where
  toFun P y := eval y P
  map_add' _ _ := by ext;simp
  map_smul' a P := by ext;simp [smul_eq_C_mul]

variable [Infinite K]

theorem poly_inv : ∃ u : ((I → K) → K) →ₗ[K] MvPolynomial I K,
    u.comp (polyFun I K) = LinearMap.id := by
  refine LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr ?_)
  intro p q hp
  exact MvPolynomial.funext fun z => congrFun hp z

def readPoly (l : List (Pt K (I →₀ K))) : Ω K (I →₀ K) →ₗ[K] MvPolynomial I K :=
  (Classical.choose poly_inv).comp
    ({ toFun := fun f y => f (atPoint y) l, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Ω K (I →₀ K) →ₗ[K] ((I → K) → K))

theorem read_eq (l : List (Pt K (I →₀ K))) (P : MvPolynomial I K)
    (h : ∀ y, f (atPoint y) l = eval y P) : readPoly l f = P := by
  have he := congrArg (fun q : MvPolynomial I K →ₗ[K] MvPolynomial I K => q P)
    (Classical.choose_spec (poly_inv (I:=I) (K:=K)))
  change Classical.choose poly_inv (fun y => f (atPoint y) l) = _
  rw [show (fun y => f (atPoint y) l) = polyFun I K P from _root_.funext h]
  exact he
end
end Saxton.Log

-- Source: Conjectures/SaxtonRead.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable [Infinite K] {l : List (Pt K (I →₀ K))}

omit [Infinite K] in
theorem Fit.as_poly (h : Fit F N p q f) (l : List (Pt K (I →₀ K))) :
    ∃ P : MvPolynomial I K, ∀ y, f (atPoint y) l = eval y P := by
  induction h generalizing l with
  | unit =>
    exact ⟨C (un (0:Pt K (I →₀ K)) l),fun y => by rw [eval_C];rfl⟩
  | times x _ i =>
    obtain ⟨P,hP⟩ := i l
    exact ⟨linear K I x * P,fun y => by rw [tens_apply,hP,map_mul,eval_linear]⟩
  | @out _ _ _ f x hf ih =>
    clear hf
    induction l generalizing f with
    | nil => exact ⟨0,fun y => by rw [wedge_nil,map_zero]⟩
    | cons a l il =>
      obtain ⟨P,hP⟩ := ih l
      obtain ⟨Q,hQ⟩ := il (f:=remove a f) (fun u => ih (a::u))
      exact ⟨C (a x)*P-Q,fun y => by simp [wedge_cons,hP,hQ]⟩
  | zero => exact ⟨0,fun y => by simp⟩
  | add _ _ i j =>
    obtain ⟨P,hP⟩ := i l
    obtain ⟨Q,hQ⟩ := j l
    exact ⟨P+Q,fun z => by simp [hP,hQ]⟩
  | scale c _ i =>
    obtain ⟨P,hP⟩ := i l
    exact ⟨C c * P,fun z => by simp [hP]⟩
  | relax _ _ i => exact i l

theorem Fit.eval_read (h : Fit F N p q f) (y : I → K) (l : List (Pt K (I →₀ K))) :
    eval y (readPoly l f) = f (atPoint y) l := by
  obtain ⟨P,hP⟩ := h.as_poly l
  rw [read_eq _ _ hP,hP]

theorem Fit.read_times (h : Fit F N p q f) (v : I →₀ K) (l : List (Pt K (I →₀ K))) :
    readPoly l (tens v f) = linear K I v * readPoly l f := by
  apply read_eq
  intro y
  rw [tens_apply,map_mul,eval_linear,h.eval_read]

theorem read_remove (f : Ω K (I →₀ K)) (t : Pt K (I →₀ K)) (l) :
    readPoly (t::l) f = readPoly l (remove t f) := rfl
end
end Saxton.Log

-- Source: Conjectures/SaxtonAlong.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable [Infinite K] {l : List (Pt K (I →₀ K))}

theorem read_wedge (x : I →₀ K) (f : Ω K (I →₀ K)) (t : Pt K (I →₀ K)) (l) :
    readPoly (t::l) (wedge x f) =
      t x • readPoly l f - readPoly l (wedge x (remove t f)) := by
  rw [read_remove,rem_wedge,map_sub,map_smul]

theorem read_nil (x : I →₀ K) (f : Ω K (I →₀ K)) : readPoly [] (wedge x f) = 0 :=
  read_eq _ _ (fun _ => by rw [map_zero,wedge_nil])

omit [Infinite K] in
theorem deriv_linear [DecidableEq I] (i : I) (v : I →₀ K) :
    pderiv i (linear K I v) = C (dir K i v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x z h₁ h₂ => simp [h₁,h₂]
  | single j c =>
    rw [linear,Finsupp.linearCombination_single,smul_eq_C_mul,pderiv_C_mul,pderiv_X]
    by_cases h : j = i <;> simp [h,dir,Ne.symm]

theorem read_un (l : List (Pt K (I →₀ K))) :
    readPoly l un = C (un (0:Pt K (I →₀ K)) l) := by
  exact read_eq _ _ fun _ => by rw [eval_C];rfl

theorem Fit.along_eval [DecidableEq I] (h : Fit F N p q f) (i : I) (y : I → K)
    (l : List (Pt K (I →₀ K))) :
    along (dir K i) f (atPoint y) l = eval y (pderiv i (readPoly l f)) := by
  induction h generalizing l with
  | unit =>
    rw [read_un,pderiv_C,map_zero,along_apply]
    exact slope_const _
  | times x h ih =>
    rw [along_tens _ _ h.line,h.read_times,Derivation.leibniz,deriv_linear]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,tens_apply,ih]
    simp only [map_add,map_mul,eval_linear,h.eval_read,eval_C]
    ring
  | @out _ _ _ f x hf ih =>
    clear hf
    induction l generalizing f with
    | nil => rw [along_wedge,wedge_nil,read_nil,map_zero,map_zero]
    | cons a l il =>
      rw [along_wedge,wedge_cons,rem_along,← along_wedge,ih,il (f:=remove a f)
        (fun r => ih (a::r)),read_wedge,map_sub]
      simp [smul_eq_C_mul]
  | zero => simp
  | add _ _ i j => simp [i,j]
  | scale c _ i => simp [i,smul_eq_C_mul]
  | relax _ _ i => exact i l
end
end Saxton.Log

-- Source: Conjectures/SaxtonDirectional.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable [Infinite K] {l : List (Pt K (I →₀ K))}

def axes (K : Type) [Field K] (L : List I) := L.map (unitAt K)

def dirs (K : Type) [Field K] (L : List I) := L.map (dir K)

omit [Infinite K] in
theorem stock_remove (b : Pt K (I →₀ K)) (L : List (I →₀ K)) (f : Ω K (I →₀ K)) :
    remove b (stock L f) = stock L (remove b f) := by
  induction L with
  | nil => rfl
  | cons x L i => rw [stock_cons,rem_tens,i,stock_cons]

variable {w : (I →₀ K) → ℕ} {k : ℕ}

theorem dir_step (x : I →₀ K) (v : List (I →₀ K)) (b : Pt K (I →₀ K)) :
    remove b (diff w k (x::v) f) + diff w k (x::v) (remove b f) =
      tens x (remove b (diff w k v f) + diff w k v (remove b f)) -
      (↑(w x+k):K) • b x • stock v f := by
  rw [diff_cons,map_sub,rem_tens,map_smul,rem_wedge,stock_remove,smul_sub,
      diff_cons,map_add]
  abel

omit [Infinite K] in
theorem axes_cons (K : Type) [Field K] (i : I) (L : List I) :
    axes K (i::L) = unitAt K i :: axes K L := rfl

theorem dir_miss [DecidableEq I] (hi : i ∉ L) (w : (I →₀ K) → ℕ) (k : ℕ) (f : Ω K (I →₀ K)) :
    remove (dir K i) (diff w k (axes K L) f) + diff w k (axes K L) (remove (dir K i) f) =
      stock (axes K L) (along (dir K i) f) := by
  induction L with
  | nil =>
    change along _ f - exterior (remove _ f) + exterior (remove _ f) = along _ f
    rw [sub_add_cancel]
  | cons j L ih =>
    have ⟨hij,hL⟩ : i ≠ j ∧ i ∉ L := by simpa using hi
    rw [axes_cons,dir_step,dir_unit,if_neg (Ne.symm hij),zero_smul,smul_zero,
      sub_zero,stock_cons,ih hL]

theorem dir_hit [DecidableEq I] (hi : i ∈ L) (hn : L.Nodup)
    (w : (I →₀ K) → ℕ) (k : ℕ) (f : Ω K (I →₀ K)) :
    remove (dir K i) (diff w k (axes K L) f) + diff w k (axes K L) (remove (dir K i) f) =
      stock (axes K L) (along (dir K i) f) -
        (↑(w (unitAt K i)+k):K) • stock (axes K (L.erase i)) f := by
  induction L with
  | nil => contradiction
  | cons j L ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hn
    by_cases h : j = i
    · subst j
      rw [List.erase_cons_head,axes_cons,dir_step,dir_unit,if_pos rfl,
        one_smul,stock_cons,dir_miss hj]
    rw [List.erase_cons_tail (show (j == i) ≠ true by simpa using h),axes_cons,dir_step,dir_unit,
      if_neg h,zero_smul,smul_zero,sub_zero,stock_cons,axes_cons,stock_cons,
      ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h)) hl,map_sub,map_smul]
end
end Saxton.Log

-- Source: Conjectures/SaxtonStockCoeff.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

def meter (L : List I) : I →₀ ℕ := (L.map fun i => Finsupp.single i (1:ℕ)).sum

@[simp] theorem meter_cons (i : I) (L : List I) :
    meter (i::L) = Finsupp.single i 1 + meter L := by simp [meter]

theorem meter_map [DecidableEq I] (hn : L.Nodup) :
    meter L = target (fun _ => 1) L.toFinset := by
  induction L with
  | nil => simp [meter,target]
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
    rw [meter_cons,ih hL,target,target,List.toFinset_cons,sum_insert (by simpa using hi)]

theorem meter_erase [DecidableEq I] (hi : i ∈ L) :
    meter L = Finsupp.single i 1 + meter (L.erase i) := by
  have he := List.perm_cons_erase hi
  exact (he.map fun j => Finsupp.single j (1:ℕ)).sum_eq.trans (meter_cons i _)

variable [Infinite K]

omit [Infinite K] in
theorem stock_eval (L : List I) (f : Ω K (I →₀ K)) (l : List (Pt K (I →₀ K)))
    (P : MvPolynomial I K) (hp : ∀ y, f (atPoint y) l = eval y P) :
    ∃ Q : MvPolynomial I K, (∀ y, stock (axes K L) f (atPoint y) l = eval y Q) ∧
      ∀ m, Q.coeff (meter L + m) = P.coeff m := by
  induction L with
  | nil => exact ⟨P,hp,fun _ => by rw [show meter ([]:List I) = 0 from rfl,zero_add]⟩
  | cons i L ih =>
    obtain ⟨Q,hQ,he⟩ := ih
    refine ⟨X i * Q,?_,?_⟩
    · intro y
      rw [axes_cons,stock_cons,tens_apply,unit_eq,hQ,map_mul,eval_X]
    intro m
    rw [meter_cons,add_assoc,coeff_X_mul,he]

theorem stock_coeff (L : List I) (f : Ω K (I →₀ K)) (l : List (Pt K (I →₀ K)))
    (P : MvPolynomial I K) (hp : ∀ y, f (atPoint y) l = eval y P) (m : I →₀ ℕ) :
    (readPoly l (stock (axes K L) f)).coeff (meter L + m) = P.coeff m := by
  obtain ⟨Q,hQ,he⟩ := stock_eval L f l P hp
  rw [read_eq _ _ hQ,he]
end
end Saxton.Log

-- Source: Conjectures/SaxtonExact.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable [Infinite K] {l : List (Pt K (I →₀ K))}

variable [DecidableEq I] {w : (I →₀ K) → ℕ} {k : ℕ} {m : I →₀ ℕ}

theorem shift_erase (hi : i ∈ L) (h : Degree N p f) (l : List (Pt K (I →₀ K))) :
    (readPoly l (stock (axes K (L.erase i)) f)).coeff (meter L + m) =
      (readPoly l f).coeff (m + Finsupp.single i 1) := by
  have he : meter L + m = meter (L.erase i) + (m + Finsupp.single i 1) := by
    rw [meter_erase hi];abel
  rw [he,stock_coeff _ _ _ _ (fun y => (h.eval_read y l).symm)]

omit [DecidableEq I] in
theorem no_constant (f : Ω K (I →₀ K)) (w : (I →₀ K) → ℕ) (k : ℕ) (L : List I) :
    readPoly [] (diff w k (axes K L) f) = 0 := by
  apply read_eq
  intro y
  rw [map_zero]
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [axes_cons,diff_cons]
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,wedge_nil,tens_apply,ih]
    ring

/-- The coefficient used for the period is zero on exact forms. -/
theorem exact_zero (A : List I) (hn : L.Nodup)
    (hw : ∀ i ∈ A, i ∈ L ∧ w (unitAt K i) + k = m i + 1) (hf : Degree N p f) :
    (readPoly (dirs K A) (diff w k (axes K L) f)).coeff (meter L + m) = 0 := by
  induction A generalizing f N p with
  | nil => rw [show dirs K ([]:List I) = [] from rfl,no_constant];simp
  | cons i A ih =>
    obtain ⟨hi,he⟩ := hw i List.mem_cons_self
    have hh := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
      (hf.rem (adapt_bot 0 (dir K i))).degree
    have ha := stock_coeff L (along (dir K i) f) (dirs K A) (pderiv i (readPoly (dirs K A) f))
      (fun y => hf.along_eval i y _) m
    rw [show dirs K (i::A) = dir K i :: dirs K A from rfl,read_remove,
      eq_sub_of_add_eq (dir_hit hi hn w k f),map_sub,map_sub,map_smul,coeff_sub,coeff_sub,
      coeff_smul,hh,sub_zero,ha,coeff_pderiv,shift_erase hi hf,he,smul_eq_mul]
    push_cast
    ring
end
end Saxton.Log

-- Source: Conjectures/SaxtonExtraOrder.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

theorem removed_volume (h : unitAt K i ∉ F) (L : List I) :
    Fit F ((axes K L).length - 1) ((axes K L).length - 1) (occ F (axes K L))
      (remove (dir K i) (volume (axes K L))) := by
  induction L with
  | nil =>
    rw [show axes K ([]:List I) = [] from rfl,volume,rem_un]
    exact .zero
  | cons j L ih =>
    rw [axes_cons,List.length_cons,Nat.succ_sub_one,volume,rem_wedge,occ_cons]
    apply Fit.sub
    · by_cases he : j = i
      · subst j
        rw [wt_out h,zero_add]
        exact .scale _ (volume_fit _ _)
      rw [dir_unit,if_neg he,zero_smul];exact .zero
    cases L with
    | nil =>
      rw [show axes K ([]:List I) = [] from rfl,volume,rem_un,map_zero]
      exact .zero
    | cons j' L =>
      rw [axes_cons,List.length_cons,Nat.succ_sub_one] at ih
      rw [axes_cons,List.length_cons]
      exact Fit.out _ ih

theorem volume_extra {x : I →₀ K} (h : unitAt K i ∉ F)
    (hx : x ∈ F) (hn : dir K i x ≠ 0) (hl : i ∈ L)
    (he : wedge x (volume (axes K L)) = (0:Ω K (I →₀ K))) :
    Fit F (axes K L).length (axes K L).length (occ F (axes K L)+1)
      (volume (axes K L)) := by
  have heq := congrArg (remove (dir K i)) he
  rw [rem_wedge,map_zero,sub_eq_zero] at heq
  have hh := Fit.out x (removed_volume h L)
  have hc : 1 ≤ (axes K L).length := List.length_pos_of_mem (List.mem_map_of_mem (f:=unitAt K) hl)
  rw [Nat.sub_add_cancel hc,wt_mem hx,add_comm,← heq] at hh
  simpa only [inv_smul_smul₀ hn] using Fit.scale (dir K i x)⁻¹ hh
end
end Saxton.Log

-- Source: Conjectures/SaxtonPowers.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

def copies (b : I → ℕ) (L : List I) := L.flatMap (fun i => List.replicate (b i) i)

theorem copies_sub (b : I → ℕ) (L : List I) : copies b L ⊆ L := by
  intro i hi
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hi
  exact (List.mem_replicate.mp h).2.symm ▸ hj

theorem axes_sub {A : List I} (h : A ⊆ L) : axes K A ⊆ axes K L :=
  List.map_subset _ h

theorem meter_append (A L : List I) : meter (A++L) = meter A + meter L := by
  simp [meter]

theorem meter_replicate (i : I) (k : ℕ) :
    meter (List.replicate k i) = Finsupp.single i k := by
  induction k with
  | zero => simp [meter]
  | succ k ih => rw [List.replicate_succ,meter_cons,ih,← Finsupp.single_add,add_comm]

theorem copies_sum (b : I → ℕ) (L : List I) :
    meter (copies b L) = (L.map fun i => Finsupp.single i (b i)).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [copies,List.flatMap_cons,meter_append,meter_replicate,← copies,ih,List.map_cons,List.sum_cons]

theorem copies_len (b : I → ℕ) (L : List I) :
    (copies b L).length = (L.map b).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [copies,List.flatMap_cons,List.length_append,List.length_replicate,← copies,ih,
      List.map_cons,List.sum_cons]

def baseWt (K : Type) [Field K] (b : I → ℕ) : (I →₀ K) → ℕ :=
  Function.extend (unitAt K) (fun i => b i + 1) (fun _ => 0)

theorem base_unit (K : Type) [Field K] (b : I → ℕ) (i : I) :
    baseWt K b (unitAt K i) = b i + 1 := (unit_inj K).extend_apply _ _ _

theorem base_mass (F : Submodule K (I →₀ K)) (b : I → ℕ) (L : List I) :
    mass (baseWt K b) F (axes K L) = occ F (axes K L) + occ F (axes K (copies b L)) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have h : occ F (axes K (List.replicate (b i) i)) = b i * wt F (unitAt K i) := by
      simp [occ,axes,List.map_replicate,List.sum_replicate]
    rw [axes_cons,mass_cons,base_unit,copies,List.flatMap_cons,← copies,ih]
    have h' : ∀ A B : List I, axes K (A++B) = axes K A ++ axes K B :=
      fun _ _ => List.map_append
    rw [h',occ_append,h]
    simp only [occ,List.map_cons,List.sum_cons]
    ring

end
end Saxton.Log

-- Source: Conjectures/SaxtonTerms.lean
namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

def index {L : Type} [Fintype L] (f : L → I) := ∑ j, Finsupp.single (f j) (1:ℕ)

def vector (c : I → J → K) (R : Finset I) (B : Finset J) (f : B → R) :=
  ∏ j : B, c (f j) j

theorem prod_mono {L : Type} (s : Finset L) (d : L → I →₀ ℕ) (w : L → K) :
    ∏ j ∈ s, monomial (d j) (w j) = monomial (∑ j ∈ s, d j) (∏ j ∈ s, w j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [prod_insert hx,sum_insert hx,prod_insert hx,ih,MvPolynomial.monomial_mul]

theorem expand [DecidableEq J] (c : I → J → K) (R : Finset I) (B : Finset J) :
    product c R B =
      ∑ f : B → R, monomial (index fun j => (f j).val) (vector c R B f) := by
  classical
  have h (j : J) : col c R j =
      ∑ i : R, monomial (Finsupp.single i.val 1) (c i j) := by
    rw [col,← sum_attach R]
    simp only [C_mul_X_eq_monomial]
    rfl
  rw [product,← prod_attach B]
  simp_rw [h]
  change (∏ j : B, ∑ i : R, monomial (Finsupp.single i.val 1) (c i j)) = _
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun f _ => prod_mono _ _ _

theorem weight_sum [DecidableEq J] [DecidableEq I] (c : I → J → K) (a : I → ℕ) (R : Finset I) (B : Finset J) :
    weight c a R B =
      ∑ f : B → R, if index (fun j => (f j).val) = target a R then vector c R B f else 0 := by
  simp only [weight,expand,coeff_sum,coeff_monomial]

theorem idx_hit [DecidableEq I] {L : Type} [Fintype L] (f : L → I) (S : Finset I) :
    ∑ i ∈ S, index f i = (univ.filter (fun j => f j ∈ S)).card := by
  simp only [index,Finsupp.finsetSum_apply]
  rw [sum_comm]
  simp [Finsupp.single_apply]

theorem idx_zero [DecidableEq I] {L : Type} [Fintype L] (f : L → I) {i : I}
    (h : ∀ j, f j ≠ i) : index f i = 0 := by
  simp [index,Finsupp.finsetSum_apply,h]

end
end Saxton

-- Source: Conjectures/SaxtonSeparate.lean
namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable {T : Finset I}

def liftRows (h : S ⊆ R) (f : B → S) : B → R := fun j => ⟨(f j).val,h (f j).property⟩

omit [DecidableEq I] [DecidableEq J] in
theorem lift_inj (h : S ⊆ R) : Function.Injective (liftRows (B:=B) h) :=
  fun _ _ he => funext fun j => Subtype.ext (congrArg (fun k : R => k.val) (congrFun he j))

omit [DecidableEq J] in
theorem index_mem (h : Disjoint S T)
    (f : B → R) (g : D → T) (hb : B.card = budget a S)
    (he : index (fun j => (f j).val) + index (fun j => (g j).val) = target a (S ∪ T)) :
    ∀ j, (f j).val ∈ S := by
  have hh (i : I) (hi : i ∈ S) : index (fun j => (f j).val) i = a i := by
    have hg : index (fun j => (g j).val) i = 0 :=
      idx_zero _ (fun j he => disjoint_left.mp h hi (he ▸ (g j).property))
    have hu := DFunLike.congr_fun he i
    simpa [hg,target_apply,hi] using hu
  have hq := sum_congr (s₁:=S) (s₂:=S) rfl hh
  rw [idx_hit,← show budget a S = ∑ i ∈ S, a i from rfl,← hb] at hq
  have hu : univ.filter (fun j => (f j).val ∈ S) = univ := by
    exact eq_of_subset_of_card_le (filter_subset _ _) (by rw [hq,card_univ,Fintype.card_coe])
  intro j
  have hh' : j ∈ univ.filter (fun j => (f j).val ∈ S) := by rw [hu];exact mem_univ _
  exact (mem_filter.mp hh').2

omit [DecidableEq J] in
theorem hit_equiv (h : Disjoint S T) (f : B → S) (g : D → T) :
    index (fun j => (f j).val) + index (fun j => (g j).val) = target a (S ∪ T) ↔
    index (fun j => (f j).val) = target a S ∧ index (fun j => (g j).val) = target a T := by
  have hg : ∀ i ∈ S, index (fun j => (g j).val) i = 0 :=
    fun i hi => idx_zero _ (fun j he => disjoint_left.mp h hi (he ▸ (g j).property))
  rw [target,sum_union h]
  refine ⟨fun he => ?_,fun ⟨h₁,h₂⟩ => congrArg₂ (· + ·) h₁ h₂⟩
  have he' : index (fun j => (f j).val) = target a S := by
    ext i
    by_cases hi : i ∈ S
    · have ht := DFunLike.congr_fun he i
      change (index _ + index _ : I →₀ ℕ) i = (target a S + target a T) i at ht
      simpa [hg i hi,target_apply,hi,disjoint_left.mp h hi] using ht
    · rw [idx_zero (i:=i) (fun j => (f j).val) (fun j he => hi (he ▸ (f j).property)),target_apply,if_neg hi]
  rw [he'] at he
  exact ⟨he',add_left_cancel he⟩

end
end Saxton

-- Source: Conjectures/SaxtonFactor.lean
namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable {T : Finset I}

omit [DecidableEq J] in
theorem reduce_col (h : Disjoint S T) {j : J} (hc : ∀ i ∈ S, c i j = 0) :
    col c (S ∪ T) j = col c T j := by
  rw [col,sum_union h,sum_eq_zero (fun i hi => by rw [hc i hi,map_zero,zero_mul]),zero_add]
  rfl

theorem reduce_product (h : Disjoint S T) (h' : Disjoint B D)
    (hc : ∀ i ∈ S, ∀ j ∈ D, c i j = 0) :
    product c (S ∪ T) (B ∪ D) = product c (S ∪ T) B * product c T D := by
  rw [product,prod_union h']
  exact congrArg _ (prod_congr rfl fun j hj => reduce_col h (fun i hi => hc i hi j hj))

theorem sep_sum (h : Disjoint S T) (hb : B.card = budget a S) (g : D → T) (c : I → J → K) :
    (∑ f : B → ↥(S ∪ T), if index (fun j => (f j).val) + index (fun j => (g j).val) =
      target a (S ∪ T) then vector c (S ∪ T) B f * vector c T D g else 0)
    = weight c a S B * (if index (fun j => (g j).val) = target a T then vector c T D g else 0) := by
  rw [weight_sum,sum_mul]
  symm
  refine Fintype.sum_of_injective _ (lift_inj (B:=B) (show S ⊆ S ∪ T from subset_union_left)) _ _ ?_ ?_
  · intro f hf
    apply if_neg
    intro he
    exact hf ⟨fun j => ⟨(f j).val,index_mem h f g hb he j⟩,rfl⟩
  · intro f
    simp only [liftRows,hit_equiv h,vector]
    split_ifs <;> simp_all

theorem weight_factor (h : Disjoint S T) (h' : Disjoint B D)
    (hc : ∀ i ∈ S, ∀ j ∈ D, c i j = 0) (hb : B.card = budget a S) :
    weight c a (S ∪ T) (B ∪ D) = weight c a S B * weight c a T D := by
  rw [weight,reduce_product h h' hc,expand,expand,mul_sum,coeff_sum,weight_sum c a T,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  simp only [sum_mul,coeff_sum,MvPolynomial.monomial_mul,coeff_monomial]
  exact sep_sum h hb g c

end
end Saxton

-- Source: Conjectures/SaxtonSplit.lean
namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable {T : Finset I}

omit [DecidableEq J] in
theorem budget_sum (a : I → ℕ) (h : Disjoint S T) :
    budget a (S ∪ T) = budget a S + budget a T := sum_union h

theorem split_support (c : I → J → K) (D : Finset J) (S T : Finset I) :
    hits c D (S ∪ T) = hits c D S ∪ hits c (D \ hits c D S) T := by
  ext j
  simp only [in_hits,mem_union,mem_sdiff]
  grind

omit [DecidableEq I] [DecidableEq J] in
theorem restrict (h : Expands c a R D) (hs : S ⊆ R) :
    Expands c a S (hits c D S) := by
  intro T ht hn
  have he : hits c (hits c D S) T = hits c D T := by
    ext j
    simp only [in_hits]
    exact ⟨fun ⟨⟨hj,_⟩,hx⟩ => ⟨hj,hx⟩,fun ⟨hj,x,hx,hn⟩ =>
      ⟨⟨hj,x,ht hx,hn⟩,x,hx,hn⟩⟩
  rw [he];exact h _ (ht.trans hs) hn

theorem residual (h : Expands c a R D) (hs : S ⊆ R)
    (he : budget a S + S.card = (hits c D S).card + 1) :
    Expands c a (R \ S) (D \ hits c D S) := by
  intro T ht hn
  have hu : Disjoint S T := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (ht hj)).2 hi
  have hh := h (S ∪ T) (union_subset hs (ht.trans sdiff_subset)) (hn.mono subset_union_right)
  rw [budget_sum _ hu,card_union_of_disjoint hu,split_support] at hh
  have hc := card_union_le (hits c D S) (hits c (D \ hits c D S) T)
  omega

theorem split_survives (hs : S ⊆ R) (hl : Survives c a S (hits c D S))
    (hr : Survives c a (R \ S) (D \ hits c D S)) : Survives c a R D := by
  obtain ⟨B₁,h₁,b₁,v₁⟩ := hl
  obtain ⟨B₂,h₂,b₂,v₂⟩ := hr
  have hu : S ∪ (R \ S) = R := union_sdiff_of_subset hs
  have hd : Disjoint S (R \ S) := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have hb : Disjoint B₁ B₂ := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (h₂ hj)).2 (h₁ hi)
  have hz : ∀ i ∈ S, ∀ j ∈ B₂, c i j = 0 := by
    intro i hi j hj
    obtain ⟨hj',hn⟩ := mem_sdiff.mp (h₂ hj)
    by_contra hh;exact hn (in_hits.mpr ⟨hj',i,hi,hh⟩)
  refine ⟨B₁ ∪ B₂,union_subset (h₁.trans (hits_sub _ _ _)) (h₂.trans sdiff_subset),?_,?_⟩
  · rw [card_union_of_disjoint hb,b₁,b₂,← budget_sum _ hd,hu]
  · have hv := weight_factor hd hb hz b₁
    rw [hu] at hv
    rw [hv];exact mul_ne_zero v₁ v₂

end
end Saxton

-- Source: Conjectures/SaxtonTight.lean
namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

structure Tight (c : I → J → K) (a : I → ℕ) (R : Finset I) (D : Finset J) : Prop where
  size : 2 ≤ R.card
  pos : Positive a R
  all : hits c D R = D
  exact_size : budget a R + R.card = D.card + 1
  strict : ∀ S ⊂ R, S.Nonempty → budget a S + S.card ≤ (hits c D S).card

omit [DecidableEq J] in
theorem singleton (i : I) (h : Expands c a {i} D) : Survives c a {i} D := by
  have hn := h {i} subset_rfl (singleton_nonempty _)
  simp only [budget,sum_singleton,card_singleton,Nat.add_le_add_iff_right] at hn
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq hn
  have he : product c {i} B = C (∏ j ∈ B, c i j) * X i ^ (a i) := by
    simp [product,col,prod_mul_distrib,hb]
  refine ⟨B,hB.trans (hits_sub _ _ _),by simpa [budget] using hb,?_⟩
  rw [weight,he,C_mul_X_pow_eq_monomial]
  simp only [target,sum_singleton,coeff_monomial,ite_true]
  exact prod_ne_zero_iff.mpr fun j hj => by simpa using (in_hits.mp (hB hj)).2

omit [DecidableEq I] in
theorem trim {j : J} (h : ∀ S ⊆ R, S.Nonempty → budget a S + S.card ≤ (hits c D S).card) :
    Expands c a R (D.erase j) := by
  intro S hs hn
  have he : hits c (D.erase j) S = (hits c D S).erase j := by
    ext l;simp only [in_hits,mem_erase];tauto
  rw [he]
  apply (h S hs hn).trans
  rw [card_erase_eq_ite];split <;> omega

end
end Saxton

-- Source: Conjectures/SaxtonColumns.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

variable {c : I → J → K} {D B : Finset J} {u : J}

def vec (c : I → J → K) (R : Finset I) (u : J) : I →₀ K :=
  ∑ i ∈ R, c i u • unitAt K i

theorem coord_vec (hi : i ∈ R) (c : I → J → K) (u : J) :
    dir K i (vec c R u) = c i u := by
  simp [vec,map_sum,dir_unit,hi]

theorem linear_vec (c : I → J → K) (R : Finset I) (u : J) :
    linear K I (vec c R u) = col c R u := by
  simp [vec,col,smul_eq_C_mul]

theorem sum_wedge (R : Finset I) (v : I → I →₀ K) (f : Ω K (I →₀ K))
    (h : ∀ i ∈ R, wedge (v i) f = 0) : wedge (∑ i ∈ R, v i) f = 0 := by
  induction R using Finset.induction_on with
  | empty => rw [sum_empty,wedge_zero]
  | @insert i R hi ih =>
    rw [sum_insert hi,wedge_add,h i (mem_insert_self _ _),
      ih (fun j hj => h j (mem_insert_of_mem hj)),zero_add]

theorem vec_wedge (hr : ∀ i ∈ R, i ∈ L) (c : I → J → K) (u : J) :
    wedge (vec c R u) (volume (axes K L)) = (0:Ω K (I →₀ K)) := by
  apply sum_wedge
  intro i hi
  have hm : unitAt K i ∈ axes K L := List.mem_map_of_mem (hr i hi)
  rw [wedge_smul,wedge_mem hm,smul_zero]

def make (c : I → J → K) (R : Finset I) (D : Finset J) (b : I → ℕ) (L : List I) :
    Arrangement K (I →₀ K) (↥R ⊕ ↥D) where
  a := Sum.elim (fun i => unitAt K i.val) (fun j => vec c R j.val)
  cols := D.toList.map (vec c R)
  coord := axes K L
  w := baseWt K b

theorem columns_valid (h : hits c D R = D) (b : I → ℕ) (L : List I) :
    valid (make c R D b L).a (make c R D b L).cols := by
  intro v hv
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
  have hm := Finset.mem_toList.mp hj
  refine ⟨?_,Sum.inr ⟨j,hm⟩,rfl⟩
  obtain ⟨i,hi,hx⟩ := (in_hits.mp (show j ∈ hits c D R by rw [h];exact hm)).2
  intro he
  apply hx
  rw [← coord_vec hi c j,he,map_zero]

theorem axes_valid [DecidableEq I] (hr : L.toFinset = R) (c : I → J → K) (D : Finset J)
    (b : I → ℕ) : valid (make c R D b L).a (make c R D b L).coord := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  exact ⟨unit_ne _ _,Sum.inl ⟨i,hr ▸ List.mem_toFinset.mpr hi⟩,rfl⟩

end
end Saxton.Log

-- Source: Conjectures/SaxtonProducts.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

def factors (A : List (I →₀ K)) := (A.map (linear K I)).prod

theorem factors_cons (v : I →₀ K) (A : List (I →₀ K)) :
    factors (v::A) = linear K I v * factors A := by simp [factors]

theorem factors_append (A B : List (I →₀ K)) :
    factors (A ++ B) = factors A * factors B := by simp [factors]

theorem factors_axis (A : List I) (P : MvPolynomial I K) (m : I →₀ ℕ) :
    (factors (axes K A) * P).coeff (meter A + m) = P.coeff m := by
  induction A with
  | nil => simp [factors,axes,meter]
  | cons i A ih =>
    rw [axes_cons,factors_cons,linear_unit,mul_assoc,meter_cons,add_assoc,coeff_X_mul,ih]

theorem factors_col [DecidableEq J] {U : List J} (h : U.Nodup) (c : I → J → K)
    (R : Finset I) : factors (U.map (vec c R)) = product c R U.toFinset := by
  rw [product,List.prod_toFinset _ h]
  simp [factors,Function.comp_def,linear_vec]

variable [Infinite K] {M : List (I →₀ K)} {m : I →₀ ℕ}

theorem out_zero (v : I →₀ K) (l : List (Pt K (I →₀ K))) (P : MvPolynomial I K)
    (h : ∀ u, (P * readPoly u f).coeff m = 0) :
    (P * readPoly l (wedge v f)).coeff m = 0 := by
  induction l generalizing f with
  | nil => simp [read_nil]
  | cons t l ih =>
    have he := ih (f:=remove t f) (fun u => h (t::u))
    rw [read_wedge,mul_sub,mul_smul_comm,coeff_sub,coeff_smul,h,he,smul_zero,sub_zero]

/-- Only complementary sublists of the correct length contribute to
the coefficient of a selected product. -/
theorem global_zero (hg : Global M p f) (P : MvPolynomial I K)
    (h : ∀ A : List (I →₀ K), A.Sublist M → A.length+p = M.length →
      (P * factors A).coeff m = 0) (l : List (Pt K (I →₀ K))) :
    (P * readPoly l f).coeff m = 0 := by
  induction hg generalizing P l with
  | unit =>
    have hz : P.coeff m = 0 := by
      simpa [factors] using h [] (List.Sublist.refl []) rfl
    rw [read_un,mul_comm,← MvPolynomial.smul_eq_C_mul,
      coeff_smul,hz,smul_zero]
  | times x hf ih =>
    rw [(hf.fit ⊥).read_times,← mul_assoc]
    apply ih
    intro A ha hl
    rw [mul_assoc,← factors_cons]
    exact h (x::A) (ha.cons_cons x) (by simp only [List.length_cons]; omega)
  | out x hf ih =>
    apply out_zero
    intro u
    apply ih
    exact fun A ha hl => h A (ha.cons x) (by simp only [List.length_cons];omega)
  | zero => simp
  | @add M p u v _ _ i j =>
    rw [map_add,mul_add]
    change (P * readPoly l u).coeff m + (P * readPoly l v).coeff m = 0
    rw [i _ h,j _ h,add_zero]
  | smul c _ i => rw [map_smul,mul_smul_comm,coeff_smul,i _ h,smul_zero]

end
end Saxton.Log

-- Source: Conjectures/SaxtonNormalized.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

theorem miss_axis (hi : i ∉ L) (f : Ω K (I →₀ K)) (t : Pt K (I →₀ K)) :
    wedge (unitAt K i) f t (dirs K L) = 0 := by
  induction L generalizing f with
  | nil => rfl
  | cons j L ih =>
    simp only [List.mem_cons, not_or] at hi
    obtain ⟨hne,ha⟩ := hi
    rw [show dirs K (j::L) = dir K j :: dirs K L from rfl,wedge_cons,
      dir_unit,if_neg hne,ih ha,zero_mul,sub_zero]

theorem normalized (hn : L.Nodup) (t : Pt K (I →₀ K)) :
    volume (axes K L) t (dirs K L) = 1 := by
  induction L with
  | nil => simp [axes,dirs,volume,un]
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
    rw [axes_cons,volume,show dirs K (i::L) = dir K i :: dirs K L from rfl,wedge_cons,
      dir_unit,if_pos rfl,ih hL,miss_axis hi,sub_zero,one_mul]

theorem interior_eval (hn : (i::L).Nodup) (y : I → K) :
    interior LinearMap.id (volume (axes K (i::L))) (atPoint y) (dirs K L) =
      eval y (X i) := by
  obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
  rw [axes_cons,volume,int_wedge,Pi.sub_apply,Pi.sub_apply,miss_axis hi,tens_apply,
    LinearMap.id_apply,normalized hL,unit_eq,eval_X,sub_zero,mul_one]

theorem through_stock (P : (I →₀ K) →ₗ[K] (I →₀ K)) (A : List (I →₀ K)) (f : Ω K (I →₀ K)) :
    interior P (stock A f) = stock A (interior P f) := by
  induction A with
  | nil => rfl
  | cons i A ih => rw [stock_cons,int_tens,ih,stock_cons]

theorem initial_one [Infinite K] (hn : (i::L).Nodup) (A : List I) :
    (readPoly (dirs K L) (central (axes K (i::L)) (axes K A))).coeff
      (meter A + Finsupp.single i 1) = 1 := by
  rw [central,through_stock,stock_coeff _ _ _ _ (interior_eval hn),coeff_X,if_pos rfl]

end
end Saxton.Log

-- Source: Conjectures/SaxtonPeriod.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

def exponent (a : I → ℕ) (L : List I) (R : Finset I) (k : ℕ) :=
  k • meter L + target a R

theorem exponent_step (a : I → ℕ) (L : List I) (R : Finset I) (k : ℕ) :
    exponent a L R (k+1) = meter L + exponent a L R k := by
  rw [exponent,exponent,succ_nsmul,add_comm _ (meter L),add_assoc]

def seed (K : Type) [Field K] (b : I → ℕ) (L : List I) : Ω K (I →₀ K) :=
  central (axes K L) (axes K (copies b L))

theorem seed_closed (K : Type) [Field K] [Infinite K] (b : I → ℕ) (L : List I) :
    diff (baseWt K b) 0 (axes K L) (seed K b L) = 0 := by
  apply central_closed _ (axes_sub (copies_sub _ _))
  rw [base_mass,occ_top,occ_top]

variable [DecidableEq I] [Infinite K] {E : Type} {d : Arrangement K (I →₀ K) E}

theorem seed_period (hn : (i::L).Nodup) (hr : (i::L).toFinset = R) (ha : 0 < a i) :
    (readPoly (dirs K L) (seed K (lower a i) (i::L))).coeff (target a R) = 1 := by
  have hi : i ∈ R := hr ▸ List.mem_toFinset.mpr List.mem_cons_self
  rw [lower_target hi ha,add_comm,← hr,target,List.sum_toFinset _ hn,← copies_sum]
  exact initial_one hn _

omit [DecidableEq I] in
theorem period_up (hc : d.coord = axes K L) (hf : f ∈ d.slab 0 p) (A : List I)
    (h : (readPoly (dirs K A) f).coeff (target a R) = 1) (k : ℕ) :
    (d.up^[k] f ∈ d.slab k p) ∧
    (readPoly (dirs K A) (d.up^[k] f)).coeff (exponent a L R k) = 1 := by
  induction k with
  | zero => simpa [exponent] using And.intro hf h
  | succ k ih =>
    obtain ⟨hs,he⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨slab_up hs,?_⟩
    have hm : Degree (d.size k) p (d.up^[k] f) := hs
    have hu (u : Ω K (I →₀ K)) : d.up u = stock (axes K L) u := by rw [Arrangement.up,hc]
    rw [exponent_step,hu,stock_coeff _ _ _ _ (fun y => (hm.eval_read y _).symm),he]

theorem exact_period (hn : (i::L).Nodup) (hr : (i::L).toFinset = R)
    (hf : Degree N p f) (a : I → ℕ) (k : ℕ) :
    (readPoly (dirs K L) (diff (baseWt K (lower a i)) k (axes K (i::L)) f)).coeff
      (exponent a (i::L) R (k+1)) = 0 := by
  rw [exponent_step]
  apply exact_zero _ hn _ hf
  intro j hj
  have hm := List.mem_cons_of_mem i hj
  have hrj : j ∈ R := hr ▸ List.mem_toFinset.mpr hm
  have hnij : i ≠ j := fun e => (List.nodup_cons.mp hn).1 (e.symm ▸ hj)
  refine ⟨hm,?_⟩
  simp [base_unit,lower,hnij,exponent,meter_map hn,hr,target_apply,hrj]
  omega

end
end Saxton.Log

-- Source: Conjectures/SaxtonRepeats.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

variable {c : I → J → K} {D B : Finset J} {u : J}

def layers (L : List I) : ℕ → List I
  | 0 => []
  | k+1 => L ++ layers L k

theorem layers_mem (L : List I) (k : ℕ) : layers L k ⊆ L := by
  induction k with
  | zero => exact List.nil_subset _
  | succ k ih =>
    rw [layers]
    exact List.append_subset.mpr ⟨List.Subset.refl _,ih⟩

theorem layers_meter (L : List I) (k : ℕ) : meter (layers L k) = k • meter L := by
  induction k with
  | zero => simp [layers,meter]
  | succ k ih => rw [layers,meter_append,ih,succ_nsmul,add_comm]

theorem layers_pile (c : I → J → K) (R : Finset I) (D : Finset J) (b : I → ℕ)
    (L : List I) (k : ℕ) : (make c R D b L).pile k =
      axes K (layers L k) ++ D.toList.map (vec c R) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Arrangement.pile,ih,layers,axes,axes,List.map_append,List.append_assoc]
    rfl

theorem raise_list [DecidableEq J] [CharZero K] {d : I →₀ ℕ} {n : ℕ}
    (hz : Vanishes c R D n d) (hm : ∀ i ∈ L, i ∈ R) :
    Vanishes c R D (n + L.length) (meter L + d) := by
  induction L with
  | nil => simpa [meter] using hz
  | cons i L ih =>
    rw [List.length_cons,meter_cons,add_assoc (Finsupp.single _ _),add_comm (Finsupp.single _ _),
      ← add_assoc n]
    exact Vanishes.raise (hm i List.mem_cons_self) (ih fun j hj => hm j (List.mem_cons_of_mem _ hj))

theorem layer_split {A T : List I} (he : List.Perm (layers L k) (A++T))
    (a : I → ℕ) (R : Finset I) :
    exponent a L R k = meter A + (meter T + target a R) := by
  have hp : meter (layers L k) = meter (A++T) :=
    (he.map (fun i => Finsupp.single i (1:ℕ))).sum_eq
  rw [exponent,← layers_meter,hp,meter_append,add_assoc]

end
end Saxton.Log

-- Source: Conjectures/SaxtonCounts.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

variable {c : I → J → K} {D B : Finset J} {u : J}

def exposed (F : Submodule K (I →₀ K)) (R : Finset I) :=
  R.filter fun i => unitAt K i ∉ F

theorem in_exposed : i ∈ exposed F R ↔ i ∈ R ∧ unitAt K i ∉ F :=
  mem_filter

theorem col_bound (h : ∀ j ∈ hits c D S, vec c R j ∉ F) :
    occ F (D.toList.map (vec c R)) + (hits c D S).card ≤ D.card := by
  let v := fun j => wt F (vec c R j)
  have he : occ F (D.toList.map (vec c R)) = ∑ j ∈ D, v j := by
    simp [occ,Function.comp_def,v]
  let u := fun j => if j ∈ hits c D S then 1 else (0:ℕ)
  have hu : ∑ j ∈ D, u j = (hits c D S).card := by
    simp [u,inter_eq_right.mpr (hits_sub c D S)]
  rw [he,← hu,← sum_add_distrib]
  calc
    _ ≤ ∑ _ ∈ D, 1 := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j ∈ hits c D S
      · simp [u,v,hj,wt_out (h j hj)]
      · simpa [u,hj] using wt_le F (vec c R j)
    _ = _ := by simp

theorem row_count [DecidableEq I] (hn : L.Nodup) (hr : L.toFinset = R)
    (F : Submodule K (I →₀ K)) (b : I → ℕ) :
    mass (baseWt K b) F (axes K L) + (budget b (exposed F R) + (exposed F R).card) =
      budget b R + R.card := by
  let u := fun i => (b i + 1) * wt F (unitAt K i)
  have hu : mass (baseWt K b) F (axes K L) = ∑ i ∈ R, u i := by
    rw [← hr,List.sum_toFinset _ hn]
    simp [mass,axes,Function.comp_def,base_unit,u]
  have ht (S : Finset I) : budget b S + S.card = ∑ i ∈ S, (b i + 1) := by
    simp [budget,sum_add_distrib]
  rw [hu,ht,ht,exposed,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : unitAt K i ∈ F <;> simp [u,wt,hi]

theorem smaller [DecidableEq I] (a : I → ℕ) (i : I) (R : Finset I) :
    budget (lower a i) R ≤ budget a R := by
  refine sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · subst j;simp [lower]
  · simp [lower,h]

end
end Saxton.Log

-- Source: Conjectures/SaxtonMatrixOrder.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

variable {c : I → J → K} {D B : Finset J} {u : J}

variable [DecidableEq I]

theorem match_size (h : Tight c a R D) (hi : i ∈ R) (hn : L.Nodup) (hr : L.toFinset = R) :
    (make c R D (lower a i) L).size 0 =
      (axes K L).length + (axes K (copies (lower a i) L)).length := by
  have hl := List.toFinset_card_of_nodup hn
  have ht : budget (lower a i) R = (L.map (lower a i)).sum := by
    rw [budget,← hr,List.sum_toFinset _ hn]
  rw [hr] at hl
  simp only [Arrangement.size,make,List.length_map,Finset.length_toList,zero_mul,add_zero,
    axes,copies_len,← ht,← hl]
  have hb := lower_budget hi (h.pos i hi)
  have hs := h.exact_size
  omega

theorem no_cross (h : Tight c a R D) (hi : i ∈ R) (hn : L.Nodup) (hr : L.toFinset = R)
    (h0 : ∀ j ∈ hits c D (exposed F R), vec c R j ∉ F) :
    occ F (D.toList.map (vec c R)) ≤ mass (baseWt K (lower a i)) F (axes K L) := by
  have hcol := col_bound h0
  have hrow := row_count hn hr F (lower a i)
  have hb := lower_budget hi (h.pos i hi)
  have hs := h.exact_size
  rcases (filter_subset (fun j => unitAt K j ∉ F) R).eq_or_ssubset with he|he
  · change exposed F R = R at he
    rw [he,h.all] at hcol
    omega
  · change exposed F R ⊂ R at he
    rcases (exposed F R).eq_empty_or_nonempty with hE|hE
    · rw [hE,show budget (lower a i) ∅ = 0 by simp [budget],card_empty] at hrow
      omega
    · have ht := h.strict _ he hE
      have hsmall := smaller a i (exposed F R)
      omega

theorem seed_order (h : Tight c a R D) (hi : i ∈ R) (hn : L.Nodup) (hr : L.toFinset = R)
    (F : Submodule K (I →₀ K)) :
    Fit F ((make c R D (lower a i) L).size 0) (L.length-1)
      (min (occ F (D.toList.map (vec c R))) (mass (baseWt K (lower a i)) F (axes K L)+1))
      (seed K (lower a i) L) := by
  rw [match_size h hi hn hr,show L.length = (axes K L).length by simp [axes],seed]
  by_cases hc : ∀ j ∈ hits c D (exposed F R), vec c R j ∉ F
  · refine (central_order (volume_fit F _)).relax ?_
    rw [← base_mass]
    exact le_trans (min_le_left _ _) (no_cross h hi hn hr hc)
  push Not at hc
  obtain ⟨j,hj,hv⟩ := hc
  obtain ⟨l,hl,hx⟩ := (in_hits.mp hj).2
  obtain ⟨hlR,he⟩ := in_exposed.mp hl
  have ha : ∀ i ∈ R, i ∈ L := fun r hr' => List.mem_toFinset.mp (hr.symm ▸ hr')
  have hz : dir K l (vec c R j) ≠ 0 := by rw [coord_vec hlR]; exact hx
  have hvol := volume_extra he hv hz (ha l hlR) (vec_wedge ha c j)
  refine (central_order hvol).relax ?_
  rw [base_mass,add_right_comm (occ F (axes K L)) 1]
  exact min_le_right _ _

theorem walls (h : Tight c a R D) (hi : i ∈ R) (hn : L.Nodup) (hr : L.toFinset = R) :
    let d := make c R D (lower a i) L
    ∀ s, seed K (lower a i) L ∈ d.wall d.initial 0 (L.length-1) s := by
  intro d s
  rw [Arrangement.wall,zero_mul,add_zero,mem_forms]
  exact seed_order h hi hn hr _

end
end Saxton.Log

-- Source: Conjectures/SaxtonSelected.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

variable {c : I → J → K} {D B : Finset J} {u : J}

variable [DecidableEq I]

variable [DecidableEq J] [CharZero K]

theorem selection_zero (h : Tight c a R D) (hn : L.Nodup) (hr : L.toFinset = R)
    (hz : Vanishes c R D (budget a R) (target a R)) (b : I → ℕ) (k : ℕ)
    (M : List (I →₀ K)) (hm : M.Sublist ((make c R D b L).pile k))
    (hl : M.length + (L.length-1) = ((make c R D b L).pile k).length) :
    (factors M).coeff (exponent a L R k) = 0 := by
  rw [layers_pile] at hm hl
  obtain ⟨A,B,rfl,ha,hB⟩ := List.sublist_append_iff.mp hm
  obtain ⟨U,hu,rfl⟩ := List.sublist_map_iff.mp ha
  obtain ⟨V,hv,rfl⟩ := List.sublist_map_iff.mp hB
  obtain ⟨T,ht⟩ := hu.exists_perm_append
  have hrT : ∀ i ∈ T, i ∈ R := by
    intro i hi
    rw [← hr,List.mem_toFinset]
    exact layers_mem L k (ht.mem_iff.mpr (List.mem_append_right _ hi))
  have hvn := hv.nodup (Finset.nodup_toList D)
  have hvD : V.toFinset ⊆ D := fun j hj =>
    Finset.mem_toList.mp (hv.subset (List.mem_toFinset.mp hj))
  have hvlen : V.toFinset.card = budget a R + T.length := by
    have hlen := ht.length_eq
    rw [List.length_append] at hlen
    have hR := List.toFinset_card_of_nodup hn
    rw [hr] at hR
    have hs := h.size
    have he := h.exact_size
    simp only [List.length_append,List.length_map,axes,Finset.length_toList] at hl
    rw [List.toFinset_card_of_nodup hvn]
    omega
  rw [factors_append,layer_split ht,factors_col hvn]
  exact (factors_axis U _ _).trans (raise_list hz hrT V.toFinset hvD hvlen)

theorem impossible (h : Tight c a R D) (hn : L.Nodup) (hr : L.toFinset = R)
    (hz : Vanishes c R D (budget a R) (target a R))
    (hg : Global ((make c R D b L).pile k) (L.length-1) f)
    (l : List (Pt K (I →₀ K))) :
    (readPoly l f).coeff (exponent a L R k) = 0 := by
  have h' := global_zero (m:=exponent a L R k) hg 1 (fun M hm hl => by
    rw [one_mul];exact selection_zero h hn hr hz b k M hm hl) l
  rwa [one_mul] at h'

end
end Saxton.Log

-- Source: Conjectures/SaxtonInduction.lean
namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

/-- Only strict row inequalities and the smallest possible column count
need be considered. This reduction does not require characteristic zero. -/
theorem of_tight (c : I → J → K) (a : I → ℕ)
    (step : ∀ R D, Tight c a R D → Survives c a R D)
    (R : Finset I) (D : Finset J) (hp : Positive a R) (h : Expands c a R D) :
    Survives c a R D := by
  suffices aux : ∀ n, ∀ (R : Finset I) (D : Finset J), R.card + D.card = n → Positive a R →
      Expands c a R D → Survives c a R D from aux _ R D rfl hp h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R D hsize pos he
    rcases R.eq_empty_or_nonempty with rfl|hn
    · exact empty c a D
    rcases eq_or_ne R.card 1 with hc|hc
    · obtain ⟨i,rfl⟩ := card_eq_one.mp hc
      exact singleton i he
    have hr := he R subset_rfl hn
    have hsub := hits_sub c D R
    have hd := card_le_card hsub
    by_cases hx : hits c D R = D
    case neg =>
      have hh := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hx⟩)
      exact (ih (R.card + (hits c D R).card) (by omega) R _ rfl pos (restrict he subset_rfl)).mono hsub
    by_cases hs : ∀ S ⊂ R, S.Nonempty → budget a S + S.card ≤ (hits c D S).card
    · have hl : 2 ≤ R.card := by have := card_pos.mpr hn;omega
      by_cases eq : budget a R + R.card = D.card + 1
      · exact step _ _ ⟨hl,pos,hx,eq,hs⟩
      obtain ⟨j,hj⟩ := card_pos.mp (show 0 < D.card by omega)
      have ht : Expands c a R (D.erase j) := by
        apply trim
        intro S hS hne
        rcases eq_or_ne S R with rfl|h'
        · rw [hx];omega
        · exact hs S (Finset.ssubset_iff_subset_ne.mpr ⟨hS,h'⟩) hne
      have := card_erase_lt_of_mem hj
      exact (ih (R.card + (D.erase j).card) (by omega) R _ rfl pos ht).mono (erase_subset _ _)
    · push Not at hs
      obtain ⟨S,hS,hne,hlt⟩ := hs
      have hh := he S hS.1 hne
      have hl := card_lt_card hS
      have ht : (R \ S).card < R.card := by
        rw [card_sdiff_of_subset hS.1];have := card_pos.mpr hne;omega
      have hd₁ := card_le_card (hits_sub c D S)
      have hd₂ : (D \ hits c D S).card ≤ D.card := card_le_card sdiff_subset
      exact split_survives hS.1
        (ih (S.card + (hits c D S).card) (by omega) S _ rfl
          (fun i hi => pos i (hS.1 hi)) (restrict he hS.1))
        (ih ((R \ S).card + (D \ hits c D S).card) (by omega) _ _ rfl
          (fun i hi => pos i (sdiff_subset hi)) (residual he hS.1 (by omega)))

end
end Saxton

-- Source: Conjectures/SaxtonExistence.lean
namespace Saxton.Log
open Finset
noncomputable section

open scoped Classical
open MvPolynomial
variable {I J K : Type} [Field K] {R S : Finset I} {i j : I} {L : List I}
  {f g : Ω K (I →₀ K)} {N p q : ℕ} {F : Submodule K (I →₀ K)}

variable {a b : I → ℕ} {k : ℕ}

variable {c : I → J → K} {D B : Finset J} {u : J}

variable [DecidableEq I]

variable [DecidableEq J] [CharZero K]

theorem survives_tight (h : Tight c a R D) : Survives c a R D := by
  by_contra hh
  have hz : Vanishes c R D (budget a R) (target a R) := by
    intro B hb he
    by_contra hw
    exact hh ⟨B,hb,he,hw⟩
  obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) h.size)
  let A := (R.erase i).toList
  let M := i::A
  have hn : (i::A).Nodup := by simp [A,Finset.nodup_toList]
  have hr : (i::A).toFinset = R := by simp [A,hi]
  let d := make c R D (lower a i) M
  let f := seed K (lower a i) M
  let p := M.length-1
  have hw : ∀ s, f ∈ d.wall d.initial 0 p s := walls h hi hn hr
  have hf : f ∈ d.slab 0 p := wall_le _ _ _ _ _ (hw ∅)
  have hc : d.D 0 f = 0 := seed_closed K _ _
  obtain ⟨k,g,hg,hsel⟩ := logarithmic (d:=d) (columns_valid h.all _ _) (axes_valid hr _ _ _)
    hw hc
  have h1 := (period_up (d:=d) (L:=M) rfl hf A (seed_period hn hr (h.pos i hi)) (k+1)).2
  have h0 : (readPoly (dirs K A) (d.D k g)).coeff (exponent a M R (k+1)) = 0 :=
    exact_period hn hr (show Degree (d.size k) (p-1) g from hg) a k
  have he := impossible h hn hr hz (b:=lower a i) (k:=k+1) hsel (dirs K A)
  rw [map_sub,coeff_sub,h1,h0,sub_zero] at he
  exact one_ne_zero he

/-- Weighted selection in the column polynomial formulation. -/
theorem selection (hp : Positive a R) (h : Expands c a R D) : Survives c a R D :=
  of_tight c a (fun _ _ => survives_tight) R D hp h

end
end Saxton.Log

namespace Saxton
open Finset

/-- The selected-column coefficient counts inverse bijections. A map
missing a row has exponent zero in that coordinate, so cannot contribute.
This gives the row-indexed sum directly without choosing an order on U. -/
private theorem coefficient_by_rows {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (c : I → J → ℚ) (U : Finset J) (hc : U.card = Fintype.card I) :
    (∑ e : I ≃ ↥U, ∏ i, c i (e i)) = weight c (fun _ => 1) univ U := by
  classical
  let inv : (I ≃ ↥U) → (↥U → ↥(univ : Finset I)) :=
    fun e j => ⟨e.symm j, mem_univ _⟩
  have hInv : Function.Injective inv := by
    intro e e' h
    have hs : e.symm = e'.symm := by
      apply Equiv.ext
      intro j
      exact congrArg Subtype.val (congrFun h j)
    exact congrArg Equiv.symm hs
  rw [weight_sum]
  refine Fintype.sum_of_injective inv hInv _ _ ?_ ?_
  · intro g hg
    apply if_neg
    intro he
    have sur : Function.Surjective (fun j : ↥U => (g j).val) := by
      intro i
      by_contra miss
      have hz := idx_zero (fun j : ↥U => (g j).val) (i:=i)
        (fun j hj => miss ⟨j,hj⟩)
      simp [he,target_apply] at hz
    let d : ↥U ≃ I := Equiv.ofBijective (fun j => (g j).val)
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨sur,by simpa using hc⟩)
    exact hg ⟨d.symm,funext fun j => Subtype.ext rfl⟩
  · intro e
    have hd : index (fun j => (inv e j).val) = target (fun _ => 1) univ :=
      e.symm.sum_comp (fun i => Finsupp.single i (1 : ℕ))
    rw [if_pos hd]
    simpa only [vector,inv,Equiv.symm_apply_apply] using
      e.prod_comp (fun j : ↥U => c (e.symm j) j)

/-- With |U| equal to the number of rows, the functions whose image is U
are exactly the underlying functions of equivalences onto U. -/
private theorem rows_by_image {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (c : I → J → ℚ) (U : Finset J)
    (hc : U.card = Fintype.card I) :
    (∑ e : I ≃ ↥U, ∏ i, c i (e i)) =
      ∑ f : I → J, if univ.image f = U then ∏ i, c i (f i) else 0 := by
  classical
  let out : (I ≃ ↥U) → (I → J) := fun e i => e i
  have hinj : Function.Injective out := by
    intro e e' h
    exact Equiv.ext fun i => Subtype.ext (congrFun h i)
  refine Fintype.sum_of_injective out hinj _ _ ?_ ?_
  · intro f hf
    apply if_neg
    intro he
    let g : I → ↥U := fun i => ⟨f i, by
      rw [← he]
      exact mem_image_of_mem f (mem_univ i)⟩
    have sur : Function.Surjective g := by
      intro j
      have hj : j.val ∈ univ.image f := by rw [he]; exact j.property
      obtain ⟨i,_,hi⟩ := mem_image.mp hj
      exact ⟨i,Subtype.ext hi⟩
    let d := Equiv.ofBijective g
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨sur,by simpa using hc.symm⟩)
    exact hf ⟨d,rfl⟩
  · intro e
    have hu : univ.image (out e) = U := by
      ext j
      constructor
      · intro hj
        obtain ⟨i,_,hi⟩ := mem_image.mp hj
        rw [← hi]
        exact (e i).property
      · intro hj
        refine mem_image.mpr ⟨e.symm ⟨j,hj⟩,mem_univ _,?_⟩
        simp [out]
    rw [if_pos hu]

end Saxton

open Finset

theorem OMA.solution : OMA.R_mo_93972_R1_H1_R1.H3 := by
  classical
  intro I J _ _ _ _ B _ _ _ expand
  let c : I → J → ℚ := fun i j => (B i j : ℚ)
  have ex : Saxton.Expands c (fun _ => 1) univ univ := by
    intro R _ _
    have hcol : Saxton.hits c univ R =
        univ.filter (fun j => ∃ i ∈ R, B i j ≠ 0) := by
      ext j
      simp [Saxton.hits,c]
    rw [hcol]
    simpa [Saxton.budget,two_mul] using (expand R).trans (Nat.le_succ _)
  obtain ⟨U,_,hc,hw⟩ := Saxton.Log.selection (fun _ _ => Nat.zero_lt_one) ex
  have hU : U.card = Fintype.card I := by simpa [Saxton.budget] using hc
  refine ⟨U,hU,?_⟩
  rw [← Saxton.coefficient_by_rows c U hU, Saxton.rows_by_image c U hU] at hw
  intro hz
  apply hw
  have hcast := congrArg (fun z : ℤ => (z : ℚ)) hz
  simp only [Int.cast_sum, Int.cast_zero] at hcast
  refine Eq.trans (sum_congr rfl ?_) hcast
  intro f _
  by_cases h : univ.image f = U <;> simp [h,c]
