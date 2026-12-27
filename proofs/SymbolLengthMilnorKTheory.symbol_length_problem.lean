import FormalConjectures.Other.SymbolLengthMilnorKTheory

/-!
# An arithmetic formula for the symbol length

Fix m, n and p. Count the natural numbers k satisfying

    ∃ d : ℕ, ∀ t : ℕ, trial m n p k d t = false.

Use ∞ for an infinite count. The Boolean function trial only manipulates
finite data. This gives a Σ₂ definition of the strict lower cut of the
length, equivalently a Π₂ definition of the upper cut. It also yields a
finite-certificate theorem with field-independent degree bounds.

For a given d there is just one input shape. Use k+1 rows of n pairs of
polynomials, each polynomial having a separate indeterminate coefficient
at each point in {0,...,d}^m. The natural t codes a finite list of ground
tests and proposed reductions. Verify a reduction by tallying sparse
integer rows on words, then testing the elementary identities used in the
rows by finite Boolean formulas on coefficient equalities. Check that each
truth assignment either fails a field test or admits a successful reduction.
The functions standard, check and readCode implement these three steps.

The substantive direction is extracting such a finite list from an arbitrary
length bound over ℂ. The word calculus is complete by a presentation argument.
If no finite list works, compactness gives a simultaneous countermodel for
all reductions. We use a continuum of probes for this step so the resulting
field can be identified with ℂ. A finite subcover only needs finitely many
probe separations and can be relabelled with natural numbers.

Consequences of a bound k, proved below for every fixed d, include

* uniform and large_characteristic. The same finite list of outputs and
  proofs works for every specialization over every algebraically closed
  field of characteristic zero or greater than bound s.
* extension_degree and over_fields. Even over an arbitrary coefficient
  field of characteristic zero or greater than limit s, every such sum
  shortens over an extension of degree at most price p (standard m n k d) s.
  These two bounds are computed from the single successful certificate s.
  The proof adjoins just the roots needed by the comparisons. The final
  equality is proved inside the finite extension itself.

The formula treats all positive moduli. The degree-zero and degree-one
checks use the elementary Milnor K-theory lemmas of Formal Conjectures.
The arithmetic cuts have unbounded quantifiers. This result gives no
general terminating evaluation procedure, does not decide finiteness or
independence of p in general, and leaves open the numerical question of
length one for m = n = 2 and p prime at least five.

The problem and numerical context come from the imported Formal Conjectures
file, in particular Becher and Hoffmann, Symbol lengths in Milnor K-theory,
Question 4.6, and Krashen, PCMI notes, Problem 2.1.3.12.
-/

/-
## Local shortening

At modulus p > 0 it is enough to shorten inputs having exactly k+1 symbols.
The translations preserving the set of short sums form a subgroup, since
a negative is the same as adding p−1 copies.
-/

noncomputable section
namespace SymbolAtlas
open MilnorK

variable {F : Type} [Field F] {n p k : ℕ}

def Short (p n k : ℕ) (x : MilnorK F p) : Prop :=
  ∃ j ≤ k, ∃ f : Fin j → Fin n → Fˣ, x = ∑ i, symbol p (f i)

lemma short_zero : Short (F := F) p n k 0 :=
  ⟨0,Nat.zero_le _,Fin.elim0,by simp⟩

def Preserves (p n k : ℕ) (x : MilnorK F p) : Prop :=
  ∀ y, Short p n k y → Short p n k (x + y)

lemma preserves_add {x y : MilnorK F p} (hx : Preserves p n k x) (hy : Preserves p n k y) :
    Preserves p n k (x+y) := by
  intro z hz
  rw [add_assoc]
  exact hx _ (hy _ hz)

lemma preserves_zero : Preserves (F := F) p n k 0 := by
  intro y hy
  rwa [zero_add]

lemma preserves_neg (hp : 0 < p) {x : MilnorK F p} (hx : Preserves p n k x) :
    Preserves p n k (-x) := by
  have h (t : ℕ) : Preserves p n k (t • x) := by
    induction t with
    | zero => rw [zero_smul]; exact preserves_zero
    | succ _ ih => rw [succ_nsmul]; exact preserves_add ih hx
  have he : (p-1) • x + x = 0 := by
    rw [← succ_nsmul, Nat.sub_add_cancel hp, nsmul_eq_mul, natCast_eq_zero, zero_mul]
  rw [neg_eq_of_add_eq_zero_left he]
  exact h _

lemma shorten_iff (hp : 0 < p) :
    k ∈ symbolLengthBounds F p n ↔
      ∀ a : Fin (k+1) → Fin n → Fˣ, Short p n k (∑ i, symbol p (a i)) := by
  constructor
  · intro h a
    exact h _ ((grade F p n).sum_mem fun i _ => symbol_mem_grade F p (a i))
  intro h x hx
  have hstep (a : Fin n → Fˣ) : Preserves p n k (symbol p a) := by
    rintro _ ⟨j,hj,b,rfl⟩
    let f : Fin (j+1) → Fin n → Fˣ := Fin.cons a b
    have he : ∑ i, symbol p (f i) = symbol p a + ∑ i, symbol p (b i) := by
      rw [Fin.sum_univ_succ]
      simp only [f,Fin.cons_zero,Fin.cons_succ]
    rw [← he]
    rcases hj.eq_or_lt with rfl|hj'
    · exact h f
    exact ⟨j+1,hj',f,rfl⟩
  have hX : Preserves p n k x := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a,rfl⟩ := hx
      exact hstep _
    | zero => exact preserves_zero
    | add _ _ _ _ hx hy => exact preserves_add hx hy
    | neg _ _ hx => exact preserves_neg hp hx
  simpa only [add_zero,Short] using hX 0 short_zero

end SymbolAtlas
end

/-
## Sparse integer rows on words

A line consists of an elementary rule, two context words, and an integer
multiplier. Its support has size at most three. Tallying needs only equality
of letters and ordinary integer arithmetic.
-/

namespace SymbolAtlas
open MonoidAlgebra

inductive Rule (L : Type)
  | same (a b : L)
  | split (a b c : L)
  | stein (a b : L)
  | kill

structure Line (L : Type) where
  z : ℤ
  u : FreeMonoid L
  r : Rule L
  v : FreeMonoid L

abbrev Sparse (L : Type) := List (FreeMonoid L × ℤ)
abbrev Rows (L : Type) := MonoidAlgebra ℤ (FreeMonoid L)
abbrev ArrayOf (L : Type) (k n : ℕ) := Fin k → Fin n → L

variable {L : Type} {k q n : ℕ}

def letters (s : Fin n → L) := FreeMonoid.ofList (List.ofFn s)
def start (a : ArrayOf L k n) : Sparse L := List.ofFn fun i => (letters (a i),1)

def Rule.raw (p : ℕ) : Rule L → Sparse L
  | .same a b => [(FreeMonoid.of a,1),(FreeMonoid.of b,-1)]
  | .split a b c => [(FreeMonoid.of a,1),(FreeMonoid.of b,1),(FreeMonoid.of c,-1)]
  | .stein a b => [(FreeMonoid.of a * FreeMonoid.of b,1)]
  | .kill => [(1,p)]

def Line.raw (p : ℕ) (l : Line L) : Sparse L :=
  (l.r.raw p).map fun a => (l.u*a.1*l.v,l.z*a.2)

def negRow (t : Sparse L) : Sparse L := t.map fun a => (a.1,-a.2)

def column [DecidableEq L] (t : Sparse L) (w : FreeMonoid L) : ℤ :=
  (t.map fun a => if FreeMonoid.toList a.1 = FreeMonoid.toList w then a.2 else 0).sum

def zeroRow [DecidableEq L] (t : Sparse L) := t.all fun a => decide (column t a.1 = 0)

def tally [DecidableEq L] (p : ℕ) (a : ArrayOf L k n) (b : ArrayOf L q n) (ls : List (Line L)) :=
  zeroRow (start a ++ negRow (start b) ++ negRow (ls.flatMap (Line.raw p)))

noncomputable section

def basis (w : FreeMonoid L) : Rows L := MonoidAlgebra.of ℤ _ w
def mark (a : L) : Rows L := basis (FreeMonoid.of a)

def row (t : Sparse L) : Rows L := (t.map fun a => single a.1 a.2).sum

def total (a : ArrayOf L k n) : Rows L := ∑ i, basis (letters (a i))

def Rule.weight (p : ℕ) : Rule L → Rows L
  | .same a b => mark a - mark b
  | .split a b c => mark a + mark b - mark c
  | .stein a b => mark a * mark b
  | .kill => p

def Line.weight (p : ℕ) (l : Line L) : Rows L :=
  l.z • (basis l.u * l.r.weight p * basis l.v)

lemma basis_mul (u v : FreeMonoid L) : basis (u*v) = basis u * basis v :=
  map_mul (MonoidAlgebra.of ℤ _) _ _

lemma basis_one : basis (1 : FreeMonoid L) = 1 := map_one (MonoidAlgebra.of ℤ _)

lemma row_column [DecidableEq L] (t : Sparse L) (w : FreeMonoid L) :
    (row t).coeff w = column t w := by
  let _ : DecidableEq (FreeMonoid L) := fun a b => decidable_of_iff
    (FreeMonoid.toList a = FreeMonoid.toList b) FreeMonoid.toList.injective.eq_iff
  induction t with
  | nil => simp [row,column]
  | cons a t ih =>
    simp only [row,column,List.map_cons,List.sum_cons,coeff_add,Finsupp.add_apply,
      coeff_single,Finsupp.single_apply,EmbeddingLike.apply_eq_iff_eq] at ih ⊢
    rw [ih]

lemma zeroRow_iff [DecidableEq L] (t : Sparse L) : zeroRow t = true ↔ row t = 0 := by
  rw [zeroRow,List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    apply MonoidAlgebra.ext
    ext w
    rw [row_column,coeff_zero,Finsupp.zero_apply]
    by_cases hw : ∃ a ∈ t, a.1 = w
    · obtain ⟨a,ha,rfl⟩ := hw
      exact h a ha
    unfold column
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact if_neg (fun he => hw ⟨a,ha,FreeMonoid.toList.injective he⟩)
  intro h a _
  rw [← row_column,h,coeff_zero,Finsupp.zero_apply]

lemma row_add (x y : Sparse L) : row (x++y) = row x + row y := by
  simp [row]

lemma row_neg (x : Sparse L) : row (negRow x) = -row x := by
  induction x with
  | nil => simp [row,negRow]
  | cons a t ih =>
    simp only [row,negRow,List.map_cons,List.sum_cons,single_neg] at ih ⊢
    rw [ih,neg_add]

lemma row_start (a : ArrayOf L k n) : row (start a) = total a := by
  simp only [start,row,List.map_ofFn,List.sum_ofFn,Function.comp_apply,total,basis,of_apply]

lemma row_rule (p : ℕ) (r : Rule L) : row (r.raw p) = r.weight p := by
  cases r <;> simp [Rule.raw,Rule.weight,row,mark,basis,of_apply,single_mul_single,
    single_neg,sub_eq_add_neg,add_assoc,natCast_def]

lemma row_context (u v : FreeMonoid L) (z : ℤ) (t : Sparse L) :
    row (t.map (fun a => (u*a.1*v,z*a.2))) = z • (basis u * row t * basis v) := by
  induction t with
  | nil => simp [row]
  | cons a t ih =>
    simp only [row,List.map_cons,List.sum_cons,mul_add,add_mul,smul_add] at ih ⊢
    rw [ih]
    simp only [basis,of_apply,single_mul_single,smul_single,smul_eq_mul,one_mul,mul_one]

lemma row_lines (p : ℕ) (ls : List (Line L)) :
    row (ls.flatMap (Line.raw p)) = (ls.map (Line.weight p)).sum := by
  induction ls with
  | nil => simp [row]
  | cons l ls ih =>
    rw [List.flatMap_cons,row_add,ih,List.map_cons,List.sum_cons,Line.raw,row_context,row_rule,
      Line.weight]

theorem tally_iff [DecidableEq L] (p : ℕ) (a : ArrayOf L k n) (b : ArrayOf L q n)
    (ls : List (Line L)) :
    tally p a b ls = true ↔ total a - total b = (ls.map (Line.weight p)).sum := by
  rw [tally,zeroRow_iff,row_add,row_add,row_neg,row_neg,row_start,row_start,row_lines,
    ← sub_eq_add_neg,← sub_eq_add_neg,sub_eq_zero]

end
end SymbolAtlas

/-
## Every ideal consequence has a finite tally

Use a two-sided ideal because the algebra is the integer algebra on free
words. Linearity and left and right translations suffice to generate it.
-/

namespace SymbolAtlas
open MonoidAlgebra

variable {L F : Type} [Field F] {p : ℕ}

def Allowed (f : L → Fˣ) : Rule L → Prop
  | .same a b => f a = f b
  | .split a b c => f a * f b = f c
  | .stein a b => (f a:F) + (f b:F) = 1
  | .kill => True

def Line.times (l : Line L) (z : ℤ) := {l with z := z*l.z}
def Line.before (l : Line L) (u : FreeMonoid L) := {l with u := u*l.u}
def Line.after (l : Line L) (v : FreeMonoid L) := {l with v := l.v*v}

noncomputable section
variable {f : L → Fˣ} {x y : Rows L}

def Span (p : ℕ) (f : L → Fˣ) (x : Rows L) : Prop :=
  ∃ ls : List (Line L), (∀ l ∈ ls, Allowed f l.r) ∧ x = (ls.map (Line.weight p)).sum

lemma Span.zero : Span p f 0 := ⟨[],by simp,by simp⟩

lemma Span.add (hx : Span p f x) (hy : Span p f y) : Span p f (x+y) := by
  obtain ⟨lx,hx,rfl⟩ := hx
  obtain ⟨ly,hy,rfl⟩ := hy
  refine ⟨lx++ly,?_,by simp⟩
  intro l hl
  exact (List.mem_append.mp hl).elim (hx l) (hy l)

lemma Span.each (ls : List (Line L)) (h : ∀ l ∈ ls, Allowed f l.r)
    (g : Rows L →+ Rows L) (h' : ∀ l, Allowed f l.r → Span p f (g (Line.weight p l))) :
    Span p f (g ((ls.map (Line.weight p)).sum)) := by
  induction ls with
  | nil => simpa using (Span.zero (f:=f) (p:=p))
  | cons l ls ih =>
    rw [List.map_cons,List.sum_cons,map_add]
    exact (h' l (h l (by simp))).add (ih fun _ hl => h _ (List.mem_cons_of_mem _ hl))

lemma Span.line (l : Line L) (h : Allowed f l.r) : Span p f (l.weight p) :=
  ⟨[l],by simpa using h,by simp⟩

lemma Span.scale (hx : Span p f x) (z : ℤ) : Span p f (z • x) := by
  obtain ⟨ls,h,rfl⟩ := hx
  refine Span.each ls h (DistribSMul.toAddMonoidHom _ z) ?_
  intro l hl
  have he : z • l.weight p = (l.times z).weight p := by
    simp only [Line.times,Line.weight,mul_smul]
  exact (congrArg (Span p f) he).mpr (Span.line _ hl)

lemma Span.neg (hx : Span p f x) : Span p f (-x) := by simpa using hx.scale (-1)

lemma Span.word_left (hx : Span p f x) (u : FreeMonoid L) : Span p f (basis u*x) := by
  obtain ⟨ls,h,rfl⟩ := hx
  refine Span.each ls h (AddMonoidHom.mulLeft (basis u)) ?_
  intro l hl
  have he : basis u*l.weight p = (l.before u).weight p := by
    simp only [Line.before,Line.weight,basis_mul,mul_smul_comm,mul_assoc]
  exact (congrArg (Span p f) he).mpr (Span.line _ hl)

lemma Span.suffix (hx : Span p f x) (v : FreeMonoid L) : Span p f (x*basis v) := by
  obtain ⟨ls,h,rfl⟩ := hx
  refine Span.each ls h (AddMonoidHom.mulRight (basis v)) ?_
  intro l hl
  have he : l.weight p*basis v = (l.after v).weight p := by
    simp only [Line.after,Line.weight,basis_mul,smul_mul_assoc,mul_assoc]
  exact (congrArg (Span p f) he).mpr (Span.line _ hl)

lemma Span.left (hx : Span p f x) (a : Rows L) : Span p f (a*x) := by
  induction a using MonoidAlgebra.induction_on with
  | of u => exact hx.word_left u
  | add _ _ ha hb => rw [add_mul]; exact ha.add hb
  | smul z _ ha => rw [smul_mul_assoc]; exact ha.scale z

lemma Span.right (hx : Span p f x) (a : Rows L) : Span p f (x*a) := by
  induction a using MonoidAlgebra.induction_on with
  | of v => exact hx.suffix v
  | add _ _ ha hb => rw [mul_add]; exact ha.add hb
  | smul z _ ha => rw [mul_smul_comm]; exact ha.scale z

def rules (p : ℕ) (f : L → Fˣ) : Set (Rows L) :=
  {x | ∃ r, Allowed f r ∧ x = r.weight p}

def relations (p : ℕ) (f : L → Fˣ) := TwoSidedIdeal.span (rules p f)

lemma span_of_mem (h : x ∈ relations p f) : Span p f x := by
  induction h using TwoSidedIdeal.span_induction with
  | mem x hx =>
    obtain ⟨r,hr,rfl⟩ := hx
    simpa only [Line.weight,basis_one,one_smul,mul_one,one_mul] using
      Span.line (p:=p) (f:=f) ⟨1,1,r,1⟩ hr
  | zero => exact Span.zero
  | add _ _ _ _ hx hy => exact hx.add hy
  | neg _ _ hx => exact hx.neg
  | left_absorb a _ _ hx => exact hx.left a
  | right_absorb b _ _ hx => exact hx.right b

end
end SymbolAtlas

/-
## Completeness and soundness of the rows

The Milnor ring maps into the quotient of the integer word algebra by
the four families of relations. Lifting a symbol equality to this quotient
gives ideal membership and hence a finite signed tally. Evaluation in the
Milnor ring gives the converse.
-/

noncomputable section
namespace SymbolAtlas
open MilnorK

variable {L F R : Type} [Field F] [Ring R] {f : L → Fˣ} {p n k q : ℕ}

lemma mk_milnor_map (g : Fˣ → R) (hm : ∀ a b, g (a*b) = g a+g b)
    (hs : ∀ a b : Fˣ, (a:F)+(b:F) = 1 → g a*g b = 0) (hp : (p:R) = 0) :
    ∃ φ : MilnorK F p →+* R, ∀ a : Fˣ, φ (MilnorK.of p a) = g a := by
  have h₁ : g 1 = 0 := by simpa using hm 1 1
  let h : Additive Fˣ →+ R := {
    toFun := fun a => g a.toMul
    map_zero' := h₁
    map_add' := fun a b => hm a.toMul b.toMul }
  let ψ := (TensorAlgebra.lift ℤ h.toIntLinearMap).toRingHom
  have he (a : Fˣ) : ψ (TensorAlgebra.ι ℤ (Additive.ofMul a)) = g a :=
    TensorAlgebra.lift_ι_apply _ _
  have hw : ∀ ⦃x y⦄, MilnorK.Rel F p x y → ψ x = ψ y := by
    intro x y hr
    cases hr with
    | steinberg a b hab => rw [map_mul,he,he,map_zero,hs _ _ hab]
    | natCast => rw [map_natCast,map_zero,hp]
  exact ⟨RingQuot.lift ⟨ψ,hw⟩,fun a =>
    (RingQuot.lift_mkRingHom_apply ψ hw _).trans (he a)⟩

abbrev Target (p : ℕ) (f : L → Fˣ) := (relations p f).ringCon.Quotient

def project (p : ℕ) (f : L → Fˣ) : Rows L →+* Target p f := (relations p f).ringCon.mk'

lemma project_zero (x : Rows L) : project p f x = 0 ↔ x ∈ relations p f := by
  rw [TwoSidedIdeal.mem_iff,← RingCon.eq]
  rfl

lemma project_allowed (p : ℕ) {r : Rule L} (h : Allowed f r) :
    project p f (r.weight p) = 0 :=
  (project_zero _).mpr (TwoSidedIdeal.subset_span ⟨r,h,rfl⟩)

lemma project_same (p : ℕ) {a b : L} (h : f a = f b) :
    project p f (mark a) = project p f (mark b) := by
  have he := project_allowed p (f:=f) (r:=.same a b) h
  rwa [Rule.weight,map_sub,sub_eq_zero] at he

lemma lift_project (p : ℕ) (hf : Function.Surjective f) :
    ∃ φ : MilnorK F p →+* Target p f, ∀ a, φ (MilnorK.of p (f a)) = project p f (mark a) := by
  choose b hb using hf
  let g := fun a => project p f (mark (b a))
  have hm (x y : Fˣ) : g (x*y) = g x+g y := by
    have hr : Allowed f (.split (b x) (b y) (b (x*y))) := by simp [Allowed,hb]
    have hh := project_allowed p hr
    rw [Rule.weight,map_sub,map_add,sub_eq_zero] at hh
    exact hh.symm
  have hs (x y : Fˣ) (h : (x:F)+(y:F) = 1) : g x*g y = 0 := by
    have hr : Allowed f (.stein (b x) (b y)) := by simpa [Allowed,hb]
    have hh := project_allowed p hr
    rw [Rule.weight,map_mul] at hh
    exact hh
  have hp := project_allowed p (f:=f) (r:=.kill) trivial
  rw [Rule.weight,map_natCast] at hp
  obtain ⟨φ,hφ⟩ := mk_milnor_map g hm hs hp
  exact ⟨φ,fun a => (hφ _).trans (project_same p (hb _))⟩

def evaluate (p : ℕ) (f : L → Fˣ) : Rows L →+* MilnorK F p :=
  (MonoidAlgebra.lift ℤ _ _ (FreeMonoid.lift (fun a => MilnorK.of p (f a)))).toRingHom

lemma eval_mark (p : ℕ) (f : L → Fˣ) (a : L) : evaluate p f (mark a) = MilnorK.of p (f a) := by
  rw [evaluate,mark,basis,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,MonoidAlgebra.lift_of,
    FreeMonoid.lift_eval_of]

lemma eval_zero (p : ℕ) {r : Rule L} (h : Allowed f r) : evaluate p f (r.weight p) = 0 := by
  cases r with
  | same a b =>
    change f a = f b at h
    rw [Rule.weight,map_sub,eval_mark,eval_mark,h,sub_self]
  | split a b c =>
    change f a*f b = f c at h
    rw [Rule.weight,map_sub,map_add,eval_mark,eval_mark,eval_mark,← h,of_mul,sub_self]
  | stein a b =>
    rw [Rule.weight,map_mul,eval_mark,eval_mark]
    exact of_mul_of_eq_zero _ _ _ h
  | kill => rw [Rule.weight,map_natCast,natCast_eq_zero]

lemma Span.eval_zero {x : Rows L} (h : Span p f x) : evaluate p f x = 0 := by
  obtain ⟨ls,h,rfl⟩ := h
  rw [map_list_sum]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
  rw [Line.weight,map_zsmul,map_mul,map_mul,SymbolAtlas.eval_zero p (h l hl),
    mul_zero,zero_mul,smul_zero]

def symbols (p : ℕ) (f : L → Fˣ) (a : ArrayOf L k n) :=
  ∑ i, symbol p (f ∘ a i)

lemma map_symbols (a : ArrayOf L k n) {φ : MilnorK F p →+* R} {ψ : Rows L →+* R}
    (h : ∀ x, φ (MilnorK.of p (f x)) = ψ (mark x)) :
    φ (symbols p f a) = ψ (total a) := by
  rw [symbols,total,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (s : Fin n → L) : φ (symbol p (f ∘ s)) = ψ (basis (letters s)) := by
    clear a
    induction n with
    | zero => simp [letters,basis_one]
    | succ n ih =>
      rw [symbol_succ,map_mul,Function.comp_apply,h]
      have hs := ih (fun j => s j.succ)
      unfold letters at hs
      rw [letters,List.ofFn_succ,FreeMonoid.ofList_cons,basis_mul,map_mul,← hs]
      rfl
  exact he (a i)

theorem equality_iff [DecidableEq L] (hf : Function.Surjective f)
    (a : ArrayOf L k n) (b : ArrayOf L q n) :
    symbols p f a = symbols p f b ↔
      ∃ ls : List (Line L), tally p a b ls = true ∧ ∀ l ∈ ls, Allowed f l.r := by
  constructor
  · intro h
    obtain ⟨φ,hφ⟩ := lift_project p hf
    have he : project p f (total a-total b) = 0 := by
      rw [map_sub,← map_symbols a hφ,← map_symbols b hφ,h,sub_self]
    obtain ⟨ls,hl,he'⟩ := span_of_mem ((project_zero _).mp he)
    exact ⟨ls,(tally_iff _ _ _ _).mpr he',hl⟩
  rintro ⟨ls,hl,h⟩
  have hs : Span p f (total a-total b) := ⟨ls,h,(tally_iff _ _ _ _).mp hl⟩
  have he := hs.eval_zero
  have hφ (x : L) : RingHom.id _ (MilnorK.of p (f x)) = evaluate p f (mark x) :=
    (eval_mark _ _ _).symm
  rwa [map_sub,← map_symbols a hφ,← map_symbols b hφ,RingHom.id_apply,RingHom.id_apply,
    sub_eq_zero] at he

end SymbolAtlas
end

/-
## Relabelling a tally

Identification of letters may merge columns. All zero balances persist,
because the relabelling extends to a ring homomorphism.
-/

namespace SymbolAtlas

variable {L M : Type} {p n k q : ℕ}

def Rule.relabel (g : L → M) : Rule L → Rule M
  | .same a b => .same (g a) (g b)
  | .split a b c => .split (g a) (g b) (g c)
  | .stein a b => .stein (g a) (g b)
  | .kill => .kill

def Line.relabel (g : L → M) (l : Line L) : Line M :=
  ⟨l.z,FreeMonoid.map g l.u,l.r.relabel g,FreeMonoid.map g l.v⟩

def relabel (g : L → M) (a : ArrayOf L k n) : ArrayOf M k n := fun i j => g (a i j)

noncomputable section

def send (g : L → M) := MonoidAlgebra.mapDomainRingHom ℤ (FreeMonoid.map g)

lemma send_basis (g : L → M) (w : FreeMonoid L) : send g (basis w) = basis (FreeMonoid.map g w) := by
  exact MonoidAlgebra.mapDomain_single

lemma send_mark (g : L → M) (a : L) : send g (mark a) = mark (g a) := by
  rw [mark,send_basis,FreeMonoid.map_of,mark]

lemma send_total (g : L → M) (a : ArrayOf L k n) :
    send g (total a) = total (relabel g a) := by
  rw [total,total,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [send_basis,letters,← FreeMonoid.ofList_map,List.map_ofFn]
  rfl

lemma send_rule (g : L → M) (r : Rule L) (p : ℕ) :
    send g (r.weight p) = (r.relabel g).weight p := by
  cases r <;> simp only [Rule.relabel,Rule.weight,map_add,map_mul,map_sub,map_natCast,send_mark]

lemma send_line (g : L → M) (l : Line L) (p : ℕ) :
    send g (l.weight p) = (l.relabel g).weight p := by
  rw [Line.weight,map_zsmul,map_mul,map_mul,send_basis,send_basis,send_rule]
  rfl

lemma send_tally [DecidableEq L] [DecidableEq M] (g : L → M)
    {a : ArrayOf L k n} {b : ArrayOf L q n} {ls : List (Line L)} (h : tally p a b ls = true) :
    tally p (relabel g a) (relabel g b) (ls.map (Line.relabel g)) = true := by
  have hh := congrArg (send g) ((tally_iff _ _ _ _).mp h)
  apply (tally_iff _ _ _ _).mpr
  simpa only [map_sub,send_total,map_list_sum,List.map_map,Function.comp_def,send_line] using hh

end
end SymbolAtlas

/-
## Terms and finite Boolean formulas

The numeric generators are the input coefficients. Separate probes are
used only to ensure a large enough model of the field axioms. The term
root of a packed list will name one root of a monic polynomial.
-/

namespace SymbolAtlas

inductive Label (α : Type)
  | gen (i : ℕ)
  | probe (i : α)
  | zero
  | one
  | plus (u v : Label α)
  | neg (u : Label α)
  | times (u v : Label α)
  | inv (u : Label α)
  | nil
  | cons (u v : Label α)
  | root (u : Label α)
deriving DecidableEq

variable {α β : Type}

def Label.send (g : α → β) : Label α → Label β
  | .gen i => .gen i
  | .probe i => .probe (g i)
  | .zero => .zero
  | .one => .one
  | .plus a b => .plus (a.send g) (b.send g)
  | .neg a => .neg (a.send g)
  | .times a b => .times (a.send g) (b.send g)
  | .inv a => .inv (a.send g)
  | .nil => .nil
  | .cons a b => .cons (a.send g) (b.send g)
  | .root a => .root (a.send g)

inductive Test (A : Type)
  | yes
  | eq (x y : A)
  | both (u v : Test A)
  | no (u : Test A)

abbrev Table (A : Type) := A × A → Bool

namespace Test
variable {A B : Type}

def either (u v : Test A) := no (both (no u) (no v))
def implies (u v : Test A) := either (no u) v
def all {S : Type} (l : List S) (f : S → Test A) : Test A :=
  l.foldr (fun x t => both (f x) t) yes

def run (e : Table A) : Test A → Bool
  | .yes => true
  | .eq x y => e (x,y)
  | .both u v => u.run e && v.run e
  | .no u => !(u.run e)

def map (g : A → B) : Test A → Test B
  | .yes => .yes
  | .eq x y => .eq (g x) (g y)
  | .both u v => .both (u.map g) (v.map g)
  | .no u => .no (u.map g)

def probes (t : Test A) : List (A × A) :=
  match t with
  | .yes => []
  | .eq x y => [(x,y)]
  | .both u v => u.probes ++ v.probes
  | .no u => u.probes

def pull (g : A → B) (e : Table B) : Table A := fun p => e (g p.1,g p.2)

lemma run_map (g : A → B) (e : Table B) (u : Test A) : (u.map g).run e = u.run (pull g e) := by
  induction u <;> simp_all only [map,run,pull]

@[simp] lemma run_yes (e : Table A) : run e yes = true := rfl
@[simp] lemma run_eq (e : Table A) (x y : A) : run e (eq x y) = e (x,y) := rfl
@[simp] lemma run_both (e : Table A) (u v : Test A) :
    (u.both v).run e = true ↔ u.run e = true ∧ v.run e = true := by simp [run]
@[simp] lemma run_no (e : Table A) (u : Test A) :
    u.no.run e = true ↔ ¬u.run e = true := by cases h : u.run e <;> simp [run,h]

@[simp] lemma run_either (e : Table A) (u v : Test A) :
    (u.either v).run e = true ↔ u.run e = true ∨ v.run e = true := by
  cases h : u.run e <;> simp [either,h]

@[simp] lemma run_implies (e : Table A) (u v : Test A) :
    (u.implies v).run e = true ↔ (u.run e = true → v.run e = true) := by
  simp [implies,imp_iff_not_or]

@[simp] lemma run_all {S : Type} (e : Table A) (l : List S) (f : S → Test A) :
    (all l f).run e = true ↔ ∀ x ∈ l, (f x).run e = true := by
  induction l <;> simp_all [all]

lemma run_congr {e e' : Table A} (u : Test A) (h : ∀ p ∈ u.probes, e p = e' p) :
    u.run e = u.run e' := by
  induction u with
  | yes => rfl
  | eq a b => exact h _ (by simp [probes])
  | no u ih => rw [run,run,ih h]
  | both u v iu iv =>
    rw [run,run,iu (fun p hp => h _ (List.mem_append_left _ hp)),
      iv (fun p hp => h _ (List.mem_append_right _ hp))]

lemma continuous_run (u : Test A) : Continuous (fun e => u.run e) := by
  induction u with
  | yes => exact continuous_const
  | eq a b => exact continuous_apply _
  | no u ih =>
    exact (continuous_of_discreteTopology (f:=Bool.not)).comp ih
  | both u v iu iv =>
    exact (continuous_of_discreteTopology (f:=fun p : Bool × Bool => p.1 && p.2)).comp
      (iu.prodMk iv)

lemma open_true (u : Test A) : IsOpen {e | u.run e = true} :=
  (isOpen_discrete ({true} : Set Bool)).preimage (continuous_run u)

end Test
end SymbolAtlas

/-
## Coding monic polynomials

A root term is constrained only at a packed list of positive length.
For a given algebraically closed field the root selection may be arbitrary.
-/

namespace SymbolAtlas
open Polynomial

variable {α β K : Type} [Field K] {n : ℕ}

def Label.num (k : ℕ) : Label α :=
  Nat.rec .zero (fun _ x => .plus x .one) k

def Label.power (x : Label α) (k : ℕ) : Label α :=
  Nat.rec .one (fun _ y => .times y x) k

def Label.sum (l : List (Label α)) : Label α := l.foldr .plus .zero
def Label.pack (l : List (Label α)) : Label α := l.foldr .cons .nil

def Label.evalMonic (c : Fin n → Label α) (x : Label α) : Label α :=
  .plus (x.power n) (.sum (List.ofFn fun i => (c i).times (x.power i.val)))

def Label.witness (c : Fin n → Label α) : Label α := .root (.pack (List.ofFn c))

lemma Label.send_num (g : α → β) (n : ℕ) : (num n).send g = num n := by
  induction n with
  | zero => rfl
  | succ n h => exact congrArg (fun x => x.plus one) h

lemma Label.send_power (g : α → β) (x : Label α) (n : ℕ) :
    (x.power n).send g = (x.send g).power n := by
  induction n with
  | zero => rfl
  | succ n h => exact congrArg (fun y => y.times (x.send g)) h

lemma Label.send_sum (g : α → β) (l : List (Label α)) :
    (sum l).send g = sum (l.map (send g)) := by
  induction l <;> simp_all [sum,send]

lemma Label.send_pack (g : α → β) (l : List (Label α)) :
    (pack l).send g = pack (l.map (send g)) := by
  induction l <;> simp_all [pack,send]

lemma Label.send_witness (g : α → β) (c : Fin n → Label α) :
    (witness c).send g = witness (send g ∘ c) := by
  rw [witness,send,send_pack,List.map_ofFn,witness]

lemma Label.send_evalMonic (g : α → β) (c : Fin n → Label α) (x : Label α) :
    (evalMonic c x).send g = evalMonic (send g ∘ c) (x.send g) := by
  simp only [evalMonic,send,send_power,send_sum,List.map_ofFn,Function.comp_def]

structure Correct (v : Label α → K) : Prop where
  zero : v .zero = 0
  one : v .one = 1
  plus : ∀ a b, v (.plus a b) = v a+v b
  neg : ∀ a, v (.neg a) = -v a
  times : ∀ a b, v (.times a b) = v a*v b
  inv : ∀ a, v (.inv a) = (v a)⁻¹

def Reads (e : Table (Label α)) (v : Label α → K) : Prop :=
  ∀ x y, e (x,y) = true ↔ v x = v y

variable {v : Label α → K}

lemma Correct.num (h : Correct v) (n : ℕ) : v (.num n) = n := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact h.zero
  | succ n ih =>
    change v (.plus (.num n) .one) = _
    rw [h.plus,ih,h.one,Nat.cast_succ]

lemma Correct.power (h : Correct v) (x : Label α) (n : ℕ) :
    v (x.power n) = v x ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact h.one
  | succ n ih =>
    change v (.times (x.power n) x) = _
    rw [h.times,ih,pow_succ]

lemma Correct.sum (h : Correct v) (l : List (Label α)) :
    v (.sum l) = (l.map v).sum := by
  induction l with
  | nil => exact h.zero
  | cons x l ih =>
    change v (.plus x (.sum l)) = _
    rw [h.plus,ih,List.map_cons,List.sum_cons]

noncomputable section

def monics (K : Type) [Field K] (n : ℕ) :
    {p : K[X] // p.Monic ∧ p.natDegree = n} ≃ (Fin n → K) :=
  (monicEquivDegreeLT n).trans (degreeLTEquiv K n).toEquiv

lemma eval_monics (c : Fin n → K) (x : K) :
    ((monics K n).symm c).val.eval x = x^n + ∑ i, c i * x^i.val := by
  simp [monics,monicEquivDegreeLT,degreeLTEquiv,eval_finsetSum]

lemma Correct.evalMonic (h : Correct v) (c : Fin n → Label α) (x : Label α) :
    v (.evalMonic c x) = ((monics K n).symm (v ∘ c)).val.eval (v x) := by
  simp only [Label.evalMonic,h.plus,h.power,h.sum,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply,h.times,eval_monics]

def rootValue [IsAlgClosed K] (a : Σ n, Fin n → K) : K :=
  if h : 0 < a.1 then
    (IsAlgClosed.exists_root ((monics K a.1).symm a.2).val
      (natDegree_pos_iff_degree_pos.mp
        (by rw [((monics K a.1).symm a.2).property.2]; exact h)).ne').choose
  else 0

lemma rootValue_ok [IsAlgClosed K] (c : Fin n → K) (hn : 0 < n) :
    ((monics K n).symm c).val.eval (rootValue (List.equivSigmaTuple (List.ofFn c))) = 0 := by
  rw [show List.equivSigmaTuple (List.ofFn c) = ⟨n,c⟩ from
    List.equivSigmaTuple.apply_symm_apply ⟨n,c⟩,rootValue,dif_pos hn]
  exact (IsAlgClosed.exists_root ((monics K n).symm c).val
    (natDegree_pos_iff_degree_pos.mp
      (by rw [((monics K n).symm c).property.2]; exact hn)).ne').choose_spec

end
end SymbolAtlas

/-
## Ground field tests

Only finitely many instances of these tests are used in any certificate.
The characteristic tests record exactly where characteristic zero enters.
The separation tests ask for distinct values of the additional probes.
-/

namespace SymbolAtlas

inductive Law (α : Type)
  | refl (a : Label α)
  | symm (a b : Label α)
  | trans (a b c : Label α)
  | add (a b c d : Label α)
  | mul (a b c d : Label α)
  | neg (a b : Label α)
  | inv (a b : Label α)
  | assoc (a b c : Label α)
  | zero_add (a : Label α)
  | cancel (a : Label α)
  | massoc (a b c : Label α)
  | comm (a b : Label α)
  | unit (a : Label α)
  | inverse (a : Label α)
  | izero
  | distrib (a b c : Label α)
  | char (n : ℕ)
  | radical (n : ℕ) (c : Fin (n+1) → Label α)
  | separate (i j : α)

variable {α β : Type}

def Law.test [DecidableEq α] : Law α → Test (Label α)
  | .refl a => .eq a a
  | .symm a b => .implies (.eq a b) (.eq b a)
  | .trans a b c => .implies (.eq a b) (.implies (.eq b c) (.eq a c))
  | .add a b c d => .implies (.eq a b) (.implies (.eq c d) (.eq (.plus a c) (.plus b d)))
  | .mul a b c d => .implies (.eq a b) (.implies (.eq c d) (.eq (.times a c) (.times b d)))
  | .neg a b => .implies (.eq a b) (.eq (.neg a) (.neg b))
  | .inv a b => .implies (.eq a b) (.eq (.inv a) (.inv b))
  | .assoc a b c => .eq (.plus (.plus a b) c) (.plus a (.plus b c))
  | .zero_add a => .eq (.plus .zero a) a
  | .cancel a => .eq (.plus (.neg a) a) .zero
  | .massoc a b c => .eq (.times (.times a b) c) (.times a (.times b c))
  | .comm a b => .eq (.times a b) (.times b a)
  | .unit a => .eq (.times .one a) a
  | .inverse a => .either (.eq a .zero) (.eq (.times a (.inv a)) .one)
  | .izero => .eq (.inv .zero) .zero
  | .distrib a b c => .eq (.times a (.plus b c)) (.plus (.times a b) (.times a c))
  | .char n => .no (.eq (.num (n+1)) .zero)
  | .radical _ c => .eq (.evalMonic c (.witness c)) .zero
  | .separate i j => if i=j then .yes else .no (.eq (.probe i) (.probe j))

def Law.bound : Law α → ℕ
  | .char n => n+1
  | _ => 0

def Law.used : Law α → List α
  | .separate i j => [i,j]
  | _ => []

def Law.rename (g : α → β) : Law α → Law β
  | .refl a => .refl (a.send g)
  | .symm a b => .symm (a.send g) (b.send g)
  | .trans a b c => .trans (a.send g) (b.send g) (c.send g)
  | .add a b c d => .add (a.send g) (b.send g) (c.send g) (d.send g)
  | .mul a b c d => .mul (a.send g) (b.send g) (c.send g) (d.send g)
  | .neg a b => .neg (a.send g) (b.send g)
  | .inv a b => .inv (a.send g) (b.send g)
  | .assoc a b c => .assoc (a.send g) (b.send g) (c.send g)
  | .zero_add a => .zero_add (a.send g)
  | .cancel a => .cancel (a.send g)
  | .massoc a b c => .massoc (a.send g) (b.send g) (c.send g)
  | .comm a b => .comm (a.send g) (b.send g)
  | .unit a => .unit (a.send g)
  | .inverse a => .inverse (a.send g)
  | .izero => .izero
  | .distrib a b c => .distrib (a.send g) (b.send g) (c.send g)
  | .char n => .char n
  | .radical n c => .radical n (Label.send g ∘ c)
  | .separate i j => .separate (g i) (g j)

lemma Law.test_rename [DecidableEq α] [DecidableEq β] (g : α → β) (l : Law α)
    (hg : Set.InjOn g {x | x ∈ l.used}) :
    (l.rename g).test = l.test.map (Label.send g) := by
  cases l <;> try rfl
  case char n => simp only [test,rename,Test.map,Label.send_num,Label.send]
  case radical n c =>
    simp only [test,rename,Test.map,Label.send_evalMonic,Label.send_witness,Label.send]
  case separate i j =>
    have h : g i = g j ↔ i = j := ⟨fun he => hg (by simp [used]) (by simp [used]) he,
      congrArg _⟩
    simp only [test,rename,h]
    split <;> rfl

def Model [DecidableEq α] (e : Table (Label α)) : Prop :=
  ∀ l : Law α, l.test.run e = true

end SymbolAtlas

/-
## Reading the tests in an algebraically closed field
-/

noncomputable section
namespace SymbolAtlas
variable {α K : Type} [Field K]

def Enough (K : Type) [Field K] (N : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ N → (n:K) ≠ 0

lemma enough_zero [CharZero K] (N : ℕ) : Enough K N :=
  fun _ hn _ => Nat.cast_ne_zero.mpr hn.ne'

lemma enough_large (q N : ℕ) [CharP K q] (hq : N < q) : Enough K N := by
  intro n hn hn' h
  exact (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff K q n).mp h)).not_gt (hn'.trans_lt hq)

open scoped Classical in
def truth (v : Label α → K) : Table (Label α) := fun p => decide (v p.1 = v p.2)

omit [Field K] in
lemma reads_truth (v : Label α → K) :
    ∀ x y, truth v (x,y) = true ↔ v x = v y := by
  intro x y
  simp [truth]

variable [IsAlgClosed K]

def unpack (b : ℕ → K) (i : α → K) : Label α → K × List K
  | .gen j => (b j,[])
  | .probe j => (i j,[])
  | .zero => (0,[])
  | .one => (1,[])
  | .plus a c => ((unpack b i a).1 + (unpack b i c).1,[])
  | .neg a => (-(unpack b i a).1,[])
  | .times a c => ((unpack b i a).1 * (unpack b i c).1,[])
  | .inv a => ((unpack b i a).1⁻¹,[])
  | .nil => (0,[])
  | .cons a c => (0,(unpack b i a).1 :: (unpack b i c).2)
  | .root a => (rootValue (List.equivSigmaTuple (unpack b i a).2),[])

def interpret (b : ℕ → K) (i : α → K) (x : Label α) := (unpack b i x).1

lemma correct_interpret (b : ℕ → K) (i : α → K) : Correct (interpret b i) :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

lemma unpack_pack (b : ℕ → K) (i : α → K) (l : List (Label α)) :
    (unpack b i (.pack l)).2 = l.map (interpret b i) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change interpret b i x :: (unpack b i (.pack l)).2 = _
    rw [ih,List.map_cons]

lemma interpret_root (b : ℕ → K) (i : α → K) {n : ℕ} (c : Fin (n+1) → Label α) :
    interpret b i (.evalMonic c (.witness c)) = 0 := by
  rw [(correct_interpret b i).evalMonic]
  have he : interpret b i (.witness c) =
      rootValue (List.equivSigmaTuple (List.ofFn (interpret b i ∘ c))) := by
    rw [interpret,Label.witness,unpack,unpack_pack,List.map_ofFn]
  rw [he]
  exact rootValue_ok _ (by omega)

lemma law_true [DecidableEq α] (b : ℕ → K) (i : α → K) (l : Law α)
    (hi : Set.InjOn i {x | x ∈ l.used}) {N : ℕ} (hb : l.bound ≤ N) (hc : Enough K N) :
    l.test.run (truth (interpret b i)) = true := by
  have h := correct_interpret b i
  cases l <;> simp only [Law.test,Test.run_eq,Test.run_no,Test.run_implies,Test.run_either,
    reads_truth,h.zero,h.one,h.plus,h.neg,h.times,h.inv,h.num,interpret_root]
  case symm => exact Eq.symm
  case trans => exact Eq.trans
  case add | mul => intro h₁ h₂; rw [h₁,h₂]
  case neg | inv => exact congrArg _
  case assoc => exact add_assoc _ _ _
  case zero_add => exact zero_add _
  case cancel => exact neg_add_cancel _
  case massoc => exact mul_assoc _ _ _
  case comm => exact mul_comm _ _
  case unit => exact one_mul _
  case inverse a =>
    exact or_iff_not_imp_left.mpr mul_inv_cancel₀
  case izero => exact inv_zero
  case distrib => exact mul_add _ _ _
  case char n => exact hc _ (by omega : 0 < n+1) hb
  case separate a c =>
    by_cases he : a=c
    · rw [if_pos he,Test.run_yes]
    rw [if_neg he,Test.run_no,Test.run_eq,reads_truth]
    exact fun h => he (hi (by simp [Law.used]) (by simp [Law.used]) h)

end SymbolAtlas
end

/-
## The converse interpretation

Any full truth table satisfying the ground laws defines an algebraically
closed field. Its elements are precisely the classes of terms.
-/

namespace SymbolAtlas
open Test

variable {α : Type} [DecidableEq α] {e : Table (Label α)}

def classes (h : Model e) : Setoid (Label α) where
  r x y := e (x,y) = true
  iseqv := {
    refl := fun x => h (.refl x)
    symm := by
      intro x y
      simpa only [Law.test,run_implies,run_eq] using h (.symm x y)
    trans := by
      intro x y z
      simpa only [Law.test,run_implies,run_eq] using h (.trans x y z) }

abbrev Carrier (h : Model e) := Quotient (classes h)

def name (h : Model e) : Label α → Carrier h := Quotient.mk _

lemma name_eq (h : Model e) (x y : Label α) : name h x = name h y ↔ e (x,y) = true :=
  Quotient.eq_iff_equiv

lemma name_surj (h : Model e) : Function.Surjective (name h) := Quotient.mk_surjective

lemma probe_inj (h : Model e) : Function.Injective (name h ∘ Label.probe) := by
  intro i j he
  by_contra hn
  have hh := h (.separate i j)
  rw [Law.test,if_neg hn,run_no,run_eq] at hh
  exact hh ((name_eq h _ _).mp he)

noncomputable section

abbrev makeField (h : Model e) : Field (Carrier h) := by
  let K := Carrier h
  let : Zero K := ⟨name h .zero⟩
  let : One K := ⟨name h .one⟩
  let : Add K := ⟨Quotient.map₂ Label.plus (by
    intro x y hxy u v huv
    have ht := h (.add x y u v)
    rw [Law.test,run_implies,run_implies,run_eq,run_eq,run_eq] at ht
    exact ht hxy huv)⟩
  let : Mul K := ⟨Quotient.map₂ Label.times (by
    intro x y hxy u v huv
    have ht := h (.mul x y u v)
    rw [Law.test,run_implies,run_implies,run_eq,run_eq,run_eq] at ht
    exact ht hxy huv)⟩
  let : Neg K := ⟨Quotient.map Label.neg (by
    intro x y hxy
    have ht := h (.neg x y)
    rw [Law.test,run_implies,run_eq,run_eq] at ht
    exact ht hxy)⟩
  let : Inv K := ⟨Quotient.map Label.inv (by
    intro x y hxy
    have ht := h (.inv x y)
    rw [Law.test,run_implies,run_eq,run_eq] at ht
    exact ht hxy)⟩
  refine Field.ofMinimalAxioms K ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
      Quotient.sound (h (.assoc a b c))
  · exact fun x => Quotient.inductionOn x fun a => Quotient.sound (h (.zero_add a))
  · exact fun x => Quotient.inductionOn x fun a => Quotient.sound (h (.cancel a))
  · exact fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
      Quotient.sound (h (.massoc a b c))
  · exact fun x y => Quotient.inductionOn₂ x y fun a b => Quotient.sound (h (.comm a b))
  · exact fun x => Quotient.inductionOn x fun a => Quotient.sound (h (.unit a))
  · intro x
    induction x using Quotient.inductionOn with
    | _ a =>
      intro ha
      have he := h (.inverse a)
      rw [Law.test,run_either,run_eq,run_eq] at he
      exact Quotient.sound (he.resolve_left (fun he => ha (Quotient.sound he)))
  · exact Quotient.sound (h .izero)
  · exact fun x y z => Quotient.inductionOn₃ x y z fun a b c =>
      Quotient.sound (h (.distrib a b c))
  · refine ⟨name h (.num 1),name h .zero,?_⟩
    rw [ne_eq,name_eq]
    have he := h (.char 0)
    rwa [Law.test,run_no,run_eq] at he

lemma correct_name (h : Model e) :
    let _ := makeField h
    Correct (name h) := by
  let _ := makeField h
  exact ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

lemma model_char_zero (h : Model e) :
    let _ := makeField h
    CharZero (Carrier h) := by
  let _ := makeField h
  apply charZero_of_inj_zero
  intro n hn
  cases n with
  | zero => rfl
  | succ n =>
    have hc := correct_name h
    have he := h (.char n)
    rw [Law.test,run_no,run_eq,← name_eq h,hc.num,hc.zero] at he
    exact (he hn).elim

lemma model_closed (h : Model e) :
    let _ := makeField h
    IsAlgClosed (Carrier h) := by
  let _ := makeField h
  have hc := correct_name h
  apply IsAlgClosed.of_exists_root
  intro P hP hi
  have hn := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hi)
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let a : {P : Polynomial (Carrier h) // P.Monic ∧ P.natDegree = n+1} := ⟨P,hP,he⟩
  let b := monics (Carrier h) _ a
  choose c hd using fun i => name_surj h (b i)
  have hb : name h ∘ c = b := funext hd
  have hh := h (.radical n c)
  rw [Law.test,run_eq,← name_eq h,hc.evalMonic,hc.zero,hb] at hh
  unfold b at hh
  rw [Equiv.symm_apply_apply] at hh
  exact ⟨_,hh⟩

end
end SymbolAtlas

/-
## Reading a full table in the complex field

We can require a distinct probe for every complex number. Terms are
finite trees, so this puts the quotient field at exactly continuum
cardinality. The classification of uncountable algebraically closed fields
then identifies it with the complex field.
-/

noncomputable section
namespace SymbolAtlas
open Cardinal
abbrev Codec := (ℕ × ℂ × ℂ) ≃ ℂ

def tree (c : Codec) : Label ℂ → ℂ
  | .probe z => c (0,z,0)
  | .zero => c (1,0,0)
  | .one => c (2,0,0)
  | .plus a b => c (3,tree c a,tree c b)
  | .neg a => c (4,tree c a,0)
  | .times a b => c (5,tree c a,tree c b)
  | .inv a => c (6,tree c a,0)
  | .nil => c (7,0,0)
  | .cons a b => c (8,tree c a,tree c b)
  | .root a => c (9,tree c a,0)
  | .gen n => c (n+10,0,0)

def readTree (c : Codec) : ℕ → ℂ → Label ℂ
  | 0,_ => .zero
  | k+1,z =>
    let a := c.symm z
    match a.1 with
    | 0 => .probe a.2.1
    | 1 => .zero
    | 2 => .one
    | 3 => .plus (readTree c k a.2.1) (readTree c k a.2.2)
    | 4 => .neg (readTree c k a.2.1)
    | 5 => .times (readTree c k a.2.1) (readTree c k a.2.2)
    | 6 => .inv (readTree c k a.2.1)
    | 7 => .nil
    | 8 => .cons (readTree c k a.2.1) (readTree c k a.2.2)
    | 9 => .root (readTree c k a.2.1)
    | n+10 => .gen n

lemma read_tree (c : Codec) (l : Label ℂ) (k : ℕ) (hk : sizeOf l < k) :
    readTree c k (tree c l) = l := by
  induction l generalizing k <;> cases k <;> simp at hk <;>
    simp only [readTree,tree,Equiv.symm_apply_apply] <;>
    first | rfl | (congr 1 <;> (apply_assumption; omega))

lemma tree_inj (c : Codec) : Function.Injective (tree c) := by
  intro x y h
  let k := sizeOf x+sizeOf y+1
  rw [← read_tree c x k (by unfold k; omega),← read_tree c y k (by unfold k; omega),h]

lemma mk_terms : #(Label ℂ) ≤ #ℂ := by
  have he : #(ℕ × ℂ × ℂ) = #ℂ := by
    simp only [mk_prod,lift_id,mk_nat,mk_complex,continuum_mul_self,aleph0_mul_continuum]
  obtain ⟨c⟩ := Cardinal.eq.mp he
  exact Cardinal.mk_le_of_injective (tree_inj c)

theorem complex_model {e : Table (Label ℂ)} (h : Model e) :
    ∃ v : Label ℂ → ℂ, Function.Surjective v ∧ Correct v ∧ Reads e v := by
  let _ := makeField h
  let _ := model_char_zero h
  let _ := model_closed h
  have ha : #(Carrier h) = #ℂ := le_antisymm
    ((mk_le_of_surjective (name_surj h)).trans mk_terms) (mk_le_of_injective (probe_inj h))
  obtain ⟨g⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero
    (by rw [ha,mk_complex]; exact aleph0_lt_continuum) (Cardinal.eq.mp ha)
  refine ⟨g ∘ name h,g.surjective.comp (name_surj h),?_,?_⟩
  · have hc := correct_name h
    constructor <;> intros <;> simp [hc.zero,hc.one,hc.plus,hc.neg,hc.times,hc.inv]
  intro x y
  rw [Function.comp_apply,Function.comp_apply,g.injective.eq_iff,name_eq]

end SymbolAtlas
end

/-
## Polynomial labels

An input polynomial is a list of exponent tuples and coefficient labels.
This representation also works for intermediate polynomials, where the
coefficients are expressions. Repeated exponents are allowed.
-/

namespace SymbolAtlas

abbrev Ex (m : ℕ) := Fin m → ℕ
abbrev Poly (m : ℕ) (A : Type) := List (Ex m × A)
abbrev Frac (m : ℕ) (A : Type) := Poly m A × Poly m A

variable {m : ℕ} {A B K α β : Type}

def renamePoly (g : A → B) (p : Poly m A) : Poly m B :=
  p.map fun a => (a.1,g a.2)

def renameFrac (g : A → B) (w : Frac m A) : Frac m B :=
  (renamePoly g w.1,renamePoly g w.2)

lemma rename_poly_comp {C : Type} (g : A → B) (h : B → C) (p : Poly m A) :
    renamePoly h (renamePoly g p) = renamePoly (h ∘ g) p := by
  simp only [renamePoly,List.map_map,Function.comp_def]

lemma rename_frac_comp {C : Type} (g : A → B) (h : B → C) (w : Frac m A) :
    renameFrac h (renameFrac g w) = renameFrac (h ∘ g) w := by
  simp only [renameFrac,rename_poly_comp]

noncomputable section
open MvPolynomial
variable [Field K]

def expo (d : Ex m) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm d

lemma expo_inj : Function.Injective (expo (m:=m)) := Finsupp.equivFunOnFinite.symm.injective

lemma expo_surj : Function.Surjective (expo (m:=m)) := Finsupp.equivFunOnFinite.symm.surjective

lemma expo_add (a b : Ex m) : expo (a+b) = expo a + expo b := by
  ext i
  simp [expo]

lemma expo_zero : expo (0 : Ex m) = 0 := by ext; simp [expo]

def poly (v : A → K) (p : Poly m A) : MvPolynomial (Fin m) K :=
  (p.map (fun a => monomial (expo a.1) (v a.2))).sum

lemma poly_cons (v : A → K) (a : Ex m × A) (p : Poly m A) :
    poly v (a::p) = monomial (expo a.1) (v a.2) + poly v p := rfl

lemma poly_append (v : A → K) (p q : Poly m A) : poly v (p++q) = poly v p+poly v q := by
  simp [poly]

lemma poly_rename (v : B → K) (g : A → B) (p : Poly m A) :
    poly v (renamePoly g p) = poly (v ∘ g) p := by
  simp only [poly,renamePoly,List.map_map,Function.comp_def]

lemma poly_congr {v w : A → K} (p : Poly m A) (h : ∀ x ∈ p, v x.2 = w x.2) :
    poly v p = poly w p := by
  unfold poly
  congr 1
  exact List.map_congr_left fun a ha => by rw [h _ ha]

lemma poly_surj {v : A → K} (h : Function.Surjective v) :
    Function.Surjective (poly (m:=m) v) := by
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    obtain ⟨i,rfl⟩ := h a
    obtain ⟨d,rfl⟩ := expo_surj u
    exact ⟨[(d,i)],by simp [poly]⟩
  | add p q hp hq =>
    obtain ⟨s,rfl⟩ := hp
    obtain ⟨t,rfl⟩ := hq
    exact ⟨s++t,poly_append _ _ _⟩

def located (v : A → K) (p : Poly m A) : MvRatFunc (Fin m) K :=
  algebraMap (MvPolynomial (Fin m) K) _ (poly v p)

lemma located_zero (v : A → K) (p : Poly m A) :
    located v p = 0 ↔ poly v p = 0 :=
  map_eq_zero_iff _ (IsFractionRing.injective _ _)

def valueUnit (x : K) : Kˣ := by
  classical
  exact if h : x = 0 then 1 else Units.mk0 x h

lemma valueUnit_nonzero {x : K} (hx : x ≠ 0) : (valueUnit x:K) = x := by
  rw [valueUnit,dif_neg hx]
  rfl

def fraction (v : A → K) (w : Frac m A) : (MvRatFunc (Fin m) K)ˣ :=
  valueUnit (located v w.1 / located v w.2)

lemma fraction_rename (v : B → K) (g : A → B) (w : Frac m A) :
    fraction v (renameFrac g w) = fraction (v ∘ g) w := by
  simp only [fraction,located,renameFrac,poly_rename]

lemma fraction_surj {v : A → K} (h : Function.Surjective v) :
    Function.Surjective (fraction (m:=m) v) := by
  intro z
  obtain ⟨x,y,_,he⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin m) K) (z.val)
  obtain ⟨a,rfl⟩ := poly_surj h x
  obtain ⟨b,rfl⟩ := poly_surj h y
  refine ⟨(a,b),?_⟩
  change valueUnit (algebraMap (MvPolynomial (Fin m) K) (MvRatFunc (Fin m) K) (poly v a) /
    algebraMap _ _ (poly v b)) = z
  rw [he]
  exact Units.ext (valueUnit_nonzero z.ne_zero)

end
end SymbolAtlas

/-
## Boolean polynomial identities

Cross-multiplication below uses only addition, multiplication, negation
and coefficient tests. In particular we never need an ordering of the
coefficient field.
-/

namespace SymbolAtlas

abbrev Pol (m : ℕ) (α : Type) := Poly m (Label α)
abbrev Pair (m : ℕ) (α : Type) := Frac m (Label α)

variable {α β K : Type} {m : ℕ}

def pOne : Pol m α := [(0,.one)]
def minus (p : Pol m α) := p.map fun x => (x.1,x.2.neg)
def shift (x : Ex m × Label α) (q : Pol m α) : Pol m α :=
  q.map fun y => (x.1+y.1,x.2.times y.2)
def times (p q : Pol m α) : Pol m α := p.flatMap fun x => shift x q

def entry (d : Ex m) : Pol m α → Label α
  | [] => .zero
  | x::xs => if x.1=d then .plus x.2 (entry d xs) else entry d xs

def zeros (p : Pol m α) : Test (Label α) :=
  Test.all p fun x => .eq (entry x.1 p) .zero

def equal (p q : Pol m α) := zeros (p ++ minus q)

lemma Test.map_all {A B S T : Type} (g : A → B) (h : S → T)
    (l : List S) (f : S → Test A) (f' : T → Test B) (he : ∀ x, (f x).map g = f' (h x)) :
    (Test.all l f).map g = Test.all (l.map h) f' := by
  induction l <;> simp_all [Test.all,Test.map]

lemma send_append (g : α → β) (p q : Pol m α) :
    renamePoly (Label.send g) (p++q) = renamePoly (Label.send g) p ++ renamePoly (Label.send g) q := by
  simp [renamePoly]

lemma send_minus (g : α → β) (p : Pol m α) :
    renamePoly (Label.send g) (minus p) = minus (renamePoly (Label.send g) p) := by
  simp only [renamePoly,minus,List.map_map,Function.comp_def,Label.send]

lemma send_times (g : α → β) (p q : Pol m α) :
    renamePoly (Label.send g) (times p q) = times (renamePoly (Label.send g) p) (renamePoly (Label.send g) q) := by
  simp only [renamePoly,times,shift,List.map_flatMap,List.flatMap_map,List.map_map,
    Function.comp_def,Label.send]

lemma send_entry (g : α → β) (d : Ex m) (p : Pol m α) :
    (entry d p).send g = entry d (renamePoly (Label.send g) p) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp only [renamePoly,List.map_cons,entry] at ih ⊢
    split <;> simp only [Label.send,ih]

lemma send_zeros (g : α → β) (p : Pol m α) :
    (zeros p).map (Label.send g) = zeros (renamePoly (Label.send g) p) := by
  unfold zeros
  apply Test.map_all
  intro x
  simp only [Test.map,send_entry,Label.send,renamePoly]

lemma send_equal (g : α → β) (p q : Pol m α) :
    (equal p q).map (Label.send g) = equal (renamePoly (Label.send g) p) (renamePoly (Label.send g) q) := by
  rw [equal,equal,send_zeros,send_append,send_minus]

noncomputable section
open MvPolynomial
variable [Field K] {v : Label α → K} {e : Table (Label α)}

lemma poly_one (h : Correct v) : poly v (pOne (m:=m)) = 1 := by
  simp only [poly,pOne,List.map_singleton,List.sum_singleton,expo_zero,h.one]
  exact MvPolynomial.one_def.symm

lemma poly_minus (h : Correct v) (p : Pol m α) : poly v (minus p) = -poly v p := by
  induction p with
  | nil => simp [minus,poly]
  | cons x xs ih =>
    change poly v ((x.1,x.2.neg)::minus xs) = _
    rw [poly_cons,poly_cons,ih,h.neg,map_neg,neg_add]

lemma poly_shift (h : Correct v) (x : Ex m × Label α) (q : Pol m α) :
    poly v (shift x q) = monomial (expo x.1) (v x.2) * poly v q := by
  induction q with
  | nil => simp [shift,poly]
  | cons y ys ih =>
    change poly v ((x.1+y.1,x.2.times y.2)::shift x ys) = _
    rw [poly_cons,poly_cons,ih,h.times,expo_add,mul_add,monomial_mul]

lemma poly_times (h : Correct v) (p q : Pol m α) :
    poly v (times p q) = poly v p * poly v q := by
  induction p with
  | nil => simp [times,poly]
  | cons x xs ih =>
    change poly v (shift x q ++ times xs q) = _
    rw [poly_append,poly_cons,ih,poly_shift h,add_mul]

lemma read_entry (h : Correct v) (d : Ex m) (p : Pol m α) :
    v (entry d p) = coeff (expo d) (poly v p) := by
  induction p with
  | nil => simp [entry,poly,h.zero]
  | cons x xs ih =>
    simp only [entry,poly_cons,coeff_add,coeff_monomial,expo_inj.eq_iff]
    split <;> simp [h.plus,ih]

lemma entry_off (d : Ex m) (p : Pol m α) (hx : ∀ x ∈ p, x.1 ≠ d) : entry d p = .zero := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [entry,if_neg (hx x (by simp))]
    exact ih fun y hy => hx _ (List.mem_cons_of_mem _ hy)

lemma zeros_iff (h : Correct v) (he : Reads e v) (p : Pol m α) :
    (zeros p).run e = true ↔ poly v p = 0 := by
  rw [zeros,Test.run_all]
  constructor
  · intro hh
    apply MvPolynomial.ext
    intro x
    obtain ⟨d,rfl⟩ := expo_surj x
    rw [coeff_zero,← read_entry h]
    by_cases hs : ∃ y ∈ p, y.1 = d
    · obtain ⟨y,hy,rfl⟩ := hs
      exact ((he _ _).mp (hh y hy)).trans h.zero
    rw [entry_off _ _ (by simpa only [not_exists,not_and] using hs),h.zero]
  intro hp x _
  rw [Test.run_eq,he,read_entry h,hp,coeff_zero,h.zero]

lemma equal_iff (h : Correct v) (he : Reads e v) (p q : Pol m α) :
    (equal p q).run e = true ↔ located v p = located v q := by
  rw [equal,zeros_iff h he,poly_append,poly_minus h,← sub_eq_add_neg,sub_eq_zero,
    located,located,(IsFractionRing.injective _ _).eq_iff]

end
end SymbolAtlas

/-
## Turning the four rules into finite Boolean tests

Rational-unit labels are total. A zero numerator or denominator selects
the unit 1. This lets each input template range over all coefficient tuples.
-/

namespace SymbolAtlas
variable {m : ℕ} {α β K : Type}

def valid (w : Pair m α) : Test (Label α) := .both (zeros w.1).no (zeros w.2).no
def unitPair : Pair m α := (pOne,pOne)
def branch (w : Pair m α) (f : Pair m α → Test (Label α)) :=
  Test.either (.both (valid w) (f w)) (.both (valid w).no (f unitPair))

def verify : Rule (Pair m α) → Test (Label α)
  | .same a b => branch a fun x => branch b fun y =>
      equal (times x.1 y.2) (times y.1 x.2)
  | .split a b c => branch a fun x => branch b fun y => branch c fun z =>
      equal (times (times x.1 y.1) z.2) (times z.1 (times x.2 y.2))
  | .stein a b => branch a fun x => branch b fun y =>
      equal (times x.1 y.2 ++ times y.1 x.2) (times x.2 y.2)
  | .kill => .yes

lemma send_valid (g : α → β) (w : Pair m α) :
    (valid w).map (Label.send g) = valid (renameFrac (Label.send g) w) := by
  simp only [valid,Test.map,send_zeros,renameFrac]

lemma send_branch (g : α → β) (w : Pair m α)
    (f : Pair m α → Test (Label α)) (f' : Pair m β → Test (Label β))
    (h : ∀ x, (f x).map (Label.send g) = f' (renameFrac (Label.send g) x)) :
    (branch w f).map (Label.send g) = branch (renameFrac (Label.send g) w) f' := by
  simp only [branch,Test.either,Test.map,send_valid,h]
  rfl

lemma send_verify (g : α → β) (r : Rule (Pair m α)) :
    (verify r).map (Label.send g) = verify (r.relabel (renameFrac (Label.send g))) := by
  cases r <;> simp only [Rule.relabel,verify,Test.map]
  · apply send_branch; intro x
    apply send_branch; intro y
    simp only [send_equal,send_times,renameFrac]
  · apply send_branch; intro x
    apply send_branch; intro y
    apply send_branch; intro z
    simp only [send_equal,send_times,renameFrac]
  · apply send_branch; intro x
    apply send_branch; intro y
    simp only [send_equal,send_append,send_times,renameFrac]

noncomputable section
variable [Field K] {v : Label α → K} {e : Table (Label α)}

def normPair (v : Label α → K) (w : Pair m α) : Pair m α := by
  classical
  exact if located v w.1 ≠ 0 ∧ located v w.2 ≠ 0 then w else unitPair

lemma locate_one (h : Correct v) : located v (pOne (m:=m)) = 1 := by
  rw [located,poly_one h,map_one]

lemma locate_add (v : Label α → K) (x y : Pol m α) :
    located v (x++y) = located v x + located v y := by
  rw [located,poly_append,map_add]
  rfl

lemma locate_mul (h : Correct v) (x y : Pol m α) :
    located v (times x y) = located v x * located v y := by
  rw [located,poly_times h,map_mul]
  rfl

lemma normalize_ok (h : Correct v) (w : Pair m α) :
    located v (normPair v w).2 ≠ 0 ∧
    (fraction v w).val = located v (normPair v w).1 / located v (normPair v w).2 := by
  unfold normPair fraction
  split
  next hv => exact ⟨hv.2,valueUnit_nonzero (div_ne_zero hv.1 hv.2)⟩
  next hv =>
    have he : located v w.1 / located v w.2 = 0 := by
      by_cases ha : located v w.1 = 0
      · rw [ha,zero_div]
      rw [not_ne_iff.mp (fun hn => hv ⟨ha,hn⟩),div_zero]
    rw [he,valueUnit,dif_pos rfl]
    simp only [unitPair,locate_one h,ne_eq,one_ne_zero,not_false_eq_true,Units.val_one,div_one,
      and_self]

lemma valid_iff (h : Correct v) (he : Reads e v) (w : Pair m α) :
    (valid w).run e = true ↔ located v w.1 ≠ 0 ∧ located v w.2 ≠ 0 := by
  simp only [valid,Test.run_both,Test.run_no,zeros_iff h he,ne_eq,located_zero]

lemma branch_iff (h : Correct v) (he : Reads e v) (w : Pair m α)
    (f : Pair m α → Test (Label α)) :
    (branch w f).run e = true ↔ (f (normPair v w)).run e = true := by
  simp only [branch,Test.run_either,Test.run_both,Test.run_no,valid_iff h he]
  unfold normPair
  split <;> tauto

theorem verify_iff (h : Correct v) (he : Reads e v) (r : Rule (Pair m α)) :
    (verify r).run e = true ↔ Allowed (fraction v) r := by
  cases r with
  | same a b =>
    rw [verify,branch_iff h he,branch_iff h he,equal_iff h he,locate_mul h,locate_mul h,
      Allowed,Units.ext_iff,(normalize_ok h a).2,(normalize_ok h b).2,
      div_eq_div_iff (normalize_ok h a).1 (normalize_ok h b).1]
  | split a b c =>
    simp only [verify,branch_iff h he,equal_iff h he,locate_mul h,Allowed,Units.ext_iff,Units.val_mul]
    rw [(normalize_ok h a).2,(normalize_ok h b).2,(normalize_ok h c).2,div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (normalize_ok h a).1 (normalize_ok h b).1) (normalize_ok h c).1]
  | stein a b =>
    simp only [verify,branch_iff h he,equal_iff h he,locate_add,locate_mul h,Allowed]
    rw [(normalize_ok h a).2,(normalize_ok h b).2,div_add_div _ _
      (normalize_ok h a).1 (normalize_ok h b).1,
      mul_comm (located v (normPair v a).2) (located v (normPair v b).1),
      div_eq_iff (mul_ne_zero (normalize_ok h a).1 (normalize_ok h b).1),one_mul]
  | kill => simp [verify,Allowed]

end
end SymbolAtlas

/-
## Candidate reductions of a template

Each candidate specifies the output and an entire sparse tally, using
the ground terms as coefficient labels. All that depends on the truth
table is the legality of the rules.
-/

namespace SymbolAtlas

abbrev Input (m n k : ℕ) := ArrayOf (Frac m ℕ) (k+1) n

structure Witness (m n k : ℕ) (α : Type) where
  q : Fin (k+1)
  out : ArrayOf (Pair m α) q.val n
  lines : List (Line (Pair m α))

variable {m n p k : ℕ} {α β K : Type}

def instantiate (a : Input m n k) : ArrayOf (Pair m α) (k+1) n :=
  relabel (renameFrac Label.gen) a

def Witness.legal (p : ℕ) [DecidableEq α] (a : Input m n k) (w : Witness m n k α) :
    Test (Label α) :=
  if tally p (instantiate a) w.out w.lines then Test.all w.lines (fun l => verify l.r)
  else .no .yes

def Witness.rename (g : α → β) (w : Witness m n k α) : Witness m n k β :=
  let f := renameFrac (m:=m) (Label.send g)
  ⟨w.q,relabel f w.out,w.lines.map (Line.relabel f)⟩

lemma legal_iff [DecidableEq α] (p : ℕ) (a : Input m n k) (w : Witness m n k α)
    (e : Table (Label α)) :
    (w.legal p a).run e = true ↔
      tally p (instantiate a) w.out w.lines = true ∧ ∀ l ∈ w.lines, (verify l.r).run e = true := by
  unfold Witness.legal
  split <;> simp_all

lemma send_input (g : α → β) (a : Input m n k) :
    relabel (renameFrac (Label.send g)) (instantiate a) = instantiate a := by
  funext i j
  simp only [instantiate,relabel,rename_frac_comp,Function.comp_def,Label.send]

lemma send_legal [DecidableEq α] [DecidableEq β] (g : α → β) (a : Input m n k)
    (w : Witness m n k α) (e : Table (Label β))
    (h : (w.legal p a).run (Test.pull (Label.send g) e) = true) :
    ((w.rename g).legal p a).run e = true := by
  rw [legal_iff] at h ⊢
  have ht := send_tally (renameFrac (Label.send g)) h.1
  rw [send_input] at ht
  refine ⟨ht,?_⟩
  intro l hl
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
  rw [Line.relabel,← send_verify,Test.run_map]
  exact h.2 _ hu

noncomputable section
variable [Field K]

def target (p : ℕ) (b : ℕ → K) (a : Input m n k) := symbols p (fraction b) a

lemma target_label (p : ℕ) (v : Label α → K) (a : Input m n k) :
    symbols p (fraction v) (instantiate a) = target p (v ∘ Label.gen) a := by
  simp only [target,symbols,instantiate,relabel,Function.comp_def,fraction_rename]

lemma legal_sound [DecidableEq α] {v : Label α → K} {e : Table (Label α)}
    (hv : Correct v) (he : Reads e v) (a : Input m n k) (w : Witness m n k α)
    (h : (w.legal p a).run e = true) :
    target p (v ∘ Label.gen) a = symbols p (fraction v) w.out := by
  obtain ⟨ht,h⟩ := (legal_iff _ _ _ _).mp h
  have hs : Span p (fraction v) (total (instantiate a) - total w.out) :=
    ⟨w.lines,fun l hl => (verify_iff hv he _).mp (h l hl),(tally_iff _ _ _ _).mp ht⟩
  have hz := hs.eval_zero
  let f := fraction (m:=m) v
  have hφ (x : Pair m α) : RingHom.id _ (MilnorK.of p (f x)) = evaluate p f (mark x) :=
    (eval_mark _ _ _).symm
  rw [← target_label]
  rwa [map_sub,← map_symbols (instantiate a) hφ,← map_symbols w.out hφ,
    RingHom.id_apply,RingHom.id_apply,sub_eq_zero] at hz

lemma legal_complete [DecidableEq α] {v : Label α → K} {e : Table (Label α)}
    (hv : Correct v) (he : Reads e v) (hs : Function.Surjective v)
    (a : Input m n k) (h : Short p n k (target p (v ∘ Label.gen) a)) :
    ∃ w : Witness m n k α, (w.legal p a).run e = true := by
  obtain ⟨q,hq,b,hb⟩ := h
  choose c hc using fun i j => fraction_surj hs (b i j)
  have hh : symbols p (fraction v) (instantiate a) = symbols p (fraction v) c := by
    rw [target_label,hb]
    simp only [symbols,Function.comp_def,hc]
  obtain ⟨ls,ht,hl⟩ := (equality_iff (fraction_surj hs) _ _).mp hh
  refine ⟨⟨⟨q,by omega⟩,c,ls⟩,(legal_iff _ _ _ _).mpr ⟨ht,?_⟩⟩
  exact fun l hh => (verify_iff hv he _).mpr (hl l hh)

end
end SymbolAtlas

/-
## The Boolean certificate

An entry is either a field test or a candidate reduction. It covers a
truth assignment when the test fails or when the candidate succeeds.
The verifier checks the disjunction on all masks of the atoms used.
-/

namespace SymbolAtlas
variable {α β : Type} {m n k p : ℕ}

abbrev Entry (m n k : ℕ) (α : Type) := Law α ⊕ Witness m n k α
abbrev Certificate (m n k : ℕ) := List (Entry m n k ℕ)

def test [DecidableEq α] (p : ℕ) (a : Input m n k) : Entry m n k α → Test (Label α)
  | .inl l => .no l.test
  | .inr w => w.legal p a

def used : Entry m n k α → List α
  | .inl l => l.used
  | .inr _ => []

def cutoff : Entry m n k α → ℕ
  | .inl l => l.bound
  | .inr _ => 0

def bound (s : Certificate m n k) := (s.map cutoff).sum

def renameEntry (g : α → β) : Entry m n k α → Entry m n k β
  | .inl l => .inl (l.rename g)
  | .inr w => .inr (w.rename g)

def active (p : ℕ) (a : Input m n k) (s : Certificate m n k) :=
  (s.flatMap fun x => (test p a x).probes).toFinset

def mask (t : Finset (Label ℕ × Label ℕ)) : Table (Label ℕ) :=
  fun x => decide (x ∈ t)

def check (p : ℕ) (a : Input m n k) (s : Certificate m n k) : Bool :=
  decide (∀ t ∈ (active p a s).powerset, (s.any fun x => (test p a x).run (mask t)) = true)

lemma check_iff (p : ℕ) (a : Input m n k) (s : Certificate m n k) :
    check p a s = true ↔ ∀ e : Table (Label ℕ), ∃ x ∈ s, (test p a x).run e = true := by
  simp only [check,decide_eq_true_eq,List.any_eq_true]
  constructor
  · intro h e
    let t := (active p a s).filter fun u => e u = true
    obtain ⟨x,hx,he⟩ := h t (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    refine ⟨x,hx,?_⟩
    refine Eq.trans (Test.run_congr _ (e':=mask t) ?_) he
    intro u hu
    have hm : u ∈ active p a s :=
      List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨x,hx,hu⟩)
    simp [mask,t,hm]
  exact fun h t _ => h (mask t)

lemma rename_test [DecidableEq α] [DecidableEq β] (g : α → β) (a : Input m n k)
    (x : Entry m n k α) (hg : Set.InjOn g {u | u ∈ used x}) (e : Table (Label β))
    (h : (test p a x).run (Test.pull (Label.send g) e) = true) :
    (test p a (renameEntry g x)).run e = true := by
  cases x with
  | inl l =>
    rw [renameEntry,test,Law.test_rename g l hg,Test.run_no,Test.run_map]
    exact (Test.run_no _ _).mp h
  | inr w => exact send_legal g a w e h

theorem finite_check [DecidableEq α] (p : ℕ) (a : Input m n k)
    (h : ∀ e : Table (Label α), ∃ x : Entry m n k α, (test p a x).run e = true) :
    ∃ s : Certificate m n k, check p a s = true := by
  let U := fun x : Entry m n k α => {e | (test p a x).run e = true}
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U (fun x => Test.open_true _)
    (fun e _ => Set.mem_iUnion.mpr (h e))
  let l := t.toList
  let g := fun i : α => (l.flatMap used).idxOf i
  refine ⟨l.map (renameEntry g),(check_iff _ _ _).mpr ?_⟩
  intro e
  have he := ht (Set.mem_univ (Test.pull (Label.send g) e))
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp he
  obtain ⟨hx,hxe⟩ := Set.mem_iUnion.mp hx
  have hxl : x ∈ l := Finset.mem_toList.mpr hx
  refine ⟨_,List.mem_map_of_mem hxl,rename_test g a x ?_ e hxe⟩
  intro i hi j _ hij
  exact (List.idxOf_inj (List.mem_flatMap.mpr ⟨x,hxl,hi⟩)).mp hij

end SymbolAtlas

/-
## Compactness and transfer

If the length bound holds over the complex rational function field,
each input template has a finite certificate. One and the same finite
list of candidates then suffices for all its coefficient values over
every algebraically closed field of characteristic zero or sufficiently
large positive characteristic.
-/

noncomputable section
namespace SymbolAtlas
open MilnorK
variable {m n p k : ℕ} {K : Type}

lemma certificate_of_bound (hp : 0 < p)
    (h : k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n) (a : Input m n k) :
    ∃ s : Certificate m n k, check p a s = true := by
  classical
  apply finite_check (α:=ℂ)
  intro e
  by_cases he : Model e
  · obtain ⟨v,hs,hv,hr⟩ := complex_model he
    have hh := (shorten_iff hp).mp h (fun i => fraction (v ∘ Label.gen) ∘ a i)
    obtain ⟨w,hw⟩ := legal_complete hv hr hs a hh
    exact ⟨.inr w,hw⟩
  obtain ⟨l,hl⟩ := not_forall.mp he
  exact ⟨.inl l,(Test.run_no _ _).mpr hl⟩

variable [Field K] [IsAlgClosed K]

theorem transfer {a : Input m n k} {s : Certificate m n k} (hc : check p a s = true)
    (hK : Enough K (bound s)) (b : ℕ → K) (i : ℕ ↪ K) :
    ∃ w : Witness m n k ℕ, Sum.inr w ∈ s ∧
      (w.legal p a).run (truth (interpret b i)) = true ∧
      target p b a = symbols p (fraction (interpret b i)) w.out := by
  obtain ⟨x,hx,he⟩ := (check_iff _ _ _).mp hc (truth (interpret b i))
  cases x with
  | inl l =>
    have hb : l.bound ≤ bound s := List.le_sum_of_mem (List.mem_map.mpr ⟨_,hx,rfl⟩)
    exact ((Test.run_no _ _).mp he (law_true b i l i.injective.injOn hb hK)).elim
  | inr w =>
    exact ⟨w,hx,he,legal_sound (correct_interpret b i) (reads_truth _) a w he⟩

lemma short_of_check {a : Input m n k} {s : Certificate m n k} (hc : check p a s = true)
    (hK : Enough K (bound s)) (b : ℕ → K) : Short p n k (target p b a) := by
  let i := Infinite.natEmbedding K
  obtain ⟨w,_,_,hw⟩ := transfer hc hK b i
  exact ⟨w.q,Nat.le_of_lt_succ w.q.isLt,fun j => fraction (interpret b i) ∘ w.out j,hw⟩

end SymbolAtlas
end

/-
## One rectangular input per degree bound

Give every coefficient of every numerator and denominator a separate
numeric generator. An exponent tuple in m variables ranges independently
from 0 to d in each coordinate.
-/

namespace SymbolAtlas
variable {m n k d p : ℕ} {K : Type}

def grid (d : ℕ) : (m : ℕ) → List (Ex m)
  | 0 => [Fin.elim0]
  | m+1 => (List.range (d+1)).flatMap fun i =>
      (grid d m).map fun v => Fin.cons (α:=fun _ => ℕ) i v

lemma grid_mem (u : Ex m) (h : ∀ j, u j ≤ d) : u ∈ grid d m := by
  induction m with
  | zero =>
    have he : u = Fin.elim0 := Subsingleton.elim _ _
    simp [grid,he]
  | succ m ih =>
    rw [grid]
    exact List.mem_flatMap.mpr ⟨u 0,List.mem_range.mpr (Nat.lt_succ_of_le (h 0)),
      List.mem_map.mpr ⟨Fin.tail u,ih _ (fun j => h j.succ),Fin.cons_self_tail u⟩⟩

abbrev Slot (m n k : ℕ) := Fin (k+1) × Fin n × Bool × Ex m

def key (x : Slot m n k) : ℕ := Encodable.encode x

lemma key_inj : Function.Injective (key (m:=m) (n:=n) (k:=k)) := Encodable.encode_injective

def block (m d : ℕ) (i : Fin (k+1)) (j : Fin n) (b : Bool) : Poly m ℕ :=
  (grid d m).dedup.map fun u => (u,key (i,j,b,u))

def standard (m n k d : ℕ) : Input m n k := fun i j =>
  (block m d i j false,block m d i j true)

noncomputable section
open MvPolynomial
variable [Field K]

abbrev Data (m n k : ℕ) (K : Type) [Field K] :=
  Fin (k+1) → Fin n → Bool → MvPolynomial (Fin m) K

def Fits (d : ℕ) (P : Data m n k K) : Prop :=
  ∀ i j b r, degreeOf r (P i j b) ≤ d

def coefficients (P : Data m n k K) : ℕ → K :=
  Function.extend key (fun z : Slot m n k =>
    coeff (expo z.2.2.2) (P z.1 z.2.1 z.2.2.1)) (fun _ => 0)

lemma coefficients_key (P : Data m n k K) (i : Fin (k+1)) (j : Fin n)
    (b : Bool) (u : Ex m) :
    coefficients P (key (i,j,b,u)) = coeff (expo u) (P i j b) :=
  key_inj.extend_apply _ _ _

lemma block_poly {P : Data m n k K} (h : Fits d P) (i : Fin (k+1)) (j : Fin n) (b : Bool) :
    poly (coefficients P) (block m d i j b) = P i j b := by
  simp only [block,poly,List.map_map,Function.comp_def,coefficients_key]
  rw [← List.sum_toFinset _ (List.nodup_dedup _)]
  apply MvPolynomial.ext
  intro r
  obtain ⟨u,rfl⟩ := expo_surj r
  rw [coeff_sum]
  simp only [coeff_monomial,expo_inj.eq_iff,Finset.sum_ite_eq',List.mem_toFinset,List.mem_dedup]
  by_cases hu : u ∈ grid d m
  · rw [if_pos hu]
  rw [if_neg hu]
  by_contra hn
  have hm := mem_support_iff.mpr (Ne.symm hn)
  apply hu
  apply grid_mem
  intro t
  simpa [expo] using (le_degreeOf_of_mem_support t hm).trans (h i j b t)

def terms (P : Data m n k K) : ArrayOf (MvRatFunc (Fin m) K)ˣ (k+1) n :=
  fun i j => valueUnit (algebraMap (MvPolynomial (Fin m) K) _ (P i j false) /
    algebraMap (MvPolynomial (Fin m) K) _ (P i j true))

lemma block_terms {P : Data m n k K} (h : Fits d P) :
    relabel (fraction (coefficients P)) (standard m n k d) = terms P := by
  funext i j
  simp only [relabel,standard,fraction,located,block_poly h,terms]

lemma block_target {P : Data m n k K} (h : Fits d P) :
    target p (coefficients P) (standard m n k d) =
      ∑ i, MilnorK.symbol p (terms P i) := by
  rw [← block_terms h]
  rfl

lemma fits_some (P : Data m n k K) : ∃ d, Fits d P := by
  obtain ⟨d,hd⟩ := Finite.bddAbove_range
    (fun z : Fin (k+1) × Fin n × Bool × Fin m => degreeOf z.2.2.2 (P z.1 z.2.1 z.2.2.1))
  exact ⟨d,fun i j b r => hd ⟨(i,j,b,r),rfl⟩⟩

lemma terms_surj : Function.Surjective (terms (m:=m) (n:=n) (k:=k) (K:=K)) := by
  intro x
  choose a b _ he using fun i j =>
    IsFractionRing.div_surjective (MvPolynomial (Fin m) K) (x i j).val
  refine ⟨fun i j t => if t then b i j else a i j,?_⟩
  funext i j
  simp only [terms,Bool.false_eq_true,if_false,if_true,he]
  exact Units.ext (valueUnit_nonzero (x i j).ne_zero)

end
end SymbolAtlas

/-
## Paying for root extractions

A root term with r entries in the coefficient list costs at most a factor
r in extension degree, with zero coefficients allowed throughout the list.
Binary operations can be done in the compositum. The resulting degree
budget is a natural number computed directly from the syntax.
-/

namespace SymbolAtlas
variable {A K : Type}

def arity : Label ℕ → ℕ
  | .cons _ b => arity b + 1
  | _ => 0

def weight : Label ℕ → ℕ
  | .plus a b | .times a b | .cons a b => weight a * weight b
  | .inv a | .neg a => weight a
  | .root a => weight a * max 1 (arity a)
  | _ => 1

noncomputable section
open Polynomial IntermediateField Module
variable [Field A] [Field K] [Algebra A K] [IsAlgClosed K]

omit [IsAlgClosed K] in
lemma aeval_monics {n : ℕ} (c : Fin n → A) (x : K) :
    aeval x ((monics A n).symm c).val = x^n + ∑ i, algebraMap A K (c i) * x^i.val := by
  simp [monics,monicEquivDegreeLT,degreeLTEquiv,aeval_def,eval₂_finsetSum]

def Budget (A : Type) [Field A] {K : Type} [Field K] [Algebra A K]
    (N : ℕ) (l : List K) : Prop :=
  ∃ E : IntermediateField A K, FiniteDimensional A E ∧ finrank A E ≤ N ∧ ∀ x ∈ l, x ∈ E

lemma rank_tower (A B L : Type) [Field A] [Field B] [Field L] [Algebra A B]
    [Algebra B L] [Algebra A L] [IsScalarTower A B L] :
    finrank A B * finrank B L = finrank A L := finrank_mul_finrank A B L

lemma root_budget {N : ℕ} {l : List K} (h : Budget A N l) :
    Budget A (N * max 1 l.length) [rootValue (List.equivSigmaTuple l)] := by
  obtain ⟨E,hE,hN,hl⟩ := h
  by_cases hn : 0 < l.length
  · let c : Fin l.length → E := fun j => ⟨l.get j,hl _ (List.get_mem _ _)⟩
    let f := (monics E l.length).symm c
    let r := rootValue (List.equivSigmaTuple l)
    have hr : aeval r f.val = 0 := by
      have hu := rootValue_ok l.get hn
      rw [eval_monics,List.ofFn_get] at hu
      rw [aeval_monics]
      exact hu
    have hi : IsIntegral E r := ⟨f.val,f.property.1,hr⟩
    have hd : finrank E E⟮r⟯ ≤ l.length := by
      rw [IntermediateField.adjoin.finrank hi,← f.property.2]
      exact natDegree_le_of_dvd (minpoly.dvd E r hr) f.property.1.ne_zero
    let _ := IntermediateField.adjoin.finiteDimensional hi
    refine ⟨E⟮r⟯.restrictScalars A,FiniteDimensional.trans A E E⟮r⟯,?_,?_⟩
    · change finrank A E⟮r⟯ ≤ _
      rw [← rank_tower A E E⟮r⟯]
      exact Nat.mul_le_mul hN (hd.trans (le_max_right _ _))
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact mem_adjoin_simple_self E r
  have hz : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
  subst l
  refine ⟨E,hE,by simpa,?_⟩
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact E.zero_mem

lemma unpack_length (b i : ℕ → K) (t : Label ℕ) :
    (unpack b i t).2.length = arity t := by
  induction t <;> simp_all [unpack,arity]

lemma unpack_budget (b i : ℕ → K) (hb : ∀ j, b j ∈ (⊥ : IntermediateField A K))
    (hi : ∀ j, i j ∈ (⊥ : IntermediateField A K)) (t : Label ℕ) :
    Budget A (weight t) ((unpack b i t).1 :: (unpack b i t).2) := by
  induction t with
  | gen j | probe j | zero | one | nil =>
    refine ⟨⊥,inferInstance,by simp [weight,IntermediateField.finrank_bot],?_⟩
    simp [unpack,hb,hi]
  | neg x h | inv x h =>
    obtain ⟨E,hE,hN,h⟩ := h
    refine ⟨E,hE,hN,?_⟩
    simp only [unpack,List.mem_singleton,forall_eq]
    first | exact E.neg_mem (h _ List.mem_cons_self) | exact E.inv_mem (h _ List.mem_cons_self)
  | plus x y ha hb | times x y ha hb | cons x y ha hb =>
    obtain ⟨E,hE,hM,hx⟩ := ha
    obtain ⟨F,hF,hN,hy⟩ := hb
    refine ⟨E ⊔ F,finiteDimensional_sup _ _,
      (finrank_sup_le E F).trans (Nat.mul_le_mul hM hN),?_⟩
    have hx' : (unpack b i x).1 ∈ E ⊔ F := (show E ≤ E ⊔ F from le_sup_left) (hx _ List.mem_cons_self)
    have hy' : (unpack b i y).1 ∈ E ⊔ F := (show F ≤ E ⊔ F from le_sup_right) (hy _ List.mem_cons_self)
    simp only [unpack,List.mem_singleton,forall_eq]
    first
    | exact (E ⊔ F).add_mem hx' hy'
    | exact (E ⊔ F).mul_mem hx' hy'
    | rintro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact (E ⊔ F).zero_mem
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hx'
      exact (show F ≤ E ⊔ F from le_sup_right) (hy _ (List.mem_cons_of_mem _ hz))
  | root x h =>
    obtain ⟨E,hE,hN,h⟩ := h
    simp only [unpack,weight,← unpack_length b i]
    exact root_budget ⟨E,hE,hN,fun z hz => h _ (List.mem_cons_of_mem _ hz)⟩

end
end SymbolAtlas

/-
## Bringing a reduction down to a finite extension

The field for the reduction only needs the roots used in actual comparisons.
Choose an extension containing those roots. Evaluation there need only agree
with the ambient field on the finite collection of relevant tests. This
avoids any injectivity assumption on maps of Milnor K-groups.
-/

namespace SymbolAtlas
variable {A K : Type} {m n k p : ℕ}

def demands : Label ℕ → List (Label ℕ)
  | .plus a b | .times a b => demands a ++ demands b
  | .inv a | .neg a => demands a
  | .root a => [.root a]
  | _ => []

def requests (p : ℕ) (a : Input m n k) (s : Certificate m n k) : List (Label ℕ) :=
  (s.flatMap fun x => (test p a x).probes).flatMap fun z => demands z.1 ++ demands z.2

def price (p : ℕ) (a : Input m n k) (s : Certificate m n k) :=
  ((requests p a s).map weight).prod

def limit (s : Certificate m n k) := bound s + (s.flatMap used).sum

noncomputable section
open IntermediateField Module
variable [Field A] [Field K] [Algebra A K] [IsAlgClosed K]

def ambient (K : Type) [Field K] [Algebra A K] [IsAlgClosed K] (b : ℕ → A) : Label ℕ → K :=
  interpret (algebraMap A K ∘ b) Nat.cast

lemma list_budget (K : Type) [Field K] [Algebra A K] [IsAlgClosed K] (b : ℕ → A)
    (l : List (Label ℕ)) :
    Budget A ((l.map weight).prod) (l.map (ambient K b)) := by
  induction l with
  | nil =>
    exact ⟨⊥,inferInstance,by simp [IntermediateField.finrank_bot],by simp⟩
  | cons a l h =>
    obtain ⟨E,hE,hM,hx⟩ := unpack_budget (algebraMap A K ∘ b) Nat.cast
      (fun j => (⊥ : IntermediateField A K).algebraMap_mem (b j))
      (fun j => (⊥ : IntermediateField A K).natCast_mem j) a
    obtain ⟨F,hF,hN,hy⟩ := h
    rw [List.map_cons,List.map_cons,List.prod_cons]
    refine ⟨E ⊔ F,finiteDimensional_sup _ _,
      (finrank_sup_le E F).trans (Nat.mul_le_mul hM hN),?_⟩
    intro x hx'
    rcases List.mem_cons.mp hx' with rfl|h
    · exact (show E ≤ E ⊔ F from le_sup_left) (hx _ List.mem_cons_self)
    exact (show F ≤ E ⊔ F from le_sup_right) (hy _ h)

open scoped Classical in
def inside (E : IntermediateField A K) (b : ℕ → A) : Label ℕ → E
  | .gen j => algebraMap A E (b j)
  | .probe j => j
  | .zero | .nil | .cons _ _ => 0
  | .one => 1
  | .plus x y => inside E b x + inside E b y
  | .neg x => -(inside E b x)
  | .times x y => inside E b x * inside E b y
  | .inv x => (inside E b x)⁻¹
  | .root x => if h : ambient K b (.root x) ∈ E then ⟨_,h⟩ else 0

lemma inside_correct (E : IntermediateField A K) (b : ℕ → A) : Correct (inside E b) :=
  ⟨rfl,rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

lemma inside_eq (E : IntermediateField A K) (b : ℕ → A) (t : Label ℕ)
    (h : ∀ u ∈ demands t, ambient K b u ∈ E) :
    (inside E b t : K) = ambient K b t := by
  let v := ambient K b
  have hv : Correct v := correct_interpret _ _
  induction t with
  | gen j | zero | nil | one | cons _ _ => rfl
  | probe j =>
    change ((j : E) : K) = (j:K)
    simp
  | plus a c ha hc =>
    change (inside E b a : K) + (inside E b c : K) = v (.plus a c)
    rw [hv.plus, ha (fun _ hu => h _ (List.mem_append_left _ hu)),
      hc (fun _ hu => h _ (List.mem_append_right _ hu))]
  | times a c ha hc =>
    change (inside E b a : K) * (inside E b c : K) = v (.times a c)
    rw [hv.times, ha (fun _ hu => h _ (List.mem_append_left _ hu)),
      hc (fun _ hu => h _ (List.mem_append_right _ hu))]
  | neg a ha =>
    change -(inside E b a : K) = v (.neg a)
    rw [hv.neg,ha h]
  | inv a ha =>
    change (inside E b a : K)⁻¹ = v (.inv a)
    rw [hv.inv,ha h]
  | root a =>
    rw [inside,dif_pos (h (.root a) (by simp [demands]))]

lemma same_checks (p : ℕ) (a : Input m n k) (s : Certificate m n k)
    (E : IntermediateField A K) (b : ℕ → A)
    (h : ∀ y ∈ (requests p a s).map (ambient K b), y ∈ E) (x : Entry m n k ℕ) (hx : x ∈ s) :
    (test p a x).run (truth (inside E b)) = (test p a x).run (truth (ambient K b)) := by
  apply Test.run_congr
  rintro ⟨u,v⟩ hu
  have hd : ∀ y ∈ demands u ++ demands v, ambient K b y ∈ E :=
    fun y hy => h _ (List.mem_map_of_mem (List.mem_flatMap.mpr
      ⟨(u,v),List.mem_flatMap.mpr ⟨x,hx,hu⟩,hy⟩))
  rw [Bool.eq_iff_iff,reads_truth,reads_truth,← Subtype.coe_inj]
  rw [inside_eq E b u (fun _ hh => hd _ (List.mem_append_left _ hh)),
    inside_eq E b v (fun _ hh => hd _ (List.mem_append_right _ hh))]

end
end SymbolAtlas

/-
## Uniformly bounded extension degree over arbitrary fields

One certificate applies to all the coefficient tuples over all the fields
in characteristic zero and all characteristics above its computable limit.
Over an arbitrary coefficient field, shortening holds after an extension
whose degree is bounded by the price of this certificate.
-/

noncomputable section
namespace SymbolAtlas
open IntermediateField Module
variable {m n k d p N : ℕ} {A K : Type} [Field A] [Field K]

lemma enough_map [Algebra A K] (h : Enough A N) : Enough K N := by
  intro t ht hN hz
  apply h t ht hN
  apply (algebraMap A K).injective
  rw [map_natCast,map_zero,hz]

lemma enough_inj (h : Enough K N) {x y : ℕ} (hx : x ≤ N) (hy : y ≤ N)
    (he : (x:K) = y) : x = y := by
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · exact (h (y-x) (by omega) (by omega) (by rw [Nat.cast_sub hxy.le,he,sub_self])).elim
  · exact hxy
  exact (h (x-y) (by omega) (by omega) (by rw [Nat.cast_sub hxy.le,he,sub_self])).elim

lemma field_tests [IsAlgClosed K] [Algebra A K] {s : Certificate m n k}
    (h : Enough A (limit s)) (b : ℕ → A) (l : Law ℕ) (hl : Sum.inl l ∈ s) :
    l.test.run (truth (ambient K b)) = true := by
  have hb : l.bound ≤ bound s := List.le_sum_of_mem (List.mem_map.mpr ⟨_,hl,rfl⟩)
  have hu : ∀ x ∈ l.used, x ≤ limit s := fun x hx =>
    (List.le_sum_of_mem (List.mem_flatMap.mpr ⟨.inl l,hl,hx⟩ :
      x ∈ s.flatMap used)).trans (Nat.le_add_left _ _)
  exact law_true _ _ l (fun x hx y hy => enough_inj (enough_map h) (hu x hx) (hu y hy))
    (hb.trans (Nat.le_add_right _ _)) (enough_map h)

theorem descent (K : Type) [Field K] [IsAlgClosed K] [Algebra A K]
    {a : Input m n k} {s : Certificate m n k} (hc : check p a s = true)
    (h : Enough A (limit s)) (b : ℕ → A) :
    ∃ E : IntermediateField A K, FiniteDimensional A E ∧ finrank A E ≤ price p a s ∧
      Short p n k (target p (algebraMap A E ∘ b) a) := by
  obtain ⟨E,hE,hN,he⟩ := list_budget K b (requests p a s)
  obtain ⟨x,hx,ht⟩ := (check_iff _ _ _).mp hc (truth (ambient K b))
  refine ⟨E,hE,hN,?_⟩
  cases x with
  | inl l => exact ((Test.run_no _ _).mp ht (field_tests h b l hx)).elim
  | inr w =>
    rw [← same_checks _ _ _ _ _ he _ hx] at ht
    exact ⟨w.q,Nat.le_of_lt_succ w.q.isLt,fun j => fraction (inside E b) ∘ w.out j,
      legal_sound (inside_correct E b) (reads_truth _) a w ht⟩

open MvPolynomial

def expandTo (K : Type) [Field K] [Algebra A K] (P : Data m n k A) : Data m n k K :=
  fun i j b => map (algebraMap A K) (P i j b)

lemma fits_over [Algebra A K] {P : Data m n k A} (h : Fits d P) : Fits d (expandTo K P) := by
  intro i j b r
  apply degreeOf_le_iff.mpr
  intro u hu
  exact degreeOf_le_iff.mp (h i j b r) u (mem_support_iff.mpr (fun hz =>
    mem_support_iff.mp hu (by rw [expandTo,coeff_map,hz,map_zero])))

lemma coefficients_over [Algebra A K] (P : Data m n k A) :
    coefficients (expandTo K P) = algebraMap A K ∘ coefficients P := by
  funext j
  simp only [coefficients,expandTo,Function.comp_apply,Function.extend,coeff_map]
  split <;> simp

theorem over_fields {s : Certificate m n k} (hc : check p (standard m n k d) s = true)
    (h : Enough A (limit s)) {P : Data m n k A} (hP : Fits d P) :
    ∃ E : IntermediateField A (AlgebraicClosure A), FiniteDimensional A E ∧
      finrank A E ≤ price p (standard m n k d) s ∧
      Short p n k (∑ i, MilnorK.symbol p (terms (expandTo E P) i)) := by
  obtain ⟨E,hE,hN,ht⟩ := descent (AlgebraicClosure A) hc h (coefficients P)
  refine ⟨E,hE,hN,?_⟩
  rwa [← coefficients_over,block_target (fits_over hP)] at ht

end SymbolAtlas
end

/-
## Natural-number codes

The comparisons only use finite words and finite arrays of natural numbers.
Here we also give a single-natural-number interface, so the two unbounded
quantifiers in the test for a failed threshold both range over ℕ.
-/

namespace SymbolAtlas
open Encodable

deriving instance Encodable for Label
deriving instance Encodable for Rule

local instance {L : Type} [Encodable L] : Encodable (FreeMonoid L) :=
  .ofEquiv (List L) FreeMonoid.toList

deriving instance Encodable for Line

abbrev Radical := Σ n : ℕ, Fin (n+1) → Label ℕ

def stamp : Law ℕ → ℕ × ℕ
  | .refl x => (0,encode x)
  | .symm x y => (1,encode (x,y))
  | .trans x y z => (2,encode (x,y,z))
  | .add w x y z => (3,encode (w,x,y,z))
  | .mul w x y z => (4,encode (w,x,y,z))
  | .neg x y => (5,encode (x,y))
  | .inv x y => (6,encode (x,y))
  | .assoc x y z => (7,encode (x,y,z))
  | .zero_add x => (8,encode x)
  | .cancel x => (9,encode x)
  | .massoc x y z => (10,encode (x,y,z))
  | .comm x y => (11,encode (x,y))
  | .unit x => (12,encode x)
  | .inverse x => (13,encode x)
  | .distrib x y z => (14,encode (x,y,z))
  | .char n => (15,n)
  | .radical n c => (16,encode (⟨n,c⟩ : Radical))
  | .separate i j => (17,encode (i,j))
  | .izero => (18,0)

def readStamp : ℕ × ℕ → Option (Law ℕ)
  | (0,t) => (decode t).map Law.refl
  | (1,t) => (decode t).map fun (x,y) => .symm x y
  | (2,t) => (decode t).map fun (x,y,z) => .trans x y z
  | (3,t) => (decode t).map fun (w,x,y,z) => .add w x y z
  | (4,t) => (decode t).map fun (w,x,y,z) => .mul w x y z
  | (5,t) => (decode t).map fun (x,y) => .neg x y
  | (6,t) => (decode t).map fun (x,y) => .inv x y
  | (7,t) => (decode t).map fun (x,y,z) => .assoc x y z
  | (8,t) => (decode t).map Law.zero_add
  | (9,t) => (decode t).map Law.cancel
  | (10,t) => (decode t).map fun (x,y,z) => .massoc x y z
  | (11,t) => (decode t).map fun (x,y) => .comm x y
  | (12,t) => (decode t).map Law.unit
  | (13,t) => (decode t).map Law.inverse
  | (14,t) => (decode t).map fun (x,y,z) => .distrib x y z
  | (15,t) => some (.char t)
  | (16,t) => (decode (α:=Radical) t).map fun u => .radical u.1 u.2
  | (17,t) => (decode t).map fun (i,j) => .separate i j
  | _ => some .izero

local instance : Encodable (Law ℕ) :=
  .ofLeftInjection stamp readStamp (by intro x; cases x <;> simp [stamp,readStamp,encodek])

variable {m n k p d : ℕ}

abbrev Box (m n k : ℕ) :=
  Σ q : Fin (k+1), ArrayOf (Pair m ℕ) q.val n × List (Line (Pair m ℕ))

local instance : Encodable (Witness m n k ℕ) :=
  .ofLeftInverse (fun w => (⟨w.q,w.out,w.lines⟩ : Box m n k))
    (fun u => ⟨u.1,u.2.1,u.2.2⟩) (fun _ => rfl)

def readCode (t : ℕ) : Certificate m n k := (decode t).getD []

def trial (m n p k d t : ℕ) : Bool :=
  check p (standard m n k d) (readCode t)

lemma trial_iff :
    (∃ t, trial m n p k d t = true) ↔
      ∃ s, check p (standard m n k d) s = true := by
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨_,ht⟩
  rintro ⟨s,hs⟩
  exact ⟨encode s,by simpa [trial,readCode,encodek]⟩

end SymbolAtlas

/-
## The arithmetic value and the uniformity theorems
-/

namespace SymbolAtlas
open MilnorK
variable {m n p d k : ℕ}

def Failed (m n p k : ℕ) := ∃ d, ∀ t, trial m n p k d t = false

noncomputable def spectrum (m n p : ℕ) := ENat.card {k : ℕ // Failed m n p k}

theorem uniform (hp : 0 < p) (h : k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n)
    (d : ℕ) :
    ∃ s : Certificate m n k, check p (standard m n k d) s = true ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K], Enough K (bound s) →
      ∀ P : Data m n k K, Fits d P → ∀ i : ℕ ↪ K, ∃ w : Witness m n k ℕ,
        Sum.inr w ∈ s ∧
        (w.legal p (standard m n k d)).run (truth (interpret (coefficients P) i)) = true ∧
        ∑ j, symbol p (terms P j) = symbols p (fraction (interpret (coefficients P) i)) w.out := by
  obtain ⟨s,hc⟩ := certificate_of_bound hp h (standard m n k d)
  refine ⟨s,hc,?_⟩
  intro K _ _ hK P hP i
  rw [← block_target hP]
  exact transfer hc hK _ _

theorem large_characteristic (hp : 0 < p)
    (h : k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n) (d : ℕ) :
    ∃ N : ℕ, ∀ (q : ℕ), N < q → ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K q],
      ∀ P : Data m n k K, Fits d P → Short p n k (∑ j, symbol p (terms P j)) := by
  obtain ⟨s,hc⟩ := certificate_of_bound hp h (standard m n k d)
  refine ⟨bound s,?_⟩
  intro q hq K _ _ _ P hP
  rw [← block_target hP]
  exact short_of_check hc (enough_large q _ hq) _

theorem extension_degree (hp : 0 < p)
    (h : k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n) (d : ℕ) :
    ∃ N B : ℕ, ∀ (K : Type) [Field K], Enough K N → ∀ P : Data m n k K, Fits d P →
      ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
        Module.finrank K E ≤ B ∧
        Short p n k (∑ i, symbol p (terms (expandTo E P) i)) := by
  obtain ⟨s,hc⟩ := certificate_of_bound hp h (standard m n k d)
  exact ⟨limit s,price p (standard m n k d) s,fun _ _ he _ hP => over_fields hc he hP⟩

theorem promote (hp : 0 < p) (h : ∀ d, ∃ t, trial m n p k d t = true)
    (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    k ∈ symbolLengthBounds (MvRatFunc (Fin m) K) p n := by
  apply (shorten_iff hp).mpr
  intro a
  obtain ⟨P,rfl⟩ := terms_surj a
  obtain ⟨d,hd⟩ := fits_some P
  obtain ⟨s,hc⟩ := trial_iff.mp (h d)
  rw [← block_target hd]
  exact short_of_check hc (enough_zero _) _

theorem pass_iff (hp : 0 < p) :
    (∀ d, ∃ t, trial m n p k d t = true) ↔
      k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n :=
  ⟨fun h => promote hp h ℂ,
   fun h d => trial_iff.mpr (certificate_of_bound hp h (standard m n k d))⟩

theorem failed_iff (hp : 0 < p) :
    Failed m n p k ↔ k ∉ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n := by
  rw [← pass_iff hp]
  simp [Failed]

theorem threshold (hp : 0 < p) :
    k ∈ symbolLengthBounds (MvRatFunc (Fin m) ℂ) p n ↔ spectrum m n p ≤ k := by
  constructor
  · intro hk
    have lt (x : {j : ℕ // Failed m n p j}) : x.val < k :=
      lt_of_not_ge fun h => (failed_iff hp).mp x.property
        (mem_symbolLengthBounds_of_le _ p hk h)
    let f : {j : ℕ // Failed m n p j} → Fin k := fun x => ⟨x.val,lt x⟩
    have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Fin.val h)
    simpa [spectrum,ENat.card_eq_coe_fintype_card] using ENat.card_le_card_of_injective hf
  intro h
  by_contra hn
  have bad (i : Fin (k+1)) : Failed m n p i.val :=
    (failed_iff hp).mpr fun hi => hn
      (mem_symbolLengthBounds_of_le _ p hi (Nat.le_of_lt_succ i.isLt))
  let f : Fin (k+1) → {j : ℕ // Failed m n p j} := fun i => ⟨i.val,bad i⟩
  have hf : Function.Injective f := fun _ _ he => Fin.ext (congrArg Subtype.val he)
  have hh : ((k+1 : ℕ):ℕ∞) ≤ k := by
    simpa [ENat.card_eq_coe_fintype_card] using (ENat.card_le_card_of_injective hf).trans h
  exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k)).not_ge hh

theorem spectrum_zero (m : ℕ) (hp : 0 < p) : spectrum m 0 p = ↑(p-1) := by
  have h := isLeast_symbolLengthBounds_zero (MvRatFunc (Fin m) ℂ) p hp
  have hf (j : ℕ) : Failed m 0 p j ↔ j < p-1 := by
    rw [failed_iff hp,lt_iff_not_ge]
    exact not_congr ⟨fun hj => h.2 hj,mem_symbolLengthBounds_of_le _ p h.1⟩
  let e : {j : ℕ // Failed m 0 p j} ≃ Fin (p-1) :=
    ⟨fun x => ⟨x.val,(hf _).mp x.property⟩,fun i => ⟨i.val,(hf _).mpr i.isLt⟩,
     fun _ => rfl,fun _ => rfl⟩
  simpa [spectrum,ENat.card_eq_coe_fintype_card] using ENat.card_congr e

theorem spectrum_one (m : ℕ) (hp : 0 < p) : spectrum m 1 p ≤ 1 := by
  simpa using (threshold hp).mp (one_mem_symbolLengthBounds_one (MvRatFunc (Fin m) ℂ) p)

end SymbolAtlas

noncomputable def OMA.answer : ℕ → ℕ → ℕ → ℕ∞ := SymbolAtlas.spectrum

theorem OMA.solution : SymbolLengthMilnorKTheory.symbol_length_problem.answer = OMA.answer →
    type_of% @SymbolLengthMilnorKTheory.symbol_length_problem := by
  intro h
  rw [h]
  intro m n p hp k
  exact SymbolAtlas.threshold hp.pos
