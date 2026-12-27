import OMAStatements.S_arxiv_2610_26409

/-!
# A Michaux–Villemaire theorem for the powers of an integer

Chris Schulz, Sublinear Michaux–Villemaire over (ℕ, +, k^ℕ),
https://arxiv.org/abs/2610.26409, Conjecture 1.2.

We derive a uniform bound on persistent least periods from a linear
growth bound and an obstruction to variable divisibility. This gives
local periods outside a set with sparse projections. We transfer the
mixed difference supported there, then recover the original predicate
by induction on dimension. The use of local periods is inspired by
Muchnik and by Michaux and Villemaire in the Presburger setting.
-/

namespace OMA.S_arxiv_2610_26409

open FirstOrder FirstOrder.Language

noncomputable section
universe u

/-- A language interpreted on the natural numbers. -/
structure Model where
  lang : FirstOrder.Language.{0,0}
  str : lang.Structure ℕ

instance modelInst (M : Model) : M.lang.Structure ℕ := M.str

/-- Definability of a family on finite tuples. -/
class Domain (X : Type) where
  plot : (M : Model) → {I : Type} → [Finite I] → ((I → ℕ) → X) → Prop
  pull : ∀ (M : Model) {I J : Type} [Finite I] [Finite J] (i : I → J)
      {x : (I → ℕ) → X}, plot M x → plot M (fun v => x (v ∘ i))

open Domain

instance : Domain ℕ where
  plot M _ _ x := (∅ : Set ℕ).DefinableFun M.lang x
  pull M _ _ _ _ i _ h := Set.DefinableFun.comp
    (g := fun v => v ∘ i) (fun j => Set.DefinableFun.proj M.lang (i := i j)) h

instance : Domain Prop where
  plot M _ _ p := (∅ : Set ℕ).Definable M.lang {v | p v}
  pull _ _ _ _ _ i _ h := Set.Definable.preimage_comp i h

instance {X Y : Type} [Domain X] [Domain Y] : Domain (X × Y) where
  plot M _ _ x := plot M (fun v => (x v).1) ∧ plot M (fun v => (x v).2)
  pull M _ _ _ _ i _ h := ⟨pull M i h.1, pull M i h.2⟩

instance {X I : Type} [Domain X] : Domain (I → X) where
  plot M _ _ x := ∀ i, plot M (fun v => x v i)
  pull M _ _ _ _ i _ h := fun j => pull M i (h j)

def D (M : Model) {X Y : Type} [Domain X] [Domain Y] (f : X → Y) : Prop :=
  ∀ ⦃I : Type⦄ [Finite I] (x : (I → ℕ) → X), plot M x → plot M (fun v => f (x v))

namespace D

variable {M : Model} {X Y Z : Type} [Domain X] [Domain Y] [Domain Z]

theorem comp {f : X → Y} {g : Y → Z} (hg : D M g) (hf : D M f) :
    D M (fun x => g (f x)) := fun _ _ a ha => hg _ (hf a ha)

theorem var : D M (fun x : X => x) := fun _ _ _ h => h

theorem pair {f : X → Y} {g : X → Z} (hf : D M f) (hg : D M g) :
    D M (fun x => (f x, g x)) := fun _ _ a ha => ⟨hf a ha,hg a ha⟩

theorem fst {f : X → Y × Z} (hf : D M f) :
    D M (fun x => (f x).1) := fun _ _ a ha => (hf a ha).1

theorem snd {f : X → Y × Z} (hf : D M f) :
    D M (fun x => (f x).2) := fun _ _ a ha => (hf a ha).2

theorem coord {I : Type} {f : X → I → Y} (i : I) (hf : D M f) :
    D M (fun x => f x i) := fun _ _ a ha => hf a ha i

theorem vec {I : Type} {f : X → I → Y} (h : ∀ i, D M (fun x => f x i)) :
    D M f := fun _ _ a ha i => h i a ha

theorem and {p q : X → Prop} (hp : D M p) (hq : D M q) :
    D M (fun x => p x ∧ q x) := fun _ _ a ha => Set.Definable.inter (hp a ha) (hq a ha)

theorem or {p q : X → Prop} (hp : D M p) (hq : D M q) :
    D M (fun x => p x ∨ q x) := fun _ _ a ha => Set.Definable.union (hp a ha) (hq a ha)

theorem not {p : X → Prop} (hp : D M p) :
    D M (fun x => ¬p x) := fun _ _ a ha => Set.Definable.compl (hp a ha)

theorem eq {f g : X → ℕ} (hf : D M f) (hg : D M g) :
    D M (fun x => f x = g x) := fun _ _ a ha => Set.DefinableFun.ofPred_eq (hf a ha) (hg a ha)

theorem existsVec {I : Type} [Finite I] {p : X → (I → ℕ) → Prop}
    (hp : D M (fun a : X × (I → ℕ) => p a.1 a.2)) :
    D M (fun x => ∃ y, p x y) := by
  intro J _ x hx
  have h := hp (fun v : J ⊕ I → ℕ => (x (v ∘ Sum.inl),v ∘ Sum.inr))
    ⟨pull M Sum.inl hx, fun i => Set.DefinableFun.proj M.lang (i := Sum.inr i)⟩
  exact Set.Definable.exists_of_finite (S := {v | p (x (v ∘ Sum.inl)) (v ∘ Sum.inr)}) h

theorem existsNat {p : X → ℕ → Prop}
    (hp : D M (fun a : X × ℕ => p a.1 a.2)) :
    D M (fun x => ∃ y, p x y) := by
  have H := existsVec (p := fun x (y : Unit → ℕ) => p x (y ()))
    (comp hp (pair (fst var) (coord () (snd var))))
  convert H using 1
  ext x
  exact ⟨fun ⟨n,h⟩ => ⟨fun _ => n,h⟩, fun ⟨y,h⟩ => ⟨y (),h⟩⟩

end D

def baseM (k : ℕ) : Model := ⟨baseL, baseStr k⟩
def expM (k n : ℕ) (R : Set (Fin n → ℕ)) : Model :=
  letI := baseStr k
  letI := extraStr n R
  ⟨baseL.sum (extraL n), inferInstance⟩

class Plus (M : Model) : Prop where
  symbol : ∃ a : M.lang.Functions 2, ∀ x : Fin 2 → ℕ, Structure.funMap a x = x 0 + x 1

instance (k : ℕ) : Plus (baseM k) := ⟨⟨BFun.add,fun _ => rfl⟩⟩
instance (k n : ℕ) (R : Set (Fin n → ℕ)) : Plus (expM k n R) :=
  ⟨⟨Sum.inl BFun.add,fun _ => rfl⟩⟩

namespace D
variable {M : Model} {X : Type} [Domain X]

theorem pred_iff {I : Type} [Finite I] {p : (I → ℕ) → Prop} :
    D M p ↔ (∅ : Set ℕ).Definable M.lang {v | p v} :=
  ⟨fun hp => hp id (fun i => Set.DefinableFun.proj M.lang (i := i)),
    fun h _ _ x hx => Set.Definable.preimage_map (F := x) hx h⟩

theorem relation {n : ℕ} (r : M.lang.Relations n) :
    D M (fun v : Fin n → ℕ => Structure.RelMap r v) := by
  rw [pred_iff,Set.empty_definable_iff]
  refine ⟨r.formula Term.var,?_⟩
  ext v
  simp

theorem powerB (k : ℕ) : D (baseM k) (fun x : ℕ => ∃ j : ℕ, x = k^j) := by
  have h := comp (relation (M := baseM k) (n := 1) BRel.pow) (vec (f := fun (x : ℕ) (_ : Fin 1) => x) (fun _ => var))
  exact h

theorem powerE (k n : ℕ) (R : Set (Fin n → ℕ)) :
    D (expM k n R) (fun x : ℕ => ∃ j : ℕ, x = k^j) := by
  have h := comp (relation (M := expM k n R) (n := 1) (Sum.inl BRel.pow))
    (vec (f := fun (x : ℕ) (_ : Fin 1) => x) (fun _ => var))
  exact h

theorem added (k n : ℕ) (R : Set (Fin n → ℕ)) :
    D (expM k n R) (fun x => x ∈ R) :=
  relation (M := expM k n R) (n := n) (Sum.inr ERel.r)

theorem unary_transfer {k n : ℕ} {R : Set (Fin n → ℕ)}
    (u : ∀ A : Set (Fin 1 → ℕ), DefExp k n R A → DefBase k A)
    {p : ℕ → Prop} (h : D (expM k n R) p) : D (baseM k) p := by
  have he : D (expM k n R) (fun x : Fin 1 → ℕ => p (x 0)) := h.comp (var.coord 0)
  have hb : D (baseM k) (fun x : Fin 1 → ℕ => p (x 0)) :=
    pred_iff.mpr (u _ (pred_iff.mp he))
  exact hb.comp (vec (f := fun x _ => x) fun _ => var)

theorem graph {f : X → ℕ} (h : D M (fun p : X × ℕ => f p.1 = p.2)) : D M f := by
  intro I _ a ha
  exact h (fun v : Option I → ℕ => (a (v ∘ some), v none))
    ⟨pull M some ha, Set.DefinableFun.proj M.lang (i := none)⟩

theorem congr {p q : X → Prop} (h : D M p) (e : ∀ x, p x ↔ q x) : D M q :=
  (show p = q from funext fun x => propext (e x)) ▸ h

theorem imp {p q : X → Prop} (hp : D M p) (hq : D M q) :
    D M (fun x => p x → q x) := (hp.not.or hq).congr fun _ => or_iff_not_imp_left.trans
      (by simp)

theorem allNat {p : X → ℕ → Prop}
    (hp : D M (fun a : X × ℕ => p a.1 a.2)) :
    D M (fun x => ∀ y, p x y) :=
  (existsNat (p := fun x n => ¬p x n) hp.not).not.congr fun _ => by simp

variable [Plus M]

theorem add {f g : X → ℕ} (hf : D M f) (hg : D M g) :
    D M (fun x => f x + g x) := by
  obtain ⟨s,hs⟩ := Plus.symbol (M := M)
  intro I _ a ha
  let v (u : I → ℕ) : Fin 2 → ℕ := ![f (a u), g (a u)]
  have hv : (∅ : Set ℕ).DefinableMap M.lang v := by
    intro i
    fin_cases i
    · exact hf a ha
    · exact hg a ha
  have hh := Set.DefinableFun.comp hv (Set.DefinableFun.fun_symbol s)
  simp only [hs] at hh
  exact hh

theorem le {f g : X → ℕ} (hf : D M f) (hg : D M g) :
    D M (fun x => f x ≤ g x) := by
  have h := existsNat (p := fun x t => f x + t = g x)
    (((hf.comp var.fst).add var.snd).eq (hg.comp var.fst))
  exact h.congr fun x => by
    constructor
    · rintro ⟨t,ht⟩; omega
    · intro h; exact ⟨g x - f x, by omega⟩

theorem lt {f g : X → ℕ} (hf : D M f) (hg : D M g) :
    D M (fun x => f x < g x) := (hg.le hf).not.congr fun _ => not_le

theorem zero : D M (fun _ : X => (0 : ℕ)) :=
  graph ((var.snd.add var.snd).eq var.snd |>.congr fun _ => by omega)

end D

namespace D
variable {M : Model} {X Y : Type} [Domain X] [Domain Y]

theorem iff {p q : X → Prop} (hp : D M p) (hq : D M q) :
    D M (fun x => p x ↔ q x) :=
  ((hp.imp hq).and (hq.imp hp)).congr fun _ => iff_iff_implies_and_implies.symm

theorem allFin {I : Type} [Finite I] {p : X → I → Prop}
    (h : ∀ i, D M (fun x => p x i)) : D M (fun x => ∀ i, p x i) := by
  intro J _ a ha
  change (∅ : Set ℕ).Definable M.lang {v | ∀ i, p (a v) i}
  rw [Set.ofPred_forall]
  exact Set.definable_iInter_of_finite fun i => h i a ha

theorem iteNat {f g : X → ℕ} {p : X → Prop} [DecidablePred p]
    (hp : D M p) (hf : D M f) (hg : D M g) :
    D M (fun x => if p x then f x else g x) :=
  fun _ _ a ha => Set.DefinableFun.ite (p := fun v => p (a v)) (hp a ha) (hf a ha) (hg a ha)

variable [Plus M]

theorem one : D M (fun _ : X => (1 : ℕ)) := by
  apply graph
  have h : D M (fun a : X × ℕ => 0 < a.2 ∧ ∀ b : ℕ, 0 < b → a.2 ≤ b) := by
    apply and
    · exact zero.lt var.snd
    · apply allNat
      exact (zero.lt var.snd).imp (var.fst.snd.le var.snd)
  refine h.congr fun x => ?_
  constructor
  · rintro ⟨hp,h⟩; have := h 1 (by decide); omega
  · intro e; exact ⟨by omega, fun _ _ => by omega⟩

theorem nat (n : ℕ) : D M (fun _ : X => n) := by
  induction n with
  | zero => exact zero
  | succ _ ih => exact add ih one

theorem mul (n : ℕ) {f : X → ℕ} (hf : D M f) : D M (fun x => n * f x) := by
  induction n with
  | zero => simp only [zero_mul]; exact zero
  | succ _ ih => simp only [Nat.succ_mul]; exact ih.add hf

end D

/-- Arithmetic with affine comparisons, fixed divisibility and power quantifiers. -/
inductive PB (k : ℕ) : {X : Type} → [AddCommGroup X] → (X → Prop) → Prop where
  | test {X : Type} [AddCommGroup X] (u : X →+ ℤ) (b : ℤ) :
      PB k (fun x => u x ≤ b)
  | modZ {X : Type} [AddCommGroup X] (u : X →+ ℤ) (b m : ℤ) (hm : 0 < m) :
      PB k (fun x => m ∣ u x - b)
  | neg {X : Type} [AddCommGroup X] {p : X → Prop} (hp : PB k p) :
      PB k (fun x => ¬p x)
  | both {X : Type} [AddCommGroup X] {p q : X → Prop} (hp : PB k p) (hq : PB k q) :
      PB k (fun x => p x ∧ q x)
  | pow {X : Type} [AddCommGroup X] {p : X × ℤ → Prop} (hp : PB k p) :
      PB k (fun x => ∃ n : ℕ, p (x,(k:ℤ)^n))

namespace PB

variable {k : ℕ} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem congr {p q : X → Prop} (hp : PB k p) (e : ∀ x, p x ↔ q x) : PB k q :=
  (show p = q from funext fun x => propext (e x)) ▸ hp

theorem either {p q : X → Prop} (hp : PB k p) (hq : PB k q) :
    PB k (fun x => p x ∨ q x) := (hp.neg.both hq.neg).neg.congr fun _ => by tauto

theorem eqZ (u : X →+ ℤ) (b : ℤ) : PB k (fun x => u x = b) :=
  ((test u b).both (test (-u) (-b))).congr fun x => by
    simp only [AddMonoidHom.neg_apply]
    omega

theorem pullRat {p : X → Prop} (hp : PB k p) (F : Y →+ X) (a : X)
    {d : ℤ} (hd : 0 < d) :
    ∃ q : Y → Prop, PB k q ∧ ∀ y x, d • x = F y + a → (q y ↔ p x) := by
  induction hp generalizing Y with
  | test u b =>
    refine ⟨_, test (u.comp F) (d*b-u a), fun y x hx => ?_⟩
    have h := congrArg u hx
    simp only [map_zsmul, smul_eq_mul, map_add] at h
    change u (F y) ≤ d*b-u a ↔ u x ≤ b
    rw [le_sub_iff_add_le, ← h, mul_le_mul_iff_right₀ hd]
  | modZ u b m hm =>
    refine ⟨_, modZ (u.comp F) (d*b-u a) (d*m) (mul_pos hd hm), fun y x hx => ?_⟩
    have h := congrArg u hx
    simp only [map_zsmul, smul_eq_mul, map_add] at h
    change d*m ∣ u (F y) - (d*b-u a) ↔ m ∣ u x - b
    rw [show u (F y) - (d*b-u a) = d * (u x - b) by rw [mul_sub,h]; ring,
      mul_dvd_mul_iff_left (ne_of_gt hd)]
  | neg _ ih =>
    obtain ⟨q,hq,eq⟩ := ih F a
    exact ⟨_,hq.neg,fun y x h => not_congr (eq y x h)⟩
  | both _ _ ih ij =>
    obtain ⟨q,hq,eq⟩ := ih F a
    obtain ⟨r,hr,er⟩ := ij F a
    exact ⟨_,hq.both hr,fun y x h => and_congr (eq y x h) (er y x h)⟩
  | @pow X _ p _ ih =>
    let T : Y × ℤ →+ X × ℤ :=
      (F.comp (AddMonoidHom.fst Y ℤ)).prod (d • AddMonoidHom.snd Y ℤ)
    obtain ⟨q,hq,eq⟩ := ih T (a,0)
    refine ⟨_,hq.pow,fun y x h => exists_congr fun n => eq (y,(k:ℤ)^n) (x,(k:ℤ)^n) ?_⟩
    exact Prod.ext h (by simp [T])

theorem pull {p : X → Prop} (hp : PB k p) (F : Y →+ X) :
    PB k (fun y => p (F y)) := by
  obtain ⟨q,hq,e⟩ := hp.pullRat F 0 (d := 1) (by decide)
  exact hq.congr fun y => e y (F y) (by simp)

end PB

/-- A union of affine hyperplanes transverse to a fixed direction, allowing power offsets. -/
inductive Cross (k : ℕ) : {X : Type} → [AddCommGroup X] → X → (X → Prop) → Prop where
  | empty {X : Type} [AddCommGroup X] (v : X) : Cross k v (fun _ => False)
  | test {X : Type} [AddCommGroup X] {v : X} (u : X →+ ℤ) (b : ℤ)
      (hu : u v ≠ 0) : Cross k v (fun x => u x = b)
  | either {X : Type} [AddCommGroup X] {v : X} {p q : X → Prop}
      (hp : Cross k v p) (hq : Cross k v q) : Cross k v (fun x => p x ∨ q x)
  | pow {X : Type} [AddCommGroup X] {v : X} {p : X × ℤ → Prop}
      (hp : Cross k (v,0) p) : Cross k v (fun x => ∃ n : ℕ, p (x,(k:ℤ)^n))

variable {k : ℕ}

theorem Cross.band {X : Type} [AddCommGroup X] {v : X}
    (u : X →+ ℤ) (hu : u v ≠ 0) (s : Finset ℤ) :
    Cross k v (fun x => u x ∈ s) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Cross.empty (k := k) v)
  | @insert a s _ ih =>
    simp only [Finset.mem_insert]
    exact (Cross.test u a hu).either ih

theorem PB.change {X : Type} [AddCommGroup X] {p : X → Prop} (h : PB k p) (v : X) :
    ∃ m : ℤ, 0 < m ∧ ∀ d : ℤ, m ∣ d → ∃ S, Cross k v S ∧
      ∀ x, ¬ S x → (p x ↔ p (x + d • v)) := by
  induction h with
  | test u b =>
    refine ⟨1, by decide, fun d _ => ?_⟩
    by_cases e : u v = 0
    · exact ⟨_,Cross.empty v,fun x _ => by simp [e]⟩
    refine ⟨_,Cross.band u e (Finset.Icc (b-|d*u v|) (b+|d*u v|)),fun x hx => ?_⟩
    simp only [Finset.mem_Icc] at hx
    simp only [map_add,map_zsmul,smul_eq_mul]
    have := le_abs_self (d * u v)
    have := neg_le_abs (d * u v)
    omega
  | modZ u b m hm =>
    refine ⟨m,hm,fun d hd => ⟨_,Cross.empty v,fun x _ => ?_⟩⟩
    simp only [map_add,map_zsmul,smul_eq_mul]
    rw [add_sub_right_comm]
    have he := dvd_mul_of_dvd_left hd (u v)
    exact (dvd_add_left he).symm
  | neg _ ih =>
    obtain ⟨m,hm,f⟩ := ih v
    refine ⟨m,hm,fun d hd => ?_⟩
    obtain ⟨S,hS,g⟩ := f d hd
    exact ⟨S,hS,fun x hx => not_congr (g x hx)⟩
  | both _ _ ih ij =>
    obtain ⟨m,hm,f⟩ := ih v
    obtain ⟨n,hn,g⟩ := ij v
    refine ⟨m*n,mul_pos hm hn,fun d hd => ?_⟩
    obtain ⟨S,hS,a⟩ := f d ((dvd_mul_right m n).trans hd)
    obtain ⟨T,hT,b⟩ := g d ((dvd_mul_left n m).trans hd)
    exact ⟨_,hS.either hT,fun x hx => and_congr (a x (fun e => hx (.inl e)))
      (b x (fun e => hx (.inr e)))⟩
  | @pow X _ p _ ih =>
    obtain ⟨m,hm,f⟩ := ih (v,0)
    refine ⟨m,hm,fun d hd => ?_⟩
    obtain ⟨S,hS,g⟩ := f d hd
    refine ⟨_,hS.pow,fun x hx => exists_congr fun n => ?_⟩
    have e : (x,(k:ℤ)^n) + d • (v,(0:ℤ)) = (x+d • v,(k:ℤ)^n) :=
      Prod.ext rfl (by simp)
    exact e ▸ g (x,(k:ℤ)^n) (fun h' => hx ⟨n,h'⟩)

theorem PB.solvePos {X : Type} [AddCommGroup X] {p : X × ℤ → Prop} (h : PB k p)
    (u : X →+ ℤ) (b : ℤ) {d : ℤ} (hd : 0 < d) :
    PB k (fun x => ∃ t, p (x,t) ∧ d*t = u x + b) := by
  let F := (d • AddMonoidHom.id X).prod u
  obtain ⟨q,hq,e⟩ := h.pullRat F (0,b) hd
  have eq (x : X) (t : ℤ) (he : d*t = u x + b) : q x ↔ p (x,t) :=
    e x (x,t) (Prod.ext (by simp [F]) (by simpa [F] using he))
  refine (hq.both (PB.modZ u (-b) d hd)).congr fun x => ?_
  simp only [sub_neg_eq_add]
  constructor
  · rintro ⟨hx,t,ht⟩
    exact ⟨t,(eq x t ht.symm).mp hx,ht.symm⟩
  · rintro ⟨t,hx,he⟩
    exact ⟨(eq x t he).mpr hx,t,he.symm⟩

theorem PB.solve {X : Type} [AddCommGroup X] {p : X × ℤ → Prop} (h : PB k p)
    (u : X →+ ℤ) (b : ℤ) {d : ℤ} (hd : d ≠ 0) :
    PB k (fun x => ∃ t, p (x,t) ∧ d*t = u x + b) := by
  rcases lt_or_gt_of_ne hd with hl|hg
  · simpa only [AddMonoidHom.neg_apply,neg_mul,← neg_add,neg_inj] using
      h.solvePos (-u) (-b) (d := -d) (by omega)
  · exact h.solvePos u b hg

theorem Cross.project {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    {v : X} {S : X → Prop} (h : Cross k v S) (F : Y →+ X)
    {p : Y × ℤ → Prop} (hp : PB k p) :
    PB k (fun y => ∃ t : ℤ, p (y,t) ∧ S (F y + t • v)) := by
  induction h generalizing Y with
  | empty =>
    exact (PB.test (0 : Y →+ ℤ) (-1)).congr fun _ => by simp
  | @test X _ v u b e =>
    apply (hp.solve (-(u.comp F)) b e).congr
    intro y
    refine exists_congr fun t => and_congr_right fun _ => ?_
    simp only [map_add,map_zsmul,smul_eq_mul,AddMonoidHom.neg_apply,AddMonoidHom.comp_apply]
    rw [mul_comm t]
    omega
  | either _ _ ih ij =>
    refine ((ih F hp).either (ij F hp)).congr fun y => ?_
    simp only [and_or_left, exists_or]
  | @pow X _ v S _ ih =>
    let G := F.prodMap (AddMonoidHom.id ℤ)
    let J : (Y × ℤ) × ℤ →+ Y × ℤ :=
      ((AddMonoidHom.fst Y ℤ).comp (AddMonoidHom.fst _ ℤ)).prod (AddMonoidHom.snd _ _)
    refine (ih G (hp.pull J)).pow.congr fun y => ?_
    rw [show (∃ t, p (y,t) ∧ ∃ n : ℕ, S (F y + t • v, (k:ℤ)^n)) ↔
        ∃ n : ℕ, ∃ t, p (y,t) ∧ S (F y + t • v,(k:ℤ)^n) by
          simp only [← exists_and_left]; rw [exists_comm] ]
    refine exists_congr fun n => exists_congr fun t => ?_
    have eq : G (y,(k:ℤ)^n) + t • (v,(0:ℤ)) = (F y + t • v,(k:ℤ)^n) :=
      Prod.ext rfl (by simp [G])
    rw [eq]
    rfl

theorem PB.exNat {X : Type} [AddCommGroup X] {p : X × ℤ → Prop} (hp : PB k p) :
    PB k (fun x => ∃ n : ℕ, p (x,(n:ℤ))) := by
  classical
  let q : X × ℤ → Prop := fun a => p a ∧ 0 ≤ a.2
  have hq : PB k q := hp.both ((PB.test (-(AddMonoidHom.snd X ℤ)) 0).congr
    (q := fun a => 0 ≤ a.2) (fun _ => by simp))
  let v : X × ℤ := (0,1)
  obtain ⟨m,hm,H⟩ := hq.change v
  obtain ⟨S,hS,e⟩ := H (-m) (dvd_neg.mpr (dvd_refl m))
  let F : X →+ X × ℤ := (AddMonoidHom.id X).prod 0
  have add (x : X) (t : ℤ) : F x + t • v = (x,t) := by
    ext <;> simp [F,v]
  refine (hS.project F hq).congr fun x => ?_
  constructor
  · rintro ⟨t,⟨h,ht⟩,_⟩
    exact ⟨t.toNat, by simpa only [Int.toNat_of_nonneg ht] using h⟩
  · intro h
    let n := Nat.find h
    refine ⟨n,⟨Nat.find_spec h,Int.natCast_nonneg _⟩,?_⟩
    rw [add]
    by_contra hn
    have h' := (e _ hn).mp (show q (x,(n:ℤ)) from ⟨Nat.find_spec h,by simp⟩)
    have eq : (x,(n:ℤ)) + -m • v = (x,(n:ℤ)-m) := by
      ext <;> simp [v,sub_eq_add_neg]
    rw [eq] at h'
    have ht : 0 ≤ (n:ℤ)-m := h'.2
    have hs : p (x, (((n:ℤ)-m).toNat : ℤ)) := by
      rw [Int.toNat_of_nonneg ht]
      exact h'.1
    have hl : n ≤ ((n:ℤ)-m).toNat := Nat.find_min' h hs
    omega

theorem PB.allNat {X : Type} [AddCommGroup X] {p : X × ℤ → Prop} (hp : PB k p) :
    PB k (fun x => ∀ n : ℕ, p (x,(n:ℤ))) :=
  hp.neg.exNat.neg.congr fun _ => by simp

section
variable {X I : Type} [AddCommGroup X]

theorem linearTerm (k : ℕ) (t : baseL.Term I) (u : I → (X →+ ℤ)) :
    letI := baseStr k
    ∃ f : X →+ ℤ, ∀ (x : X) (w : I → ℕ), (∀ i, u i x = (w i : ℤ)) →
      f x = ((t.realize w : ℕ) : ℤ) := by
  let _ := baseStr k
  induction t with
  | var i => exact ⟨u i,fun _ _ h => h i⟩
  | @func n F ts ih =>
    change BFun n at F
    cases F
    obtain ⟨f,hf⟩ := ih 0
    obtain ⟨g,hg⟩ := ih 1
    refine ⟨f+g,fun x w h => ?_⟩
    change f x + g x = (((ts 0).realize w + (ts 1).realize w : ℕ) : ℤ)
    rw [Nat.cast_add,hf x w h,hg x w h]

theorem pbFormula (k : ℕ) {n : ℕ} (φ : baseL.BoundedFormula I n)
    (u : I → (X →+ ℤ)) (v : Fin n → (X →+ ℤ)) :
    letI := baseStr k
    ∃ p : X → Prop, PB k p ∧ ∀ (x : X) (a : I → ℕ) (b : Fin n → ℕ),
      (∀ i, u i x = (a i : ℤ)) → (∀ i, v i x = (b i : ℤ)) →
      (p x ↔ φ.Realize a b) := by
  let _ := baseStr k
  induction φ generalizing X with
  | falsum =>
    exact ⟨_,PB.test 0 (-1),fun _ _ _ _ _ => by simp [BoundedFormula.Realize]⟩
  | equal s t =>
    obtain ⟨f,hf⟩ := linearTerm k s (Sum.elim u v)
    obtain ⟨g,hg⟩ := linearTerm k t (Sum.elim u v)
    refine ⟨_,PB.eqZ (f-g) 0,fun x a b ha hb => ?_⟩
    have e : ∀ i, Sum.elim u v i x = ((Sum.elim a b i : ℕ) : ℤ) := by
      rintro (i|i)
      · exact ha i
      · exact hb i
    simp only [BoundedFormula.Realize,AddMonoidHom.sub_apply,sub_eq_zero,hf x _ e,hg x _ e,
      Nat.cast_inj]
  | @rel n l R ts =>
    change BRel l at R
    cases R
    obtain ⟨f,hf⟩ := linearTerm k (ts 0) (Sum.elim u v)
    let w := f.comp (AddMonoidHom.fst X ℤ) - AddMonoidHom.snd X ℤ
    refine ⟨_,(PB.eqZ w 0).pow,fun x a b ha hb => ?_⟩
    have e : ∀ i, Sum.elim u v i x = ((Sum.elim a b i : ℕ) : ℤ) := by
      rintro (i|i)
      · exact ha i
      · exact hb i
    change (∃ i : ℕ, f x - (k:ℤ)^i = 0) ↔
      ∃ i : ℕ, (ts 0).realize (Sum.elim a b) = k^i
    rw [hf x _ e]
    exact exists_congr fun i => by rw [sub_eq_zero, ← Nat.cast_pow, Nat.cast_inj]
  | imp _ _ ih ij =>
    obtain ⟨_,hp,e⟩ := ih u v
    obtain ⟨_,hq,d⟩ := ij u v
    refine ⟨_,hp.neg.either hq,fun x a b ha hb => ?_⟩
    simp only [BoundedFormula.Realize,e x a b ha hb,d x a b ha hb]
    tauto
  | @all n φ ih =>
    let F := AddMonoidHom.fst X ℤ
    let G := AddMonoidHom.snd X ℤ
    obtain ⟨_,hp,e⟩ := ih (fun i => (u i).comp F) (Fin.snoc (fun i => (v i).comp F) G)
    refine ⟨_,hp.allNat,fun x a b ha hb => forall_congr' fun y => ?_⟩
    apply e (x,(y:ℤ)) a (Fin.snoc b y) (fun i => ha i)
    intro i
    cases i using Fin.lastCases with
    | last => simp [G]
    | cast i => simp [F,hb i]

theorem D.toPB {p : (I → ℕ) → Prop} [Finite I] (h : D (baseM k) p)
    (u : I → (X →+ ℤ)) :
    ∃ q : X → Prop, PB k q ∧ ∀ (x : X) (a : I → ℕ),
      (∀ i, u i x = (a i : ℤ)) → (q x ↔ p a) := by
  let _ := baseStr k
  have h' : (∅ : Set ℕ).Definable baseL {a | p a} := D.pred_iff.mp h
  obtain ⟨φ,hφ⟩ := Set.empty_definable_iff.mp h'
  obtain ⟨q,hq,eq⟩ := pbFormula k φ u Fin.elim0
  refine ⟨q,hq,fun x a ha => ?_⟩
  have e : p a ↔ φ.Realize a := Set.ext_iff.mp hφ a
  rw [e]
  unfold Formula.Realize
  exact eq x a _ ha (fun i => Fin.elim0 i)

end

/-- Families bounded at the scale indexed by i, measured by integer linear forms. -/
structure Cone (k : ℕ) (X : Type) [AddCommGroup X] where
  low : ℕ → X → Prop
  mono : ∀ {i j x}, i ≤ j → low i x → low j x
  bound : ∀ u : X →+ ℤ, ∃ C : ℤ, 0 ≤ C ∧ ∀ i x, low i x → |u x| ≤ C * (k:ℤ)^i

section
variable {X : Type} [AddCommGroup X]

def Cone.extend (L : Cone k X) (hk : 2 ≤ k) : Cone k (X × ℤ) where
  low i x := L.low i x.1 ∧ |x.2| ≤ (k:ℤ)^i
  mono := by
    intro i j x hij hx
    exact ⟨L.mono hij hx.1,hx.2.trans (pow_le_pow_right₀ (by omega) hij)⟩
  bound := by
    intro u
    obtain ⟨C,hC,h⟩ := L.bound (u.comp (AddMonoidHom.inl X ℤ))
    refine ⟨C+|u (0,1)|,by positivity,?_⟩
    rintro i ⟨x,z⟩ ⟨hx,hz⟩
    have e : u (x,z) = u (x,0) + z * u (0,1) := by
      rw [← smul_eq_mul, ← map_zsmul, ← map_add]
      congr 1
      ext <;> simp
    rw [e,add_mul]
    refine (abs_add_le _ _).trans (add_le_add (h i x hx) ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

def StableAt (k : ℕ) (p : X → Prop) (L : Cone k X) (e c : ℕ) : Prop :=
  ∀ (i j : ℕ), i+c ≤ j → ∀ (x y : X), L.low i x →
    (p (x + (k:ℤ)^j • y) ↔ p (x + (k:ℤ)^(j+e) • y))

theorem StableAt.mul {p : X → Prop} {L : Cone k X} {e c : ℕ}
    (h : StableAt k p L e c) (t : ℕ) : StableAt k p L (e*t) c := by
  intro i j hj x y hx
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact ih.trans (h i _ (by omega) x y hx)

theorem stablePower {p : X × ℤ → Prop} {L : Cone k X} {e c : ℕ}
    (hk : 2 ≤ k) (h : StableAt k p (L.extend hk) e c) :
    StableAt k (fun x => ∃ n : ℕ, p (x,(k:ℤ)^n)) L e (c+c+e) := by
  intro i j hj x y hx
  have lo (n : ℕ) (hn : n ≤ i+c+e) :
      p (x + (k:ℤ)^j • y,(k:ℤ)^n) ↔ p (x + (k:ℤ)^(j+e) • y,(k:ℤ)^n) := by
    have hl : (L.extend hk).low (i+c+e) (x,(k:ℤ)^n) :=
      ⟨L.mono (by omega) hx, by
        change |(k:ℤ)^n| ≤ _
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_right₀ (by omega) hn⟩
    simpa [Prod.smul_mk, Prod.mk_add_mk] using h _ j (by omega) _ (y,0) hl
  have hi (n : ℕ) (hn : i+c ≤ n) :
      p (x + (k:ℤ)^j • y,(k:ℤ)^n) ↔ p (x + (k:ℤ)^(j+e) • y,(k:ℤ)^(n+e)) := by
    let r := i+c
    have hl : (L.extend hk).low i (x,0) := ⟨hx, by simp⟩
    have eq (t : ℕ) :
        (x,(0:ℤ)) + (k:ℤ)^(r+t) • ((k:ℤ)^(j-r) • y, (k:ℤ)^(n-r)) =
          (x + (k:ℤ)^(j+t) • y,(k:ℤ)^(n+t)) := by
      have hj' : r+t+(j-r) = j+t := by unfold r; omega
      have hn' : r+t+(n-r) = n+t := by unfold r; omega
      ext <;> simp [smul_smul, ← pow_add, hj', hn']
    have q := h i r le_rfl _ ((k:ℤ)^(j-r) • y,(k:ℤ)^(n-r)) hl
    rw [eq e] at q
    have q0 := eq 0
    simp only [Nat.add_zero] at q0
    rwa [q0] at q
  constructor
  · rintro ⟨n,hn⟩
    by_cases b : n ≤ i+c+e
    · exact ⟨n,(lo n b).mp hn⟩
    · exact ⟨n+e,(hi n (by omega)).mp hn⟩
  · rintro ⟨n,hn⟩
    by_cases b : n ≤ i+c+e
    · exact ⟨n,(lo n b).mpr hn⟩
    · refine ⟨n-e,(hi (n-e) (by omega)).mpr ?_⟩
      rwa [Nat.sub_add_cancel (by omega : e ≤ n)]

end

theorem int_period (k : ℕ) (m : ℤ) (hm : 0 < m) :
    ∃ e c : ℕ, 0 < e ∧ ∀ j : ℕ, c ≤ j → (k:ℤ)^j ≡ (k:ℤ)^(j+e) [ZMOD m] := by
  let f (i : ℕ) : Fin m.toNat :=
    ⟨((k:ℤ)^i % m).toNat, by
      have := Int.emod_lt_of_pos ((k:ℤ)^i) hm
      omega⟩
  obtain ⟨a,b,hab,e⟩ : ∃ a b, a < b ∧ f a = f b := by
    obtain ⟨a,b,ab,h⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases ab.lt_or_gt with ha|ha
    · exact ⟨a,b,ha,h⟩
    · exact ⟨b,a,ha,h.symm⟩
  have he : (k:ℤ)^a ≡ (k:ℤ)^b [ZMOD m] := by
    have hh := congrArg Fin.val e
    change ((k:ℤ)^a % m).toNat = ((k:ℤ)^b % m).toNat at hh
    change (k:ℤ)^a % m = (k:ℤ)^b % m
    have := Int.emod_nonneg ((k:ℤ)^a) hm.ne'
    have := Int.emod_nonneg ((k:ℤ)^b) hm.ne'
    omega
  refine ⟨b-a,a,by omega,fun j hj => ?_⟩
  have h := he.mul_right ((k:ℤ)^(j-a))
  rwa [← pow_add,← pow_add,show a+(j-a)=j by omega, show b+(j-a)=j+(b-a) by omega] at h

theorem gap_sign (a b h z : ℤ) (ha : 0 < a) (hb : 0 < b)
    (h1 : |h| < a) (h2 : |h| < b) : (a*z ≤ h ↔ b*z ≤ h) := by
  rcases lt_trichotomy z 0 with e|e|e
  · have hz : z ≤ -1 := by omega
    have h3 := mul_le_mul_of_nonneg_left hz ha.le
    have h4 := mul_le_mul_of_nonneg_left hz hb.le
    have := neg_le_abs h
    omega
  · simp [e]
  · have hz : 1 ≤ z := e
    have h3 := mul_le_mul_of_nonneg_left hz ha.le
    have h4 := mul_le_mul_of_nonneg_left hz hb.le
    have := le_abs_self h
    omega

theorem PB.stability {X : Type} [AddCommGroup X] {p : X → Prop}
    (h : PB k p) (hk : 2 ≤ k) (L : Cone k X) :
    ∃ e c : ℕ, 0 < e ∧ StableAt k p L e c := by
  induction h with
  | @test X _ u b =>
    obtain ⟨C,hC,h⟩ := L.bound u
    have h1 : (1:ℤ) < k := by omega
    obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt (|b| + C) h1
    refine ⟨1,c,by decide,fun i j hj x y hx => ?_⟩
    have hj' : |b-u x| < (k:ℤ)^j := calc
      _ ≤ |b| + |u x| := abs_sub _ _
      _ ≤ |b| *(k:ℤ)^i + C*(k:ℤ)^i := add_le_add
        (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ h1.le)) (h i x hx)
      _ = (k:ℤ)^i*(|b|+C) := by ring
      _ < (k:ℤ)^i*(k:ℤ)^c := mul_lt_mul_of_pos_left hc (by positivity)
      _ ≤ (k:ℤ)^j := by rw [← pow_add]; exact pow_le_pow_right₀ h1.le hj
    have he := gap_sign ((k:ℤ)^j) ((k:ℤ)^(j+1)) (b-u x) (u y)
      (by positivity) (by positivity) hj' (hj'.trans_le (pow_le_pow_right₀ h1.le (by omega)))
    simp only [map_add,map_zsmul,smul_eq_mul,← le_sub_iff_add_le']
    exact he
  | modZ u b m hm =>
    obtain ⟨e,c,he,hc⟩ := int_period k m hm
    refine ⟨e,c,he,fun i j hj x y _ => ?_⟩
    have h := (((hc j (by omega)).mul_right (u y)).add_left (u x)).sub_right b
    simp only [map_add,map_zsmul,smul_eq_mul,Int.dvd_iff_emod_eq_zero]
    exact iff_of_eq (congrArg (fun a : ℤ => a = 0) (show _ % m = _ % m from h))
  | neg _ ih =>
    obtain ⟨e,c,he,h⟩ := ih L
    exact ⟨e,c,he,fun i j hj x y hx => not_congr (h i j hj x y hx)⟩
  | both _ _ ih ij =>
    obtain ⟨e,c,he,h⟩ := ih L
    obtain ⟨f,d,hf,g⟩ := ij L
    have g' := g.mul e
    rw [Nat.mul_comm f e] at g'
    exact ⟨e*f,c+d,Nat.mul_pos he hf,fun i j hj x y hx => and_congr
      (h.mul f i j (by omega) x y hx) (g' i j (by omega) x y hx)⟩
  | pow _ ih =>
    obtain ⟨e,c,he,h⟩ := ih (L.extend hk)
    exact ⟨e,_,he,stablePower hk h⟩

def intCone (hk : 2 ≤ k) : Cone k ℤ where
  low i x := |x| ≤ (k:ℤ)^i
  mono := fun h e => e.trans (pow_le_pow_right₀ (by omega) h)
  bound := by
    intro u
    refine ⟨|u 1|,abs_nonneg _,fun i x hx => ?_⟩
    have eq : u x = x * u 1 := by simpa only [smul_eq_mul,mul_one] using map_zsmul u x (1:ℤ)
    rw [eq,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

theorem D.twoPowers {p : ℕ → Prop} (h : D (baseM k) p) (hk : 2 ≤ k) :
    ∃ e c : ℕ, 0 < e ∧ ∀ i j, i+c ≤ j →
      (p (k^i+k^j) ↔ p (k^i+k^(j+e))) := by
  have hv : D (baseM k) (fun a : Unit → ℕ => p (a ())) := h.comp (var.coord ())
  obtain ⟨q,hq,eq⟩ := hv.toPB (fun _ => AddMonoidHom.id ℤ)
  obtain ⟨e,c,he,hs⟩ := hq.stability hk (intCone hk)
  have eq' (i j : ℕ) : q ((k:ℤ)^i + (k:ℤ)^j) ↔ p (k^i+k^j) :=
    eq _ (fun _ => k^i+k^j) (by simp)
  refine ⟨e,c,he,fun i j hj => ?_⟩
  rw [←eq',←eq']
  have H := hs i j hj ((k:ℤ)^i) 1 (by change |(k:ℤ)^i| ≤ _; simp)
  simpa using H

def Power (k x : ℕ) : Prop := ∃ i : ℕ, x = k^i

theorem uniquePowerSum (hk : 2 ≤ k) {x y z w : ℕ} (hy : Power k y)
    (hw : Power k w) (hx : 0 < x) (hz : 0 < z) (hxy : x ≤ y) (hzw : z ≤ w)
    (e : x+y = z+w) : x=z ∧ y=w := by
  have gap : ∀ a b : ℕ, Power k a → Power k b → a < b → a+a ≤ b := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ h
    have hij : i < j := by
      by_contra! e
      exact h.not_ge (Nat.pow_le_pow_right (by omega) e)
    calc
      _ = k^i*2 := by omega
      _ ≤ k^i*k := Nat.mul_le_mul_left _ hk
      _ = k^(i+1) := (pow_succ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hij
  have s := gap _ _ hy hw
  have t := gap _ _ hw hy
  omega

structure Same (k : ℕ) (M : Model) : Prop where
  two : 2 ≤ k
  power : D M (Power k)
  unary : ∀ {p : ℕ → Prop}, D M p → D (baseM k) p

variable {M : Model}

theorem D.leastNat {X : Type} [Domain X] [Plus M] {P : X → ℕ → Prop}
    (h : D M (fun a : X × ℕ => P a.1 a.2)) (he : ∀ x, ∃ y, P x y) :
    ∃ f, D M f ∧ ∀ x, P x (f x) ∧ ∀ y, P x y → f x ≤ y := by
  classical
  let f x := Nat.find (he x)
  have spec : ∀ x, P x (f x) ∧ ∀ y, P x y → f x ≤ y :=
    fun x => ⟨Nat.find_spec _,fun y hy => Nat.find_min' _ hy⟩
  refine ⟨f,?_,spec⟩
  apply D.graph
  have a : D M (fun x : X × ℕ => ∀ t, P x.1 t → x.2 ≤ t) := by
    apply D.allNat
    exact (h.comp (var.fst.fst.pair var.snd)).imp (var.fst.snd.le var.snd)
  refine (h.and a).congr fun x => ?_
  constructor
  · rintro ⟨hx,ht⟩
    exact le_antisymm ((spec _).2 _ hx) (ht _ (spec _).1)
  · intro hx
    rw [←hx]
    exact spec _

theorem Same.graph_bound [Plus M] (s : Same k M) {f : ℕ → ℕ} (h : D M f)
    (hg : ∀ t, t ≤ f t ∧ Power k (f t)) :
    ∃ c : ℕ, ∀ i : ℕ, f (k^i) ≤ k^i*c := by
  have hk := s.two
  let p (n : ℕ) : Prop := ∃ x : ℕ, Power k x ∧ x+f x = n
  have hp : D M p := by
    apply D.existsNat
    exact (s.power.comp D.var.snd).and ((D.var.snd.add (h.comp D.var.snd)).eq D.var.fst)
  obtain ⟨e,c,he,hs⟩ := D.twoPowers (s.unary hp) hk
  refine ⟨k^c,fun i => ?_⟩
  obtain ⟨hy,j,ej⟩ := hg (k^i)
  rw [ej, ← pow_add]
  by_cases hij : j ≤ i+c
  · exact Nat.pow_le_pow_right (by omega) hij
  have hp' : p (k^i+k^j) := ⟨k^i,⟨i,rfl⟩,by rw [ej]⟩
  obtain ⟨x,⟨u,hu⟩,hx⟩ := (hs i j (by omega)).mp hp'
  have hpos : 0 < k := by omega
  obtain ⟨hx',hf'⟩ := uniquePowerSum hk (hg x).2 (show Power k (k^(j+e)) from ⟨_,rfl⟩)
    (by rw [hu]; positivity) (by positivity) (hg x).1
    (Nat.pow_le_pow_right hpos (by omega : i ≤ j+e)) hx
  rw [hx',ej] at hf'
  exact False.elim ((pow_lt_pow_right₀ (show 1 < k by omega) (by omega : j < j+e)).ne hf')

theorem Same.bound [Plus M] (s : Same k M) {R : ℕ → ℕ → Prop}
    (h : D M (fun v : ℕ × ℕ => R v.1 v.2)) (fin : ∀ x, ∃ b, ∀ y, R x y → y ≤ b) :
    ∃ C : ℕ, ∀ x y, R x y → y ≤ C*(x+1) := by
  let P (x b : ℕ) := x ≤ b ∧ Power k b ∧ ∀ i, i ≤ x → ∀ y, R i y → y ≤ b
  have hP : D M (fun a : ℕ × ℕ => P a.1 a.2) := by
    apply D.and (D.var.fst.le D.var.snd)
    apply D.and (s.power.comp D.var.snd)
    apply D.allNat
    apply D.imp (D.var.snd.le D.var.fst.fst)
    apply D.allNat
    exact (h.comp (D.var.fst.snd.pair D.var.snd)).imp
      (D.var.snd.le D.var.fst.fst.snd)
  have hk := s.two
  have he : ∀ x, ∃ b, P x b := by
    choose b hb using fin
    intro x
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (x + (Finset.range (x+1)).sup b)
      (show 1 < k by omega)
    refine ⟨k^i,by omega,⟨i,rfl⟩,fun j hj y hy => ?_⟩
    have h' : b j ≤ (Finset.range (x+1)).sup b :=
      Finset.le_sup (f := b) (Finset.mem_range.mpr (by omega))
    exact (hb j y hy).trans (by omega)
  obtain ⟨f,hf,spec⟩ := hP.leastNat he
  obtain ⟨c,hc⟩ := s.graph_bound hf (fun t => ⟨(spec t).1.1,(spec t).1.2.1⟩)
  refine ⟨k*c,fun x y hy => ?_⟩
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near (show 1 ≤ x+1 by omega) (show 1 < k by omega)
  refine ((spec (k^(i+1))).1.2.2 x (by omega) y hy).trans ((hc _).trans ?_)
  rw [pow_succ]
  calc
    _ ≤ (x+1)*k*c := Nat.mul_le_mul_right c (Nat.mul_le_mul_right _ hi)
    _ = _ := by ring

theorem Same.linear [Plus M] (s : Same k M) {f : ℕ → ℕ} (hf : D M f) :
    ∃ C : ℕ, ∀ x, f x ≤ C*(x+1) := by
  obtain ⟨C,hC⟩ := s.bound (R := fun x y => f x = y)
    ((hf.comp D.var.fst).eq D.var.snd) (fun x => ⟨f x,fun _ h => h.ge⟩)
  exact ⟨C,fun x => hC _ _ rfl⟩

/-- A hereditary class of sets of integers. -/
inductive Light (k : ℕ) : Set ℤ → Prop where
  | single (b : ℤ) : Light k {b}
  | powers : Light k {z | ∃ n : ℕ, z = (k:ℤ)^n}
  | mono {S T} (h : Light k S) (e : T ⊆ S) : Light k T
  | union {S T} (h : Light k S) (g : Light k T) : Light k (S ∪ T)
  | combine {S T} (h : Light k S) (g : Light k T) (a b : ℤ) :
      Light k {z | ∃ x ∈ S, ∃ y ∈ T, z = a*x + b*y}
  | div {S} (h : Light k S) (d : ℤ) (hd : d ≠ 0) : Light k {z | d*z ∈ S}

namespace Light

theorem empty : Light k ∅ := (single 0).mono (Set.empty_subset _)

theorem shift {S : Set ℤ} (h : Light k S) (c : ℤ) :
    Light k {x | x+c ∈ S} := by
  refine (h.combine (single c) 1 (-1)).mono fun x hx => ⟨x+c,hx,c,rfl,?_⟩
  ring

theorem cover {S : Set ℤ} (h : Light k S) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ r : ℕ, ∀ t : ℕ, ∃ A : Finset ℤ, A.card ≤ (t+2)^r ∧
      ∀ z ∈ S, ∃ a ∈ A, d*z ≡ a [ZMOD (k:ℤ)^t] := by
  induction h with
  | single b =>
    refine ⟨1,one_ne_zero,0,fun t => ⟨{b},by simp,?_⟩⟩
    rintro z (rfl : z = b)
    exact ⟨z,by simp,by simp⟩
  | powers =>
    refine ⟨1,one_ne_zero,1,fun t =>
      ⟨insert 0 ((Finset.range t).image (fun i => (k:ℤ)^i)),?_,?_⟩⟩
    · rw [pow_one]
      refine Finset.card_insert_le _ _ |>.trans ?_
      have := Finset.card_image_le (s := Finset.range t) (f := fun i => (k:ℤ)^i)
      rw [Finset.card_range] at this
      omega
    · rintro z ⟨n,rfl⟩
      rw [one_mul]
      by_cases hn : n < t
      · exact ⟨_,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_range.mpr hn)),Int.ModEq.rfl⟩
      · refine ⟨0,by simp,Int.modEq_iff_dvd.mpr ?_⟩
        simpa using pow_dvd_pow (k:ℤ) (le_of_not_gt hn)
  | mono _ e ih =>
    obtain ⟨d,hd,r,h⟩ := ih
    refine ⟨d,hd,r,fun t => ?_⟩
    obtain ⟨A,hA,a⟩ := h t
    exact ⟨A,hA,fun z hz => a z (e hz)⟩
  | div _ c hc ih =>
    obtain ⟨d,hd,r,h⟩ := ih
    refine ⟨d*c,mul_ne_zero hd hc,r,fun t => ?_⟩
    obtain ⟨A,hA,a⟩ := h t
    exact ⟨A,hA,fun z hz => by rw [mul_assoc]; exact a _ hz⟩
  | union _ _ ih ij =>
    obtain ⟨d,hd,r,h⟩ := ih
    obtain ⟨e,he,s,g⟩ := ij
    refine ⟨d*e,mul_ne_zero hd he,r+s+1,fun t => ?_⟩
    obtain ⟨A,hA,a⟩ := h t
    obtain ⟨B,hB,b⟩ := g t
    refine ⟨A.image (e * ·) ∪ B.image (d * ·),?_,?_⟩
    · refine (Finset.card_union_le _ _).trans ((Nat.add_le_add
        (Finset.card_image_le.trans hA) (Finset.card_image_le.trans hB)).trans ?_)
      rw [pow_succ]
      have ha := Nat.pow_le_pow_right (by omega : 0 < t+2) (show r ≤ r+s by omega)
      have hb := Nat.pow_le_pow_right (by omega : 0 < t+2) (show s ≤ r+s by omega)
      apply (Nat.add_le_add ha hb).trans
      rw [←Nat.mul_two]
      exact Nat.mul_le_mul_left _ (by omega)
    · rintro z (hz|hz)
      · obtain ⟨x,hx,ex⟩ := a z hz
        refine ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx),?_⟩
        rw [mul_comm d e,mul_assoc]
        exact ex.mul_left e
      · obtain ⟨x,hx,ex⟩ := b z hz
        refine ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx),?_⟩
        rw [mul_assoc]
        exact ex.mul_left d
  | combine _ _ u v ih ij =>
    obtain ⟨d,hd,r,h⟩ := ih
    obtain ⟨e,he,s,g⟩ := ij
    refine ⟨d*e,mul_ne_zero hd he,r+s,fun t => ?_⟩
    obtain ⟨A,hA,a⟩ := h t
    obtain ⟨B,hB,b⟩ := g t
    let F := fun w : ℤ × ℤ => (u*e)*w.1 + (v*d)*w.2
    refine ⟨(A ×ˢ B).image F,?_,?_⟩
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product,pow_add]
      exact Nat.mul_le_mul hA hB
    · rintro z ⟨x,hx,y,hy,rfl⟩
      obtain ⟨i,hi,ei⟩ := a x hx
      obtain ⟨j,hj,ej⟩ := b y hy
      refine ⟨F (i,j),Finset.mem_image_of_mem F (Finset.mem_product.mpr ⟨hi,hj⟩),?_⟩
      rw [show d*e*(u*x+v*y) = (u*e)*(d*x)+(v*d)*(e*y) by ring]
      exact (ei.mul_left _).add (ej.mul_left _)

end Light

theorem exp_larger (hk : 2 ≤ k) (D r : ℕ) :
    ∃ t : ℕ, D * (t+2)^r < k^t := by
  have small (n : ℕ) : n < 2^n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  let b := D+r+2
  let a := 2*b+4
  refine ⟨2^a,?_⟩
  have ht : 2^a+2 ≤ 2^(a+1) := by
    have ha : 2 ≤ a := by unfold a; omega
    have := small a
    exact (show 2^a+2 ≤ 2^a*2 by omega).trans_eq (pow_succ 2 a).symm
  have he : D+(a+1)*r ≤ 2^a := by
    have hb := small b
    have hr : r ≤ b := by unfold b; omega
    have hd : D ≤ b := by unfold b; omega
    unfold a
    rw [pow_add,Nat.mul_comm 2 b,pow_mul]
    have ht := Nat.pow_le_pow_left hb.le 2
    have hs : b ≤ b^2 := Nat.le_self_pow (by decide) _
    linarith only [hd,hr,hs,ht,Nat.mul_le_mul_left b hr]
  calc
    _ < 2^D * (2^a+2)^r := Nat.mul_lt_mul_of_pos_right (small D) (by positivity)
    _ ≤ 2^D * (2^(a+1))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
    _ = 2^(D+(a+1)*r) := by rw [← pow_mul,← pow_add]
    _ ≤ 2^(2^a) := Nat.pow_le_pow_right (by decide) he
    _ ≤ k^(2^a) := Nat.pow_le_pow_left hk _

theorem Light.noProg {S : Set ℤ} (h : Light k S) (hk : 2 ≤ k) {m : ℕ} (hm : 0 < m) :
    ∃ r : ℕ, ∀ x : ℤ, ¬∀ i : ℕ, i < r → x + (m:ℤ) * i ∈ S := by
  obtain ⟨d,hd,l,f⟩ := h.cover
  obtain ⟨t,ht⟩ := exp_larger hk (d.natAbs * m) l
  obtain ⟨A,hA,g⟩ := f t
  let b := (t+2)^l
  refine ⟨b+1,fun x hx => ?_⟩
  choose a ha e using fun i : Fin (b+1) => g _ (hx _ i.isLt)
  let F : Fin (b+1) → A := fun i => ⟨a i,ha i⟩
  have hcard : Fintype.card A < Fintype.card (Fin (b+1)) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    exact Nat.lt_succ_of_le hA
  obtain ⟨i,j,hij,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcard
  have eq' : a i = a j := congrArg Subtype.val eq
  have hdiv : (k:ℤ)^t ∣ d * (m:ℤ) * ((j.val:ℤ)-i.val) := by
    have h1 := e i
    rw [eq'] at h1
    convert (h1.trans (e j).symm).dvd using 1
    ring
  have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,← Nat.cast_pow,Int.natAbs_natCast]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (show ((j.val:ℤ)-i.val).natAbs ≤ b by omega)) ht)
  have hne : d * (m:ℤ) ≠ 0 := mul_ne_zero hd (by positivity)
  have he' := (mul_eq_zero.mp he).resolve_left hne
  exact hij (Fin.ext (by omega))

theorem Cross.light {X : Type} [AddCommGroup X] {v : X} {S : X → Prop}
    (h : Cross k v S) (A : Set X) (ha : ∀ u : X →+ ℤ, Light k (u '' A)) :
    Light k {t : ℤ | ∃ a ∈ A, S (a+t • v)} := by
  induction h with
  | empty => simpa using (Light.empty (k := k))
  | @test X _ v u b hv =>
    refine (((Light.single b).combine (ha u) 1 (-1)).div (u v) hv).mono ?_
    rintro t ⟨a,ha,e⟩
    refine ⟨b,rfl,u a,⟨a,ha,rfl⟩,?_⟩
    simp only [map_add,map_zsmul,smul_eq_mul] at e
    rw [mul_comm (u v)]
    omega
  | either _ _ ih ij =>
    refine ((ih A ha).union (ij A ha)).mono ?_
    rintro t ⟨a,ha,h|h⟩
    · exact Or.inl ⟨a,ha,h⟩
    · exact Or.inr ⟨a,ha,h⟩
  | @pow X _ v S _ ih =>
    let B := A ×ˢ {z : ℤ | ∃ n : ℕ, z = (k:ℤ)^n}
    have hb : ∀ u : X × ℤ →+ ℤ, Light k (u '' B) := by
      intro u
      let f := u.comp (AddMonoidHom.inl X ℤ)
      refine ((ha f).combine Light.powers 1 (u (0,1))).mono ?_
      rintro _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      refine ⟨f a,⟨a,ha,rfl⟩,b,hb,?_⟩
      have e : (a,b) = (a,(0:ℤ)) + b • ((0:X),(1:ℤ)) := by ext <;> simp
      rw [e,map_add,map_zsmul,smul_eq_mul,mul_comm b,one_mul]
      rfl
    refine (ih B hb).mono ?_
    rintro t ⟨a,ha,n,e⟩
    refine ⟨(a,(k:ℤ)^n),⟨ha,n,rfl⟩,?_⟩
    rw [show (a,(k:ℤ)^n)+t • (v,(0:ℤ)) = (a+t • v,(k:ℤ)^n) from Prod.ext rfl (by simp)]
    exact e

def Sparse (k : ℕ) (p : ℕ → Prop) : Prop :=
  Light k {z | ∃ n : ℕ, p n ∧ (n:ℤ) = z}

def Changes (k : ℕ) (p : ℕ → Prop) (m : ℕ) : Prop :=
  Sparse k (fun n => ¬(p n ↔ p (n+m)))

theorem D.change {p : ℕ → Prop} (h : D (baseM k) p) :
    ∃ m : ℕ, 0 < m ∧ Changes k p m := by
  have hv : D (baseM k) (fun a : Unit → ℕ => p (a ())) := h.comp (var.coord ())
  obtain ⟨q,hq,e⟩ := hv.toPB (fun _ => AddMonoidHom.id ℤ)
  have eq (n : ℕ) : q n ↔ p n := e _ (fun _ => n) (by simp)
  obtain ⟨m,hm,f⟩ := hq.change 1
  obtain ⟨S,hS,hs⟩ := f m (dvd_refl m)
  refine ⟨m.toNat,by omega,(hS.light {0} (fun u => by simp; exact Light.single 0)).mono ?_⟩
  rintro _ ⟨n,hn,rfl⟩
  refine ⟨0,rfl,?_⟩
  simp only [zero_add,smul_eq_mul,mul_one]
  by_contra he
  apply hn
  rw [← eq,← eq,Nat.cast_add,Int.toNat_of_nonneg hm.le]
  simpa using hs _ he

namespace Sparse

variable {p q : ℕ → Prop}

theorem mono (h : Sparse k p) (e : ∀ n, q n → p n) : Sparse k q := by
  apply Light.mono h
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,e x hx,rfl⟩

theorem join (h : Sparse k p) (g : Sparse k q) : Sparse k (fun n => p n ∨ q n) := by
  apply Light.mono (Light.union h g)
  rintro _ ⟨x,hx|hx,rfl⟩
  · exact Or.inl ⟨x,hx,rfl⟩
  · exact Or.inr ⟨x,hx,rfl⟩

theorem empty : Sparse k (fun _ => False) := by
  unfold Sparse
  simpa using (Light.empty (k := k))

theorem bi {I : Type} {P : I → ℕ → Prop} (s : Finset I)
    (h : ∀ i ∈ s, Sparse k (P i)) : Sparse k (fun n => ∃ i ∈ s, P i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (empty (k := k))
  | @insert a s _ ih =>
    simp only [Finset.exists_mem_insert]
    exact (h a (by simp)).join (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem shift (h : Sparse k p) (c : ℕ) : Sparse k (fun n => p (n+c)) := by
  apply Light.mono (Light.shift h c)
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x+c,hx,by simp⟩

theorem noProg (h : Sparse k p) (hk : 2 ≤ k) {m : ℕ} (hm : 0 < m) :
    ∃ r : ℕ, ∀ x : ℕ, ¬∀ i : ℕ, i < r → p (x+m*i) := by
  obtain ⟨r,hr⟩ := Light.noProg h hk hm
  exact ⟨r,fun x hx => hr x (fun i hi => ⟨x+m*i,hx i hi,by simp⟩)⟩

theorem pick (h : Sparse k p) (hq : ¬Sparse k q) :
    ∃ x, q x ∧ ¬p x := by
  by_contra! e
  exact hq (h.mono e)

end Sparse

theorem change_mul {p : ℕ → Prop} {m : ℕ} (h : Changes k p m) (t : ℕ) :
    Changes k p (m*t) := by
  induction t with
  | zero => simpa [Changes] using (Sparse.empty (k := k))
  | succ t ih =>
    refine (Sparse.join ih (Sparse.shift h (m*t))).mono ?_
    intro n
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact fun hn => or_iff_not_imp_left.mpr fun he =>
      fun he' => hn ((not_not.mp he).trans he')

theorem change_dvd {p : ℕ → Prop} {m n : ℕ} (h : Changes k p m) (e : m ∣ n) :
    Changes k p n := by
  obtain ⟨t,rfl⟩ := e
  exact change_mul h t

theorem D.rem_eq [Plus M] {X : Type} [Domain X] {f : X → ℕ} (h : D M f)
    (p : ℕ) (_hp : 0 < p) (j : ℕ) (hj : j < p) :
    D M (fun x => f x % p = j) := by
  have g := existsNat (p := fun x t => f x = j + p*t)
    ((h.comp var.fst).eq ((nat j).add (mul p var.snd)))
  refine g.congr fun x => ?_
  constructor
  · rintro ⟨t,ht⟩
    rw [ht,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
  · intro he
    exact ⟨f x / p,by rw [← he,Nat.mod_add_div]⟩

theorem Same.rem_change [Plus M] (s : Same k M) {f : ℕ → ℕ} (hf : D M f)
    (p : ℕ) (hp : 0 < p) :
    ∃ m : ℕ, 0 < m ∧ Sparse k (fun x => f x % p ≠ f (x+m) % p) := by
  choose t ht h using fun j : Fin p => (s.unary (hf.rem_eq p hp j j.isLt)).change
  let m := ∏ j, t j
  have g (j : Fin p) : Changes k (fun x => f x % p = j) m :=
    change_dvd (h j) (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  refine ⟨m,Finset.prod_pos (fun j _ => ht j),?_⟩
  refine (Sparse.bi (P := fun j : Fin p => fun x => ¬(f x % p = j ↔ f (x+m) % p = j))
    Finset.univ (fun j _ => g j)).mono ?_
  intro x hx
  exact ⟨⟨_,Nat.mod_lt (f x) hp⟩,Finset.mem_univ _,fun e => hx (e.mp rfl).symm⟩

structure DivTower (M : Model) (a : ℕ → ℕ) : Prop where
  init : a 0 = 1
  pos : ∀ n, 0 < a n
  chain : ∀ {i j}, i ≤ j → a i ∣ a j
  unbounded : ∀ x, ∃ n, x < a n
  seq : D M a
  test : D M (fun p : ℕ × ℕ => a p.1 ∣ p.2)

namespace DivTower
variable {a : ℕ → ℕ} (h : DivTower M a)
include h

theorem mono : Monotone a := fun _ _ e => Nat.le_of_dvd (h.pos _) (h.chain e)

theorem ratio [Plus M] (s : Same k M) :
    ∃ C : ℕ, ∀ n, ∃ b : ℕ, 0 < b ∧ b ≤ C ∧ a (n+1) = a n*b := by
  let Q (x y : ℕ) := x < y ∧ ∃ i, a i = y
  have q : D M (fun p : ℕ × ℕ => Q p.1 p.2) := by
    apply D.and (D.var.fst.lt D.var.snd)
    apply D.existsNat
    exact (h.seq.comp D.var.snd).eq D.var.fst.snd
  have e : ∀ x, ∃ y, Q x y := by
    intro x
    obtain ⟨i,hi⟩ := h.unbounded x
    exact ⟨_,hi,i,rfl⟩
  obtain ⟨f,hf,hf'⟩ := q.leastNat e
  obtain ⟨C,hC⟩ := s.linear hf
  refine ⟨C*2,fun n => ?_⟩
  obtain ⟨b,hb⟩ := h.chain (Nat.le_succ n)
  have hpos : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ h.pos (n+1) : 0 < a n*b)
  refine ⟨b,hpos,?_,hb⟩
  obtain ⟨hlt,i,hi⟩ := (hf' (a n)).1
  have hi' : n+1 ≤ i := Nat.lt_of_not_ge fun hn => hlt.not_ge (hi ▸ h.mono hn)
  apply le_of_mul_le_mul_left _ (h.pos n)
  calc
    _ = a (n+1) := hb.symm
    _ ≤ a i := h.mono hi'
    _ = f (a n) := hi
    _ ≤ C*(a n+1) := hC _
    _ ≤ C*(a n*2) := Nat.mul_le_mul_left C (by have := h.pos n; omega)
    _ = _ := by ring

theorem prime [Plus M] (s : Same k M) :
    ∃ p : ℕ, 0 < p ∧ ∀ n, a n < a (n+1) → a n % p ≠ a (n+1) % p := by
  obtain ⟨C,hC⟩ := h.ratio s
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (C+2)
  have hn : ∀ n, ¬p ∣ a n := by
    intro n
    induction n with
    | zero => rw [h.init]; exact pr.not_dvd_one
    | succ n ih =>
      obtain ⟨b,bt,hb,e⟩ := hC n
      rw [e,pr.dvd_mul]
      exact not_or.mpr ⟨ih,fun e => by have := Nat.le_of_dvd bt e; omega⟩
  refine ⟨p,pr.pos,fun n hlt he => ?_⟩
  obtain ⟨b,_,hb,e⟩ := hC n
  have he' : a n * 1 ≡ a n * b [MOD p] := by
    rw [mul_one,← e]
    exact he
  have e' : 1 ≡ b [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime (pr.coprime_iff_not_dvd.mpr (hn n)) he'
  change 1 % p = b % p at e'
  rw [Nat.mod_eq_of_lt pr.one_lt,Nat.mod_eq_of_lt (by omega : b < p)] at e'
  rw [← e',Nat.mul_one] at e
  omega

end DivTower

namespace DivTower
variable {a : ℕ → ℕ} (h : DivTower M a)
include h

theorem selector [Plus M] :
    ∃ f : ℕ → ℕ, D M f ∧ ∀ x, 0 < x → ∀ i, (a i ∣ x ↔ i ≤ f x) := by
  let Q (x i : ℕ) := x = 0 ∨ ¬a (i+1) ∣ x
  have q : D M (fun v : ℕ × ℕ => Q v.1 v.2) :=
    (D.var.fst.eq D.zero).or (h.test.comp ((D.var.snd.add D.one).pair D.var.fst)).not
  have ex : ∀ x, ∃ i, Q x i := by
    intro x
    obtain ⟨n,hn⟩ := h.unbounded x
    by_cases hx : x = 0
    · exact ⟨0,.inl hx⟩
    · exact ⟨n,.inr fun hd => hn.not_ge
        ((h.mono (Nat.le_succ n)).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd))⟩
  obtain ⟨f,hf,hs⟩ := q.leastNat ex
  refine ⟨f,hf,fun x hx i => ?_⟩
  constructor
  · intro hd
    by_contra! e
    exact ((hs x).1.resolve_left hx.ne') ((h.chain e).trans hd)
  · cases i with
    | zero => simp [h.init]
    | succ n =>
      intro hl
      by_contra hd
      have := (hs x).2 n (.inr hd)
      omega

theorem step {f : ℕ → ℕ} (hf : ∀ x, 0 < x → ∀ i, (a i ∣ x ↔ i ≤ f x))
    (i : ℕ) (e : a i < a (i+1)) {m : ℕ} (hm : 0 < m) (hmi : m < a i) (j : ℕ) :
    f (a i + a (i+1)*j) = i ∧ f (a i + a (i+1)*j + m) = f m := by
  let x := a i + a (i+1)*j
  have hx : 0 < x := Nat.add_pos_left (h.pos i) _
  have hd : a i ∣ x := dvd_add (dvd_refl _) (dvd_mul_of_dvd_left (h.chain (Nat.le_succ i)) _)
  have hn : ¬a (i+1) ∣ x := fun h' =>
    e.not_ge (Nat.le_of_dvd (h.pos i) ((Nat.dvd_add_iff_left (dvd_mul_right (a (i+1)) j)).mpr h'))
  have hl : ¬a i ∣ x+m := fun h' =>
    hmi.not_ge (Nat.le_of_dvd hm ((Nat.dvd_add_iff_right hd).mpr h'))
  have hx' : 0 < x+m := by omega
  have h₁ := (hf x hx i).mp hd
  have h₂ := mt (hf x hx (i+1)).mpr hn
  have h₃ := mt (hf (x+m) hx' i).mpr hl
  have h₄ := mt (hf m hm i).mpr (fun e => hmi.not_ge (Nat.le_of_dvd hm e))
  have H (r : ℕ) (hr : r ≤ i) : r ≤ f (x+m) ↔ r ≤ f m := by
    rw [← hf _ hx', ← hf _ hm]
    exact (Nat.dvd_add_iff_right ((h.chain hr).trans hd)).symm
  change f x = i ∧ f (x+m) = f m
  exact ⟨by omega,le_antisymm ((H _ (by omega)).mp le_rfl) ((H _ (by omega)).mpr le_rfl)⟩

theorem impossible [Plus M] (s : Same k M) : False := by
  classical
  obtain ⟨p,hp,pr⟩ := h.prime s
  obtain ⟨f,hf,hs⟩ := h.selector
  obtain ⟨m,hm,sp⟩ := s.rem_change (h.seq.comp hf) p hp
  have bump (u : ℕ) : ∃ i, u < a i ∧ a i < a (i+1) := by
    obtain ⟨n,hn⟩ := h.unbounded u
    obtain ⟨t,ht⟩ := h.unbounded (a n)
    have ex : ∃ j, a n < a (j+1) := ⟨t,ht.trans_le (h.mono (Nat.le_succ t))⟩
    let j := Nat.find ex
    have hj : a n < a (j+1) := Nat.find_spec ex
    have hnj : n ≤ j := by
      by_contra! e
      exact hj.not_ge (h.mono e)
    have eq : a j = a n := by
      refine le_antisymm (le_of_not_gt fun e => ?_) (h.mono hnj)
      have he : 0 < j := by
        by_contra! e'
        exact e.not_ge (h.mono (by omega))
      have hh : a n < a (j-1+1) := by rwa [Nat.sub_add_cancel he]
      have : j ≤ j-1 := Nat.find_min' ex hh
      omega
    exact ⟨j,hn.trans_le (h.mono hnj),eq ▸ hj⟩
  obtain ⟨i,hi,ei⟩ := bump m
  obtain ⟨u,hu,eu,ne⟩ : ∃ u, m < a u ∧ a u < a (u+1) ∧ a u % p ≠ a (f m) % p := by
    by_cases ht : a i % p = a (f m) % p
    · let u := f (a (i+1))
      have hu : i+1 ≤ u := (hs _ (h.pos _) _).mp (dvd_refl _)
      have hle : a u ≤ a (i+1) := Nat.le_of_dvd (h.pos _) ((hs _ (h.pos _) u).mpr le_rfl)
      have he := le_antisymm hle (h.mono hu)
      have hn : ¬a (u+1) ∣ a (i+1) := fun e =>
        (Nat.not_succ_le_self u) ((hs _ (h.pos _) _).mp e)
      have hu' := lt_of_le_of_ne (h.mono (Nat.le_succ u)) (fun e => hn ((e.symm.trans he) ▸ dvd_refl _))
      refine ⟨u,by omega,hu',?_⟩
      rw [he,← ht]
      exact (pr _ ei).symm
    · exact ⟨i,hi,ei,ht⟩
  obtain ⟨r,hr⟩ := Sparse.noProg sp s.two (h.pos (u+1))
  refine hr (a u) (fun j _ => ?_)
  obtain ⟨h₁,h₂⟩ := h.step hs u eu hm hu j
  simpa only [h₁,h₂] using ne

end DivTower

theorem Same.no_div [Plus M] (s : Same k M) {P : ℕ → Prop}
    (hP : D M P) (hpos : ∀ n, P n → 0 < n)
    (hd : D M (fun x : ℕ × ℕ => P x.1 ∧ x.1 ∣ x.2)) :
    ∃ B, ∀ n, P n → n ≤ B := by
  classical
  by_contra! ub
  let F (n : ℕ) := (Finset.range n).filter P
  let a (n : ℕ) := (F n).lcm id
  have hdv (i x : ℕ) : a i ∣ x ↔ ∀ d : ℕ, d < i → P d → d ∣ x := by
    simp only [a,Finset.lcm_dvd_iff,F,Finset.mem_filter,Finset.mem_range,id_eq,and_imp]
  have hp (i : ℕ) : 0 < a i := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
    fun d he => (hpos d (Finset.mem_filter.mp he).2).ne')
  have q : D M (fun x : ℕ × ℕ => a x.1 ∣ x.2) := by
    have H : D M (fun x : ℕ × ℕ => ∀ d : ℕ, d < x.1 → P d → P d ∧ d ∣ x.2) := by
      apply D.allNat
      exact (D.var.snd.lt D.var.fst.fst).imp ((hP.comp D.var.snd).imp
        (hd.comp (D.var.snd.pair D.var.fst.snd)))
    exact H.congr fun x => by simp only [hdv]; exact ⟨fun f d l hp => (f d l hp).2, fun f d l hp => ⟨hp,f d l hp⟩⟩
  have ha : D M a := by
    apply D.graph
    have h : D M (fun x : ℕ × ℕ => (0 < x.2 ∧ a x.1 ∣ x.2) ∧
        ∀ y, 0 < y ∧ a x.1 ∣ y → x.2 ≤ y) := by
      apply D.and ((D.zero.lt D.var.snd).and q)
      apply D.allNat
      exact ((D.zero.lt D.var.snd).and (q.comp (D.var.fst.fst.pair D.var.snd))).imp
        (D.var.fst.snd.le D.var.snd)
    refine h.congr fun x => ?_
    constructor
    · rintro ⟨⟨hx,hx'⟩,g⟩
      exact le_antisymm (Nat.le_of_dvd hx hx') (g _ ⟨hp _,dvd_refl _⟩)
    · intro he
      rw [←he]
      exact ⟨⟨hp _,dvd_refl _⟩,fun _ hy => Nat.le_of_dvd hy.1 hy.2⟩
  have tower : DivTower M a := by
    refine ⟨by simp [a,F],hp,?_,?_,ha,q⟩
    · intro i j hij
      exact (hdv i _).mpr fun d hi he =>
        (hdv j _).mp (dvd_refl _) d (hi.trans_le hij) he
    · intro x
      obtain ⟨d,he,hx⟩ := ub x
      exact ⟨d+1,hx.trans_le (Nat.le_of_dvd (hp _) ((hdv (d+1) _).mp (dvd_refl _)
        d (Nat.lt_succ_self _) he))⟩
  exact tower.impossible s

def WordPeriod (w : ℕ → Prop) (n d : ℕ) : Prop :=
  ∀ i : ℕ, i+d < n → (w i ↔ w (i+d))

def LeastPeriod (w : ℕ → Prop) (n d : ℕ) : Prop :=
  0 < d ∧ WordPeriod w n d ∧ ∀ s, 0 < s → WordPeriod w n s → d ≤ s

theorem WordPeriod.mul {w : ℕ → Prop} {n d : ℕ} (h : WordPeriod w n d) (q : ℕ) :
    WordPeriod w n (d*q) := by
  induction q with
  | zero => simp [WordPeriod]
  | succ q ih =>
    intro i hi
    rw [Nat.mul_succ,← Nat.add_assoc] at hi ⊢
    exact (ih i (by omega)).trans (h _ hi)

theorem WordPeriod.rem {w : ℕ → Prop} {n d : ℕ} (h : WordPeriod w n d)
    {i : ℕ} (hi : i < n) : w (i % d) ↔ w i := by
  have e := h.mul (i/d) (i%d)
  rw [Nat.mod_add_div] at e
  exact e hi

theorem LeastPeriod.dvd {w : ℕ → Prop} {n d t : ℕ} (h : LeastPeriod w n d)
    (g : WordPeriod w n t) (hl : d+t ≤ n) : d ∣ t := by
  have lt := Nat.mod_lt t h.1
  have hh : WordPeriod w n (t%d) := by
    intro i hi
    have e := g (i%d) (by have := Nat.mod_lt i h.1; omega)
    have h' := h.2.1.rem (i := i%d+t) (by have := Nat.mod_lt i h.1; omega)
    have u := h.2.1.rem hi
    rw [Nat.mod_add_mod] at h'
    rw [Nat.add_mod_mod] at u
    exact (h.2.1.rem (i := i) (by omega)).symm.trans (e.trans (h'.symm.trans u))
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  exact lt.not_ge (h.2.2 _ (Nat.pos_of_ne_zero hn) hh)

class Quant (Y : Type) [Domain Y] : Prop where
  ex : ∀ {M : Model} [Plus M] {X : Type} [Domain X] {p : X → Y → Prop},
      D M (fun a : X × Y => p a.1 a.2) → D M (fun x => ∃ y, p x y)

instance : Quant ℕ where ex := D.existsNat

instance {I : Type} [Finite I] : Quant (I → ℕ) where ex := D.existsVec

instance {Y Z : Type} [Domain Y] [Domain Z] [Quant Y] [Quant Z] :
    Quant (Y × Z) where
  ex := by
    intro M _ X _ p h
    have g : D M (fun x : X => ∃ y : Y, ∃ z : Z, p x (y,z)) := by
      apply Quant.ex
      apply Quant.ex
      exact h.comp (D.var.fst.fst.pair (D.var.fst.snd.pair D.var.snd))
    exact g.congr fun _ => by simp

theorem D.allQ {X Y : Type} [Domain X] [Domain Y] [Quant Y] [Plus M] {p : X → Y → Prop}
    (hp : D M (fun a : X × Y => p a.1 a.2)) :
    D M (fun x => ∀ y, p x y) :=
  (Quant.ex (p := fun x n => ¬p x n) hp.not).not.congr fun _ => by simp

section
variable {A X : Type} [Domain A] [Domain X] [Plus M]
variable {W : A → ℕ → Prop}

theorem D.word (hw : D M (fun a : A × ℕ => W a.1 a.2)) {f : X → A}
    {n d : X → ℕ} (hf : D M f) (hn : D M n) (hd : D M d) :
    D M (fun x => WordPeriod (W (f x)) (n x) (d x)) := by
  apply D.allNat
  have g : D M (fun u : X × ℕ => u.2+d u.1) := var.snd.add (hd.comp var.fst)
  exact (g.lt (hn.comp var.fst)).imp
    ((hw.comp ((hf.comp var.fst).pair var.snd)).iff (hw.comp ((hf.comp var.fst).pair g)))

theorem D.leastPeriod (hw : D M (fun a : A × ℕ => W a.1 a.2)) {f : X → A}
    {n d : X → ℕ} (hf : D M f) (hn : D M n) (hd : D M d) :
    D M (fun x => LeastPeriod (W (f x)) (n x) (d x)) := by
  apply and (zero.lt hd)
  apply and (word hw hf hn hd)
  apply allNat
  exact (zero.lt var.snd).imp
    ((word hw (hf.comp var.fst) (hn.comp var.fst) var.snd).imp ((hd.comp var.fst).le var.snd))

def LongPer (W : A → ℕ → Prop) (d : ℕ) : Prop :=
  ∀ b : ℕ, ∃ a : A, ∃ n : ℕ, b ≤ n ∧ LeastPeriod (W a) n d

theorem Same.per_bound [Quant A] (s : Same k M)
    (hw : D M (fun a : A × ℕ => W a.1 a.2)) :
    ∃ B, ∀ d, LongPer W d → d ≤ B := by
  have hl : D M (LongPer W) := by
    apply D.allNat
    apply Quant.ex
    apply D.existsNat
    exact (D.var.fst.fst.snd.le D.var.snd).and
      (D.leastPeriod hw D.var.fst.snd D.var.snd D.var.fst.fst.fst)
  apply s.no_div hl
  · intro d hd
    obtain ⟨_,_,_,h⟩ := hd 0
    exact h.1
  have jp : D M (fun a : ℕ × ℕ => ∃ x : A, ∃ n : ℕ, a.1+a.2 ≤ n ∧
      LeastPeriod (W x) n a.1 ∧ WordPeriod (W x) n a.2) := by
    apply Quant.ex
    apply D.existsNat
    exact ((D.var.fst.fst.fst.add D.var.fst.fst.snd).le D.var.snd).and
      ((D.leastPeriod hw D.var.fst.snd D.var.snd D.var.fst.fst.fst).and
        (D.word hw D.var.fst.snd D.var.snd D.var.fst.fst.snd))
  refine ((hl.comp D.var.fst).and jp).congr fun a => and_congr_right fun ha => ?_
  constructor
  · rintro ⟨x,n,h,hx,ht⟩
    exact hx.dvd ht h
  · rintro ⟨r,e⟩
    obtain ⟨x,n,h,hx⟩ := ha (a.1+a.2)
    exact ⟨x,n,h,hx,by rw [e]; exact hx.2.1.mul r⟩

end

theorem bounded_words {A : Type} {W : A → ℕ → Prop} {B : ℕ}
    (hb : ∀ d, LongPer W d → d ≤ B) (m : ℕ) (hm : 0 < m) :
    ∃ N, ∀ a n, N ≤ n → WordPeriod (W a) n m → WordPeriod (W a) n B.factorial := by
  classical
  have e : ∀ d, ∃ N, ∀ a n, N ≤ n → LeastPeriod (W a) n d → d ≤ B := by
    intro d
    by_cases h : LongPer W d
    · exact ⟨0,fun _ _ _ _ => hb _ h⟩
    unfold LongPer at h
    push Not at h
    obtain ⟨N,hN⟩ := h
    exact ⟨N,fun a n hn h => False.elim (hN a n hn h)⟩
  choose N hN using e
  refine ⟨(Finset.range (m+1)).sup N,fun a n hn h => ?_⟩
  have hx : ∃ d, 0 < d ∧ WordPeriod (W a) n d := ⟨m,hm,h⟩
  let d := Nat.find hx
  have hd : LeastPeriod (W a) n d :=
    ⟨(Nat.find_spec hx).1,(Nat.find_spec hx).2,fun t ht he => Nat.find_min' hx ⟨ht,he⟩⟩
  have hd' : d ≤ m := hd.2.2 m hm h
  have hl : N d ≤ n :=
    (Finset.le_sup (f := N) (Finset.mem_range.mpr (by omega : d < m+1))).trans hn
  obtain ⟨t,ht⟩ := Nat.dvd_factorial hd.1 (hN _ a n hl hd)
  rw [ht]
  exact hd.2.1.mul t

theorem Same.uniform [Plus M] (s : Same k M)
    {A : Type} [Domain A] [Quant A] {W : A → ℕ → Prop}
    (hc : ∀ a : A, D M (fun _ : ℕ => a))
    (hw : D M (fun v : A × ℕ => W v.1 v.2)) :
    ∃ m : ℕ, 0 < m ∧ ∀ a, Changes k (W a) m := by
  let U (a : A × ℕ) (i : ℕ) := W a.1 (a.2+i)
  have hu : D M (fun v : (A × ℕ) × ℕ => U v.1 v.2) :=
    hw.comp (D.var.fst.fst.pair (D.var.fst.snd.add D.var.snd))
  obtain ⟨B,hb⟩ := s.per_bound (W := U) hu
  refine ⟨B.factorial,Nat.factorial_pos _,fun a => ?_⟩
  have hw' : D M (W a) := by
    exact hw.comp ((hc a).pair D.var)
  obtain ⟨m,hm,h⟩ := (s.unary hw').change
  obtain ⟨N,hN⟩ := bounded_words hb m hm
  let r := N+B.factorial+1
  have g : Sparse k (fun x => ∃ i ∈ Finset.range r, ¬(W a (x+i) ↔ W a (x+i+m))) :=
    Sparse.bi (P := fun i x => ¬(W a (x+i) ↔ W a (x+i+m)))
      _ (fun i _ => Sparse.shift h i)
  refine g.mono fun x hx => ?_
  by_contra hext
  have e : WordPeriod (U (a,x)) r m := by
    intro i hi
    change W a (x+i) ↔ W a (x+(i+m))
    rw [← Nat.add_assoc]
    by_contra hn
    exact hext ⟨i,Finset.mem_range.mpr (by omega),hn⟩
  have eq := hN (a,x) r (by unfold r; omega) e 0 (by unfold r; omega)
  exact hx (by simpa [U] using eq)

class Named (X : Type) [Domain X] : Prop where
  const : ∀ {M : Model} [Plus M] {Y : Type} [Domain Y] (x : X), D M (fun _ : Y => x)

theorem D.const [Plus M] {X Y : Type} [Domain X] [Domain Y] [Named X] (x : X) :
    D M (fun _ : Y => x) := Named.const x

instance : Named ℕ where const := D.nat

instance {X Y : Type} [Domain X] [Domain Y] [Named X] [Named Y] : Named (X × Y) where
  const x := (D.const x.1).pair (D.const x.2)

instance {X I : Type} [Domain X] [Named X] : Named (I → X) where
  const x := D.vec fun i => D.const (x i)

theorem not_sparse_iff {p : ℕ → Prop} {m : ℕ}
    (hk : 2 ≤ k) (hm : 0 < m) (h : Changes k p m) :
    ¬Sparse k p ↔ ∀ r : ℕ, ∃ x : ℕ, ∀ i : ℕ, i < r → p (x+m*i) := by
  constructor
  · intro he r
    have hh : Sparse k (fun n => ∃ i ∈ Finset.range r, ¬(p (n+m*i) ↔ p (n+m*i+m))) :=
      Sparse.bi (P := fun i n => ¬(p (n+m*i) ↔ p (n+m*i+m)))
        _ fun i _ => Sparse.shift h (m*i)
    obtain ⟨x,hx,hs⟩ := hh.pick he
    refine ⟨x,fun i => ?_⟩
    induction i with
    | zero => simp [hx]
    | succ i ih =>
      intro hi
      have hi' : i < r := by omega
      have eq : p (x+m*i) ↔ p (x+m*i+m) := by
        by_contra e
        exact hs ⟨i,Finset.mem_range.mpr hi',e⟩
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact eq.mp (ih hi')
  · intro e h'
    obtain ⟨r,hr⟩ := h'.noProg hk hm
    obtain ⟨x,hx⟩ := e r
    exact hr x hx

theorem Same.nonSparse [Plus M] (s : Same k M)
    {A : Type} [Domain A] [Quant A] [Named A] {W : A → ℕ → Prop}
    (hw : D M (fun v : A × ℕ => W v.1 v.2)) :
    D M (fun a => ¬Sparse k (W a)) := by
  obtain ⟨m,hm,h⟩ := s.uniform (W := W) D.const hw
  have hh : D M (fun a => ∀ r : ℕ, ∃ x : ℕ, ∀ i : ℕ, i < r → W a (x+m*i)) := by
    apply D.allNat
    apply D.existsNat
    apply D.allNat
    exact (D.var.snd.lt D.var.fst.fst.snd).imp
      (hw.comp (D.var.fst.fst.fst.pair (D.var.fst.snd.add (D.mul m D.var.snd))))
  exact hh.congr fun a => (not_sparse_iff s.two hm (h a)).symm

/-- A directed jump at a proposed step. -/
def Jump {A : Type} (f : A → ℕ → ℕ) (rev : Bool) (a : A) (m t x : ℕ) : Prop :=
  if rev then f a (x+m) + t < f a x else f a x + t < f a (x+m)

theorem Jump.accum {A : Type} {f : A → ℕ → ℕ} {rev : Bool} {a : A} {m t x n : ℕ}
    (h : ∀ i : ℕ, i < n → Jump f rev a m t (x+m*i)) :
    n*t ≤ f a x + f a (x+m*n) := by
  suffices if rev then f a (x+m*n) + n*t ≤ f a x else f a x + n*t ≤ f a (x+m*n) by
    split at this <;> omega
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun i hi => h i (by omega))
    have hn := h n (by omega)
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.succ_mul]
    cases rev <;> simp [Jump] at hi hn ⊢ <;> omega

section
variable {A : Type} [Domain A] [Quant A] [Named A] [Plus M] {f : A → ℕ → ℕ}

omit [Quant A] [Named A] in
theorem D.jump {X : Type} [Domain X] (hf : D M (fun v : A × ℕ => f v.1 v.2))
    (rev : Bool) {a : X → A} {m t x : X → ℕ} (ha : D M a) (hm : D M m)
    (ht : D M t) (hx : D M x) : D M (fun v => Jump f rev (a v) (m v) (t v) (x v)) := by
  have u := hf.comp (ha.pair hx)
  have v := hf.comp (ha.pair (hx.add hm))
  cases rev
  · exact (u.add ht).lt v
  · exact (v.add ht).lt u

omit [Named A] in
theorem Same.block_jump (s : Same k M) (hf : D M (fun v : A × ℕ => f v.1 v.2))
    (rev : Bool) (m : ℕ) :
    ∃ t : ℕ, ¬∃ (a : A) (x : ℕ), ∀ i : ℕ, i < t → Jump f rev a m t (x+m*i) := by
  let Q (t y : ℕ) := ∃ (a : A) (x : ℕ), f a x + f a (x+m*t) = y ∧
    ∀ i : ℕ, i < t → Jump f rev a m t (x+m*i)
  have hq : D M (fun v : ℕ × ℕ => Q v.1 v.2) := by
    apply Quant.ex
    apply D.existsNat
    apply D.and
    · exact ((hf.comp (D.var.fst.snd.pair D.var.snd)).add
        (hf.comp (D.var.fst.snd.pair (D.var.snd.add
          (D.mul m D.var.fst.fst.fst))))).eq D.var.fst.fst.snd
    · apply D.allNat
      exact (D.var.snd.lt D.var.fst.fst.fst.fst).imp
        (D.jump hf rev D.var.fst.fst.snd (D.nat m) D.var.fst.fst.fst.fst
          (D.var.fst.snd.add (D.mul m D.var.snd)))
  by_contra h
  have ex : ∀ t, ∃ y, Q t y := by
    intro t
    obtain ⟨a,x,hx⟩ := not_not.mp (not_exists.mp h t)
    exact ⟨_,a,x,rfl,hx⟩
  obtain ⟨g,hg,spec⟩ := hq.leastNat ex
  obtain ⟨C,hC⟩ := s.linear hg
  let r := 2*C+2
  obtain ⟨a,x,he,hh⟩ := (spec r).1
  have h1 := (Jump.accum hh).trans (he.le.trans (hC r))
  unfold r at h1
  simp only [two_mul,add_mul,mul_add,mul_one,mul_two] at h1
  omega

theorem Same.jump_step (s : Same k M) (hf : D M (fun v : A × ℕ => f v.1 v.2))
    (rev : Bool) : ∃ l : ℕ, 0 < l ∧ ∀ m : ℕ, l ∣ m → 0 < m →
      ∃ t : ℕ, ∀ a, Sparse k (Jump f rev a m t) := by
  let W := fun (p : (A × ℕ) × ℕ) => Jump f rev p.1.1 p.1.2 p.2
  have hw : D M (fun v : ((A × ℕ) × ℕ) × ℕ => W v.1 v.2) :=
    D.jump hf rev D.var.fst.fst.fst D.var.fst.fst.snd D.var.fst.snd D.var.snd
  obtain ⟨l,hl,h⟩ := s.uniform (W := W) D.const hw
  refine ⟨l,hl,fun m hm hm' => ?_⟩
  obtain ⟨t,ht⟩ := s.block_jump (f := f) hf rev m
  refine ⟨t,fun a => ?_⟩
  by_contra he
  have hc : Changes k (Jump f rev a m t) m := change_dvd (h ((a,m),t)) hm
  obtain ⟨x,hx⟩ := (not_sparse_iff s.two hm' hc).mp he t
  exact ht ⟨a,x,hx⟩

end

def Moves (k : ℕ) {A : Type} (f : A → ℕ → ℕ) (m t : ℕ) : Prop :=
  ∀ a : A, Sparse k (fun x => ¬(f a (x+m) ≤ f a x + t ∧ f a x ≤ f a (x+m) + t))

section
variable {A : Type} [Domain A] [Quant A] [Named A] [Plus M] {f : A → ℕ → ℕ}

theorem Same.slow (s : Same k M) (hf : D M (fun v : A × ℕ => f v.1 v.2)) :
    ∃ l : ℕ, 0 < l ∧ ∀ m : ℕ, l ∣ m → 0 < m → ∃ t : ℕ, Moves k f m t := by
  obtain ⟨i,hi,h⟩ := s.jump_step (f := f) hf false
  obtain ⟨j,hj,g⟩ := s.jump_step (f := f) hf true
  refine ⟨i*j,mul_pos hi hj,fun m hm hpos => ?_⟩
  obtain ⟨t,ht⟩ := h m ((dvd_mul_right _ _).trans hm) hpos
  obtain ⟨u,hu⟩ := g m ((dvd_mul_left _ _).trans hm) hpos
  refine ⟨t+u,fun a => ((ht a).join (hu a)).mono fun x hx => ?_⟩
  simp only [Jump, Bool.false_eq_true, ite_false, ite_true]
  omega

theorem Same.slowPower (s : Same k M) (hf : D M (fun v : A × ℕ => f v.1 v.2))
    (hp : ∀ a x, Power k (f a x)) :
    ∃ l : ℕ, 0 < l ∧ ∀ m : ℕ, l ∣ m → 0 < m →
      ∀ a, Sparse k (fun x => f a x ≠ f a (x+m)) := by
  obtain ⟨i,hi,h⟩ := s.slow (f := f) hf
  let W (p : A × ℕ) (x : ℕ) := f p.1 x = p.2
  have hw : D M (fun v : (A × ℕ) × ℕ => W v.1 v.2) :=
    (hf.comp (D.var.fst.fst.pair D.var.snd)).eq D.var.fst.snd
  obtain ⟨j,hj,g⟩ := s.uniform (W := W) D.const hw
  refine ⟨i*j,mul_pos hi hj,fun m hm hpos a => ?_⟩
  obtain ⟨t,ht⟩ := h m ((dvd_mul_right _ _).trans hm) hpos
  have hh (b : ℕ) : Changes k (W (a,b)) m :=
    change_dvd (g (a,b)) ((dvd_mul_left _ _).trans hm)
  have hfin := Sparse.bi (k := k)
    (P := fun b x => ¬(f a x = b ↔ f a (x+m) = b))
    (Finset.range (2*t+1)) (fun b _ => hh b)
  refine ((ht a).join hfin).mono fun x hx => ?_
  by_cases hw' : f a (x+m) ≤ f a x+t ∧ f a x ≤ f a (x+m)+t
  · have gap (a b : ℕ) (ha : Power k a) (hb : Power k b) (e : a < b) : a+a ≤ b := by
      have hk := s.two
      obtain ⟨r,rfl⟩ := ha
      obtain ⟨l,rfl⟩ := hb
      have hr : r < l := by
        by_contra! h'
        exact e.not_ge (Nat.pow_le_pow_right (by omega) h')
      calc
        _ = k^r*2 := by omega
        _ ≤ k^r*k := Nat.mul_le_mul_left _ hk
        _ = _ := (pow_succ k r).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hr
    have h₁ := gap _ _ (hp a x) (hp a (x+m))
    have h₂ := gap _ _ (hp a (x+m)) (hp a x)
    exact Or.inr ⟨f a x,Finset.mem_range.mpr (by omega),fun e => hx (e.mp rfl).symm⟩
  · exact Or.inl hw'

end

instance : Domain ℤ where
  plot M _ _ x := plot M (fun v => (x v).toNat) ∧ plot M (fun v => (-(x v)).toNat)
  pull M _ _ _ _ i _ h := ⟨pull M i h.1,pull M i h.2⟩

instance : Named ℤ where
  const z := fun _ _ v h => ⟨D.nat z.toNat v h,D.nat (-z).toNat v h⟩

namespace D

variable {X Y : Type} [Domain X] [Domain Y]

theorem point {p : Prop} : D M (fun _ : X => p) := by
  intro I _ x hx
  change (∅ : Set ℕ).Definable M.lang {v : I → ℕ | p}
  by_cases hp : p
  · simp [hp]
  · simp [hp]

theorem fix {f g : X → Y} (h : D M f) (he : ∀ x, f x = g x) : D M g :=
  (funext he : f = g) ▸ h

theorem natPos {f : X → ℤ} (h : D M f) : D M (fun x => (f x).toNat) :=
  fun _ _ a ha => (h a ha).1

theorem natNeg {f : X → ℤ} (h : D M f) : D M (fun x => (-f x).toNat) :=
  fun _ _ a ha => (h a ha).2

theorem byParts {f : X → ℤ} (hp : D M (fun x => (f x).toNat))
    (hn : D M (fun x => (-f x).toNat)) : D M f :=
  fun _ _ a ha => ⟨hp a ha,hn a ha⟩

theorem negZ {f : X → ℤ} (h : D M f) : D M (fun x => -f x) :=
  byParts h.natNeg (h.natPos.fix (fun _ => by simp))

variable [Plus M]

theorem sub {f g : X → ℕ} (hf : D M f) (hg : D M g) :
    D M (fun x => f x - g x) := by
  apply graph
  have h : D M (fun a : X × ℕ => (f a.1 ≤ g a.1 ∧ a.2 = 0) ∨ g a.1 + a.2 = f a.1) :=
    (((hf.le hg).comp var.fst).and (var.snd.eq zero)).or
      (((hg.comp var.fst).add var.snd).eq (hf.comp var.fst))
  exact h.congr fun _ => by omega

theorem diff {f g : X → ℕ} (hf : D M f) (hg : D M g) :
    D M (fun x => (f x : ℤ) - (g x : ℤ)) :=
  byParts ((hf.sub hg).fix fun _ => by omega) ((hg.sub hf).fix fun _ => by omega)

theorem cast {f : X → ℕ} (hf : D M f) : D M (fun x => (f x : ℤ)) :=
  (hf.diff zero).fix fun _ => by simp

theorem addZ {f g : X → ℤ} (hf : D M f) (hg : D M g) :
    D M (fun x => f x + g x) :=
  ((hf.natPos.add hg.natPos).diff (hf.natNeg.add hg.natNeg)).fix fun _ => by omega

theorem subZ {f g : X → ℤ} (hf : D M f) (hg : D M g) :
    D M (fun x => f x - g x) :=
  (hf.addZ hg.negZ).fix fun _ => by omega

theorem mulNZ (c : ℤ) {f : X → ℕ} (hf : D M f) : D M (fun x => c * f x) := by
  have h := (mul c.toNat hf).diff (mul (-c).toNat hf)
  refine h.fix fun x => ?_
  simp only [Nat.cast_mul,← sub_mul]
  congr 1
  omega

theorem mulZ (c : ℤ) {f : X → ℤ} (hf : D M f) : D M (fun x => c * f x) := by
  refine ((mulNZ c hf.natPos).subZ (mulNZ c hf.natNeg)).fix fun x => ?_
  rw [← mul_sub]
  congr 1
  omega

theorem leZ {f g : X → ℤ} (hf : D M f) (hg : D M g) :
    D M (fun x => f x ≤ g x) :=
  ((hf.subZ hg).natPos.eq zero).congr fun _ => by omega

theorem eqZ {f g : X → ℤ} (hf : D M f) (hg : D M g) :
    D M (fun x => f x = g x) :=
  ((hf.leZ hg).and (hg.leZ hf)).congr fun _ => le_antisymm_iff.symm

theorem absZ {f : X → ℤ} (hf : D M f) : D M (fun x => (f x).natAbs) :=
  (hf.natPos.add hf.natNeg).fix fun _ => by omega

omit [Plus M] in
theorem iteZ {f g : X → ℤ} {p : X → Prop} [DecidablePred p]
    (hp : D M p) (hf : D M f) (hg : D M g) :
    D M (fun x => if p x then f x else g x) :=
  byParts ((hp.iteNat hf.natPos hg.natPos).fix fun _ => by split <;> rfl)
    ((hp.iteNat hf.natNeg hg.natNeg).fix fun _ => by split <;> rfl)

end D

theorem Quant.ofOnto {X Y : Type} [Domain X] [Domain Y] [Quant X]
    (f : X → Y) (df : ∀ {M : Model} [Plus M], D M f) (hf : Function.Surjective f) :
    Quant Y := by
  constructor
  intro M _ Z _ p hp
  have h : D M (fun z => ∃ x, p z (f x)) :=
    Quant.ex (hp.comp (D.var.fst.pair (df.comp D.var.snd)))
  exact h.congr fun _ => hf.exists.symm

instance : Quant ℤ := Quant.ofOnto (fun p : ℕ × ℕ => (p.1:ℤ)-p.2)
  (fun {_} [_] => D.var.fst.diff D.var.snd)
  (fun z => ⟨(z.toNat,(-z).toNat),by dsimp;omega⟩)

instance {I : Type} [Finite I] : Quant (I → ℤ) :=
  Quant.ofOnto (fun p : (I → ℕ) × (I → ℕ) => fun i => (p.1 i : ℤ)-p.2 i)
    (fun {_} [_] => D.vec fun i => (D.var.fst.coord i).diff (D.var.snd.coord i))
    (fun z => ⟨(fun i => (z i).toNat,fun i => (-(z i)).toNat),by ext i;dsimp;omega⟩)

namespace D
variable {X Y I : Type} [Domain X] [Domain Y]

theorem exFin [Finite I] {p : X → I → Prop}
    (h : ∀ i, D M (fun x => p x i)) : D M (fun x => ∃ i, p x i) :=
  (allFin (p := fun x i => ¬p x i) (fun i => (h i).not)).not.congr fun _ => by simp

theorem andFin {p : X → I → Prop} (s : Finset I)
    (h : ∀ i ∈ s, D M (fun x => p x i)) :
    D M (fun x => ∀ i ∈ s, p x i) :=
  (allFin (p := fun x (i : s) => p x i) (fun i => h i i.property)).congr fun _ => by simp

theorem orFin {p : X → I → Prop} (s : Finset I)
    (h : ∀ i ∈ s, D M (fun x => p x i)) :
    D M (fun x => ∃ i ∈ s, p x i) :=
  (exFin (p := fun x (i : s) => p x i) (fun i => h i i.property)).congr fun _ => by simp

variable [Plus M]

theorem sumZ {p : X → I → ℤ} (s : Finset I)
    (h : ∀ i ∈ s, D M (fun x => p x i)) :
    D M (fun x => ∑ i ∈ s, p x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s e ih =>
    simp only [Finset.sum_insert e]
    exact (h i (by simp)).addZ (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem graphZ {f : X → ℤ} (h : D M (fun x : X × ℤ => f x.1 = x.2)) :
    D M f := by
  apply byParts
  · apply graph
    have H : D M (fun a : X × ℕ => ∃ z : ℤ, f a.1 = z ∧ z.toNat = a.2) := by
      apply Quant.ex
      exact (h.comp (var.fst.fst.pair var.snd)).and (var.snd.natPos.eq var.fst.snd)
    exact H.congr fun _ => by simp
  · apply graph
    have H : D M (fun a : X × ℕ => ∃ z : ℤ, f a.1 = z ∧ (-z).toNat = a.2) := by
      apply Quant.ex
      exact (h.comp (var.fst.fst.pair var.snd)).and (var.snd.natNeg.eq var.fst.snd)
    exact H.congr fun _ => by simp

end D

namespace D
variable [Plus M] {X I J : Type} [Domain X] [Finite I] [Finite J]

theorem pickNatVec {p : X → (I → ℕ) → Prop} (hp : D M (fun a : X × (I → ℕ) => p a.1 a.2))
    (he : ∀ x, ∃ y, p x y) : ∃ f, D M f ∧ ∀ x, p x (f x) := by
  classical
  have claim (s : Finset I) : ∃ f : X → I → ℕ, D M f ∧
      ∀ x, ∃ y, p x y ∧ ∀ i ∈ s, f x i = y i := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨_,const (Y := X) (fun _ : I => (0:ℕ)),fun x => ?_⟩
      obtain ⟨y,hy⟩ := he x
      exact ⟨y,hy,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨f,hf,hg⟩ := ih
      let Q (x : X) (u : ℕ) := ∃ y, p x y ∧ (∀ j ∈ s, f x j = y j) ∧ u = y i
      have hq : D M (fun a : X × ℕ => Q a.1 a.2) := by
        apply existsVec
        apply and (hp.comp (var.fst.fst.pair var.snd))
        apply and _ (var.fst.snd.eq (var.snd.coord i))
        apply andFin
        intro j _
        exact ((hf.comp var.fst.fst).coord j).eq (var.snd.coord j)
      have ex : ∀ x, ∃ u, Q x u := by
        intro x
        obtain ⟨y,hy,hs⟩ := hg x
        exact ⟨y i,y,hy,hs,rfl⟩
      obtain ⟨g,hg',spec⟩ := hq.leastNat ex
      refine ⟨fun x j => if j = i then g x else f x j,vec fun j => ?_,fun x => ?_⟩
      · by_cases h : j = i
        · simpa only [if_pos h] using hg'
        · simpa only [if_neg h] using hf.coord j
      · obtain ⟨y,hy,hs,hi⟩ := (spec x).1
        refine ⟨y,hy,fun j hj => ?_⟩
        dsimp only
        split
        · subst j; exact hi
        · exact hs j ((Finset.mem_insert.mp hj).resolve_left (by assumption))
  let _ := Fintype.ofFinite I
  obtain ⟨f,hf,g⟩ := claim Finset.univ
  refine ⟨f,hf,fun x => ?_⟩
  obtain ⟨y,hy,e⟩ := g x
  rwa [show f x = y from funext fun i => e i (Finset.mem_univ _)]

theorem pickBox {p : X → ((I → ℤ) × (J → ℕ)) → Prop}
    (hp : D M (fun a : X × ((I → ℤ) × (J → ℕ)) => p a.1 a.2))
    (he : ∀ x, ∃ y, p x y) : ∃ f, D M f ∧ ∀ x, p x (f x) := by
  let u (a : (I ⊕ I) ⊕ J → ℕ) : (I → ℤ) × (J → ℕ) :=
    (fun i => (a (.inl (.inl i)) : ℤ) - a (.inl (.inr i)),fun j => a (.inr j))
  have hu : D M u := pair
    (vec fun i => (var.coord (Sum.inl (Sum.inl i) : (I ⊕ I) ⊕ J)).diff (var.coord (Sum.inl (Sum.inr i) : (I ⊕ I) ⊕ J)))
    (vec fun j => var.coord (Sum.inr j : (I ⊕ I) ⊕ J))
  have e : ∀ x, ∃ a, p x (u a) := by
    intro x
    obtain ⟨⟨v,w⟩,h⟩ := he x
    let a := Sum.elim (Sum.elim (fun i => (v i).toNat) (fun i => (-(v i)).toNat)) w
    have e : u a = (v,w) := Prod.ext (by ext i; simp [u,a]) rfl
    exact ⟨a,by rwa [e]⟩
  obtain ⟨f,hf,h⟩ := pickNatVec (p := fun x a => p x (u a))
    (hp.comp (var.fst.pair (hu.comp var.snd))) e
  exact ⟨_,hu.comp hf,h⟩

end D

abbrev Space (I J : Type) := (I → ℤ) × (J → ℕ)
def PowVec {J : Type} (k : ℕ) (a : J → ℕ) := ∀ j, Power k (a j)
def InBox {I : Type} (r : ℕ) (x : I → ℤ) := ∀ i, (x i).natAbs ≤ r

section
variable {I J X : Type} [Domain X]

def shiftZ (x : Space I J) (v : I → ℤ) : Space I J := (x.1+v,x.2)

def LocalPer (P : Space I J → Prop) (B r : ℕ) (x : Space I J) : Prop :=
  ∃ v : I → ℤ, v ≠ 0 ∧ InBox B v ∧ ∀ t : I → ℤ, InBox r t →
    (P (shiftZ x t) ↔ P (shiftZ x (t+v)))

variable [Plus M]

theorem D.shiftZ {x : X → Space I J} {v : X → I → ℤ} (hx : D M x) (hv : D M v) :
    D M (fun a => OMA.S_arxiv_2610_26409.shiftZ (x a) (v a)) :=
  pair (vec fun i => (hx.fst.coord i).addZ (hv.coord i)) hx.snd

theorem D.addVec {x v : X → I → ℤ} (hx : D M x) (hv : D M v) :
    D M (fun a => x a + v a) := vec fun i => (hx.coord i).addZ (hv.coord i)

theorem D.inBox [Finite I] {r : X → ℕ} {x : X → I → ℤ} (hr : D M r) (hx : D M x) :
    D M (fun a => InBox (r a) (x a)) :=
  allFin fun i => (hx.coord i).absZ.le hr

theorem D.vnz [Finite I] {x : X → I → ℤ} (hx : D M x) :
    D M (fun a => x a ≠ 0) :=
  (allFin (p := fun a i => x a i = 0) fun i => (hx.coord i).eqZ (const _)).not.congr
    fun _ => not_congr (funext_iff.symm)

omit [Plus M] in
theorem D.powVec [Finite J] (hp : D M (Power k)) {x : X → J → ℕ} (hx : D M x) :
    D M (fun a => PowVec k (x a)) := allFin fun i => hp.comp (hx.coord i)

theorem D.loc [Finite I] {P : Space I J → Prop} (hP : D M P)
    {B r : X → ℕ} {x : X → Space I J} (hB : D M B) (hr : D M r) (hx : D M x) :
    D M (fun a => LocalPer P (B a) (r a) (x a)) := by
  apply Quant.ex
  apply and var.snd.vnz
  apply and (inBox (hB.comp var.fst) var.snd)
  apply allQ
  apply imp (inBox (hr.comp var.fst.fst) var.snd)
  exact (hP.comp ((hx.comp var.fst.fst).shiftZ var.snd)).iff
    (hP.comp ((hx.comp var.fst.fst).shiftZ (var.snd.addVec var.fst.snd)))

end

section
variable {I J : Type} [Finite I] [Finite J]

theorem Sparse.fam {p : I → ℕ → Prop} (h : ∀ i, Sparse k (p i)) :
    Sparse k (fun x => ∃ i, p i x) := by
  let _ := Fintype.ofFinite I
  simpa using (Sparse.bi (P := p) Finset.univ (fun i _ => h i))

theorem commonStep {P : I → ℕ → Prop}
    (h : ∀ i, ∃ l : ℕ, 0 < l ∧ ∀ m : ℕ, l ∣ m → 0 < m → P i m) :
    ∃ l : ℕ, 0 < l ∧ ∀ m : ℕ, l ∣ m → 0 < m → ∀ i, P i m := by
  classical
  let _ := Fintype.ofFinite I
  choose a ha f using h
  exact ⟨∏ i, a i,Finset.prod_pos fun i _ => ha i,fun m hm hp i =>
    f i m ((Finset.dvd_prod_of_mem a (Finset.mem_univ i)).trans hm) hp⟩

variable [Plus M]

theorem Same.slowZ (s : Same k M) {z : ℕ → ℕ → ℤ}
    (hz : D M (fun p : ℕ × ℕ => z p.1 p.2)) :
    ∃ l : ℕ, 0 < l ∧ ∀ m : ℕ, l ∣ m → 0 < m →
      ∃ C : ℕ, ∀ b : ℕ, Sparse k (fun x => ¬(z b (x+m)-z b x).natAbs ≤ C) := by
  obtain ⟨a,ha,f⟩ := s.slow (f := fun b x => (z b x).toNat) hz.natPos
  obtain ⟨c,hc,g⟩ := s.slow (f := fun b x => (-(z b x)).toNat) hz.natNeg
  refine ⟨a*c,mul_pos ha hc,fun m hm hp => ?_⟩
  obtain ⟨u,hu⟩ := f m ((dvd_mul_right _ _).trans hm) hp
  obtain ⟨v,hv⟩ := g m ((dvd_mul_left _ _).trans hm) hp
  refine ⟨u+v,fun b => ((hu b).join (hv b)).mono fun x hx => ?_⟩
  dsimp only
  omega

theorem Same.slowBox (s : Same k M) {z : ℕ → ℕ → Space I J}
    (hz : D M (fun p : ℕ × ℕ => z p.1 p.2)) (hp : ∀ b x, PowVec k (z b x).2) :
    ∃ l : ℕ, 0 < l ∧ ∀ m : ℕ, l ∣ m → 0 < m →
      ∃ C : ℕ, ∀ b, Sparse k (fun x => ¬(InBox C ((z b (x+m)).1-(z b x).1) ∧
        (z b (x+m)).2 = (z b x).2)) := by
  classical
  let _ := Fintype.ofFinite I
  have z1 (i : I) := s.slowZ (z := fun b x => (z b x).1 i) (hz.fst.coord i)
  have z2 (j : J) := s.slowPower (f := fun b x => (z b x).2 j) (hz.snd.coord j)
    (fun b x => hp b x j)
  obtain ⟨a,ha,f⟩ := commonStep (P := fun i m => ∃ C : ℕ, ∀ b,
    Sparse k (fun x => ¬((z b (x+m)).1 i - (z b x).1 i).natAbs ≤ C)) z1
  obtain ⟨c,hc,g⟩ := commonStep (P := fun j m => ∀ b,
    Sparse k (fun x => (z b x).2 j ≠ (z b (x+m)).2 j)) z2
  refine ⟨a*c,mul_pos ha hc,fun m hm hpos => ?_⟩
  choose t ht using f m ((dvd_mul_right _ _).trans hm) hpos
  have hg := g m ((dvd_mul_left _ _).trans hm) hpos
  let T := Finset.univ.sup t
  refine ⟨T,fun b => ?_⟩
  have H1 := Sparse.fam (p := fun i x => ¬((z b (x+m)).1 i - (z b x).1 i).natAbs ≤ t i)
    (fun i => ht i b)
  have H2 := Sparse.fam (p := fun j x => (z b x).2 j ≠ (z b (x+m)).2 j) (fun j => hg j b)
  refine (H1.join H2).mono fun x hx => ?_
  by_contra! h
  apply hx
  refine ⟨fun i => ?_,funext fun j => (h.2 j).symm⟩
  exact (h.1 i).trans (Finset.le_sup (f := t) (Finset.mem_univ _))

end

def Missing {I J : Type} (k : ℕ) (P : Space I J → Prop) (i : I) (b r x : ℕ) : Prop :=
  ∃ z : Space I J, PowVec k z.2 ∧ (z.1 i).natAbs = x ∧ ¬LocalPer P b r z

section
variable {I J X : Type} [Finite I] [Finite J] [Domain X] [Plus M] {P : Space I J → Prop}

theorem Same.missing (s : Same k M) (hP : D M P) (i : I) {b r x : X → ℕ}
    (hb : D M b) (hr : D M r) (hx : D M x) :
    D M (fun a => Missing k P i (b a) (r a) (x a)) := by
  apply Quant.ex
  exact (s.power.powVec D.var.snd.snd).and ((((D.var.snd.fst.coord i).absZ).eq
    (hx.comp D.var.fst)).and (hP.loc (hb.comp D.var.fst) (hr.comp D.var.fst) D.var.snd).not)

theorem Same.badSelect (s : Same k M) (hP : D M P) (i : I)
    (h : ∀ b, ∃ r, ¬Sparse k (Missing k P i b r)) :
    ∃ (r : ℕ → ℕ) (z : ℕ → ℕ → Space I J), D M r ∧ D M (fun a : ℕ × ℕ => z a.1 a.2) ∧
      (∀ b x, PowVec k (z b x).2) ∧ (∀ b, ¬Sparse k (Missing k P i b (r b))) ∧
      ∀ b x, Missing k P i b (r b) x →
        ((z b x).1 i).natAbs = x ∧ ¬LocalPer P b (r b) (z b x) := by
  have hQ : D M (fun p : ℕ × ℕ => ¬Sparse k (Missing k P i p.1 p.2)) :=
    s.nonSparse (W := fun p : ℕ × ℕ => Missing k P i p.1 p.2)
      (s.missing hP i D.var.fst.fst D.var.fst.snd D.var.snd)
  obtain ⟨r,hr,hgood⟩ := hQ.leastNat h
  let Q (p : ℕ × ℕ) (z : Space I J) := PowVec k z.2 ∧
    (Missing k P i p.1 (r p.1) p.2 → (z.1 i).natAbs = p.2 ∧ ¬LocalPer P p.1 (r p.1) z)
  have dQ : D M (fun p : (ℕ × ℕ) × Space I J => Q p.1 p.2) := by
    apply D.and (s.power.powVec D.var.snd.snd)
    apply D.imp (s.missing hP i D.var.fst.fst (hr.comp D.var.fst.fst) D.var.fst.snd)
    exact (((D.var.snd.fst.coord i).absZ).eq D.var.fst.snd).and
      (hP.loc D.var.fst.fst (hr.comp D.var.fst.fst) D.var.snd).not
  have ex : ∀ p, ∃ z, Q p z := by
    rintro ⟨b,x⟩
    by_cases e : Missing k P i b (r b) x
    · obtain ⟨z,hz,hz'⟩ := e
      exact ⟨z,hz,fun _ => hz'⟩
    · exact ⟨(0,fun _ => 1),fun _ => ⟨0,by simp⟩,fun h' => (e h').elim⟩
  obtain ⟨z,hz,hs⟩ := dQ.pickBox ex
  exact ⟨r,fun b x => z (b,x),hr,hz,fun b x => (hs (b,x)).1,fun b => (hgood b).1,
    fun b x => (hs (b,x)).2⟩

end

section
variable {I J : Type} [Finite I] [Finite J]

theorem finiteBox (I : Type) [Finite I] (r : ℕ) : {x : I → ℤ | InBox r x}.Finite := by
  let S := Finset.Icc (-(r:ℤ)) (r:ℤ)
  apply Set.Finite.subset (Set.finite_range (fun p : I → S => fun i => (p i).val))
  intro x hx
  have h (i : I) : x i ∈ S := Finset.mem_Icc.mpr (by have := hx i; omega)
  exact ⟨fun i => ⟨x i,h i⟩,rfl⟩

theorem Sparse.onBox {p : (I → ℤ) → ℕ → Prop} (r : ℕ)
    (h : ∀ i, Sparse k (p i)) :
    Sparse k (fun x => ∃ i, InBox r i ∧ p i x) := by
  classical
  have H := Sparse.bi (P := p) (finiteBox I r).toFinset fun i _ => h i
  simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using H

variable [Plus M] {P : Space I J → Prop}

theorem Same.loc_one (s : Same k M) (hP : D M P) (i : I) :
    ∃ B, ∀ r, Sparse k (Missing k P i B r) := by
  by_contra! h
  obtain ⟨r,z,hr,hz,hp,hn,hw⟩ := s.badSelect hP i h
  let W (a : ℕ × (I → ℤ)) (x : ℕ) := P (shiftZ (z a.1 x) a.2)
  have dw : D M (fun v : (ℕ × (I → ℤ)) × ℕ => W v.1 v.2) :=
    hP.comp ((hz.comp (D.var.fst.fst.pair D.var.snd)).shiftZ D.var.fst.snd)
  obtain ⟨a,ha,he⟩ := s.uniform (W := W) D.const dw
  let Q := fun b => Missing k P i b (r b)
  have dq : D M (fun p : ℕ × ℕ => Q p.1 p.2) :=
    s.missing hP i D.var.fst (hr.comp D.var.fst) D.var.snd
  obtain ⟨b,hb,hb'⟩ := s.uniform (W := Q) D.const dq
  obtain ⟨l,hl,hL⟩ := s.slowBox (z := z) hz hp
  let m := l*(a*b)
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨B,hB⟩ := hL m (dvd_mul_right _ _) hm
  have qa : Changes k (Q B) m :=
    change_dvd (hb' B) ((dvd_mul_left b a).trans (dvd_mul_left _ _))
  have hq : ∀ t, Changes k (W (B,t)) m :=
    fun t => change_dvd (he (B,t)) ((dvd_mul_right a b).trans (dvd_mul_left _ _))
  have hh := Sparse.onBox (p := fun t x => ¬(W (B,t) x ↔ W (B,t) (x+m))) (r B) hq
  obtain ⟨x,hx,hx'⟩ := ((hB B).join ((Sparse.join qa hh))).pick (hn B)
  have hmove := not_not.mp ((not_or.mp hx').1)
  obtain ⟨heq,hbox⟩ := not_or.mp (not_or.mp hx').2
  have hy := (not_not.mp heq).mp hx
  obtain ⟨e₁,hbad⟩ := hw B x hx
  have e₂ := (hw B (x+m) hy).1
  let v := (z B (x+m)).1 - (z B x).1
  refine hbad ⟨v,?_,hmove.1,fun t ht => ?_⟩
  · intro e
    have he' : (z B (x+m)).1 = (z B x).1 := sub_eq_zero.mp e
    rw [he',e₁] at e₂
    omega
  · have e : shiftZ (z B x) (t+v) = shiftZ (z B (x+m)) t := by
      apply Prod.ext
      · change (z B x).1 + (t+v) = (z B (x+m)).1+t
        unfold v
        abel
      · exact hmove.2.symm
    rw [e]
    exact not_not.mp fun h' => hbox ⟨t,ht,h'⟩

theorem Same.local_periods (s : Same k M) (hP : D M P) :
    ∃ B, ∀ r i, Sparse k (Missing k P i B r) := by
  let _ := Fintype.ofFinite I
  choose b hb using s.loc_one hP
  refine ⟨Finset.univ.sup b,fun r i => (hb i r).mono ?_⟩
  rintro x ⟨z,hz,e,hn⟩
  refine ⟨z,hz,e,fun h => hn ?_⟩
  obtain ⟨v,hv,hb,hp⟩ := h
  exact ⟨v,hv,fun j => (hb j).trans (Finset.le_sup (f := b) (Finset.mem_univ _)),hp⟩

end

/-- Encodes weakly increasing lists of powers into a single natural. -/
def pcode (k : ℕ) : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n+1, x => k^n * x (Fin.last n) + pcode k (fun i => x i.castSucc)

theorem pcode_bound (hk : 2 ≤ k) {n b : ℕ} (x : Fin n → ℕ) (hx : ∀ i, x i ≤ b) :
    pcode k x + b ≤ k^n*b := by
  induction n with
  | zero => simp [pcode]
  | succ n ih =>
    have he := ih (fun i => x i.castSucc) (fun i => hx _)
    rw [pcode, pow_succ, Nat.add_assoc]
    refine (Nat.add_le_add (Nat.mul_le_mul_left (k^n) (hx _)) he).trans ?_
    rw [← Nat.add_mul, ← Nat.mul_two]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk)

theorem pcode_next (hk : 2 ≤ k) {n : ℕ} (x y : Fin (n+1) → ℕ)
    (hx : PowVec k x) (hy : PowVec k y) (mx : Monotone x)
    (e : x (Fin.last n) < y (Fin.last n)) : pcode k x < pcode k y := by
  have h : x (Fin.last n) + x (Fin.last n) ≤ y (Fin.last n) := by
    obtain ⟨a,ha⟩ := hx (Fin.last n)
    obtain ⟨b,hb⟩ := hy (Fin.last n)
    rw [ha,hb] at e ⊢
    have hab : a < b := lt_of_not_ge fun e' => e.not_ge (Nat.pow_le_pow_right (by omega) e')
    rw [← Nat.mul_two]
    exact (Nat.mul_le_mul_left _ hk).trans (by
      rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by omega) hab)
  have hp : 0 < x (Fin.last n) := by
    obtain ⟨a,ha⟩ := hx (Fin.last n)
    rw [ha]; have : 0 < k := by omega
    positivity
  have e' := pcode_bound hk (b := x (Fin.last n)) (fun i : Fin n => x i.castSucc)
    (fun i => mx (Fin.le_last _))
  have h' := Nat.mul_le_mul_left (k^n) h
  rw [Nat.mul_add] at h'
  rw [pcode,pcode]
  omega

theorem pcode_inj (hk : 2 ≤ k) {n : ℕ} (x y : Fin n → ℕ)
    (hx : PowVec k x) (hy : PowVec k y) (mx : Monotone x) (my : Monotone y)
    (e : pcode k x = pcode k y) : x = y := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    have h : x (Fin.last n) = y (Fin.last n) :=
      le_antisymm (le_of_not_gt fun h => e.symm.not_lt (pcode_next hk y x hy hx my h))
        (le_of_not_gt fun h => e.not_lt (pcode_next hk x y hx hy mx h))
    rw [pcode,pcode,h] at e
    have g := ih (fun i => x i.castSucc) (fun i => y i.castSucc)
      (fun _ => hx _) (fun _ => hy _) (fun _ _ hi => mx (Fin.castSucc_le_castSucc_iff.mpr hi))
      (fun _ _ hi => my (Fin.castSucc_le_castSucc_iff.mpr hi)) (Nat.add_left_cancel e)
    funext i
    cases i using Fin.lastCases with
    | last => exact h
    | cast i => exact congrFun g i

theorem D.code [Plus M] {X : Type} [Domain X] {n : ℕ} {f : X → Fin n → ℕ}
    (hf : D M f) : D M (fun x => pcode k (f x)) := by
  induction n with
  | zero => simp only [pcode]; exact D.zero
  | succ n ih =>
    simp only [pcode]
    exact (D.mul _ (hf.coord (Fin.last n))).add
      (ih (f := fun x i => f x i.castSucc) (D.vec fun i => hf.coord _))

theorem D.monoVec [Plus M] {X : Type} [Domain X] {n : ℕ} {f : X → Fin n → ℕ}
    (hf : D M f) : D M (fun x => Monotone (f x)) := by
  have h : D M (fun x => ∀ i j, i ≤ j → f x i ≤ f x j) :=
    allFin fun i => allFin fun j => point.imp ((hf.coord i).le (hf.coord j))
  exact h.congr fun _ => ⟨fun e _ _ h' => e _ _ h',fun e _ _ h' => e h'⟩

def Transfers (k : ℕ) (M : Model) {X : Type} [Domain X] (S : X → Prop) : Prop :=
  ∀ {p : X → Prop}, D M p → D (baseM k) (fun x => S x ∧ p x)

section
variable {I J X Y : Type} [Domain X] [Domain Y] [Plus M]

theorem Same.power_transfer (s : Same k M) (J : Type) [Finite J] :
    Transfers k M (PowVec (J := J) k) := by
  classical
  let _ := Fintype.ofFinite J
  let n := Fintype.card J
  let sort (e : Fin n ≃ J) (a : J → ℕ) := fun i => a (e i)
  have ds {M : Model} (e : Fin n ≃ J) : D M (sort e) := D.vec fun _ => D.var.coord _
  intro p hp
  let hit (e : Fin n ≃ J) (b : ℕ) :=
    ∃ a : J → ℕ, PowVec k a ∧ Monotone (sort e a) ∧ p a ∧ pcode k (sort e a) = b
  have dhit (e : Fin n ≃ J) : D (baseM k) (hit e) := by
    apply s.unary
    apply D.existsVec
    exact (s.power.powVec D.var.snd).and (((ds e).comp D.var.snd).monoVec.and
      ((hp.comp D.var.snd).and (((ds e).comp D.var.snd).code.eq D.var.fst)))
  have h : D (baseM k) (fun a : J → ℕ => PowVec k a ∧
      ∃ e : Fin n ≃ J, Monotone (sort e a) ∧ hit e (pcode k (sort e a))) :=
    ((D.powerB k).powVec D.var).and (D.exFin fun e =>
      (ds e).monoVec.and ((dhit e).comp (ds e).code))
  refine h.congr fun a => ?_
  constructor
  · rintro ⟨ha,e,hm,b,hb,hm',hp',he⟩
    have eq := pcode_inj s.two (sort e b) (sort e a) (fun i => hb (e i))
      (fun i => ha (e i)) hm' hm he
    have ba : b = a := by
      ext j
      obtain ⟨i,rfl⟩ := e.surjective j
      exact congrFun eq i
    exact ⟨ha,ba ▸ hp'⟩
  · rintro ⟨ha,ht⟩
    let e : Fin n ≃ J := (Fintype.equivFin J).symm
    let j := (Tuple.sort (sort e a)).trans e
    have hm : Monotone (sort j a) := Tuple.monotone_sort (sort e a)
    exact ⟨ha,j,hm,a,ha,hm,ht,rfl⟩

theorem Transfers.push [Quant X] [Quant Y] {S : X → Prop} (h : Transfers k M S)
    {R : X → Y → Prop} (hb : D (baseM k) (fun v : X × Y => R v.1 v.2))
    (he : D M (fun v : X × Y => R v.1 v.2))
    (uniq : ∀ x y y', R x y → R x y' → y = y') :
    Transfers k M (fun y => ∃ x, S x ∧ R x y) := by
  intro p hp
  have h' : D (baseM k) (fun x => S x ∧ ∃ y, R x y ∧ p y) :=
    h (Quant.ex (he.and (hp.comp D.var.snd)))
  have g : D (baseM k) (fun y => ∃ x, (S x ∧ ∃ y', R x y' ∧ p y') ∧ R x y) := by
    apply Quant.ex
    exact (h'.comp D.var.snd).and (hb.comp (D.var.snd.pair D.var.fst))
  refine g.congr fun y => ?_
  constructor
  · rintro ⟨x,⟨hx,z,hr,hz⟩,hy⟩
    exact ⟨⟨x,hx,hy⟩,uniq x z y hr hy ▸ hz⟩
  · rintro ⟨⟨x,hx,hy⟩,h'⟩
    exact ⟨x,⟨hx,y,hy,h'⟩,hy⟩

end

/-- A parameterization by powers. The image may be a superset. -/
def Covered (k : ℕ) (M : Model) {X : Type} [Domain X] (S : X → Prop) : Prop :=
  ∃ (I : Type) (_ : Finite I) (R : (I → ℕ) → X → Prop),
    D (baseM k) (fun v : (I → ℕ) × X => R v.1 v.2) ∧
    D M (fun v : (I → ℕ) × X => R v.1 v.2) ∧
    (∀ p x y, R p x → R p y → x = y) ∧ ∀ x, S x → ∃ p, PowVec k p ∧ R p x

namespace Covered
variable {X Y : Type} [Domain X] [Domain Y] {S T : X → Prop}

theorem mono (h : Covered k M S) (e : ∀ x, T x → S x) : Covered k M T := by
  obtain ⟨I,hi,R,b,g,f,u⟩ := h
  exact ⟨I,hi,R,b,g,f,fun x hx => u x (e _ hx)⟩

variable [Plus M]

theorem transfer [Quant X] (h : Covered k M S) (s : Same k M)
    {p : X → Prop} (hp : D M p) (e : ∀ x, p x → S x) :
    D (baseM k) p := by
  obtain ⟨I,hi,R,b,g,f,u⟩ := h
  have h' := Transfers.push (s.power_transfer I) (R := R) b g f hp
  exact h'.congr fun x => ⟨fun v => v.2,fun hx => ⟨u x (e x hx),hx⟩⟩

omit [Plus M] in
theorem prod {T : Y → Prop} (h : Covered k M S) (g : Covered k M T) :
    Covered k M (fun v : X × Y => S v.1 ∧ T v.2) := by
  obtain ⟨I,hi,R,b,c,f,u⟩ := h
  obtain ⟨J,hj,Q,b',c',f',u'⟩ := g
  let A (p : I ⊕ J → ℕ) (v : X × Y) := R (p ∘ Sum.inl) v.1 ∧ Q (p ∘ Sum.inr) v.2
  have e (N : Model) (d : D N (fun v : (I → ℕ) × X => R v.1 v.2))
      (d' : D N (fun v : (J → ℕ) × Y => Q v.1 v.2)) :
      D N (fun v : (I ⊕ J → ℕ) × X × Y => A v.1 v.2) :=
    (d.comp ((D.vec (fun i => D.var.fst.coord (Sum.inl i : I ⊕ J))).pair D.var.snd.fst)).and
      (d'.comp ((D.vec (fun j => D.var.fst.coord (Sum.inr j : I ⊕ J))).pair D.var.snd.snd))
  refine ⟨_,inferInstance,A,e _ b b',e _ c c',?_,?_⟩
  · exact fun _ _ _ h1 h2 => Prod.ext (f _ _ _ h1.1 h2.1) (f' _ _ _ h1.2 h2.2)
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨p,hp,hx⟩ := u x hx
    obtain ⟨q,hq,hy⟩ := u' y hy
    exact ⟨Sum.elim p q,fun i => by cases i with
      | inl i => exact hp i
      | inr j => exact hq j,
      hx,hy⟩

theorem push [Quant X] (h : Covered k M S) {R : X → Y → Prop}
    (b : D (baseM k) (fun v : X × Y => R v.1 v.2))
    (g : D M (fun v : X × Y => R v.1 v.2))
    (f : ∀ x y z, R x y → R x z → y = z) {U : Y → Prop}
    (e : ∀ y, U y → ∃ x, S x ∧ R x y) : Covered k M U := by
  obtain ⟨I,hi,Q,d,d',a,u⟩ := h
  let A (p : I → ℕ) (y : Y) := ∃ x, Q p x ∧ R x y
  have r (N : Model) [Plus N] (q : D N (fun v : (I → ℕ) × X => Q v.1 v.2))
      (r : D N (fun v : X × Y => R v.1 v.2)) :
      D N (fun v : (I → ℕ) × Y => A v.1 v.2) := by
    apply Quant.ex
    exact (q.comp (D.var.fst.fst.pair D.var.snd)).and (r.comp (D.var.snd.pair D.var.fst.snd))
  refine ⟨I,hi,A,r _ d b,r _ d' g,?_,?_⟩
  · rintro p y z ⟨x,hx,hy⟩ ⟨w,hw,hz⟩
    exact f x y z hy ((a p x w hx hw).symm ▸ hz)
  · intro y hy
    obtain ⟨x,hx,r⟩ := e y hy
    obtain ⟨p,hp,hq⟩ := u x hx
    exact ⟨p,hp,x,hq,r⟩

theorem join (hk : 2 ≤ k) (h : Covered k M S) (g : Covered k M T) :
    Covered k M (fun v => S v ∨ T v) := by
  obtain ⟨I,hi,R,b,c,f,u⟩ := h
  obtain ⟨J,hj,Q,b',c',f',u'⟩ := g
  let A (p : Option (I ⊕ J) → ℕ) (v : X) :=
    (p none = 1 ∧ R (fun i => p (some (.inl i))) v) ∨
    (p none ≠ 1 ∧ Q (fun j => p (some (.inr j))) v)
  have e (N : Model) [Plus N] (d : D N (fun v : (I → ℕ) × X => R v.1 v.2))
      (d' : D N (fun v : (J → ℕ) × X => Q v.1 v.2)) :
      D N (fun v : (Option (I ⊕ J) → ℕ) × X => A v.1 v.2) := by
    have a : D N (fun v : (Option (I ⊕ J) → ℕ) × X => v.1 none = 1) :=
      (D.var.fst.coord none).eq D.one
    exact (a.and (d.comp ((D.vec fun i => D.var.fst.coord (some (Sum.inl i))).pair D.var.snd))).or
      (a.not.and (d'.comp ((D.vec fun i => D.var.fst.coord (some (Sum.inr i))).pair D.var.snd)))
  refine ⟨_,inferInstance,A,e _ b b',e _ c c',?_,?_⟩
  · rintro p x y (⟨hx,e⟩|⟨hx,e⟩) (⟨hy,t⟩|⟨hy,t⟩)
    · exact f _ _ _ e t
    · exact (hy hx).elim
    · exact (hx hy).elim
    · exact f' _ _ _ e t
  · rintro x (hx|hx)
    · obtain ⟨p,hp,e⟩ := u x hx
      refine ⟨fun i => i.elim 1 (Sum.elim p (fun _ => 1)),?_,Or.inl ⟨rfl,e⟩⟩
      rintro (_|(i|j))
      · exact ⟨0,by simp⟩
      · exact hp i
      · exact ⟨0,by simp⟩
    · obtain ⟨p,hp,e⟩ := u' x hx
      refine ⟨fun i => i.elim k (Sum.elim (fun _ => 1) p),?_,Or.inr ⟨by change k ≠ 1; omega,e⟩⟩
      rintro (_|(i|j))
      · exact ⟨1,by simp⟩
      · exact ⟨0,by simp⟩
      · exact hp j

end Covered

theorem Light.code [Plus M] (hk : 2 ≤ k) {S : Set ℤ} (h : Light k S) :
    Covered k M (fun z => z ∈ S) := by
  induction h with
  | single b =>
    refine ⟨Empty,inferInstance,fun _ x => x = b,D.var.snd.eqZ (D.const _),
      D.var.snd.eqZ (D.const _),fun _ _ _ hx hy => hx.trans hy.symm,?_⟩
    exact fun _ hx => ⟨Empty.elim,fun i => i.elim,hx⟩
  | powers =>
    refine ⟨Unit,inferInstance,fun p x => (p () : ℤ) = x,
      (D.var.fst.coord ()).cast.eqZ D.var.snd,(D.var.fst.coord ()).cast.eqZ D.var.snd,
      fun _ _ _ hx hy => hx.symm.trans hy,?_⟩
    rintro _ ⟨n,rfl⟩
    exact ⟨fun _ => k^n,fun _ => ⟨n,rfl⟩,by simp⟩
  | mono _ e ih => exact ih.mono fun _ h => e h
  | union _ _ ih ij => exact ih.join hk ij
  | combine _ _ a b ih ij =>
    refine (ih.prod ij).push (R := fun p y => y = a*p.1+b*p.2) ?_ ?_
      (fun _ _ _ hx hy => hx.trans hy.symm) ?_
    · exact D.var.snd.eqZ ((D.mulZ a D.var.fst.fst).addZ (D.mulZ b D.var.fst.snd))
    · exact D.var.snd.eqZ ((D.mulZ a D.var.fst.fst).addZ (D.mulZ b D.var.fst.snd))
    · rintro _ ⟨x,hx,y,hy,e⟩
      exact ⟨(x,y),⟨hx,hy⟩,e⟩
  | div _ d hd ih =>
    refine ih.push (R := fun x y => d*y = x) ?_ ?_
      (fun _ _ _ hx hy => mul_left_cancel₀ hd (hx.trans hy.symm)) ?_
    · exact (D.mulZ d D.var.snd).eqZ D.var.fst
    · exact (D.mulZ d D.var.snd).eqZ D.var.fst
    · exact fun _ hx => ⟨_,hx,rfl⟩

section
variable {I J : Type} [Finite I] [Finite J] [Plus M]

omit [Plus M] in
theorem Covered.powers :
    Covered k M (PowVec (J := J) k) := by
  have e (N : Model) : D N (fun v : (J → ℕ) × (J → ℕ) => v.1 = v.2) :=
    (D.allFin (p := fun v : (J → ℕ) × (J → ℕ) => fun j => v.1 j = v.2 j)
      fun j => (D.var.fst.coord j).eq (D.var.snd.coord j)).congr fun _ => funext_iff.symm
  exact ⟨J,inferInstance,fun a b => a=b,e _,e _,fun _ _ _ hx hy => hx.symm.trans hy,
    fun a ha => ⟨a,ha,rfl⟩⟩

theorem D.vecEq {X : Type} [Domain X] {f g : X → I → ℤ} (hf : D M f) (hg : D M g) :
    D M (fun x => f x = g x) :=
  (D.allFin (p := fun x i => f x i = g x i) fun i => (hf.coord i).eqZ (hg.coord i)).congr
    fun _ => funext_iff.symm

theorem Covered.box (hk : 2 ≤ k) (S : I → Set ℤ) (hs : ∀ i, Light k (S i)) :
    Covered k M (fun x : I → ℤ => ∀ i, x i ∈ S i) := by
  classical
  have h (t : Finset I) :
      Covered k M (fun x : I → ℤ => ∀ i, if i ∈ t then x i ∈ S i else x i = 0) := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨Empty,inferInstance,fun _ x => x=0,D.var.snd.vecEq (D.const _),
        D.var.snd.vecEq (D.const _),fun _ _ _ hx hy => hx.trans hy.symm,?_⟩
      intro x hx
      exact ⟨Empty.elim,fun i => i.elim,funext fun i => by simpa using hx i⟩
    | @insert i t hi ih =>
      let R (a : (I → ℤ) × ℤ) (x : I → ℤ) := x = Function.update a.1 i a.2
      have d (N : Model) [Plus N] : D N (fun v : ((I → ℤ) × ℤ) × (I → ℤ) => R v.1 v.2) := by
        apply D.vecEq D.var.snd
        apply D.vec
        intro j
        by_cases e : j = i
        · simp only [e, Function.update_self]; exact D.var.fst.snd
        · simp only [Function.update_of_ne e]; exact D.var.fst.fst.coord j
      refine (ih.prod ((hs i).code hk)).push (R := R) (d _) (d _)
        (fun _ _ _ hx hy => Eq.trans hx (Eq.symm hy)) ?_
      intro x hx
      refine ⟨(Function.update x i 0,x i),⟨?_,by simpa using hx i⟩,?_⟩
      · intro j
        by_cases hj : j = i
        · simp [hj,hi]
        · simpa [hj] using hx j
      · simp [R]
  let _ := Fintype.ofFinite I
  simpa using h Finset.univ

end

/-! Mixed differences. -/
section
variable {I J : Type} {x : Space I J} {v w : I → ℤ} {r B : ℕ}

theorem shift_twice (x : Space I J) (v w : I → ℤ) :
    shiftZ (shiftZ x v) w = shiftZ x (v+w) := by simp [shiftZ,add_assoc]

theorem InBox.add (hv : InBox r v) (hw : InBox B w) : InBox (r+B) (v+w) :=
  fun i => (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hv i) (hw i))

def delta (v : I → ℤ) (g : Space I J → ℤ) (x : Space I J) := g (shiftZ x v) - g x

def mixed : List (I → ℤ) → (Space I J → ℤ) → Space I J → ℤ
  | [], g => g
  | v::vs, g => mixed vs (delta v g)

theorem mixed_zero (vs : List (I → ℤ)) (g : Space I J → ℤ) (hb : ∀ v ∈ vs, InBox B v)
    (h : ∀ t, InBox (vs.length*B) t → g (shiftZ x t) = 0) : mixed vs g x = 0 := by
  induction vs generalizing g with
  | nil => simpa [mixed,shiftZ] using h 0 (by simp [InBox])
  | cons v vs ih =>
    rw [mixed]
    apply ih _ (fun w hw => hb w (List.mem_cons_of_mem _ hw))
    rw [List.length_cons,Nat.succ_mul] at h
    intro t ht
    unfold delta
    rw [shift_twice,h _ (ht.add (hb v (by simp))),h t (fun i => (ht i).trans (by omega)),sub_zero]

theorem mixed_period (vs : List (I → ℤ)) (g : Space I J → ℤ) (hb : ∀ v ∈ vs, InBox B v)
    (hv : v ∈ vs) (h : ∀ t, InBox (vs.length*B) t → g (shiftZ x t) = g (shiftZ x (t+v))) :
    mixed vs g x = 0 := by
  induction vs generalizing g with
  | nil => simp at hv
  | cons w vs ih =>
    rw [List.length_cons,Nat.succ_mul] at h
    have h' (t) (ht : InBox (vs.length*B) t) := h t (fun i => (ht i).trans (by omega))
    have hb' (u) (hu : u ∈ vs) := hb u (List.mem_cons_of_mem _ hu)
    rw [mixed]
    rcases List.mem_cons.mp hv with rfl|hv
    · apply mixed_zero _ _ hb'
      intro t ht
      unfold delta
      rw [shift_twice,←h' t ht,sub_self]
    · apply ih _ hb' hv
      intro t ht
      unfold delta
      rw [shift_twice,shift_twice,h _ (ht.add (hb w (by simp))),h' t ht,add_right_comm t w v]

theorem diff_range {X : Type} {g : X → ℤ} (h : (Set.range g).Finite) (f : X → X) :
    (Set.range (fun x => g (f x) - g x)).Finite := by
  apply ((h.prod h).image (fun a => a.1-a.2)).subset
  rintro _ ⟨x,rfl⟩
  exact ⟨(g (f x),g x),⟨⟨f x,rfl⟩,⟨x,rfl⟩⟩,rfl⟩

theorem D.delta [Plus M] {g : Space I J → ℤ} (h : D M g) (v : I → ℤ) :
    D M (OMA.S_arxiv_2610_26409.delta v g) :=
  (h.comp (var.shiftZ (const v))).subZ h

end

theorem D.of_levels [Plus M] {X : Type} [Domain X] {f : X → ℤ}
    (h : (Set.range f).Finite) (e : ∀ c : ℤ, c ≠ 0 → D M (fun x => f x = c)) : D M f := by
  classical
  have a : D M (fun x => ∑ c ∈ h.toFinset, if f x = c then c else (0:ℤ)) := by
    apply D.sumZ
    intro c _
    by_cases hc : c = 0
    · simp only [hc,ite_self]; exact D.const _
    · exact (e c hc).iteZ (D.const _) (D.const _)
  apply a.fix
  intro x
  have hx : f x ∈ h.toFinset := h.mem_toFinset.mpr ⟨x,rfl⟩
  simp [Finset.sum_ite_eq,hx]

theorem Sparse.signed {p : ℕ → Prop} (h : Sparse k p) :
    Light k {x : ℤ | p x.natAbs} := by
  unfold Sparse at h
  refine (h.union (h.combine (Light.single 0) (-1) 0)).mono ?_
  intro x hx
  by_cases e : 0 ≤ x
  · exact Or.inl ⟨x.natAbs,hx,by omega⟩
  · exact Or.inr ⟨x.natAbs,⟨_,hx,rfl⟩,0,rfl,by rw [neg_one_mul,zero_mul,add_zero];omega⟩

structure SimpleG (k : ℕ) (M : Model) {I J : Type} (g : Space I J → ℤ) : Prop where
  defn : D M g
  fin : (Set.range g).Finite
  supp : ∀ x, g x ≠ 0 → PowVec k x.2

section
variable [Plus M] {I J : Type} {g : Space I J → ℤ}

theorem SimpleG.diff (h : SimpleG k M g) (v : I → ℤ) : SimpleG k M (delta v g) := by
  refine ⟨h.defn.delta v,diff_range h.fin (fun x => shiftZ x v),?_⟩
  intro x hx
  by_cases e : g x = 0
  · apply h.supp (shiftZ x v)
    simpa [delta,e] using hx
  · exact h.supp x e

theorem SimpleG.mix (h : SimpleG k M g) (vs : List (I → ℤ)) : SimpleG k M (mixed vs g) := by
  induction vs generalizing g with
  | nil => exact h
  | cons v vs ih => exact ih (h.diff v)

variable [Finite I] [Finite J]

theorem SimpleG.small (h : SimpleG k M g) (s : Same k M)
    (p : I → ℕ → Prop) (hp : ∀ i, Sparse k (p i))
    (e : ∀ x, g x ≠ 0 → ∀ i, p i (x.1 i).natAbs) : D (baseM k) g := by
  apply D.of_levels h.fin
  intro c hc
  have a := Covered.box (M := M) s.two (fun i => {x : ℤ | p i x.natAbs}) (fun i => (hp i).signed)
  apply (a.prod Covered.powers).transfer s (h.defn.eqZ (D.const c))
  intro x hx
  have hn : g x ≠ 0 := hx.symm ▸ hc
  exact ⟨e x hn,h.supp x hn⟩

theorem Same.mixed_transfer (s : Same k M) {P : Space I J → Prop} (hP : D M P)
    (h : SimpleG k M g) (e : ∀ x y, (P x ↔ P y) → g x = g y) :
    ∃ vs : List (I → ℤ), (∀ v ∈ vs, v ≠ 0) ∧ D (baseM k) (mixed vs g) := by
  classical
  obtain ⟨B,hB⟩ := s.local_periods hP
  let vs := ((finiteBox I B).toFinset.filter (· ≠ 0)).toList
  have mem (v) : v ∈ vs ↔ InBox B v ∧ v ≠ 0 := by simp [vs]
  refine ⟨vs,fun v hv => ((mem v).mp hv).2,?_⟩
  apply (h.mix vs).small s _ (hB (vs.length*B))
  intro x hx i
  refine ⟨x,(h.mix vs).supp x hx,rfl,?_⟩
  rintro ⟨v,hv,hb,he⟩
  exact hx (mixed_period vs g (fun w hw => ((mem w).mp hw).1)
    ((mem v).mpr ⟨hb,hv⟩) fun t ht => e _ _ (he t ht))

end

/-! Apply the change-set estimate to signed coordinates, orthant by orthant. -/
section
variable {X T : Type} [AddCommGroup X] [Finite T] {p : T → X → Prop}

theorem PB.exFin (h : ∀ t, PB k (p t)) : PB k (fun x => ∃ t, p t x) := by
  classical
  let _ := Fintype.ofFinite T
  have f (s : Finset T) : PB k (fun x => ∃ t ∈ s, p t x) := by
    induction s using Finset.induction_on with
    | empty => exact (PB.test 0 0).neg.congr fun x => by simp
    | @insert t s _ ih => exact ((h t).either ih).congr fun x => by simp
  simpa using f Finset.univ

theorem PB.allFin (h : ∀ t, PB k (p t)) : PB k (fun x => ∀ t, p t x) :=
  (PB.exFin (p := fun t x => ¬p t x) fun t => (h t).neg).neg.congr fun _ => by simp

end

abbrev Lattice (I J : Type) := (I → ℤ) × (J → ℤ)

section
variable {I J : Type}

def embed (x : Space I J) : Lattice I J := (x.1,fun j => x.2 j)

def signMap (b : Bool) : ℤ →+ ℤ := if b then AddMonoidHom.id ℤ else -AddMonoidHom.id ℤ

def coordZ (i : I) : Lattice I J →+ ℤ where
  toFun x := x.1 i
  map_zero' := rfl
  map_add' _ _ := rfl

def orth (σ : I → Bool) : I ⊕ J → (Lattice I J →+ ℤ)
  | .inl i => (signMap (σ i)).comp (coordZ i)
  | .inr j => ⟨⟨fun x => x.2 j,rfl⟩,fun _ _ => rfl⟩

theorem D.signedPB [Finite I] [Finite J] {p : Space I J → Prop} (h : D (baseM k) p) :
    ∃ q, PB k q ∧ ∀ x, q (embed x) ↔ p x := by
  classical
  let u (σ : I → Bool) (a : I ⊕ J → ℕ) : Space I J :=
    (fun i => signMap (σ i) (a (.inl i)),fun j => a (.inr j))
  have d (σ) : D (baseM k) (fun a => p (u σ a)) := by
    apply h.comp
    refine D.pair (D.vec fun i => ?_) (D.vec fun j => D.var.coord _)
    dsimp [u,signMap]
    split
    · exact (D.var.coord _).cast
    · exact (D.var.coord _).cast.negZ
  choose q hq eq using fun σ => (d σ).toPB (orth σ)
  let ok (σ : I → Bool) (x : Lattice I J) := ∀ i, 0 ≤ orth σ i x
  have a (σ) : PB k (ok σ) := by
    apply PB.allFin (p := fun i x => 0 ≤ orth σ i x)
    exact fun i => (PB.test (-(orth σ i)) 0).congr fun _ => by simp
  refine ⟨_,PB.exFin (p := fun σ x => ok σ x ∧ q σ x)
    (fun σ => (a σ).both (hq σ)),fun x => ?_⟩
  have e (σ) (hx : ok σ (embed x)) : q σ (embed x) ↔ p x := by
    let b := fun i => (orth σ i (embed x)).toNat
    have eb (i) : orth σ i (embed x) = (b i : ℤ) := (Int.toNat_of_nonneg (hx i)).symm
    have eu : u σ b = x := by
      apply Prod.ext
      · funext i
        change signMap (σ i) (b (.inl i)) = x.1 i
        rw [←eb]
        change signMap (σ i) (signMap (σ i) (x.1 i)) = _
        cases σ i <;> simp [signMap]
      · funext j
        exact Int.ofNat_inj.mp (eb (.inr j)).symm
    rw [eq σ _ _ eb,eu]
  constructor
  · rintro ⟨σ,hs,ht⟩
    exact (e σ hs).mp ht
  · intro hx
    let σ := fun i => decide (0 ≤ x.1 i)
    have hs : ok σ (embed x) := by
      rintro (i|j)
      · change 0 ≤ signMap (σ i) (x.1 i)
        by_cases hi : 0 ≤ x.1 i
        · simp [σ,signMap,hi]
        · simpa [σ,signMap,hi] using le_of_not_ge hi
      · exact Int.natCast_nonneg _
    exact ⟨σ,hs,(e σ hs).mpr hx⟩

end

section
variable {I J : Type}

def line (v : I → ℤ) (x : Space I J) (n : ℤ) := shiftZ x (n • v)

theorem line_add (v : I → ℤ) (x : Space I J) (a b : ℤ) :
    line v x (a+b) = line v (line v x a) b := by rw [line,line,line,shift_twice,add_smul]

theorem line_zero (v : I → ℤ) (x : Space I J) : line v x 0 = x := by simp [line,shiftZ]

theorem line_one (v : I → ℤ) (x : Space I J) : line v x 1 = shiftZ x v := by simp [line]

theorem embed_line (v : I → ℤ) (x : Space I J) (n : ℤ) :
    embed (line v x n) = embed x + n • (v,(0 : J → ℤ)) := by
  refine Prod.ext rfl ?_
  simp [line,shiftZ,embed]

theorem D.line [Plus M] {X : Type} [Domain X] (v : I → ℤ)
    {x : X → Space I J} {n : X → ℤ} (hx : D M x) (hn : D M n) :
    D M (fun a => OMA.S_arxiv_2610_26409.line v (x a) (n a)) := by
  apply hx.shiftZ
  apply D.vec
  intro i
  exact (D.mulZ (v i) hn).fix fun a => by simp [mul_comm]

variable [Finite I] [Finite J]

theorem delta_change {f : Space I J → ℤ} (h : D (baseM k) f)
    (hf : (Set.range f).Finite) (v : I → ℤ) :
    ∃ m : ℕ, 0 < m ∧ ∃ S, Cross k (v,(0 : J → ℤ)) S ∧
      ∀ x, f (line v x m) ≠ f x → S (embed x) := by
  classical
  have a (t : Finset ℤ) : ∃ m : ℤ, 0 < m ∧ ∀ d : ℤ, m ∣ d →
      ∃ S, Cross k (v,(0 : J → ℤ)) S ∧
        ∀ x, f x ∈ t → f (line v x d) ≠ f x → S (embed x) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1,by decide,fun _ _ => ⟨_,Cross.empty _,by simp⟩⟩
    | @insert b t _ ih =>
      obtain ⟨q,hq,eq⟩ := (h.eqZ (D.const b)).signedPB
      obtain ⟨m,hm,r⟩ := hq.change (v,0)
      obtain ⟨n,hn,s⟩ := ih
      refine ⟨m*n,mul_pos hm hn,fun d hd => ?_⟩
      obtain ⟨S,hS,u⟩ := r d ((dvd_mul_right m n).trans hd)
      obtain ⟨T,hT,w⟩ := s d ((dvd_mul_left n m).trans hd)
      refine ⟨_,hS.either hT,fun x hx he => ?_⟩
      rcases Finset.mem_insert.mp hx with e|e
      · left
        by_contra hh
        have h' := (u (embed x) hh).mp ((eq x).mpr e)
        rw [←embed_line] at h'
        exact he (((eq _).mp h').trans e.symm)
      · exact Or.inr (w x e he)
  obtain ⟨m,hm,r⟩ := a hf.toFinset
  obtain ⟨S,hS,u⟩ := r m (dvd_refl _)
  refine ⟨m.toNat,by omega,S,hS,fun x => ?_⟩
  rw [Int.toNat_of_nonneg hm.le]
  exact u x (hf.mem_toFinset.mpr ⟨x,rfl⟩)

end

/-! Transferring the values on a transverse hyperplane lowers the dimension. -/
section
variable {I J : Type}

def axis [DecidableEq I] (i : I) : I → ℤ := Pi.single i (1 : ℤ)

theorem basis_sum [DecidableEq I] [Fintype I] (x : I → ℤ) :
    ∑ i, x i • axis i = x := by
  ext i
  simp [Finset.sum_apply,axis,Pi.single_apply]

theorem D.linearZ [Plus M] [Finite I] (f : (I → ℤ) →+ ℤ) : D M (fun x => f x) := by
  classical
  let _ := Fintype.ofFinite I
  have h : D M (fun x : I → ℤ => ∑ i, f (axis i) * x i) :=
    D.sumZ Finset.univ fun i _ => D.mulZ _ (D.var.coord _)
  apply h.fix
  intro x
  conv => rhs; rw [←basis_sum x,map_sum]
  simp only [map_zsmul,smul_eq_mul,mul_comm]

def leftPart (f : Lattice I J →+ ℤ) : (I → ℤ) →+ ℤ where
  toFun x := f (x,0)
  map_zero' := map_zero f
  map_add' x y := by simpa using map_add f (x,0) (y,0)

def rightPart (f : Lattice I J →+ ℤ) : (J → ℤ) →+ ℤ where
  toFun y := f (0,y)
  map_zero' := map_zero f
  map_add' x y := by simpa using map_add f (0,x) (0,y)

theorem D.formZ [Plus M] [Finite I] [Finite J] (f : Lattice I J →+ ℤ) :
    D M (fun x => f (embed x)) := by
  have h : D M (fun x : Space I J => leftPart f x.1 + rightPart f (fun j => x.2 j)) :=
    ((D.linearZ (leftPart f)).comp D.var.fst).addZ
      ((D.linearZ (rightPart f)).comp (D.vec fun j => (D.var.snd.coord j).cast))
  apply h.fix
  intro x
  change f (x.1,0) + f (0,fun j => (x.2 j : ℤ)) = _
  rw [←map_add]
  simp [embed]

theorem nonzero_axis [Finite I] [DecidableEq I] (f : Lattice I J →+ ℤ) {v : I → ℤ}
    (h : f (v,0) ≠ 0) : ∃ i, f (axis i,0) ≠ 0 := by
  let _ := Fintype.ofFinite I
  by_contra! he
  apply h
  change leftPart f v = 0
  rw [←basis_sum v,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_zsmul,show leftPart f (axis i) = 0 from he i,smul_zero]

theorem axis_unique [DecidableEq I] {i : I} {f : Lattice I J →+ ℤ}
    (h : f (axis i,0) ≠ 0) {x y : Space I J} (hx : ∀ j, j ≠ i → x.1 j = y.1 j)
    (hy : x.2 = y.2) (he : f (embed x) = f (embed y)) : x = y := by
  have e : embed x - embed y = (x.1 i-y.1 i) • (axis i,(0 : J → ℤ)) := by
    apply Prod.ext
    · funext j
      by_cases hj : j = i
      · simp [hj,embed,axis]
      · simp [embed,axis,hj,hx j hj]
    · simp [embed,hy]
  have a := congrArg f e
  rw [map_sub,he,sub_self,map_zsmul,smul_eq_mul] at a
  have u := sub_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_right h)
  refine Prod.ext (funext fun j => ?_) hy
  by_cases hj : j = i
  · exact hj.symm ▸ u
  · exact hx _ hj

end

def Lower (k : ℕ) (M : Model) (I : Type) : Prop :=
  ∀ (i : I) (J : Type) [Finite J], Transfers k M
    (fun x : Space {j : I // j ≠ i} J => PowVec k x.2)

section
variable {I J : Type} [Finite I] [Finite J] [Plus M] {v : I → ℤ}

theorem Lower.test (l : Lower k M I) (f : Lattice I J →+ ℤ) (b : ℤ)
    (h : f (v,0) ≠ 0) :
    Transfers k M (fun x => PowVec k x.2 ∧ f (embed x) = b) := by
  classical
  obtain ⟨i,hi⟩ := nonzero_axis f h
  let K := {j : I // j ≠ i}
  let R (z : Space K J) (x : Space I J) :=
    z.1 = (fun j : K => x.1 j.val) ∧ z.2 = x.2 ∧ f (embed x) = b
  have d (N : Model) [Plus N] : D N (fun p : Space K J × Space I J => R p.1 p.2) := by
    have a : D N (fun p : Space K J × Space I J => p.1.2 = p.2.2) :=
      (D.allFin (p := fun p : Space K J × Space I J => fun j => p.1.2 j = p.2.2 j)
        fun j => (D.var.fst.snd.coord j).eq (D.var.snd.snd.coord j)).congr fun _ => funext_iff.symm
    exact (D.var.fst.fst.vecEq (D.vec fun j => D.var.snd.fst.coord j.val)).and
      (a.and (((D.formZ f).comp D.var.snd).eqZ (D.const b)))
  have u : ∀ z x y, R z x → R z y → x = y := by
    rintro z x y ⟨a,c,e⟩ ⟨a',c',e'⟩
    exact axis_unique hi (fun j hj => congrFun (a.symm.trans a') ⟨j,hj⟩)
      (c.symm.trans c') (e.trans e'.symm)
  intro p hp
  apply (Transfers.push (l i J) (R := R) (d _) (d _) u hp).congr
  intro x
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨z,hz,_,e,hf⟩
    exact ⟨e ▸ hz,hf⟩
  · rintro ⟨hx,hf⟩
    exact ⟨(fun j => x.1 j.val,x.2),hx,rfl,rfl,hf⟩

end

section
variable {I J X : Type} [AddCommGroup X]

def extendMap (F : Lattice I J →+ X) : Lattice I (Option J) →+ X × ℤ where
  toFun a := (F (a.1,fun j => a.2 (some j)),a.2 none)
  map_zero' := Prod.ext (map_zero F) rfl
  map_add' a b := Prod.ext (map_add F (a.1,fun j => a.2 (some j))
    (b.1,fun j => b.2 (some j))) rfl

def insertAux (x : Space I J) (b : ℕ) : Space I (Option J) :=
  (x.1,fun i => i.elim b x.2)

theorem D.insertAux {Y : Type} [Domain Y] {x : Y → Space I J} {b : Y → ℕ}
    (hx : D M x) (hb : D M b) :
    D M (fun a => OMA.S_arxiv_2610_26409.insertAux (x a) (b a)) := by
  refine hx.fst.pair (D.vec fun i => ?_)
  cases i with
  | none => exact hb
  | some j => exact hx.snd.coord j

variable [Finite I] [Finite J] [Plus M] {v : I → ℤ}

theorem Lower.cross (l : Lower k M I) {w : X} {S : X → Prop} (h : Cross k w S)
    (F : Lattice I J →+ X) (e : F (v,0) = w) :
    Transfers k M (fun x => PowVec k x.2 ∧ S (F (embed x))) := by
  induction h generalizing J with
  | empty =>
    intro p _
    exact (D.point (p := False)).congr fun x => by simp
  | test u b hu =>
    exact l.test (u.comp F) b (v := v) (by change u (F _) ≠ 0; rw [e]; exact hu)
  | either _ _ ih ij =>
    intro p hp
    exact ((ih F e hp).or (ij F e hp)).congr fun x => by tauto
  | @pow X _ w S _ ih =>
    intro p hp
    have a : D M (fun z : Space I (Option J) => p (z.1,fun j => z.2 (some j))) :=
      hp.comp (D.var.fst.pair (D.vec fun j => D.var.snd.coord _))
    have u := ih (extendMap F) (Prod.ext e rfl) a
    have b : D (baseM k) (fun x : Space I J => ∃ t : ℕ,
        (PowVec k (insertAux x t).2 ∧ S (F (embed x),(t:ℤ))) ∧ p x) := by
      apply D.existsNat
      exact u.comp (D.var.fst.insertAux D.var.snd)
    apply b.congr
    intro x
    constructor
    · rintro ⟨t,⟨ht,hs⟩,hx⟩
      obtain ⟨n,hn⟩ := ht none
      change t = k^n at hn
      exact ⟨⟨fun j => ht (some j),n,by simpa [hn] using hs⟩,hx⟩
    · rintro ⟨⟨hx,n,hs⟩,hp⟩
      refine ⟨k^n,⟨?_,by simpa using hs⟩,hp⟩
      rintro (_|j)
      · exact ⟨n,rfl⟩
      · exact hx j

end

section
variable {I J : Type} {v : I → ℤ}

theorem anchors (hv : v ≠ 0) :
    ∃ S, Cross k (v,(0 : J → ℤ)) S ∧ ∀ x : Space I J, ∃ n, S (embed (line v x n)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  refine ⟨_,Cross.band (coordZ i) hi (Finset.Icc 0 ((v i).natAbs : ℤ)),fun x => ?_⟩
  refine ⟨-(x.1 i / v i),?_⟩
  change x.1 i + (-(x.1 i / v i)) * v i ∈ Finset.Icc 0 ((v i).natAbs : ℤ)
  rw [neg_mul,←sub_eq_add_neg,mul_comm,←Int.emod_def,Finset.mem_Icc]
  exact ⟨Int.emod_nonneg _ hi,(Int.emod_lt _ hi).le⟩

variable [Finite I] [Finite J] [Plus M] {g : Space I J → ℤ}

/-- A definable set meeting every line and containing all changes, on which
the values of the original function are already available. -/
theorem Lower.mark (l : Lower k M I) (hv : v ≠ 0) (h : SimpleG k M g)
    (hd : D (baseM k) (delta v g)) :
    ∃ (m : ℕ) (A : Space I J → Prop) (a : Space I J → ℤ),
      0 < m ∧ D (baseM k) A ∧ D (baseM k) a ∧
      (∀ x, ∃ n, A (line v x n)) ∧ (∀ x, A x → g x = a x) ∧
      ∀ x, ¬A x → delta v g (line v x m) = delta v g x := by
  classical
  obtain ⟨m,hm,S,hS,e⟩ := delta_change hd (h.diff v).fin v
  obtain ⟨T,hT,w⟩ := anchors (k := k) (J := J) hv
  let A (x : Space I J) := (PowVec k x.2 ∧ (S (embed x) ∨ T (embed x))) ∨ ¬PowVec k x.2
  let a (x : Space I J) := if A x then g x else 0
  have tr : Transfers k M (fun x => PowVec k x.2 ∧ (S (embed x) ∨ T (embed x))) :=
    l.cross (hS.either hT) (AddMonoidHom.id _) (v := v) rfl
  have ha : D (baseM k) A := by
    have u : D (baseM k) (fun x : Space I J => PowVec k x.2) := D.powVec (D.powerB k) D.var.snd
    exact ((tr (D.point (p := True))).or u.not).congr fun _ => by simp [A]
  refine ⟨m,A,a,hm,ha,?_,?_,fun x hx => (if_pos hx).symm,?_⟩
  · have fin : (Set.range a).Finite := by
      apply (h.fin.insert 0).subset
      rintro _ ⟨x,rfl⟩
      by_cases hx : A x
      · exact Or.inr ⟨x,(if_pos hx).symm⟩
      · exact Or.inl (if_neg hx)
    apply D.of_levels fin
    intro c hc
    apply (tr (h.defn.eqZ (D.const c))).congr
    intro x
    constructor
    · rintro ⟨hx,e⟩
      exact (if_pos (show A x from Or.inl hx)).trans e
    · unfold a
      split
      next hx =>
        intro hg
        exact ⟨hx.resolve_right (not_not.mpr (h.supp x (by omega))),hg⟩
      next => omega
  · intro x
    obtain ⟨n,hn⟩ := w x
    exact ⟨n,or_iff_not_imp_right.mpr fun hp => ⟨not_not.mp hp,Or.inr hn⟩⟩
  · intro x hx
    by_contra he
    exact hx (Or.inl ⟨Classical.byContradiction fun hn => hx (.inr hn),Or.inl (e x he)⟩)

end

/-! Recover a function from one difference by summing periodic blocks between marks. -/
section
variable {I J : Type}

def block (v : I → ℤ) (g : Space I J → ℤ) (m : ℕ) (x : Space I J) :=
  g (line v x m) - g x

def ClearSeg (A : Space I J → Prop) (v : I → ℤ) (x : Space I J) (n : ℕ) :=
  ∀ i : ℕ, 0 < i → i < n → ¬A (line v x i)

variable {A : Space I J → Prop} {v : I → ℤ} {g : Space I J → ℤ}
    {x : Space I J} {m n : ℕ}

theorem block_add (v : I → ℤ) (g : Space I J → ℤ) (m n : ℕ) (x : Space I J) :
    block v g (m+n) x = block v g m x + block v g n (line v x m) := by
  simp only [block,Nat.cast_add,line_add]
  omega

theorem block_def [Plus M] (h : D M (delta v g)) (m : ℕ) : D M (block v g m) := by
  induction m with
  | zero =>
    apply (D.const (0:ℤ)).fix
    intro x
    simp [block,line_zero]
  | succ m ih =>
    apply (ih.addZ (h.comp (D.line v D.var (D.const (m:ℤ))))).fix
    intro x
    rw [block_add]
    simp [block,line_one,delta]

theorem block_same (e : ∀ y, ¬A y → delta v g (line v y m) = delta v g y)
    (a : ClearSeg A v x n) (i : ℕ) (hi : 0 < i) (hin : i ≤ n) :
    block v g m (line v x i) = block v g m (line v x 1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases ht : i = 0
    · simp [ht]
    have f := e _ (a i (by omega) (by omega))
    rw [←ih (by omega) (by omega)]
    unfold delta at f
    simp only [←line_one,←line_add] at f
    simp only [block,Nat.cast_add,Nat.cast_one,←line_add]
    rw [add_right_comm (i:ℤ) 1 (m:ℤ)]
    omega

theorem block_repeat (e : ∀ y, ¬A y → delta v g (line v y m) = delta v g y)
    (a : ClearSeg A v x n) (r q : ℕ) (hr : 0 < r) (ht : r+m*q ≤ n) :
    block v g (r+m*q) x =
      block v g r x + block v g m (line v x 1) * (q:ℤ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,←Nat.add_assoc] at ht ⊢
    rw [block_add v g (r+m*q),ih (by omega),block_same e a _ (by omega) (by omega)]
    push_cast
    ring

end

section
variable {I J X : Type} [Domain X] {A : Space I J → Prop} {v : I → ℤ}
    {g : Space I J → ℤ} {m : ℕ}

theorem segment_def [Plus M] (ha : D M A) (hd : D M (delta v g)) (fin : (Set.range g).Finite)
    (hm : 0 < m) (e : ∀ y, ¬A y → delta v g (line v y m) = delta v g y)
    {x : X → Space I J} {n : X → ℕ} {t : X → ℤ} (hx : D M x) (hn : D M n) (ht : D M t) :
    D M (fun a => ClearSeg A v (x a) (n a) ∧ block v g (n a) (x a) = t a) := by
  classical
  have c : D M (fun a => ClearSeg A v (x a) (n a)) := by
    apply D.allNat
    exact ((D.nat 0).lt D.var.snd).imp ((D.var.snd.lt (hn.comp D.var.fst)).imp
      (ha.comp (D.line v (hx.comp D.var.fst) D.var.snd.cast)).not)
  let b := fun a => block v g m (line v (x a) 1)
  have db : D M b := (block_def hd m).comp (D.line v hx (D.const 1))
  have f : (Set.range (block v g m)).Finite := diff_range fin (fun y => line v y m)
  have p : D M (fun a => ∃ q : ℕ, ∃ s ∈ Finset.range m, ∃ z ∈ f.toFinset,
      s+1+m*q = n a ∧ b a = z ∧ block v g (s+1) (x a) + z*(q:ℤ) = t a) := by
    apply D.existsNat
    apply D.orFin
    intro s _
    apply D.orFin
    intro z _
    exact (((D.nat (s+1)).add (D.mul m D.var.snd)).eq (hn.comp D.var.fst)).and
      (((db.comp D.var.fst).eqZ (D.const z)).and
      ((((block_def hd (s+1)).comp (hx.comp D.var.fst)).addZ (D.mulNZ z D.var.snd)).eqZ
        (ht.comp D.var.fst)))
  apply (c.and (((hn.eq (D.nat 0)).and (ht.eqZ (D.const 0))).or p)).congr
  intro a
  apply and_congr_right
  intro h
  constructor
  · rintro (⟨u,w⟩|⟨q,s,_,z,_,u,w,r⟩)
    · simp [u,w,block,line_zero]
    · have j := block_repeat e h (s+1) q (by omega) u.le
      rw [u] at j
      rw [j]
      rw [←w] at r
      exact r
  · intro u
    by_cases hn : n a = 0
    · left
      exact ⟨hn,by simpa [hn,block,line_zero] using u.symm⟩
    let l := n a - 1
    have ht : l%m+1+m*(l/m) = n a := by have := Nat.mod_add_div l m; unfold l at *; omega
    right
    refine ⟨l/m,l%m,Finset.mem_range.mpr (Nat.mod_lt _ hm),b a,
      f.mem_toFinset.mpr ⟨line v (x a) 1,rfl⟩,ht,rfl,?_⟩
    have j := block_repeat e h (l%m+1) (l/m) (by omega) ht.le
    rw [ht] at j
    exact j.symm.trans u

end

section
variable {I J : Type} {A : Space I J → Prop} {v : I → ℤ}
    {g a : Space I J → ℤ} {m : ℕ}

theorem nearest (x : Space I J) (he : ∃ n, A (line v x n)) :
    ∃ n : ℕ, (A (line v x n) ∧ ClearSeg A v x n) ∨
      (A (line v x (-(n:ℤ))) ∧ ClearSeg A v (line v x (-(n:ℤ))) n) := by
  classical
  have h : ∃ n : ℕ, A (line v x n) ∨ A (line v x (-(n:ℤ))) := by
    obtain ⟨t,ht⟩ := he
    refine ⟨t.natAbs,?_⟩
    by_cases e : 0 ≤ t
    · left; rwa [show (t.natAbs:ℤ) = t by omega]
    · right; rwa [show -(t.natAbs:ℤ) = t by omega]
  let n := Nat.find h
  refine ⟨n,?_⟩
  rcases Nat.find_spec h with e|e
  · exact Or.inl ⟨e,fun i _ hi hz => Nat.find_min h hi (Or.inl hz)⟩
  · refine Or.inr ⟨e,fun i hi hi' hz => ?_⟩
    rw [←line_add,show -(n:ℤ)+i = -((n-i:ℕ):ℤ) by omega] at hz
    exact Nat.find_min h (show n-i < n by omega) (Or.inr hz)

theorem recover [Plus M] (ha : D M A) (da : D M a) (hd : D M (delta v g))
    (fin : (Set.range g).Finite) (hm : 0 < m) (he : ∀ x, ∃ n, A (line v x n))
    (eq : ∀ x, A x → g x = a x)
    (e : ∀ y, ¬A y → delta v g (line v y m) = delta v g y) : D M g := by
  have d : D M (fun z : Space I J × ℤ => ∃ n : ℕ,
      (A (line v z.1 n) ∧ ClearSeg A v z.1 n ∧
        block v g n z.1 = a (line v z.1 n) - z.2) ∨
      (A (line v z.1 (-(n:ℤ))) ∧ ClearSeg A v (line v z.1 (-(n:ℤ))) n ∧
        block v g n (line v z.1 (-(n:ℤ))) = z.2 - a (line v z.1 (-(n:ℤ))))) := by
    apply D.existsNat
    have d₁ : D M (fun z : (Space I J × ℤ) × ℕ => line v z.1.1 z.2) :=
      D.line v D.var.fst.fst D.var.snd.cast
    have d₂ : D M (fun z : (Space I J × ℤ) × ℕ => line v z.1.1 (-(z.2:ℤ))) :=
      D.line v D.var.fst.fst D.var.snd.cast.negZ
    exact ((ha.comp d₁).and (segment_def ha hd fin hm e D.var.fst.fst D.var.snd
      ((da.comp d₁).subZ D.var.fst.snd))).or
      ((ha.comp d₂).and (segment_def ha hd fin hm e d₂ D.var.snd
        (D.var.fst.snd.subZ (da.comp d₂))))
  apply D.graphZ
  apply d.congr
  rintro ⟨x,t⟩
  dsimp only
  constructor
  · rintro ⟨n,⟨hn,_,u⟩|⟨hn,_,u⟩⟩
    · rw [block,eq _ hn] at u
      omega
    · rw [block,←line_add,neg_add_cancel,line_zero,eq _ hn] at u
      omega
  · rintro rfl
    obtain ⟨n,h⟩ := nearest x (he x)
    refine ⟨n,?_⟩
    rcases h with ⟨hn,hx⟩|⟨hn,hx⟩
    · exact Or.inl ⟨hn,hx,by rw [block,eq _ hn]⟩
    · exact Or.inr ⟨hn,hx,by rw [block,←line_add,neg_add_cancel,line_zero,eq _ hn]⟩

end

section
variable {I J : Type} [Finite I] [Finite J] [Plus M] {g : Space I J → ℤ}

theorem Lower.undo (l : Lower k M I) (h : SimpleG k M g)
    (vs : List (I → ℤ)) (hn : ∀ v ∈ vs, v ≠ 0)
    (d : D (baseM k) (mixed vs g)) : D (baseM k) g := by
  induction vs generalizing g with
  | nil => exact d
  | cons v vs ih =>
    have hd := ih (h.diff v) (fun w hw => hn w (List.mem_cons_of_mem _ hw)) d
    obtain ⟨m,A,a,hm,ha,da,he,eq,e⟩ := l.mark (hn v (by simp)) h hd
    exact recover ha da hd h.fin hm he eq e

theorem Lower.raise (l : Lower k M I) (s : Same k M) :
    Transfers k M (fun x : Space I J => PowVec k x.2) := by
  classical
  intro p hp
  let P := fun x : Space I J => PowVec k x.2 ∧ p x
  have hP : D M P := (D.powVec s.power D.var.snd).and hp
  let g := fun x => if P x then (1:ℤ) else 0
  have h : SimpleG k M g := by
    refine ⟨hP.iteZ (D.const _) (D.const _),?_,?_⟩
    · apply ((Set.finite_singleton (0:ℤ)).insert 1).subset
      rintro _ ⟨x,rfl⟩
      by_cases e : P x <;> simp [g,e]
    · intro x hx
      have u : P x := by simpa [g] using hx
      exact u.1
  obtain ⟨vs,hn,d⟩ := s.mixed_transfer hP h (fun x y e => by simp only [g,e])
  exact ((l.undo h vs hn d).eqZ (D.const 1)).congr fun x => by simp [g,P]

theorem Same.transfer (s : Same k M) :
    Transfers k M (fun x : Space I J => PowVec k x.2) := by
  classical
  have u : ∀ d : ℕ, ∀ (K : Type) [Fintype K], Fintype.card K = d →
      ∀ (T : Type) [Finite T], Transfers k M (fun x : Space K T => PowVec k x.2) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro K _ hd T _ p hp
      refine Lower.raise ?_ s hp
      intro i U _ q hq
      have e : Fintype.card {j : K // j ≠ i} < d := hd ▸
        Fintype.card_subtype_lt (x := i) (p := fun j => j ≠ i) (by simp)
      exact ih _ e _ rfl U hq
  let _ := Fintype.ofFinite I
  intro p hp
  exact u _ I rfl J hp

theorem Same.collapse (s : Same k M) {p : (I → ℕ) → Prop} (h : D M p) : D (baseM k) p := by
  have a : D M (fun x : Space I Empty => p (fun i => (x.1 i).toNat)) :=
    h.comp (D.vec fun i => (D.var.fst.coord i).natPos)
  have b : D (baseM k) (fun x : I → ℕ => ((fun i => (x i:ℤ)),(0 : Empty → ℕ))) :=
    (D.vec fun i => (D.var.coord i).cast).pair (D.const _)
  apply ((s.transfer a).comp b).congr
  intro x
  simp [PowVec]

end

theorem collapse_expansion :
    ∀ (k : ℕ), 2 ≤ k → ∀ (n : ℕ) (R : Set (Fin n → ℕ)),
      (∀ X : Set (Fin 1 → ℕ), DefExp k n R X → DefBase k X) → DefBase k R := by
  intro k hk n R u
  have s : Same k (expM k n R) := ⟨hk,D.powerE k n R,fun h => D.unary_transfer u h⟩
  exact D.pred_iff.mp (s.collapse (D.added k n R))

end
end OMA.S_arxiv_2610_26409

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_26409.main :=
  OMA.S_arxiv_2610_26409.collapse_expansion
