import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-!
# ZFC inside a definable class

First construct a definable transitive inner model with choice and covering.
Then interpret ZF by quotienting the well-founded sets of a K-world.
Pull the inner model back along the quotient. Covering provides the sets
needed to transfer collection, even for relations using ambient classes.

* `InnerZF.BuildStages` constructs a continuous hierarchy with definable well-orders.
* `InnerZF.Reflection` reflects formulas along the hierarchy to obtain ZF.
* `C14Cert.innerL` verifies choice inside the union of the stages.
* `KQuot`, `KInner` and `KAmbient` carry the classes through both constructions.
-/

noncomputable section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Empty renaming elim → nilE
abbrev InnerZF.Sent := SetTheorySemisentence
abbrev InnerZF.PredN := SetTheorySemiproposition
abbrev InnerZF.TermN := Semiterm ℒₛₑₜ
abbrev InnerZF.FormN := Semiformula ℒₛₑₜ
open InnerZF

open Semiformula.Operator renaming operator → op
open Semiformula.Operator.Mem renaming mem → memOp
open Semiformula.Operator.Eq renaming eq → eqOp
open Semiformula (ballMem bexsMem)
open Subsingleton renaming elim → uniq
open Rew renaming bind → bindV
open kpair renaming dfn → kpF
open C14Cert renaming tv_bvar → bval

abbrev InnerZF.rawEv {V: Type} (m: V → V → Prop) {n: ℕ} (e: Fin n → V)
    (φ: Sent n) : Prop :=
  let tv {k} (e: Fin k → V) : TermN Empty k → V :=
    @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e nilE (fun {_} f _ _ => f.elim)
  let rl {k j} (r: Language.Set.Rel j) (v: Fin j → TermN Empty k) (e: Fin k → V) : Prop :=
    @Language.Set.Rel.rec (fun j _ => (Fin j → TermN Empty k) → Prop)
      (fun w => tv e (w 0) = tv e (w 1)) (fun w => m (tv e (w 0)) (tv e (w 1))) j r v
  @Semiformula.rec ℒₛₑₜ Empty (fun k _ => (Fin k → V) → Prop)
    (fun _ => True) (fun _ => False) (fun r v e => rl r v e) (fun r v e => ¬ rl r v e)
    (fun _ _ a b e => a e ∧ b e) (fun _ _ a b e => a e ∨ b e)
    (fun _ a e => ∀ d, a (d :> e)) (fun _ a e => ∃ d, a (d :> e)) n φ e

abbrev InnerZF.ModelsZF {V: Type} (μ: V → V → Prop) :=
  ∀ ψ ∈ 𝗭𝗙, C14Cert.exEv.choose μ Fin.elim0 nilE ψ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/reductions/Constant14.c14_upper_bound.R1.H2.R1.H1.R1.H1.R1.lean (via LTS Wiki)
namespace InnerZF

-- Credit: @LordMike
-- Port of reductions/Constant14.c14_le_20.R1.H1.R1.H1.R1.lean by its author onto the identical hypothesis statement Constant14.c14_upper_bound.R1.H2.R1.H1.R1.H1.

-- Construction of a continuous hierarchy with definable well-orders.

namespace Hierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

def H1 : Prop :=
  let ev (V: Type) (m: V → V → Prop) {n: ℕ} (e: Fin n → V) (φ: Sent n) := rawEv m e φ
  ∀ (V: Type) (μ: V → V → Prop), (∀ ψ ∈ 𝗭𝗙, ev V μ Fin.elim0 ψ) →
    ∃ φS : Sent 1,
      let S (X: V) : Prop := ev V μ ![X] φS
      let P (x: V) : Prop := ∃ X, S X ∧ μ x X
      (∀ X, S X → ∀ u v, μ v X → μ u v → μ u X) ∧
      (∀ X Y, S X → S Y → X = Y ∨ μ X Y ∨ μ Y X) ∧
      (∀ C, (∀ X, μ X C → S X) → ∃ U, S U ∧ ∀ z, μ z U ↔ ∃ X, μ X C ∧ μ z X) ∧
      (∀ A, (∀ a, μ a A → P a) → ∃ X, S X ∧ ∀ a, μ a A → μ a X) ∧
      (∀ X, S X → ∀ (k: ℕ) (ψ: Sent (k + 1)) (p: Fin k → {x // μ x X}),
        ∃ Y, S Y ∧ ∃ Z, μ Z Y ∧ ∀ u, μ u Z ↔
          ∃ hu : μ u X, ev {x // μ x X} (fun a b => μ a.1 b.1) (⟨u,hu⟩ :> p) ψ) ∧
      (∀ X, S X → ∃ R, P R ∧
        (∀ a b, μ a X → μ b X →
          ¬ ((∃ q, μ q R ∧ ev V μ ![q,a,b] kpF) ∧
             (∃ q, μ q R ∧ ev V μ ![q,b,a] kpF))) ∧
        ∀ W, (∀ w, μ w W → μ w X) → (∃ w, μ w W) →
          ∃ m, μ m W ∧ ∀ y, μ y W → y ≠ m → ∃ q, μ q R ∧ ev V μ ![q,m,y] kpF)
end Hierarchy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
namespace Stages
open C14Cert

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

def H1 : Prop :=
  let ev (V: Type) (m: V → V → Prop) {n: ℕ} (e: Fin n → V) (φ: Sent n) := rawEv m e φ
  ∃ φOp : Sent 4,
    ∀ (V: Type) (m: V → V → Prop), (∀ ψ ∈ 𝗭𝗙, ev V m Fin.elim0 ψ) →
      let tr (X: V) := ∀ u v, m v X → m u v → m u X
      let lt (R a b: V) := ∃ q, m q R ∧ ev V m ![q,a,b] kpF
      let wo (X R: V) := (∀ q, m q R → ∃ a b, m a X ∧ m b X ∧ ev V m ![q,a,b] kpF) ∧
        (∀ a b, m a X → m b X → ¬ (lt R a b ∧ lt R b a)) ∧
        ∀ W, (∀ w, m w W → m w X) → (∃ w, m w W) → ∃ x, m x W ∧ ∀ y, m y W → y ≠ x → lt R x y
      (∀ X R, ∃! p: V × V, ev V m ![X,R,p.1,p.2] φOp) ∧
      (∀ X R Y R', tr X → wo X R → ev V m ![X,R,Y,R'] φOp →
        (∀ u v, m u Y → m v u → m v X) ∧ wo Y R' ∧ (∀ q, m q R → m q R') ∧
        (∀ a b, m a X → m b Y → ¬ m b X → lt R' a b) ∧
        ∀ (k: ℕ) (ψ: Sent (k + 1)) (p: Fin k → {x // m x X}),
          ∃ Z, m Z Y ∧ ∀ u, m u Z ↔ ∃ h : m u X, ev {x // m x X} (fun a b => m a.1 b.1) (⟨u,h⟩ :> p) ψ) ∧
      ∀ (P: V → Prop), (∀ x y, P y → m x y → P x) →
        let mP (a b: {x // P x}) := m a.1 b.1
        (∀ ψ ∈ 𝗭𝗙, ev {x // P x} mP Fin.elim0 ψ) →
        ∀ X R Y R' : {x // P x}, ev {x // P x} mP ![X,R,Y,R'] φOp ↔ ev V m ![X.1,R.1,Y.1,R'.1] φOp

def H2 : Prop :=
  let ev (V: Type) (m: V → V → Prop) {n: ℕ} (e: Fin n → V) (φ: Sent n) := rawEv m e φ
  ∀ (V: Type) (m: V → V → Prop), (∀ ψ ∈ 𝗭𝗙, ev V m Fin.elim0 ψ) →
    ∀ φS : Sent 1,
      let S (X: V) := ev V m ![X] φS
      let P (x: V) := ∃ X, S X ∧ m x X
      (∀ X, S X → ∀ u v, m v X → m u v → m u X) →
      (∀ X Y, S X → S Y → X = Y ∨ m X Y ∨ m Y X) →
      (∀ C, (∀ X, m X C → S X) → ∃ U, S U ∧ ∀ z, m z U ↔ ∃ X, m X C ∧ m z X) →
      (∀ A, (∀ a, m a A → P a) → ∃ X, S X ∧ ∀ a, m a A → m a X) →
      (∀ X, S X → ∀ (k: ℕ) (ψ: Sent (k + 1)) (p: Fin k → {x // m x X}),
        ∃ Y, S Y ∧ ∃ Z, m Z Y ∧ ∀ u, m u Z ↔
          ∃ h : m u X, ev {x // m x X} (fun a b => m a.1 b.1) (⟨u,h⟩ :> p) ψ) →
      ∀ ψ ∈ 𝗭𝗙, ev {x // P x} (fun a b => m a.1 b.1) Fin.elim0 ψ

lemma ev_eq_raw {V: Type} (μ: V → V → Prop) :
    ∀ {m: ℕ} (φ: FormN Empty m) (e: Fin m → V),
      exEv.choose μ e nilE φ ↔
        rawEv μ e φ := by
  have htv : ∀ {k: ℕ} (e': Fin k → V) (t: TermN Empty k),
      exTv.choose e' nilE t =
        @Semiterm.rec ℒₛₑₜ Empty k (fun _ => V) e' nilE (fun {_} f _ _ => f.elim) t := by
    intro k e' t
    cases t with
    | bvar i => exact bval e' nilE i
    | fvar x => exact x.elim
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro e; exact ev_verum_raw μ e nilE
  | falsum => intro e; exact ev_falsum_raw μ e nilE
  | rel r v => intro e; cases r <;> simp only [ev_rel_eq, ev_rel_mem, htv]
  | nrel r v => intro e; cases r <;> simp only [ev_nrel_eq, ev_nrel_mem, htv]
  | and φ ψ ih1 ih2 => intro e; exact (ev_and_raw μ e nilE φ ψ).trans (and_congr (ih1 e) (ih2 e))
  | or φ ψ ih1 ih2 => intro e; exact (ev_or_raw μ e nilE φ ψ).trans (or_congr (ih1 e) (ih2 e))
  | all φ ih => intro e; exact (ev_all_raw μ e nilE φ).trans (forall_congr' fun d => ih (d :> e))
  | exs φ ih => intro e; exact (ev_exs_raw μ e nilE φ).trans (exists_congr fun d => ih (d :> e))

section Helpers

/- ## Part 1: Zero-def Tarski Semantics & Structural Combinators -/

open C14Cert
lemma exRelativize (φP: Sent 1) :
    ∃ rel : ∀ {ξ: Type} {m: ℕ}, FormN ξ m → FormN ξ m,
      ∀ {V: Type} (μ: V → V → Prop) (P: V → Prop),
        (∀ x: V, P x ↔ exEv.choose μ ![x] nilE φP) →
        ∀ {ξ: Type} {m: ℕ} (e: Fin m → {x // P x}) (ε: ξ → {x // P x})
          (ψ: FormN ξ m),
          exEv.choose μ (fun i => (e i).1) (fun x => (ε x).1) (rel ψ) ↔
          exEv.choose (fun a b: {x // P x} => μ a.1 b.1) e ε ψ := by
  let pAt0 : ∀ {ξ: Type} {m: ℕ}, FormN ξ (m + 1) :=
    fun {ξ} {m} => bindV (fun _: Fin 1 => (#0: TermN ξ (m + 1))) nilE ▹ φP
  let rel : ∀ {ξ: Type} {m: ℕ}, FormN ξ m → FormN ξ m :=
    fun {ξ} {m} ψ =>
      @Semiformula.rec ℒₛₑₜ ξ (fun n _ => FormN ξ n)
        Semiformula.verum Semiformula.falsum
        (fun r v => Semiformula.rel r v) (fun r v => Semiformula.nrel r v)
        (fun _ _ a b => Semiformula.and a b) (fun _ _ a b => Semiformula.or a b)
        (fun _ a => Semiformula.all (∼pAt0 ⋎ a)) (fun _ a => Semiformula.exs (pAt0 ⋏ a)) m ψ
  have htv : ∀ {V: Type} (P: V → Prop) {ξ: Type} {m: ℕ}
      (e: Fin m → {x // P x}) (ε: ξ → {x // P x}) (t: TermN ξ m),
      exTv.choose (fun i => (e i).1) (fun x => (ε x).1) t = (exTv.choose e ε t).1 := by
    intro V P ξ m e ε t; cases t with
    | bvar i => rw [bval, bval]
    | fvar x => rw [tv_fvar, tv_fvar]
    | func f _ => exact f.elim
  refine ⟨rel,?_⟩
  intro V μ P hP ξ m e ε ψ
  induction ψ with
  | verum => change exEv.choose μ _ _ Semiformula.verum ↔ _; rw [ev_verum_raw, ev_verum_raw]
  | falsum => change exEv.choose μ _ _ Semiformula.falsum ↔ _; rw [ev_falsum_raw, ev_falsum_raw]
  | rel r v =>
    cases r with
    | eq => change exEv.choose μ _ _ (Semiformula.rel Language.Set.Rel.eq v) ↔ _; rw [ev_rel_eq, ev_rel_eq, htv P e ε (v 0), htv P e ε (v 1), Subtype.ext_iff]
    | mem => change exEv.choose μ _ _ (Semiformula.rel Language.Set.Rel.mem v) ↔ _; rw [ev_rel_mem, ev_rel_mem, htv P e ε (v 0), htv P e ε (v 1)]
  | nrel r v =>
    cases r with
    | eq => change exEv.choose μ _ _ (Semiformula.nrel Language.Set.Rel.eq v) ↔ _; rw [ev_nrel_eq, ev_nrel_eq, htv P e ε (v 0), htv P e ε (v 1), ne_eq, ne_eq, Subtype.ext_iff]
    | mem => change exEv.choose μ _ _ (Semiformula.nrel Language.Set.Rel.mem v) ↔ _; rw [ev_nrel_mem, ev_nrel_mem, htv P e ε (v 0), htv P e ε (v 1)]
  | and ψ₁ ψ₂ ih1 ih2 => change exEv.choose μ _ _ (Semiformula.and (rel ψ₁) (rel ψ₂)) ↔ _; rw [ev_and_raw, ev_and_raw]; exact and_congr (ih1 e) (ih2 e)
  | or ψ₁ ψ₂ ih1 ih2 => change exEv.choose μ _ _ (Semiformula.or (rel ψ₁) (rel ψ₂)) ↔ _; rw [ev_or_raw, ev_or_raw]; exact or_congr (ih1 e) (ih2 e)
  | all ψ₁ ih =>
    change exEv.choose μ _ _ (Semiformula.all (∼pAt0 ⋎ rel ψ₁)) ↔ _
    rw [ev_all_raw, ev_all_raw]
    have hp0_iff : ∀ (d: V), exEv.choose μ (d :> fun i => (e i).1) (fun x => (ε x).1) pAt0 ↔ P d := by
      intro d; dsimp only [pAt0]; rw [ev_rew]
      refine (ev_congr _ _ (show _ = ![d] from ?_) (uniq _ nilE)).trans ?_
      · funext i; fin_cases i; exact bval _ _ 0
      rw [← hP d]
    constructor
    · intro h d
      have hd := (ev_or μ (d.1 :> fun i => (e i).1) (fun x => (ε x).1) _ _).mp (h d.1)
      rcases hd with hnp | hrel
      · exact False.elim ((ev_neg μ _ _ _).mp hnp ((hp0_iff d.1).mpr d.2))
      · have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
        rw [← hcons] at hrel; exact (ih (d :> e)).mp hrel
    · intro h d
      rw [ev_or, ev_neg, hp0_iff d]
      by_cases hd : P d
      · right
        have hcons : (fun i => ((⟨d,hd⟩ :> e) i).1) = (d :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
        rw [← hcons]; exact (ih (⟨d,hd⟩ :> e)).mpr (h ⟨d,hd⟩)
      · exact Or.inl hd
  | exs ψ₁ ih =>
    change exEv.choose μ _ _ (Semiformula.exs (pAt0 ⋏ rel ψ₁)) ↔ _
    rw [ev_exs_raw, ev_exs_raw]
    have hp0_iff : ∀ (d: V), exEv.choose μ (d :> fun i => (e i).1) (fun x => (ε x).1) pAt0 ↔ P d := by
      intro d; dsimp only [pAt0]; rw [ev_rew]
      refine (ev_congr _ _ (show _ = ![d] from ?_) (uniq _ nilE)).trans ?_
      · funext i; fin_cases i; exact bval _ _ 0
      rw [← hP d]
    constructor
    · rintro ⟨d,hd⟩
      rcases (ev_and μ _ _ _ _).mp hd with ⟨hp0,hrel⟩
      have hdP : P d := (hp0_iff d).mp hp0
      refine ⟨⟨d,hdP⟩, ?_⟩
      have hcons : (fun i => ((⟨d,hdP⟩ :> e) i).1) = (d :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
      rw [← hcons] at hrel; exact (ih (⟨d,hdP⟩ :> e)).mp hrel
    · rintro ⟨d,hd⟩
      refine ⟨d.1, (ev_and μ _ _ _ _).mpr ⟨(hp0_iff d.1).mpr d.2,?_⟩⟩
      have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := funext fun i => by cases i using Fin.cases <;> rfl
      rw [← hcons]; exact (ih (d :> e)).mpr hd
lemma zf_rep {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ)
    (φ: PredN 2) (ε: ℕ → V)
    (hfunc: ∀ x : V, ∃! y : V, exEv.choose μ ![x,y] ε φ) (X: V) :
    ∃ Y : V, ∀ y : V, μ y Y ↔ ∃ x : V, μ x X ∧ exEv.choose μ ![x,y] ε φ := by
  obtain ⟨v0,_⟩ := zf_empty hZF
  have h := hZF (Axiom.replacementSchema φ) (ZermeloFraenkel.axiom_of_replacement φ)
  unfold Axiom.replacementSchema at h
  have h1 := (ev_univCl_iff μ v0 _).mp h ε; rw [ev_imp] at h1
  have hdom : exEv.choose μ Fin.elim0 ε “∀ x, ∃! y, !φ x y” := by
    rw [ev_all]; intro x; rw [ev_existsUnique]
    obtain ⟨y,hy,huniq⟩ := hfunc x
    refine ⟨y,?_,fun z hz => ?_⟩
    · dsimp only; rw [ev_subst]; refine (ev_congr μ φ ?_ rfl).mpr hy
      funext i; fin_cases i <;> exact bval _ _ _
    · dsimp only at hz; rw [ev_subst] at hz; apply huniq z
      refine (ev_congr μ φ ?_ rfl).mp hz
      funext i; fin_cases i <;> exact bval _ _ _
  have h2 := h1 hdom; rw [ev_all] at h2; have h3 := h2 X; rw [ev_exs] at h3
  obtain ⟨Y,hY⟩ := h3; refine ⟨Y,fun y => ?_⟩; rw [ev_all] at hY; have hy := hY y
  rw [ev_iff, ev_mem_op, ev_bexsMem, bval, bval, bval] at hy
  refine hy.trans (exists_congr fun x => and_congr Iff.rfl ?_)
  rw [ev_subst]; refine ev_congr μ φ ?_ rfl
  funext i; fin_cases i <;> exact bval _ _ _

lemma no_two_cycle {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ) {x y: V} (hxy: μ x y) :
    ¬ μ y x := by
  obtain ⟨d,hd⟩ := zf_pair hZF x y
  obtain ⟨m,hmd,hmMin⟩ := zf_found hZF d ⟨x,(hd x).mpr (Or.inl rfl)⟩
  rcases (hd m).mp hmd with rfl | rfl
  · exact hmMin y ((hd y).mpr (Or.inr rfl))
  · exact False.elim (hmMin x ((hd x).mpr (Or.inl rfl)) hxy)

/- ## Part 3: Von Neumann Ordinals (`exIsOrd`, `exIsLimit`) & Transfinite Induction -/

lemma exIsOrd :
    ∃ φOrd : Sent 1,
      ∀ (V: Type) (μ: V → V → Prop) (x: V),
        exEv.choose μ ![x] nilE φOrd ↔
          (∀ a, μ a x → ∀ b, μ b a → μ b x) ∧
          (∀ a, μ a x → ∀ b, μ b a → ∀ c, μ c b → μ c a) := by
  let isTr : Sent 1 :=
    ballMem #0 (ballMem #0
      (op memOp ![#0,#2]))
  let φOrd : Sent 1 :=
    isTr ⋏ ballMem #0
      (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE ▹ isTr)
  have hTr : ∀ (V: Type) (μ: V → V → Prop) (u: V),
      exEv.choose μ ![u] nilE isTr ↔ ∀ a, μ a u → ∀ b, μ b a → μ b u := by
    intro V μ u; dsimp only [isTr]
    rw [ev_ballMem, bval]; refine forall_congr' fun a => imp_congr Iff.rfl ?_
    rw [ev_ballMem, bval]; refine forall_congr' fun b => imp_congr Iff.rfl ?_
    rw [ev_mem_op, bval, bval]; rfl
  refine ⟨φOrd,fun V μ x => ?_⟩
  dsimp only [φOrd]; rw [ev_and]
  refine and_congr (hTr V μ x) ?_
  rw [ev_ballMem, bval]; refine forall_congr' fun a => imp_congr Iff.rfl ?_
  rw [ev_rew]
  refine (ev_congr _ _ (show _ = ![a] from ?_) (uniq _ nilE)).trans ?_
  · funext i; fin_cases i; exact bval _ _ 0
  exact hTr V μ a

lemma exIsLimit :
    ∃ φLim : Sent 1,
      ∀ (V: Type) (μ: V → V → Prop) (x: V),
        exEv.choose μ ![x] nilE φLim ↔
          (∃ z, μ z x) ∧
          (∀ β, μ β x → ∃ γ, μ γ x ∧ ∀ z, μ z γ ↔ z = β ∨ μ z β) := by
  let φLim : Sent 1 :=
    (isNonempty ⇜ ![#0]) ⋏
      ballMem #0 (bexsMem #1 (isSucc ⇜ ![#0,#1]))
  refine ⟨φLim,fun V μ x => ?_⟩
  dsimp only [φLim]; rw [ev_and, ev_isNonempty, bval]
  refine and_congr Iff.rfl ?_
  rw [ev_ballMem, bval]; refine forall_congr' fun β => imp_congr Iff.rfl ?_
  rw [ev_bexsMem, bval]; refine exists_congr fun γ => and_congr Iff.rfl ?_
  rw [ev_isSucc, bval, bval]; rfl

lemma isOrd_abs_trans {V: Type} {μ: V → V → Prop} (T: V → Prop)
    (hT: ∀ u v, T v → μ u v → T u) (x: V) (hx: T x) :
    exEv.choose (fun a b: {v // T v} => μ a.1 b.1) ![⟨x,hx⟩] nilE exIsOrd.choose ↔
    exEv.choose μ ![x] nilE exIsOrd.choose := by
  rw [exIsOrd.choose_spec {v // T v} _ ⟨x,hx⟩, exIsOrd.choose_spec V μ x]
  refine and_congr ?_ ?_
  · exact ⟨fun h a ha b hb => h ⟨a,hT a x hx ha⟩ ha ⟨b,hT b a (hT a x hx ha) hb⟩ hb,
      fun h a ha b hb => h a.1 ha b.1 hb⟩
  · exact ⟨fun h a ha b hb c hc =>
        have haT := hT a x hx ha
        have hbT := hT b a haT hb
        h ⟨a,haT⟩ ha ⟨b,hbT⟩ hb ⟨c,hT c b hbT hc⟩ hc,
      fun h a ha b hb c hc => h a.1 ha b.1 hb c.1 hc⟩

lemma ord_empty {V: Type} {μ: V → V → Prop} {e: V} (he: ∀ z, ¬ μ z e) :
    exEv.choose μ ![e] nilE exIsOrd.choose := by
  rw [exIsOrd.choose_spec]
  exact ⟨fun a ha => False.elim (he a ha),fun a ha => False.elim (he a ha)⟩

lemma ord_mem {V: Type} {μ: V → V → Prop} {α β: V}
    (hα: exEv.choose μ ![α] nilE exIsOrd.choose) (hβα: μ β α) :
    exEv.choose μ ![β] nilE exIsOrd.choose := by
  rw [exIsOrd.choose_spec] at hα ⊢
  exact ⟨fun a ha b hb => hα.2 β hβα a ha b hb,
    fun a ha b hb c hc => hα.2 a (hα.1 β hβα a ha) b hb c hc⟩

lemma ord_succ {V: Type} {μ: V → V → Prop} {α α': V}
    (hα: exEv.choose μ ![α] nilE exIsOrd.choose)
    (hα': ∀ z, μ z α' ↔ z = α ∨ μ z α) :
    exEv.choose μ ![α'] nilE exIsOrd.choose := by
  rw [exIsOrd.choose_spec] at hα ⊢
  refine ⟨fun a ha b hb => ?_,fun a ha b hb c hc => ?_⟩
  · rcases (hα' a).mp ha with rfl | haα
    · exact (hα' b).mpr (Or.inr hb)
    · exact (hα' b).mpr (Or.inr (hα.1 a haα b hb))
  · rcases (hα' a).mp ha with rfl | haα
    · exact hα.1 b hb c hc
    · exact hα.2 a haα b hb c hc

lemma ord_union {V: Type} {μ: V → V → Prop} {A U: V}
    (hA: ∀ β, μ β A → exEv.choose μ ![β] nilE exIsOrd.choose)
    (hU: ∀ z, μ z U ↔ ∃ β, μ β A ∧ μ z β) :
    exEv.choose μ ![U] nilE exIsOrd.choose := by
  rw [exIsOrd.choose_spec]
  refine ⟨fun a ha b hb => ?_,fun a ha b hb c hc => ?_⟩
  · obtain ⟨β,hβA,haβ⟩ := (hU a).mp ha
    exact (hU b).mpr ⟨β,hβA,((exIsOrd.choose_spec V μ β).mp (hA β hβA)).1 a haβ b hb⟩
  · obtain ⟨β,hβA,haβ⟩ := (hU a).mp ha
    exact ((exIsOrd.choose_spec V μ β).mp (hA β hβA)).2 a haβ b hb c hc

lemma ord_trans_ind {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ)
    (φ: PredN 1) (ε: ℕ → V)
    (hstep: ∀ α : V, exEv.choose μ ![α] nilE exIsOrd.choose →
      (∀ β: V, μ β α → exEv.choose μ ![β] ε φ) → exEv.choose μ ![α] ε φ) :
    ∀ α : V, exEv.choose μ ![α] nilE exIsOrd.choose → exEv.choose μ ![α] ε φ := by
  intro α hα
  by_contra hnot
  obtain ⟨α',hα'⟩ := exists_succ hZF α
  obtain ⟨B,hB⟩ := zf_sep hZF (∼φ) ε α'
  have hB_iff : ∀ γ : V, μ γ B ↔ (γ = α ∨ μ γ α) ∧ ¬ exEv.choose μ ![γ] ε φ := by
    intro γ; rw [hB, hα', ev_neg]
  obtain ⟨m,hmB,hmMin⟩ := zf_found hZF B ⟨α, (hB_iff α).mpr ⟨Or.inl rfl,hnot⟩⟩
  obtain ⟨hmα,hmnφ⟩ := (hB_iff m).mp hmB
  have hmOrd : exEv.choose μ ![m] nilE exIsOrd.choose := by
    rcases hmα with rfl | hmα'
    · exact hα
    · exact ord_mem hα hmα'
  apply hmnφ
  refine hstep m hmOrd fun β hβm => ?_
  by_contra hβnφ
  have hβα : μ β α := by
    rcases hmα with rfl | hmα'
    · exact hβm
    · exact ((exIsOrd.choose_spec V μ α).mp hα).1 m hmα' β hβm
  exact hmMin β ((hB_iff β).mpr ⟨Or.inr hβα,hβnφ⟩) hβm

lemma ord_trichotomy {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ) :
    ∀ α β : V, exEv.choose μ ![α] nilE exIsOrd.choose →
      exEv.choose μ ![β] nilE exIsOrd.choose →
      α = β ∨ μ α β ∨ μ β α := by
  have hExt := zf_ext hZF
  obtain ⟨v0,_⟩ := zf_empty hZF
  let φIn : PredN 1 :=
    (op eqOp ![(&0: TermN ℕ 1),#0]) ⋎
    ((op memOp ![(&0: TermN ℕ 1),#0]) ⋎
     (op memOp ![#0,(&0: TermN ℕ 1)]))
  let φOut : PredN 1 :=
    ∀¹ ((bindV ![#0] nilE ▹ exIsOrd.choose) 🡒
      ((op eqOp ![#1,#0]) ⋎
       ((op memOp ![#1,#0]) ⋎
        (op memOp ![#0,#1]))))
  have hOut_iff : ∀ α : V, exEv.choose μ ![α] (fun _ => v0) φOut ↔
      ∀ β : V, exEv.choose μ ![β] nilE exIsOrd.choose → α = β ∨ μ α β ∨ μ β α := by
    intro α; dsimp only [φOut]; rw [ev_all]
    refine forall_congr' fun β => ?_
    rw [ev_imp, ev_rew, ev_or, ev_or, ev_eq_op, ev_mem_op, ev_mem_op, bval, bval]
    refine imp_congr ?_ Iff.rfl
    have he1 : (fun i: Fin 1 => exTv.choose (β :> ![α]) (fun _: ℕ => v0)
        (bindV ![#0] nilE #i)) = ![β] := by funext i; fin_cases i; exact bval _ _ 0
    have hε1 : (fun w: Empty => exTv.choose (β :> ![α]) (fun _: ℕ => v0)
        (bindV ![#0] nilE &w)) = nilE := by exact uniq _ _
    rw [he1, hε1]
  have hIn_iff : ∀ α β : V, exEv.choose μ ![β] (fun _ => α) φIn ↔ α = β ∨ μ α β ∨ μ β α := by
    intro α β; dsimp only [φIn]
    rw [ev_or, ev_or, ev_eq_op, ev_mem_op, ev_mem_op, tv_fvar, bval]; rfl
  have hAll : ∀ α : V, exEv.choose μ ![α] nilE exIsOrd.choose →
      exEv.choose μ ![α] (fun _ => v0) φOut := by
    refine ord_trans_ind hZF φOut (fun _ => v0) fun α hα ihOut => (hOut_iff α).mpr ?_
    have hIn : ∀ β : V, exEv.choose μ ![β] nilE exIsOrd.choose →
        exEv.choose μ ![β] (fun _ => α) φIn := by
      refine ord_trans_ind hZF φIn (fun _ => α) fun β hβ ihIn => (hIn_iff α β).mpr ?_
      by_cases h1 : ∃ β', μ β' β ∧ (α = β' ∨ μ α β')
      · obtain ⟨β',hβ'β,hαβ'⟩ := h1
        refine Or.inr (Or.inl ?_)
        rcases hαβ' with rfl | hαβ'
        · exact hβ'β
        · exact ((exIsOrd.choose_spec V μ β).mp hβ).1 β' hβ'β α hαβ'
      · have hβα_sub : ∀ β', μ β' β → μ β' α := fun β' hβ'β => by
          rcases (hIn_iff α β').mp (ihIn β' hβ'β) with hEq | hlt | hgt
          · exact False.elim (h1 ⟨β',hβ'β,Or.inl hEq⟩)
          · exact False.elim (h1 ⟨β',hβ'β,Or.inr hlt⟩)
          · exact hgt
        by_cases h2 : ∃ α', μ α' α ∧ ¬ μ α' β
        · obtain ⟨α',hα'α,hα'nβ⟩ := h2
          rcases (hOut_iff α').mp (ihOut α' hα'α) β hβ with hEq | hlt | hgt
          · exact Or.inr (Or.inr (hEq ▸ hα'α))
          · exact False.elim (hα'nβ hlt)
          · exact Or.inr (Or.inr (((exIsOrd.choose_spec V μ α).mp hα).1 α' hα'α β hgt))
        · refine Or.inl ((hExt α β).mpr fun z => ⟨fun hzα => ?_,fun hzβ => hβα_sub z hzβ⟩)
          by_contra hznβ; exact h2 ⟨z,hzα,hznβ⟩
    exact fun β hβ => (hIn_iff α β).mp (hIn β hβ)
  exact fun α β hα hβ => (hOut_iff α).mp (hAll α hα) β hβ

lemma ord_subset_le {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ) {α β: V}
    (hα: exEv.choose μ ![α] nilE exIsOrd.choose)
    (hβ: exEv.choose μ ![β] nilE exIsOrd.choose)
    (hsub: ∀ z, μ z α → μ z β) : α = β ∨ μ α β := by
  rcases ord_trichotomy hZF α β hα hβ with rfl | h1 | h2
  · exact Or.inl rfl
  · exact Or.inr h1
  · exact False.elim (no_self_mem hZF β (hsub β h2))

lemma ord_cases {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ) {α: V}
    (hα: exEv.choose μ ![α] nilE exIsOrd.choose) :
    (∀ z, ¬ μ z α) ∨
    (∃ β, μ β α ∧ ∀ z, μ z α ↔ z = β ∨ μ z β) ∨
    exEv.choose μ ![α] nilE exIsLimit.choose := by
  by_cases hemp : ∀ z, ¬ μ z α
  · exact Or.inl hemp
  · push Not at hemp
    by_cases hmax : ∃ β, μ β α ∧ ∀ γ, μ γ α → γ = β ∨ μ γ β
    · obtain ⟨β,hβα,hβmax⟩ := hmax
      refine Or.inr (Or.inl ⟨β, hβα, fun z => ⟨hβmax z,fun h => ?_⟩⟩)
      rcases h with rfl | hzβ
      · exact hβα
      · exact ((exIsOrd.choose_spec V μ α).mp hα).1 β hβα z hzβ
    · refine Or.inr (Or.inr ((exIsLimit.choose_spec V μ α).mpr ⟨hemp,fun β hβα => ?_⟩))
      obtain ⟨β',hβ'⟩ := exists_succ hZF β
      have hβ'Ord : exEv.choose μ ![β'] nilE exIsOrd.choose := ord_succ (ord_mem hα hβα) hβ'
      have hnotmax : ∃ γ, μ γ α ∧ ¬ (γ = β ∨ μ γ β) := by
        by_contra hall; push Not at hall; exact hmax ⟨β,hβα,hall⟩
      obtain ⟨γ,hγα,hγnot⟩ := hnotmax
      have hβγ : μ β γ := by
        rcases ord_trichotomy hZF γ β (ord_mem hα hγα) (ord_mem hα hβα) with h1 | h2 | h3
        · exact False.elim (hγnot (Or.inl h1))
        · exact False.elim (hγnot (Or.inr h2))
        · exact h3
      have hβ'sub : ∀ z, μ z β' → μ z γ := fun z hz => by
        rcases (hβ' z).mp hz with rfl | hzβ
        · exact hβγ
        · exact ((exIsOrd.choose_spec V μ γ).mp (ord_mem hα hγα)).1 β hβγ z hzβ
      rcases ord_subset_le hZF hβ'Ord (ord_mem hα hγα) hβ'sub with rfl | hβ'γ
      · exact ⟨β',hγα,hβ'⟩
      · exact ⟨β',((exIsOrd.choose_spec V μ α).mp hα).1 γ hγα β' hβ'γ,hβ'⟩

/- ## Part 4: Generic Transfinite Recursion Along `Ord` (`exTransfiniteL`) -/

lemma exists_insert {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ) (a A: V) :
    ∃ B : V, ∀ z : V, μ z B ↔ z = a ∨ μ z A := by
  obtain ⟨s,hs⟩ := zf_pair hZF a a
  obtain ⟨d,hd⟩ := zf_pair hZF s A
  obtain ⟨B,hB⟩ := zf_union hZF d
  refine ⟨B,fun z => ?_⟩; rw [hB]
  constructor
  · rintro ⟨w,hwd,hzw⟩
    rcases (hd w).mp hwd with rfl | rfl
    · rcases (hs z).mp hzw with rfl | rfl <;> exact Or.inl rfl
    · exact Or.inr hzw
  · rintro (rfl | hzA)
    · exact ⟨s,(hd s).mpr (Or.inl rfl),(hs _).mpr (Or.inl rfl)⟩
    · exact ⟨A,(hd A).mpr (Or.inr rfl),hzA⟩

lemma exIsWO :
    ∃ φWO : Sent 2,
      ∀ (V: Type) (μ: V → V → Prop) (X R: V),
        exEv.choose μ ![X,R] nilE φWO ↔
          (∀ q, μ q R → ∃ a b, μ a X ∧ μ b X ∧
            exEv.choose μ ![q,a,b] nilE kpF) ∧
          (∀ a b, μ a X → μ b X →
            ¬ ((∃ q, μ q R ∧ exEv.choose μ ![q,a,b] nilE kpF) ∧
               (∃ q, μ q R ∧ exEv.choose μ ![q,b,a] nilE kpF))) ∧
          (∀ W, (∀ w, μ w W → μ w X) → (∃ w, μ w W) →
            ∃ m, μ m W ∧ ∀ y, μ y W → y ≠ m →
              ∃ q, μ q R ∧ exEv.choose μ ![q,m,y] nilE kpF) := by
  let cDom : Sent 2 :=
    ballMem #1
      (bexsMem #1
        (bexsMem #2 (bindV ![#2,#1,#0] nilE ▹ kpF)))
  let cAsym : Sent 2 :=
    ballMem #0 (ballMem #1
      (∼((bexsMem #3 (bindV ![#0,#2,#1] nilE ▹ kpF)) ⋏
         (bexsMem #3 (bindV ![#0,#1,#2] nilE ▹ kpF)))))
  let cMin : Sent 2 :=
    ∀¹ ((bindV ![#0,#1] nilE ▹ isSubsetOf) 🡒
      ((bindV ![#0] nilE ▹ isNonempty) 🡒
        bexsMem #0
          (ballMem #1
            ((op eqOp ![#0,#1]) ⋎
             (bexsMem #4 (bindV ![#0,#2,#1] nilE ▹ kpF))))))
  refine ⟨cDom ⋏ (cAsym ⋏ cMin),fun V μ X R => ?_⟩
  rw [ev_and, ev_and]; refine and_congr ?_ (and_congr ?_ ?_)
  · dsimp only [cDom]; rw [ev_ballMem, bval]; refine forall_congr' fun q => imp_congr Iff.rfl ?_
    rw [ev_bexsMem, bval]; refine exists_congr fun a => ?_
    rw [ev_bexsMem, bval]
    constructor
    · rintro ⟨ha,b,hb,hk⟩; rw [ev_rew] at hk
      exact ⟨b, ha, hb, (ev_congr μ kpF
        (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)).mp hk⟩
    · rintro ⟨b,ha,hb,hk⟩; refine ⟨ha,b,hb,?_⟩; rw [ev_rew]
      exact (ev_congr μ kpF
        (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)).mpr hk
  · dsimp only [cAsym]; rw [ev_ballMem, bval]
    have hstep : ∀ a, μ a X → (exEv.choose μ (a :> ![X,R]) nilE
        (ballMem #1
          (∼((bexsMem #3 (bindV ![#0,#2,#1] nilE ▹ kpF)) ⋏
             (bexsMem #3 (bindV ![#0,#1,#2] nilE ▹ kpF))))) ↔
        ∀ b, μ b X → ¬ ((∃ q, μ q R ∧ exEv.choose μ ![q,a,b] nilE kpF) ∧
          (∃ q, μ q R ∧ exEv.choose μ ![q,b,a] nilE kpF))) := by
      intro a _; rw [ev_ballMem, bval]; refine forall_congr' fun b => imp_congr Iff.rfl ?_
      rw [ev_neg, ev_and, ev_bexsMem, ev_bexsMem, bval]
      refine not_congr (and_congr (exists_congr fun q => and_congr Iff.rfl ?_)
        (exists_congr fun q => and_congr Iff.rfl ?_))
      · rw [ev_rew]
        exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
      · rw [ev_rew]
        exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
    exact ⟨fun h a b ha hb => (hstep a ha).mp (h a ha) b hb,
      fun h a ha => (hstep a ha).mpr fun b hb => h a b ha hb⟩
  · dsimp only [cMin]; rw [ev_all]; refine forall_congr' fun W => ?_
    rw [ev_imp, ev_imp, ev_rew, ev_rew, ev_bexsMem, bval]
    have hSub : exEv.choose μ (fun i => exTv.choose (W :> ![X,R]) nilE (bindV ![#0,#1] nilE #i))
        (fun w => exTv.choose (W :> ![X,R]) nilE (bindV ![#0,#1] nilE &w)) isSubsetOf ↔
        ∀ w, μ w W → μ w X := by
      refine (ev_congr _ _ (show _ = ![W,X] from ?_) (uniq _ nilE)).trans ?_
      · funext i; fin_cases i <;> exact bval _ _ _
      unfold isSubsetOf; rw [ev_ballMem, bval]
      refine forall_congr' fun w => imp_congr Iff.rfl ?_; rw [ev_mem_op, bval, bval]; rfl
    have hNe : exEv.choose μ (fun i => exTv.choose (W :> ![X,R]) nilE (bindV ![#0] nilE #i))
        (fun w => exTv.choose (W :> ![X,R]) nilE (bindV ![#0] nilE &w)) isNonempty ↔
        ∃ w, μ w W := by
      have he1 : (fun i: Fin 1 => exTv.choose (W :> ![X,R]) nilE (bindV ![#0] nilE #i)) = ![W] := by
        funext i; fin_cases i; exact bval _ _ 0
      have hε1 : (fun w: Empty => exTv.choose (W :> ![X,R]) nilE (bindV ![#0] nilE &w)) = nilE := by
        exact uniq _ _
      rw [he1, hε1]; unfold isNonempty; rw [ev_exs]; refine exists_congr fun w => ?_; rw [ev_mem_op, bval, bval]; rfl
    rw [hSub, hNe]
    refine imp_congr Iff.rfl (imp_congr Iff.rfl (exists_congr fun m => and_congr Iff.rfl ?_))
    rw [ev_ballMem, bval]; refine forall_congr' fun y => imp_congr Iff.rfl ?_
    rw [ev_or, ev_eq_op, bval, bval]
    change (y = m ∨ _) ↔ _
    have hne_or : ∀ Q : Prop, (y = m ∨ Q) ↔ (y ≠ m → Q) := fun Q => by tauto
    rw [hne_or]; refine imp_congr Iff.rfl ?_
    rw [ev_bexsMem, bval]; refine exists_congr fun q => and_congr Iff.rfl ?_
    rw [ev_rew]
    exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)

lemma exLAttempt (φOp: Sent 4) :
    ∃ φAtt : Sent 3,
      ∀ (V: Type) (μ: V → V → Prop) (fL fR α: V),
        exEv.choose μ ![fL,fR,α] nilE φAtt ↔
          (∀ e, (∀ y, ¬ μ y e) →
            (∃ p, μ p fL ∧ exEv.choose μ ![p,e,e] nilE kpF) ∧
            (∃ q, μ q fR ∧ exEv.choose μ ![q,e,e] nilE kpF)) ∧
          (∀ β, μ β α → ∀ β', (∀ z, μ z β' ↔ z = β ∨ μ z β) →
            ∀ X R,
              (∃ p, μ p fL ∧ exEv.choose μ ![p,β,X] nilE kpF) →
              (∃ q, μ q fR ∧ exEv.choose μ ![q,β,R] nilE kpF) →
              ∀ Y R', exEv.choose μ ![X,R,Y,R'] nilE φOp →
                (∃ p', μ p' fL ∧ exEv.choose μ ![p',β',Y] nilE kpF) ∧
                (∃ q', μ q' fR ∧ exEv.choose μ ![q',β',R'] nilE kpF)) ∧
          (∀ lam, (lam = α ∨ μ lam α) →
            exEv.choose μ ![lam] nilE exIsLimit.choose →
            ∀ UL UR,
              (∀ z, μ z UL ↔ ∃ β, μ β lam ∧ ∃ X,
                (∃ p, μ p fL ∧ exEv.choose μ ![p,β,X] nilE kpF) ∧ μ z X) →
              (∀ z, μ z UR ↔ ∃ β, μ β lam ∧ ∃ R,
                (∃ q, μ q fR ∧ exEv.choose μ ![q,β,R] nilE kpF) ∧ μ z R) →
              (∃ p, μ p fL ∧ exEv.choose μ ![p,lam,UL] nilE kpF) ∧
              (∃ q, μ q fR ∧ exEv.choose μ ![q,lam,UR] nilE kpF)) ∧
          (∀ β, (β = α ∨ μ β α) →
            (∀ X₁ X₂,
              (∃ p, μ p fL ∧ exEv.choose μ ![p,β,X₁] nilE kpF) →
              (∃ p, μ p fL ∧ exEv.choose μ ![p,β,X₂] nilE kpF) → X₁ = X₂) ∧
            (∀ R₁ R₂,
              (∃ q, μ q fR ∧ exEv.choose μ ![q,β,R₁] nilE kpF) →
              (∃ q, μ q fR ∧ exEv.choose μ ![q,β,R₂] nilE kpF) → R₁ = R₂)) := by
  let cZero : Sent 3 :=
    ∀¹ ((bindV ![#0] nilE ▹ isEmpty) 🡒
      ((bexsMem #1 (bindV ![#0,#1,#1] nilE ▹ kpF)) ⋏
       (bexsMem #2 (bindV ![#0,#1,#1] nilE ▹ kpF))))
  let cSucc : Sent 3 :=
    ballMem #2
      (∀¹ ((bindV ![#0,#1] nilE ▹ isSucc) 🡒
        ∀¹ (∀¹ ((bexsMem #4 (bindV ![#0,#4,#2] nilE ▹ kpF)) 🡒
          (bexsMem #5 (bindV ![#0,#4,#1] nilE ▹ kpF)) 🡒
          ∀¹ (∀¹ ((bindV ![#3,#2,#1,#0] nilE ▹ φOp) 🡒
            ((bexsMem #6 (bindV ![#0,#5,#2] nilE ▹ kpF)) ⋏
             (bexsMem #7 (bindV ![#0,#5,#1] nilE ▹ kpF)))))))))
  let cLim : Sent 3 :=
    ∀¹ (((op eqOp ![#0,#3]) ⋎
         (op memOp ![#0,#3])) 🡒
      (bindV ![#0] nilE ▹ exIsLimit.choose) 🡒
      ∀¹ (∀¹ (
        (∀¹ ((op memOp ![#0,#2]) 🡘
          bexsMem #3
            (∃¹ ((bexsMem #6 (bindV ![#0,#2,#1] nilE ▹ kpF)) ⋏
                 op memOp ![#2,#0])))) 🡒
        (∀¹ ((op memOp ![#0,#1]) 🡘
          bexsMem #3
            (∃¹ ((bexsMem #7 (bindV ![#0,#2,#1] nilE ▹ kpF)) ⋏
                 op memOp ![#2,#0])))) 🡒
        ((bexsMem #3 (bindV ![#0,#3,#2] nilE ▹ kpF)) ⋏
         (bexsMem #4 (bindV ![#0,#3,#1] nilE ▹ kpF))))))
  let cUniq : Sent 3 :=
    ∀¹ (((op eqOp ![#0,#3]) ⋎
         (op memOp ![#0,#3])) 🡒
      ((∀¹ (∀¹ ((bexsMem #3 (bindV ![#0,#3,#2] nilE ▹ kpF)) 🡒
        (bexsMem #3 (bindV ![#0,#3,#1] nilE ▹ kpF)) 🡒
        op eqOp ![#1,#0]))) ⋏
       (∀¹ (∀¹ ((bexsMem #4 (bindV ![#0,#3,#2] nilE ▹ kpF)) 🡒
        (bexsMem #4 (bindV ![#0,#3,#1] nilE ▹ kpF)) 🡒
        op eqOp ![#1,#0])))))
  refine ⟨cZero ⋏ (cSucc ⋏ (cLim ⋏ cUniq)),fun V μ fL fR α => ?_⟩
  rw [ev_and, ev_and, ev_and]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · dsimp only [cZero]; rw [ev_all]; refine forall_congr' fun e => ?_
    rw [ev_imp, ev_rew, ev_and, ev_bexsMem, ev_bexsMem, bval, bval]
    have hEmp : exEv.choose μ (fun i => exTv.choose (e :> ![fL,fR,α]) nilE (bindV ![#0] nilE #i))
        (fun w => exTv.choose (e :> ![fL,fR,α]) nilE (bindV ![#0] nilE &w)) isEmpty ↔
        ∀ y, ¬ μ y e := by
      refine (ev_congr _ _ (show _ = ![e] from ?_) (uniq _ nilE)).trans ?_
      · funext i; fin_cases i; exact bval _ _ 0
      unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, bval, bval]; rfl
    rw [hEmp]
    refine imp_congr Iff.rfl (and_congr (exists_congr fun p => and_congr Iff.rfl ?_)
      (exists_congr fun q => and_congr Iff.rfl ?_))
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
  · dsimp only [cSucc]; rw [ev_ballMem, bval]; refine forall_congr' fun β => imp_congr Iff.rfl ?_
    rw [ev_all]; refine forall_congr' fun β' => ?_
    rw [ev_imp, ev_rew]
    have hSc : exEv.choose μ (fun i => exTv.choose (β' :> β :> ![fL,fR,α]) nilE (bindV ![#0,#1] nilE #i))
        (fun w => exTv.choose (β' :> β :> ![fL,fR,α]) nilE (bindV ![#0,#1] nilE &w)) isSucc ↔
        ∀ z, μ z β' ↔ z = β ∨ μ z β := by
      refine (ev_congr _ _ (show _ = ![β',β] from ?_) (uniq _ nilE)).trans ?_
      · funext i; fin_cases i <;> exact bval _ _ _
      unfold isSucc; rw [ev_all]; refine forall_congr' fun z => ?_
      rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op, bval, bval, bval]; rfl
    rw [hSc]; refine imp_congr Iff.rfl ?_
    rw [ev_all]; refine forall_congr' fun X => ?_
    rw [ev_all]; refine forall_congr' fun R => ?_
    rw [ev_imp, ev_imp, ev_bexsMem, ev_bexsMem, bval, bval]
    refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_)
      (imp_congr (exists_congr fun q => and_congr Iff.rfl ?_) ?_)
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
    · rw [ev_all]; refine forall_congr' fun Y => ?_
      rw [ev_all]; refine forall_congr' fun R' => ?_
      rw [ev_imp, ev_rew, ev_and, ev_bexsMem, ev_bexsMem, bval, bval]
      refine imp_congr
        (ev_congr μ φOp (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _))
        (and_congr (exists_congr fun p' => and_congr Iff.rfl ?_) (exists_congr fun q' => and_congr Iff.rfl ?_))
      · rw [ev_rew]
        exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
      · rw [ev_rew]
        exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
  · dsimp only [cLim]; rw [ev_all]; refine forall_congr' fun lam => ?_
    rw [ev_imp, ev_or, ev_eq_op, ev_mem_op, bval, bval, ev_imp, ev_rew]
    refine imp_congr Iff.rfl (imp_congr
      (ev_congr μ exIsLimit.choose (funext fun i => by fin_cases i; exact bval _ _ 0) (uniq _ _)) ?_)
    rw [ev_all]; refine forall_congr' fun UL => ?_
    rw [ev_all]; refine forall_congr' fun UR => ?_
    rw [ev_imp, ev_imp, ev_and, ev_bexsMem, ev_bexsMem, bval, bval]
    refine imp_congr ?_ (imp_congr ?_ (and_congr (exists_congr fun p => and_congr Iff.rfl ?_)
      (exists_congr fun q => and_congr Iff.rfl ?_)))
    · rw [ev_all]; refine forall_congr' fun z => ?_
      rw [ev_iff, ev_mem_op, ev_bexsMem, bval, bval, bval]
      refine iff_congr Iff.rfl (exists_congr fun β => and_congr Iff.rfl ?_)
      rw [ev_exs]; refine exists_congr fun X => ?_
      rw [ev_and, ev_bexsMem, ev_mem_op, bval, bval, bval]
      refine and_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
    · rw [ev_all]; refine forall_congr' fun z => ?_
      rw [ev_iff, ev_mem_op, ev_bexsMem, bval, bval, bval]
      refine iff_congr Iff.rfl (exists_congr fun β => and_congr Iff.rfl ?_)
      rw [ev_exs]; refine exists_congr fun R => ?_
      rw [ev_and, ev_bexsMem, ev_mem_op, bval, bval, bval]
      refine and_congr (exists_congr fun q => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
  · dsimp only [cUniq]; rw [ev_all]; refine forall_congr' fun β => ?_
    rw [ev_imp, ev_or, ev_eq_op, ev_mem_op, bval, bval, ev_and]
    refine imp_congr Iff.rfl (and_congr ?_ ?_)
    · rw [ev_all]; refine forall_congr' fun X₁ => ?_
      rw [ev_all]; refine forall_congr' fun X₂ => ?_
      rw [ev_imp, ev_imp, ev_bexsMem, ev_bexsMem, ev_eq_op, bval, bval, bval]
      refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_)
        (imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl)
      · rw [ev_rew]
        exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
      · rw [ev_rew]
        exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
    · rw [ev_all]; refine forall_congr' fun R₁ => ?_
      rw [ev_all]; refine forall_congr' fun R₂ => ?_
      rw [ev_imp, ev_imp, ev_bexsMem, ev_bexsMem, ev_eq_op, bval, bval, bval]
      refine imp_congr (exists_congr fun q => and_congr Iff.rfl ?_)
        (imp_congr (exists_congr fun q => and_congr Iff.rfl ?_) Iff.rfl)
      · rw [ev_rew]
        exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
      · rw [ev_rew]
        exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)

lemma exTransfiniteL (φOp: Sent 4) :
    ∃ φVal : Sent 3,
      ∀ (V: Type) (μ: V → V → Prop),
        (∀ ψ ∈ 𝗭𝗙, exEv.choose μ Fin.elim0 nilE ψ) →
        (∀ X R: V, ∃! p : V × V, exEv.choose μ ![X,R,p.1,p.2] nilE φOp) →
        (∀ α: V, exEv.choose μ ![α] nilE exIsOrd.choose →
          ∃! p : V × V, exEv.choose μ ![α,p.1,p.2] nilE φVal) ∧
        (∀ e X R: V, (∀ z, ¬ μ z e) → exEv.choose μ ![e,X,R] nilE φVal →
          (∀ z, ¬ μ z X) ∧ (∀ z, ¬ μ z R)) ∧
        (∀ β β' X R Y R': V, exEv.choose μ ![β] nilE exIsOrd.choose →
          (∀ z, μ z β' ↔ z = β ∨ μ z β) →
          exEv.choose μ ![β,X,R] nilE φVal →
          exEv.choose μ ![β',Y,R'] nilE φVal →
          exEv.choose μ ![X,R,Y,R'] nilE φOp) ∧
        (∀ lam X R: V, exEv.choose μ ![lam] nilE exIsOrd.choose →
          exEv.choose μ ![lam] nilE exIsLimit.choose →
          exEv.choose μ ![lam,X,R] nilE φVal →
          (∀ z, μ z X ↔ ∃ β, μ β lam ∧ ∃ A B, exEv.choose μ ![β,A,B] nilE φVal ∧ μ z A) ∧
          (∀ q, μ q R ↔ ∃ β, μ β lam ∧ ∃ A B, exEv.choose μ ![β,A,B] nilE φVal ∧ μ q B)) := by
  let φAtt := (exLAttempt φOp).choose
  let φVal : Sent 3 := -- ![α,X,R]
    ∃¹ (∃¹ ((bindV ![#1,#0,#2] nilE ▹ φAtt) ⋏
      ((bexsMem #1 (bindV ![#0,#3,#4] nilE ▹ kpF)) ⋏
       (bexsMem #0 (bindV ![#0,#3,#5] nilE ▹ kpF)))))
  have hVal_iff : ∀ (V: Type) (μ: V → V → Prop) (α X R: V),
      exEv.choose μ ![α,X,R] nilE φVal ↔
        ∃ fL fR : V, exEv.choose μ ![fL,fR,α] nilE φAtt ∧
          (∃ p, μ p fL ∧ exEv.choose μ ![p,α,X] nilE kpF) ∧
          (∃ q, μ q fR ∧ exEv.choose μ ![q,α,R] nilE kpF) := by
    intro V μ α X R; dsimp only [φVal]
    rw [ev_exs]; refine exists_congr fun fL => ?_
    rw [ev_exs]; refine exists_congr fun fR => ?_
    rw [ev_and, ev_and, ev_rew, ev_bexsMem, ev_bexsMem, bval, bval]
    refine and_congr
      (ev_congr μ φAtt (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _))
      (and_congr (exists_congr fun p => and_congr Iff.rfl ?_) (exists_congr fun q => and_congr Iff.rfl ?_))
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
  -- Formula φIndAtt(α): ∃ X R, φVal(α, X, R) ∧ ∀ fL' fR', φAtt(fL', fR', α) → ...
  let φIndAtt : Sent 1 :=
    ∃¹ (∃¹ ( -- R:#0, X:#1, α:#2
      (bindV ![#2,#1,#0] nilE ▹ φVal) ⋏
      (∀¹ (∀¹ ((bindV ![#1,#0,#4] nilE ▹ φAtt) 🡒
        ((bexsMem #1 (bindV ![#0,#5,#4] nilE ▹ kpF)) ⋏
         (bexsMem #0 (bindV ![#0,#5,#3] nilE ▹ kpF)) ⋏
         (∀¹ ((bexsMem #2 (bindV ![#0,#6,#1] nilE ▹ kpF)) 🡒
           op eqOp ![#0,#4])) ⋏
         (∀¹ ((bexsMem #1 (bindV ![#0,#6,#1] nilE ▹ kpF)) 🡒
           op eqOp ![#0,#3]))))))))
  have hInd_iff : ∀ (V: Type) (μ: V → V → Prop) (α: V),
      exEv.choose μ ![α] nilE φIndAtt ↔
        ∃ X R : V, exEv.choose μ ![α,X,R] nilE φVal ∧
          ∀ fL' fR' : V, exEv.choose μ ![fL',fR',α] nilE φAtt →
            (∃ p, μ p fL' ∧ exEv.choose μ ![p,α,X] nilE kpF) ∧
            (∃ q, μ q fR' ∧ exEv.choose μ ![q,α,R] nilE kpF) ∧
            (∀ X', (∃ p, μ p fL' ∧ exEv.choose μ ![p,α,X'] nilE kpF) → X' = X) ∧
            (∀ R', (∃ q, μ q fR' ∧ exEv.choose μ ![q,α,R'] nilE kpF) → R' = R) := by
    intro V μ α; dsimp only [φIndAtt]
    rw [ev_exs]; refine exists_congr fun X => ?_
    rw [ev_exs]; refine exists_congr fun R => ?_
    rw [ev_and, ev_rew]
    refine and_congr
      (ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)) ?_
    rw [ev_all]; refine forall_congr' fun fL' => ?_
    rw [ev_all]; refine forall_congr' fun fR' => ?_
    rw [ev_imp, ev_rew, ev_and, ev_and, ev_and, ev_bexsMem, ev_bexsMem, bval, bval]
    refine imp_congr
      (ev_congr μ φAtt (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _))
      (and_congr (exists_congr fun p => and_congr Iff.rfl ?_)
        (and_congr (exists_congr fun q => and_congr Iff.rfl ?_) (and_congr ?_ ?_)))
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
    · rw [ev_all]; refine forall_congr' fun X' => ?_
      rw [ev_imp, ev_bexsMem, ev_eq_op, bval, bval, bval]
      refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
    · rw [ev_all]; refine forall_congr' fun R' => ?_
      rw [ev_imp, ev_bexsMem, ev_eq_op, bval, bval, bval]
      refine imp_congr (exists_congr fun q => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
  refine ⟨φVal,fun V μ hZF hFunc => ?_⟩
  have hExt := zf_ext hZF
  obtain ⟨eV,heV⟩ := zf_empty hZF
  have hRestrict : ∀ {fL fR α β: V}, exEv.choose μ ![α] nilE exIsOrd.choose → μ β α →
      exEv.choose μ ![fL,fR,α] nilE φAtt →
      exEv.choose μ ![fL,fR,β] nilE φAtt := by
    intro fL fR α β hαOrd hβα hAtt
    have hαTr := ((exIsOrd.choose_spec V μ α).mp hαOrd).1
    obtain ⟨hZ,hS,hL,hU⟩ := ((exLAttempt φOp).choose_spec V μ fL fR α).mp hAtt
    rw [(exLAttempt φOp).choose_spec]
    refine ⟨hZ,fun γ hγβ => hS γ (hαTr β hβα γ hγβ),fun lam hlam => ?_,fun γ hγ => ?_⟩
    · exact hL lam (Or.inr (by rcases hlam with rfl | h; exact hβα; exact hαTr β hβα lam h))
    · exact hU γ (Or.inr (by rcases hγ with rfl | h; exact hβα; exact hαTr β hβα γ h))
  -- Prove φIndAtt holds for all ordinals α
  have hAllInd : ∀ α : V, exEv.choose μ ![α] nilE exIsOrd.choose →
      exEv.choose μ ![α] nilE φIndAtt := by
    have hEmb : ∀ γ : V, exEv.choose μ ![γ] (fun _: ℕ => eV) (Rew.emb ▹ φIndAtt) ↔
        exEv.choose μ ![γ] nilE φIndAtt := fun γ => by
      rw [ev_rew]
      exact ev_congr μ φIndAtt (funext fun i => by fin_cases i; exact bval _ _ 0) (uniq _ _)
    intro α hα
    refine (hEmb α).mp (ord_trans_ind hZF (Rew.emb ▹ φIndAtt) (fun _ => eV) ?_ α hα)
    intro β hβOrd ih_raw
    have ih : ∀ γ : V, μ γ β → exEv.choose μ ![γ] nilE φIndAtt := fun γ hγ => (hEmb γ).mp (ih_raw γ hγ)
    refine (hEmb β).mpr ?_
    have hβTr := ((exIsOrd.choose_spec V μ β).mp hβOrd).1
    -- Uniqueness of φVal at any γ ∈ β
    have hValUniqLt : ∀ {γ X₁ R₁ X₂ R₂: V}, μ γ β →
        exEv.choose μ ![γ,X₁,R₁] nilE φVal →
        exEv.choose μ ![γ,X₂,R₂] nilE φVal → X₁ = X₂ ∧ R₁ = R₂ := by
      intro γ X₁ R₁ X₂ R₂ hγ h1 h2
      obtain ⟨X0,R0,_,hAll⟩ := (hInd_iff V μ γ).mp (ih γ hγ)
      obtain ⟨fL1,fR1,hA1,hp1,hq1⟩ := (hVal_iff V μ γ X₁ R₁).mp h1
      obtain ⟨fL2,fR2,hA2,hp2,hq2⟩ := (hVal_iff V μ γ X₂ R₂).mp h2
      exact ⟨(hAll fL1 fR1 hA1).2.2.1 X₁ hp1 ▸ (hAll fL2 fR2 hA2).2.2.1 X₂ hp2 ▸ rfl,
             (hAll fL1 fR1 hA1).2.2.2 R₁ hq1 ▸ (hAll fL2 fR2 hA2).2.2.2 R₂ hq2 ▸ rfl⟩
    -- Build gL = {⟨γ,X_γ⟩ | γ ∈ β} and gR = {⟨γ,R_γ⟩ | γ ∈ β} via zf_rep on β
    let φPL : PredN 2 := -- ![γ,p], &0 = β
      ((op memOp ![#0,&0]) ⋏
        (∃¹ (∃¹ ((bindV ![#2,#1,#0] nilE ▹ φVal) ⋏
                (bindV ![#3,#2,#1] nilE ▹ kpF))))) ⋎
      ((∼(op memOp ![#0,&0])) ⋏
        (bindV ![#1] nilE ▹ isEmpty))
    let φPR : PredN 2 := -- ![γ,q], &0 = β
      ((op memOp ![#0,&0]) ⋏
        (∃¹ (∃¹ ((bindV ![#2,#1,#0] nilE ▹ φVal) ⋏
                (bindV ![#3,#2,#0] nilE ▹ kpF))))) ⋎
      ((∼(op memOp ![#0,&0])) ⋏
        (bindV ![#1] nilE ▹ isEmpty))
    have hPL_iff : ∀ γ p : V, exEv.choose μ ![γ,p] (fun _ => β) φPL ↔
        (μ γ β ∧ ∃ X R, exEv.choose μ ![γ,X,R] nilE φVal ∧
          exEv.choose μ ![p,γ,X] nilE kpF) ∨
        (¬ μ γ β ∧ ∀ y, ¬ μ y p) := by
      intro γ p; dsimp only [φPL]
      rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, bval, tv_fvar]
      refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
      · rw [ev_exs]; refine exists_congr fun X => ?_
        rw [ev_exs]; refine exists_congr fun R => ?_
        rw [ev_and, ev_rew, ev_rew]
        exact and_congr
          (ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _))
          (ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _))
      · rw [ev_rew]
        refine (ev_congr _ _ (show _ = ![p] from ?_) (uniq _ nilE)).trans ?_
        · funext i; fin_cases i; exact bval _ _ 1
        unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, bval, bval]; rfl
    have hPR_iff : ∀ γ q : V, exEv.choose μ ![γ,q] (fun _ => β) φPR ↔
        (μ γ β ∧ ∃ X R, exEv.choose μ ![γ,X,R] nilE φVal ∧
          exEv.choose μ ![q,γ,R] nilE kpF) ∨
        (¬ μ γ β ∧ ∀ y, ¬ μ y q) := by
      intro γ q; dsimp only [φPR]
      rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, bval, tv_fvar]
      refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
      · rw [ev_exs]; refine exists_congr fun X => ?_
        rw [ev_exs]; refine exists_congr fun R => ?_
        rw [ev_and, ev_rew, ev_rew]
        exact and_congr
          (ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _))
          (ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _))
      · rw [ev_rew]
        refine (ev_congr _ _ (show _ = ![q] from ?_) (uniq _ nilE)).trans ?_
        · funext i; fin_cases i; exact bval _ _ 1
        unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, bval, bval]; rfl
    have hFuncPL : ∀ γ : V, ∃! p : V, exEv.choose μ ![γ,p] (fun _ => β) φPL := by
      intro γ
      by_cases hγ : μ γ β
      · obtain ⟨X,R,hV,_⟩ := (hInd_iff V μ γ).mp (ih γ hγ)
        obtain ⟨p,hpk⟩ := kpair_exists hZF γ X
        refine ⟨p, (hPL_iff γ p).mpr (Or.inl ⟨hγ,X,R,hV,hpk⟩), fun p' hp' => ?_⟩
        rcases (hPL_iff γ p').mp hp' with ⟨_,X',R',hV',hp'k⟩ | ⟨hno,_⟩
        · obtain ⟨hXeq,_⟩ := hValUniqLt hγ hV' hV; subst hXeq; exact kpair_uniq hZF hp'k hpk
        · exact False.elim (hno hγ)
      · refine ⟨eV, (hPL_iff γ eV).mpr (Or.inr ⟨hγ,heV⟩), fun p' hp' => ?_⟩
        rcases (hPL_iff γ p').mp hp' with ⟨hyes,_⟩ | ⟨_,hp'emp⟩
        · exact False.elim (hγ hyes)
        · exact (hExt p' eV).mpr fun w => ⟨fun h => False.elim (hp'emp w h),fun h => False.elim (heV w h)⟩
    have hFuncPR : ∀ γ : V, ∃! q : V, exEv.choose μ ![γ,q] (fun _ => β) φPR := by
      intro γ
      by_cases hγ : μ γ β
      · obtain ⟨X,R,hV,_⟩ := (hInd_iff V μ γ).mp (ih γ hγ)
        obtain ⟨q,hqk⟩ := kpair_exists hZF γ R
        refine ⟨q, (hPR_iff γ q).mpr (Or.inl ⟨hγ,X,R,hV,hqk⟩), fun q' hq' => ?_⟩
        rcases (hPR_iff γ q').mp hq' with ⟨_,X',R',hV',hq'k⟩ | ⟨hno,_⟩
        · obtain ⟨_,hReq⟩ := hValUniqLt hγ hV' hV; subst hReq; exact kpair_uniq hZF hq'k hqk
        · exact False.elim (hno hγ)
      · refine ⟨eV, (hPR_iff γ eV).mpr (Or.inr ⟨hγ,heV⟩), fun q' hq' => ?_⟩
        rcases (hPR_iff γ q').mp hq' with ⟨hyes,_⟩ | ⟨_,hq'emp⟩
        · exact False.elim (hγ hyes)
        · exact (hExt q' eV).mpr fun w => ⟨fun h => False.elim (hq'emp w h),fun h => False.elim (heV w h)⟩
    obtain ⟨gL,hgL_raw⟩ := zf_rep hZF φPL (fun _ => β) hFuncPL β
    obtain ⟨gR,hgR_raw⟩ := zf_rep hZF φPR (fun _ => β) hFuncPR β
    have hgL_iff : ∀ p : V, μ p gL ↔ ∃ γ, μ γ β ∧ ∃ X R,
        exEv.choose μ ![γ,X,R] nilE φVal ∧ exEv.choose μ ![p,γ,X] nilE kpF := by
      intro p; rw [hgL_raw]; refine exists_congr fun γ => ?_
      exact ⟨fun ⟨h1,h2⟩ => by rcases (hPL_iff γ p).mp h2 with ⟨_,h⟩ | ⟨hno,_⟩; exact ⟨h1,h⟩; exact False.elim (hno h1),
             fun ⟨h1,h2⟩ => ⟨h1, (hPL_iff γ p).mpr (Or.inl ⟨h1,h2⟩)⟩⟩
    have hgR_iff : ∀ q : V, μ q gR ↔ ∃ γ, μ γ β ∧ ∃ X R,
        exEv.choose μ ![γ,X,R] nilE φVal ∧ exEv.choose μ ![q,γ,R] nilE kpF := by
      intro q; rw [hgR_raw]; refine exists_congr fun γ => ?_
      exact ⟨fun ⟨h1,h2⟩ => by rcases (hPR_iff γ q).mp h2 with ⟨_,h⟩ | ⟨hno,_⟩; exact ⟨h1,h⟩; exact False.elim (hno h1),
             fun ⟨h1,h2⟩ => ⟨h1, (hPR_iff γ q).mpr (Or.inl ⟨h1,h2⟩)⟩⟩
    -- Determine (Xβ, Rβ) by ord_cases β, then build (fL, fR) = (gL ∪ {⟨β,Xβ⟩}, gR ∪ {⟨β,Rβ⟩})
    have hXR_ex : ∃ Xβ Rβ : V,
        ((∀ z, ¬ μ z β) → Xβ = eV ∧ Rβ = eV) ∧
        (∀ γ, μ γ β → (∀ z, μ z β ↔ z = γ ∨ μ z γ) → ∀ Xγ Rγ,
          exEv.choose μ ![γ,Xγ,Rγ] nilE φVal → exEv.choose μ ![Xγ,Rγ,Xβ,Rβ] nilE φOp) ∧
        (exEv.choose μ ![β] nilE exIsLimit.choose →
          (∀ z, μ z Xβ ↔ ∃ γ, μ γ β ∧ ∃ A B, exEv.choose μ ![γ,A,B] nilE φVal ∧ μ z A) ∧
          (∀ q, μ q Rβ ↔ ∃ γ, μ γ β ∧ ∃ A B, exEv.choose μ ![γ,A,B] nilE φVal ∧ μ q B)) := by
      rcases ord_cases hZF hβOrd with hEmp | ⟨γ₀,hγ₀β,hβSucc⟩ | hLim
      · refine ⟨eV, eV, fun _ => ⟨rfl,rfl⟩, fun γ hγ => False.elim (hEmp γ hγ), fun hl => ?_⟩
        obtain ⟨⟨z,hz⟩, _⟩ := (exIsLimit.choose_spec V μ β).mp hl
        exact False.elim (hEmp z hz)
      · obtain ⟨X₀,R₀,hV₀,_⟩ := (hInd_iff V μ γ₀).mp (ih γ₀ hγ₀β)
        obtain ⟨⟨Xβ,Rβ⟩, hOp₀, _⟩ := hFunc X₀ R₀
        refine ⟨Xβ,Rβ,fun he => False.elim (he γ₀ hγ₀β),?_,fun hl => ?_⟩
        · intro γ hγβ hSucc Xγ Rγ hVγ
          have hγeq : γ = γ₀ := by
            rcases ord_trichotomy hZF γ γ₀ (ord_mem hβOrd hγβ) (ord_mem hβOrd hγ₀β) with rfl | h1 | h2
            · rfl
            · rcases (hSucc γ₀).mp hγ₀β with rfl | h2
              · rfl
              · exact False.elim (no_two_cycle hZF h1 h2)
            · rcases (hβSucc γ).mp hγβ with rfl | h1
              · rfl
              · exact False.elim (no_two_cycle hZF h2 h1)
          subst hγeq
          obtain ⟨hXeq,hReq⟩ := hValUniqLt hγ₀β hVγ hV₀
          subst hXeq hReq; exact hOp₀
        · obtain ⟨_,hlim⟩ := (exIsLimit.choose_spec V μ β).mp hl
          obtain ⟨δ,hδβ,hδSucc⟩ := hlim γ₀ hγ₀β
          rcases (hβSucc δ).mp hδβ with rfl | hδγ₀
          · exact False.elim (no_self_mem hZF δ ((hδSucc δ).mpr (Or.inl rfl)))
          · exact False.elim (no_two_cycle hZF hδγ₀ ((hδSucc γ₀).mpr (Or.inl rfl)))
      · -- Limit case: build UL = ⋃ {X_γ | γ ∈ β}, UR = ⋃ {R_γ | γ ∈ β} via zf_rep + zf_union
        let φUL : PredN 2 := -- ![γ,A], &0 = β
          ((op memOp ![#0,&0]) ⋏
            (∃¹ (bindV ![#1,#2,#0] nilE ▹ φVal))) ⋎
          ((∼(op memOp ![#0,&0])) ⋏
            (bindV ![#1] nilE ▹ isEmpty))
        let φUR : PredN 2 := -- ![γ,B], &0 = β
          ((op memOp ![#0,&0]) ⋏
            (∃¹ (bindV ![#1,#0,#2] nilE ▹ φVal))) ⋎
          ((∼(op memOp ![#0,&0])) ⋏
            (bindV ![#1] nilE ▹ isEmpty))
        have hUL_iff : ∀ γ A : V, exEv.choose μ ![γ,A] (fun _ => β) φUL ↔
            (μ γ β ∧ ∃ B, exEv.choose μ ![γ,A,B] nilE φVal) ∨ (¬ μ γ β ∧ ∀ y, ¬ μ y A) := by
          intro γ A; dsimp only [φUL]
          rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, bval, tv_fvar]
          refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
          · rw [ev_exs]; refine exists_congr fun B => ?_; rw [ev_rew]
            exact ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
          · rw [ev_rew]
            refine (ev_congr _ _ (show _ = ![A] from ?_) (uniq _ nilE)).trans ?_
            · funext i; fin_cases i; exact bval _ _ 1
            unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, bval, bval]; rfl
        have hUR_iff : ∀ γ B : V, exEv.choose μ ![γ,B] (fun _ => β) φUR ↔
            (μ γ β ∧ ∃ A, exEv.choose μ ![γ,A,B] nilE φVal) ∨ (¬ μ γ β ∧ ∀ y, ¬ μ y B) := by
          intro γ B; dsimp only [φUR]
          rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, bval, tv_fvar]
          refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
          · rw [ev_exs]; refine exists_congr fun A => ?_; rw [ev_rew]
            exact ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
          · rw [ev_rew]
            refine (ev_congr _ _ (show _ = ![B] from ?_) (uniq _ nilE)).trans ?_
            · funext i; fin_cases i; exact bval _ _ 1
            unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, bval, bval]; rfl
        have hF_UL : ∀ γ : V, ∃! A : V, exEv.choose μ ![γ,A] (fun _ => β) φUL := by
          intro γ
          by_cases hγ : μ γ β
          · obtain ⟨A,B,hV,_⟩ := (hInd_iff V μ γ).mp (ih γ hγ)
            refine ⟨A, (hUL_iff γ A).mpr (Or.inl ⟨hγ,B,hV⟩), fun A' hA' => ?_⟩
            rcases (hUL_iff γ A').mp hA' with ⟨_,B',hV'⟩ | ⟨hno,_⟩
            · exact (hValUniqLt hγ hV' hV).1
            · exact False.elim (hno hγ)
          · refine ⟨eV, (hUL_iff γ eV).mpr (Or.inr ⟨hγ,heV⟩), fun A' hA' => ?_⟩
            rcases (hUL_iff γ A').mp hA' with ⟨hyes,_⟩ | ⟨_,hEmp⟩
            · exact False.elim (hγ hyes)
            · exact (hExt A' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h),fun h => False.elim (heV w h)⟩
        have hF_UR : ∀ γ : V, ∃! B : V, exEv.choose μ ![γ,B] (fun _ => β) φUR := by
          intro γ
          by_cases hγ : μ γ β
          · obtain ⟨A,B,hV,_⟩ := (hInd_iff V μ γ).mp (ih γ hγ)
            refine ⟨B, (hUR_iff γ B).mpr (Or.inl ⟨hγ,A,hV⟩), fun B' hB' => ?_⟩
            rcases (hUR_iff γ B').mp hB' with ⟨_,A',hV'⟩ | ⟨hno,_⟩
            · exact (hValUniqLt hγ hV' hV).2
            · exact False.elim (hno hγ)
          · refine ⟨eV, (hUR_iff γ eV).mpr (Or.inr ⟨hγ,heV⟩), fun B' hB' => ?_⟩
            rcases (hUR_iff γ B').mp hB' with ⟨hyes,_⟩ | ⟨_,hEmp⟩
            · exact False.elim (hγ hyes)
            · exact (hExt B' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h),fun h => False.elim (heV w h)⟩
        obtain ⟨CL,hCL⟩ := zf_rep hZF φUL (fun _ => β) hF_UL β
        obtain ⟨CR,hCR⟩ := zf_rep hZF φUR (fun _ => β) hF_UR β
        obtain ⟨UL,hUL⟩ := zf_union hZF CL
        obtain ⟨UR,hUR⟩ := zf_union hZF CR
        refine ⟨UL, UR, fun he => ?_, fun γ hγβ hSucc => ?_, fun _ => ⟨?_,?_⟩⟩
        · obtain ⟨⟨z,hz⟩, _⟩ := (exIsLimit.choose_spec V μ β).mp hLim
          exact False.elim (he z hz)
        · obtain ⟨_,hlim⟩ := (exIsLimit.choose_spec V μ β).mp hLim
          obtain ⟨δ,hδβ,hδSucc⟩ := hlim γ hγβ
          rcases (hSucc δ).mp hδβ with rfl | hδγ
          · exact False.elim (no_self_mem hZF δ ((hδSucc δ).mpr (Or.inl rfl)))
          · exact False.elim (no_two_cycle hZF hδγ ((hδSucc γ).mpr (Or.inl rfl)))
        · intro z; rw [hUL]
          constructor
          · rintro ⟨A,hACL,hzA⟩
            obtain ⟨γ,hγβ,hU⟩ := (hCL A).mp hACL
            rcases (hUL_iff γ A).mp hU with ⟨_,B,hV⟩ | ⟨hno,_⟩
            · exact ⟨γ,hγβ,A,B,hV,hzA⟩
            · exact False.elim (hno hγβ)
          · rintro ⟨γ,hγβ,A,B,hV,hzA⟩
            exact ⟨A, (hCL A).mpr ⟨γ, hγβ, (hUL_iff γ A).mpr (Or.inl ⟨hγβ,B,hV⟩)⟩, hzA⟩
        · intro q; rw [hUR]
          constructor
          · rintro ⟨B,hBCR,hqB⟩
            obtain ⟨γ,hγβ,hU⟩ := (hCR B).mp hBCR
            rcases (hUR_iff γ B).mp hU with ⟨_,A,hV⟩ | ⟨hno,_⟩
            · exact ⟨γ,hγβ,A,B,hV,hqB⟩
            · exact False.elim (hno hγβ)
          · rintro ⟨γ,hγβ,A,B,hV,hqB⟩
            exact ⟨B, (hCR B).mpr ⟨γ, hγβ, (hUR_iff γ B).mpr (Or.inl ⟨hγβ,A,hV⟩)⟩, hqB⟩
    obtain ⟨Xβ,Rβ,hAtZero,hAtSucc,hAtLim⟩ := hXR_ex
    obtain ⟨pβ,hpβ⟩ := kpair_exists hZF β Xβ
    obtain ⟨qβ,hqβ⟩ := kpair_exists hZF β Rβ
    obtain ⟨fL,hfL⟩ := exists_insert hZF pβ gL
    obtain ⟨fR,hfR⟩ := exists_insert hZF qβ gR
    have hfL_lt : ∀ γ u : V, μ γ β →
        ((∃ p, μ p fL ∧ exEv.choose μ ![p,γ,u] nilE kpF) ↔
         ∃ R, exEv.choose μ ![γ,u,R] nilE φVal) := by
      intro γ u hγβ
      constructor
      · rintro ⟨p,hpfL,hpk⟩
        rcases (hfL p).mp hpfL with rfl | hpgL
        · exact False.elim (no_self_mem hZF β ((kpair_inj hZF hpk hpβ).1 ▸ hγβ))
        · obtain ⟨γ',_,X',R',hV',hpk'⟩ := (hgL_iff p).mp hpgL
          obtain ⟨h1,h2⟩ := kpair_inj hZF hpk hpk'; subst h1 h2; exact ⟨R',hV'⟩
      · rintro ⟨R,hV⟩
        obtain ⟨p,hpk⟩ := kpair_exists hZF γ u
        exact ⟨p, (hfL p).mpr (Or.inr ((hgL_iff p).mpr ⟨γ,hγβ,u,R,hV,hpk⟩)), hpk⟩
    have hfR_lt : ∀ γ u : V, μ γ β →
        ((∃ q, μ q fR ∧ exEv.choose μ ![q,γ,u] nilE kpF) ↔
         ∃ X, exEv.choose μ ![γ,X,u] nilE φVal) := by
      intro γ u hγβ
      constructor
      · rintro ⟨q,hqfR,hqk⟩
        rcases (hfR q).mp hqfR with rfl | hqgR
        · exact False.elim (no_self_mem hZF β ((kpair_inj hZF hqk hqβ).1 ▸ hγβ))
        · obtain ⟨γ',_,X',R',hV',hqk'⟩ := (hgR_iff q).mp hqgR
          obtain ⟨h1,h2⟩ := kpair_inj hZF hqk hqk'; subst h1 h2; exact ⟨X',hV'⟩
      · rintro ⟨X,hV⟩
        obtain ⟨q,hqk⟩ := kpair_exists hZF γ u
        exact ⟨q, (hfR q).mpr (Or.inr ((hgR_iff q).mpr ⟨γ,hγβ,X,u,hV,hqk⟩)), hqk⟩
    have hfL_eq : ∀ u : V, (∃ p, μ p fL ∧ exEv.choose μ ![p,β,u] nilE kpF) ↔ u = Xβ := by
      intro u
      constructor
      · rintro ⟨p,hpfL,hpk⟩
        rcases (hfL p).mp hpfL with rfl | hpgL
        · exact (kpair_inj hZF hpk hpβ).2
        · obtain ⟨γ',hγ'β,_,_,_,hpk'⟩ := (hgL_iff p).mp hpgL
          exact False.elim (no_self_mem hZF β ((kpair_inj hZF hpk hpk').1 ▸ hγ'β))
      · rintro rfl; exact ⟨pβ,(hfL pβ).mpr (Or.inl rfl),hpβ⟩
    have hfR_eq : ∀ u : V, (∃ q, μ q fR ∧ exEv.choose μ ![q,β,u] nilE kpF) ↔ u = Rβ := by
      intro u
      constructor
      · rintro ⟨q,hqfR,hqk⟩
        rcases (hfR q).mp hqfR with rfl | hqgR
        · exact (kpair_inj hZF hqk hqβ).2
        · obtain ⟨γ',hγ'β,_,_,_,hqk'⟩ := (hgR_iff q).mp hqgR
          exact False.elim (no_self_mem hZF β ((kpair_inj hZF hqk hqk').1 ▸ hγ'β))
      · rintro rfl; exact ⟨qβ,(hfR qβ).mpr (Or.inl rfl),hqβ⟩
    -- Verify φAtt(fL, fR, β)
    have hAtt_f : exEv.choose μ ![fL,fR,β] nilE φAtt := by
      rw [(exLAttempt φOp).choose_spec]
      refine ⟨?_,?_,?_,?_⟩
      · intro e he
        have heOrd : exEv.choose μ ![e] nilE exIsOrd.choose := ord_empty he
        rcases ord_trichotomy hZF e β heOrd hβOrd with rfl | heβ | hβe
        · obtain ⟨hX,hR⟩ := hAtZero he
          have heEq : e = eV := (hExt e eV).mpr fun z => ⟨fun h => False.elim (he z h),fun h => False.elim (heV z h)⟩
          exact ⟨(hfL_eq e).mpr (heEq.trans hX.symm),(hfR_eq e).mpr (heEq.trans hR.symm)⟩
        · obtain ⟨X0,R0,hV0,_⟩ := (hInd_iff V μ e).mp (ih e heβ)
          obtain ⟨fL0,fR0,hA0,hp0,hq0⟩ := (hVal_iff V μ e X0 R0).mp hV0
          obtain ⟨hZ0,_,_,hU0⟩ := ((exLAttempt φOp).choose_spec V μ fL0 fR0 e).mp hA0
          obtain ⟨hpe,hqe⟩ := hZ0 e he
          have hXe : X0 = e := (hU0 e (Or.inl rfl)).1 X0 e hp0 hpe
          have hRe : R0 = e := (hU0 e (Or.inl rfl)).2 R0 e hq0 hqe
          rw [hXe, hRe] at hV0
          exact ⟨(hfL_lt e e heβ).mpr ⟨e,hV0⟩, (hfR_lt e e heβ).mpr ⟨e,hV0⟩⟩
        · exact False.elim (he β hβe)
      · intro γ hγβ γ' hγ' X R hpX hqR Y R' hOp
        obtain ⟨R1,hV1⟩ := (hfL_lt γ X hγβ).mp hpX
        obtain ⟨X1,hV2⟩ := (hfR_lt γ R hγβ).mp hqR
        have hR1R : R1 = R := (hValUniqLt hγβ hV1 hV2).2; subst hR1R
        have hγ'Ord : exEv.choose μ ![γ'] nilE exIsOrd.choose := ord_succ (ord_mem hβOrd hγβ) hγ'
        have hγ'sub : ∀ z, μ z γ' → μ z β := fun z hz => by
          rcases (hγ' z).mp hz with rfl | hzγ; exact hγβ; exact hβTr γ hγβ z hzγ
        rcases ord_subset_le hZF hγ'Ord hβOrd hγ'sub with rfl | hγ'β
        · have hOpβ := hAtSucc γ hγβ hγ' X R1 hV1
          obtain ⟨⟨Y0,R0⟩, hOp0, hOpU⟩ := hFunc X R1
          have h1 : (Y, R') = (Y0, R0) := hOpU (Y, R') hOp
          have h2 : (Xβ, Rβ) = (Y0, R0) := hOpU (Xβ, Rβ) hOpβ
          have hYeq : Y = Xβ := congrArg Prod.fst (h1.trans h2.symm)
          have hReq : R' = Rβ := congrArg Prod.snd (h1.trans h2.symm)
          exact ⟨(hfL_eq Y).mpr hYeq,(hfR_eq R').mpr hReq⟩
        · obtain ⟨X',R'',hV',_⟩ := (hInd_iff V μ γ').mp (ih γ' hγ'β)
          obtain ⟨fL',fR',hA',hp',hq'⟩ := (hVal_iff V μ γ' X' R'').mp hV'
          have hA'γ : exEv.choose μ ![fL',fR',γ] nilE φAtt :=
            hRestrict hγ'Ord ((hγ' γ).mpr (Or.inl rfl)) hA'
          obtain ⟨X0,R0,hV0,hAll0⟩ := (hInd_iff V μ γ).mp (ih γ hγβ)
          obtain ⟨hXX0,hRR0⟩ := hValUniqLt hγβ hV1 hV0; subst hXX0 hRR0
          obtain ⟨hpγ,hqγ,_,_⟩ := hAll0 fL' fR' hA'γ
          obtain ⟨_,hS',_,hU'⟩ := ((exLAttempt φOp).choose_spec V μ fL' fR' γ').mp hA'
          obtain ⟨hpY,hqR'⟩ := hS' γ ((hγ' γ).mpr (Or.inl rfl)) γ' hγ' X R1 hpγ hqγ Y R' hOp
          have hYeq : Y = X' := (hU' γ' (Or.inl rfl)).1 Y X' hpY hp'
          have hReq : R' = R'' := (hU' γ' (Or.inl rfl)).2 R' R'' hqR' hq'
          subst hYeq hReq
          exact ⟨(hfL_lt γ' Y hγ'β).mpr ⟨R',hV'⟩, (hfR_lt γ' R' hγ'β).mpr ⟨Y,hV'⟩⟩
      · intro lam hlam hLimL UL UR hUL hUR
        rcases hlam with rfl | hlamβ
        · obtain ⟨hXβL,hRβL⟩ := hAtLim hLimL
          have hUL_eq : UL = Xβ := (hExt UL Xβ).mpr fun z => by
            rw [hUL z, hXβL z]
            refine exists_congr fun γ => ?_
            constructor
            · rintro ⟨hγ,A,hpA,hzA⟩; obtain ⟨B,hV⟩ := (hfL_lt γ A hγ).mp hpA; exact ⟨hγ,A,B,hV,hzA⟩
            · rintro ⟨hγ,A,B,hV,hzA⟩; exact ⟨hγ, A, (hfL_lt γ A hγ).mpr ⟨B,hV⟩, hzA⟩
          have hUR_eq : UR = Rβ := (hExt UR Rβ).mpr fun q => by
            rw [hUR q, hRβL q]
            refine exists_congr fun γ => ?_
            constructor
            · rintro ⟨hγ,B,hqB,hq⟩; obtain ⟨A,hV⟩ := (hfR_lt γ B hγ).mp hqB; exact ⟨hγ,A,B,hV,hq⟩
            · rintro ⟨hγ,A,B,hV,hq⟩; exact ⟨hγ, B, (hfR_lt γ B hγ).mpr ⟨A,hV⟩, hq⟩
          exact ⟨(hfL_eq UL).mpr hUL_eq,(hfR_eq UR).mpr hUR_eq⟩
        · obtain ⟨X',R',hV',_⟩ := (hInd_iff V μ lam).mp (ih lam hlamβ)
          obtain ⟨fL',fR',hA',hp',hq'⟩ := (hVal_iff V μ lam X' R').mp hV'
          have hlamOrd := ord_mem hβOrd hlamβ
          obtain ⟨_,_,hLim',hU'⟩ := ((exLAttempt φOp).choose_spec V μ fL' fR' lam).mp hA'
          have hUL' : ∀ z, μ z UL ↔ ∃ γ, μ γ lam ∧ ∃ A,
              (∃ p, μ p fL' ∧ exEv.choose μ ![p,γ,A] nilE kpF) ∧ μ z A := by
            intro z; rw [hUL z]; refine exists_congr fun γ => ?_
            constructor
            · rintro ⟨hγlam,A,hpA,hzA⟩
              have hγβ : μ γ β := hβTr lam hlamβ γ hγlam
              obtain ⟨B,hVγ⟩ := (hfL_lt γ A hγβ).mp hpA
              obtain ⟨X0,R0,hV0,hAll0⟩ := (hInd_iff V μ γ).mp (ih γ hγβ)
              have hAX0 : A = X0 := (hValUniqLt hγβ hVγ hV0).1; subst hAX0
              exact ⟨hγlam,A,(hAll0 fL' fR' (hRestrict hlamOrd hγlam hA')).1,hzA⟩
            · rintro ⟨hγlam,A,hpA',hzA⟩
              have hγβ : μ γ β := hβTr lam hlamβ γ hγlam
              obtain ⟨X0,R0,hV0,hAll0⟩ := (hInd_iff V μ γ).mp (ih γ hγβ)
              have hAX0 : A = X0 := (hAll0 fL' fR' (hRestrict hlamOrd hγlam hA')).2.2.1 A hpA'; subst hAX0
              exact ⟨hγlam, A, (hfL_lt γ A hγβ).mpr ⟨R0,hV0⟩, hzA⟩
          have hUR' : ∀ q, μ q UR ↔ ∃ γ, μ γ lam ∧ ∃ B,
              (∃ r, μ r fR' ∧ exEv.choose μ ![r,γ,B] nilE kpF) ∧ μ q B := by
            intro q; rw [hUR q]; refine exists_congr fun γ => ?_
            constructor
            · rintro ⟨hγlam,B,hqB,hq⟩
              have hγβ : μ γ β := hβTr lam hlamβ γ hγlam
              obtain ⟨A,hVγ⟩ := (hfR_lt γ B hγβ).mp hqB
              obtain ⟨X0,R0,hV0,hAll0⟩ := (hInd_iff V μ γ).mp (ih γ hγβ)
              have hBR0 : B = R0 := (hValUniqLt hγβ hVγ hV0).2; subst hBR0
              exact ⟨hγlam,B,(hAll0 fL' fR' (hRestrict hlamOrd hγlam hA')).2.1,hq⟩
            · rintro ⟨hγlam,B,hqB',hq⟩
              have hγβ : μ γ β := hβTr lam hlamβ γ hγlam
              obtain ⟨X0,R0,hV0,hAll0⟩ := (hInd_iff V μ γ).mp (ih γ hγβ)
              have hBR0 : B = R0 := (hAll0 fL' fR' (hRestrict hlamOrd hγlam hA')).2.2.2 B hqB'; subst hBR0
              exact ⟨hγlam, B, (hfR_lt γ B hγβ).mpr ⟨X0,hV0⟩, hq⟩
          obtain ⟨hpUL,hqUR⟩ := hLim' lam (Or.inl rfl) hLimL UL UR hUL' hUR'
          have hUL_eq : UL = X' := (hU' lam (Or.inl rfl)).1 UL X' hpUL hp'
          have hUR_eq : UR = R' := (hU' lam (Or.inl rfl)).2 UR R' hqUR hq'
          subst hUL_eq hUR_eq
          exact ⟨(hfL_lt lam UL hlamβ).mpr ⟨UR,hV'⟩, (hfR_lt lam UR hlamβ).mpr ⟨UL,hV'⟩⟩
      · intro γ hγ
        rcases hγ with rfl | hγβ
        · exact ⟨fun X₁ X₂ h1 h2 => ((hfL_eq X₁).mp h1).trans ((hfL_eq X₂).mp h2).symm,
                 fun R₁ R₂ h1 h2 => ((hfR_eq R₁).mp h1).trans ((hfR_eq R₂).mp h2).symm⟩
        · exact ⟨fun X₁ X₂ h1 h2 =>
              let ⟨R₁,hV1⟩ := (hfL_lt γ X₁ hγβ).mp h1
              let ⟨R₂,hV2⟩ := (hfL_lt γ X₂ hγβ).mp h2
              (hValUniqLt hγβ hV1 hV2).1,
            fun R₁ R₂ h1 h2 =>
              let ⟨X₁,hV1⟩ := (hfR_lt γ R₁ hγβ).mp h1
              let ⟨X₂,hV2⟩ := (hfR_lt γ R₂ hγβ).mp h2
              (hValUniqLt hγβ hV1 hV2).2⟩
    -- Assemble φIndAtt(β)
    refine (hInd_iff V μ β).mpr ⟨Xβ, Rβ, (hVal_iff V μ β Xβ Rβ).mpr
      ⟨fL,fR,hAtt_f,(hfL_eq Xβ).mpr rfl,(hfR_eq Rβ).mpr rfl⟩, fun fL' fR' hAtt' => ?_⟩
    obtain ⟨hZ',hS',hL',hU'⟩ := ((exLAttempt φOp).choose_spec V μ fL' fR' β).mp hAtt'
    have hMemβ : (∃ p, μ p fL' ∧ exEv.choose μ ![p,β,Xβ] nilE kpF) ∧
        (∃ q, μ q fR' ∧ exEv.choose μ ![q,β,Rβ] nilE kpF) := by
      rcases ord_cases hZF hβOrd with hEmp | ⟨γ,hγβ,hβSucc⟩ | hLim
      · obtain ⟨hX,hR⟩ := hAtZero hEmp
        have hβe : β = eV := (hExt β eV).mpr fun z => ⟨fun h => False.elim (hEmp z h),fun h => False.elim (heV z h)⟩
        rw [hX, hR, ← hβe]; exact hZ' β hEmp
      · obtain ⟨Xγ,Rγ,hVγ,hAllγ⟩ := (hInd_iff V μ γ).mp (ih γ hγβ)
        obtain ⟨hpγ,hqγ,_,_⟩ := hAllγ fL' fR' (hRestrict hβOrd hγβ hAtt')
        exact hS' γ hγβ β hβSucc Xγ Rγ hpγ hqγ Xβ Rβ (hAtSucc γ hγβ hβSucc Xγ Rγ hVγ)
      · obtain ⟨hXβL,hRβL⟩ := hAtLim hLim
        have hUL' : ∀ z, μ z Xβ ↔ ∃ γ, μ γ β ∧ ∃ A,
            (∃ p, μ p fL' ∧ exEv.choose μ ![p,γ,A] nilE kpF) ∧ μ z A := by
          intro z; rw [hXβL z]; refine exists_congr fun γ => ?_
          constructor
          · rintro ⟨hγβ,A,B,hVγ,hzA⟩
            obtain ⟨X0,R0,hV0,hAll0⟩ := (hInd_iff V μ γ).mp (ih γ hγβ)
            have hAX0 : A = X0 := (hValUniqLt hγβ hVγ hV0).1; subst hAX0
            exact ⟨hγβ,A,(hAll0 fL' fR' (hRestrict hβOrd hγβ hAtt')).1,hzA⟩
          · rintro ⟨hγβ,A,hpA',hzA⟩
            obtain ⟨X0,R0,hV0,hAll0⟩ := (hInd_iff V μ γ).mp (ih γ hγβ)
            have hAX0 : A = X0 := (hAll0 fL' fR' (hRestrict hβOrd hγβ hAtt')).2.2.1 A hpA'; subst hAX0
            exact ⟨hγβ,A,R0,hV0,hzA⟩
        have hUR' : ∀ q, μ q Rβ ↔ ∃ γ, μ γ β ∧ ∃ B,
            (∃ r, μ r fR' ∧ exEv.choose μ ![r,γ,B] nilE kpF) ∧ μ q B := by
          intro q; rw [hRβL q]; refine exists_congr fun γ => ?_
          constructor
          · rintro ⟨hγβ,A,B,hVγ,hqB⟩
            obtain ⟨X0,R0,hV0,hAll0⟩ := (hInd_iff V μ γ).mp (ih γ hγβ)
            have hBR0 : B = R0 := (hValUniqLt hγβ hVγ hV0).2; subst hBR0
            exact ⟨hγβ,B,(hAll0 fL' fR' (hRestrict hβOrd hγβ hAtt')).2.1,hqB⟩
          · rintro ⟨hγβ,B,hqB',hqB⟩
            obtain ⟨X0,R0,hV0,hAll0⟩ := (hInd_iff V μ γ).mp (ih γ hγβ)
            have hBR0 : B = R0 := (hAll0 fL' fR' (hRestrict hβOrd hγβ hAtt')).2.2.2 B hqB'; subst hBR0
            exact ⟨hγβ,X0,B,hV0,hqB⟩
        exact hL' β (Or.inl rfl) hLim Xβ Rβ hUL' hUR'
    exact ⟨hMemβ.1, hMemβ.2,
      fun X' hX' => (hU' β (Or.inl rfl)).1 X' Xβ hX' hMemβ.1,
      fun R' hR' => (hU' β (Or.inl rfl)).2 R' Rβ hR' hMemβ.2⟩
  -- Derive the 4 properties from hAllInd
  refine ⟨?_,?_,?_,?_⟩
  · -- (a) Total unique value on Ord
    intro α hα
    obtain ⟨X,R,hV,hAll⟩ := (hInd_iff V μ α).mp (hAllInd α hα)
    refine ⟨(X, R), hV, fun ⟨X',R'⟩ hV' => ?_⟩
    obtain ⟨fL',fR',hA',hp',hq'⟩ := (hVal_iff V μ α X' R').mp hV'
    exact Prod.ext ((hAll fL' fR' hA').2.2.1 X' hp') ((hAll fL' fR' hA').2.2.2 R' hq')
  · -- (b) Zero equation
    intro e X R he hV
    obtain ⟨fL,fR,hA,hp,hq⟩ := (hVal_iff V μ e X R).mp hV
    obtain ⟨hZ,_,_,hU⟩ := ((exLAttempt φOp).choose_spec V μ fL fR e).mp hA
    obtain ⟨hpe,hqe⟩ := hZ e he
    have hXe : X = e := (hU e (Or.inl rfl)).1 X e hp hpe
    have hRe : R = e := (hU e (Or.inl rfl)).2 R e hq hqe
    subst hXe hRe; exact ⟨he,he⟩
  · -- (c) Successor equation
    intro β β' X R Y R' hβ hβ' hVβ hVβ'
    have hβ'Ord : exEv.choose μ ![β'] nilE exIsOrd.choose := ord_succ hβ hβ'
    obtain ⟨fL,fR,hA,hp',hq'⟩ := (hVal_iff V μ β' Y R').mp hVβ'
    have hAβ : exEv.choose μ ![fL,fR,β] nilE φAtt := hRestrict hβ'Ord ((hβ' β).mpr (Or.inl rfl)) hA
    obtain ⟨X0,R0,hV0,hAll0⟩ := (hInd_iff V μ β).mp (hAllInd β hβ)
    obtain ⟨fL0,fR0,hA0,hp0,hq0⟩ := (hVal_iff V μ β X R).mp hVβ
    have hX : X = X0 := (hAll0 fL0 fR0 hA0).2.2.1 X hp0
    have hR : R = R0 := (hAll0 fL0 fR0 hA0).2.2.2 R hq0
    subst hX hR
    obtain ⟨hpβ,hqβ,_,_⟩ := hAll0 fL fR hAβ
    obtain ⟨⟨Y0,R0'⟩, hOp0, _⟩ := hFunc X R
    obtain ⟨_,hS,_,hU⟩ := ((exLAttempt φOp).choose_spec V μ fL fR β').mp hA
    obtain ⟨hpY0,hqR0'⟩ := hS β ((hβ' β).mpr (Or.inl rfl)) β' hβ' X R hpβ hqβ Y0 R0' hOp0
    have hY : Y = Y0 := (hU β' (Or.inl rfl)).1 Y Y0 hp' hpY0
    have hR' : R' = R0' := (hU β' (Or.inl rfl)).2 R' R0' hq' hqR0'
    rw [hY, hR']; exact hOp0
  · -- (d) Limit equation
    intro lam X R hlam hLim hVlam
    obtain ⟨fL,fR,hA,hp,hq⟩ := (hVal_iff V μ lam X R).mp hVlam
    -- Build UL, UR via zf_rep + zf_union just to invoke hL of hA, then equate UL = X, UR = R
    obtain ⟨_,_,hL,hU⟩ := ((exLAttempt φOp).choose_spec V μ fL fR lam).mp hA
    have hAtLt : ∀ β : V, μ β lam → ∀ A B : V,
        exEv.choose μ ![β,A,B] nilE φVal →
        (∃ p, μ p fL ∧ exEv.choose μ ![p,β,A] nilE kpF) ∧
        (∃ r, μ r fR ∧ exEv.choose μ ![r,β,B] nilE kpF) := by
      intro β hβlam A B hVβ
      obtain ⟨X0,R0,_,hAll0⟩ := (hInd_iff V μ β).mp (hAllInd β (ord_mem hlam hβlam))
      obtain ⟨fL0,fR0,hA0,hp0,hq0⟩ := (hVal_iff V μ β A B).mp hVβ
      have hAeq : A = X0 := (hAll0 fL0 fR0 hA0).2.2.1 A hp0
      have hBeq : B = R0 := (hAll0 fL0 fR0 hA0).2.2.2 B hq0
      subst hAeq hBeq
      have hR := hAll0 fL fR (hRestrict hlam hβlam hA)
      exact ⟨hR.1,hR.2.1⟩
    have hAtLt_revL : ∀ β : V, μ β lam → ∀ A : V,
        (∃ p, μ p fL ∧ exEv.choose μ ![p,β,A] nilE kpF) →
        ∃ B, exEv.choose μ ![β,A,B] nilE φVal := by
      intro β hβlam A hpA
      obtain ⟨X0,R0,hV0,hAll0⟩ := (hInd_iff V μ β).mp (hAllInd β (ord_mem hlam hβlam))
      have hAeq : A = X0 := (hAll0 fL fR (hRestrict hlam hβlam hA)).2.2.1 A hpA
      subst hAeq; exact ⟨R0,hV0⟩
    have hAtLt_revR : ∀ β : V, μ β lam → ∀ B : V,
        (∃ r, μ r fR ∧ exEv.choose μ ![r,β,B] nilE kpF) →
        ∃ A, exEv.choose μ ![β,A,B] nilE φVal := by
      intro β hβlam B hqB
      obtain ⟨X0,R0,hV0,hAll0⟩ := (hInd_iff V μ β).mp (hAllInd β (ord_mem hlam hβlam))
      have hBeq : B = R0 := (hAll0 fL fR (hRestrict hlam hβlam hA)).2.2.2 B hqB
      subst hBeq; exact ⟨X0,hV0⟩
    -- Build actual unions UL, UR over β ∈ lam via zf_rep + zf_union
    let φUL : PredN 2 :=
      ((op memOp ![#0,&0]) ⋏
        (∃¹ (bindV ![#1,#2,#0] nilE ▹ φVal))) ⋎
      ((∼(op memOp ![#0,&0])) ⋏
        (bindV ![#1] nilE ▹ isEmpty))
    let φUR : PredN 2 :=
      ((op memOp ![#0,&0]) ⋏
        (∃¹ (bindV ![#1,#0,#2] nilE ▹ φVal))) ⋎
      ((∼(op memOp ![#0,&0])) ⋏
        (bindV ![#1] nilE ▹ isEmpty))
    have hUL_iff : ∀ γ A : V, exEv.choose μ ![γ,A] (fun _ => lam) φUL ↔
        (μ γ lam ∧ ∃ B, exEv.choose μ ![γ,A,B] nilE φVal) ∨ (¬ μ γ lam ∧ ∀ y, ¬ μ y A) := by
      intro γ A; dsimp only [φUL]; rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, bval, tv_fvar]
      refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
      · rw [ev_exs]; refine exists_congr fun B => ?_; rw [ev_rew]
        exact ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
      · rw [ev_rew]
        refine (ev_congr _ _ (show _ = ![A] from ?_) (uniq _ nilE)).trans ?_
        · funext i; fin_cases i; exact bval _ _ 1
        unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, bval, bval]; rfl
    have hUR_iff : ∀ γ B : V, exEv.choose μ ![γ,B] (fun _ => lam) φUR ↔
        (μ γ lam ∧ ∃ A, exEv.choose μ ![γ,A,B] nilE φVal) ∨ (¬ μ γ lam ∧ ∀ y, ¬ μ y B) := by
      intro γ B; dsimp only [φUR]; rw [ev_or, ev_and, ev_and, ev_neg, ev_mem_op, bval, tv_fvar]
      refine or_congr (and_congr Iff.rfl ?_) (and_congr Iff.rfl ?_)
      · rw [ev_exs]; refine exists_congr fun A => ?_; rw [ev_rew]
        exact ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
      · rw [ev_rew]
        refine (ev_congr _ _ (show _ = ![B] from ?_) (uniq _ nilE)).trans ?_
        · funext i; fin_cases i; exact bval _ _ 1
        unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op, bval, bval]; rfl
    have hF_UL : ∀ γ : V, ∃! A : V, exEv.choose μ ![γ,A] (fun _ => lam) φUL := by
      intro γ
      by_cases hγ : μ γ lam
      · obtain ⟨A,B,hV,hAllγ⟩ := (hInd_iff V μ γ).mp (hAllInd γ (ord_mem hlam hγ))
        refine ⟨A, (hUL_iff γ A).mpr (Or.inl ⟨hγ,B,hV⟩), fun A' hA' => ?_⟩
        rcases (hUL_iff γ A').mp hA' with ⟨_,B',hV'⟩ | ⟨hno,_⟩
        · obtain ⟨f1,f2,hA1,hp1,_⟩ := (hVal_iff V μ γ A' B').mp hV'
          exact (hAllγ f1 f2 hA1).2.2.1 A' hp1
        · exact False.elim (hno hγ)
      · refine ⟨eV, (hUL_iff γ eV).mpr (Or.inr ⟨hγ,heV⟩), fun A' hA' => ?_⟩
        rcases (hUL_iff γ A').mp hA' with ⟨hyes,_⟩ | ⟨_,hEmp⟩
        · exact False.elim (hγ hyes)
        · exact (hExt A' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h),fun h => False.elim (heV w h)⟩
    have hF_UR : ∀ γ : V, ∃! B : V, exEv.choose μ ![γ,B] (fun _ => lam) φUR := by
      intro γ
      by_cases hγ : μ γ lam
      · obtain ⟨A,B,hV,hAllγ⟩ := (hInd_iff V μ γ).mp (hAllInd γ (ord_mem hlam hγ))
        refine ⟨B, (hUR_iff γ B).mpr (Or.inl ⟨hγ,A,hV⟩), fun B' hB' => ?_⟩
        rcases (hUR_iff γ B').mp hB' with ⟨_,A',hV'⟩ | ⟨hno,_⟩
        · obtain ⟨f1,f2,hA1,_,hq1⟩ := (hVal_iff V μ γ A' B').mp hV'
          exact (hAllγ f1 f2 hA1).2.2.2 B' hq1
        · exact False.elim (hno hγ)
      · refine ⟨eV, (hUR_iff γ eV).mpr (Or.inr ⟨hγ,heV⟩), fun B' hB' => ?_⟩
        rcases (hUR_iff γ B').mp hB' with ⟨hyes,_⟩ | ⟨_,hEmp⟩
        · exact False.elim (hγ hyes)
        · exact (hExt B' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h),fun h => False.elim (heV w h)⟩
    obtain ⟨CL,hCL⟩ := zf_rep hZF φUL (fun _ => lam) hF_UL lam
    obtain ⟨CR,hCR⟩ := zf_rep hZF φUR (fun _ => lam) hF_UR lam
    obtain ⟨UL,hUL⟩ := zf_union hZF CL
    obtain ⟨UR,hUR⟩ := zf_union hZF CR
    have hUL_val : ∀ z, μ z UL ↔ ∃ β, μ β lam ∧ ∃ A B, exEv.choose μ ![β,A,B] nilE φVal ∧ μ z A := by
      intro z; rw [hUL]
      exact ⟨fun ⟨A,hA,hzA⟩ => let ⟨β,hβ,h⟩ := (hCL A).mp hA; by rcases (hUL_iff β A).mp h with ⟨_,B,hV⟩ | ⟨hno,_⟩; exact ⟨β,hβ,A,B,hV,hzA⟩; exact False.elim (hno hβ),
             fun ⟨β,hβ,A,B,hV,hzA⟩ => ⟨A, (hCL A).mpr ⟨β, hβ, (hUL_iff β A).mpr (Or.inl ⟨hβ,B,hV⟩)⟩, hzA⟩⟩
    have hUR_val : ∀ q, μ q UR ↔ ∃ β, μ β lam ∧ ∃ A B, exEv.choose μ ![β,A,B] nilE φVal ∧ μ q B := by
      intro q; rw [hUR]
      exact ⟨fun ⟨B,hB,hqB⟩ => let ⟨β,hβ,h⟩ := (hCR B).mp hB; by rcases (hUR_iff β B).mp h with ⟨_,A,hV⟩ | ⟨hno,_⟩; exact ⟨β,hβ,A,B,hV,hqB⟩; exact False.elim (hno hβ),
             fun ⟨β,hβ,A,B,hV,hqB⟩ => ⟨B, (hCR B).mpr ⟨β, hβ, (hUR_iff β B).mpr (Or.inl ⟨hβ,A,hV⟩)⟩, hqB⟩⟩
    have hUL_f : ∀ z, μ z UL ↔ ∃ β, μ β lam ∧ ∃ A,
        (∃ p, μ p fL ∧ exEv.choose μ ![p,β,A] nilE kpF) ∧ μ z A := by
      intro z; rw [hUL_val z]; refine exists_congr fun β => ?_
      exact ⟨fun ⟨hβ,A,B,hV,hzA⟩ => ⟨hβ,A,(hAtLt β hβ A B hV).1,hzA⟩,
             fun ⟨hβ,A,hpA,hzA⟩ => let ⟨B,hV⟩ := hAtLt_revL β hβ A hpA; ⟨hβ,A,B,hV,hzA⟩⟩
    have hUR_f : ∀ q, μ q UR ↔ ∃ β, μ β lam ∧ ∃ B,
        (∃ r, μ r fR ∧ exEv.choose μ ![r,β,B] nilE kpF) ∧ μ q B := by
      intro q; rw [hUR_val q]; refine exists_congr fun β => ?_
      exact ⟨fun ⟨hβ,A,B,hV,hqB⟩ => ⟨hβ,B,(hAtLt β hβ A B hV).2,hqB⟩,
             fun ⟨hβ,B,hqB,hq⟩ => let ⟨A,hV⟩ := hAtLt_revR β hβ B hqB; ⟨hβ,A,B,hV,hq⟩⟩
    obtain ⟨hpUL,hqUR⟩ := hL lam (Or.inl rfl) hLim UL UR hUL_f hUR_f
    have hXeq : X = UL := (hU lam (Or.inl rfl)).1 X UL hp hpUL
    have hReq : R = UR := (hU lam (Or.inl rfl)).2 R UR hq hqUR
    rw [hXeq, hReq]; exact ⟨hUL_val,hUR_val⟩

/- ## Part 5: Stage Invariants (`stage_props`) and Ordinals in `L` (`ord_in_L_iff`) -/

lemma stage_props {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ)
    (φOp: Sent 4)
    (hFunc: ∀ X R : V, ∃! p : V × V, exEv.choose μ ![X,R,p.1,p.2] nilE φOp)
    (hStep: ∀ X R Y R' : V, (∀ u v, μ v X → μ u v → μ u X) →
      exEv.choose μ ![X,R] nilE exIsWO.choose →
      exEv.choose μ ![X,R,Y,R'] nilE φOp →
      (∀ u v, μ u Y → μ v u → μ v X) ∧
      exEv.choose μ ![Y,R'] nilE exIsWO.choose ∧
      (∀ q, μ q R → μ q R') ∧
      (∀ a b, μ a X → μ b Y → ¬ μ b X →
        ∃ q, μ q R' ∧ exEv.choose μ ![q,a,b] nilE kpF) ∧
      ∀ (k: ℕ) (ψ: Sent (k + 1)) (p: Fin k → {x // μ x X}),
        ∃ Z, μ Z Y ∧ ∀ u, μ u Z ↔
          ∃ h : μ u X, exEv.choose (fun a b: {x // μ x X} => μ a.1 b.1) (⟨u,h⟩ :> p) nilE ψ) :
    ∀ α X R : V, exEv.choose μ ![α] nilE exIsOrd.choose →
      exEv.choose μ ![α,X,R] nilE (exTransfiniteL φOp).choose →
      (∀ u v, μ v X → μ u v → μ u X) ∧
      exEv.choose μ ![X,R] nilE exIsWO.choose ∧
      (∀ β, μ β α → ∀ A B, exEv.choose μ ![β,A,B] nilE (exTransfiniteL φOp).choose →
        μ A X ∧ (∀ u, μ u A → μ u X) ∧ (∀ q, μ q B → μ q R) ∧
        (∀ a, μ a A → ∀ b, μ b X → ¬ μ b A →
          ∃ q, μ q R ∧ exEv.choose μ ![q,a,b] nilE kpF)) := by
  have hExt := zf_ext hZF
  obtain ⟨eV,_⟩ := zf_empty hZF
  let φVal := (exTransfiniteL φOp).choose
  obtain ⟨hValU,hValZ,hValS,hValL⟩ := (exTransfiniteL φOp).choose_spec V μ hZF hFunc
  have hStepExtra : ∀ X R Y R' : V, (∀ u v, μ v X → μ u v → μ u X) →
      exEv.choose μ ![X,R] nilE exIsWO.choose →
      exEv.choose μ ![X,R,Y,R'] nilE φOp →
      (∀ u, μ u X → μ u Y) ∧ μ X Y ∧ (∀ u v, μ v Y → μ u v → μ u Y) := by
    intro X R Y R' hTrX hWOX hOp
    obtain ⟨hSubX,_,_,_,hDef⟩ := hStep X R Y R' hTrX hWOX hOp
    have hXY : ∀ u, μ u X → μ u Y := by
      intro u huX
      let ψMem : Sent 2 :=
        op memOp ![#0,#1]
      obtain ⟨Z,hZY,hZ⟩ := hDef 1 ψMem ![⟨u,huX⟩]
      have hZu : Z = u := (hExt Z u).mpr fun v => by
        rw [hZ v]
        constructor
        · rintro ⟨hvX,hvm⟩; dsimp only [ψMem] at hvm; rw [ev_mem_op, bval, bval] at hvm; exact hvm
        · intro hvu; refine ⟨hTrX v u huX hvu,?_⟩; dsimp only [ψMem]; rw [ev_mem_op, bval, bval]; exact hvu
      rw [hZu] at hZY; exact hZY
    have hXinY : μ X Y := by
      obtain ⟨Z,hZY,hZ⟩ := hDef 0 ⊤ Fin.elim0
      have hZX : Z = X := (hExt Z X).mpr fun v => (hZ v).trans
        ⟨fun ⟨hv,_⟩ => hv, fun hv => ⟨hv,(ev_verum _ _ _).mpr trivial⟩⟩
      rw [hZX] at hZY; exact hZY
    exact ⟨hXY,hXinY,fun u v hvY huv => hXY u (hSubX v u hvY huv)⟩
  let φProps : PredN 1 :=
    ∀¹ (∀¹ ((bindV ![#2,#1,#0] nilE ▹ φVal) 🡒
      ((ballMem #1 (ballMem #0
          (op memOp ![#0,#3]))) ⋏
       (bindV ![#1,#0] nilE ▹ exIsWO.choose) ⋏
       (ballMem #2
         (∀¹ (∀¹ ((bindV ![#2,#1,#0] nilE ▹ φVal) 🡒
           ((op memOp ![#1,#4]) ⋏
            (bindV ![#1,#4] nilE ▹ isSubsetOf) ⋏
            (bindV ![#0,#3] nilE ▹ isSubsetOf) ⋏
            (ballMem #1
              (ballMem #5
                ((op memOp ![#0,#3]) ⋎
                 (bexsMem #5 (bindV ![#0,#2,#1] nilE ▹ kpF)))))))))))))
  have hProps_iff : ∀ α : V, exEv.choose μ ![α] (fun _ => eV) φProps ↔
      ∀ X R : V, exEv.choose μ ![α,X,R] nilE φVal →
        (∀ u v, μ v X → μ u v → μ u X) ∧
        exEv.choose μ ![X,R] nilE exIsWO.choose ∧
        (∀ β, μ β α → ∀ A B, exEv.choose μ ![β,A,B] nilE φVal →
          μ A X ∧ (∀ u, μ u A → μ u X) ∧ (∀ q, μ q B → μ q R) ∧
          (∀ a, μ a A → ∀ b, μ b X → ¬ μ b A →
            ∃ q, μ q R ∧ exEv.choose μ ![q,a,b] nilE kpF)) := by
    intro α; dsimp only [φProps]
    rw [ev_all]; refine forall_congr' fun X => ?_
    rw [ev_all]; refine forall_congr' fun R => ?_
    rw [ev_imp, ev_rew]
    refine imp_congr
      (ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)) ?_
    rw [ev_and, ev_and]
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [ev_ballMem, bval]
      constructor
      · intro h u v hv hu
        have h1 := h v hv; rw [ev_ballMem, bval] at h1
        have h2 := h1 u hu; rw [ev_mem_op, bval, bval] at h2; exact h2
      · intro h v hv; rw [ev_ballMem, bval]; intro u hu
        rw [ev_mem_op, bval, bval]; exact h u v hv hu
    · rw [ev_rew]
      exact ev_congr μ exIsWO.choose (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
    · rw [ev_ballMem, bval]; refine forall_congr' fun β => imp_congr Iff.rfl ?_
      rw [ev_all]; refine forall_congr' fun A => ?_
      rw [ev_all]; refine forall_congr' fun B => ?_
      rw [ev_imp, ev_rew]
      refine imp_congr
        (ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)) ?_
      rw [ev_and, ev_and, ev_and, ev_mem_op, ev_rew, ev_rew, bval, bval]
      have hS1 : exEv.choose μ
          (fun i => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _: ℕ => eV) (bindV ![#1,#4] nilE #i))
          (fun w => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _: ℕ => eV) (bindV ![#1,#4] nilE &w))
          isSubsetOf ↔ ∀ u, μ u A → μ u X := by
        refine (ev_congr _ _ (show _ = ![A,X] from ?_) (uniq _ nilE)).trans ?_
        · funext i; fin_cases i <;> exact bval _ _ _
        unfold isSubsetOf; rw [ev_ballMem, bval]
        refine forall_congr' fun u => imp_congr Iff.rfl ?_; rw [ev_mem_op, bval, bval]; rfl
      have hS2 : exEv.choose μ
          (fun i => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _: ℕ => eV) (bindV ![#0,#3] nilE #i))
          (fun w => exTv.choose (B :> A :> β :> R :> X :> ![α]) (fun _: ℕ => eV) (bindV ![#0,#3] nilE &w))
          isSubsetOf ↔ ∀ q, μ q B → μ q R := by
        refine (ev_congr _ _ (show _ = ![B,R] from ?_) (uniq _ nilE)).trans ?_
        · funext i; fin_cases i <;> exact bval _ _ _
        unfold isSubsetOf; rw [ev_ballMem, bval]
        refine forall_congr' fun q => imp_congr Iff.rfl ?_; rw [ev_mem_op, bval, bval]; rfl
      rw [hS1, hS2]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
      rw [ev_ballMem, bval]; refine forall_congr' fun a => imp_congr Iff.rfl ?_
      rw [ev_ballMem, bval]; refine forall_congr' fun b => imp_congr Iff.rfl ?_
      rw [ev_or, ev_mem_op, bval, bval]
      change (μ b A ∨ _) ↔ _
      have hnot_or : ∀ Q : Prop, (μ b A ∨ Q) ↔ (¬ μ b A → Q) := fun Q => by tauto
      rw [hnot_or]; refine imp_congr Iff.rfl ?_
      rw [ev_bexsMem, bval]; refine exists_congr fun q => and_congr Iff.rfl ?_
      rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
  have hAll : ∀ α : V, exEv.choose μ ![α] nilE exIsOrd.choose →
      exEv.choose μ ![α] (fun _ => eV) φProps := by
    refine ord_trans_ind hZF φProps (fun _ => eV) fun α hα ih_raw => (hProps_iff α).mpr ?_
    have ih : ∀ γ, μ γ α → ∀ A B, exEv.choose μ ![γ,A,B] nilE φVal →
        (∀ u v, μ v A → μ u v → μ u A) ∧ exEv.choose μ ![A,B] nilE exIsWO.choose ∧
        (∀ δ, μ δ γ → ∀ U T, exEv.choose μ ![δ,U,T] nilE φVal →
          μ U A ∧ (∀ u, μ u U → μ u A) ∧ (∀ q, μ q T → μ q B) ∧
          (∀ a, μ a U → ∀ b, μ b A → ¬ μ b U →
            ∃ q, μ q B ∧ exEv.choose μ ![q,a,b] nilE kpF)) :=
      fun γ hγα => (hProps_iff γ).mp (ih_raw γ hγα)
    intro X R hVal
    rcases ord_cases hZF hα with hEmp | ⟨γ,hγα,hαs⟩ | hLim
    · obtain ⟨hXemp,hRemp⟩ := hValZ α X R hEmp hVal
      refine ⟨fun u v hv => False.elim (hXemp v hv),?_,fun β hβα => False.elim (hEmp β hβα)⟩
      rw [exIsWO.choose_spec]
      exact ⟨fun q hq => False.elim (hRemp q hq), fun a _ ha => False.elim (hXemp a ha), fun W hW ⟨w,hw⟩ => False.elim (hXemp w (hW w hw))⟩
    · have hγOrd := ord_mem hα hγα
      obtain ⟨⟨Xγ,Rγ⟩, hVγ, hUγ⟩ := hValU γ hγOrd
      obtain ⟨hTrγ,hWOγ,hMonoγ⟩ := ih γ hγα Xγ Rγ hVγ
      have hOp := hValS γ α Xγ Rγ X R hγOrd hαs hVγ hVal
      obtain ⟨_,hWOX,hRsub,hEndExt,_⟩ := hStep Xγ Rγ X R hTrγ hWOγ hOp
      obtain ⟨hXsub,hXin,hTrX⟩ := hStepExtra Xγ Rγ X R hTrγ hWOγ hOp
      refine ⟨hTrX,hWOX,fun β hβα A B hVβ => ?_⟩
      rcases (hαs β).mp hβα with rfl | hβγ
      · have heq : (A, B) = (Xγ, Rγ) := hUγ (A, B) hVβ
        have hA : A = Xγ := congrArg Prod.fst heq
        have hB : B = Rγ := congrArg Prod.snd heq
        subst hA hB; exact ⟨hXin,hXsub,hRsub,fun a ha b hb hnb => hEndExt a b ha hb hnb⟩
      · obtain ⟨hInγ,hSubγ,hRsubγ,hEndγ⟩ := hMonoγ β hβγ A B hVβ
        refine ⟨hXsub A hInγ, fun u hu => hXsub u (hSubγ u hu), fun q hq => hRsub q (hRsubγ q hq),
          fun a ha b hb hnb => ?_⟩
        by_cases hbγ : μ b Xγ
        · obtain ⟨q,hqRγ,hqk⟩ := hEndγ a ha b hbγ hnb; exact ⟨q,hRsub q hqRγ,hqk⟩
        · exact hEndExt a b (hSubγ a ha) hb hbγ
    · obtain ⟨hXlim,hRlim⟩ := hValL α X R hα hLim hVal
      have hLim' := (exIsLimit.choose_spec V μ α).mp hLim
      have hTrX : ∀ u v, μ v X → μ u v → μ u X := by
        intro u v hvX huv
        obtain ⟨β,hβα,A,B,hVβ,hvA⟩ := (hXlim v).mp hvX
        exact (hXlim u).mpr ⟨β,hβα,A,B,hVβ,(ih β hβα A B hVβ).1 u v hvA huv⟩
      have hMonoX : ∀ β, μ β α → ∀ A B, exEv.choose μ ![β,A,B] nilE φVal →
          μ A X ∧ (∀ u, μ u A → μ u X) ∧ (∀ q, μ q B → μ q R) ∧
          (∀ a, μ a A → ∀ b, μ b X → ¬ μ b A →
            ∃ q, μ q R ∧ exEv.choose μ ![q,a,b] nilE kpF) := by
        intro β hβα A B hVβ
        obtain ⟨β',hβ'α,hβ's⟩ := hLim'.2 β hβα
        obtain ⟨⟨A',B'⟩, hVβ', _⟩ := hValU β' (ord_mem hα hβ'α)
        have hIn' := ((ih β' hβ'α A' B' hVβ').2.2 β ((hβ's β).mpr (Or.inl rfl)) A B hVβ).1
        refine ⟨(hXlim A).mpr ⟨β',hβ'α,A',B',hVβ',hIn'⟩,
          fun u hu => (hXlim u).mpr ⟨β,hβα,A,B,hVβ,hu⟩,
          fun q hq => (hRlim q).mpr ⟨β,hβα,A,B,hVβ,hq⟩,
          fun a ha b hb hnb => ?_⟩
        obtain ⟨δ,hδα,U,T,hVδ,hbU⟩ := (hXlim b).mp hb
        have hβδ : μ β δ := by
          rcases ord_trichotomy hZF β δ (ord_mem hα hβα) (ord_mem hα hδα) with rfl | h1 | h2
          · obtain ⟨⟨_,_⟩, _, hUβ⟩ := hValU β (ord_mem hα hβα)
            have heq : (U, T) = (A, B) := (hUβ (U, T) hVδ).trans (hUβ (A, B) hVβ).symm
            have hUA : U = A := congrArg Prod.fst heq
            exact False.elim (hnb (hUA ▸ hbU))
          · exact h1
          · exact False.elim (hnb (((ih β hβα A B hVβ).2.2 δ h2 U T hVδ).2.1 b hbU))
        obtain ⟨q,hqT,hqk⟩ := ((ih δ hδα U T hVδ).2.2 β hβδ A B hVβ).2.2.2 a ha b hbU hnb
        exact ⟨q, (hRlim q).mpr ⟨δ,hδα,U,T,hVδ,hqT⟩, hqk⟩
      have hMaxOrd : ∀ δ₁ δ₂ : V, μ δ₁ α → μ δ₂ α →
          ∃ δ : V, μ δ α ∧ (δ₁ = δ ∨ μ δ₁ δ) ∧ (δ₂ = δ ∨ μ δ₂ δ) := by
        intro δ₁ δ₂ h1 h2
        rcases ord_trichotomy hZF δ₁ δ₂ (ord_mem hα h1) (ord_mem hα h2) with rfl | hlt | hgt
        · exact ⟨δ₁,h1,Or.inl rfl,Or.inl rfl⟩
        · exact ⟨δ₂,h2,Or.inr hlt,Or.inl rfl⟩
        · exact ⟨δ₁,h1,Or.inl rfl,Or.inr hgt⟩
      have hWOX : exEv.choose μ ![X,R] nilE exIsWO.choose := by
        rw [exIsWO.choose_spec]
        refine ⟨?_,?_,?_⟩
        · intro q hqR
          obtain ⟨γ,hγα,A,B,hVγ,hqB⟩ := (hRlim q).mp hqR
          obtain ⟨a,b,haA,hbA,hqk⟩ := ((exIsWO.choose_spec V μ A B).mp (ih γ hγα A B hVγ).2.1).1 q hqB
          have hSub := (hMonoX γ hγα A B hVγ).2.1
          exact ⟨a,b,hSub a haA,hSub b hbA,hqk⟩
        · intro a b haX hbX ⟨⟨q1,hq1R,hq1k⟩, ⟨q2,hq2R,hq2k⟩⟩
          obtain ⟨δ1,hδ1,A1,B1,hV1,ha1⟩ := (hXlim a).mp haX
          obtain ⟨δ2,hδ2,A2,B2,hV2,hb2⟩ := (hXlim b).mp hbX
          obtain ⟨δ3,hδ3,A3,B3,hV3,hq1_3⟩ := (hRlim q1).mp hq1R
          obtain ⟨δ4,hδ4,A4,B4,hV4,hq2_4⟩ := (hRlim q2).mp hq2R
          obtain ⟨δ12,hδ12,h1_12,h2_12⟩ := hMaxOrd δ1 δ2 hδ1 hδ2
          obtain ⟨δ34,hδ34,h3_34,h4_34⟩ := hMaxOrd δ3 δ4 hδ3 hδ4
          obtain ⟨δ,hδα,h12_δ,h34_δ⟩ := hMaxOrd δ12 δ34 hδ12 hδ34
          obtain ⟨⟨Xδ,Rδ⟩, hVδ, hUδ⟩ := hValU δ (ord_mem hα hδα)
          have hTransLe : ∀ x y : V, (x = y ∨ μ x y) → (y = δ ∨ μ y δ) → x = δ ∨ μ x δ := by
            intro x y hxy hyδ
            rcases hyδ with rfl | hyδ
            · exact hxy
            · rcases hxy with rfl | hxy
              · exact Or.inr hyδ
              · exact Or.inr (((exIsOrd.choose_spec V μ δ).mp (ord_mem hα hδα)).1 y hyδ x hxy)
          have hLe : ∀ γ A B, μ γ α → (γ = δ ∨ μ γ δ) → exEv.choose μ ![γ,A,B] nilE φVal →
              (∀ u, μ u A → μ u Xδ) ∧ (∀ q, μ q B → μ q Rδ) := by
            intro γ A B _ hγle hVγ
            rcases hγle with rfl | hγδ
            · have heq := hUδ (A, B) hVγ
              have hA : A = Xδ := congrArg Prod.fst heq
              have hB : B = Rδ := congrArg Prod.snd heq
              exact ⟨fun _ h => hA ▸ h,fun _ h => hB ▸ h⟩
            · exact ⟨((ih δ hδα Xδ Rδ hVδ).2.2 γ hγδ A B hVγ).2.1,((ih δ hδα Xδ Rδ hVδ).2.2 γ hγδ A B hVγ).2.2.1⟩
          have haδ := (hLe δ1 A1 B1 hδ1 (hTransLe δ1 δ12 h1_12 h12_δ) hV1).1 a ha1
          have hbδ := (hLe δ2 A2 B2 hδ2 (hTransLe δ2 δ12 h2_12 h12_δ) hV2).1 b hb2
          have hq1δ := (hLe δ3 A3 B3 hδ3 (hTransLe δ3 δ34 h3_34 h34_δ) hV3).2 q1 hq1_3
          have hq2δ := (hLe δ4 A4 B4 hδ4 (hTransLe δ4 δ34 h4_34 h34_δ) hV4).2 q2 hq2_4
          exact ((exIsWO.choose_spec V μ Xδ Rδ).mp (ih δ hδα Xδ Rδ hVδ).2.1).2.1 a b haδ hbδ
            ⟨⟨q1,hq1δ,hq1k⟩, ⟨q2,hq2δ,hq2k⟩⟩
        · intro W hWX ⟨w0,hw0⟩
          let φHit : PredN 1 :=
            bexsMem (&0: TermN ℕ 1)
              (∃¹ (∃¹ ((bindV ![#3,#1,#0] nilE ▹ φVal) ⋏
                       op memOp ![#2,#1])))
          obtain ⟨S_W,hSW⟩ := zf_sep hZF φHit (fun _ => W) α
          have hSW_iff : ∀ γ : V, μ γ S_W ↔ μ γ α ∧ ∃ w, μ w W ∧ ∃ A B,
              exEv.choose μ ![γ,A,B] nilE φVal ∧ μ w A := by
            intro γ; rw [hSW]; refine and_congr Iff.rfl ?_
            dsimp only [φHit]; rw [ev_bexsMem, tv_fvar]
            refine exists_congr fun w => and_congr Iff.rfl ?_
            rw [ev_exs]; refine exists_congr fun A => ?_
            rw [ev_exs]; refine exists_congr fun B => ?_
            rw [ev_and, ev_rew, ev_mem_op, bval, bval]
            exact and_congr
              (ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)) Iff.rfl
          obtain ⟨γ0,hγ0α,A0,B0,hV0,hw0A0⟩ := (hXlim w0).mp (hWX w0 hw0)
          obtain ⟨δ,hδSW,_⟩ := zf_found hZF S_W ⟨γ0, (hSW_iff γ0).mpr ⟨hγ0α,w0,hw0,A0,B0,hV0,hw0A0⟩⟩
          obtain ⟨hδα,w1,hw1W,A1,B1,hV1,hw1A1⟩ := (hSW_iff δ).mp hδSW
          obtain ⟨W₀,hW₀⟩ := zf_sep hZF (op memOp ![#0,&0]) (fun _ => A1) W
          have hW₀_iff : ∀ w : V, μ w W₀ ↔ μ w W ∧ μ w A1 := by
            intro w; rw [hW₀, ev_mem_op, bval, tv_fvar]; rfl
          obtain ⟨m,hmW₀,hmMin⟩ := ((exIsWO.choose_spec V μ A1 B1).mp (ih δ hδα A1 B1 hV1).2.1).2.2 W₀
            (fun w hw => ((hW₀_iff w).mp hw).2) ⟨w1, (hW₀_iff w1).mpr ⟨hw1W,hw1A1⟩⟩
          obtain ⟨hmW,hmA1⟩ := (hW₀_iff m).mp hmW₀
          obtain ⟨_,_,hB1sub,hEnd1⟩ := hMonoX δ hδα A1 B1 hV1
          refine ⟨m,hmW,fun y hyW hne => ?_⟩
          by_cases hyA1 : μ y A1
          · obtain ⟨q,hqB1,hqk⟩ := hmMin y ((hW₀_iff y).mpr ⟨hyW,hyA1⟩) hne
            exact ⟨q,hB1sub q hqB1,hqk⟩
          · exact hEnd1 m hmA1 y (hWX y hyW) hyA1
      exact ⟨hTrX,hWOX,hMonoX⟩
  exact fun α X R hα hVal => (hProps_iff α).mp (hAll α hα) X R hVal

lemma ord_in_L_iff {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ)
    (φOp: Sent 4)
    (hFunc: ∀ X R : V, ∃! p : V × V, exEv.choose μ ![X,R,p.1,p.2] nilE φOp)
    (hStep: ∀ X R Y R' : V, (∀ u v, μ v X → μ u v → μ u X) →
      exEv.choose μ ![X,R] nilE exIsWO.choose →
      exEv.choose μ ![X,R,Y,R'] nilE φOp →
      (∀ u v, μ u Y → μ v u → μ v X) ∧
      exEv.choose μ ![Y,R'] nilE exIsWO.choose ∧
      (∀ q, μ q R → μ q R') ∧
      (∀ a b, μ a X → μ b Y → ¬ μ b X →
        ∃ q, μ q R' ∧ exEv.choose μ ![q,a,b] nilE kpF) ∧
      ∀ (k: ℕ) (ψ: Sent (k + 1)) (p: Fin k → {x // μ x X}),
        ∃ Z, μ Z Y ∧ ∀ u, μ u Z ↔
          ∃ h : μ u X, exEv.choose (fun a b: {x // μ x X} => μ a.1 b.1) (⟨u,h⟩ :> p) nilE ψ) :
    ∀ α X R : V, exEv.choose μ ![α] nilE exIsOrd.choose →
      exEv.choose μ ![α,X,R] nilE (exTransfiniteL φOp).choose →
      ∀ x : V, (μ x X ∧ exEv.choose μ ![x] nilE exIsOrd.choose) ↔ μ x α := by
  have hExt := zf_ext hZF
  obtain ⟨eV,_⟩ := zf_empty hZF
  let φVal := (exTransfiniteL φOp).choose
  obtain ⟨hValU,hValZ,hValS,hValL⟩ := (exTransfiniteL φOp).choose_spec V μ hZF hFunc
  let φOrdL : PredN 1 :=
    ∀¹ (∀¹ ((bindV ![#2,#1,#0] nilE ▹ φVal) 🡒
      ∀¹ (((op memOp ![#0,#2]) ⋏
           (bindV ![#0] nilE ▹ exIsOrd.choose)) 🡘
          (op memOp ![#0,#3]))))
  have hOrdL_iff : ∀ α : V, exEv.choose μ ![α] (fun _ => eV) φOrdL ↔
      ∀ X R : V, exEv.choose μ ![α,X,R] nilE φVal →
        ∀ x : V, (μ x X ∧ exEv.choose μ ![x] nilE exIsOrd.choose) ↔ μ x α := by
    intro α; dsimp only [φOrdL]
    rw [ev_all]; refine forall_congr' fun X => ?_
    rw [ev_all]; refine forall_congr' fun R => ?_
    rw [ev_imp, ev_rew]
    refine imp_congr
      (ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)) ?_
    rw [ev_all]; refine forall_congr' fun x => ?_
    rw [ev_iff, ev_and, ev_mem_op, ev_mem_op, ev_rew, bval, bval, bval]
    exact iff_congr (and_congr Iff.rfl
      (ev_congr μ exIsOrd.choose (funext fun i => by fin_cases i; exact bval _ _ 0) (uniq _ _))) Iff.rfl
  have hAll : ∀ α : V, exEv.choose μ ![α] nilE exIsOrd.choose →
      exEv.choose μ ![α] (fun _ => eV) φOrdL := by
    refine ord_trans_ind hZF φOrdL (fun _ => eV) fun α hα ih_raw => (hOrdL_iff α).mpr ?_
    have ih : ∀ γ, μ γ α → ∀ A B, exEv.choose μ ![γ,A,B] nilE φVal →
        ∀ x, (μ x A ∧ exEv.choose μ ![x] nilE exIsOrd.choose) ↔ μ x γ :=
      fun γ hγα => (hOrdL_iff γ).mp (ih_raw γ hγα)
    intro X R hVal x
    rcases ord_cases hZF hα with hEmp | ⟨β,hβα,hαs⟩ | hLim
    · obtain ⟨hXemp,_⟩ := hValZ α X R hEmp hVal
      exact ⟨fun ⟨hx,_⟩ => False.elim (hXemp x hx), fun hx => False.elim (hEmp x hx)⟩
    · have hβOrd := ord_mem hα hβα
      obtain ⟨⟨Xβ,Rβ⟩, hVβ, _⟩ := hValU β hβOrd
      obtain ⟨hTrβ,hWOβ,_⟩ := stage_props hZF φOp hFunc hStep β Xβ Rβ hβOrd hVβ
      have hSubβ := ((stage_props hZF φOp hFunc hStep α X R hα hVal).2.2 β hβα Xβ Rβ hVβ).2.1
      have hOp := hValS β α Xβ Rβ X R hβOrd hαs hVβ hVal
      obtain ⟨hSubXβ,_,_,_,hDefβ⟩ := hStep Xβ Rβ X R hTrβ hWOβ hOp
      constructor
      · rintro ⟨hxX,hxOrd⟩
        have hSub : ∀ v, μ v x → μ v β := fun v hvx =>
          (ih β hβα Xβ Rβ hVβ v).mp ⟨hSubXβ x v hxX hvx,ord_mem hxOrd hvx⟩
        exact (hαs x).mpr (ord_subset_le hZF hxOrd hβOrd hSub)
      · intro hxα
        rcases (hαs x).mp hxα with rfl | hxβ
        · obtain ⟨Z,hZX,hZ⟩ := hDefβ 0 exIsOrd.choose Fin.elim0
          have hZeq : Z = x := (hExt Z x).mpr fun u => by
            rw [hZ u]
            constructor
            · rintro ⟨huXβ,huOrd⟩
              have hev : exEv.choose (fun a b: {v // μ v Xβ} => μ a.1 b.1) ![⟨u,huXβ⟩] nilE exIsOrd.choose := by
                refine (ev_congr _ exIsOrd.choose ?_ rfl).mp huOrd
                funext i; fin_cases i; rfl
              exact (ih x hβα Xβ Rβ hVβ u).mp ⟨huXβ,(isOrd_abs_trans (fun v => μ v Xβ) hTrβ u huXβ).mp hev⟩
            · intro hux
              obtain ⟨huXβ,huOrd⟩ := (ih x hβα Xβ Rβ hVβ u).mpr hux
              have hev := (isOrd_abs_trans (fun v => μ v Xβ) hTrβ u huXβ).mpr huOrd
              refine ⟨huXβ,(ev_congr _ exIsOrd.choose ?_ rfl).mp hev⟩
              funext i; fin_cases i; rfl
          rw [hZeq] at hZX; exact ⟨hZX,hβOrd⟩
        · obtain ⟨hxXβ,hxOrd⟩ := (ih β hβα Xβ Rβ hVβ x).mpr hxβ
          exact ⟨hSubβ x hxXβ,hxOrd⟩
    · obtain ⟨hXlim,_⟩ := hValL α X R hα hLim hVal
      have hLim' := (exIsLimit.choose_spec V μ α).mp hLim
      constructor
      · rintro ⟨hxX,hxOrd⟩
        obtain ⟨β,hβα,A,B,hVβ,hxA⟩ := (hXlim x).mp hxX
        exact ((exIsOrd.choose_spec V μ α).mp hα).1 β hβα x ((ih β hβα A B hVβ x).mp ⟨hxA,hxOrd⟩)
      · intro hxα
        obtain ⟨β,hβα,hβs⟩ := hLim'.2 x hxα
        obtain ⟨⟨A,B⟩, hVβ, _⟩ := hValU β (ord_mem hα hβα)
        obtain ⟨hxA,hxOrd⟩ := (ih β hβα A B hVβ x).mpr ((hβs x).mpr (Or.inl rfl))
        exact ⟨(hXlim x).mpr ⟨β,hβα,A,B,hVβ,hxA⟩, hxOrd⟩
  exact fun α X R hα hVal => (hOrdL_iff α).mp (hAll α hα) X R hVal

end Helpers

lemma main : H1 → H2 → Hierarchy.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold Hierarchy.H1
  dsimp only at h1 h2 ⊢
  obtain ⟨φOp,hOpAll⟩ := h1
  intro V μ hZF_raw
  have hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose μ Fin.elim0 nilE ψ :=
    fun ψ hψ => (ev_eq_raw μ ψ Fin.elim0).mpr (hZF_raw ψ hψ)
  have hExt := zf_ext hZF
  obtain ⟨eV,heV⟩ := zf_empty hZF
  obtain ⟨hFuncRaw,hStepRaw,hAbsRaw⟩ := hOpAll V μ hZF_raw
  have hFunc : ∀ X R : V, ∃! p : V × V, exEv.choose μ ![X,R,p.1,p.2] nilE φOp := by
    intro X R; obtain ⟨p,hp,hpu⟩ := hFuncRaw X R
    exact ⟨p, (ev_eq_raw μ φOp ![X,R,p.1,p.2]).mpr hp,
      fun q hq => hpu q ((ev_eq_raw μ φOp ![X,R,q.1,q.2]).mp hq)⟩
  have hWO_iff_raw : ∀ X R : V, exEv.choose μ ![X,R] nilE exIsWO.choose ↔
      (∀ q, μ q R → ∃ a b, μ a X ∧ μ b X ∧
        exEv.choose μ ![q,a,b] nilE kpF) ∧
      (∀ a b, μ a X → μ b X →
        ¬ ((∃ q, μ q R ∧ exEv.choose μ ![q,a,b] nilE kpF) ∧
           (∃ q, μ q R ∧ exEv.choose μ ![q,b,a] nilE kpF))) ∧
      (∀ W, (∀ w, μ w W → μ w X) → (∃ w, μ w W) →
        ∃ m, μ m W ∧ ∀ y, μ y W → y ≠ m →
          ∃ q, μ q R ∧ exEv.choose μ ![q,m,y] nilE kpF) :=
    fun X R => exIsWO.choose_spec V μ X R
  have hStep : ∀ X R Y R' : V, (∀ u v, μ v X → μ u v → μ u X) →
      exEv.choose μ ![X,R] nilE exIsWO.choose →
      exEv.choose μ ![X,R,Y,R'] nilE φOp →
      (∀ u v, μ u Y → μ v u → μ v X) ∧
      exEv.choose μ ![Y,R'] nilE exIsWO.choose ∧
      (∀ q, μ q R → μ q R') ∧
      (∀ a b, μ a X → μ b Y → ¬ μ b X →
        ∃ q, μ q R' ∧ exEv.choose μ ![q,a,b] nilE kpF) ∧
      ∀ (k: ℕ) (ψ: Sent (k + 1)) (p: Fin k → {x // μ x X}),
        ∃ Z, μ Z Y ∧ ∀ u, μ u Z ↔
          ∃ h : μ u X, exEv.choose (fun a b: {x // μ x X} => μ a.1 b.1) (⟨u,h⟩ :> p) nilE ψ := by
    intro X R Y R' hTrX hWOX hOp
    obtain ⟨hDomX,hAsymX,hMinX⟩ := (hWO_iff_raw X R).mp hWOX
    have hStepOut := hStepRaw X R Y R' hTrX
      ⟨fun q hq => let ⟨a,b,ha,hb,hk⟩ := hDomX q hq
          ⟨a,b,ha,hb,(ev_eq_raw μ kpF ![q,a,b]).mp hk⟩,
        fun a b ha hb ⟨⟨q1,hq1,h1⟩, ⟨q2,hq2,h2⟩⟩ =>
          hAsymX a b ha hb ⟨⟨q1,hq1,(ev_eq_raw μ kpF ![q1,a,b]).mpr h1⟩,
            ⟨q2,hq2,(ev_eq_raw μ kpF ![q2,b,a]).mpr h2⟩⟩,
        fun W hW hWne =>
          let ⟨m,hmW,hmMin⟩ := hMinX W hW hWne
          ⟨m, hmW, fun y hy hne =>
            let ⟨q,hqR,hqk⟩ := hmMin y hy hne
            ⟨q,hqR,(ev_eq_raw μ kpF ![q,m,y]).mp hqk⟩⟩⟩
      ((ev_eq_raw μ φOp ![X,R,Y,R']).mp hOp)
    obtain ⟨hSubX, ⟨hDomY,hAsymY,hMinY⟩, hRsub, hEndExt, hDefRaw⟩ := hStepOut
    refine ⟨hSubX, (hWO_iff_raw Y R').mpr ⟨?_,?_,?_⟩, hRsub, ?_, ?_⟩
    · intro q hq
      obtain ⟨a,b,ha,hb,hk⟩ := hDomY q hq
      exact ⟨a,b,ha,hb,(ev_eq_raw μ kpF ![q,a,b]).mpr hk⟩
    · intro a b ha hb ⟨⟨q1,hq1,h1⟩, ⟨q2,hq2,h2⟩⟩
      exact hAsymY a b ha hb ⟨⟨q1,hq1,(ev_eq_raw μ kpF ![q1,a,b]).mp h1⟩,
        ⟨q2,hq2,(ev_eq_raw μ kpF ![q2,b,a]).mp h2⟩⟩
    · intro W hW hWne
      obtain ⟨m,hmW,hmMin⟩ := hMinY W hW hWne
      exact ⟨m, hmW, fun y hy hne =>
        let ⟨q,hqR,hqk⟩ := hmMin y hy hne
        ⟨q,hqR,(ev_eq_raw μ kpF ![q,m,y]).mpr hqk⟩⟩
    · intro a b ha hb hnb
      obtain ⟨q,hqR',hqk⟩ := hEndExt a b ha hb hnb
      exact ⟨q,hqR',(ev_eq_raw μ kpF ![q,a,b]).mpr hqk⟩
    · intro k ψ p
      obtain ⟨Z,hZY,hZ⟩ := hDefRaw k ψ p
      exact ⟨Z, hZY, fun u => (hZ u).trans
        (exists_congr fun hu => (ev_eq_raw (fun a b: {x // μ x X} => μ a.1 b.1) ψ (⟨u,hu⟩ :> p)).symm)⟩
  let φVal := (exTransfiniteL φOp).choose
  obtain ⟨hValU,hValZ,hValS,hValL⟩ := (exTransfiniteL φOp).choose_spec V μ hZF hFunc
  have hStage := stage_props hZF φOp hFunc hStep
  have hOrdInL := ord_in_L_iff hZF φOp hFunc hStep
  let φS : Sent 1 :=
    ∃¹ ((bindV ![#0] nilE ▹ exIsOrd.choose) ⋏
        (∃¹ (bindV ![#1,#2,#0] nilE ▹ φVal)))
  have hS_iff : ∀ X : V, exEv.choose μ ![X] nilE φS ↔
      ∃ α : V, exEv.choose μ ![α] nilE exIsOrd.choose ∧
        ∃ R : V, exEv.choose μ ![α,X,R] nilE φVal := by
    intro X; dsimp only [φS]
    rw [ev_exs]; refine exists_congr fun α => ?_
    rw [ev_and, ev_rew]; refine and_congr
      (ev_congr μ exIsOrd.choose (funext fun i => by fin_cases i; exact bval _ _ 0) (uniq _ _)) ?_
    rw [ev_exs]; refine exists_congr fun R => ?_
    rw [ev_rew]
    exact ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
  have hStageInj : ∀ α β X R₁ R₂ : V,
      exEv.choose μ ![α] nilE exIsOrd.choose →
      exEv.choose μ ![β] nilE exIsOrd.choose →
      exEv.choose μ ![α,X,R₁] nilE φVal →
      exEv.choose μ ![β,X,R₂] nilE φVal → α = β := by
    intro α β X R₁ R₂ hα hβ h1 h2
    rcases ord_trichotomy hZF α β hα hβ with rfl | hlt | hgt
    · rfl
    · exact False.elim (no_self_mem hZF X (((hStage β X R₂ hβ h2).2.2 α hlt X R₁ h1).1))
    · exact False.elim (no_self_mem hZF X (((hStage α X R₁ hα h1).2.2 β hgt X R₂ h2).1))
  -- Clause 1: Transitivity
  have hTransS : ∀ X : V, exEv.choose μ ![X] nilE φS →
      ∀ u v, μ v X → μ u v → μ u X := by
    intro X hSX
    obtain ⟨α,hα,R,hV⟩ := (hS_iff X).mp hSX
    exact (hStage α X R hα hV).1
  -- Clause 2: ∈-Linearity
  have hTrichS : ∀ X Y : V, exEv.choose μ ![X] nilE φS →
      exEv.choose μ ![Y] nilE φS → X = Y ∨ μ X Y ∨ μ Y X := by
    intro X Y hSX hSY
    obtain ⟨α,hα,R₁,hV1⟩ := (hS_iff X).mp hSX
    obtain ⟨β,hβ,R₂,hV2⟩ := (hS_iff Y).mp hSY
    rcases ord_trichotomy hZF α β hα hβ with rfl | hlt | hgt
    · obtain ⟨_,_,hU⟩ := hValU α hα
      exact Or.inl (congrArg Prod.fst ((hU (X, R₁) hV1).trans (hU (Y, R₂) hV2).symm))
    · exact Or.inr (Or.inl (((hStage β Y R₂ hβ hV2).2.2 α hlt X R₁ hV1).1))
    · exact Or.inr (Or.inr (((hStage α X R₁ hα hV1).2.2 β hgt Y R₂ hV2).1))
  -- Clause 3: Closure under arbitrary unions
  have hUnionS : ∀ C : V, (∀ X, μ X C → exEv.choose μ ![X] nilE φS) →
      ∃ U : V, exEv.choose μ ![U] nilE φS ∧
        ∀ z, μ z U ↔ ∃ X, μ X C ∧ μ z X := by
    intro C hC
    let φIdx : PredN 2 :=
      ((op memOp ![#0,&0]) ⋏
       (bindV ![#1] nilE ▹ exIsOrd.choose) ⋏
       (∃¹ (bindV ![#2,#1,#0] nilE ▹ φVal))) ⋎
      ((∼(op memOp ![#0,&0])) ⋏
       (bindV ![#1] nilE ▹ isEmpty))
    have hIdx_iff : ∀ X α : V, exEv.choose μ ![X,α] (fun _ => C) φIdx ↔
        (μ X C ∧ exEv.choose μ ![α] nilE exIsOrd.choose ∧
          ∃ R, exEv.choose μ ![α,X,R] nilE φVal) ∨
        (¬ μ X C ∧ ∀ z, ¬ μ z α) := by
      intro X α; dsimp only [φIdx]
      rw [ev_or, ev_and, ev_and, ev_and, ev_neg, ev_mem_op, bval, tv_fvar]
      refine or_congr (and_congr Iff.rfl (and_congr ?_ ?_)) (and_congr Iff.rfl ?_)
      · rw [ev_rew]
        exact ev_congr μ exIsOrd.choose (funext fun i => by fin_cases i; exact bval _ _ 1) (uniq _ _)
      · rw [ev_exs]; refine exists_congr fun R => ?_; rw [ev_rew]
        exact ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)
      · rw [ev_rew]
        refine (ev_congr _ _ (show _ = ![α] from ?_) (uniq _ nilE)).trans ?_
        · funext i; fin_cases i; exact bval _ _ 1
        unfold isEmpty; rw [ev_all]; refine forall_congr' fun z => ?_; rw [ev_neg, ev_mem_op, bval, bval]; rfl
    have hFuncIdx : ∀ X : V, ∃! α : V, exEv.choose μ ![X,α] (fun _ => C) φIdx := by
      intro X
      by_cases hXC : μ X C
      · obtain ⟨α,hα,R,hV⟩ := (hS_iff X).mp (hC X hXC)
        refine ⟨α, (hIdx_iff X α).mpr (Or.inl ⟨hXC,hα,R,hV⟩), fun α' hα' => ?_⟩
        rcases (hIdx_iff X α').mp hα' with ⟨_,hα'Ord,R',hV'⟩ | ⟨hno,_⟩
        · exact hStageInj α' α X R' R hα'Ord hα hV' hV
        · exact False.elim (hno hXC)
      · refine ⟨eV, (hIdx_iff X eV).mpr (Or.inr ⟨hXC,heV⟩), fun α' hα' => ?_⟩
        rcases (hIdx_iff X α').mp hα' with ⟨hyes,_⟩ | ⟨_,hEmp⟩
        · exact False.elim (hXC hyes)
        · exact (hExt α' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h),fun h => False.elim (heV w h)⟩
    obtain ⟨A,hA_raw⟩ := zf_rep hZF φIdx (fun _ => C) hFuncIdx C
    have hA_iff : ∀ α : V, μ α A ↔ ∃ X, μ X C ∧ exEv.choose μ ![α] nilE exIsOrd.choose ∧
        ∃ R, exEv.choose μ ![α,X,R] nilE φVal := by
      intro α; rw [hA_raw]; refine exists_congr fun X => ?_
      exact ⟨fun ⟨hXC,h⟩ => by rcases (hIdx_iff X α).mp h with ⟨_,hOrd,hEx⟩ | ⟨hno,_⟩; exact ⟨hXC,hOrd,hEx⟩; exact False.elim (hno hXC),
        fun ⟨hXC,hOrd,hEx⟩ => ⟨hXC, (hIdx_iff X α).mpr (Or.inl ⟨hXC,hOrd,hEx⟩)⟩⟩
    obtain ⟨γ,hγ_un⟩ := zf_union hZF A
    have hγOrd : exEv.choose μ ![γ] nilE exIsOrd.choose :=
      ord_union (fun α hαA => ((hA_iff α).mp hαA).choose_spec.2.1) hγ_un
    obtain ⟨⟨U,RU⟩, hVγ, hUγ⟩ := hValU γ hγOrd
    refine ⟨U, (hS_iff U).mpr ⟨γ,hγOrd,RU,hVγ⟩, fun z => ?_⟩
    have hLeγ : ∀ α : V, μ α A → α = γ ∨ μ α γ := fun α hαA =>
      ord_subset_le hZF ((hA_iff α).mp hαA).choose_spec.2.1 hγOrd fun w hw => (hγ_un w).mpr ⟨α,hαA,hw⟩
    by_cases hγA : μ γ A
    · obtain ⟨X0,hX0C,_,R0,hV0⟩ := (hA_iff γ).mp hγA
      have hX0U : X0 = U := congrArg Prod.fst (hUγ (X0, R0) hV0)
      subst hX0U
      constructor
      · intro hzU; exact ⟨X0,hX0C,hzU⟩
      · rintro ⟨X,hXC,hzX⟩
        obtain ⟨α,hα,R,hV⟩ := (hS_iff X).mp (hC X hXC)
        have hαA : μ α A := (hA_iff α).mpr ⟨X,hXC,hα,R,hV⟩
        rcases hLeγ α hαA with rfl | hαγ
        · have hXU : X = X0 := congrArg Prod.fst (hUγ (X, R) hV)
          exact hXU ▸ hzX
        · exact ((hStage γ X0 RU hγOrd hVγ).2.2 α hαγ X R hV).2.1 z hzX
    · by_cases hγEmp : ∀ w, ¬ μ w γ
      · obtain ⟨hUemp,_⟩ := hValZ γ U RU hγEmp hVγ
        constructor
        · intro hzU; exact False.elim (hUemp z hzU)
        · rintro ⟨X,hXC,hzX⟩
          obtain ⟨α,hα,R,hV⟩ := (hS_iff X).mp (hC X hXC)
          have hαA : μ α A := (hA_iff α).mpr ⟨X,hXC,hα,R,hV⟩
          have hαEmp : ∀ w, ¬ μ w α := fun w hw => hγEmp w ((hγ_un w).mpr ⟨α,hαA,hw⟩)
          exact False.elim ((hValZ α X R hαEmp hV).1 z hzX)
      · push Not at hγEmp
        have hγLim : exEv.choose μ ![γ] nilE exIsLimit.choose := by
          rw [exIsLimit.choose_spec]; refine ⟨hγEmp,fun β hβγ => ?_⟩
          obtain ⟨α,hαA,hβα⟩ := (hγ_un β).mp hβγ
          have hαOrd : exEv.choose μ ![α] nilE exIsOrd.choose := ((hA_iff α).mp hαA).choose_spec.2.1
          have hαγ : μ α γ := by
            rcases hLeγ α hαA with rfl | hlt
            · exact False.elim (hγA hαA)
            · exact hlt
          obtain ⟨β',hβ'⟩ := exists_succ hZF β
          have hβ'Ord := ord_succ (ord_mem hγOrd hβγ) hβ'
          have hβ'sub : ∀ w, μ w β' → μ w α := fun w hw => by
            rcases (hβ' w).mp hw with rfl | hwβ
            · exact hβα
            · exact ((exIsOrd.choose_spec V μ α).mp hαOrd).1 β hβα w hwβ
          rcases ord_subset_le hZF hβ'Ord hαOrd hβ'sub with rfl | hβ'α
          · exact ⟨β',hαγ,hβ'⟩
          · exact ⟨β',((exIsOrd.choose_spec V μ γ).mp hγOrd).1 α hαγ β' hβ'α,hβ'⟩
        obtain ⟨hUlim,_⟩ := hValL γ U RU hγOrd hγLim hVγ
        constructor
        · intro hzU
          obtain ⟨β,hβγ,Xβ,Rβ,hVβ,hzβ⟩ := (hUlim z).mp hzU
          obtain ⟨α,hαA,hβα⟩ := (hγ_un β).mp hβγ
          obtain ⟨X,hXC,hαOrd,R,hV⟩ := (hA_iff α).mp hαA
          exact ⟨X,hXC,((hStage α X R hαOrd hV).2.2 β hβα Xβ Rβ hVβ).2.1 z hzβ⟩
        · rintro ⟨X,hXC,hzX⟩
          obtain ⟨α,hα,R,hV⟩ := (hS_iff X).mp (hC X hXC)
          have hαA : μ α A := (hA_iff α).mpr ⟨X,hXC,hα,R,hV⟩
          have hαγ : μ α γ := by
            rcases hLeγ α hαA with rfl | hlt
            · exact False.elim (hγA hαA)
            · exact hlt
          exact (hUlim z).mpr ⟨α,hαγ,X,R,hV,hzX⟩
  -- Clause 4: Upward covering
  have hCoverS : ∀ A : V, (∀ a, μ a A → ∃ X, exEv.choose μ ![X] nilE φS ∧ μ a X) →
      ∃ X : V, exEv.choose μ ![X] nilE φS ∧ ∀ a, μ a A → μ a X := by
    intro A hA
    let φMinOrd : PredN 2 :=
      ((op memOp ![#0,&0]) ⋏
       (bindV ![#1] nilE ▹ exIsOrd.choose) ⋏
       (∃¹ (∃¹ ((bindV ![#3,#1,#0] nilE ▹ φVal) ⋏
                op memOp ![#2,#1]))) ⋏
       (ballMem #1
         (∀¹ (∀¹ ((bindV ![#2,#1,#0] nilE ▹ φVal) 🡒
           ∼(op memOp ![#3,#1])))))) ⋎
      ((∼(op memOp ![#0,&0])) ⋏
       (bindV ![#1] nilE ▹ isEmpty))
    have hMin_iff : ∀ a α : V, exEv.choose μ ![a,α] (fun _ => A) φMinOrd ↔
        (μ a A ∧ exEv.choose μ ![α] nilE exIsOrd.choose ∧
         (∃ X R, exEv.choose μ ![α,X,R] nilE φVal ∧ μ a X) ∧
         (∀ β, μ β α → ∀ X R, exEv.choose μ ![β,X,R] nilE φVal → ¬ μ a X)) ∨
        (¬ μ a A ∧ ∀ z, ¬ μ z α) := by
      intro a α; dsimp only [φMinOrd]
      rw [ev_or, ev_and, ev_and, ev_and, ev_and, ev_neg, ev_mem_op, bval, tv_fvar]
      refine or_congr (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_))) (and_congr Iff.rfl ?_)
      · rw [ev_rew]
        exact ev_congr μ exIsOrd.choose (funext fun i => by fin_cases i; exact bval _ _ 1) (uniq _ _)
      · rw [ev_exs]; refine exists_congr fun X => ?_
        rw [ev_exs]; refine exists_congr fun R => ?_
        rw [ev_and, ev_rew, ev_mem_op, bval, bval]
        exact and_congr
          (ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)) Iff.rfl
      · rw [ev_ballMem, bval]; refine forall_congr' fun β => imp_congr Iff.rfl ?_
        rw [ev_all]; refine forall_congr' fun X => ?_
        rw [ev_all]; refine forall_congr' fun R => ?_
        rw [ev_imp, ev_rew, ev_neg, ev_mem_op, bval, bval]
        exact imp_congr
          (ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)) Iff.rfl
      · rw [ev_rew]
        refine (ev_congr _ _ (show _ = ![α] from ?_) (uniq _ nilE)).trans ?_
        · funext i; fin_cases i; exact bval _ _ 1
        unfold isEmpty; rw [ev_all]; refine forall_congr' fun z => ?_; rw [ev_neg, ev_mem_op, bval, bval]; rfl
    have hFuncMin : ∀ a : V, ∃! α : V, exEv.choose μ ![a,α] (fun _ => A) φMinOrd := by
      intro a
      by_cases haA : μ a A
      · obtain ⟨X0,hSX0,haX0⟩ := hA a haA
        obtain ⟨α0,hα0,R0,hV0⟩ := (hS_iff X0).mp hSX0
        obtain ⟨α0',hα0'⟩ := exists_succ hZF α0
        have hα0'Ord := ord_succ hα0 hα0'
        let φHasA : PredN 1 :=
          ∃¹ (∃¹ ((bindV ![#2,#1,#0] nilE ▹ φVal) ⋏
                  op memOp ![(&0: TermN ℕ 3),#1]))
        obtain ⟨D,hD⟩ := zf_sep hZF φHasA (fun _ => a) α0'
        have hD_iff : ∀ β : V, μ β D ↔ μ β α0' ∧ ∃ X R, exEv.choose μ ![β,X,R] nilE φVal ∧ μ a X := by
          intro β; rw [hD]; refine and_congr Iff.rfl ?_
          dsimp only [φHasA]; rw [ev_exs]; refine exists_congr fun X => ?_
          rw [ev_exs]; refine exists_congr fun R => ?_
          rw [ev_and, ev_rew, ev_mem_op, tv_fvar, bval]
          exact and_congr
            (ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _)) Iff.rfl
        obtain ⟨α,hαD,hαMin⟩ := zf_found hZF D ⟨α0, (hD_iff α0).mpr ⟨(hα0' α0).mpr (Or.inl rfl),X0,R0,hV0,haX0⟩⟩
        obtain ⟨hαα0',hαHit⟩ := (hD_iff α).mp hαD
        have hαOrd := ord_mem hα0'Ord hαα0'
        have hαLeast : ∀ β, μ β α → ∀ X R, exEv.choose μ ![β,X,R] nilE φVal → ¬ μ a X := by
          intro β hβα X R hVβ haX
          exact hαMin β ((hD_iff β).mpr ⟨((exIsOrd.choose_spec V μ α0').mp hα0'Ord).1 α hαα0' β hβα,X,R,hVβ,haX⟩) hβα
        refine ⟨α, (hMin_iff a α).mpr (Or.inl ⟨haA,hαOrd,hαHit,hαLeast⟩), fun α' hα' => ?_⟩
        rcases (hMin_iff a α').mp hα' with ⟨_, hα'Ord, ⟨X',R',hV',haX'⟩, hα'Least⟩ | ⟨hno,_⟩
        · rcases ord_trichotomy hZF α' α hα'Ord hαOrd with rfl | hlt | hgt
          · rfl
          · exact False.elim (hαLeast α' hlt X' R' hV' haX')
          · obtain ⟨X,R,hV,haX⟩ := hαHit
            exact False.elim (hα'Least α hgt X R hV haX)
        · exact False.elim (hno haA)
      · refine ⟨eV, (hMin_iff a eV).mpr (Or.inr ⟨haA,heV⟩), fun α' hα' => ?_⟩
        rcases (hMin_iff a α').mp hα' with ⟨hyes,_⟩ | ⟨_,hEmp⟩
        · exact False.elim (haA hyes)
        · exact (hExt α' eV).mpr fun w => ⟨fun h => False.elim (hEmp w h),fun h => False.elim (heV w h)⟩
    obtain ⟨B,hB_raw⟩ := zf_rep hZF φMinOrd (fun _ => A) hFuncMin A
    have hB_iff : ∀ α : V, μ α B ↔ ∃ a, μ a A ∧ exEv.choose μ ![α] nilE exIsOrd.choose ∧
        (∃ X R, exEv.choose μ ![α,X,R] nilE φVal ∧ μ a X) ∧
        (∀ β, μ β α → ∀ X R, exEv.choose μ ![β,X,R] nilE φVal → ¬ μ a X) := by
      intro α; rw [hB_raw]; refine exists_congr fun a => ?_
      exact ⟨fun ⟨haA,h⟩ => by rcases (hMin_iff a α).mp h with ⟨_,h1,h2,h3⟩ | ⟨hno,_⟩; exact ⟨haA,h1,h2,h3⟩; exact False.elim (hno haA),
        fun ⟨haA,h1,h2,h3⟩ => ⟨haA, (hMin_iff a α).mpr (Or.inl ⟨haA,h1,h2,h3⟩)⟩⟩
    obtain ⟨γ,hγ_un⟩ := zf_union hZF B
    have hγOrd : exEv.choose μ ![γ] nilE exIsOrd.choose :=
      ord_union (fun α hαB => ((hB_iff α).mp hαB).choose_spec.2.1) hγ_un
    obtain ⟨⟨Xγ,Rγ⟩, hVγ, hUγ⟩ := hValU γ hγOrd
    refine ⟨Xγ, (hS_iff Xγ).mpr ⟨γ,hγOrd,Rγ,hVγ⟩, fun a haA => ?_⟩
    obtain ⟨α,hαMin,_⟩ := hFuncMin a
    rcases (hMin_iff a α).mp hαMin with ⟨_, hαOrd, ⟨Xα,Rα,hVα,haXα⟩, hαLeast⟩ | ⟨hno,_⟩
    · have hαB : μ α B := (hB_iff α).mpr ⟨a, haA, hαOrd, ⟨Xα,Rα,hVα,haXα⟩, hαLeast⟩
      rcases ord_subset_le hZF hαOrd hγOrd (fun w hw => (hγ_un w).mpr ⟨α,hαB,hw⟩) with rfl | hαγ
      · have hXeq : Xα = Xγ := congrArg Prod.fst (hUγ (Xα, Rα) hVα)
        exact hXeq ▸ haXα
      · exact ((hStage γ Xγ Rγ hγOrd hVγ).2.2 α hαγ Xα Rα hVα).2.1 a haXα
    · exact False.elim (hno haA)
  -- Clause 5: Def-closure
  have hDefS : ∀ X : V, exEv.choose μ ![X] nilE φS →
      ∀ (k: ℕ) (ψ: Sent (k + 1)) (p: Fin k → {x // μ x X}),
        ∃ Y : V, exEv.choose μ ![Y] nilE φS ∧
          ∃ Z : V, μ Z Y ∧ ∀ u, μ u Z ↔
            ∃ hu : μ u X, exEv.choose (fun a b: {x // μ x X} => μ a.1 b.1) (⟨u,hu⟩ :> p) nilE ψ := by
    intro X hSX k ψ p
    obtain ⟨α,hα,R,hV⟩ := (hS_iff X).mp hSX
    obtain ⟨α',hα'⟩ := exists_succ hZF α
    have hα'Ord := ord_succ hα hα'
    obtain ⟨⟨Y,R'⟩, hV', _⟩ := hValU α' hα'Ord
    obtain ⟨hTrX,hWOX,_⟩ := hStage α X R hα hV
    have hOp := hValS α α' X R Y R' hα hα' hV hV'
    obtain ⟨Z,hZY,hZ⟩ := (hStep X R Y R' hTrX hWOX hOp).2.2.2.2 k ψ p
    exact ⟨Y, (hS_iff Y).mpr ⟨α',hα'Ord,R',hV'⟩, Z, hZY, hZ⟩
  -- Step 5: Invoke H2 to obtain ({x // P x}, μ|_P) ⊨ ZF!
  let P : V → Prop := fun x => ∃ X, exEv.choose μ ![X] nilE φS ∧ μ x X
  let mP : {x // P x} → {x // P x} → Prop := fun a b => μ a.1 b.1
  have hTransP : ∀ x y : V, P y → μ x y → P x := by
    rintro x y ⟨X,hSX,hyX⟩ hxy
    exact ⟨X,hSX,hTransS X hSX x y hyX hxy⟩
  have hZFP_raw := h2 V μ hZF_raw φS
    (fun X hSX => hTransS X ((ev_eq_raw μ φS ![X]).mpr hSX))
    (fun X Y hSX hSY => hTrichS X Y ((ev_eq_raw μ φS ![X]).mpr hSX) ((ev_eq_raw μ φS ![Y]).mpr hSY))
    (fun C hC =>
      let ⟨U,hSU,hU⟩ := hUnionS C (fun X hXC => (ev_eq_raw μ φS ![X]).mpr (hC X hXC))
      ⟨U,(ev_eq_raw μ φS ![U]).mp hSU,hU⟩)
    (fun A hA =>
      let ⟨X,hSX,hX⟩ := hCoverS A (fun a haA =>
        let ⟨Y,hSY,haY⟩ := hA a haA; ⟨Y,(ev_eq_raw μ φS ![Y]).mpr hSY,haY⟩)
      ⟨X,(ev_eq_raw μ φS ![X]).mp hSX,hX⟩)
    (fun X hSX k ψ p =>
      let ⟨Y,hSY,Z,hZY,hZ⟩ := hDefS X ((ev_eq_raw μ φS ![X]).mpr hSX) k ψ p
      ⟨Y, (ev_eq_raw μ φS ![Y]).mp hSY, Z, hZY, fun u => (hZ u).trans
        (exists_congr fun hu => ev_eq_raw (fun a b: {x // μ x X} => μ a.1 b.1) ψ (⟨u,hu⟩ :> p))⟩)
  -- Convert hZFP_raw from H2's P_raw (using raw ev) to our P (using exEv.choose)
  let evRaw (V: Type) (m: V → V → Prop) {n: ℕ} (e: Fin n → V) (φ: Sent n) := rawEv m e φ
  have hPfun : P = (fun x => ∃ X, evRaw V μ ![X] φS ∧ μ x X) :=
    funext fun x => propext (exists_congr fun X => and_congr (ev_eq_raw μ φS ![X]) Iff.rfl)
  have hZFP_rawP : ∀ ψ ∈ 𝗭𝗙, evRaw {x // P x} mP Fin.elim0 ψ := by
    dsimp only [mP]; rw [hPfun]; exact hZFP_raw
  have hZFP : ∀ ψ ∈ 𝗭𝗙, exEv.choose mP Fin.elim0 nilE ψ :=
    fun ψ hψ => (ev_eq_raw mP ψ Fin.elim0).mpr (hZFP_rawP ψ hψ)
  -- Step 6: Instantiate H1's φOp & exTransfiniteL on ({x // P x}, mP) + absoluteness of φOp!
  obtain ⟨hFuncP_raw,_,_⟩ := hOpAll {x // P x} mP hZFP_rawP
  have hFuncP : ∀ X R : {x // P x}, ∃! p : {x // P x} × {x // P x},
      exEv.choose mP ![X,R,p.1,p.2] nilE φOp := by
    intro X R; obtain ⟨p,hp,hpu⟩ := hFuncP_raw X R
    exact ⟨p, (ev_eq_raw mP φOp ![X,R,p.1,p.2]).mpr hp,
      fun q hq => hpu q ((ev_eq_raw mP φOp ![X,R,q.1,q.2]).mp hq)⟩
  obtain ⟨hValPU,hValPZ,hValPS,hValPL⟩ := (exTransfiniteL φOp).choose_spec {x // P x} mP hZFP hFuncP
  have hOpAbs : ∀ X R Y R' : {x // P x},
      exEv.choose mP ![X,R,Y,R'] nilE φOp ↔
      exEv.choose μ ![X.1,R.1,Y.1,R'.1] nilE φOp := fun X R Y R' =>
    (ev_eq_raw mP φOp ![X,R,Y,R']).trans
      ((hAbsRaw P hTransP hZFP_rawP X R Y R').trans (ev_eq_raw μ φOp ![X.1,R.1,Y.1,R'.1]).symm)
  -- Step 7: Prove (L_α^P, R_α^P) = (L_α^V, R_α^V) for all α ∈ Ord^V by definable ord_trans_ind!
  let φP : Sent 1 :=
    ∃¹ ((bindV ![#0] nilE ▹ φS) ⋏ op memOp ![#1,#0])
  have hφP_iff : ∀ x : V, P x ↔ exEv.choose μ ![x] nilE φP := by
    intro x; dsimp only [P, φP]
    rw [ev_exs]; refine exists_congr fun X => ?_
    rw [ev_and, ev_rew, ev_mem_op, bval, bval]
    exact and_congr (ev_congr μ φS (funext fun i => by fin_cases i; exact bval _ _ 0) (uniq _ _)).symm Iff.rfl
  let relVal : Sent 3 := (exRelativize φP).choose φVal
  have hRelVal_iff : ∀ a b c : {x // P x},
      exEv.choose μ ![a.1,b.1,c.1] nilE relVal ↔
      exEv.choose mP ![a,b,c] nilE φVal := by
    intro a b c
    have h := (exRelativize φP).choose_spec μ P hφP_iff ![a,b,c] nilE φVal
    refine (ev_congr μ relVal ?_ ?_).trans h
    · funext i; fin_cases i <;> rfl
    · exact uniq _ _
  let φAgree : PredN 1 :=
    (bindV ![#0] nilE ▹ φP) ⋏
    (∃¹ (∃¹ ((bindV ![#1] nilE ▹ φP) ⋏
            (bindV ![#0] nilE ▹ φP) ⋏
            (bindV ![#2,#1,#0] nilE ▹ relVal) ⋏
            (bindV ![#2,#1,#0] nilE ▹ φVal))))
  have hAgree_iff : ∀ α : V, exEv.choose μ ![α] (fun _ => eV) φAgree ↔
      P α ∧ ∃ X R : V, P X ∧ P R ∧
        exEv.choose μ ![α,X,R] nilE relVal ∧
        exEv.choose μ ![α,X,R] nilE φVal := by
    intro α; dsimp only [φAgree]
    rw [ev_and, ev_rew]
    refine and_congr
      ((ev_congr μ φP (funext fun i => by fin_cases i; exact bval _ _ 0) (uniq _ _)).trans (hφP_iff α).symm) ?_
    rw [ev_exs]; refine exists_congr fun X => ?_
    rw [ev_exs]; refine exists_congr fun R => ?_
    rw [ev_and, ev_and, ev_and, ev_rew, ev_rew, ev_rew, ev_rew]
    refine and_congr
      ((ev_congr μ φP (funext fun i => by fin_cases i; exact bval _ _ 1) (uniq _ _)).trans (hφP_iff X).symm)
      (and_congr
        ((ev_congr μ φP (funext fun i => by fin_cases i; exact bval _ _ 0) (uniq _ _)).trans (hφP_iff R).symm)
        (and_congr
          (ev_congr μ relVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _))
          (ev_congr μ φVal (funext fun i => by fin_cases i <;> exact bval _ _ _) (uniq _ _))))
  have hAllAgree : ∀ α : V, exEv.choose μ ![α] nilE exIsOrd.choose →
      exEv.choose μ ![α] (fun _ => eV) φAgree := by
    refine ord_trans_ind hZF φAgree (fun _ => eV) fun α hα ih_raw => (hAgree_iff α).mpr ?_
    have ih : ∀ β, μ β α → P β ∧ ∃ X R : V, P X ∧ P R ∧
        exEv.choose μ ![β,X,R] nilE relVal ∧ exEv.choose μ ![β,X,R] nilE φVal :=
      fun β hβα => (hAgree_iff β).mp (ih_raw β hβα)
    -- Every ordinal α ∈ Ord^V satisfies P α (via α ∈ L_{succ α}!)
    have hαP : P α := by
      obtain ⟨α',hα'⟩ := exists_succ hZF α
      have hα'Ord := ord_succ hα hα'
      obtain ⟨⟨Y,R'⟩, hV', _⟩ := hValU α' hα'Ord
      have hαY := ((hOrdInL α' Y R' hα'Ord hV' α).mpr ((hα' α).mpr (Or.inl rfl))).1
      exact ⟨Y, (hS_iff Y).mpr ⟨α',hα'Ord,R',hV'⟩, hαY⟩
    let αP : {x // P x} := ⟨α,hαP⟩
    have hαPOrd : exEv.choose mP ![αP] nilE exIsOrd.choose :=
      (isOrd_abs_trans P hTransP α hαP).mpr hα
    obtain ⟨⟨XP,RP⟩, hVP, _⟩ := hValPU αP hαPOrd
    obtain ⟨⟨XV,RV⟩, hVV, _⟩ := hValU α hα
    have hEqPair : XP.1 = XV ∧ RP.1 = RV := by
      rcases ord_cases hZF hα with hEmp | ⟨β,hβα,hαs⟩ | hLim
      · obtain ⟨hXVemp,hRVemp⟩ := hValZ α XV RV hEmp hVV
        obtain ⟨hXPemp,hRPemp⟩ := hValPZ αP XP RP (fun z hz => hEmp z.1 hz) hVP
        refine ⟨(hExt XP.1 XV).mpr fun z => ⟨fun hz => False.elim (hXPemp ⟨z,hTransP z XP.1 XP.2 hz⟩ hz), fun hz => False.elim (hXVemp z hz)⟩,
                (hExt RP.1 RV).mpr fun z => ⟨fun hz => False.elim (hRPemp ⟨z,hTransP z RP.1 RP.2 hz⟩ hz), fun hz => False.elim (hRVemp z hz)⟩⟩
      · obtain ⟨hβP,Xβ,Rβ,hXβP,hRβP,hVβRel,hVβV⟩ := ih β hβα
        let βP : {x // P x} := ⟨β,hβP⟩
        have hβPOrd : exEv.choose mP ![βP] nilE exIsOrd.choose :=
          (isOrd_abs_trans P hTransP β hβP).mpr (ord_mem hα hβα)
        have hVβP : exEv.choose mP ![βP,⟨Xβ,hXβP⟩,⟨Rβ,hRβP⟩] nilE φVal :=
          (hRelVal_iff βP ⟨Xβ,hXβP⟩ ⟨Rβ,hRβP⟩).mp hVβRel
        have hαPs : ∀ z : {x // P x}, mP z αP ↔ z = βP ∨ mP z βP := fun z => by
          change μ z.1 α ↔ z = βP ∨ μ z.1 β; rw [hαs z.1, Subtype.ext_iff]
        have hOpP := hValPS βP αP ⟨Xβ,hXβP⟩ ⟨Rβ,hRβP⟩ XP RP hβPOrd hαPs hVβP hVP
        have hOpV1 : exEv.choose μ ![Xβ,Rβ,XP.1,RP.1] nilE φOp :=
          (hOpAbs ⟨Xβ,hXβP⟩ ⟨Rβ,hRβP⟩ XP RP).mp hOpP
        have hOpV2 : exEv.choose μ ![Xβ,Rβ,XV,RV] nilE φOp :=
          hValS β α Xβ Rβ XV RV (ord_mem hα hβα) hαs hVβV hVV
        obtain ⟨_,_,hUop⟩ := hFunc Xβ Rβ
        have heq := (hUop (XP.1, RP.1) hOpV1).trans (hUop (XV, RV) hOpV2).symm
        exact ⟨congrArg Prod.fst heq,congrArg Prod.snd heq⟩
      · have hLim' := (exIsLimit.choose_spec V μ α).mp hLim
        have hαPLim : exEv.choose mP ![αP] nilE exIsLimit.choose := by
          rw [exIsLimit.choose_spec]
          refine ⟨let ⟨z,hz⟩ := hLim'.1; ⟨⟨z,hTransP z α hαP hz⟩, hz⟩, fun βP hβP => ?_⟩
          obtain ⟨γ,hγα,hγs⟩ := hLim'.2 βP.1 hβP
          refine ⟨⟨γ,hTransP γ α hαP hγα⟩, hγα, fun z => by
            change μ z.1 γ ↔ z = βP ∨ μ z.1 βP.1; rw [hγs z.1, Subtype.ext_iff]⟩
        obtain ⟨hXPlim,hRPlim⟩ := hValPL αP XP RP hαPOrd hαPLim hVP
        obtain ⟨hXVlim,hRVlim⟩ := hValL α XV RV hα hLim hVV
        refine ⟨(hExt XP.1 XV).mpr fun z => ?_,(hExt RP.1 RV).mpr fun q => ?_⟩
        · constructor
          · intro hz
            obtain ⟨βP,hβP,AP,BP,hVβP,hzA⟩ := (hXPlim ⟨z,hTransP z XP.1 XP.2 hz⟩).mp hz
            obtain ⟨_,Xβ,Rβ,hXβP,hRβP,hVβRel,hVβV⟩ := ih βP.1 hβP
            have hVβP2 := (hRelVal_iff βP ⟨Xβ,hXβP⟩ ⟨Rβ,hRβP⟩).mp hVβRel
            obtain ⟨_,_,hUβP⟩ := hValPU βP (ord_mem hαPOrd hβP)
            have hAeq : AP = ⟨Xβ,hXβP⟩ := congrArg Prod.fst ((hUβP (AP, BP) hVβP).trans (hUβP (⟨Xβ,hXβP⟩, ⟨Rβ,hRβP⟩) hVβP2).symm)
            have hA1 : AP.1 = Xβ := congrArg Subtype.val hAeq
            exact (hXVlim z).mpr ⟨βP.1,hβP,Xβ,Rβ,hVβV,hA1 ▸ hzA⟩
          · intro hz
            obtain ⟨β,hβα,A,B,hVβV,hzA⟩ := (hXVlim z).mp hz
            obtain ⟨hβP,Xβ,Rβ,hXβP,hRβP,hVβRel,hVβV2⟩ := ih β hβα
            obtain ⟨_,_,hUβV⟩ := hValU β (ord_mem hα hβα)
            have hAeq : A = Xβ := congrArg Prod.fst ((hUβV (A, B) hVβV).trans (hUβV (Xβ, Rβ) hVβV2).symm)
            have hzXβ : μ z Xβ := hAeq ▸ hzA
            have hzP : P z := hTransP z Xβ hXβP hzXβ
            have hVβP := (hRelVal_iff ⟨β,hβP⟩ ⟨Xβ,hXβP⟩ ⟨Rβ,hRβP⟩).mp hVβRel
            exact (hXPlim ⟨z,hzP⟩).mpr ⟨⟨β,hβP⟩, hβα, ⟨Xβ,hXβP⟩, ⟨Rβ,hRβP⟩, hVβP, hzXβ⟩
        · constructor
          · intro hq
            obtain ⟨βP,hβP,AP,BP,hVβP,hqB⟩ := (hRPlim ⟨q,hTransP q RP.1 RP.2 hq⟩).mp hq
            obtain ⟨_,Xβ,Rβ,hXβP,hRβP,hVβRel,hVβV⟩ := ih βP.1 hβP
            have hVβP2 := (hRelVal_iff βP ⟨Xβ,hXβP⟩ ⟨Rβ,hRβP⟩).mp hVβRel
            obtain ⟨_,_,hUβP⟩ := hValPU βP (ord_mem hαPOrd hβP)
            have hBeq : BP = ⟨Rβ,hRβP⟩ := congrArg Prod.snd ((hUβP (AP, BP) hVβP).trans (hUβP (⟨Xβ,hXβP⟩, ⟨Rβ,hRβP⟩) hVβP2).symm)
            have hB1 : BP.1 = Rβ := congrArg Subtype.val hBeq
            exact (hRVlim q).mpr ⟨βP.1,hβP,Xβ,Rβ,hVβV,hB1 ▸ hqB⟩
          · intro hq
            obtain ⟨β,hβα,A,B,hVβV,hqB⟩ := (hRVlim q).mp hq
            obtain ⟨hβP,Xβ,Rβ,hXβP,hRβP,hVβRel,hVβV2⟩ := ih β hβα
            obtain ⟨_,_,hUβV⟩ := hValU β (ord_mem hα hβα)
            have hBeq : B = Rβ := congrArg Prod.snd ((hUβV (A, B) hVβV).trans (hUβV (Xβ, Rβ) hVβV2).symm)
            have hqRβ : μ q Rβ := hBeq ▸ hqB
            have hqP : P q := hTransP q Rβ hRβP hqRβ
            have hVβP := (hRelVal_iff ⟨β,hβP⟩ ⟨Xβ,hXβP⟩ ⟨Rβ,hRβP⟩).mp hVβRel
            exact (hRPlim ⟨q,hqP⟩).mpr ⟨⟨β,hβP⟩, hβα, ⟨Xβ,hXβP⟩, ⟨Rβ,hRβP⟩, hVβP, hqRβ⟩
    refine ⟨hαP,XV,RV,hEqPair.1 ▸ XP.2,hEqPair.2 ▸ RP.2,?_,hVV⟩
    have hRel := (hRelVal_iff αP XP RP).mpr hVP
    rw [hEqPair.1, hEqPair.2] at hRel; exact hRel
  -- Step 8: Assemble all 6 clauses of parent H1!
  refine ⟨φS,?_,?_,?_,?_,?_,?_⟩
  · intro X hSX; exact hTransS X ((ev_eq_raw μ φS ![X]).mpr hSX)
  · intro X Y hSX hSY; exact hTrichS X Y ((ev_eq_raw μ φS ![X]).mpr hSX) ((ev_eq_raw μ φS ![Y]).mpr hSY)
  · intro C hC
    obtain ⟨U,hSU,hU⟩ := hUnionS C (fun X hXC => (ev_eq_raw μ φS ![X]).mpr (hC X hXC))
    exact ⟨U,(ev_eq_raw μ φS ![U]).mp hSU,hU⟩
  · intro A hA
    obtain ⟨X,hSX,hX⟩ := hCoverS A (fun a haA =>
      let ⟨Y,hSY,haY⟩ := hA a haA; ⟨Y,(ev_eq_raw μ φS ![Y]).mpr hSY,haY⟩)
    exact ⟨X,(ev_eq_raw μ φS ![X]).mp hSX,hX⟩
  · intro X hSX k ψ p
    obtain ⟨Y,hSY,Z,hZY,hZ⟩ := hDefS X ((ev_eq_raw μ φS ![X]).mpr hSX) k ψ p
    exact ⟨Y, (ev_eq_raw μ φS ![Y]).mp hSY, Z, hZY, fun u => (hZ u).trans
      (exists_congr fun hu => ev_eq_raw (fun a b: {x // μ x X} => μ a.1 b.1) ψ (⟨u,hu⟩ :> p))⟩
  · intro X hSX
    obtain ⟨α,hα,R,hV⟩ := (hS_iff X).mp ((ev_eq_raw μ φS ![X]).mpr hSX)
    obtain ⟨_,hWOX,_⟩ := hStage α X R hα hV
    obtain ⟨_,hAsym,hMin⟩ := (hWO_iff_raw X R).mp hWOX
    obtain ⟨_,X',R',_,hR'P,_,hV'⟩ := (hAgree_iff α).mp (hAllAgree α hα)
    obtain ⟨_,_,hU⟩ := hValU α hα
    have heq := (hU (X, R) hV).trans (hU (X', R') hV').symm
    have hReq : R = R' := congrArg Prod.snd heq
    have hRP : P R := hReq ▸ hR'P
    obtain ⟨W,hSW,hRW⟩ := hRP
    refine ⟨R, ⟨W,(ev_eq_raw μ φS ![W]).mp hSW,hRW⟩, ?_, ?_⟩
    · intro a b ha hb ⟨⟨q1,hq1,h1⟩, ⟨q2,hq2,h2⟩⟩
      exact hAsym a b ha hb ⟨⟨q1,hq1,(ev_eq_raw μ kpF ![q1,a,b]).mpr h1⟩,
        ⟨q2,hq2,(ev_eq_raw μ kpF ![q2,b,a]).mpr h2⟩⟩
    · intro W0 hW0 hW0ne
      obtain ⟨m,hmW0,hmMin⟩ := hMin W0 hW0 hW0ne
      exact ⟨m, hmW0, fun y hy hne =>
        let ⟨q,hqR,hqk⟩ := hmMin y hy hne
        ⟨q,hqR,(ev_eq_raw μ kpF ![q,m,y]).mp hqk⟩⟩

end Stages
namespace BuildStages
open C14Cert

/-
# Closure under set operations in a model of ZF

The construction uses the Tarski evaluation and basic model lemmas of Narden91's
Constant14 reductions. Absoluteness of the minimal inductive set uses the argument
of Narden91 and KevinBigham in `Constant14.c14_le_20.R1.H1.R1.H2`.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

namespace OMA.Constant14Step

open Stages

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/reductions/Constant14.c14_upper_bound.R1.H2.R1.H1.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @LordMike, @Narden91. Strengthened to retain definability and cofinality.
open C14Cert
lemma zf_inf {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ) :
    ∃ I : V, (∀ e: V, (∀ y, ¬ μ y e) → μ e I) ∧
      (∀ x: V, μ x I → ∀ x' : V, (∀ z, μ z x' ↔ z = x ∨ μ z x) → μ x' I) := by
  have h := hZF Axiom.infinity ZermeloFraenkel.axiom_of_infinity
  unfold Axiom.infinity at h
  rw [ev_exs] at h
  obtain ⟨I,hI⟩ := h
  rw [ev_and] at hI
  refine ⟨I,?_,?_⟩
  · intro e he
    have h1 := hI.1
    rw [ev_all] at h1
    have h1e := h1 e
    rw [ev_imp, ev_isEmpty, ev_mem_op, bval, bval] at h1e
    exact h1e he
  · intro x hx x' hx'
    have h2 := hI.2
    rw [ev_ballMem] at h2
    have h2x := h2 x (by rw [bval]; exact hx)
    rw [ev_all] at h2x
    have h2x' := h2x x'
    rw [ev_imp, ev_isSucc, ev_mem_op, bval, bval, bval] at h2x'
    exact h2x' hx'

private structure Model where
  V : Type
  mem : V → V → Prop
  sat : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 nilE ψ

private instance : CoeSort Model Type := ⟨Model.V⟩
private instance (M: Model) : Membership M M := ⟨fun b a => M.mem a b⟩

variable {M: Model}

abbrev Holds (M: Model) {n: ℕ} (e: Fin n → M) (φ: Sent n) : Prop :=
  exEv.choose M.mem e nilE φ

lemma extensionality {x y: M} (h: ∀ z : M, z ∈ x ↔ z ∈ y) : x = y :=
  (zf_ext M.sat x y).mpr h

def zero (M: Model) : M := (zf_empty M.sat).choose

@[local simp] lemma not_mem_zero (x: M) : x ∉ zero M :=
  (zf_empty M.sat).choose_spec x

def pair (x y: M) : M := (zf_pair M.sat x y).choose

@[local simp] lemma mem_pair (x y z: M) : z ∈ pair x y ↔ z = x ∨ z = y :=
  (zf_pair M.sat x y).choose_spec z

def join (x: M) : M := (zf_union M.sat x).choose

@[local simp] lemma mem_join (x z: M) : z ∈ join x ↔ ∃ w : M, w ∈ x ∧ z ∈ w :=
  (zf_union M.sat x).choose_spec z

def upair (x y: M) : M := join (pair x y)

@[local simp] lemma mem_upair (x y z: M) : z ∈ upair x y ↔ z ∈ x ∨ z ∈ y := by
  simp [upair]

def add (x s: M) : M := upair (pair x x) s

@[local simp] lemma mem_add (x s z: M) : z ∈ add x s ↔ z = x ∨ z ∈ s := by
  simp [add]

def kp (x y: M) : M := pair (pair x x) (pair x y)

@[local simp] lemma holds_kpair (q x y: M) : Holds M ![q,x,y] kpF ↔ q = kp x y := by
  have h : Holds M ![kp x y,x,y] kpF := by
    apply (kpair_eval_iff M.sat _ _ _).mpr
    exact ⟨pair x x, pair x y, fun w => (mem_pair x x w).trans or_self_iff,
      mem_pair x y, mem_pair _ _⟩
  exact ⟨fun g => kpair_uniq M.sat g h,fun e => e.symm ▸ h⟩

lemma kp_inj {x y a b: M} (h: kp x y = kp a b) : x = a ∧ y = b := by
  exact kpair_inj M.sat ((holds_kpair (kp x y) x y).mpr rfl) ((holds_kpair (kp x y) a b).mpr h)

def En (R a b: M) : Prop := kp a b ∈ R

def enF : Sent 3 := “R a b. ∃ q ∈ R, !kpF q a b”

lemma sep {n: ℕ} (φ: Sent (n + 1)) (e: Fin n → M) (X: M) :
    ∃ Y : M, ∀ x : M, x ∈ Y ↔ x ∈ X ∧ Holds M (x :> e) φ := by
  let ε : ℕ → M := fun i => if h : i < n then e ⟨i,h⟩ else zero M
  let ρ : Rew ℒₛₑₜ Empty (n + 1) ℕ 1 :=
    bindV ((#0: TermN ℕ 1) :> fun i : Fin n => &i.val) nilE
  obtain ⟨Y,hY⟩ := zf_sep M.sat (ρ ▹ φ) ε X
  refine ⟨Y,fun x => (hY x).trans (and_congr_right fun _ => ?_)⟩
  rw [ev_rew]
  apply ev_congr
  · funext i
    cases i using Fin.cases with
    | zero => exact bval _ _ _
    | succ i =>
      change exTv.choose ![x] ε (&i.val) = e i
      rw [exTv.choose_spec.2]
      simp [ε, i.isLt]
  · exact uniq _ _

lemma rep {n: ℕ} (φ: Sent (n + 2)) (e: Fin n → M)
    (h: ∀ x : M, ∃! y : M, Holds M (x :> y :> e) φ) (X: M) :
    ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ Holds M (x :> y :> e) φ := by
  let ε : ℕ → M := fun i => if h : i < n then e ⟨i,h⟩ else zero M
  let ρ : Rew ℒₛₑₜ Empty (n + 2) ℕ 2 :=
    bindV ((#0: TermN ℕ 2) :> #1 :> fun i : Fin n => &i.val) nilE
  have H (x y: M) : exEv.choose M.mem ![x,y] ε (ρ ▹ φ) ↔ Holds M (x :> y :> e) φ := by
    rw [ev_rew]
    apply ev_congr
    · funext i
      cases i using Fin.cases with
      | zero => exact bval _ _ _
      | succ i =>
        cases i using Fin.cases with
        | zero => exact bval _ _ _
        | succ i =>
          change exTv.choose ![x,y] ε (&i.val) = e i
          rw [exTv.choose_spec.2]
          simp [ε, i.isLt]
    · exact uniq _ _
  obtain ⟨Y,hY⟩ := zf_rep M.sat (ρ ▹ φ) ε (fun x => (existsUnique_congr (H x ·)).mpr (h x)) X
  exact ⟨Y,fun y => (hY y).trans (exists_congr fun x => and_congr_right fun _ => H x y)⟩

lemma ev_app1 {m: ℕ} (e: Fin m → M) (φ: Sent 1)
    (i0: Fin m) : Holds M e (φ ⇜ ![#i0]) ↔ Holds M ![e i0] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i; exact bval _ _ _
  · rfl

lemma ev_app2 {m: ℕ} (e: Fin m → M) (φ: Sent 2)
    (i0 i1: Fin m) : Holds M e (φ ⇜ ![#i0,#i1]) ↔ Holds M ![e i0,e i1] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact bval _ _ _
  · rfl

lemma ev_app3 {m: ℕ} (e: Fin m → M) (φ: Sent 3)
    (i0 i1 i2: Fin m) : Holds M e (φ ⇜ ![#i0,#i1,#i2]) ↔ Holds M ![e i0,e i1,e i2] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact bval _ _ _
  · rfl

lemma ev_app4 {m: ℕ} (e: Fin m → M) (φ: Sent 4)
    (i0 i1 i2 i3: Fin m) : Holds M e (φ ⇜ ![#i0,#i1,#i2,#i3]) ↔ Holds M ![e i0,e i1,e i2,e i3] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact bval _ _ _
  · rfl

lemma ev_app5 {m: ℕ} (e: Fin m → M) (φ: Sent 5)
    (i0 i1 i2 i3 i4: Fin m) : Holds M e (φ ⇜ ![#i0,#i1,#i2,#i3,#i4]) ↔ Holds M ![e i0,e i1,e i2,e i3,e i4] φ := by
  unfold Holds
  rw [ev_subst]
  apply ev_congr
  · funext i
    fin_cases i <;> exact bval _ _ _
  · rfl

lemma holds_en (R a b: M) : Holds M ![R,a,b] enF ↔ En R a b := by
  unfold enF Holds
  rw [ev_bexsMem, bval]
  change (∃ q: M, q ∈ R ∧ Holds M (q :> ![R,a,b]) (kpF ⇜ ![#0,#2,#3])) ↔ _
  simp only [ev_app3, holds_kpair]
  change (∃ q: M, q ∈ R ∧ q = kp a b) ↔ kp a b ∈ R
  aesop

abbrev Sub (A B: M) : Prop := ∀ z : M, z ∈ A → z ∈ B

lemma hSub (A B: M) : Holds M ![A,B] isSubsetOf ↔ Sub A B := by
  unfold Holds isSubsetOf
  rw [ev_ballMem, bval]
  simp only [ev_mem_op, bval]
  rfl

lemma hEmpty (x: M) : Holds M ![x] isEmpty ↔ x = zero M := by
  have h : Holds M ![x] isEmpty ↔ ∀ z : M, z ∉ x := by
    simp only [Holds, isEmpty, ev_all, ev_neg, ev_mem_op, bval]
    rfl
  refine h.trans ⟨fun h => extensionality fun z => iff_of_false (h z) (not_mem_zero z),?_⟩
  rintro rfl z
  exact not_mem_zero z

def succ (a: M) : M := add a a

lemma hSucc (b a: M) : Holds M ![b,a] isSucc ↔ b = succ a := by
  have h : Holds M ![b,a] isSucc ↔ ∀ z : M, z ∈ b ↔ z = a ∨ z ∈ a := by
    simp only [Holds, isSucc, ev_all, ev_iff, ev_or, ev_mem_op, ev_eq_op, bval]
    rfl
  refine h.trans ⟨fun h => extensionality fun z => (h z).trans (mem_add _ _ _).symm,?_⟩
  rintro rfl
  exact mem_add _ _

def pow (A: M) : M := (zf_power M.sat A).choose

@[local simp] lemma mem_pow (A z: M) : z ∈ pow A ↔ Sub z A :=
  (zf_power M.sat A).choose_spec z

def prodCond : Sent 3 := “q A B. ∃ a ∈ A, ∃ b ∈ B, !kpF q a b”

lemma hProdCond (q A B: M) : Holds M ![q,A,B] prodCond ↔
    ∃ a ∈ A, ∃ b ∈ B, q = kp a b := by
  simp only [prodCond, Holds, ev_bexsMem, bval, ev_app3, holds_kpair]
  rfl

lemma prod_exists (A B: M) : ∃ T : M, ∀ q : M,
    q ∈ T ↔ ∃ a ∈ A, ∃ b ∈ B, q = kp a b := by
  obtain ⟨T,hT⟩ := sep prodCond ![A,B] (pow (pow (upair A B)))
  refine ⟨T,fun q => (hT q).trans ?_⟩
  rw [hProdCond]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := h
  simp only [kp, mem_pow, Sub, mem_pair, mem_upair]
  intro t ht u hu
  rcases ht with rfl | rfl
  · have h := (mem_pair a a u).mp hu
    rcases h with rfl | rfl <;> exact Or.inl ha
  · have h := (mem_pair a b u).mp hu
    rcases h with rfl | rfl
    · exact Or.inl ha
    · exact Or.inr hb

def prod (A B: M) : M := (prod_exists A B).choose

lemma mem_prod (A B q: M) : q ∈ prod A B ↔ ∃ a ∈ A, ∃ b ∈ B, q = kp a b :=
  (prod_exists A B).choose_spec q

lemma kp_mem_prod {A B a b: M} : kp a b ∈ prod A B ↔ a ∈ A ∧ b ∈ B := by
  rw [mem_prod]
  refine ⟨?_, fun ⟨ha,hb⟩ => ⟨a,ha,b,hb,rfl⟩⟩
  rintro ⟨u,hu,v,hv,h⟩
  obtain ⟨rfl,rfl⟩ := kp_inj h
  exact ⟨hu,hv⟩

lemma hProd (T A B: M) : Holds M ![T,A,B] prod.dfn ↔ T = prod A B := by
  have h : Holds M ![T,A,B] prod.dfn ↔ ∀ q : M, q ∈ T ↔ Holds M ![q,A,B] prodCond := by
    simp only [Holds, prod.dfn, prodCond, ev_all, ev_iff, ev_mem_op, ev_bexsMem, bval,
      ev_app3]
    rfl
  rw [h]
  simp only [hProdCond, ← mem_prod]
  exact ⟨extensionality,fun h q => h ▸ Iff.rfl⟩

lemma hPair (s a b: M) : Holds M ![s,a,b] doubleton.dfn ↔ s = pair a b := by
  have h : Holds M ![s,a,b] doubleton.dfn ↔ ∀ q : M, q ∈ s ↔ q = a ∨ q = b := by
    simp only [Holds, doubleton.dfn, ev_all, ev_iff, ev_or, ev_eq_op, ev_mem_op, bval]
    rfl
  rw [h]
  simp only [← mem_pair]
  exact ⟨extensionality,fun h q => h ▸ Iff.rfl⟩

lemma hJoin (s A: M) : Holds M ![s,A] sUnion.dfn ↔ s = join A := by
  have h : Holds M ![s,A] sUnion.dfn ↔ ∀ q : M, q ∈ s ↔ ∃ b ∈ A, q ∈ b := by
    simp only [Holds, sUnion.dfn, ev_all, ev_iff, ev_bexsMem, ev_mem_op, bval]
    rfl
  rw [h]
  simp only [← mem_join]
  exact ⟨extensionality,fun h q => h ▸ Iff.rfl⟩

def bound (r: M) : M := join (join r)

lemma bounds_of_en {r a b: M} (h: En r a b) : a ∈ bound r ∧ b ∈ bound r := by
  have h1 : pair a a ∈ join r := (mem_join _ _).mpr ⟨kp a b,h,(mem_pair _ _ _).mpr (Or.inl rfl)⟩
  have h2 : pair a b ∈ join r := (mem_join _ _).mpr ⟨kp a b,h,(mem_pair _ _ _).mpr (Or.inr rfl)⟩
  exact ⟨(mem_join _ _).mpr ⟨pair a a,h1,(mem_pair _ _ _).mpr (Or.inl rfl)⟩,
    (mem_join _ _).mpr ⟨pair a b,h2,(mem_pair _ _ _).mpr (Or.inr rfl)⟩⟩

def fstCond : Sent 2 := “x r. ∃ y, !enF r x y”

def sndCond : Sent 2 := “y r. ∃ x, !enF r x y”

lemma hFstCond (x r: M) : Holds M ![x,r] fstCond ↔ ∃ y : M, En r x y := by
  simp only [fstCond, Holds, ev_exs, ev_app3, holds_en]
  rfl

lemma hSndCond (y r: M) : Holds M ![y,r] sndCond ↔ ∃ x : M, En r x y := by
  simp only [sndCond, Holds, ev_exs, ev_app3, holds_en]
  rfl

lemma fst_exists (r: M) : ∃ A : M, ∀ a : M, a ∈ A ↔ ∃ b : M, En r a b := by
  obtain ⟨A,hA⟩ := sep fstCond ![r] (bound r)
  refine ⟨A,fun a => (hA a).trans ?_⟩
  rw [hFstCond]
  exact ⟨And.right, fun ⟨b,h⟩ => ⟨(bounds_of_en h).1,b,h⟩⟩

lemma snd_exists (r: M) : ∃ A : M, ∀ b : M, b ∈ A ↔ ∃ a : M, En r a b := by
  obtain ⟨A,hA⟩ := sep sndCond ![r] (bound r)
  refine ⟨A,fun b => (hA b).trans ?_⟩
  rw [hSndCond]
  exact ⟨And.right, fun ⟨a,h⟩ => ⟨(bounds_of_en h).2,a,h⟩⟩

def fst (r: M) : M := (fst_exists r).choose
def snd (r: M) : M := (snd_exists r).choose

lemma mem_fst {a r: M} : a ∈ fst r ↔ ∃ b : M, En r a b := (fst_exists r).choose_spec a
lemma mem_snd {b r: M} : b ∈ snd r ↔ ∃ a : M, En r a b := (snd_exists r).choose_spec b

def fstF : Sent 2 := “A r. ∀ x, x ∈ A ↔ !fstCond x r”
def sndF : Sent 2 := “A r. ∀ y, y ∈ A ↔ !sndCond y r”

lemma hFst (A r: M) : Holds M ![A,r] fstF ↔ A = fst r := by
  have h : Holds M ![A,r] fstF ↔ ∀ x : M, x ∈ A ↔ x ∈ fst r := by
    simp only [fstF, Holds, ev_all, ev_iff, ev_mem_op, bval, ev_app2, hFstCond, ← mem_fst]
    rfl
  exact h.trans ⟨extensionality,fun e x => e ▸ Iff.rfl⟩

lemma hSnd (A r: M) : Holds M ![A,r] sndF ↔ A = snd r := by
  have h : Holds M ![A,r] sndF ↔ ∀ x : M, x ∈ A ↔ x ∈ snd r := by
    simp only [sndF, Holds, ev_all, ev_iff, ev_mem_op, bval, ev_app2, hSndCond, ← mem_snd]
    rfl
  exact h.trans ⟨extensionality,fun e x => e ▸ Iff.rfl⟩

private structure TransEmb (M N: Model) where
  f : M → N
  inj : Function.Injective f
  iff_mem : ∀ {a b: M}, f a ∈ f b ↔ a ∈ b
  down : ∀ {a: M} {b: N}, b ∈ f a → ∃ x : M, f x = b

namespace TransEmb

variable {N: Model} (e: TransEmb M N)

lemma by_mem {a: M} {b: N}
    (h: ∀ z : M, e.f z ∈ b ↔ z ∈ a)
    (hb: ∀ z : N, z ∈ b → ∃ w : M, e.f w = z) : e.f a = b := by
  apply extensionality
  intro z
  constructor
  · intro hz
    obtain ⟨w,rfl⟩ := e.down hz
    exact (h w).mpr (e.iff_mem.mp hz)
  · intro hz
    obtain ⟨w,rfl⟩ := hb z hz
    exact e.iff_mem.mpr ((h w).mp hz)

lemma zero_eq : e.f (zero M) = zero N :=
  e.by_mem (by simp) (fun z hz => (not_mem_zero z hz).elim)

lemma pair_eq (a b: M) : e.f (pair a b) = pair (e.f a) (e.f b) := by
  apply e.by_mem
  · intro z
    simp only [mem_pair, e.inj.eq_iff]
  · intro z hz
    rcases (mem_pair _ _ _).mp hz with rfl | rfl
    · exact ⟨a,rfl⟩
    · exact ⟨b,rfl⟩

lemma join_eq (a: M) : e.f (join a) = join (e.f a) := by
  apply e.by_mem
  · intro z
    simp only [mem_join]
    constructor
    · rintro ⟨w,hw,hz⟩
      obtain ⟨t,rfl⟩ := e.down hw
      exact ⟨t,e.iff_mem.mp hw,e.iff_mem.mp hz⟩
    · rintro ⟨w,hw,hz⟩
      exact ⟨e.f w,e.iff_mem.mpr hw,e.iff_mem.mpr hz⟩
  · intro z hz
    obtain ⟨w,hw,hz⟩ := (mem_join _ _).mp hz
    obtain ⟨t,rfl⟩ := e.down hw
    exact e.down (a := t) hz

lemma add_eq (a b: M) : e.f (add a b) = add (e.f a) (e.f b) := by
  simp only [add, upair, e.join_eq, e.pair_eq]

lemma succ_eq (a: M) : e.f (succ a) = succ (e.f a) := e.add_eq a a

lemma kp_eq (a b: M) : e.f (kp a b) = kp (e.f a) (e.f b) := by
  simp only [kp, e.pair_eq]

lemma en_iff {r a b: M} : En (e.f r) (e.f a) (e.f b) ↔ En r a b := by
  unfold En
  rw [← e.kp_eq, e.iff_mem]

lemma en_down {r: M} {a b: N} (h: En (e.f r) a b) :
    (∃ x: M, e.f x = a) ∧ (∃ y: M, e.f y = b) := by
  have hB := bounds_of_en h
  have H (z: N) (hz: z ∈ bound (e.f r)) : ∃ w : M, e.f w = z := by
    apply e.down (a := bound r)
    simpa only [bound, e.join_eq] using hz
  exact ⟨H a hB.1,H b hB.2⟩

lemma prod_eq (a b: M) : e.f (prod a b) = prod (e.f a) (e.f b) := by
  have h (z: N) (hz: z ∈ prod (e.f a) (e.f b)) :
      ∃ x y : M, x ∈ a ∧ y ∈ b ∧ z = e.f (kp x y) := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (mem_prod _ _ _).mp hz
    obtain ⟨u,rfl⟩ := e.down hx
    obtain ⟨v,rfl⟩ := e.down hy
    exact ⟨u,v,e.iff_mem.mp hx,e.iff_mem.mp hy,(e.kp_eq _ _).symm⟩
  apply e.by_mem
  · intro z
    constructor
    · intro hz
      obtain ⟨x,y,hx,hy,he⟩ := h _ hz
      exact (mem_prod _ _ _).mpr ⟨x,hx,y,hy,e.inj he⟩
    · intro hz
      obtain ⟨x,hx,y,hy,rfl⟩ := (mem_prod _ _ _).mp hz
      simpa only [e.kp_eq] using kp_mem_prod.mpr ⟨e.iff_mem.mpr hx,e.iff_mem.mpr hy⟩
  · intro z hz
    obtain ⟨x,y,_,_,he⟩ := h z hz
    exact ⟨kp x y,he.symm⟩

lemma fst_eq (r: M) : e.f (fst r) = fst (e.f r) := by
  apply e.by_mem
  · intro z
    simp only [mem_fst]
    constructor
    · rintro ⟨b,hb⟩
      obtain ⟨y,rfl⟩ := (e.en_down hb).2
      exact ⟨y,e.en_iff.mp hb⟩
    · rintro ⟨b,hb⟩
      exact ⟨e.f b,e.en_iff.mpr hb⟩
  · intro z hz
    obtain ⟨b,hb⟩ := mem_fst.mp hz
    exact (e.en_down hb).1

lemma snd_eq (r: M) : e.f (snd r) = snd (e.f r) := by
  apply e.by_mem
  · intro z
    simp only [mem_snd]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨x,rfl⟩ := (e.en_down ha).1
      exact ⟨x,e.en_iff.mp ha⟩
    · rintro ⟨a,ha⟩
      exact ⟨e.f a,e.en_iff.mpr ha⟩
  · intro z hz
    obtain ⟨a,ha⟩ := mem_snd.mp hz
    exact (e.en_down ha).2

lemma subset_iff {a b: M} : Sub (e.f a) (e.f b) ↔ Sub a b := by
  constructor
  · intro h x hx
    exact e.iff_mem.mp (h _ (e.iff_mem.mpr hx))
  · intro h x hx
    obtain ⟨z,rfl⟩ := e.down hx
    exact e.iff_mem.mpr (h z (e.iff_mem.mp hx))

end TransEmb

def InductiveSet (W: M) : Prop := zero M ∈ W ∧ ∀ x ∈ W, succ x ∈ W

lemma holds_inductive (W: M) : Holds M ![W] IsInductive.dfn ↔ InductiveSet W := by
  simp only [IsInductive.dfn, Holds, ev_all, ev_and, ev_imp, ev_ballMem, ev_mem_op, ev_app1,
    ev_app2, bval, hEmpty, hSucc]
  change (∀ z: M, z = zero M → z ∈ W) ∧ (∀ x ∈ W, ∀ y: M, y = succ x → y ∈ W) ↔ _
  simp [InductiveSet]

def inOmegaF : Sent 1 := “x. ∀ I, !IsInductive.dfn I → x ∈ I”

lemma holds_inOmega (x: M) : Holds M ![x] inOmegaF ↔ ∀ I : M, InductiveSet I → x ∈ I := by
  simp only [inOmegaF, Holds, ev_all, ev_imp, ev_app1, holds_inductive, ev_mem_op, bval]
  rfl

lemma omega_exists (M: Model) : ∃ W : M, ∀ x : M, x ∈ W ↔ ∀ I : M, InductiveSet I → x ∈ I := by
  obtain ⟨I,h0,hs⟩ := zf_inf M.sat
  have hI : InductiveSet I := ⟨h0 _ not_mem_zero,fun x hx => hs x hx _ (mem_add _ _)⟩
  obtain ⟨W,hW⟩ := sep inOmegaF Fin.elim0 I
  refine ⟨W,fun x => (hW x).trans ?_⟩
  rw [show (x :> (Fin.elim0: Fin 0 → M)) = ![x] from funext fun i => by fin_cases i; rfl, holds_inOmega]
  exact ⟨And.right, fun h => ⟨h I hI,h⟩⟩

def omega (M: Model) : M := (omega_exists M).choose

lemma mem_omega (x: M) : x ∈ omega M ↔ ∀ I : M, InductiveSet I → x ∈ I :=
  (omega_exists M).choose_spec x

lemma zero_omega (M: Model) : zero M ∈ omega M := (mem_omega _).mpr fun _ h => h.1

lemma succ_omega {x: M} (h: x ∈ omega M) : succ x ∈ omega M :=
  (mem_omega _).mpr fun I hi => hi.2 _ ((mem_omega _).mp h I hi)

lemma holds_omega (w: M) : Holds M ![w] isω ↔ w = omega M := by
  have h : Holds M ![w] isω ↔ ∀ x : M, x ∈ w ↔ x ∈ omega M := by
    simp only [isω, Holds, ev_all, ev_iff, ev_imp, ev_app1, holds_inductive, ev_mem_op, bval, mem_omega]
    have he (x: M) : (∀ I: M, InductiveSet I → x ∈ I) = ((fun x => ∀ I: M, InductiveSet I → x ∈ I) x) := rfl
    rfl
  exact h.trans ⟨extensionality,fun e x => e ▸ Iff.rfl⟩

lemma nat_ind {n: ℕ} (φ: Sent (n + 1)) (e: Fin n → M)
    (h0: Holds M (zero M :> e) φ)
    (hs: ∀ x ∈ omega M, Holds M (x :> e) φ → Holds M (succ x :> e) φ) :
    ∀ x ∈ omega M, Holds M (x :> e) φ := by
  obtain ⟨C,hC⟩ := sep φ e (omega M)
  have hI : InductiveSet C := by
    refine ⟨(hC _).mpr ⟨zero_omega M,h0⟩, fun x hx => ?_⟩
    obtain ⟨hx,hh⟩ := (hC x).mp hx
    exact (hC _).mpr ⟨succ_omega hx,hs x hx hh⟩
  exact fun x hx => ((hC x).mp ((mem_omega x).mp hx C hI)).2

abbrev Ord (a: M) : Prop := Holds M ![a] exIsOrd.choose

lemma nat_ord {a: M} (h: a ∈ omega M) : Ord a := by
  exact nat_ind exIsOrd.choose ![] (ord_empty not_mem_zero)
    (fun x _ hx => ord_succ hx (mem_add x x)) a h

def predF : Sent 2 := “x w. !isEmpty x ∨ ∃ p ∈ w, !isSucc x p”

lemma holds_pred (x w: M) : Holds M ![x,w] predF ↔
    x = zero M ∨ ∃ p ∈ w, x = succ p := by
  simp only [predF, Holds, ev_or, ev_bexsMem, ev_app1, ev_app2, bval, hEmpty, hSucc]
  rfl

lemma nat_cases {a: M} (h: a ∈ omega M) : a = zero M ∨ ∃ p ∈ omega M, a = succ p :=
  (holds_pred a _).mp (nat_ind predF ![omega M] ((holds_pred _ _).mpr (Or.inl rfl))
    (fun x hx _ => (holds_pred _ _).mpr (Or.inr ⟨x,hx,rfl⟩)) a h)

lemma nat_mem_trans {a b: M} (hb: b ∈ omega M) (ha: a ∈ b) : a ∈ omega M := by
  let φ : Sent 2 := “x w. !isSubsetOf x w”
  have h (x w: M) : Holds M ![x,w] φ ↔ Sub x w := by
    simp only [φ, ev_app2, hSub]
    rfl
  exact (h b _).mp (nat_ind φ ![omega M] ((h _ _).mpr fun y hy => (not_mem_zero y hy).elim)
    (fun x hx ih => (h _ _).mpr fun y hy => by
      rcases (mem_add _ _ _).mp hy with rfl | hy
      · exact hx
      · exact (h x _).mp ih y hy) b hb) a ha

lemma nat_succ_le {i n: M} (hn: Ord n) (hi: i ∈ n) : succ i ∈ succ n := by
  apply (mem_add _ _ _).mpr
  apply ord_subset_le M.sat (ord_succ (ord_mem hn hi) (mem_add i i)) hn
  intro z hz
  rcases (mem_add _ _ _).mp hz with rfl | hz
  · exact hi
  · exact ((exIsOrd.choose_spec _ _ _).mp hn).1 i hi z hz

lemma succ_inj {a b: M} (h: succ a = succ b) : a = b := by
  have ha := (mem_add a a a).mpr (Or.inl rfl)
  have hb := (mem_add b b b).mpr (Or.inl rfl)
  change a ∈ succ a at ha
  change b ∈ succ b at hb
  rw [h] at ha
  rw [← h] at hb
  rcases (mem_add b b a).mp ha with he | ha
  · exact he
  rcases (mem_add a a b).mp hb with he | hb
  · exact he.symm
  exact (no_two_cycle M.sat ha hb).elim

lemma omega_abs {N: Model} (e: TransEmb M N) : e.f (omega M) = omega N := by
  have hI : InductiveSet (e.f (omega M)) := by
    refine ⟨e.zero_eq ▸ e.iff_mem.mpr (zero_omega M),fun x hx => ?_⟩
    obtain ⟨z,rfl⟩ := e.down hx
    rw [← e.succ_eq]
    exact e.iff_mem.mpr (succ_omega (e.iff_mem.mp hx))
  apply extensionality
  intro n
  refine ⟨?_,fun hn => (mem_omega n).mp hn _ hI⟩
  by_contra! h
  let φ : Sent 2 := “x w. x ∉ w”
  have hφ (x w: N) : Holds N ![x,w] φ ↔ x ∉ w := by
    simp only [φ, Holds, ev_neg, ev_mem_op, bval]
    rfl
  obtain ⟨B,hB⟩ := sep φ ![omega N] (e.f (omega M))
  have hB' (n: N) : n ∈ B ↔ n ∈ e.f (omega M) ∧ n ∉ omega N := by
    rw [hB, hφ]
  obtain ⟨u,hu,hmin⟩ := zf_found N.sat B ⟨n,(hB' n).mpr h⟩
  obtain ⟨u',rfl⟩ := e.down ((hB' u).mp hu).1
  have hu' := e.iff_mem.mp ((hB' _).mp hu).1
  rcases nat_cases hu' with rfl | ⟨k,hk,rfl⟩
  · exact ((hB' _).mp hu).2 (e.zero_eq ▸ zero_omega N)
  · have hk' : e.f k ∈ e.f (succ k) := e.iff_mem.mpr ((mem_add k k k).mpr (Or.inl rfl))
    have hgood : e.f k ∈ omega N := by
      by_contra hn
      exact hmin _ ((hB' _).mpr ⟨e.iff_mem.mpr hk,hn⟩) hk'
    exact ((hB' _).mp hu).2 ((e.succ_eq k).symm ▸ succ_omega hgood)

def app {n k: ℕ} (φ: Sent n) (v: Fin n → Fin k) :
    Sent k := φ ⇜ (fun i => #(v i))

lemma hApp {n k: ℕ} (e: Fin k → M) (φ: Sent n) (v: Fin n → Fin k) :
    Holds M e (app φ v) ↔ Holds M (e ∘ v) φ := by
  unfold Holds app
  rw [ev_subst]
  exact ev_congr _ _ (funext fun i => bval _ _ _) rfl

lemma rep_on {n: ℕ} (φ: Sent (n + 2)) (e: Fin n → M)
    (A: M) (h: ∀ x ∈ A, ∃! y : M, Holds M (x :> y :> e) φ) :
    ∃ B : M, ∀ y : M, y ∈ B ↔ ∃ x ∈ A, Holds M (x :> y :> e) φ := by
  let v : Fin (n + 2) → Fin (n + 3) := Fin.cases 0 (Fin.cases 1 fun i => i.succ.succ.succ)
  let t : Sent (n + 3) := op memOp ![#0,#2]
  let ψ := (t ⋏ app φ v) ⋎ (∼t ⋏ (isEmpty ⇜ ![#1]))
  have he (x y: M) : (x :> y :> A :> e) ∘ v = (x :> y :> e) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;> rfl
  have hψ (x y: M) : Holds M (x :> y :> A :> e) ψ ↔
      (x ∈ A ∧ Holds M (x :> y :> e) φ) ∨ (x ∉ A ∧ y = zero M) := by
    simp only [ψ, t, Holds, ev_or, ev_and, ev_neg, hApp, ev_app1, hEmpty, ev_mem_op, bval, he]
    rfl
  have hf (x: M) : ∃! y : M, Holds M (x :> y :> A :> e) ψ := by
    by_cases hx : x ∈ A
    · exact (existsUnique_congr fun y => by simp [hψ,hx]).mpr (h x hx)
    · exact ⟨zero M,(hψ _ _).mpr (Or.inr ⟨hx,rfl⟩), fun y hy => by simpa [hψ,hx] using hy⟩
  obtain ⟨B,hB⟩ := rep ψ (A :> e) hf A
  exact ⟨B,fun y => (hB y).trans (exists_congr fun x => by by_cases hx: x ∈ A <;> simp [hψ,hx])⟩

def Functional (M: Model) (F: Sent 2) : Prop :=
  ∀ x : M, ∃! y : M, Holds M ![x,y] F

def Trace (F: Sent 2) (f n s: M) : Prop :=
  En f (zero M) s ∧
  (∀ q ∈ f, ∃ i ∈ succ n, ∃ v: M, q = kp i v) ∧
  (∀ i ∈ succ n, ∃! v: M, En f i v) ∧
  ∀ i ∈ n, ∀ u v : M, En f i u → En f (succ i) v → Holds M ![u,v] F

def traceF (F: Sent 2) : Sent 3 :=
  “f n s. (∃ z, !isEmpty z ∧ !enF f z s) ∧
    (∀ q ∈ f, ∃ i, (i = n ∨ i ∈ n) ∧ ∃ v, !kpF q i v) ∧
    (∀ i, (i = n ∨ i ∈ n) → ∃! v, !enF f i v) ∧
    ∀ i ∈ n, ∀ j u v, !isSucc j i → !enF f i u → !enF f j v → !F u v”

lemma holds_trace (F: Sent 2) (f n s: M) :
    Holds M ![f,n,s] (traceF F) ↔ Trace F f n s := by
  simp only [traceF, Holds, ev_and, ev_exs, ev_all, ev_ballMem, ev_existsUnique, ev_imp,
    ev_app1, ev_app2, ev_app3, ev_or, ev_eq_op, ev_mem_op, bval, hEmpty, hSucc, holds_en,
    holds_kpair, Trace, succ, mem_add]
  change ((∃ z: M, z = zero M ∧ En f z s) ∧
      (∀ q ∈ f, ∃ i: M, (i = n ∨ i ∈ n) ∧ ∃ v : M, q = kp i v) ∧
      (∀ i: M, i = n ∨ i ∈ n → ∃! v : M, En f i v) ∧
      ∀ i ∈ n, ∀ j u v : M, j = add i i → En f i u → En f j v → Holds M ![u,v] F) ↔ _
  refine and_congr ?_ (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  · simp
  · exact forall_congr' fun i => imp_congr Iff.rfl ⟨fun h u v => h _ u v rfl,
      fun h j u v hj => hj.symm ▸ h u v⟩

lemma trace_domain {F: Sent 2} {f n s i u: M}
    (h: Trace F f n s) (hi: En f i u) : i ∈ succ n := by
  obtain ⟨j,hj,v,he⟩ := h.2.1 (kp i u) hi
  exact (kp_inj he).1.symm ▸ hj

lemma trace_val_unique {F: Sent 2} {f n s i u v: M}
    (h: Trace F f n s) (hu: En f i u) (hv: En f i v) : u = v := by
  obtain ⟨w,_,hw⟩ := h.2.2.1 i (trace_domain h hu)
  exact (hw u hu).trans (hw v hv).symm

lemma en_add {q f i v: M} : En (add q f) i v ↔ kp i v = q ∨ En f i v := mem_add _ _ _

lemma trace_exists (F: Sent 2) (hF: Functional M F) (s n: M)
    (hn: n ∈ omega M) : ∃ f : M, Trace F f n s := by
  let φ : Sent 2 := “n s. ∃ f, !(traceF F) f n s”
  have hφ (n: M) : Holds M ![n,s] φ ↔ ∃ f : M, Trace F f n s := by
    simp only [φ, Holds, ev_exs, ev_app3, holds_trace]
    rfl
  apply (hφ n).mp
  refine nat_ind φ ![s] ?_ ?_ n hn
  · apply (hφ _).mpr
    refine ⟨pair (kp (zero M) s) (kp (zero M) s),(mem_pair _ _ _).mpr (Or.inl rfl),?_,?_,?_⟩
    · intro q hq
      have he := ((mem_pair _ _ _).mp hq).elim id id
      exact ⟨zero M,(mem_add _ _ _).mpr (Or.inl rfl),s,he⟩
    · intro i hi
      have e : i = zero M := ((mem_add _ _ _).mp hi).resolve_right (not_mem_zero i)
      subst i
      refine ⟨s,(mem_pair _ _ _).mpr (Or.inl rfl),fun t ht => ?_⟩
      exact (kp_inj (((mem_pair _ _ _).mp ht).elim id id)).2
    · exact fun i hi => (not_mem_zero i hi).elim
  · intro j hj ih
    obtain ⟨f,hf⟩ := (hφ j).mp ih
    obtain ⟨u,hu,_⟩ := hf.2.2.1 j ((mem_add _ _ _).mpr (Or.inl rfl))
    obtain ⟨v,hv,_⟩ := hF u
    have nof : ∀ v : M, ¬ En f (succ j) v := by
      intro w hw
      exact no_self_mem M.sat _ (trace_domain hf hw)
    refine (hφ _).mpr ⟨add (kp (succ j) v) f,en_add.mpr (Or.inr hf.1),?_,?_,?_⟩
    · intro q hq
      rcases (mem_add _ _ _).mp hq with rfl | hq
      · exact ⟨succ j,(mem_add _ _ _).mpr (Or.inl rfl),v,rfl⟩
      · obtain ⟨i,hi,w,he⟩ := hf.2.1 q hq
        exact ⟨i,(mem_add _ _ _).mpr (Or.inr hi),w,he⟩
    · intro i hi
      rcases (mem_add _ _ _).mp hi with rfl | hi
      · refine ⟨v,en_add.mpr (Or.inl rfl),fun w hw => ?_⟩
        exact (kp_inj ((en_add.mp hw).resolve_right (nof w))).2
      · obtain ⟨w,hw,huniq⟩ := hf.2.2.1 i hi
        refine ⟨w,en_add.mpr (Or.inr hw),fun t ht => huniq t ((en_add.mp ht).resolve_left ?_)⟩
        exact fun h => no_self_mem M.sat _ ((kp_inj h).1 ▸ hi)
    · intro i hi a b ha hb
      have ha' : En f i a := (en_add.mp ha).resolve_left fun h => no_self_mem M.sat _ ((kp_inj h).1 ▸ hi)
      rcases (mem_add _ _ _).mp hi with rfl | hi
      · have hb' := (kp_inj ((en_add.mp hb).resolve_right (nof b))).2
        rwa [trace_val_unique hf ha' hu,hb']
      · have hb' : En f (succ i) b := (en_add.mp hb).resolve_left fun h =>
          no_self_mem M.sat j (succ_inj (kp_inj h).1 ▸ hi)
        exact hf.2.2.2 i hi a b ha' hb'

def disagreeF : Sent 3 :=
  “i f g. ∃ u v, !enF f i u ∧ !enF g i v ∧ u ≠ v”

lemma holds_disagree (i f g: M) : Holds M ![i,f,g] disagreeF ↔
    ∃ u v : M, En f i u ∧ En g i v ∧ u ≠ v := by
  simp only [Holds, disagreeF, ev_exs, ev_and, ev_neg, ev_eq_op, bval, ev_app3, holds_en]
  rfl

lemma trace_agree {F: Sent 2} (hF: Functional M F)
    {f g s n k i u v: M} (hn: n ∈ omega M) (hk: k ∈ omega M)
    (hf: Trace F f n s) (hg: Trace F g k s) (hu: En f i u) (hv: En g i v) : u = v := by
  have hi := trace_domain hf hu
  have hi' := trace_domain hg hv
  have hiω := nat_mem_trans (succ_omega hn) hi
  by_contra hne
  obtain ⟨B,hB⟩ := sep disagreeF ![f,g] (succ i)
  have hB' (j: M) : j ∈ B ↔ j ∈ succ i ∧ ∃ a b : M, En f j a ∧ En g j b ∧ a ≠ b := by
    rw [hB, holds_disagree]
  obtain ⟨j,hj,hmin⟩ := zf_found M.sat B
    ⟨i,(hB' i).mpr ⟨(mem_add _ _ _).mpr (Or.inl rfl),u,v,hu,hv,hne⟩⟩
  obtain ⟨hji,a,b,ha,hb,hab⟩ := (hB' j).mp hj
  rcases nat_cases (nat_mem_trans (succ_omega hiω) hji) with e | ⟨p,hp,e⟩
  · subst j
    exact hab ((trace_val_unique hf ha hf.1).trans (trace_val_unique hg hb hg.1).symm)
  · subst j
    have hpp : p ∈ succ p := (mem_add _ _ _).mpr (Or.inl rfl)
    have hp_i : p ∈ succ i := ((exIsOrd.choose_spec _ _ _).mp (nat_ord (succ_omega hiω))).1 _ hji _ hpp
    have down {m: M} (hm: m ∈ omega M) (h: succ p ∈ succ m) : p ∈ m := by
      rcases (mem_add _ _ _).mp h with e | h
      · exact e ▸ hpp
      · exact ((exIsOrd.choose_spec _ _ _).mp (nat_ord hm)).1 _ h _ hpp
    have hpn := down hn (trace_domain hf ha)
    have hpk := down hk (trace_domain hg hb)
    obtain ⟨x,hx,_⟩ := hf.2.2.1 p ((mem_add _ _ _).mpr (Or.inr hpn))
    obtain ⟨y,hy,_⟩ := hg.2.2.1 p ((mem_add _ _ _).mpr (Or.inr hpk))
    have e : x = y := by
      by_contra hh
      exact hmin p ((hB' p).mpr ⟨hp_i,x,y,hx,hy,hh⟩) hpp
    subst y
    obtain ⟨z,_,hz⟩ := hF x
    exact hab ((hz a (hf.2.2.2 p hpn x a hx ha)).trans (hz b (hg.2.2.2 p hpk x b hy hb)).symm)

def valueF (F: Sent 2) : Sent 3 :=
  “n v s. ∃ f, !(traceF F) f n s ∧ !enF f n v”

lemma holds_value (F: Sent 2) (n v s: M) :
    Holds M ![n,v,s] (valueF F) ↔ ∃ f : M, Trace F f n s ∧ En f n v := by
  simp only [valueF, Holds, ev_exs, ev_and, ev_app3, holds_trace, holds_en]
  rfl

lemma value_exists (F: Sent 2) (hF: Functional M F) (s n: M)
    (hn: n ∈ omega M) : ∃! v : M, Holds M ![n,v,s] (valueF F) := by
  obtain ⟨f,hf⟩ := trace_exists F hF s n hn
  obtain ⟨v,hv,_⟩ := hf.2.2.1 n ((mem_add _ _ _).mpr (Or.inl rfl))
  refine ⟨v,(holds_value _ _ _ _).mpr ⟨f,hf,hv⟩,fun w hw => ?_⟩
  obtain ⟨g,hg,hw⟩ := (holds_value _ _ _ _).mp hw
  exact trace_agree hF hn hn hg hf hw hv

def stage (F: Sent 2) (hF: Functional M F) (s n: M)
    (hn: n ∈ omega M) : M := (value_exists F hF s n hn).choose

lemma stage_spec (F: Sent 2) (hF: Functional M F) (s n: M)
    (hn: n ∈ omega M) (v: M) : Holds M ![n,v,s] (valueF F) ↔ v = stage F hF s n hn := by
  obtain ⟨hh,hu⟩ := (value_exists F hF s n hn).choose_spec
  exact ⟨hu v,fun h => h.symm ▸ hh⟩

lemma stage_in_trace {F: Sent 2} (hF: Functional M F)
    {f s n i: M} (hn: n ∈ omega M) (ht: Trace F f n s) (hi: i ∈ succ n) :
    En f i (stage F hF s i (nat_mem_trans (succ_omega hn) hi)) := by
  have hiω := nat_mem_trans (succ_omega hn) hi
  obtain ⟨g,hg,hv⟩ := (holds_value _ _ _ _).mp ((stage_spec F hF s i hiω _).mpr rfl)
  obtain ⟨v,hv',_⟩ := ht.2.2.1 i hi
  rwa [← trace_agree hF hn hiω ht hg hv' hv]

lemma stage_zero {F: Sent 2} (hF: Functional M F) (s: M) :
    stage F hF s (zero M) (zero_omega M) = s := by
  obtain ⟨f,hf,hv⟩ := (holds_value _ _ _ _).mp ((stage_spec F hF s _ (zero_omega M) _).mpr rfl)
  exact trace_val_unique hf hv hf.1

lemma stage_succ {F: Sent 2} (hF: Functional M F) (s n: M)
    (hn: n ∈ omega M) : Holds M ![stage F hF s n hn,stage F hF s (succ n) (succ_omega hn)] F := by
  obtain ⟨f,hf,hv⟩ := (holds_value _ _ _ _).mp ((stage_spec F hF s _ (succ_omega hn) _).mpr rfl)
  have h := (mem_add n n n).mpr (Or.inl rfl)
  exact hf.2.2.2 n h _ _ (stage_in_trace hF (succ_omega hn) hf ((mem_add _ _ _).mpr (Or.inr h))) hv

lemma trace_map {N: Model} (e: TransEmb M N) {F: Sent 2}
    (hF: ∀ x y, Holds M ![x,y] F → Holds N ![e.f x,e.f y] F)
    {f n s: M} (h: Trace F f n s) : Trace F (e.f f) (e.f n) (e.f s) := by
  refine ⟨e.zero_eq ▸ e.en_iff.mpr h.1,?_,?_,?_⟩
  · intro q hq
    obtain ⟨q',rfl⟩ := e.down hq
    obtain ⟨i,hi,v,he⟩ := h.2.1 q' (e.iff_mem.mp hq)
    exact ⟨e.f i,e.succ_eq n ▸ e.iff_mem.mpr hi,e.f v,e.kp_eq _ _ ▸ congrArg e.f he⟩
  · intro i hi
    rw [← e.succ_eq] at hi
    obtain ⟨i',rfl⟩ := e.down hi
    obtain ⟨v,hv,hu⟩ := h.2.2.1 i' (e.iff_mem.mp hi)
    refine ⟨e.f v,e.en_iff.mpr hv,fun w hw => ?_⟩
    obtain ⟨w',rfl⟩ := (e.en_down hw).2
    exact congrArg e.f (hu w' (e.en_iff.mp hw))
  · intro i hi u v hu hv
    obtain ⟨i',rfl⟩ := e.down hi
    obtain ⟨u',rfl⟩ := (e.en_down hu).2
    obtain ⟨v',rfl⟩ := (e.en_down hv).2
    rw [← e.succ_eq] at hv
    exact hF _ _ (h.2.2.2 i' (e.iff_mem.mp hi) u' v' (e.en_iff.mp hu) (e.en_iff.mp hv))

lemma stage_map {N: Model} (e: TransEmb M N) {F: Sent 2}
    (hM: Functional M F) (hN: Functional N F)
    (hF: ∀ x y, Holds M ![x,y] F → Holds N ![e.f x,e.f y] F) (s n: M) (hn: n ∈ omega M) :
    e.f (stage F hM s n hn) = stage F hN (e.f s) (e.f n) (omega_abs e ▸ e.iff_mem.mpr hn) := by
  obtain ⟨f,hf,hv⟩ := (holds_value _ _ _ _).mp ((stage_spec F hM s n hn _).mpr rfl)
  exact (stage_spec F hN _ _ _ _).mp ((holds_value _ _ _ _).mpr ⟨e.f f,trace_map e hF hf,e.en_iff.mpr hv⟩)

def setF {n: ℕ} (φ: Sent (n + 1)) : Sent (n + 1) :=
  ∀¹ ((op memOp ![#0,#1]) 🡘
    app φ (Fin.cases 0 fun j => j.succ.succ))

lemma hSetF {n: ℕ} (φ: Sent (n + 1)) (e: Fin n → M) (Y: M) :
    Holds M (Y :> e) (setF φ) ↔ ∀ x : M, x ∈ Y ↔ Holds M (x :> e) φ := by
  simp only [setF, Holds, ev_all, ev_iff, ev_mem_op, bval, hApp]
  refine forall_congr' fun x => iff_congr Iff.rfl ?_
  apply ev_congr
  · funext i
    exact Fin.cases rfl (fun _ => rfl) i
  · rfl

def WO (A R: M) : Prop :=
  (∀ q ∈ R, ∃ a ∈ A, ∃ b ∈ A, q = kp a b) ∧
  (∀ a ∈ A, ∀ b ∈ A, ¬ (En R a b ∧ En R b a)) ∧
  ∀ W : M, Sub W A → (∃ w: M, w ∈ W) → ∃ x ∈ W, ∀ y ∈ W, y ≠ x → En R x y

lemma wo_iff (A R: M) : Holds M ![A,R] exIsWO.choose ↔ WO A R := by
  unfold Holds
  rw [exIsWO.choose_spec]
  simp only [holds_kpair, exists_eq_right, En, WO]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact ⟨fun h q hq => by obtain ⟨a,b,ha,hb,he⟩ := h q hq; exact ⟨a,ha,b,hb,he⟩,
      fun h q hq => by obtain ⟨a,ha,b,hb,he⟩ := h q hq; exact ⟨a,b,ha,hb,he⟩⟩
  · exact ⟨fun h a ha b hb => h a b ha hb,fun h a b ha hb => h a ha b hb⟩

lemma WO.least {A R: M} (h: WO A R) {n: ℕ} (φ: Sent (n + 1))
    (e: Fin n → M) (hne: ∃ a ∈ A, Holds M (a :> e) φ) :
    ∃ a ∈ A, Holds M (a :> e) φ ∧ ∀ b ∈ A, Holds M (b :> e) φ → b ≠ a → En R a b := by
  obtain ⟨B,hB⟩ := sep φ e A
  obtain ⟨x,hx,hmin⟩ := h.2.2 B (fun b hb => ((hB b).mp hb).1)
    (by obtain ⟨a,ha,hφ⟩ := hne; exact ⟨a,(hB a).mpr ⟨ha,hφ⟩⟩)
  exact ⟨x,((hB x).mp hx).1,((hB x).mp hx).2,fun b hb hφ hne => hmin b ((hB b).mpr ⟨hb,hφ⟩) hne⟩

def cut {n: ℕ} (φ: Sent (n + 1)) (e: Fin n → M) (A: M) : M :=
  (sep φ e A).choose

lemma mem_cut {n: ℕ} (φ: Sent (n + 1)) (e: Fin n → M) (A x: M) :
    x ∈ cut φ e A ↔ x ∈ A ∧ Holds M (x :> e) φ := (sep φ e A).choose_spec x

lemma cut_map {N: Model} (i: TransEmb M N) {n: ℕ} (φ: Sent (n + 1))
    (e: Fin n → M) (A: M) (h: ∀ x ∈ A, Holds M (x :> e) φ ↔ Holds N (i.f x :> (i.f ∘ e)) φ) :
    i.f (cut φ e A) = cut φ (i.f ∘ e) (i.f A) := by
  apply i.by_mem
  · intro x
    rw [mem_cut, mem_cut, i.iff_mem]
    exact and_congr_right fun hx => (h x hx).symm
  · intro x hx
    exact i.down ((mem_cut _ _ _ _).mp hx).1

def relCond {n: ℕ} (φ: Sent (n + 2)) : Sent (n + 1) :=
  ∃¹ ∃¹ ((kpF ⇜ ![#2,#1,#0]) ⋏ app φ (Fin.cases 1 (Fin.cases 0 fun j => j.succ.succ.succ)))

lemma hRelCond {n: ℕ} (φ: Sent (n + 2)) (e: Fin n → M) (q: M) :
    Holds M (q :> e) (relCond φ) ↔ ∃ a b : M, q = kp a b ∧ Holds M (a :> b :> e) φ := by
  simp only [relCond, Holds, ev_exs, ev_and, ev_app3, holds_kpair, hApp]
  refine exists_congr fun a => exists_congr fun b => and_congr Iff.rfl ?_
  apply ev_congr
  · funext i
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
  · rfl

def rel {n: ℕ} (φ: Sent (n + 2)) (e: Fin n → M) (A: M) : M :=
  cut (relCond φ) e (prod A A)

lemma mem_rel {n: ℕ} (φ: Sent (n + 2)) (e: Fin n → M) (A q: M) :
    q ∈ rel φ e A ↔ ∃ a ∈ A, ∃ b ∈ A, q = kp a b ∧ Holds M (a :> b :> e) φ := by
  rw [rel, mem_cut, hRelCond, mem_prod]
  constructor
  · rintro ⟨⟨a,ha,b,hb,rfl⟩,x,y,h,hφ⟩
    obtain ⟨rfl,rfl⟩ := kp_inj h
    exact ⟨a,ha,b,hb,rfl,hφ⟩
  · rintro ⟨a,ha,b,hb,rfl,h⟩
    exact ⟨⟨a,ha,b,hb,rfl⟩,a,b,rfl,h⟩

lemma en_rel {n: ℕ} (φ: Sent (n + 2)) (e: Fin n → M) (A a b: M) :
    En (rel φ e A) a b ↔ a ∈ A ∧ b ∈ A ∧ Holds M (a :> b :> e) φ := by
  unfold En
  rw [mem_rel]
  constructor
  · rintro ⟨x,hx,y,hy,h,hφ⟩
    obtain ⟨rfl,rfl⟩ := kp_inj h
    exact ⟨hx,hy,hφ⟩
  · exact fun ⟨ha,hb,hφ⟩ => ⟨a,ha,b,hb,rfl,hφ⟩

def relF {n: ℕ} (φ: Sent (n + 2)) : Sent (n + 2) :=
  setF (bexsMem #1 (bexsMem #2 ((kpF ⇜ ![#2,#1,#0]) ⋏
      app φ (Fin.cases 1 (Fin.cases 0 fun j => j.succ.succ.succ.succ)))))

lemma hRelF {n: ℕ} (φ: Sent (n + 2)) (e: Fin n → M) (A T: M) :
    Holds M (T :> A :> e) (relF φ) ↔ T = rel φ e A := by
  unfold relF
  rw [hSetF]
  have he (q: M) : Holds M (q :> A :> e)
      (bexsMem #1 (bexsMem #2 ((kpF ⇜ ![#2,#1,#0]) ⋏
        app φ (Fin.cases 1 (Fin.cases 0 fun j => j.succ.succ.succ.succ))))) ↔ q ∈ rel φ e A := by
    rw [mem_rel]
    simp only [Holds, ev_bexsMem, ev_and, ev_app3, holds_kpair, bval, hApp]
    refine exists_congr fun a => and_congr Iff.rfl (exists_congr fun b => and_congr Iff.rfl (and_congr Iff.rfl ?_))
    apply ev_congr
    · funext i
      refine Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i
    · rfl
  simp only [he]
  exact ⟨extensionality,fun h x => h ▸ Iff.rfl⟩

lemma rel_map {N: Model} (i: TransEmb M N) {n: ℕ} (φ: Sent (n + 2))
    (e: Fin n → M) (A: M) (h: ∀ x ∈ A, ∀ y ∈ A,
      Holds M (x :> y :> e) φ ↔ Holds N (i.f x :> i.f y :> (i.f ∘ e)) φ) :
    i.f (rel φ e A) = rel φ (i.f ∘ e) (i.f A) := by
  have back (q: N) (hq: q ∈ rel φ (i.f ∘ e) (i.f A)) :
      ∃ a ∈ A, ∃ b ∈ A, q = i.f (kp a b) ∧ Holds M (a :> b :> e) φ := by
    obtain ⟨a,ha,b,hb,rfl,ht⟩ := (mem_rel _ _ _ _).mp hq
    obtain ⟨x,rfl⟩ := i.down ha
    obtain ⟨y,rfl⟩ := i.down hb
    have hx := i.iff_mem.mp ha
    have hy := i.iff_mem.mp hb
    exact ⟨x,hx,y,hy,(i.kp_eq _ _).symm,(h x hx y hy).mpr ht⟩
  apply i.by_mem
  · intro z
    constructor
    · intro hz
      obtain ⟨a,ha,b,hb,he,hφ⟩ := back _ hz
      exact (mem_rel _ _ _ _).mpr ⟨a,ha,b,hb,i.inj he,hφ⟩
    · intro hz
      obtain ⟨a,ha,b,hb,rfl,hφ⟩ := (mem_rel _ _ _ _).mp hz
      exact (mem_rel _ _ _ _).mpr ⟨i.f a,i.iff_mem.mpr ha,i.f b,i.iff_mem.mpr hb,i.kp_eq _ _,(h a ha b hb).mp hφ⟩
  · intro z hz
    obtain ⟨a,_,b,_,h,_⟩ := back _ hz
    exact ⟨kp a b,h.symm⟩

def lexCond : Sent 4 :=
  “x y R S. ∃ a b c d, !kpF x a b ∧ !kpF y c d ∧ (!enF R a c ∨ (a = c ∧ !enF S b d))”

lemma hLexCond (x y R S: M) : Holds M ![x,y,R,S] lexCond ↔
    ∃ a b c d : M, x = kp a b ∧ y = kp c d ∧ (En R a c ∨ (a = c ∧ En S b d)) := by
  simp only [lexCond, Holds, ev_exs, ev_and, ev_or, ev_eq_op, bval, ev_app3, holds_kpair, holds_en]
  rfl

lemma lex_eval {R S a b c d: M} : Holds M ![kp a b,kp c d,R,S] lexCond ↔
    En R a c ∨ a = c ∧ En S b d := by
  rw [hLexCond]
  refine ⟨?_,fun h => ⟨a,b,c,d,rfl,rfl,h⟩⟩
  rintro ⟨x,y,u,v,h1,h2,h⟩
  obtain ⟨rfl,rfl⟩ := kp_inj h1
  obtain ⟨rfl,rfl⟩ := kp_inj h2
  exact h

def lexOrder (A R B S: M) : M := rel lexCond ![R,S] (prod A B)

def lexF : Sent 5 :=
  “o A R B S. ∃ D, !prod.dfn D A B ∧ !(relF lexCond) o D R S”

lemma hLex (o A R B S: M) : Holds M ![o,A,R,B,S] lexF ↔ o = lexOrder A R B S := by
  simp only [lexF, Holds, ev_exs, ev_and, ev_app3, hProd]
  simp only [ev_app4 (M := M), hRelF lexCond]
  change (∃ D: M, D = prod A B ∧ o = rel lexCond ![R,S] D) ↔ _
  simp [lexOrder]

lemma en_lex {A R B S a b c d: M} (ha: a ∈ A) (hb: b ∈ B) (hc: c ∈ A) (hd: d ∈ B) :
    En (lexOrder A R B S) (kp a b) (kp c d) ↔ En R a c ∨ a = c ∧ En S b d := by
  rw [lexOrder, en_rel, lex_eval]
  exact ⟨fun h => h.2.2, fun h => ⟨kp_mem_prod.mpr ⟨ha,hb⟩,kp_mem_prod.mpr ⟨hc,hd⟩,h⟩⟩

def fiberCond : Sent 3 := “b W a. !enF W a b”

lemma hFiberCond (b W a: M) : Holds M ![b,W,a] fiberCond ↔ En W a b := by
  simp only [fiberCond, ev_app3, holds_en]
  rfl

lemma wo_lex {A R B S: M} (hR: WO A R) (hS: WO B S) : WO (prod A B) (lexOrder A R B S) := by
  refine ⟨?_,?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,y,hy,e,_⟩ := (mem_rel _ _ _ _).mp hq
    exact ⟨x,hx,y,hy,e⟩
  · intro x hx y hy h
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_prod _ _ _).mp hx
    obtain ⟨c,hc,d,hd,rfl⟩ := (mem_prod _ _ _).mp hy
    have h1 := (en_lex ha hb hc hd).mp h.1
    have h2 := (en_lex hc hd ha hb).mp h.2
    rcases h1 with h1 | ⟨rfl,h1⟩
    · rcases h2 with h2 | ⟨rfl,_⟩
      · exact hR.2.1 a ha c hc ⟨h1,h2⟩
      · exact hR.2.1 c ha c ha ⟨h1,h1⟩
    · rcases h2 with h2 | ⟨_,h2⟩
      · exact hR.2.1 a ha a ha ⟨h2,h2⟩
      · exact hS.2.1 b hb d hd ⟨h1,h2⟩
  · intro W hW hn
    have hw {a b: M} (h: En W a b) : a ∈ A ∧ b ∈ B := kp_mem_prod.mp (hW _ h)
    have hne : ∃ x : M, x ∈ fst W := by
      obtain ⟨q,hq⟩ := hn
      obtain ⟨a,ha,b,hb,rfl⟩ := (mem_prod _ _ _).mp (hW _ hq)
      exact ⟨a,mem_fst.mpr ⟨b,hq⟩⟩
    obtain ⟨a,ha,hmin⟩ := hR.2.2 _ (fun x hx => (hw (mem_fst.mp hx).choose_spec).1) hne
    obtain ⟨b0,hb0⟩ := mem_fst.mp ha
    obtain ⟨b,hb,hab,hmin'⟩ := hS.least fiberCond ![W,a] ⟨b0,(hw hb0).2,(hFiberCond _ _ _).mpr hb0⟩
    have hab := (hFiberCond _ _ _).mp hab
    refine ⟨kp a b,hab,fun q hq hne => ?_⟩
    obtain ⟨c,hc,d,hd,rfl⟩ := (mem_prod _ _ _).mp (hW _ hq)
    apply (en_lex (hw hab).1 hb hc hd).mpr
    by_cases h : a = c
    · subst c
      exact Or.inr ⟨rfl,hmin' d hd ((hFiberCond _ _ _).mpr hq) (fun e => hne (e ▸ rfl))⟩
    · exact Or.inl (hmin c (mem_fst.mpr ⟨d,hq⟩) (Ne.symm h))

lemma lex_map {N: Model} (e: TransEmb M N) (A R B S: M) :
    e.f (lexOrder A R B S) = lexOrder (e.f A) (e.f R) (e.f B) (e.f S) := by
  unfold lexOrder
  rw [rel_map e, e.prod_eq]
  · congr 1
    funext j
    fin_cases j <;> rfl
  intro x hx y hy
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_prod _ _ _).mp hx
  obtain ⟨c,hc,d,hd,rfl⟩ := (mem_prod _ _ _).mp hy
  rw [show e.f ∘ ![R,S] = ![e.f R,e.f S] from funext (fun j => by fin_cases j <;> rfl)]
  change Holds M ![kp a b,kp c d,R,S] lexCond ↔ Holds N ![e.f (kp a b),e.f (kp c d),e.f R,e.f S] lexCond
  rw [e.kp_eq,e.kp_eq,lex_eval,lex_eval,e.en_iff,e.en_iff,e.inj.eq_iff]

def minPreF : Sent 4 :=
  “x y G R. !enF G x y ∧ ∀ z, !enF G z y → (z = x ∨ !enF R x z)”

def MinPre (G R x y: M) : Prop := En G x y ∧ ∀ z : M, En G z y → z = x ∨ En R x z

lemma hMinPre (x y G R: M) : Holds M ![x,y,G,R] minPreF ↔ MinPre G R x y := by
  simp only [minPreF, Holds, ev_and, ev_all, ev_imp, ev_or, ev_eq_op, bval, ev_app3, holds_en]
  rfl

def imLtF : Sent 4 :=
  “a b G R. ∃ x z, !minPreF x a G R ∧ !minPreF z b G R ∧ !enF R x z”

lemma hImLt (a b G R: M) : Holds M ![a,b,G,R] imLtF ↔
    ∃ x z : M, MinPre G R x a ∧ MinPre G R z b ∧ En R x z := by
  simp only [imLtF, Holds, ev_exs, ev_and, ev_app4 (M := M), ev_app3, hMinPre, holds_en]
  rfl

def imageOrder (G R: M) : M := rel imLtF ![G,R] (snd G)

def imageOrderF : Sent 3 :=
  “O G R. ∃ B, !sndF B G ∧ !(relF imLtF) O B G R”

lemma hImageOrder (O G R: M) : Holds M ![O,G,R] imageOrderF ↔ O = imageOrder G R := by
  simp only [imageOrderF, Holds, ev_exs, ev_and, ev_app2, hSnd, ev_app4 (M := M), hRelF imLtF]
  change (∃ B: M, B = snd G ∧ O = rel imLtF ![G,R] B) ↔ _
  simp [imageOrder]

lemma wo_image {A R G: M} (hR: WO A R)
    (hdom: ∀ a b : M, En G a b → a ∈ A)
    (hfunc: ∀ a b c : M, En G a b → En G a c → b = c) : WO (snd G) (imageOrder G R) := by
  have hn {a x z: M} (hx: MinPre G R x a) (hz: MinPre G R z a) : x = z := by
    by_contra h
    exact hR.2.1 x (hdom x _ hx.1) z (hdom z _ hz.1)
      ⟨(hx.2 z hz.1).resolve_left (Ne.symm h),(hz.2 x hx.1).resolve_left h⟩
  refine ⟨?_,?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,y,hy,e,_⟩ := (mem_rel _ _ _ _).mp hq
    exact ⟨x,hx,y,hy,e⟩
  · intro a ha b hb ⟨h₁,h₂⟩
    obtain ⟨x,z,hx,hz,hxz⟩ := (hImLt _ _ _ _).mp ((en_rel _ _ _ _ _).mp h₁).2.2
    obtain ⟨z',x',hz',hx',hzx⟩ := (hImLt _ _ _ _).mp ((en_rel _ _ _ _ _).mp h₂).2.2
    rw [← hn hx hx', ← hn hz hz'] at hzx
    exact hR.2.1 x (hdom x _ hx.1) z (hdom z _ hz.1) ⟨hxz,hzx⟩
  · intro W hW hw
    let φ : Sent 3 := “x G W. ∃ y ∈ W, !enF G x y”
    have hφ (x: M) : Holds M ![x,G,W] φ ↔ ∃ y ∈ W, En G x y := by
      simp only [φ, Holds, ev_bexsMem, bval, ev_app3, holds_en]
      rfl
    obtain ⟨b,hb⟩ := hw
    obtain ⟨x,hx⟩ := mem_snd.mp (hW b hb)
    obtain ⟨a,ha,ha',hmin⟩ := hR.least φ ![G,W] ⟨x,hdom _ _ hx,(hφ _).mpr ⟨b,hb,hx⟩⟩
    obtain ⟨y,hy,hay⟩ := (hφ _).mp ha'
    have hmy : MinPre G R a y := ⟨hay,fun z hz => by
      by_cases h : z = a
      · exact Or.inl h
      · exact Or.inr (hmin z (hdom _ _ hz) ((hφ _).mpr ⟨y,hy,hz⟩) h)⟩
    refine ⟨y,hy,fun z hz hne => ?_⟩
    obtain ⟨p,hp⟩ := mem_snd.mp (hW z hz)
    let ψ : Sent 3 := “x G y. !enF G x y”
    have hψ (x b: M) : Holds M ![x,G,b] ψ ↔ En G x b := by
      simp only [ψ,ev_app3,holds_en]
      rfl
    obtain ⟨q,hq,hq',hl⟩ := hR.least ψ ![G,z] ⟨p,hdom _ _ hp,(hψ _ _).mpr hp⟩
    have hqz := (hψ _ _).mp hq'
    have hmz : MinPre G R q z := ⟨hqz,fun t ht => by
      by_cases h : t = q
      · exact Or.inl h
      · exact Or.inr (hl t (hdom _ _ ht) ((hψ _ _).mpr ht) h)⟩
    refine (en_rel _ _ _ _ _).mpr ⟨hW _ hy,hW _ hz,(hImLt _ _ _ _).mpr ⟨a,q,hmy,hmz,?_⟩⟩
    exact hmin q hq ((hφ _).mpr ⟨z,hz,hqz⟩) (fun h => hne (hfunc _ _ _ (h ▸ hqz) hay))

lemma minPre_map {N: Model} (e: TransEmb M N) {G R a b: M} :
    MinPre (e.f G) (e.f R) (e.f a) (e.f b) ↔ MinPre G R a b := by
  unfold MinPre
  rw [e.en_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h z hz
    simpa only [e.en_iff,e.inj.eq_iff] using h (e.f z) (e.en_iff.mpr hz)
  · intro h z hz
    obtain ⟨t,rfl⟩ := (e.en_down hz).1
    simpa only [e.en_iff,e.inj.eq_iff] using h t (e.en_iff.mp hz)

lemma imageOrder_map {N: Model} (e: TransEmb M N) (G R: M) :
    e.f (imageOrder G R) = imageOrder (e.f G) (e.f R) := by
  unfold imageOrder
  rw [rel_map e, e.snd_eq]
  · congr 1
    funext j
    fin_cases j <;> rfl
  intro a ha b hb
  rw [show e.f ∘ ![G,R] = ![e.f G,e.f R] from funext (fun j => by fin_cases j <;> rfl)]
  change Holds M ![a,b,G,R] imLtF ↔ Holds N ![e.f a,e.f b,e.f G,e.f R] imLtF
  rw [hImLt,hImLt]
  constructor
  · rintro ⟨x,z,hx,hz,hxz⟩
    exact ⟨e.f x,e.f z,(minPre_map e).mpr hx,(minPre_map e).mpr hz,e.en_iff.mpr hxz⟩
  · rintro ⟨x,z,hx,hz,hxz⟩
    obtain ⟨u,rfl⟩ := (e.en_down hx.1).1
    obtain ⟨v,rfl⟩ := (e.en_down hz.1).1
    exact ⟨u,v,(minPre_map e).mp hx,(minPre_map e).mp hz,e.en_iff.mp hxz⟩

lemma hUnion (o A B: M) : Holds M ![o,A,B] union.dfn ↔ o = upair A B := by
  simp only [union.dfn, Holds, ev_all, ev_imp, ev_app3, ev_app2, hPair, hJoin]
  change (∀ z: M, z = pair A B → o = join z) ↔ _
  simp [upair]

def extCond : Sent 5 :=
  “a b A R S. (a ∈ A ∧ b ∈ A ∧ !enF R a b) ∨ (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∉ A ∧ !enF S a b)”

lemma hExtCond (a b A R S: M) : Holds M ![a,b,A,R,S] extCond ↔
    (a ∈ A ∧ b ∈ A ∧ En R a b) ∨ (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∉ A ∧ En S a b) := by
  simp only [extCond, Holds, ev_or, ev_and, ev_neg, ev_mem_op, bval, ev_app3, holds_en]
  rfl

def extOrder (A R B S: M) : M := rel extCond ![A,R,S] (upair A B)

def extOrderF : Sent 5 :=
  “o A R B S. ∃ C, !union.dfn C A B ∧ !(relF extCond) o C A R S”

lemma hExtOrder (o A R B S: M) : Holds M ![o,A,R,B,S] extOrderF ↔ o = extOrder A R B S := by
  simp only [extOrderF, Holds, ev_exs, ev_and, ev_app3, hUnion, ev_app5 (M := M), hRelF extCond]
  change (∃ C: M, C = upair A B ∧ o = rel extCond ![A,R,S] C) ↔ _
  simp [extOrder]

def Ext (A R B S: M) : Prop := Sub A B ∧ Sub R S ∧ ∀ a ∈ A, ∀ b ∈ B, b ∉ A → En S a b

lemma ext_refl (A R: M) : Ext A R A R := ⟨fun _ h => h,fun _ h => h,fun _ _ _ h hn => (hn h).elim⟩

lemma ext_trans {A R B S C T: M} (h: Ext A R B S) (k: Ext B S C T) : Ext A R C T := by
  refine ⟨fun a ha => k.1 a (h.1 a ha),fun q hq => k.2.1 q (h.2.1 q hq),fun a ha b hb hba => ?_⟩
  by_cases hb' : b ∈ B
  · exact k.2.1 _ (h.2.2 _ ha _ hb' hba)
  · exact k.2.2 _ (h.1 _ ha) _ hb hb'

lemma extend_wo {A R B S: M} (hR: WO A R) (hS: WO B S) :
    WO (upair A B) (extOrder A R B S) ∧ Ext A R (upair A B) (extOrder A R B S) := by
  have hEn {a b: M} : En (extOrder A R B S) a b ↔
      a ∈ upair A B ∧ b ∈ upair A B ∧ ((a ∈ A ∧ b ∈ A ∧ En R a b) ∨
        (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∉ A ∧ En S a b)) :=
    (en_rel _ _ _ _ _).trans (and_congr_right fun _ => and_congr_right fun _ => hExtCond _ _ _ _ _)
  have subA : Sub A (upair A B) := fun z hz => (mem_upair _ _ _).mpr (Or.inl hz)
  refine ⟨⟨?_,?_,?_⟩,subA,?_,fun a ha b hb hba => hEn.mpr ⟨subA _ ha,hb,Or.inr (Or.inl ⟨ha,hba⟩)⟩⟩
  · intro q hq
    obtain ⟨a,ha,b,hb,e,_⟩ := (mem_rel _ _ _ _).mp hq
    exact ⟨a,ha,b,hb,e⟩
  · intro a ha b hb ⟨h₁,h₂⟩
    have h₁ := (hEn.mp h₁).2.2
    have h₂ := (hEn.mp h₂).2.2
    rw [mem_upair] at ha hb
    have hr := hR.2.1 a
    have hs := hS.2.1 a
    rcases h₁ with ⟨ha',hb',hr'⟩ | ⟨ha',hb'⟩ | ⟨ha',hb',hs'⟩
    · exact (h₂.elim (fun h => hr ha' b hb' ⟨hr',h.2.2⟩) (by tauto))
    · tauto
    · have haB := ha.resolve_left ha'
      have hbB := hb.resolve_left hb'
      exact (h₂.elim (by tauto) (fun h => h.elim (by tauto) (fun h => hs haB b hbB ⟨hs',h.2.2⟩)))
  · intro W hW hne
    have H (z w: M) : Holds M ![z,w] (“x W. x ∈ W”) ↔ z ∈ w := by
      simp only [Holds, ev_mem_op, bval]
      rfl
    by_cases h : ∃ w ∈ W, w ∈ A
    · obtain ⟨x,hx,hx',hm⟩ := hR.least (“x W. x ∈ W”) ![W] (by
        obtain ⟨w,hw,ha⟩ := h
        exact ⟨w,ha,(H _ _).mpr hw⟩)
      have hxW := (H _ _).mp hx'
      refine ⟨x,hxW,fun y hy hne => hEn.mpr ⟨hW _ hxW,hW _ hy,?_⟩⟩
      by_cases hyA : y ∈ A
      · exact Or.inl ⟨hx,hyA,hm y hyA ((H _ _).mpr hy) hne⟩
      · exact Or.inr (Or.inl ⟨hx,hyA⟩)
    · have hnot (x: M) (hx: x ∈ W) : x ∉ A := fun ha => h ⟨x,hx,ha⟩
      have hB : Sub W B := fun x hx => ((mem_upair _ _ _).mp (hW x hx)).resolve_left (hnot _ hx)
      obtain ⟨x,hx,hm⟩ := hS.2.2 W hB hne
      exact ⟨x,hx,fun y hy hne => hEn.mpr ⟨hW _ hx,hW _ hy,Or.inr (Or.inr ⟨hnot _ hx,hnot _ hy,hm y hy hne⟩)⟩⟩
  · intro q hq
    obtain ⟨a,ha,b,hb,rfl⟩ := hR.1 q hq
    exact hEn.mpr ⟨subA _ ha,subA _ hb,Or.inl ⟨ha,hb,hq⟩⟩

lemma extOrder_map {N: Model} (i: TransEmb M N) (A R B S: M) :
    i.f (extOrder A R B S) = extOrder (i.f A) (i.f R) (i.f B) (i.f S) := by
  unfold extOrder
  rw [rel_map i]
  · have he : i.f ∘ ![A,R,S] = ![i.f A,i.f R,i.f S] := by funext j; fin_cases j <;> rfl
    rw [he]
    simp only [upair,i.join_eq,i.pair_eq]
  · intro x hx y hy
    rw [show i.f ∘ ![A,R,S] = ![i.f A,i.f R,i.f S] from funext (fun j => by fin_cases j <;> rfl)]
    change Holds M ![x,y,A,R,S] extCond ↔ Holds N ![i.f x,i.f y,i.f A,i.f R,i.f S] extCond
    simp only [hExtCond,i.en_iff,i.iff_mem]

lemma TransEmb.kp_down {N: Model} (e: TransEmb M N) {s: M} {a b: N}
    (h: e.f s = kp a b) : ∃ x y : M, e.f x = a ∧ e.f y = b ∧ s = kp x y := by
  have ha : pair a a ∈ e.f s := h.symm ▸ (mem_pair _ _ _).mpr (Or.inl rfl)
  have hb : pair a b ∈ e.f s := h.symm ▸ (mem_pair _ _ _).mpr (Or.inr rfl)
  obtain ⟨u,hu⟩ := e.down ha
  obtain ⟨v,hv⟩ := e.down hb
  obtain ⟨x,hx⟩ := e.down (hu.symm ▸ (mem_pair a a a).mpr (Or.inl rfl))
  obtain ⟨y,hy⟩ := e.down (hv.symm ▸ (mem_pair a b b).mpr (Or.inr rfl))
  exact ⟨x,y,hx,hy,e.inj (by rw [e.kp_eq,hx,hy,h])⟩

private structure Recipe where
  form : Sent 4
  run : (M: Model) → M → M → M → M
  spec : ∀ (M: Model) (a b c y: M), Holds M ![a,b,c,y] form ↔ y = run M a b c
  map : ∀ {M N: Model} (e: TransEmb M N) (a b c: M), e.f (run M a b c) = run N (e.f a) (e.f b) (e.f c)

def runCodeF (r: Recipe) : Sent 2 :=
  “x y. ∃ a b c d, !kpF x a d ∧ !kpF d b c ∧ !(r.form) a b c y”

lemma hRunCode (r: Recipe) (q y: M) : Holds M ![q,y] (runCodeF r) ↔
    ∃ a b c : M, q = kp a (kp b c) ∧ y = r.run M a b c := by
  simp only [runCodeF, Holds, ev_exs, ev_and, ev_app3, ev_app4 (M := M), holds_kpair, r.spec]
  change (∃ a b c d: M, q = kp a d ∧ d = kp b c ∧ y = r.run M a b c) ↔ _
  aesop

lemma runCode_eq (r: Recipe) (a b c y: M) :
    Holds M ![kp a (kp b c),y] (runCodeF r) ↔ y = r.run M a b c := by
  rw [hRunCode]
  refine ⟨?_,fun h => ⟨a,b,c,rfl,h⟩⟩
  rintro ⟨x,z,w,h,hy⟩
  have hx := kp_inj h
  have hz := kp_inj hx.2
  rw [← hx.1, ← hz.1, ← hz.2] at hy
  exact hy

def tripleDom (A: M) := prod A (prod A A)

lemma triple_cases {A q: M} (h: q ∈ tripleDom A) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, q = kp a (kp b c) := by
  obtain ⟨a,ha,d,hd,rfl⟩ := (mem_prod _ _ _).mp h
  obtain ⟨b,hb,c,hc,rfl⟩ := (mem_prod _ _ _).mp hd
  exact ⟨a,ha,b,hb,c,hc,rfl⟩

def graphCond (r: Recipe) : Sent 2 :=
  “x q. ∃ y, !(runCodeF r) x y ∧ !kpF q x y”

lemma hGraphCond (r: Recipe) (x q: M) : Holds M ![x,q] (graphCond r) ↔
    ∃ y : M, Holds M ![x,y] (runCodeF r) ∧ q = kp x y := by
  simp only [graphCond, Holds, ev_exs, ev_and, ev_app2, ev_app3, holds_kpair]
  rfl

lemma graph_exists (r: Recipe) (A: M) : ∃ G : M, ∀ q : M,
    q ∈ G ↔ ∃ x ∈ tripleDom A, ∃ y : M, Holds M ![x,y] (runCodeF r) ∧ q = kp x y := by
  obtain ⟨G,hG⟩ := rep_on (graphCond r) ![] (tripleDom A) (by
    intro x hx
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := triple_cases hx
    refine ⟨kp (kp a (kp b c)) (r.run M a b c),(hGraphCond _ _ _).mpr ⟨_,(runCode_eq _ _ _ _ _).mpr rfl,rfl⟩,?_⟩
    intro q hq
    obtain ⟨y,hy,hq⟩ := (hGraphCond _ _ _).mp hq
    rwa [(runCode_eq _ _ _ _ _).mp hy] at hq)
  exact ⟨G,fun q => (hG q).trans (exists_congr fun x => and_congr_right fun _ => hGraphCond _ _ _)⟩

def graph (r: Recipe) (A: M) : M := (graph_exists r A).choose

lemma graph_mem (r: Recipe) (A q: M) : q ∈ graph r A ↔
    ∃ x ∈ tripleDom A, ∃ y : M, Holds M ![x,y] (runCodeF r) ∧ q = kp x y := (graph_exists r A).choose_spec q

lemma en_graph (r: Recipe) (A x y: M) : En (graph r A) x y ↔
    x ∈ tripleDom A ∧ Holds M ![x,y] (runCodeF r) := by
  unfold En
  rw [graph_mem]
  refine ⟨?_,fun ⟨hx,hy⟩ => ⟨x,hx,y,hy,rfl⟩⟩
  rintro ⟨u,hu,v,hv,h⟩
  obtain ⟨rfl,rfl⟩ := kp_inj h
  exact ⟨hu,hv⟩

def graphF (r: Recipe) : Sent 2 :=
  “G A. ∃ D E, !prod.dfn E A A ∧ !prod.dfn D A E ∧
    ∀ q, q ∈ G ↔ ∃ x ∈ D, ∃ y, !(runCodeF r) x y ∧ !kpF q x y”

lemma hGraph (r: Recipe) (G A: M) : Holds M ![G,A] (graphF r) ↔ G = graph r A := by
  simp only [graphF, Holds, ev_exs, ev_and, ev_all, ev_iff, ev_bexsMem, ev_mem_op, bval,
    ev_app3, ev_app2, hProd, holds_kpair]
  change (∃ D E: M, E = prod A A ∧ D = prod A E ∧
    ∀ q : M, q ∈ G ↔ ∃ x ∈ D, ∃ y : M, Holds M ![x,y] (runCodeF r) ∧ q = kp x y) ↔ _
  refine ⟨?_,?_⟩
  · rintro ⟨D,E,rfl,rfl,h⟩
    exact extensionality fun q => (h q).trans (graph_mem r A q).symm
  · rintro rfl
    exact ⟨tripleDom A,prod A A,rfl,rfl,graph_mem r A⟩

lemma graph_map {N: Model} (i: TransEmb M N) (r: Recipe) (A: M) :
    i.f (graph r A) = graph r (i.f A) := by
  have hm {q: M} (h: q ∈ graph r A) : i.f q ∈ graph r (i.f A) := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (graph_mem _ _ _).mp h
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := triple_cases hx
    rw [runCode_eq] at hy
    subst y
    apply (graph_mem _ _ _).mpr
    refine ⟨kp (i.f a) (kp (i.f b) (i.f c)),kp_mem_prod.mpr ⟨i.iff_mem.mpr ha,
      kp_mem_prod.mpr ⟨i.iff_mem.mpr hb,i.iff_mem.mpr hc⟩⟩,r.run N (i.f a) (i.f b) (i.f c),
      (runCode_eq _ _ _ _ _).mpr rfl,?_⟩
    simp only [i.kp_eq,r.map]
  have hr {q: N} (h: q ∈ graph r (i.f A)) : ∃ w ∈ graph r A, i.f w = q := by
    obtain ⟨x,hx,y,hy,rfl⟩ := (graph_mem _ _ _).mp h
    obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := triple_cases hx
    obtain ⟨a',rfl⟩ := i.down ha
    obtain ⟨b',rfl⟩ := i.down hb
    obtain ⟨c',rfl⟩ := i.down hc
    rw [runCode_eq] at hy
    subst y
    refine ⟨kp (kp a' (kp b' c')) (r.run M a' b' c'),(en_graph _ _ _ _).mpr ⟨kp_mem_prod.mpr
      ⟨i.iff_mem.mp ha,kp_mem_prod.mpr ⟨i.iff_mem.mp hb,i.iff_mem.mp hc⟩⟩,(runCode_eq _ _ _ _ _).mpr rfl⟩,?_⟩
    simp only [i.kp_eq,r.map]
  exact i.by_mem (fun z => ⟨fun h => by obtain ⟨w,hw,he⟩ := hr h; exact i.inj he ▸ hw,hm⟩)
    (fun z hz => by obtain ⟨w,_,he⟩ := hr hz; exact ⟨w,he⟩)

def imageCarrier (r: Recipe) (A: M) : M := snd (graph r A)
def codeOrder (A R: M) : M := lexOrder A R (prod A A) (lexOrder A R A R)
def stepOrder (r: Recipe) (A R: M) : M :=
  extOrder A R (imageCarrier r A) (imageOrder (graph r A) (codeOrder A R))

def stepPairF (r: Recipe) : Sent 4 :=
  “A R B S. ∃ G E P Q T U, !((graphF r)) G A ∧ !sndF E G ∧ !prod.dfn P A A ∧
    !lexF Q A R A R ∧ !lexF T A R P Q ∧ !imageOrderF U G T ∧ !union.dfn B A E ∧ !extOrderF S A R E U”

lemma hStepPair (r: Recipe) (A R B S: M) : Holds M ![A,R,B,S] (stepPairF r) ↔
    B = upair A (imageCarrier r A) ∧ S = stepOrder r A R := by
  simp only [stepPairF, Holds, ev_exs, ev_and, ev_app2, ev_app3, ev_app5 (M := M), hGraph, hSnd,
    hProd, hLex, hImageOrder, hUnion, hExtOrder]
  change (∃ G E P Q T U: M, G = graph r A ∧ E = snd G ∧ P = prod A A ∧ Q = lexOrder A R A R ∧
    T = lexOrder A R P Q ∧ U = imageOrder G T ∧ B = upair A E ∧ S = extOrder A R E U) ↔ _
  simp [imageCarrier,codeOrder,stepOrder]

lemma step_good (r: Recipe) {A R: M} (h: WO A R) :
    WO (upair A (imageCarrier r A)) (stepOrder r A R) ∧ Ext A R (upair A (imageCarrier r A)) (stepOrder r A R) := by
  apply extend_wo h
  refine wo_image (wo_lex h (wo_lex h h)) (fun a b hab => ((en_graph _ _ _ _).mp hab).1) ?_
  intro x y z hy hz
  obtain ⟨a,ha,b,hb,c,hc,rfl⟩ := triple_cases ((en_graph _ _ _ _).mp hy).1
  exact ((runCode_eq _ _ _ _ _).mp ((en_graph _ _ _ _).mp hy).2).trans
    ((runCode_eq _ _ _ _ _).mp ((en_graph _ _ _ _).mp hz).2).symm

lemma step_closed (r: Recipe) {A: M} (a b c: M) (ha: a ∈ A) (hb: b ∈ A) (hc: c ∈ A) :
    r.run M a b c ∈ upair A (imageCarrier r A) :=
  (mem_upair _ _ _).mpr (Or.inr (mem_snd.mpr ⟨kp a (kp b c),(en_graph _ _ _ _).mpr
    ⟨kp_mem_prod.mpr ⟨ha,kp_mem_prod.mpr ⟨hb,hc⟩⟩,(runCode_eq _ _ _ _ _).mpr rfl⟩⟩))

def stepF (r: Recipe) : Sent 2 :=
  “x y. (∃ A R B S, !kpF x A R ∧ !kpF y B S ∧ !(stepPairF r) A R B S) ∨
    ((∀ A R, ¬ !kpF x A R) ∧ !isEmpty y)”

lemma hStep (r: Recipe) (x y: M) : Holds M ![x,y] (stepF r) ↔
    (∃ A R: M, x = kp A R ∧ y = kp (upair A (imageCarrier r A)) (stepOrder r A R)) ∨
    ((∀ A R: M, x ≠ kp A R) ∧ y = zero M) := by
  simp only [stepF, Holds, ev_or, ev_exs, ev_and, ev_all, ev_neg, ev_app3, ev_app4 (M := M),
    ev_app1, holds_kpair, hStepPair, hEmpty]
  change ((∃ A R B S: M, x = kp A R ∧ y = kp B S ∧ B = upair A (imageCarrier r A) ∧ S = stepOrder r A R) ∨
    ((∀ A R: M, x ≠ kp A R) ∧ y = zero M)) ↔ _
  aesop

lemma hStep_kp (r: Recipe) (A R y: M) : Holds M ![kp A R,y] (stepF r) ↔
    y = kp (upair A (imageCarrier r A)) (stepOrder r A R) := by
  rw [hStep]
  refine ⟨?_,fun h => Or.inl ⟨A,R,rfl,h⟩⟩
  rintro (⟨B,S,h,h'⟩ | ⟨h,_⟩)
  · obtain ⟨rfl,rfl⟩ := kp_inj h
    exact h'
  · exact (h A R rfl).elim

lemma step_func (r: Recipe) : Functional M (stepF r) := by
  intro x
  by_cases hx : ∃ A R : M, x = kp A R
  · obtain ⟨A,R,rfl⟩ := hx
    exact ⟨_,(hStep_kp _ _ _ _).mpr rfl,fun _ => (hStep_kp _ _ _ _).mp⟩
  · refine ⟨zero M,(hStep _ _ _).mpr (Or.inr ⟨fun a b h => hx ⟨a,b,h⟩,rfl⟩),?_⟩
    intro y hy
    rcases (hStep _ _ _).mp hy with ⟨a,b,h,_⟩ | ⟨_,h⟩
    · exact (hx ⟨a,b,h⟩).elim
    · exact h

lemma step_map {N: Model} (e: TransEmb M N) (r: Recipe) {x y: M}
    (h: Holds M ![x,y] (stepF r)) : Holds N ![e.f x,e.f y] (stepF r) := by
  apply (hStep _ _ _).mpr
  rcases (hStep _ _ _).mp h with ⟨A,R,rfl,rfl⟩ | ⟨hn,rfl⟩
  · refine Or.inl ⟨e.f A,e.f R,e.kp_eq _ _,?_⟩
    simp only [stepOrder,codeOrder,imageCarrier,e.kp_eq,upair,e.join_eq,e.pair_eq,extOrder_map,
      imageOrder_map,graph_map,e.snd_eq,lex_map,e.prod_eq]
  · exact Or.inr ⟨fun A R he => by obtain ⟨a,b,_,_,he'⟩ := e.kp_down he; exact hn a b he',e.zero_eq⟩

def kpRecipe : Recipe where
  form := “a b c y. !kpF y a b”
  run := fun M a b _ => kp (M := M) a b
  spec := by
    intro M a b c y
    simp only [ev_app3,holds_kpair]
    rfl
  map i a b c := i.kp_eq a b

def singletonRecipe : Recipe where
  form := “a b c y. !doubleton.dfn y a a”
  run := fun M a _ _ => pair (M := M) a a
  spec := by
    intro M a b c y
    simp only [ev_app3,hPair]
    rfl
  map i a b c := i.pair_eq a a

def prodRecipe : Recipe where
  form := “a b c y. !prod.dfn y a b”
  run := fun M a b _ => prod (M := M) a b
  spec := by
    intro M a b c y
    simp only [ev_app3,hProd]
    rfl
  map i a b c := i.prod_eq a b

def unionRecipe : Recipe where
  form := “a b c y. !union.dfn y a b”
  run := fun M a b _ => upair (M := M) a b
  spec := by
    intro M a b c y
    simp only [ev_app3,hUnion]
    rfl
  map i a b c := by simp only [upair,i.join_eq,i.pair_eq]

def sndRecipe : Recipe where
  form := “a b c y. !sndF y a”
  run := fun M a _ _ => snd (M := M) a
  spec := by
    intro M a b c y
    simp only [ev_app2,hSnd]
    rfl
  map i a b c := i.snd_eq a

def Absolute4 (φ: Sent 4) : Prop :=
  ∀ {M N: Model} (i: TransEmb M N) (x a b c: M),
    Holds M ![x,a,b,c] φ ↔ Holds N ![i.f x,i.f a,i.f b,i.f c] φ

def cutRecipe (φ: Sent 4) (hφ: Absolute4 φ) : Recipe where
  form := “a b c y. !(setF (“x a b c. x ∈ a ∧ !φ x a b c”)) y a b c”
  run := fun M a b c => cut (M := M) φ ![a,b,c] a
  spec := by
    intro M a b c y
    rw [ev_app4 (M := M), hSetF]
    have h (x: M) : Holds M ![x,a,b,c] (“x a b c. x ∈ a ∧ !φ x a b c”) ↔
        x ∈ a ∧ Holds M ![x,a,b,c] φ := by
      simp only [Holds,ev_and,ev_mem_op,bval,ev_app4 (M := M)]
      rfl
    refine ⟨fun hY => extensionality fun x => (hY x).trans ((h x).trans (mem_cut φ ![a,b,c] a x).symm),?_⟩
    intro he x
    rw [he]
    exact (mem_cut φ ![a,b,c] a x).trans (h x).symm
  map := by
    intro M N i a b c
    rw [cut_map i]
    · congr 1
      funext j
      fin_cases j <;> rfl
    · intro x hx
      rw [show i.f ∘ ![a,b,c] = ![i.f a,i.f b,i.f c] from funext (fun j => by fin_cases j <;> rfl)]
      exact hφ i x a b c

def prodCutRecipe (φ: Sent 4) (hφ: Absolute4 φ) : Recipe where
  form := “a b c y. !(setF (“x a b c. !prodCond x a b ∧ !φ x a b c”)) y a b c”
  run := fun M a b c => cut (M := M) φ ![a,b,c] (prod a b)
  spec := by
    intro M a b c y
    rw [ev_app4 (M := M), hSetF]
    have h (x: M) : Holds M ![x,a,b,c] (“x a b c. !prodCond x a b ∧ !φ x a b c”) ↔
        x ∈ prod a b ∧ Holds M ![x,a,b,c] φ := by
      simp only [Holds,ev_and,ev_app3,ev_app4 (M := M),hProdCond,← mem_prod]
      rfl
    refine ⟨fun hY => extensionality fun x => (hY x).trans ((h x).trans (mem_cut φ ![a,b,c] (prod a b) x).symm),?_⟩
    intro he x
    rw [he]
    exact (mem_cut φ ![a,b,c] (prod a b) x).trans (h x).symm
  map := by
    intro M N i a b c
    rw [cut_map i, i.prod_eq]
    · congr 1
      funext j
      fin_cases j <;> rfl
    · intro x hx
      rw [show i.f ∘ ![a,b,c] = ![i.f a,i.f b,i.f c] from funext (fun j => by fin_cases j <;> rfl)]
      exact hφ i x a b c

def diffCond : Sent 4 := “x a b c. x ∉ b”
lemma hDiffCond (x a b c: M) : Holds M ![x,a,b,c] diffCond ↔ x ∉ b := by
  simp only [diffCond,Holds,ev_neg,ev_mem_op,bval]
  rfl
def diffRecipe : Recipe := cutRecipe diffCond (by
  intro M N i x a b c
  simp only [hDiffCond,i.iff_mem])

def sliceCond : Sent 4 := “x a b c. !enF b x c”
lemma hSliceCond (x a b c: M) : Holds M ![x,a,b,c] sliceCond ↔ En b x c := by
  simp only [sliceCond,ev_app3,holds_en]
  rfl
def sliceRecipe : Recipe := cutRecipe sliceCond (by
  intro M N i x a b c
  simp only [hSliceCond,i.en_iff])

def headCond : Sent 4 :=
  “q A X c. ∃ d a t, !kpF q d a ∧ !kpF d a t”
lemma hHeadCond (q A X c: M) : Holds M ![q,A,X,c] headCond ↔ ∃ a t : M, q = kp (kp a t) a := by
  simp only [headCond,Holds,ev_exs,ev_and,ev_app3,holds_kpair]
  change (∃ d a t: M, q = kp d a ∧ d = kp a t) ↔ _
  aesop
def headRecipe : Recipe := prodCutRecipe headCond (by
  intro M N i q A X c
  rw [hHeadCond,hHeadCond]
  constructor
  · rintro ⟨a,t,rfl⟩
    exact ⟨i.f a,i.f t,by simp only [i.kp_eq]⟩
  · rintro ⟨a,t,h⟩
    obtain ⟨d,a',hd,ha,hq⟩ := i.kp_down h
    obtain ⟨b,t',hb,ht,hd'⟩ := i.kp_down hd
    exact ⟨a',t',by rw [hq,hd',i.inj (hb.trans ha.symm)]⟩)

def liftCond : Sent 4 :=
  “q A X G. ∃ d u a t, !kpF q d u ∧ !kpF d a t ∧ !enF G t u”
lemma hLiftCond (q A X G: M) : Holds M ![q,A,X,G] liftCond ↔
    ∃ a t u : M, q = kp (kp a t) u ∧ En G t u := by
  simp only [liftCond,Holds,ev_exs,ev_and,ev_app3,holds_kpair,holds_en]
  change (∃ d u a t: M, q = kp d u ∧ d = kp a t ∧ En G t u) ↔ _
  aesop
def liftRecipe : Recipe := prodCutRecipe liftCond (by
  intro M N i q A X G
  rw [hLiftCond,hLiftCond]
  constructor
  · rintro ⟨a,t,u,rfl,h⟩
    exact ⟨i.f a,i.f t,i.f u,by simp only [i.kp_eq],i.en_iff.mpr h⟩
  · rintro ⟨a,t,u,h,he⟩
    obtain ⟨d,u',hd,hu,hq⟩ := i.kp_down h
    obtain ⟨a',t',ha,ht,hd'⟩ := i.kp_down hd
    exact ⟨a',t',u',hq.trans (congrArg (fun d => kp d u') hd'),i.en_iff.mp (ht.symm ▸ hu.symm ▸ he)⟩)

def atomCond (equality: Bool) : Sent 4 :=
  if equality then “x A G H. ∃ u v, !enF G x u ∧ !enF H x v ∧ u = v”
  else “x A G H. ∃ u v, !enF G x u ∧ !enF H x v ∧ u ∈ v”

lemma hAtomCond (equality: Bool) (x A G H: M) : Holds M ![x,A,G,H] (atomCond equality) ↔
    ∃ u v : M, En G x u ∧ En H x v ∧ (if equality then u = v else u ∈ v) := by
  cases equality <;> simp only [atomCond,Bool.false_eq_true,if_false,if_true,Holds,ev_exs,ev_and,
    ev_app3,holds_en,ev_eq_op,ev_mem_op,bval] <;> rfl

def atomRecipe (equality: Bool) : Recipe := cutRecipe (atomCond equality) (by
  intro M N i x A G H
  rw [hAtomCond,hAtomCond]
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    refine ⟨i.f u,i.f v,i.en_iff.mpr hu,i.en_iff.mpr hv,?_⟩
    cases equality
    · exact i.iff_mem.mpr h
    · exact congrArg i.f h
  · rintro ⟨u,v,hu,hv,h⟩
    obtain ⟨a,rfl⟩ := (i.en_down hu).2
    obtain ⟨b,rfl⟩ := (i.en_down hv).2
    refine ⟨a,b,i.en_iff.mp hu,i.en_iff.mp hv,?_⟩
    cases equality
    · exact i.iff_mem.mp h
    · exact i.inj h)

def recipes : List Recipe := [kpRecipe,singletonRecipe,prodRecipe,unionRecipe,sndRecipe,
  diffRecipe,sliceRecipe,headRecipe,liftRecipe,atomRecipe true,atomRecipe false]

def Closed (C: M) : Prop :=
  ∀ r ∈ recipes, ∀ {a b c: M}, a ∈ C → b ∈ C → c ∈ C → r.run M a b c ∈ C

abbrev Elem (X: M) := {u: M // u ∈ X}

def domain (X: M) : ℕ → M
  | 0 => pair (zero M) (zero M)
  | n+1 => prod X (domain X n)

def tuple (X: M) : ∀ {n: ℕ}, (Fin n → Elem X) → M
  | 0, _ => zero M
  | n+1, e => kp (e 0).1 (tuple X (fun i: Fin n => e i.succ))

lemma tuple_in_domain (X: M) {n: ℕ} (e: Fin n → Elem X) : tuple X e ∈ domain X n := by
  induction n with
  | zero => exact (mem_pair _ _ _).mpr (Or.inl rfl)
  | succ n ih => exact kp_mem_prod.mpr ⟨(e 0).2,ih _⟩

lemma domain_closed {X C: M} (h: Closed C) (h0: zero M ∈ C) (hX: X ∈ C) (n: ℕ) :
    domain X n ∈ C := by
  induction n with
  | zero => exact h singletonRecipe (by simp [recipes]) h0 h0 h0
  | succ n ih => exact h prodRecipe (by simp [recipes]) hX ih h0

lemma tuple_closed {X C: M} (h: Closed C) (h0: zero M ∈ C) (hX: Sub X C)
    {n: ℕ} (e: Fin n → Elem X) : tuple X e ∈ C := by
  induction n with
  | zero => exact h0
  | succ n ih => exact h kpRecipe (by simp [recipes]) (hX _ (e 0).2) (ih _) h0

lemma coordinate {X C: M} (h: Closed C) (h0: zero M ∈ C) (hX: X ∈ C)
    {n: ℕ} (i: Fin n) : ∃ G ∈ C, ∀ (e: Fin n → Elem X) (u: M), En G (tuple X e) u ↔ u = (e i).1 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      let G := headRecipe.run M (domain X (n+1)) X (zero M)
      refine ⟨G,h headRecipe (by simp [recipes]) (domain_closed h h0 hX _) hX h0,?_⟩
      intro e u
      change kp (tuple X e) u ∈ cut headCond ![domain X (n+1),X,zero M] (prod (domain X (n+1)) X) ↔ _
      rw [mem_cut,hHeadCond,kp_mem_prod]
      refine ⟨?_,fun he => ?_⟩
      · rintro ⟨_,a,t,he⟩
        exact (kp_inj he).2.trans (kp_inj (kp_inj he).1).1.symm
      · subst u
        exact ⟨⟨tuple_in_domain X e,(e 0).2⟩,(e 0).1,tuple X (fun j => e j.succ),rfl⟩
    | succ i =>
      obtain ⟨H,hH,hH'⟩ := ih i
      let G := liftRecipe.run M (domain X (n+1)) X H
      refine ⟨G,h liftRecipe (by simp [recipes]) (domain_closed h h0 hX _) hX hH,?_⟩
      intro e u
      change kp (tuple X e) u ∈ cut liftCond ![domain X (n+1),X,H] (prod (domain X (n+1)) X) ↔ _
      rw [mem_cut,hLiftCond,kp_mem_prod]
      refine ⟨?_,fun he => ?_⟩
      · rintro ⟨_,a,t,v,he,ht⟩
        have hw := kp_inj he
        have hs := kp_inj hw.1
        rw [← hs.2, ← hw.2] at ht
        exact (hH' (fun j => e j.succ) u).mp ht
      · exact ⟨⟨tuple_in_domain X e,he.symm ▸ (e i.succ).2⟩,(e 0).1,tuple X (fun j => e j.succ),u,rfl,
          (hH' (fun j => e j.succ) u).mpr he⟩

def minus (A B: M) : M := diffRecipe.run M A B (zero M)
lemma mem_minus {A B x: M} : x ∈ minus A B ↔ x ∈ A ∧ x ∉ B := by
  change x ∈ cut diffCond ![A,B,zero M] A ↔ _
  rw [mem_cut,hDiffCond]

abbrev SatOn (X: M) {n: ℕ} (e: Fin n → Elem X) (φ: Sent n) : Prop :=
  exEv.choose (fun a b: Elem X => a.1 ∈ b.1) e nilE φ

def TruthTable {X: M} {n: ℕ} (φ: Sent n) (A: M) : Prop :=
  Sub A (domain X n) ∧ ∀ e : Fin n → Elem X, tuple X e ∈ A ↔ SatOn X e φ

lemma var_index {n: ℕ} (t: TermN Empty n) : ∃ i : Fin n, t = #i := by
  cases t with
  | bvar i => exact ⟨i,rfl⟩
  | fvar v => exact v.elim
  | func f _ => exact f.elim

lemma truth_table {X C: M} (h: Closed C) (h0: zero M ∈ C) (hX: X ∈ C)
    {n: ℕ} (φ: Sent n) : ∃ A ∈ C, TruthTable (X := X) φ A := by
  have merge {A B: M} (ha: A ∈ C) (hb: B ∈ C) : upair A B ∈ C :=
    h unionRecipe (by simp [recipes]) ha hb h0
  have remove {A B: M} (ha: A ∈ C) (hb: B ∈ C) : minus A B ∈ C :=
    h diffRecipe (by simp [recipes]) ha hb h0
  have proj {A: M} (ha: A ∈ C) : snd A ∈ C := h sndRecipe (by simp [recipes]) ha h0 h0
  have hsnd {n: ℕ} {A: M} (hd: Sub A (domain X (n+1))) : Sub (snd A) (domain X n) := by
    intro q hq
    obtain ⟨a,ha⟩ := mem_snd.mp hq
    exact (kp_mem_prod.mp (hd _ ha)).2
  have qeval {n: ℕ} {A: M} (hd: Sub A (domain X (n+1))) (e: Fin n → Elem X) :
      tuple X e ∈ snd A ↔ ∃ x : Elem X, tuple X (x :> e) ∈ A := by
    rw [mem_snd]
    refine ⟨?_,fun ⟨x,hx⟩ => ⟨x.1,hx⟩⟩
    rintro ⟨x,hx⟩
    exact ⟨⟨x,(kp_mem_prod.mp (hd _ hx)).1⟩,hx⟩
  have atom {n: ℕ} (r: Bool) (i j: Fin n) : ∃ A ∈ C, Sub A (domain X n) ∧
      ∀ e : Fin n → Elem X, tuple X e ∈ A ↔ if r then (e i).1 = (e j).1 else (e i).1 ∈ (e j).1 := by
    obtain ⟨G,hG,hG'⟩ := coordinate h h0 hX i
    obtain ⟨H,hH,hH'⟩ := coordinate h h0 hX j
    let A := (atomRecipe r).run M (domain X n) G H
    have H₀ (x: M) : x ∈ A ↔ x ∈ domain X n ∧ Holds M ![x,domain X n,G,H] (atomCond r) :=
      mem_cut _ _ _ _
    refine ⟨A,h _ (by cases r <;> simp [recipes]) (domain_closed h h0 hX n) hG hH,
      fun x hx => ((H₀ x).mp hx).1,fun e => ?_⟩
    rw [H₀,hAtomCond,iff_true_intro (tuple_in_domain X e),true_and]
    simp only [hG',hH']
    exact ⟨fun ⟨u,v,hu,hv,hh⟩ => hu ▸ hv ▸ hh,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  induction φ with
  | verum =>
    refine ⟨domain X _,domain_closed h h0 hX _,fun x hx => hx,fun e => ?_⟩
    exact iff_of_true (tuple_in_domain X e) ((exEv.choose_spec.1 _ _ _).mpr trivial)
  | falsum =>
    refine ⟨zero M,h0,fun x hx => (not_mem_zero x hx).elim,fun e => ?_⟩
    exact iff_of_false (not_mem_zero _) (exEv.choose_spec.2.1 _ _ _ |>.mp)
  | rel r v =>
    cases r with
    | eq =>
      obtain ⟨i,hi⟩ := var_index (v 0)
      obtain ⟨j,hj⟩ := var_index (v 1)
      obtain ⟨A,hA,hD,hA'⟩ := atom true i j
      refine ⟨A,hA,hD,fun e => (hA' e).trans ?_⟩
      unfold SatOn
      rw [exEv.choose_spec.2.2.1,hi,hj,bval,bval]
      exact Subtype.ext_iff.symm
    | mem =>
      obtain ⟨i,hi⟩ := var_index (v 0)
      obtain ⟨j,hj⟩ := var_index (v 1)
      obtain ⟨A,hA,hD,hA'⟩ := atom false i j
      refine ⟨A,hA,hD,fun e => (hA' e).trans ?_⟩
      unfold SatOn
      rw [exEv.choose_spec.2.2.2.1,hi,hj,bval,bval]
      rfl
  | nrel r v =>
    cases r with
    | eq =>
      obtain ⟨i,hi⟩ := var_index (v 0)
      obtain ⟨j,hj⟩ := var_index (v 1)
      obtain ⟨A,hA,hD,hA'⟩ := atom true i j
      refine ⟨minus (domain X _) A,remove (domain_closed h h0 hX _) hA,
        fun x hx => (mem_minus.mp hx).1,fun e => ?_⟩
      unfold SatOn
      rw [mem_minus,iff_true_intro (tuple_in_domain X e),true_and,hA' e,exEv.choose_spec.2.2.2.2.1,hi,hj,bval,bval]
      exact not_congr Subtype.ext_iff.symm
    | mem =>
      obtain ⟨i,hi⟩ := var_index (v 0)
      obtain ⟨j,hj⟩ := var_index (v 1)
      obtain ⟨A,hA,hD,hA'⟩ := atom false i j
      refine ⟨minus (domain X _) A,remove (domain_closed h h0 hX _) hA,
        fun x hx => (mem_minus.mp hx).1,fun e => ?_⟩
      unfold SatOn
      rw [mem_minus,iff_true_intro (tuple_in_domain X e),true_and,hA' e,exEv.choose_spec.2.2.2.2.2.1,hi,hj,bval,bval]
      rfl
  | and φ ψ hp hq =>
    obtain ⟨A,hA,hDA,hA'⟩ := hp
    obtain ⟨B,hB,hDB,hB'⟩ := hq
    refine ⟨minus A (minus A B),remove hA (remove hA hB),fun x hx => hDA _ (mem_minus.mp hx).1,fun e => ?_⟩
    unfold SatOn
    rw [mem_minus,mem_minus,hA' e,hB' e,exEv.choose_spec.2.2.2.2.2.2.1]
    tauto
  | or φ ψ hp hq =>
    obtain ⟨A,hA,hDA,hA'⟩ := hp
    obtain ⟨B,hB,hDB,hB'⟩ := hq
    refine ⟨upair A B,merge hA hB,fun x hx => ((mem_upair _ _ _).mp hx).elim (hDA x) (hDB x),fun e => ?_⟩
    unfold SatOn
    rw [mem_upair,hA' e,hB' e,exEv.choose_spec.2.2.2.2.2.2.2.1]
  | exs φ hp =>
    obtain ⟨A,hA,hDA,hA'⟩ := hp
    refine ⟨snd A,proj hA,hsnd hDA,fun e => ?_⟩
    unfold SatOn
    rw [qeval hDA e,exEv.choose_spec.2.2.2.2.2.2.2.2.2]
    exact exists_congr fun x => hA' (x :> e)
  | @all n φ hp =>
    obtain ⟨A,hA,hDA,hA'⟩ := hp
    let B := minus (domain X (n+1)) A
    have hB : B ∈ C := remove (domain_closed h h0 hX (n+1)) hA
    have hDB : Sub B (domain X (n+1)) := fun x hx => (mem_minus.mp hx).1
    refine ⟨minus (domain X _) (snd B),remove (domain_closed h h0 hX _) (proj hB),
      fun x hx => (mem_minus.mp hx).1,fun e => ?_⟩
    unfold SatOn
    rw [mem_minus,iff_true_intro (tuple_in_domain X e),true_and,qeval hDB e,exEv.choose_spec.2.2.2.2.2.2.2.2.1]
    simp only [B,mem_minus,tuple_in_domain X _,true_and,hA',not_exists,not_not]

lemma def_in_closure {X C: M} (h: Closed C) (h0: zero M ∈ C) (hX: X ∈ C) (hXC: Sub X C)
    {n: ℕ} (φ: Sent (n+1)) (p: Fin n → Elem X) :
    ∃ Z ∈ C, ∀ u : M, u ∈ Z ↔ ∃ hu : u ∈ X, SatOn X (⟨u,hu⟩ :> p) φ := by
  obtain ⟨A,hA,hD,hA'⟩ := truth_table h h0 hX φ
  let Z := sliceRecipe.run M X A (tuple X p)
  refine ⟨Z,h sliceRecipe (by simp [recipes]) hX hA (tuple_closed h h0 hXC p),fun u => ?_⟩
  change u ∈ cut sliceCond ![X,A,tuple X p] X ↔ _
  rw [mem_cut,hSliceCond]
  exact ⟨fun ⟨hu,hh⟩ => ⟨hu,(hA' (⟨u,hu⟩ :> p)).mp hh⟩,
    fun ⟨hu,hh⟩ => ⟨hu,(hA' (⟨u,hu⟩ :> p)).mpr hh⟩⟩

def chainF : List Recipe → Sent 2
  | [] => “x y. x = y”
  | r :: rs => “x y. ∃ z, !(stepF r) x z ∧ !(chainF rs) z y”

lemma hChainNil (x y: M) : Holds M ![x,y] (chainF []) ↔ x = y := by
  simp only [chainF,Holds,ev_eq_op,bval]
  rfl

lemma hChainCons (r: Recipe) (rs: List Recipe) (x y: M) :
    Holds M ![x,y] (chainF (r :: rs)) ↔ ∃ z : M, Holds M ![x,z] (stepF r) ∧ Holds M ![z,y] (chainF rs) := by
  simp only [chainF,Holds,ev_exs,ev_and,ev_app2]
  rfl

lemma chain_func (rs: List Recipe) : Functional M (chainF rs) := by
  induction rs with
  | nil => exact fun x => ⟨x,(hChainNil _ _).mpr rfl,fun _ hy => ((hChainNil _ _).mp hy).symm⟩
  | cons r rs ih =>
    intro x
    obtain ⟨z,hz,hzu⟩ := step_func (M := M) r x
    obtain ⟨y,hy,hyu⟩ := ih z
    refine ⟨y,(hChainCons _ _ _ _).mpr ⟨z,hz,hy⟩,fun w hw => ?_⟩
    obtain ⟨v,hv,hw⟩ := (hChainCons _ _ _ _).mp hw
    exact hyu w (hzu v hv ▸ hw)

lemma chain_map {N: Model} (e: TransEmb M N) (rs: List Recipe) {x y: M}
    (h: Holds M ![x,y] (chainF rs)) : Holds N ![e.f x,e.f y] (chainF rs) := by
  induction rs generalizing x y with
  | nil => exact (hChainNil _ _).mpr (congrArg e.f ((hChainNil _ _).mp h))
  | cons r rs ih =>
    obtain ⟨z,hz,hy⟩ := (hChainCons _ _ _ _).mp h
    exact (hChainCons _ _ _ _).mpr ⟨e.f z,step_map e r hz,ih hy⟩

lemma chain_result (rs: List Recipe) {A R y: M} (h: Holds M ![kp A R,y] (chainF rs)) :
    ∃ B S : M, y = kp B S ∧ Sub A B ∧
      (WO A R → WO B S ∧ Ext A R B S) ∧
      ∀ r ∈ rs, ∀ {a b c: M}, a ∈ A → b ∈ A → c ∈ A → r.run M a b c ∈ B := by
  induction rs generalizing A R y with
  | nil => exact ⟨A,R,((hChainNil _ _).mp h).symm,fun _ h => h,fun h => ⟨h,ext_refl _ _⟩,by simp⟩
  | cons r rs ih =>
    obtain ⟨z,hz,hy⟩ := (hChainCons _ _ _ _).mp h
    rw [hStep_kp] at hz
    subst z
    obtain ⟨B,S,he,hsub,hgood,hnew⟩ := ih hy
    have H : Sub A (upair A (imageCarrier r A)) := fun a ha => (mem_upair _ _ _).mpr (Or.inl ha)
    refine ⟨B,S,he,fun a ha => hsub a (H a ha),fun h => ?_,fun d hd a b c ha hb hc => ?_⟩
    · have h₁ := step_good r h
      have h₂ := hgood h₁.1
      exact ⟨h₂.1,ext_trans h₁.2 h₂.2⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact hsub _ (step_closed _ _ _ _ ha hb hc)
      · exact hnew _ hd (H _ ha) (H _ hb) (H _ hc)

def stepAll := chainF recipes
lemma stepAll_func : Functional M stepAll := chain_func recipes

def seedCarrier (X: M) : M := upair (upair X (pair X X)) (pair (zero M) (zero M))
def seedOrder (X R: M) : M :=
  extOrder (upair X (pair X X)) (extOrder X R (pair X X) (zero M)) (pair (zero M) (zero M)) (zero M)
def seed (X R: M) : M := kp (seedCarrier X) (seedOrder X R)

def seedF : Sent 3 :=
  “s X R. ∃ z A B C D S T, !isEmpty z ∧ !doubleton.dfn A X X ∧ !doubleton.dfn B z z ∧
    !union.dfn C X A ∧ !union.dfn D C B ∧ !extOrderF S X R A z ∧
    !extOrderF T C S B z ∧ !kpF s D T”

lemma hSeed (s X R: M) : Holds M ![s,X,R] seedF ↔ s = seed X R := by
  simp only [seedF,Holds,ev_exs,ev_and,ev_app1,ev_app3,ev_app5 (M := M),hEmpty,hPair,hUnion,hExtOrder,holds_kpair]
  change (∃ z A B C D S T: M, z = zero M ∧ A = pair X X ∧ B = pair z z ∧
    C = upair X A ∧ D = upair C B ∧ S = extOrder X R A z ∧ T = extOrder C S B z ∧ s = kp D T) ↔ _
  simp [seed,seedCarrier,seedOrder]

lemma singleton_wo (a: M) : WO (pair a a) (zero M) := by
  refine ⟨fun q h => (not_mem_zero q h).elim,fun x _ y _ h => not_mem_zero _ h.1,?_⟩
  intro W hW hne
  obtain ⟨x,hx⟩ := hne
  exact ⟨x,hx,fun y hy hne => (hne ((((mem_pair _ _ _).mp (hW _ hy)).elim id id).trans
    (((mem_pair _ _ _).mp (hW _ hx)).elim id id).symm)).elim⟩

lemma seed_good {X R: M} (h: WO X R) : WO (seedCarrier X) (seedOrder X R) ∧ Ext X R (seedCarrier X) (seedOrder X R) := by
  have h₁ := extend_wo h (singleton_wo X)
  have h₂ := extend_wo h₁.1 (singleton_wo (zero M))
  exact ⟨h₂.1,ext_trans h₁.2 h₂.2⟩

lemma seed_map {N: Model} (i: TransEmb M N) (X R: M) : i.f (seed X R) = seed (i.f X) (i.f R) := by
  simp only [seed,seedCarrier,seedOrder,i.kp_eq,extOrder_map,upair,i.join_eq,i.pair_eq,i.zero_eq]

def atStage (s n: M) (hn: n ∈ omega M) := stage stepAll stepAll_func s n hn

lemma stages_exists (s: M) : ∃ U : M, ∀ x : M, x ∈ U ↔ ∃ n : M, ∃ hn : n ∈ omega M, x = atStage s n hn := by
  obtain ⟨U,hU⟩ := rep_on (valueF stepAll) ![s] (omega M) (fun n hn => value_exists _ stepAll_func s n hn)
  refine ⟨U,fun x => (hU x).trans ?_⟩
  exact exists_congr fun n => ⟨fun ⟨hn,h⟩ => ⟨hn,(stage_spec _ _ _ _ hn _).mp h⟩,
    fun ⟨hn,h⟩ => ⟨hn,(stage_spec _ _ _ _ hn _).mpr h⟩⟩

def stages (s: M) : M := (stages_exists s).choose

lemma mem_stages (s x: M) : x ∈ stages s ↔ ∃ n : M, ∃ hn : n ∈ omega M, x = atStage s n hn :=
  (stages_exists s).choose_spec x

def stagesF : Sent 3 :=
  “U w s. ∀ p, p ∈ U ↔ ∃ n ∈ w, !(valueF stepAll) n p s”

lemma hStages (s U: M) : Holds M ![U,omega M,s] stagesF ↔ U = stages s := by
  simp only [stagesF,Holds,ev_all,ev_iff,ev_bexsMem,ev_mem_op,bval,ev_app3]
  change (∀ x: M, x ∈ U ↔ ∃ n ∈ omega M, Holds M ![n,x,s] (valueF stepAll)) ↔ _
  have H (x: M) : (∃ n ∈ omega M, Holds M ![n,x,s] (valueF stepAll)) ↔ x ∈ stages s := by
    rw [mem_stages]
    exact exists_congr fun n => ⟨fun ⟨hn,h⟩ => ⟨hn,(stage_spec _ _ _ _ hn _).mp h⟩,
      fun ⟨hn,h⟩ => ⟨hn,(stage_spec _ _ _ _ hn _).mpr h⟩⟩
  simp only [H]
  exact ⟨extensionality,fun h z => h ▸ Iff.rfl⟩

lemma atStage_map {N: Model} (i: TransEmb M N) (s n: M) (hn: n ∈ omega M) :
    i.f (atStage s n hn) = atStage (i.f s) (i.f n) (omega_abs i ▸ i.iff_mem.mpr hn) :=
  stage_map i stepAll_func stepAll_func (fun _ _ => chain_map i recipes) s n hn

lemma stages_map {N: Model} (i: TransEmb M N) (s: M) : i.f (stages s) = stages (i.f s) := by
  have h (x: N) (hx: x ∈ stages (i.f s)) : ∃ z ∈ stages s, i.f z = x := by
    obtain ⟨n,hn,rfl⟩ := (mem_stages _ _).mp hx
    have h' : n ∈ i.f (omega M) := (omega_abs i).symm ▸ hn
    obtain ⟨m,rfl⟩ := i.down h'
    exact ⟨atStage s m (i.iff_mem.mp h'),(mem_stages _ _).mpr ⟨m,_,rfl⟩,atStage_map _ _ _ _⟩
  refine i.by_mem (fun z => ⟨fun hz => ?_,fun hz => ?_⟩) (fun x hx => by obtain ⟨z,_,he⟩ := h x hx; exact ⟨z,he⟩)
  · obtain ⟨w,hw,he⟩ := h _ hz
    exact i.inj he ▸ hw
  · obtain ⟨n,hn,rfl⟩ := (mem_stages _ _).mp hz
    exact (mem_stages _ _).mpr ⟨i.f n,_,atStage_map _ _ _ _⟩

def carrier (s: M) := join (fst (stages s))
def ordering (s: M) := join (snd (stages s))

lemma carrier_spec (s x: M) : x ∈ carrier s ↔ ∃ (n: M) (hn: n ∈ omega M) (A R: M),
    atStage s n hn = kp A R ∧ x ∈ A := by
  simp only [carrier,mem_join,mem_fst,En,mem_stages]
  exact ⟨fun ⟨a,⟨b,n,hn,h⟩,hx⟩ => ⟨n,hn,a,b,h.symm,hx⟩,
    fun ⟨n,hn,a,b,h,hx⟩ => ⟨a,⟨b,n,hn,h.symm⟩,hx⟩⟩

lemma ordering_spec (s q: M) : q ∈ ordering s ↔ ∃ (n: M) (hn: n ∈ omega M) (A R: M),
    atStage s n hn = kp A R ∧ q ∈ R := by
  simp only [ordering,mem_join,mem_snd,En,mem_stages]
  exact ⟨fun ⟨b,⟨a,n,hn,h⟩,hx⟩ => ⟨n,hn,a,b,h.symm,hx⟩,
    fun ⟨n,hn,a,b,h,hx⟩ => ⟨b,⟨a,n,hn,h.symm⟩,hx⟩⟩

def subsetCond : Sent 2 := isSubsetOf
def restrictCond : Sent 3 := “a b T. !enF T a b”
lemma hRestrict (a b T: M) : Holds M ![a,b,T] restrictCond ↔ En T a b := by
  simp only [restrictCond,ev_app3,holds_en]
  rfl

def outSet (X R: M) : M := cut subsetCond ![X] (carrier (seed X R))
def outOrder (X R: M) : M := rel restrictCond ![ordering (seed X R)] (outSet X R)

def operatorF : Sent 4 :=
  “X R Y S. ∃ s w U A B C T, !seedF s X R ∧ !isω w ∧ !stagesF U w s ∧
    !fstF A U ∧ !sndF B U ∧ !sUnion.dfn C A ∧ !sUnion.dfn T B ∧
    (∀ x, x ∈ Y ↔ x ∈ C ∧ !isSubsetOf x X) ∧ !(relF restrictCond) S Y T”

lemma hOperator (X R Y S: M) : Holds M ![X,R,Y,S] operatorF ↔ Y = outSet X R ∧ S = outOrder X R := by
  simp only [operatorF,Holds,ev_exs,ev_and,ev_all,ev_iff,ev_mem_op,bval,ev_app2,ev_app1,hSeed,
    holds_omega,hFst,hSnd,hJoin,hSub,ev_app3 (M := M),hRelF restrictCond]
  change (∃ s w U A B C T: M, s = seed X R ∧ w = omega M ∧ Holds M ![U,w,s] stagesF ∧
    A = fst U ∧ B = snd U ∧ C = join A ∧ T = join B ∧ (∀ x: M, x ∈ Y ↔ x ∈ C ∧ Sub x X) ∧ S = rel restrictCond ![T] Y) ↔ _
  have h : (∀ x: M, x ∈ Y ↔ x ∈ carrier (seed X R) ∧ Sub x X) ↔ Y = outSet X R := by
    have hs (x: M) : x ∈ outSet X R ↔ x ∈ carrier (seed X R) ∧ Sub x X := by
      rw [outSet,mem_cut,subsetCond,hSub]
    simp only [← hs]
    exact ⟨extensionality,fun e x => e ▸ Iff.rfl⟩
  constructor
  · rintro ⟨s,w,U,A,B,C,T,rfl,rfl,hU,rfl,rfl,rfl,rfl,hY,hS⟩
    rw [hStages] at hU
    subst U
    have he := h.mp hY
    refine ⟨he,?_⟩
    change S = rel restrictCond ![ordering (seed X R)] (outSet X R)
    rw [← he]
    exact hS
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,_,_,_,_,_,rfl,rfl,(hStages _ _).mpr rfl,rfl,rfl,rfl,rfl,h.mpr rfl,rfl⟩

lemma outSet_map {N: Model} (i: TransEmb M N) (X R: M) :
    i.f (outSet X R) = outSet (i.f X) (i.f R) := by
  unfold outSet
  rw [cut_map i]
  · unfold carrier
    simp only [i.join_eq,i.fst_eq,stages_map,seed_map]
    congr 1
    funext j
    fin_cases j; rfl
  · intro x hx
    change Holds M ![x,X] isSubsetOf ↔ Holds N (i.f x :> i.f ∘ ![X]) isSubsetOf
    rw [show i.f ∘ ![X] = ![i.f X] from funext (fun j => by fin_cases j; rfl)]
    simp only [hSub,i.subset_iff]

lemma outOrder_map {N: Model} (i: TransEmb M N) (X R: M) :
    i.f (outOrder X R) = outOrder (i.f X) (i.f R) := by
  unfold outOrder
  rw [rel_map i, outSet_map i]
  · have H : i.f (ordering (seed X R)) = ordering (seed (i.f X) (i.f R)) := by
      simp only [ordering,i.join_eq,i.snd_eq,stages_map,seed_map]
    rw [show i.f ∘ ![ordering (seed X R)] = ![i.f (ordering (seed X R))] from funext (fun j => by fin_cases j; rfl),H]
  · intro a ha b hb
    rw [show i.f ∘ ![ordering (seed X R)] = ![i.f (ordering (seed X R))] from funext (fun j => by fin_cases j; rfl)]
    simp only [hRestrict,i.en_iff]

def extF : Sent 4 :=
  “A R B S. !isSubsetOf A B ∧ !isSubsetOf R S ∧ ∀ a ∈ A, ∀ b ∈ B, b ∉ A → !enF S a b”

lemma hExt (A R B S: M) : Holds M ![A,R,B,S] extF ↔ Ext A R B S := by
  simp only [extF,Holds,ev_and,ev_ballMem,bval,ev_app2,hSub,ev_imp,ev_neg,ev_mem_op,ev_app3,holds_en]
  rfl

def pairValF : Sent 4 :=
  “n A R s. ∃ v, !kpF v A R ∧ !(valueF stepAll) n v s”

lemma hPairVal (n A R s: M) : Holds M ![n,A,R,s] pairValF ↔ Holds M ![n,kp A R,s] (valueF stepAll) := by
  simp only [pairValF,Holds,ev_exs,ev_and,ev_app3,holds_kpair]
  change (∃ v: M, v = kp A R ∧ Holds M ![n,v,s] (valueF stepAll)) ↔ _
  simp

def invF : Sent 2 :=
  “n s. ∃ A R, !pairValF n A R s ∧ !(exIsWO.choose) A R ∧
    ∀ j ∈ n, ∀ B T, !pairValF j B T s → !extF B T A R”

lemma hInv (n s: M) : Holds M ![n,s] invF ↔
    ∃ A R : M, Holds M ![n,A,R,s] pairValF ∧ WO A R ∧
      ∀ j ∈ n, ∀ B T : M, Holds M ![j,B,T,s] pairValF → Ext B T A R := by
  simp only [invF,Holds,ev_exs,ev_and,ev_app2,wo_iff,ev_ballMem,bval,ev_all,ev_imp,
    ev_app4 (M := M),hExt]
  rfl

lemma stage_inv {A R: M} (h: WO A R) {n: M} (hn: n ∈ omega M) :
    ∃ B T : M, atStage (kp A R) n hn = kp B T ∧ WO B T ∧
      ∀ j ∈ n, ∀ C S : M, Holds M ![j,C,S,kp A R] pairValF → Ext C S B T := by
  let s := kp A R
  have stage_eq (i: M) (hi: i ∈ omega M) (B T: M) :
      Holds M ![i,B,T,s] pairValF ↔ atStage s i hi = kp B T :=
    (hPairVal _ _ _ _).trans ((stage_spec _ _ _ _ hi _).trans eq_comm)
  have P := nat_ind (M := M) invF ![s] ?_ ?_ n hn
  · obtain ⟨B,T,he,hwo,hext⟩ := (hInv n s).mp P
    exact ⟨B,T,(stage_eq _ hn _ _).mp he,hwo,hext⟩
  · apply (hInv _ _).mpr
    exact ⟨A,R,(stage_eq _ (zero_omega M) _ _).mpr (stage_zero _ _),h,fun j hj => (not_mem_zero j hj).elim⟩
  · intro j hj ih
    obtain ⟨B,T,he,hwo,hm⟩ := (hInv _ _).mp ih
    have H := stage_succ stepAll_func s j hj
    change Holds M ![atStage s j hj,atStage s (succ j) (succ_omega hj)] stepAll at H
    rw [(stage_eq _ hj _ _).mp he] at H
    obtain ⟨C,S,hC,_,hwo',_⟩ := chain_result recipes H
    obtain ⟨hwo',hExt'⟩ := hwo' hwo
    refine (hInv _ _).mpr ⟨C,S,(stage_eq _ (succ_omega hj) _ _).mpr hC,hwo',fun i hi D U hD => ?_⟩
    rcases (mem_add _ _ _).mp hi with rfl | hi
    · have hEq := kp_inj (((stage_eq _ hj _ _).mp hD).symm.trans ((stage_eq _ hj _ _).mp he))
      exact hEq.1.symm ▸ hEq.2.symm ▸ hExt'
    · exact ext_trans (hm i hi _ _ hD) hExt'

lemma mem_outSet (X R z: M) : z ∈ outSet X R ↔ z ∈ carrier (seed X R) ∧ Sub z X := by
  rw [outSet,mem_cut,subsetCond,hSub]

lemma en_outOrder (X R a b: M) : En (outOrder X R) a b ↔
    a ∈ outSet X R ∧ b ∈ outSet X R ∧ En (ordering (seed X R)) a b := by
  rw [outOrder,en_rel,hRestrict]

lemma union_stage_results {A R: M} (h: WO A R) :
    WO (carrier (kp A R)) (ordering (kp A R)) ∧ Ext A R (carrier (kp A R)) (ordering (kp A R)) ∧
      Closed (carrier (kp A R)) := by
  let s := kp A R
  have liftC {n U T a: M} (hn: n ∈ omega M) (he: atStage s n hn = kp U T) (ha: a ∈ U) : a ∈ carrier s :=
    (carrier_spec _ _).mpr ⟨n,hn,U,T,he,ha⟩
  have liftR {n U T q: M} (hn: n ∈ omega M) (he: atStage s n hn = kp U T) (hq: q ∈ T) : q ∈ ordering s :=
    (ordering_spec _ _).mpr ⟨n,hn,U,T,he,hq⟩
  have good {n U T: M} (hn: n ∈ omega M) (he: atStage s n hn = kp U T) : WO U T := by
    obtain ⟨B,S,hB,hW,_⟩ := stage_inv h hn
    obtain ⟨rfl,rfl⟩ := kp_inj (he.symm.trans hB)
    exact hW
  have mono {n m U T B S: M} (hn: n ∈ omega M) (hm: m ∈ omega M)
      (he: atStage s n hn = kp U T) (hf: atStage s m hm = kp B S) (hle: n = m ∨ n ∈ m) : Ext U T B S := by
    rcases hle with rfl | hnm
    · obtain ⟨rfl,rfl⟩ := kp_inj (he.symm.trans hf)
      exact ext_refl _ _
    · obtain ⟨C,V,hC,_,hmon⟩ := stage_inv h hm
      obtain ⟨rfl,rfl⟩ := kp_inj (hf.symm.trans hC)
      exact hmon n hnm U T ((hPairVal _ _ _ _).mpr ((stage_spec _ _ _ _ hn _).mpr he.symm))
  have hWO : WO (carrier s) (ordering s) := by
    refine ⟨?_,?_,?_⟩
    · intro q hq
      obtain ⟨n,hn,U,T,he,hq⟩ := (ordering_spec _ _).mp hq
      obtain ⟨a,ha,b,hb,e⟩ := (good hn he).1 q hq
      exact ⟨a,liftC hn he ha,b,liftC hn he hb,e⟩
    · intro a ha b hb ⟨hab,hba⟩
      obtain ⟨n,hn,U,T,he,h₁⟩ := (ordering_spec _ _).mp hab
      obtain ⟨m,hm,B,S,hf,h₂⟩ := (ordering_spec _ _).mp hba
      have asym {V W: M} (hwo: WO V W) (h1: En W a b) (h2: En W b a) : False := by
        obtain ⟨x,hx,y,hy,he⟩ := hwo.1 _ h1
        obtain ⟨rfl,rfl⟩ := kp_inj he
        exact hwo.2.1 _ hx _ hy ⟨h1,h2⟩
      rcases ord_trichotomy M.sat n m (nat_ord hn) (nat_ord hm) with hnm | hnm | hmn
      · exact asym (good hm hf) ((mono hn hm he hf (Or.inl hnm)).2.1 _ h₁) h₂
      · exact asym (good hm hf) ((mono hn hm he hf (Or.inr hnm)).2.1 _ h₁) h₂
      · exact asym (good hn he) h₁ ((mono hm hn hf he (Or.inr hmn)).2.1 _ h₂)
    · intro W hW hw
      let φ : Sent 3 := “n s W. ∃ U T, !pairValF n U T s ∧ ∃ x ∈ W, x ∈ U”
      have H (n: M) : Holds M ![n,s,W] φ ↔ ∃ U T : M, Holds M ![n,U,T,s] pairValF ∧ ∃ x ∈ W, x ∈ U := by
        simp only [φ,Holds,ev_exs,ev_and,ev_app4 (M := M),ev_bexsMem,bval,ev_mem_op]
        rfl
      obtain ⟨I,hI⟩ := sep φ ![s,W] (omega M)
      have IH {n: M} : n ∈ I ↔ ∃ (hn: n ∈ omega M) (U T: M), atStage s n hn = kp U T ∧ ∃ x ∈ W, x ∈ U := by
        rw [hI,H]
        exact ⟨fun ⟨hn,U,T,he,hW⟩ => ⟨hn,U,T,((stage_spec _ _ _ _ hn _).mp ((hPairVal _ _ _ _).mp he)).symm,hW⟩,
          fun ⟨hn,U,T,he,hW⟩ => ⟨hn,U,T,(hPairVal _ _ _ _).mpr ((stage_spec _ _ _ _ hn _).mpr he.symm),hW⟩⟩
      obtain ⟨z,hz⟩ := hw
      obtain ⟨j,hj,B,S,hj',hz'⟩ := (carrier_spec _ _).mp (hW z hz)
      obtain ⟨n,hnI,hmin⟩ := zf_found M.sat I ⟨j,IH.mpr ⟨hj,B,S,hj',z,hz,hz'⟩⟩
      obtain ⟨hn,U,T,he,x,hx,hx'⟩ := IH.mp hnI
      let χ : Sent 2 := “x W. x ∈ W”
      have Hχ (x: M) : Holds M ![x,W] χ ↔ x ∈ W := by
        simp only [χ,Holds,ev_mem_op,bval]
        rfl
      obtain ⟨a,ha,ha',hleast⟩ := (good hn he).least χ ![W] ⟨x,hx',(Hχ x).mpr hx⟩
      refine ⟨a,(Hχ a).mp ha',fun b hb hne => ?_⟩
      by_cases hbu : b ∈ U
      · exact liftR hn he (hleast b hbu ((Hχ b).mpr hb) hne)
      · obtain ⟨m,hm,B,S,hf,hb'⟩ := (carrier_spec _ _).mp (hW b hb)
        have hle : n = m ∨ n ∈ m := by
          rcases ord_trichotomy M.sat n m (nat_ord hn) (nat_ord hm) with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact (hmin m (IH.mpr ⟨hm,B,S,hf,b,hb,hb'⟩) h).elim
        exact liftR hm hf ((mono hn hm he hf hle).2.2 a ha b hb' hbu)
  refine ⟨hWO,?_,?_⟩
  · have e0 : atStage s (zero M) (zero_omega M) = kp A R := stage_zero _ _
    refine ⟨fun a ha => liftC (zero_omega M) e0 ha,fun q hq => liftR (zero_omega M) e0 hq,fun a ha b hb hn => ?_⟩
    obtain ⟨n,hn',U,T,he,hb⟩ := (carrier_spec _ _).mp hb
    have hz : zero M = n ∨ zero M ∈ n := by
      rcases ord_trichotomy M.sat (zero M) n (nat_ord (zero_omega M)) (nat_ord hn') with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (not_mem_zero n h).elim
    exact liftR hn' he ((mono (zero_omega M) hn' e0 he hz).2.2 a ha b hb hn)
  · intro r hr a b c ha hb hc
    have together {a b: M} (ha: a ∈ carrier s) (hb: b ∈ carrier s) :
        ∃ (n: M) (hn: n ∈ omega M) (U T: M), atStage s n hn = kp U T ∧ a ∈ U ∧ b ∈ U := by
      obtain ⟨n,hn,U,T,he,ha⟩ := (carrier_spec _ _).mp ha
      obtain ⟨m,hm,B,S,hf,hb⟩ := (carrier_spec _ _).mp hb
      rcases ord_trichotomy M.sat n m (nat_ord hn) (nat_ord hm) with h | h | h
      · exact ⟨m,hm,B,S,hf,(mono hn hm he hf (Or.inl h)).1 _ ha,hb⟩
      · exact ⟨m,hm,B,S,hf,(mono hn hm he hf (Or.inr h)).1 _ ha,hb⟩
      · exact ⟨n,hn,U,T,he,ha,(mono hm hn hf he (Or.inr h)).1 _ hb⟩
    obtain ⟨n,hn,U,T,he,ha,hb⟩ := together ha hb
    obtain ⟨m,hm,B,S,hf,hc⟩ := (carrier_spec _ _).mp hc
    have finish {j U T: M} (hj: j ∈ omega M) (he: atStage s j hj = kp U T)
        (ha: a ∈ U) (hb: b ∈ U) (hc: c ∈ U) : r.run M a b c ∈ carrier s := by
      have hh := stage_succ stepAll_func s j hj
      change Holds M ![atStage s j hj,atStage s (succ j) (succ_omega hj)] stepAll at hh
      rw [he] at hh
      obtain ⟨V,Z,hV,_,_,hp⟩ := chain_result recipes hh
      exact liftC (succ_omega hj) hV (hp r hr ha hb hc)
    rcases ord_trichotomy M.sat n m (nat_ord hn) (nat_ord hm) with h | h | h
    · have k := (mono hn hm he hf (Or.inl h)).1
      exact finish hm hf (k _ ha) (k _ hb) hc
    · have k := (mono hn hm he hf (Or.inr h)).1
      exact finish hm hf (k _ ha) (k _ hb) hc
    · exact finish hn he ha hb ((mono hm hn hf he (Or.inr h)).1 _ hc)

lemma out_good {X R: M} (htr: ∀ a ∈ X, Sub a X) (hR: WO X R) :
    (∀ a ∈ outSet X R, Sub a X) ∧ WO (outSet X R) (outOrder X R) ∧
      Ext X R (outSet X R) (outOrder X R) ∧
      ∀ (k: ℕ) (φ: Sent (k+1)) (p: Fin k → Elem X),
        ∃ Z ∈ outSet X R, ∀ u : M, u ∈ Z ↔ ∃ hu : u ∈ X, SatOn X (⟨u,hu⟩ :> p) φ := by
  obtain ⟨hSeed,hSeedExt⟩ := seed_good hR
  obtain ⟨hWO,hExt,hClosed⟩ := union_stage_results hSeed
  have hExtAll := ext_trans hSeedExt hExt
  have hXY : Sub X (outSet X R) := fun x hx => (mem_outSet _ _ _).mpr ⟨hExtAll.1 _ hx,htr _ hx⟩
  have hYC : Sub (outSet X R) (carrier (seed X R)) := fun x hx => ((mem_outSet _ _ _).mp hx).1
  refine ⟨fun a ha => ((mem_outSet _ _ _).mp ha).2,⟨?_,?_,?_⟩,⟨hXY,?_,?_⟩,?_⟩
  · intro q hq
    obtain ⟨a,ha,b,hb,e,_⟩ := (mem_rel _ _ _ _).mp hq
    exact ⟨a,ha,b,hb,e⟩
  · intro a ha b hb ⟨h1,h2⟩
    exact hWO.2.1 a (hYC _ ha) b (hYC _ hb) ⟨((en_outOrder _ _ _ _).mp h1).2.2,((en_outOrder _ _ _ _).mp h2).2.2⟩
  · intro W hW hw
    obtain ⟨a,ha,hmin⟩ := hWO.2.2 W (fun b hb => hYC _ (hW _ hb)) hw
    exact ⟨a,ha,fun b hb hne => (en_outOrder _ _ _ _).mpr ⟨hW _ ha,hW _ hb,hmin b hb hne⟩⟩
  · intro q hq
    obtain ⟨a,ha,b,hb,rfl⟩ := hR.1 q hq
    exact (en_outOrder _ _ _ _).mpr ⟨hXY _ ha,hXY _ hb,hExtAll.2.1 _ hq⟩
  · intro a ha b hb hba
    exact (en_outOrder _ _ _ _).mpr ⟨hXY _ ha,hb,hExtAll.2.2 a ha b (hYC _ hb) hba⟩
  · intro k φ p
    have hz : zero M ∈ seedCarrier X := (mem_upair _ _ _).mpr (Or.inr ((mem_pair _ _ _).mpr (Or.inl rfl)))
    have hx : X ∈ seedCarrier X := (mem_upair _ _ _).mpr (Or.inl ((mem_upair _ _ _).mpr (Or.inr ((mem_pair _ _ _).mpr (Or.inl rfl)))))
    obtain ⟨Z,hZ,hφ⟩ := def_in_closure hClosed (hExt.1 _ hz) (hExt.1 _ hx) hExtAll.1 φ p
    exact ⟨Z,(mem_outSet _ _ _).mpr ⟨hZ,fun u hu => ((hφ u).mp hu).choose⟩,hφ⟩

lemma raw_holds {n: ℕ} (e: Fin n → M) (φ: Sent n) : rawEv M.mem e φ ↔ Holds M e φ :=
  (ev_eq_raw M.mem φ e).symm

abbrev rawLT {V: Type} (m: V → V → Prop) (R a b: V) :=
  ∃ q, m q R ∧ rawEv m ![q,a,b] kpF

abbrev rawWO {V: Type} (m: V → V → Prop) (X R: V) :=
  (∀ q, m q R → ∃ a b, m a X ∧ m b X ∧ rawEv m ![q,a,b] kpF) ∧
  (∀ a b, m a X → m b X → ¬ (rawLT m R a b ∧ rawLT m R b a)) ∧
  ∀ W, (∀ w, m w W → m w X) → (∃ w, m w W) → ∃ x, m x W ∧ ∀ y, m y W → y ≠ x → rawLT m R x y

lemma raw_kp (q a b: M) : rawEv M.mem ![q,a,b] kpF ↔ q = kp a b :=
  (raw_holds _ _).trans (holds_kpair _ _ _)

lemma raw_lt (R a b: M) : rawLT M.mem R a b ↔ En R a b := by
  unfold rawLT En
  simp only [raw_kp (M := M),exists_eq_right]
  rfl

lemma raw_wo (X R: M) : rawWO M.mem X R ↔ WO X R := by
  unfold rawWO WO
  simp only [raw_kp (M := M), raw_lt (M := M)]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · exact ⟨fun h q hq => by obtain ⟨a,b,ha,hb,he⟩ := h q hq; exact ⟨a,ha,b,hb,he⟩,
      fun h q hq => by obtain ⟨a,ha,b,hb,he⟩ := h q hq; exact ⟨a,b,ha,hb,he⟩⟩
  · exact ⟨fun h a ha b hb => h a b ha hb,fun h a b ha hb => h a ha b hb⟩

lemma assemble (φOp: Sent 4)
    (hφ: ∀ (M: Model) (X R Y S: M), Holds M ![X,R,Y,S] φOp ↔ Y = outSet X R ∧ S = outOrder X R) :
    Stages.H1 := by
  unfold Stages.H1
  refine ⟨φOp,?_⟩
  intro V m hz
  let M : Model := ⟨V,m,fun ψ hp => (ev_eq_raw m ψ Fin.elim0).mpr (hz ψ hp)⟩
  have hOp (X R Y S: M) : rawEv M.mem ![X,R,Y,S] φOp ↔ Y = outSet X R ∧ S = outOrder X R :=
    (raw_holds _ _).trans (hφ M X R Y S)
  refine ⟨?_,?_,?_⟩
  · intro X R
    change ∃! p : M × M, rawEv M.mem ![X,R,p.1,p.2] φOp
    refine ⟨(outSet (M := M) X R,outOrder (M := M) X R),(hOp X R _ _).mpr ⟨rfl,rfl⟩,fun p hp => ?_⟩
    exact Prod.ext ((hOp X R p.1 p.2).mp hp).1 ((hOp X R p.1 p.2).mp hp).2
  · intro X R Y S htr hwo hop
    change rawWO M.mem X R at hwo
    change rawEv M.mem ![X,R,Y,S] φOp at hop
    have h := (hOp X R Y S).mp hop
    rcases h with ⟨rfl,rfl⟩
    obtain ⟨hsub,hwo',hext,hdef⟩ := out_good (M := M) (X := X) (R := R) (fun a ha b hb => htr b a ha hb)
      ((raw_wo (M := M) X R).mp hwo)
    refine ⟨(fun u v hu hv => hsub u hu v hv),(raw_wo (M := M) _ _).mpr hwo',hext.2.1,fun a b ha hb hba => (raw_lt (M := M) _ _ _).mpr (hext.2.2 a ha b hb hba),?_⟩
    intro k φ p
    obtain ⟨Z,hZ,h⟩ := hdef k φ p
    refine ⟨Z,hZ,fun u => (h u).trans (exists_congr fun hu => ?_)⟩
    exact ev_eq_raw (fun a b: Elem (M := M) X => M.mem a.1 b.1) φ (⟨u,hu⟩ :> p)
  · intro P hP mP hZFI X R Y S
    let N : Model := ⟨{x: V // P x},fun a b => m a.1 b.1,fun ψ hp => (ev_eq_raw _ ψ Fin.elim0).mpr (hZFI ψ hp)⟩
    let i : TransEmb N M := ⟨Subtype.val,Subtype.val_injective,Iff.rfl,fun {a b} h => ⟨⟨b,hP b a.1 a.2 h⟩,rfl⟩⟩
    change rawEv N.mem ![X,R,Y,S] φOp ↔ rawEv M.mem ![i.f X,i.f R,i.f Y,i.f S] φOp
    have hn : rawEv N.mem ![X,R,Y,S] φOp ↔ Y = outSet (M := N) X R ∧ S = outOrder (M := N) X R :=
      (raw_holds (M := N) _ _).trans (hφ N X R Y S)
    rw [hn, hOp (i.f X) (i.f R) (i.f Y) (i.f S), ← outSet_map i X R, ← outOrder_map i X R, i.inj.eq_iff, i.inj.eq_iff]

end OMA.Constant14Step

open OMA.Constant14Step

lemma step : Stages.H1 := by
  exact assemble operatorF (fun M => @hOperator M)

end BuildStages
namespace Reflection
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

-- Reused by lts-wiki: Stages.H2 states the same proposition as OMA.R_Constant14_c14_le_20_R1_H1_R1_H1_R1_H1_R1.H2,
-- solved in proofs/Constant14.c14_le_20.R1.H1.R1.H1.R1.H1.R1.H2.lean (LTS 0d02968).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d02968fa8a042d0164a56089aefa4f26c50ae0d/proofs/Constant14.c14_le_20.R1.H1.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

/-
Proof of Constant14.c14_le_20.R1.H1.R1.H1.R1.H1.R1.H2:
Every ZF-definable cumulative, continuous, μ-linear, transitive, upward-covering,
Def-closed hierarchy phiS in a normal model (V, μ) of ZF generates a transitive
inner model ({x // P x}, μ) satisfying all schemas and set-existence rules of ZF,
proved via Scott-trick Levy-Montague reflection along omega^V chains together with
Def-closure verification of Empty, Extensionality, Pairing, Union, Separation,
Infinity (via Delta_0 finite ordinals), Power Set, Foundation, and Replacement.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

namespace Closure

namespace Refl

def tv {V: Type} {ξ: Type} {n: ℕ} (e: Fin n → V) (ε: ξ → V) :
    TermN ξ n → V
  | Semiterm.bvar i => e i
  | Semiterm.fvar x => ε x
  | Semiterm.func f _ => f.elim

def ev {V: Type} (μ: V → V → Prop) {ξ: Type} :
    ∀ {n: ℕ}, (Fin n → V) → (ξ → V) → FormN ξ n → Prop
  | _, _, _, Semiformula.verum => True
  | _, _, _, Semiformula.falsum => False
  | _, e, ε, Semiformula.rel Language.Set.Rel.eq v => tv e ε (v 0) = tv e ε (v 1)
  | _, e, ε, Semiformula.rel Language.Set.Rel.mem v => μ (tv e ε (v 0)) (tv e ε (v 1))
  | _, e, ε, Semiformula.nrel Language.Set.Rel.eq v => tv e ε (v 0) ≠ tv e ε (v 1)
  | _, e, ε, Semiformula.nrel Language.Set.Rel.mem v => ¬ μ (tv e ε (v 0)) (tv e ε (v 1))
  | _, e, ε, Semiformula.and φ ψ => ev μ e ε φ ∧ ev μ e ε ψ
  | _, e, ε, Semiformula.or φ ψ => ev μ e ε φ ∨ ev μ e ε ψ
  | _, e, ε, Semiformula.all φ => ∀ d : V, ev μ (d :> e) ε φ
  | _, e, ε, Semiformula.exs φ => ∃ d : V, ev μ (d :> e) ε φ

lemma ev_verum {V: Type} (μ: V → V → Prop) {ξ: Type} {n: ℕ}
    (e: Fin n → V) (ε: ξ → V) :
    ev μ e ε (⊤: FormN ξ n) ↔ True := Iff.rfl

lemma ev_falsum {V: Type} (μ: V → V → Prop) {ξ: Type} {n: ℕ}
    (e: Fin n → V) (ε: ξ → V) :
    ev μ e ε (⊥: FormN ξ n) ↔ False := Iff.rfl

lemma ev_and {V: Type} (μ: V → V → Prop) {ξ: Type} {n: ℕ}
    (e: Fin n → V) (ε: ξ → V) (φ ψ: FormN ξ n) :
    ev μ e ε (φ ⋏ ψ) ↔ ev μ e ε φ ∧ ev μ e ε ψ := Iff.rfl

lemma ev_or {V: Type} (μ: V → V → Prop) {ξ: Type} {n: ℕ}
    (e: Fin n → V) (ε: ξ → V) (φ ψ: FormN ξ n) :
    ev μ e ε (φ ⋎ ψ) ↔ ev μ e ε φ ∨ ev μ e ε ψ := Iff.rfl

lemma ev_all {V: Type} (μ: V → V → Prop) {ξ: Type} {n: ℕ}
    (e: Fin n → V) (ε: ξ → V) (φ: FormN ξ (n + 1)) :
    ev μ e ε (∀¹ φ) ↔ ∀ d : V, ev μ (d :> e) ε φ := Iff.rfl

lemma ev_exs {V: Type} (μ: V → V → Prop) {ξ: Type} {n: ℕ}
    (e: Fin n → V) (ε: ξ → V) (φ: FormN ξ (n + 1)) :
    ev μ e ε (∃¹ φ) ↔ ∃ d : V, ev μ (d :> e) ε φ := Iff.rfl

open C14Cert in
lemma termAgree {V ξ: Type} {n: ℕ} (e: Fin n → V) (ε: ξ → V)
    (t: TermN ξ n) : exTv.choose e ε t = tv e ε t := by
  cases t with
  | bvar i => exact bval e ε i
  | fvar x => exact tv_fvar e ε x
  | func f _ => exact f.elim

open C14Cert in
lemma agree {V ξ: Type} (μ: V → V → Prop) {m: ℕ}
    (e: Fin m → V) (ε: ξ → V) (φ: FormN ξ m) :
    exEv.choose μ e ε φ ↔ ev μ e ε φ := by
  induction φ with
  | verum => exact ev_verum_raw μ e ε
  | falsum => exact ev_falsum_raw μ e ε
  | rel r v => cases r <;> simp only [ev_rel_eq, ev_rel_mem, termAgree, ev]
  | nrel r v => cases r <;> simp only [ev_nrel_eq, ev_nrel_mem, termAgree, ev]
  | and φ ψ ih1 ih2 => exact (ev_and_raw μ e ε φ ψ).trans (and_congr (ih1 e) (ih2 e))
  | or φ ψ ih1 ih2 => exact (ev_or_raw μ e ε φ ψ).trans (or_congr (ih1 e) (ih2 e))
  | all φ ih => exact (ev_all_raw μ e ε φ).trans (forall_congr' fun d => ih (d :> e))
  | exs φ ih => exact (ev_exs_raw μ e ε φ).trans (exists_congr fun d => ih (d :> e))

lemma ev_eq_raw {V: Type} (μ: V → V → Prop) {m: ℕ}
    (φ: Sent m) (e: Fin m → V) :
    ev μ e nilE φ ↔ rawEv μ e φ :=
  (agree μ e nilE φ).symm.trans (Stages.ev_eq_raw μ φ e)
lemma ev_neg {V: Type} (μ: V → V → Prop) {ξ: Type} :
    ∀ {n: ℕ} (e: Fin n → V) (ε: ξ → V) (φ: FormN ξ n),
      ev μ e ε (∼φ) ↔ ¬ ev μ e ε φ
  | _, _, _, Semiformula.verum => by change False ↔ ¬ True; simp
  | _, _, _, Semiformula.falsum => by change True ↔ ¬ False; simp
  | _, _, _, Semiformula.rel Language.Set.Rel.eq _ => Iff.rfl
  | _, _, _, Semiformula.rel Language.Set.Rel.mem _ => Iff.rfl
  | _, _, _, Semiformula.nrel Language.Set.Rel.eq _ => not_not.symm
  | _, _, _, Semiformula.nrel Language.Set.Rel.mem _ => not_not.symm
  | _, e, ε, Semiformula.and φ ψ => by
      change ev μ e ε (∼φ) ∨ ev μ e ε (∼ψ) ↔ ¬ (ev μ e ε φ ∧ ev μ e ε ψ)
      rw [ev_neg μ e ε φ, ev_neg μ e ε ψ, not_and_or]
  | _, e, ε, Semiformula.or φ ψ => by
      change ev μ e ε (∼φ) ∧ ev μ e ε (∼ψ) ↔ ¬ (ev μ e ε φ ∨ ev μ e ε ψ)
      rw [ev_neg μ e ε φ, ev_neg μ e ε ψ, not_or]
  | _, e, ε, Semiformula.all φ => by
      change (∃ d, ev μ (d :> e) ε (∼φ)) ↔ ¬ ∀ d, ev μ (d :> e) ε φ
      simp_rw [ev_neg μ _ ε φ]
      exact not_forall.symm
  | _, e, ε, Semiformula.exs φ => by
      change (∀ d, ev μ (d :> e) ε (∼φ)) ↔ ¬ ∃ d, ev μ (d :> e) ε φ
      simp_rw [ev_neg μ _ ε φ]
      exact not_exists.symm

lemma ev_imp {V: Type} (μ: V → V → Prop) {ξ: Type} {n: ℕ}
    (e: Fin n → V) (ε: ξ → V) (φ ψ: FormN ξ n) :
    ev μ e ε (φ 🡒 ψ) ↔ (ev μ e ε φ → ev μ e ε ψ) := by
  change ev μ e ε (∼φ) ∨ ev μ e ε ψ ↔ _
  rw [ev_neg, imp_iff_not_or]

lemma ev_iff {V: Type} (μ: V → V → Prop) {ξ: Type} {n: ℕ}
    (e: Fin n → V) (ε: ξ → V) (φ ψ: FormN ξ n) :
    ev μ e ε (φ 🡘 ψ) ↔ (ev μ e ε φ ↔ ev μ e ε ψ) := by
  change (ev μ e ε (φ 🡒 ψ) ∧ ev μ e ε (ψ 🡒 φ)) ↔ _
  rw [ev_imp, ev_imp]
  exact iff_iff_implies_and_implies.symm

lemma tv_bShift {V: Type} {ξ: Type} {n: ℕ} (d: V) (e: Fin n → V) (ε: ξ → V)
    (t: TermN ξ n) :
    tv (d :> e) ε (Rew.bShift t) = tv e ε t := by
  cases t with
  | bvar i => rfl
  | fvar x => rfl
  | func f _ => exact f.elim

lemma ev_congr {V: Type} (μ: V → V → Prop) {ξ: Type}
    {n: ℕ} {e₁ e₂: Fin n → V} {ε₁ ε₂: ξ → V} (φ: FormN ξ n)
    (he: e₁ = e₂) (hε: ε₁ = ε₂) :
    ev μ e₁ ε₁ φ ↔ ev μ e₂ ε₂ φ := by
  subst he hε; rfl

lemma ev_rew {V: Type} (μ: V → V → Prop) {ξ₁ ξ₂: Type} :
    ∀ {n₁ n₂: ℕ} (e: Fin n₂ → V) (ε: ξ₂ → V) (ω: Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ: FormN ξ₁ n₁),
      ev μ e ε (ω ▹ φ) ↔
        ev μ (fun i => tv e ε (ω #i)) (fun x => tv e ε (ω &x)) φ
 := by
  intro n₁ n₂ e ε ω φ
  simpa only [termAgree, agree] using C14Cert.ev_rew μ e ε ω φ
lemma ev_subst {V: Type} (μ: V → V → Prop) {ξ: Type} {n₁ n₂: ℕ}
    (e: Fin n₂ → V) (ε: ξ → V) (v: Fin n₁ → TermN ξ n₂)
    (φ: FormN ξ n₁) :
    ev μ e ε (φ ⇜ v) ↔ ev μ (fun i => tv e ε (v i)) ε φ := by
  change ev μ e ε (Rew.subst v ▹ φ) ↔ _
  rw [ev_rew]
  exact ev_congr μ φ rfl rfl

lemma ev_eq_op {V: Type} (μ: V → V → Prop) {ξ: Type} {n: ℕ}
    (e: Fin n → V) (ε: ξ → V) (t u: TermN ξ n) :
    ev μ e ε (op eqOp ![t,u]) ↔
      tv e ε t = tv e ε u := by
  unfold op
  rw [ev_subst, ev_rew]
  rfl

lemma ev_mem_op {V: Type} (μ: V → V → Prop) {ξ: Type} {n: ℕ}
    (e: Fin n → V) (ε: ξ → V) (t u: TermN ξ n) :
    ev μ e ε (op memOp ![t,u]) ↔
      μ (tv e ε t) (tv e ε u) := by
  unfold op
  rw [ev_subst, ev_rew]
  rfl

lemma ev_ballMem {V: Type} (μ: V → V → Prop) {ξ: Type} {n: ℕ}
    (e: Fin n → V) (ε: ξ → V) (t: TermN ξ n) (φ: FormN ξ (n + 1)) :
    ev μ e ε (ballMem t φ) ↔
      ∀ d : V, μ d (tv e ε t) → ev μ (d :> e) ε φ := by
  unfold ballMem ball
  rw [ev_all]
  refine forall_congr' fun d => ?_
  rw [ev_imp, ev_mem_op, tv_bShift]
  rfl

lemma ev_bexsMem {V: Type} (μ: V → V → Prop) {ξ: Type} {n: ℕ}
    (e: Fin n → V) (ε: ξ → V) (t: TermN ξ n) (φ: FormN ξ (n + 1)) :
    ev μ e ε (bexsMem t φ) ↔
      ∃ d : V, μ d (tv e ε t) ∧ ev μ (d :> e) ε φ := by
  unfold bexsMem bexs
  rw [ev_exs]
  refine exists_congr fun d => ?_
  rw [ev_and, ev_mem_op, tv_bShift]
  rfl

lemma ev_isEmpty {V: Type} (μ: V → V → Prop) {n: ℕ}
    (e: Fin n → V) (t: TermN Empty n) :
    ev μ e nilE (isEmpty ⇜ ![t]) ↔ ∀ y : V, ¬ μ y (tv e nilE t) := by
  rw [ev_subst]
  unfold isEmpty
  rw [ev_all]
  refine forall_congr' fun y => ?_
  rw [ev_neg, ev_mem_op]
  rfl

lemma ev_isSucc {V: Type} (μ: V → V → Prop) {n: ℕ}
    (e: Fin n → V) (t u: TermN Empty n) :
    ev μ e nilE (isSucc ⇜ ![t,u]) ↔
      ∀ z : V, μ z (tv e nilE t) ↔ z = tv e nilE u ∨ μ z (tv e nilE u) := by
  rw [ev_subst]
  unfold isSucc
  rw [ev_all]
  refine forall_congr' fun z => ?_
  rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op]
  rfl

lemma ev_congr_fv {V: Type} (μ: V → V → Prop) :
    ∀ {n: ℕ} (φ: Semiproposition ℒₛₑₜ n) (e: Fin n → V) (ε₁ ε₂: ℕ → V),
      (∀ x ∈ φ.freeVariables, ε₁ x = ε₂ x) →
      (ev μ e ε₁ φ ↔ ev μ e ε₂ φ) := by
  intro n φ e ε₁ ε₂ h
  simpa only [agree] using C14Cert.ev_congr_fv μ φ e ε₁ ε₂ h
lemma lt_fvSup_of_mem {n: ℕ} {φ: Semiproposition ℒₛₑₜ n} {x: ℕ}
    (hx: x ∈ φ.freeVariables) : x < φ.fvSup := by
  obtain ⟨m,hm⟩ := Finset.max_of_mem hx
  simpa only [Semiformula.fvSup, hm, WithBot.recBotCoe_coe] using
    Nat.lt_succ_of_le (Finset.le_max_of_eq hx hm)

def pAt0 (φP: Sent 1) {ξ: Type} {m: ℕ} :
    FormN ξ (m + 1) :=
  bindV (fun _: Fin 1 => (#0: TermN ξ (m + 1))) nilE ▹ φP

def relativize (φP: Sent 1) {ξ: Type} :
    ∀ {m: ℕ}, FormN ξ m → FormN ξ m
  | _, Semiformula.verum => ⊤
  | _, Semiformula.falsum => ⊥
  | _, Semiformula.rel r v => Semiformula.rel r v
  | _, Semiformula.nrel r v => Semiformula.nrel r v
  | _, Semiformula.and φ ψ => relativize φP φ ⋏ relativize φP ψ
  | _, Semiformula.or φ ψ => relativize φP φ ⋎ relativize φP ψ
  | _, Semiformula.all φ => ∀¹ (∼pAt0 φP ⋎ relativize φP φ)
  | _, Semiformula.exs φ => ∃¹ (pAt0 φP ⋏ relativize φP φ)

lemma ev_pAt0 {V: Type} (μ: V → V → Prop) (φP: Sent 1)
    (P: V → Prop) (hP: ∀ x : V, P x ↔ ev μ ![x] nilE φP)
    {ξ: Type} {m: ℕ} (d: V) (e: Fin m → V) (ε: ξ → V) :
    ev μ (d :> e) ε (pAt0 φP) ↔ P d := by
  unfold pAt0
  rw [ev_rew]
  refine (ev_congr _ _ (show _ = ![d] from ?_) (uniq _ nilE)).trans ?_
  · funext i; fin_cases i; rfl
  rw [← hP d]

lemma ev_relativize {V: Type} (μ: V → V → Prop) (φP: Sent 1)
    (P: V → Prop) (hP: ∀ x : V, P x ↔ ev μ ![x] nilE φP)
    {ξ: Type} :
    ∀ {m: ℕ} (e: Fin m → {x // P x}) (ε: ξ → {x // P x}) (ψ: FormN ξ m),
      ev μ (fun i => (e i).1) (fun x => (ε x).1) (relativize φP ψ) ↔
      ev (fun a b: {x // P x} => μ a.1 b.1) e ε ψ := by
  have htv : ∀ {m: ℕ} (e: Fin m → {x // P x}) (ε: ξ → {x // P x}) (t: TermN ξ m),
      tv (fun i => (e i).1) (fun x => (ε x).1) t = (tv e ε t).1 := by
    intro m e ε t
    cases t with
    | bvar i => rfl
    | fvar x => rfl
    | func f _ => exact f.elim
  intro m e ε ψ
  induction ψ with
  | verum => exact Iff.rfl
  | falsum => exact Iff.rfl
  | rel r v =>
    cases r with
    | eq =>
      change tv (fun i => (e i).1) (fun x => (ε x).1) (v 0) =
        tv (fun i => (e i).1) (fun x => (ε x).1) (v 1) ↔ tv e ε (v 0) = tv e ε (v 1)
      rw [htv e ε (v 0), htv e ε (v 1), Subtype.ext_iff]
    | mem =>
      change μ (tv (fun i => (e i).1) (fun x => (ε x).1) (v 0))
        (tv (fun i => (e i).1) (fun x => (ε x).1) (v 1)) ↔ _
      rw [htv e ε (v 0), htv e ε (v 1)]; rfl
  | nrel r v =>
    cases r with
    | eq =>
      change tv (fun i => (e i).1) (fun x => (ε x).1) (v 0) ≠
        tv (fun i => (e i).1) (fun x => (ε x).1) (v 1) ↔ tv e ε (v 0) ≠ tv e ε (v 1)
      rw [htv e ε (v 0), htv e ε (v 1), ne_eq, ne_eq, Subtype.ext_iff]
    | mem =>
      change ¬ μ (tv (fun i => (e i).1) (fun x => (ε x).1) (v 0))
        (tv (fun i => (e i).1) (fun x => (ε x).1) (v 1)) ↔ _
      rw [htv e ε (v 0), htv e ε (v 1)]; rfl
  | and ψ₁ ψ₂ ih1 ih2 => exact and_congr (ih1 e) (ih2 e)
  | or ψ₁ ψ₂ ih1 ih2 => exact or_congr (ih1 e) (ih2 e)
  | all ψ₁ ih =>
    change (∀ d: V, ev μ (d :> fun i => (e i).1) (fun x => (ε x).1) (∼pAt0 φP ⋎ relativize φP ψ₁)) ↔ _
    constructor
    · intro h d
      have hd := h d.1
      rw [ev_or, ev_neg, ev_pAt0 μ φP P hP] at hd
      rcases hd with hnp | hrel
      · exact False.elim (hnp d.2)
      · have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons] at hrel
        exact (ih (d :> e)).mp hrel
    · intro h d
      rw [ev_or, ev_neg, ev_pAt0 μ φP P hP]
      by_cases hd : P d
      · right
        have hcons : (fun i => ((⟨d,hd⟩ :> e) i).1) = (d :> fun i => (e i).1) := by
          funext i; cases i using Fin.cases <;> rfl
        rw [← hcons]
        exact (ih (⟨d,hd⟩ :> e)).mpr (h ⟨d,hd⟩)
      · exact Or.inl hd
  | exs ψ₁ ih =>
    change (∃ d: V, ev μ (d :> fun i => (e i).1) (fun x => (ε x).1) (pAt0 φP ⋏ relativize φP ψ₁)) ↔ _
    constructor
    · rintro ⟨d,hd⟩
      rw [ev_and, ev_pAt0 μ φP P hP] at hd
      obtain ⟨hdP,hrel⟩ := hd
      refine ⟨⟨d,hdP⟩, ?_⟩
      have hcons : (fun i => ((⟨d,hdP⟩ :> e) i).1) = (d :> fun i => (e i).1) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [← hcons] at hrel
      exact (ih (⟨d,hdP⟩ :> e)).mp hrel
    · rintro ⟨d,hd⟩
      refine ⟨d.1,?_⟩
      rw [ev_and, ev_pAt0 μ φP P hP]
      refine ⟨d.2,?_⟩
      have hcons : (fun i => ((d :> e) i).1) = (d.1 :> fun i => (e i).1) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [← hcons]
      exact (ih (d :> e)).mpr hd

lemma ev_relativize_congr_fv {V: Type} (μ: V → V → Prop) (φP: Sent 1)
    (P: V → Prop) (hP: ∀ x : V, P x ↔ ev μ ![x] nilE φP) :
    ∀ {m: ℕ} (ψ: Semiproposition ℒₛₑₜ m) (e: Fin m → V) (ε₁ ε₂: ℕ → V),
      (∀ x ∈ ψ.freeVariables, ε₁ x = ε₂ x) →
      (ev μ e ε₁ (relativize φP ψ) ↔ ev μ e ε₂ (relativize φP ψ)) := by
  have htv : ∀ {n: ℕ} (t: TermN ℕ n) (e: Fin n → V) (ε₁ ε₂: ℕ → V),
      (∀ x ∈ t.freeVariables, ε₁ x = ε₂ x) → tv e ε₁ t = tv e ε₂ t := by
    intro n t e ε₁ ε₂ h
    cases t with
    | bvar i => rfl
    | fvar x => exact h x (by simp [Semiterm.freeVariables])
    | func f _ => exact f.elim
  intro m ψ
  induction ψ with
  | verum => intro _ _ _ _; exact Iff.rfl
  | falsum => intro _ _ _ _; exact Iff.rfl
  | rel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, tv e ε₁ (v i) = tv e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hx⟩)
    cases r with
    | eq => simp only [relativize, ev, hvi 0, hvi 1]
    | mem => simp only [relativize, ev, hvi 0, hvi 1]
  | nrel r v =>
    intro e ε₁ ε₂ h
    have hvi : ∀ i, tv e ε₁ (v i) = tv e ε₂ (v i) := fun i =>
      htv (v i) e ε₁ ε₂ fun x hx =>
        h x (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hx⟩)
    cases r with
    | eq => simp only [relativize, ev, hvi 0, hvi 1]
    | mem => simp only [relativize, ev, hvi 0, hvi 1]
  | and ψ₁ ψ₂ ih1 ih2 =>
    intro e ε₁ ε₂ h
    exact and_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | or ψ₁ ψ₂ ih1 ih2 =>
    intro e ε₁ ε₂ h
    exact or_congr
      (ih1 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_left _ hx))
      (ih2 e ε₁ ε₂ fun x hx => h x (Finset.mem_union_right _ hx))
  | all ψ₁ ih =>
    intro e ε₁ ε₂ h
    refine forall_congr' fun d => ?_
    rw [ev_or, ev_or, ev_neg, ev_neg, ev_pAt0 μ φP P hP, ev_pAt0 μ φP P hP]
    exact or_congr Iff.rfl (ih (d :> e) ε₁ ε₂ h)
  | exs ψ₁ ih =>
    intro e ε₁ ε₂ h
    refine exists_congr fun d => ?_
    rw [ev_and, ev_and, ev_pAt0 μ φP P hP, ev_pAt0 μ φP P hP]
    exact and_congr Iff.rfl (ih (d :> e) ε₁ ε₂ h)

def finSuccN {n: ℕ} (idx: Fin n) : ∀ m : ℕ, Fin (n + m)
  | 0 => idx
  | m + 1 => (finSuccN idx m).succ

def finCastL (n: ℕ) {m: ℕ} (i: Fin m) : Fin (n + m) :=
  ⟨i.1,Nat.lt_of_lt_of_le i.2 (Nat.le_add_left m n)⟩

def vecPrepend {V: Type} : ∀ {n m: ℕ}, (Fin m → V) → (Fin n → V) → (Fin (n + m) → V)
  | _, 0, _, e => e
  | _, _ + 1, a, e => a 0 :> vecPrepend (fun i => a i.succ) e

lemma vecPrepend_finSuccN {V: Type} {n: ℕ} (idx: Fin n) :
    ∀ {m: ℕ} (a: Fin m → V) (e: Fin n → V),
      vecPrepend a e (finSuccN idx m) = e idx
  | 0, _, _ => rfl
  | _ + 1, a, e => vecPrepend_finSuccN idx (fun i => a i.succ) e

lemma vecPrepend_finCastL {V: Type} (n: ℕ) :
    ∀ {m: ℕ} (a: Fin m → V) (e: Fin n → V) (i: Fin m),
      vecPrepend a e (finCastL n i) = a i
  | 0, _, _, i => i.elim0
  | m + 1, a, e, i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact vecPrepend_finCastL n (fun k => a k.succ) e j

def ballMemMany {ξ: Type} :
    ∀ {n: ℕ}, Fin n → (m: ℕ) → FormN ξ (n + m) → FormN ξ n
  | _, _, 0, φ => φ
  | _, idx, m + 1, φ =>
    ballMemMany idx m (ballMem (#(finSuccN idx m)) φ)

lemma ev_ballMemMany {V: Type} (μ: V → V → Prop) {ξ: Type} {n: ℕ} (idx: Fin n) :
    ∀ (m: ℕ) (e: Fin n → V) (ε: ξ → V) (φ: FormN ξ (n + m)),
      ev μ e ε (ballMemMany idx m φ) ↔
        ∀ a : Fin m → V, (∀ i: Fin m, μ (a i) (e idx)) → ev μ (vecPrepend a e) ε φ
  | 0, e, ε, φ => by
    constructor
    · intro h a _; exact h
    · intro h; exact h Fin.elim0 (fun i => i.elim0)
  | m + 1, e, ε, φ => by
    dsimp only [ballMemMany]
    rw [ev_ballMemMany μ idx m e ε]
    constructor
    · intro h a ha
      have h1 := h (fun i => a i.succ) (fun i => ha i.succ)
      rw [ev_ballMem] at h1
      have h2 := h1 (a 0)
      change μ (a 0) (vecPrepend (fun i => a i.succ) e (finSuccN idx m)) → _ at h2
      rw [vecPrepend_finSuccN] at h2
      exact h2 (ha 0)
    · intro h a ha
      rw [ev_ballMem]
      intro d hd
      change μ d (vecPrepend a e (finSuccN idx m)) at hd
      rw [vecPrepend_finSuccN] at hd
      exact h (d :> a) (fun i => by
        cases i using Fin.cases with
        | zero => exact hd
        | succ j => exact ha j)

def ballMemFvar (kx: ℕ) :
    ∀ {n: ℕ} (m: ℕ), PredN (n + m) → PredN n
  | _, 0, φ => φ
  | _, m + 1, φ => ballMemFvar kx m (ballMem (&kx) φ)

lemma ev_ballMemFvar {V: Type} (μ: V → V → Prop) (kx: ℕ) {n: ℕ} :
    ∀ (m: ℕ) (e: Fin n → V) (ε: ℕ → V) (φ: PredN (n + m)),
      ev μ e ε (ballMemFvar kx m φ) ↔
        ∀ a : Fin m → V, (∀ i: Fin m, μ (a i) (ε kx)) → ev μ (vecPrepend a e) ε φ
  | 0, e, ε, φ => by
    constructor
    · intro h a _; exact h
    · intro h; exact h Fin.elim0 (fun i => i.elim0)
  | m + 1, e, ε, φ => by
    dsimp only [ballMemFvar]
    rw [ev_ballMemFvar μ kx m e ε]
    constructor
    · intro h a ha
      have h1 := h (fun i => a i.succ) (fun i => ha i.succ)
      rw [ev_ballMem] at h1
      exact h1 (a 0) (ha 0)
    · intro h a ha
      rw [ev_ballMem]
      intro d hd
      exact h (d :> a) (fun i => by
        cases i using Fin.cases with
        | zero => exact hd
        | succ j => exact ha j)

open C14Cert (zf_empty zf_ext zf_pair zf_union zf_found no_self_mem exists_succ)
lemma zf_inf {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ) :
    ∃ I : V, (∀ e: V, (∀ y, ¬ μ y e) → μ e I) ∧
      (∀ x: V, μ x I → ∀ x' : V, (∀ z, μ z x' ↔ z = x ∨ μ z x) → μ x' I) := by
  have h := (agree μ Fin.elim0 nilE _).mp (hZF Axiom.infinity ZermeloFraenkel.axiom_of_infinity)
  unfold Axiom.infinity at h
  rw [ev_exs] at h
  obtain ⟨I,hI⟩ := h
  rw [ev_and] at hI
  refine ⟨I,?_,?_⟩
  · intro e he
    have h1 := hI.1
    rw [ev_all] at h1
    have h1e := h1 e
    rw [ev_imp, ev_isEmpty, ev_mem_op] at h1e
    exact h1e he
  · intro x hx x' hx'
    have h2 := hI.2
    rw [ev_ballMem] at h2
    have h2x := h2 x hx
    rw [ev_all] at h2x
    have h2x' := h2x x'
    rw [ev_imp, ev_isSucc, ev_mem_op] at h2x'
    exact h2x' hx'

lemma zf_sep {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ)
    (φ: PredN 1) (ε: ℕ → V) (x: V) :
    ∃ y : V, ∀ z : V, μ z y ↔ μ z x ∧ ev μ ![z] ε φ := by
  simp only [← agree] at *
  exact C14Cert.zf_sep hZF φ ε x

lemma zf_rep {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ)
    (φ: PredN 2) (ε: ℕ → V)
    (hfunc: ∀ x : V, ∃! y : V, ev μ ![x,y] ε φ) (X: V) :
    ∃ Y : V, ∀ y : V, μ y Y ↔ ∃ x : V, μ x X ∧ ev μ ![x,y] ε φ := by
  simp only [← agree] at *
  exact Stages.zf_rep hZF φ ε hfunc X

lemma no_two_cycle {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ) {x y: V}
    (hxy: μ x y) : ¬ μ y x := by
  obtain ⟨d,hd⟩ := zf_pair hZF x y
  obtain ⟨m,hmd,hmMin⟩ := zf_found hZF d ⟨x,(hd x).mpr (Or.inl rfl)⟩
  rcases (hd m).mp hmd with rfl | rfl
  · exact hmMin y ((hd y).mpr (Or.inr rfl))
  · exact False.elim (hmMin x ((hd x).mpr (Or.inl rfl)) hxy)

lemma kpair_exists {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ) (x y: V) :
    ∃ p : V, ev μ ![p,x,y] nilE kpF := by
  simp only [← agree] at *
  exact C14Cert.kpair_exists hZF x y

lemma kpair_inj {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ) {p a₁ b₁ a₂ b₂: V}
    (h1: ev μ ![p,a₁,b₁] nilE kpF)
    (h2: ev μ ![p,a₂,b₂] nilE kpF) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  simp only [← agree] at *
  exact C14Cert.kpair_inj hZF h1 h2

def isInω : Sent 1 :=
  ∀¹ ((bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE ▹ SetTheory.IsInductive.dfn) 🡒
      op memOp ![#1,#0])

lemma ev_isInω {V: Type} {μ: V → V → Prop} (x: V) :
    ev μ ![x] nilE isInω ↔
      ∀ J : V, ((∀ e, (∀ y, ¬ μ y e) → μ e J) ∧
        (∀ u, μ u J → ∀ u', (∀ z, μ z u' ↔ z = u ∨ μ z u) → μ u' J)) → μ x J := by
  unfold isInω
  rw [ev_all]
  refine forall_congr' fun J => ?_
  rw [ev_imp, ev_rew, ev_mem_op]
  refine imp_congr ?_ Iff.rfl
  have hJ : (fun i: Fin 1 => tv (J :> ![x]) nilE
      (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE #i)) = ![J] := by
    funext i; fin_cases i; rfl
  have hJε : (fun z: Empty => tv (J :> ![x]) nilE
      (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE &z)) = nilE := by
    exact uniq _ _
  rw [hJ, hJε]
  unfold SetTheory.IsInductive.dfn
  rw [ev_and]
  refine and_congr ?_ ?_
  · rw [ev_all]
    refine forall_congr' fun e => ?_
    rw [ev_imp, ev_isEmpty, ev_mem_op]; rfl
  · rw [ev_ballMem]
    refine forall_congr' fun u => imp_congr Iff.rfl ?_
    rw [ev_all]
    refine forall_congr' fun u' => ?_
    rw [ev_imp, ev_isSucc, ev_mem_op]; rfl

lemma exists_omega {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ) :
    ∃ ωV : V,
      (∀ x: V, μ x ωV ↔ ev μ ![x] nilE isInω) ∧
      (∀ e: V, (∀ y, ¬ μ y e) → μ e ωV) ∧
      (∀ u: V, μ u ωV → ∀ u' : V, (∀ z, μ z u' ↔ z = u ∨ μ z u) → μ u' ωV) ∧
      (∀ J: V, (∀ e, (∀ y, ¬ μ y e) → μ e J) →
        (∀ u, μ u J → ∀ u', (∀ z, μ z u' ↔ z = u ∨ μ z u) → μ u' J) →
        ∀ x : V, μ x ωV → μ x J) := by
  obtain ⟨eV,_⟩ := zf_empty hZF
  obtain ⟨I₀,hI₀_emp,hI₀_succ⟩ := zf_inf hZF
  obtain ⟨ωV,hωV⟩ := zf_sep hZF (Rew.emb ▹ isInω) (fun _ => eV) I₀
  have hemb : ∀ x : V, ev μ ![x] (fun _: ℕ => eV) (Rew.emb ▹ isInω) ↔ ev μ ![x] nilE isInω := by
    intro x
    rw [ev_rew]
    refine ev_congr μ isInω (funext fun i => by fin_cases i; rfl) (uniq _ _)
  have hω_iff : ∀ x : V, μ x ωV ↔ ev μ ![x] nilE isInω := by
    intro x
    rw [hωV, hemb]
    exact ⟨fun h => h.2, fun h => ⟨(ev_isInω x).mp h I₀ ⟨hI₀_emp,hI₀_succ⟩, h⟩⟩
  refine ⟨ωV,hω_iff,?_,?_,?_⟩
  · intro e he; exact (hω_iff e).mpr ((ev_isInω e).mpr fun J hJ => hJ.1 e he)
  · intro u hu u' hu'
    exact (hω_iff u').mpr ((ev_isInω u').mpr fun J hJ => hJ.2 u ((ev_isInω u).mp ((hω_iff u).mp hu) J hJ) u' hu')
  · intro J hJ1 hJ2 x hx
    exact (ev_isInω x).mp ((hω_iff x).mp hx) J ⟨hJ1,hJ2⟩

lemma stage_sup {V: Type} {μ: V → V → Prop} {S: V → Prop}
    (hTransS: ∀ X, S X → ∀ u v, μ v X → μ u v → μ u X)
    (hTrichS: ∀ X Y, S X → S Y → X = Y ∨ μ X Y ∨ μ Y X)
    {X Y: V} (hX: S X) (hY: S Y) :
    ∃ Z : V, (Z = X ∨ Z = Y) ∧ S Z ∧ (∀ u, μ u X → μ u Z) ∧ (∀ u, μ u Y → μ u Z) := by
  rcases hTrichS X Y hX hY with rfl | hXY | hYX
  · exact ⟨X,Or.inl rfl,hX,fun _ h => h,fun _ h => h⟩
  · exact ⟨Y,Or.inr rfl,hY,fun u hu => hTransS Y hY u X hXY hu,fun _ h => h⟩
  · exact ⟨X,Or.inl rfl,hX,fun _ h => h,fun u hu => hTransS X hX u Y hYX hu⟩

lemma stage_sup_fin {V: Type} {μ: V → V → Prop} {S: V → Prop}
    (hTransS: ∀ X, S X → ∀ u v, μ v X → μ u v → μ u X)
    (hTrichS: ∀ X Y, S X → S Y → X = Y ∨ μ X Y ∨ μ Y X)
    {C: V} (hCS: ∀ X, μ X C → S X) {X₀: V} (hX₀C: μ X₀ C) :
    ∀ {m: ℕ} (q: Fin m → V), (∀ i: Fin m, ∃ Z, μ Z C ∧ μ (q i) Z) →
      ∃ Z : V, μ Z C ∧ ∀ i : Fin m, μ (q i) Z
  | 0, _, _ => ⟨X₀,hX₀C,fun i => i.elim0⟩
  | m + 1, q, hq => by
    obtain ⟨Z₁,hZ₁C,hZ₁⟩ := stage_sup_fin hTransS hTrichS hCS hX₀C
      (fun i: Fin m => q i.succ) (fun i => hq i.succ)
    obtain ⟨Z₀,hZ₀C,hq0⟩ := hq 0
    obtain ⟨Z,hZeq,_,hsub0,hsub1⟩ := stage_sup hTransS hTrichS (hCS Z₀ hZ₀C) (hCS Z₁ hZ₁C)
    refine ⟨Z,?_,fun i => ?_⟩
    · rcases hZeq with rfl | rfl <;> assumption
    · cases i using Fin.cases with
      | zero => exact hsub0 (q 0) hq0
      | succ j => exact hsub1 (q j.succ) (hZ₁ j)

def scottLeast {ξ: Type} (Φ: FormN ξ 2) : FormN ξ 2 :=
  let ΦW : FormN ξ 3 := bindV ![#1,#0] (fun x => &x) ▹ Φ
  let ΦE : FormN ξ 3 := bindV ![#1,#0] (fun x => &x) ▹ Φ
  let isEmp1 : FormN ξ 2 := bindV ![#1] nilE ▹ isEmpty
  (Φ ⋏ ballMem #1 (∼ΦW)) ⋎ ((∼(∃¹ ΦE)) ⋏ isEmp1)

lemma ev_scottLeast {V: Type} {μ: V → V → Prop} {ξ: Type}
    (Φ: FormN ξ 2) (ε: ξ → V) (X Z: V) :
    ev μ ![X,Z] ε (scottLeast Φ) ↔
      (ev μ ![X,Z] ε Φ ∧ ∀ W: V, μ W Z → ¬ ev μ ![X,W] ε Φ) ∨
      ((¬ ∃ W: V, ev μ ![X,W] ε Φ) ∧ ∀ y : V, ¬ μ y Z) := by
  unfold scottLeast
  rw [ev_or, ev_and, ev_and, ev_ballMem, ev_neg, ev_exs, ev_rew]
  have hEmp : ev μ ![X,Z] ε (bindV ![#1] nilE ▹ isEmpty) ↔ ∀ y : V, ¬ μ y Z := by
    rw [ev_rew]
    refine (ev_congr _ _ (show _ = ![Z] from ?_) (uniq _ nilE)).trans ?_
    · funext i; fin_cases i; rfl

    unfold isEmpty
    rw [ev_all]
    refine forall_congr' fun y => ?_
    rw [ev_neg, ev_mem_op]; rfl
  refine or_congr (and_congr Iff.rfl (forall_congr' fun W => imp_congr Iff.rfl ?_))
    (and_congr (not_congr (exists_congr fun W => ?_)) ?_)
  · rw [ev_neg, ev_rew]
    refine not_congr (ev_congr μ Φ (funext fun i => by fin_cases i <;> rfl) (funext fun x => rfl))
  · rw [ev_rew]
    exact ev_congr μ Φ (funext fun i => by fin_cases i <;> rfl) (funext fun x => rfl)
  · exact (ev_rew μ ![X,Z] ε (bindV ![#1] nilE) isEmpty).symm.trans hEmp

lemma scottLeast_unique {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ) {S: V → Prop}
    (hTransS: ∀ X, S X → ∀ u v, μ v X → μ u v → μ u X)
    (hTrichS: ∀ X Y, S X → S Y → X = Y ∨ μ X Y ∨ μ Y X)
    (Φ: PredN 2) (ε: ℕ → V)
    (hΦS: ∀ X Z : V, ev μ ![X,Z] ε Φ → S Z) (X: V) :
    (∃! Z: V, ev μ ![X,Z] ε (scottLeast Φ)) ∧
    ((∃ Z₀: V, ev μ ![X,Z₀] ε Φ) →
      ∀ Z : V, ev μ ![X,Z] ε (scottLeast Φ) → ev μ ![X,Z] ε Φ) := by
  have hExt := zf_ext hZF
  have hFound := zf_found hZF
  by_cases hex : ∃ Z₀ : V, ev μ ![X,Z₀] ε Φ
  · obtain ⟨Z₀,hZ₀⟩ := hex
    let K : ℕ := Φ.fvSup
    let ε' : ℕ → V := fun j => if j = K then X else ε j
    let ΦX : PredN 1 := bindV ![&K,#0] (fun j => &j) ▹ Φ
    have hΦX : ∀ W : V, ev μ ![W] ε' ΦX ↔ ev μ ![X,W] ε Φ := by
      intro W
      dsimp only [ΦX]
      rw [ev_rew]
      have he1 : (fun i: Fin 2 => tv ![W] ε' (bindV ![&K,#0] (fun j => &j) #i)) = ![X,W] := by
        funext i; fin_cases i
        · exact if_pos rfl
        · rfl
      rw [he1]
      refine ev_congr_fv μ Φ ![X,W] _ ε fun j hj => ?_
      exact if_neg (ne_of_lt (lt_fvSup_of_mem hj))
    obtain ⟨B,hB⟩ := zf_sep hZF ΦX ε' Z₀
    have hB_iff : ∀ W : V, μ W B ↔ μ W Z₀ ∧ ev μ ![X,W] ε Φ := by
      intro W; rw [hB, hΦX]
    have hMin : ∃ Z : V, ev μ ![X,Z] ε Φ ∧ ∀ W : V, μ W Z → ¬ ev μ ![X,W] ε Φ := by
      by_cases hBne : ∃ W, μ W B
      · obtain ⟨Z,hZB,hZmin⟩ := hFound B hBne
        obtain ⟨hZZ₀,hZΦ⟩ := (hB_iff Z).mp hZB
        refine ⟨Z,hZΦ,fun W hWZ hWΦ => ?_⟩
        have hWZ₀ : μ W Z₀ := hTransS Z₀ (hΦS X Z₀ hZ₀) W Z hZZ₀ hWZ
        exact hZmin W ((hB_iff W).mpr ⟨hWZ₀,hWΦ⟩) hWZ
      · refine ⟨Z₀, hZ₀, fun W hWZ₀ hWΦ => hBne ⟨W, (hB_iff W).mpr ⟨hWZ₀,hWΦ⟩⟩⟩
    obtain ⟨Z,hZΦ,hZmin⟩ := hMin
    have hZls : ev μ ![X,Z] ε (scottLeast Φ) :=
      (ev_scottLeast Φ ε X Z).mpr (Or.inl ⟨hZΦ,hZmin⟩)
    refine ⟨⟨Z,hZls,fun Z' hZ' => ?_⟩, fun _ Z' hZ' => ?_⟩
    · rcases (ev_scottLeast Φ ε X Z').mp hZ' with ⟨hZ'Φ,hZ'min⟩ | ⟨hno,_⟩
      · rcases hTrichS Z' Z (hΦS X Z' hZ'Φ) (hΦS X Z hZΦ) with rfl | h1 | h2
        · rfl
        · exact False.elim (hZmin Z' h1 hZ'Φ)
        · exact False.elim (hZ'min Z h2 hZΦ)
      · exact False.elim (hno ⟨Z₀,hZ₀⟩)
    · rcases (ev_scottLeast Φ ε X Z').mp hZ' with ⟨hZ'Φ,_⟩ | ⟨hno,_⟩
      · exact hZ'Φ
      · exact False.elim (hno ⟨Z₀,hZ₀⟩)
  · obtain ⟨eV,heV⟩ := zf_empty hZF
    refine ⟨⟨eV, (ev_scottLeast Φ ε X eV).mpr (Or.inr ⟨hex,heV⟩), fun Z' hZ' => ?_⟩,
      fun h => False.elim (hex h)⟩
    rcases (ev_scottLeast Φ ε X Z').mp hZ' with ⟨hZ'Φ,_⟩ | ⟨_,hZ'emp⟩
    · exact False.elim (hex ⟨Z',hZ'Φ⟩)
    · exact (hExt Z' eV).mpr fun w => ⟨fun h => False.elim (hZ'emp w h),fun h => False.elim (heV w h)⟩

lemma exists_closed_stage {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ)
    (φS: Sent 1)
    (hTransS: ∀ X, ev μ ![X] nilE φS → ∀ u v, μ v X → μ u v → μ u X)
    (hTrichS: ∀ X Y, ev μ ![X] nilE φS → ev μ ![Y] nilE φS → X = Y ∨ μ X Y ∨ μ Y X)
    (hUnionS: ∀ C, (∀ X, μ X C → ev μ ![X] nilE φS) →
      ∃ U, ev μ ![U] nilE φS ∧ ∀ z, μ z U ↔ ∃ X, μ X C ∧ μ z X) :
    let S : V → Prop := fun X => ev μ ![X] nilE φS
    let P : V → Prop := fun x => ∃ X, S X ∧ μ x X
    ∀ (m: ℕ) (χ: PredN (m + 1)) (ε: ℕ → {x // P x}) (X: V) (hSX: S X),
      ∃ Z : V, S Z ∧ (∀ u, μ u X → μ u Z) ∧
        ∀ a : Fin m → {x // μ x X},
          (∃ d: {x // P x}, ev (fun x y: {x // P x} => μ x.1 y.1)
            (d :> fun i => ⟨(a i).1, ⟨X,hSX,(a i).2⟩⟩) ε χ) →
          ∃ d : {x // μ x Z}, ∃ hZ : S Z,
            ev (fun x y: {x // P x} => μ x.1 y.1)
              (⟨d.1, ⟨Z,hZ,d.2⟩⟩ :> fun i => ⟨(a i).1, ⟨X,hSX,(a i).2⟩⟩) ε χ := by
  intro S P m
  let φP : Sent 1 :=
    ∃¹ ((bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE ▹ φS) ⋏
        op memOp ![#1,#0])
  have hφP : ∀ x : V, P x ↔ ev μ ![x] nilE φP := by
    intro x
    dsimp only [φP, P, S]
    rw [ev_exs]
    refine exists_congr fun W => ?_
    rw [ev_and, ev_rew, ev_mem_op]
    have he1 : (fun i: Fin 1 => tv (W :> ![x]) nilE
        (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE #i)) = ![W] := by
      funext i; fin_cases i; rfl
    have hε1 : (fun w: Empty => tv (W :> ![x]) nilE
        (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE &w)) = nilE := by
      exact uniq _ _
    rw [he1, hε1]; rfl
  let memP : {x // P x} → {x // P x} → Prop := fun a b => μ a.1 b.1
  induction m with
  | zero =>
    intro χ ε X hSX
    by_cases hex : ∃ d : {x // P x}, ev memP (d :> fun i: Fin 0 => i.elim0) ε χ
    · obtain ⟨d,hd⟩ := hex
      obtain ⟨W,hSW,hdW⟩ := d.2
      obtain ⟨Z,_,hSZ,hXZ,hWZ⟩ := stage_sup hTransS hTrichS hSX hSW
      refine ⟨Z, hSZ, hXZ, fun a _ => ⟨⟨d.1,hWZ d.1 hdW⟩, hSZ, ?_⟩⟩
      refine (ev_congr memP χ ?_ rfl).mp hd
      funext i
      cases i using Fin.cases with
      | zero => exact Subtype.ext rfl
      | succ j => exact j.elim0
    · refine ⟨X,hSX,fun _ h => h,fun a h => False.elim (hex ?_)⟩
      obtain ⟨d,hd⟩ := h
      refine ⟨d,(ev_congr memP χ ?_ rfl).mp hd⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact j.elim0
  | succ m ih =>
    intro χ ε X hSX
    let K : ℕ := χ.fvSup
    let ε' : ℕ → V := fun j => if j = K then X else (ε j).1
    let relChi : PredN ((2 + m) + 1) :=
      bindV (#0 :> #((finSuccN (0: Fin 2) m).succ) :>
        fun i : Fin m => #((finCastL 2 i).succ)) (fun j => &j) ▹ relativize φP χ
    let body : PredN (2 + m) :=
      (∃¹ (pAt0 φP ⋏ relChi)) 🡒
        bexsMem (#(finSuccN (1: Fin 2) m)) (pAt0 φP ⋏ relChi)
    let φGood : PredN 2 :=
      (bindV ![#1] nilE ▹ φS) ⋏
        ((bindV ![&K,#1] nilE ▹ isSubsetOf) ⋏
          ballMemFvar K m body)
    have hGood_iff : ∀ u Z : V, ev μ ![u,Z] ε' φGood ↔
        S Z ∧ (∀ w, μ w X → μ w Z) ∧
        ∀ a : Fin m → V, (∀ i, μ (a i) X) →
          (∃ d: V, P d ∧ ev μ (d :> u :> a) (fun j => (ε j).1) (relativize φP χ)) →
          (∃ d: V, μ d Z ∧ P d ∧ ev μ (d :> u :> a) (fun j => (ε j).1) (relativize φP χ)) := by
      intro u Z
      dsimp only [φGood]
      rw [ev_and, ev_and, ev_rew, ev_rew, ev_ballMemFvar]
      have hS1 : ev μ (fun i => tv ![u,Z] ε' (bindV ![#1] nilE #i))
          (fun w => tv ![u,Z] ε' (bindV ![#1] nilE &w)) φS ↔ S Z := by
        exact ev_congr μ φS (funext fun i => by fin_cases i; rfl) (uniq _ _)
      have hSub1 : ev μ (fun i => tv ![u,Z] ε' (bindV ![&K,#1] nilE #i))
          (fun w => tv ![u,Z] ε' (bindV ![&K,#1] nilE &w)) isSubsetOf ↔
          ∀ w, μ w X → μ w Z := by
        have he1 : (fun i: Fin 2 => tv ![u,Z] ε' (bindV ![&K,#1] nilE #i)) = ![X,Z] := by
          funext i; fin_cases i
          · exact if_pos rfl
          · rfl
        have hε1 : (fun w: Empty => tv ![u,Z] ε' (bindV ![&K,#1] nilE &w)) = nilE := by
          exact uniq _ _
        rw [he1, hε1]
        unfold isSubsetOf
        rw [ev_ballMem]
        refine forall_congr' fun w => imp_congr Iff.rfl ?_
        rw [ev_mem_op]; rfl
      rw [hS1, hSub1]
      refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun a => ?_))
      have hεK : ε' K = X := if_pos rfl
      rw [hεK]
      refine imp_congr Iff.rfl ?_
      dsimp only [body]
      rw [ev_imp, ev_exs, ev_bexsMem]
      have hZslot : tv (vecPrepend a ![u,Z]) ε' (#(finSuccN (1: Fin 2) m)) = Z := by
        change vecPrepend a ![u,Z] (finSuccN (1: Fin 2) m) = Z
        exact vecPrepend_finSuccN (1: Fin 2) a ![u,Z]
      rw [hZslot]
      have hInner : ∀ d : V,
          ev μ (d :> vecPrepend a ![u,Z]) ε' (pAt0 φP ⋏ relChi) ↔
            P d ∧ ev μ (d :> u :> a) (fun j => (ε j).1) (relativize φP χ) := by
        intro d
        rw [ev_and, ev_pAt0 μ φP P hφP]
        refine and_congr Iff.rfl ?_
        dsimp only [relChi]
        rw [ev_rew]
        have hev : (fun i: Fin (m + 2) =>
            tv (d :> vecPrepend a ![u,Z]) ε'
              (bindV (#0 :> #((finSuccN (0: Fin 2) m).succ) :>
                fun j : Fin m => #((finCastL 2 j).succ)) (fun j => &j) #i)) =
            (d :> u :> a) := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i1 =>
            cases i1 using Fin.cases with
            | zero =>
              change vecPrepend a ![u,Z] (finSuccN (0: Fin 2) m) = u
              exact vecPrepend_finSuccN (0: Fin 2) a ![u,Z]
            | succ j =>
              change vecPrepend a ![u,Z] (finCastL 2 j) = a j
              exact vecPrepend_finCastL 2 a ![u,Z] j
        have hεv : (fun j: ℕ =>
            tv (d :> vecPrepend a ![u,Z]) ε'
              (bindV (#0 :> #((finSuccN (0: Fin 2) m).succ) :>
                fun j : Fin m => #((finCastL 2 j).succ)) (fun j => &j) &j)) = ε' := by
          funext j; rfl
        rw [hev, hεv]
        exact ev_relativize_congr_fv μ φP P hφP χ (d :> u :> a) ε' (fun j => (ε j).1)
          fun j hj => if_neg (ne_of_lt (lt_fvSup_of_mem hj))
      exact imp_congr (exists_congr fun d => hInner d)
        (exists_congr fun d => and_congr Iff.rfl (hInner d))
    have hΦS : ∀ u Z : V, ev μ ![u,Z] ε' φGood → S Z := fun u Z h => ((hGood_iff u Z).mp h).1
    have hFunc : ∀ u : V, ∃! Z : V, ev μ ![u,Z] ε' (scottLeast φGood) :=
      fun u => (scottLeast_unique hZF hTransS hTrichS φGood ε' hΦS u).1
    obtain ⟨C,hC⟩ := zf_rep hZF (scottLeast φGood) ε' hFunc X
    have hGood_of_mem : ∀ u : V, μ u X → ∃ Z₀ : V, ev μ ![u,Z₀] ε' φGood := by
      intro u huX
      have huP : P u := ⟨X,hSX,huX⟩
      let ε_u : ℕ → {x // P x} := fun j => if j = K then ⟨u,huP⟩ else ε j
      let χ_u : PredN (m + 1) :=
        bindV (#0 :> (&K: TermN ℕ (m + 1)) :> fun i : Fin m => #(i.succ)) (fun j => &j) ▹ χ
      obtain ⟨Z₀,hSZ₀,hXZ₀,hWit₀⟩ := ih χ_u ε_u X hSX
      refine ⟨Z₀, (hGood_iff u Z₀).mpr ⟨hSZ₀, hXZ₀, fun a haX ⟨d,hdP,hdRel⟩ => ?_⟩⟩
      let aX : Fin m → {x // μ x X} := fun i => ⟨a i,haX i⟩
      have hvec1 : (fun i: Fin (m + 2) =>
          ((⟨d,hdP⟩ :> ⟨u,huP⟩ :> fun j: Fin m => ⟨a j, ⟨X,hSX,haX j⟩⟩ : Fin (m + 2) → {x // P x}) i).1) =
          (d :> u :> a) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i1 => cases i1 using Fin.cases <;> rfl
      rw [← hvec1] at hdRel
      have hdP_eval := (ev_relativize μ φP P hφP _ ε χ).mp hdRel
      have hχu_iff : ∀ d' : {x // P x},
          ev memP (d' :> fun j: Fin m => ⟨(aX j).1, ⟨X,hSX,(aX j).2⟩⟩) ε_u χ_u ↔
          ev memP (d' :> ⟨u,huP⟩ :> fun j: Fin m => ⟨a j, ⟨X,hSX,haX j⟩⟩) ε χ := by
        intro d'
        dsimp only [χ_u]
        rw [ev_rew]
        have he1 : (fun i: Fin (m + 2) =>
            tv (d' :> fun j: Fin m => ⟨(aX j).1, ⟨X,hSX,(aX j).2⟩⟩) ε_u
              (bindV (#0 :> (&K: TermN ℕ (m + 1)) :> fun j : Fin m => #(j.succ)) (fun j => &j) #i)) =
            (d' :> ⟨u,huP⟩ :> fun j: Fin m => ⟨a j, ⟨X,hSX,haX j⟩⟩) := by
          funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ i1 =>
            cases i1 using Fin.cases with
            | zero => exact if_pos rfl
            | succ j => rfl
        have hε1 : (fun j: ℕ =>
            tv (d' :> fun j: Fin m => ⟨(aX j).1, ⟨X,hSX,(aX j).2⟩⟩) ε_u
              (bindV (#0 :> (&K: TermN ℕ (m + 1)) :> fun j : Fin m => #(j.succ)) (fun j => &j) &j)) = ε_u := by
          funext j; rfl
        rw [he1, hε1]
        exact ev_congr_fv memP χ _ ε_u ε fun j hj => if_neg (ne_of_lt (lt_fvSup_of_mem hj))
      obtain ⟨dZ,hSZ₀',hdZ⟩ := hWit₀ aX ⟨⟨d,hdP⟩, (hχu_iff ⟨d,hdP⟩).mpr hdP_eval⟩
      have hdZ_eval := (hχu_iff ⟨dZ.1, ⟨Z₀,hSZ₀',dZ.2⟩⟩).mp hdZ
      have hdZ_rel := (ev_relativize μ φP P hφP _ ε χ).mpr hdZ_eval
      have hvec2 : (fun i: Fin (m + 2) =>
          ((⟨dZ.1, ⟨Z₀,hSZ₀',dZ.2⟩⟩ :> ⟨u,huP⟩ :> fun j: Fin m => ⟨a j, ⟨X,hSX,haX j⟩⟩ : Fin (m + 2) → {x // P x}) i).1) =
          (dZ.1 :> u :> a) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i1 => cases i1 using Fin.cases <;> rfl
      rw [hvec2] at hdZ_rel
      exact ⟨dZ.1, dZ.2, ⟨Z₀,hSZ₀',dZ.2⟩, hdZ_rel⟩
    obtain ⟨sX,hsX⟩ := zf_pair hZF X X
    obtain ⟨dCX,hdCX⟩ := zf_pair hZF sX C
    obtain ⟨C',hC'⟩ := zf_union hZF dCX
    have hC'_iff : ∀ W : V, μ W C' ↔ W = X ∨ μ W C := by
      intro W
      rw [hC']
      constructor
      · rintro ⟨B,hBd,hWB⟩
        rcases (hdCX B).mp hBd with rfl | rfl
        · rcases (hsX W).mp hWB with rfl | rfl <;> exact Or.inl rfl
        · exact Or.inr hWB
      · rintro (rfl | hWC)
        · exact ⟨sX,(hdCX sX).mpr (Or.inl rfl),(hsX _).mpr (Or.inl rfl)⟩
        · exact ⟨C,(hdCX C).mpr (Or.inr rfl),hWC⟩
    have hC'S : ∀ W : V, μ W C' → S W := by
      intro W hWC'
      rcases (hC'_iff W).mp hWC' with rfl | hWC
      · exact hSX
      · obtain ⟨u,huX,hls⟩ := (hC W).mp hWC
        exact hΦS u W ((scottLeast_unique hZF hTransS hTrichS φGood ε' hΦS u).2 (hGood_of_mem u huX) W hls)
    obtain ⟨U,hSU,hU⟩ := hUnionS C' hC'S
    refine ⟨U, hSU, fun w hwX => (hU w).mpr ⟨X,(hC'_iff X).mpr (Or.inl rfl),hwX⟩, fun a ⟨d,hd⟩ => ?_⟩
    obtain ⟨Zu,hZu_ls,_⟩ := hFunc (a 0).1
    have hZuC : μ Zu C := (hC Zu).mpr ⟨(a 0).1,(a 0).2,hZu_ls⟩
    have hZuGood : ev μ ![(a 0).1,Zu] ε' φGood :=
      (scottLeast_unique hZF hTransS hTrichS φGood ε' hΦS (a 0).1).2
        (hGood_of_mem (a 0).1 (a 0).2) Zu hZu_ls
    obtain ⟨_,_,hZuWit⟩ := (hGood_iff (a 0).1 Zu).mp hZuGood
    have hdRel := (ev_relativize μ φP P hφP _ ε χ).mpr hd
    have hvec1 : (fun i: Fin (m + 2) =>
        ((d :> fun j: Fin (m + 1) => ⟨(a j).1, ⟨X,hSX,(a j).2⟩⟩ : Fin (m + 2) → {x // P x}) i).1) =
        (d.1 :> (a 0).1 :> fun j : Fin m => (a j.succ).1) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i1 => cases i1 using Fin.cases <;> rfl
    rw [hvec1] at hdRel
    obtain ⟨d',hd'Zu,hd'P,hd'Rel⟩ := hZuWit (fun j => (a j.succ).1) (fun j => (a j.succ).2) ⟨d.1,d.2,hdRel⟩
    have hd'U : μ d' U := (hU d').mpr ⟨Zu,(hC'_iff Zu).mpr (Or.inr hZuC),hd'Zu⟩
    refine ⟨⟨d',hd'U⟩, hSU, ?_⟩
    have hvec2 : (fun i: Fin (m + 2) =>
        ((⟨d', ⟨U,hSU,hd'U⟩⟩ :> fun j: Fin (m + 1) => ⟨(a j).1, ⟨X,hSX,(a j).2⟩⟩ : Fin (m + 2) → {x // P x}) i).1) =
        (d' :> (a 0).1 :> fun j : Fin m => (a j.succ).1) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i1 => cases i1 using Fin.cases <;> rfl
    rw [← hvec2] at hd'Rel
    exact (ev_relativize μ φP P hφP _ ε χ).mp hd'Rel

def witnessList : {m: ℕ} → Sent m → List (Σ k: ℕ, Sent (k + 1))
  | _, Semiformula.verum => []
  | _, Semiformula.falsum => []
  | _, Semiformula.rel _ _ => []
  | _, Semiformula.nrel _ _ => []
  | _, Semiformula.and φ₁ φ₂ => witnessList φ₁ ++ witnessList φ₂
  | _, Semiformula.or φ₁ φ₂ => witnessList φ₁ ++ witnessList φ₂
  | k, Semiformula.all φ => ⟨k,∼φ⟩ :: witnessList φ
  | k, Semiformula.exs φ => ⟨k,φ⟩ :: witnessList φ

def closedOne (φP: Sent 1) {m: ℕ} (χ: Sent (m + 1)) :
    Sent 2 :=
  let relChi : Sent ((2 + m) + 1) :=
    bindV (#0 :> fun i: Fin m => #((finCastL 2 i).succ)) nilE ▹ relativize φP χ
  ballMemMany (0: Fin 2) m
    ((∃¹ (pAt0 φP ⋏ relChi)) 🡒
      bexsMem (#(finSuccN (1: Fin 2) m)) (pAt0 φP ⋏ relChi))

def closedAll (φP: Sent 1) :
    List (Σ k: ℕ, Sent (k + 1)) → Sent 2
  | [] => ⊤
  | ⟨_,χ⟩ :: rest => closedOne φP χ ⋏ closedAll φP rest

lemma ev_closedOne {V: Type} {μ: V → V → Prop} (φS: Sent 1)
    (φP: Sent 1)
    (hφP: ∀ x : V, (∃ W, ev μ ![W] nilE φS ∧ μ x W) ↔ ev μ ![x] nilE φP)
    {m: ℕ} (χ: Sent (m + 1)) (X Y: V) (hSX: ev μ ![X] nilE φS)
    (hSY: ev μ ![Y] nilE φS) :
    ev μ ![X,Y] nilE (closedOne φP χ) ↔
      ∀ a : Fin m → {x // μ x X},
        (∃ d: {x // ∃ W, ev μ ![W] nilE φS ∧ μ x W},
          ev (fun u v: {x // ∃ W, ev μ ![W] nilE φS ∧ μ x W} => μ u.1 v.1)
            (d :> fun i => ⟨(a i).1, ⟨X,hSX,(a i).2⟩⟩) nilE χ) →
        ∃ d : {x // μ x Y},
          ev (fun u v: {x // ∃ W, ev μ ![W] nilE φS ∧ μ x W} => μ u.1 v.1)
            (⟨d.1, ⟨Y,hSY,d.2⟩⟩ :> fun i => ⟨(a i).1, ⟨X,hSX,(a i).2⟩⟩) nilE χ := by
  let S : V → Prop := fun W => ev μ ![W] nilE φS
  let P : V → Prop := fun x => ∃ W, S W ∧ μ x W
  let memP : {x // P x} → {x // P x} → Prop := fun a b => μ a.1 b.1
  unfold closedOne
  rw [ev_ballMemMany]
  have hInner : ∀ (a: Fin m → V) (ha: ∀ i, μ (a i) X) (d: V),
      ev μ (d :> vecPrepend a ![X,Y]) nilE
        (pAt0 φP ⋏ (bindV (#0 :> fun i: Fin m => #((finCastL 2 i).succ)) nilE ▹ relativize φP χ)) ↔
      ∃ hdP : P d, ev memP (⟨d,hdP⟩ :> fun i => ⟨a i, ⟨X,hSX,ha i⟩⟩) nilE χ := by
    intro a ha d
    rw [ev_and, ev_pAt0 μ φP P hφP, ev_rew]
    have hev : (fun i: Fin (m + 1) =>
        tv (d :> vecPrepend a ![X,Y]) nilE
          (bindV (#0 :> fun j: Fin m => #((finCastL 2 j).succ)) nilE #i)) = (d :> a) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        change vecPrepend a ![X,Y] (finCastL 2 j) = a j
        exact vecPrepend_finCastL 2 a ![X,Y] j
    have hεv : (fun w: Empty =>
        tv (d :> vecPrepend a ![X,Y]) nilE
          (bindV (#0 :> fun j: Fin m => #((finCastL 2 j).succ)) nilE &w)) = nilE := by
      exact uniq _ _
    rw [hev, hεv]
    constructor
    · rintro ⟨hdP,hrel⟩
      refine ⟨hdP,?_⟩
      have hvec : (fun i: Fin (m + 1) =>
          ((⟨d,hdP⟩ :> fun j: Fin m => ⟨a j, ⟨X,hSX,ha j⟩⟩ : Fin (m + 1) → {x // P x}) i).1) = (d :> a) := by
        funext i; cases i using Fin.cases <;> rfl
      have hεe : (fun w: Empty => (nilE w: {x // P x}).1) = nilE := funext fun w => w.elim
      rw [← hvec, ← hεe] at hrel
      exact (ev_relativize μ φP P hφP _ nilE χ).mp hrel
    · rintro ⟨hdP,hPev⟩
      refine ⟨hdP,?_⟩
      have hvec : (fun i: Fin (m + 1) =>
          ((⟨d,hdP⟩ :> fun j: Fin m => ⟨a j, ⟨X,hSX,ha j⟩⟩ : Fin (m + 1) → {x // P x}) i).1) = (d :> a) := by
        funext i; cases i using Fin.cases <;> rfl
      have hεe : (fun w: Empty => (nilE w: {x // P x}).1) = nilE := funext fun w => w.elim
      rw [← hvec, ← hεe]
      exact (ev_relativize μ φP P hφP _ nilE χ).mpr hPev
  constructor
  · intro h a ⟨d,hd⟩
    have h1 := h (fun i => (a i).1) (fun i => (a i).2)
    rw [ev_imp, ev_exs, ev_bexsMem] at h1
    have hYslot : tv (vecPrepend (fun i => (a i).1) ![X,Y]) nilE (#(finSuccN (1: Fin 2) m)) = Y :=
      vecPrepend_finSuccN (1: Fin 2) (fun i => (a i).1) ![X,Y]
    rw [hYslot] at h1
    obtain ⟨d',hd'Y,hd'in⟩ := h1 ⟨d.1, (hInner (fun i => (a i).1) (fun i => (a i).2) d.1).mpr ⟨d.2,hd⟩⟩
    obtain ⟨_,hd'ev⟩ := (hInner (fun i => (a i).1) (fun i => (a i).2) d').mp hd'in
    exact ⟨⟨d',hd'Y⟩, hd'ev⟩
  · intro h a ha
    rw [ev_imp, ev_exs, ev_bexsMem]
    have hYslot : tv (vecPrepend a ![X,Y]) nilE (#(finSuccN (1: Fin 2) m)) = Y :=
      vecPrepend_finSuccN (1: Fin 2) a ![X,Y]
    rw [hYslot]
    rintro ⟨d,hdin⟩
    obtain ⟨hdP,hdev⟩ := (hInner a ha d).mp hdin
    obtain ⟨d',hd'ev⟩ := h (fun i => ⟨a i,ha i⟩) ⟨⟨d,hdP⟩, hdev⟩
    exact ⟨d'.1, d'.2, (hInner a ha d'.1).mpr ⟨⟨Y,hSY,d'.2⟩, hd'ev⟩⟩

lemma ev_closedAll {V: Type} {μ: V → V → Prop} (φS: Sent 1)
    (φP: Sent 1)
    (hφP: ∀ x : V, (∃ W, ev μ ![W] nilE φS ∧ μ x W) ↔ ev μ ![x] nilE φP)
    (L: List (Σ k: ℕ, Sent (k + 1))) (X Y: V)
    (hSX: ev μ ![X] nilE φS) (hSY: ev μ ![Y] nilE φS) :
    ev μ ![X,Y] nilE (closedAll φP L) ↔
      ∀ p ∈ L, ∀ a : Fin p.1 → {x // μ x X},
        (∃ d: {x // ∃ W, ev μ ![W] nilE φS ∧ μ x W},
          ev (fun u v: {x // ∃ W, ev μ ![W] nilE φS ∧ μ x W} => μ u.1 v.1)
            (d :> fun i => ⟨(a i).1, ⟨X,hSX,(a i).2⟩⟩) nilE p.2) →
        ∃ d : {x // μ x Y},
          ev (fun u v: {x // ∃ W, ev μ ![W] nilE φS ∧ μ x W} => μ u.1 v.1)
            (⟨d.1, ⟨Y,hSY,d.2⟩⟩ :> fun i => ⟨(a i).1, ⟨X,hSX,(a i).2⟩⟩) nilE p.2 := by
  induction L with
  | nil =>
    simp only [closedAll, ev_verum, List.not_mem_nil, false_implies, forall_const]
  | cons hd tl ih =>
    rcases hd with ⟨m,χ⟩
    dsimp only [closedAll]
    rw [ev_and, ev_closedOne φS φP hφP χ X Y hSX hSY, ih]
    constructor
    · rintro ⟨h1,h2⟩ p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · exact h1
      · exact h2 p htl
    · intro h
      exact ⟨h ⟨m,χ⟩ (List.mem_cons_self ..), fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

lemma exists_closedAll_stage {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ)
    (φS: Sent 1) (φP: Sent 1)
    (hφP: ∀ x : V, (∃ W, ev μ ![W] nilE φS ∧ μ x W) ↔ ev μ ![x] nilE φP)
    (hTransS: ∀ X, ev μ ![X] nilE φS → ∀ u v, μ v X → μ u v → μ u X)
    (hTrichS: ∀ X Y, ev μ ![X] nilE φS → ev μ ![Y] nilE φS → X = Y ∨ μ X Y ∨ μ Y X)
    (hUnionS: ∀ C, (∀ X, μ X C → ev μ ![X] nilE φS) →
      ∃ U, ev μ ![U] nilE φS ∧ ∀ z, μ z U ↔ ∃ X, μ X C ∧ μ z X)
    (L: List (Σ k: ℕ, Sent (k + 1))) (X: V) (hSX: ev μ ![X] nilE φS) :
    ∃ Z : V, ev μ ![Z] nilE φS ∧ (∀ u, μ u X → μ u Z) ∧
      ev μ ![X,Z] nilE (closedAll φP L) := by
  let S : V → Prop := fun W => ev μ ![W] nilE φS
  let P : V → Prop := fun x => ∃ W, S W ∧ μ x W
  let memP : {x // P x} → {x // P x} → Prop := fun a b => μ a.1 b.1
  induction L with
  | nil => exact ⟨X,hSX,fun _ h => h,trivial⟩
  | cons hd tl ih =>
    rcases hd with ⟨m,χ⟩
    obtain ⟨Z₁,hSZ₁,hXZ₁,hCl₁⟩ := ih
    have hZ₂_ex : ∃ Z₂ : V, S Z₂ ∧ (∀ u, μ u X → μ u Z₂) ∧
        ev μ ![X,Z₂] nilE (closedOne φP χ) := by
      by_cases hPne : ∃ p0 : V, P p0
      · obtain ⟨p0,hp0⟩ := hPne
        let ε0 : ℕ → {x // P x} := fun _ => ⟨p0,hp0⟩
        obtain ⟨Z₂,hSZ₂,hXZ₂,hWit⟩ :=
          exists_closed_stage hZF φS hTransS hTrichS hUnionS m (Rew.emb ▹ χ) ε0 X hSX
        refine ⟨Z₂, hSZ₂, hXZ₂, (ev_closedOne φS φP hφP χ X Z₂ hSX hSZ₂).mpr fun a ⟨d,hd⟩ => ?_⟩
        have hemb : ∀ d' : {x // P x},
            ev memP (d' :> fun i => ⟨(a i).1, ⟨X,hSX,(a i).2⟩⟩) ε0 (Rew.emb ▹ χ) ↔
            ev memP (d' :> fun i => ⟨(a i).1, ⟨X,hSX,(a i).2⟩⟩) nilE χ := by
          intro d'
          rw [ev_rew]
          exact ev_congr memP χ (funext fun i => rfl) (uniq _ _)
        obtain ⟨dZ,_,hdZ⟩ := hWit a ⟨d,(hemb d).mpr hd⟩
        exact ⟨dZ, (hemb ⟨dZ.1, ⟨Z₂,hSZ₂,dZ.2⟩⟩).mp hdZ⟩
      · refine ⟨X, hSX, fun _ h => h, (ev_closedOne φS φP hφP χ X X hSX hSX).mpr fun _ ⟨d,_⟩ => ?_⟩
        exact False.elim (hPne ⟨d.1,d.2⟩)
    obtain ⟨Z₂,hSZ₂,hXZ₂,hCl₂⟩ := hZ₂_ex
    obtain ⟨Z,_,hSZ,hZ₁Z,hZ₂Z⟩ := stage_sup hTransS hTrichS hSZ₁ hSZ₂
    refine ⟨Z,hSZ,fun u hu => hZ₁Z u (hXZ₁ u hu),?_⟩
    dsimp only [closedAll]
    rw [ev_and, ev_closedOne φS φP hφP χ X Z hSX hSZ, ev_closedAll φS φP hφP tl X Z hSX hSZ]
    refine ⟨fun a h => ?_,fun p hp a h => ?_⟩
    · obtain ⟨d,hd⟩ := (ev_closedOne φS φP hφP χ X Z₂ hSX hSZ₂).mp hCl₂ a h
      exact ⟨⟨d.1,hZ₂Z d.1 d.2⟩, hd⟩
    · obtain ⟨d,hd⟩ := (ev_closedAll φS φP hφP tl X Z₁ hSX hSZ₁).mp hCl₁ p hp a h
      exact ⟨⟨d.1,hZ₁Z d.1 d.2⟩, hd⟩

def isAttempt (φNext: Sent 2) : PredN 2 :=
  let cBase : PredN 2 :=
    ∀¹ ((bindV ![#0] nilE ▹ isEmpty) 🡒
      bexsMem #1 (bindV ![#0,#1,(&0: TermN ℕ 4)] nilE ▹ kpF))
  let cStep : PredN 2 :=
    ballMem #1
      (∀¹ ((bexsMem #2 (bindV ![#0,#2,#1] nilE ▹ kpF)) 🡒
        (∀¹ ((bindV ![#0,#2] nilE ▹ isSucc) 🡒
          (∀¹ ((bindV ![#2,#0] nilE ▹ φNext) 🡒
            bexsMem #4 (bindV ![#0,#2,#1] nilE ▹ kpF)))))))
  let cUniq : PredN 2 :=
    ∀¹ (((op eqOp ![#0,#2]) ⋎
         (op memOp ![#0,#2])) 🡒
      ∀¹ (∀¹ ((bexsMem #3 (bindV ![#0,#3,#2] nilE ▹ kpF)) 🡒
        (bexsMem #3 (bindV ![#0,#3,#1] nilE ▹ kpF)) 🡒
        op eqOp ![#1,#0])))
  cBase ⋏ (cStep ⋏ cUniq)

lemma ev_isAttempt {V: Type} {μ: V → V → Prop} (φNext: Sent 2)
    (X₀ f n: V) :
    ev μ ![f,n] (fun _ => X₀) (isAttempt φNext) ↔
      (∀ e: V, (∀ y, ¬ μ y e) → ∃ p, μ p f ∧ ev μ ![p,e,X₀] nilE kpF) ∧
      (∀ k: V, μ k n → ∀ y : V, (∃ p, μ p f ∧ ev μ ![p,k,y] nilE kpF) →
        ∀ k' : V, (∀ z, μ z k' ↔ z = k ∨ μ z k) →
        ∀ y' : V, ev μ ![y,y'] nilE φNext →
          ∃ p', μ p' f ∧ ev μ ![p',k',y'] nilE kpF) ∧
      (∀ k: V, (k = n ∨ μ k n) → ∀ y₁ y₂ : V,
        (∃ p, μ p f ∧ ev μ ![p,k,y₁] nilE kpF) →
        (∃ p, μ p f ∧ ev μ ![p,k,y₂] nilE kpF) → y₁ = y₂) := by
  unfold isAttempt
  rw [ev_and, ev_and]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [ev_all]
    refine forall_congr' fun e => ?_
    rw [ev_imp, ev_rew, ev_bexsMem]
    refine imp_congr ?_ (exists_congr fun p => and_congr Iff.rfl ?_)
    · have he1 : (fun i: Fin 1 => tv (e :> ![f,n]) (fun _: ℕ => X₀) (bindV ![#0] nilE #i)) = ![e] := by
        funext i; fin_cases i; rfl
      have hε1 : (fun w: Empty => tv (e :> ![f,n]) (fun _: ℕ => X₀) (bindV ![#0] nilE &w)) = nilE := by
        exact uniq _ _
      rw [he1, hε1]
      unfold isEmpty; rw [ev_all]; refine forall_congr' fun y => ?_; rw [ev_neg, ev_mem_op]; rfl
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> rfl) (uniq _ _)
  · rw [ev_ballMem]
    refine forall_congr' fun k => imp_congr Iff.rfl ?_
    rw [ev_all]
    refine forall_congr' fun y => ?_
    rw [ev_imp, ev_bexsMem]
    refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) ?_
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> rfl) (uniq _ _)
    · rw [ev_all]
      refine forall_congr' fun k' => ?_
      rw [ev_imp, ev_rew]
      refine imp_congr ?_ ?_
      · have he1 : (fun i: Fin 2 => tv (k' :> y :> k :> ![f,n]) (fun _: ℕ => X₀)
            (bindV ![#0,#2] nilE #i)) = ![k',k] := by funext i; fin_cases i <;> rfl
        have hε1 : (fun w: Empty => tv (k' :> y :> k :> ![f,n]) (fun _: ℕ => X₀)
            (bindV ![#0,#2] nilE &w)) = nilE := by exact uniq _ _
        rw [he1, hε1]
        unfold isSucc; rw [ev_all]; refine forall_congr' fun z => ?_
        rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_mem_op]; rfl
      · rw [ev_all]
        refine forall_congr' fun y' => ?_
        rw [ev_imp, ev_rew, ev_bexsMem]
        refine imp_congr (ev_congr μ φNext (funext fun i => by fin_cases i <;> rfl) (uniq _ _))
          (exists_congr fun p' => and_congr Iff.rfl ?_)
        rw [ev_rew]
        exact ev_congr μ kpF (funext fun i => by fin_cases i <;> rfl) (uniq _ _)
  · rw [ev_all]
    refine forall_congr' fun k => ?_
    rw [ev_imp, ev_or, ev_eq_op, ev_mem_op]
    refine imp_congr Iff.rfl ?_
    rw [ev_all]; refine forall_congr' fun y₁ => ?_
    rw [ev_all]; refine forall_congr' fun y₂ => ?_
    rw [ev_imp, ev_imp, ev_bexsMem, ev_bexsMem, ev_eq_op]
    refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_)
      (imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl)
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> rfl) (uniq _ _)
    · rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> rfl) (uniq _ _)

def φIter (φNext: Sent 2) : PredN 2 :=
  ∃¹ ((bindV ![#0,#1] (fun j => &j) ▹ isAttempt φNext) ⋏
      bexsMem #0 (bindV ![#0,#2,#3] nilE ▹ kpF))

lemma ev_φIter {V: Type} {μ: V → V → Prop} (φNext: Sent 2)
    (X₀ n y: V) :
    ev μ ![n,y] (fun _ => X₀) (φIter φNext) ↔
      ∃ f : V, ev μ ![f,n] (fun _ => X₀) (isAttempt φNext) ∧
        ∃ p : V, μ p f ∧ ev μ ![p,n,y] nilE kpF := by
  unfold φIter
  rw [ev_exs]
  refine exists_congr fun f => ?_
  rw [ev_and, ev_rew, ev_bexsMem]
  refine and_congr (ev_congr μ (isAttempt φNext) (funext fun i => by fin_cases i <;> rfl) (funext fun _ => rfl))
    (exists_congr fun p => and_congr Iff.rfl ?_)
  rw [ev_rew]
  exact ev_congr μ kpF (funext fun i => by fin_cases i <;> rfl) (uniq _ _)

def φInd (φS: Sent 1) (φNext: Sent 2) :
    PredN 1 :=
  ∃¹ (∃¹ (
    (bindV ![#1,#2] (fun j => &j) ▹ isAttempt φNext) ⋏
    (ballMem #1
      (∃¹ (∃¹ (((op eqOp ![#1,#5]) ⋎
                (op memOp ![#1,#5])) ⋏
               (bindV ![#2,#1,#0] nilE ▹ kpF))))) ⋏
    (bexsMem #1 (bindV ![#0,#3,#1] nilE ▹ kpF)) ⋏
    (bindV ![#0] nilE ▹ φS) ⋏
    (∀¹ ((bindV ![#0,#3] (fun j => &j) ▹ isAttempt φNext) 🡒
      ((bexsMem #0 (bindV ![#0,#4,#2] nilE ▹ kpF)) ⋏
       (∀¹ ((bexsMem #1 (bindV ![#0,#5,#1] nilE ▹ kpF)) 🡒
         op eqOp ![#0,#2])))))))

lemma ev_φInd {V: Type} {μ: V → V → Prop}
    (φS: Sent 1) (φNext: Sent 2) (X₀ n: V) :
    ev μ ![n] (fun _ => X₀) (φInd φS φNext) ↔
      ∃ f y : V,
        ev μ ![f,n] (fun _ => X₀) (isAttempt φNext) ∧
        (∀ p, μ p f → ∃ k w, (k = n ∨ μ k n) ∧ ev μ ![p,k,w] nilE kpF) ∧
        (∃ p, μ p f ∧ ev μ ![p,n,y] nilE kpF) ∧
        ev μ ![y] nilE φS ∧
        (∀ f', ev μ ![f',n] (fun _ => X₀) (isAttempt φNext) →
          (∃ p, μ p f' ∧ ev μ ![p,n,y] nilE kpF) ∧
          (∀ y', (∃ p, μ p f' ∧ ev μ ![p,n,y'] nilE kpF) → y' = y)) := by
  unfold φInd
  rw [ev_exs]; refine exists_congr fun f => ?_
  rw [ev_exs]; refine exists_congr fun y => ?_
  rw [ev_and, ev_and, ev_and, ev_and]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [ev_rew]
    exact ev_congr μ (isAttempt φNext) (funext fun i => by fin_cases i <;> rfl) (funext fun _ => rfl)
  · rw [ev_ballMem]; refine forall_congr' fun p => imp_congr Iff.rfl ?_
    rw [ev_exs]; refine exists_congr fun k => ?_
    rw [ev_exs]; refine exists_congr fun w => ?_
    rw [ev_and, ev_or, ev_eq_op, ev_mem_op, ev_rew]
    exact and_congr Iff.rfl (ev_congr μ kpF (funext fun i => by fin_cases i <;> rfl) (uniq _ _))
  · rw [ev_bexsMem]; refine exists_congr fun p => and_congr Iff.rfl ?_
    rw [ev_rew]
    exact ev_congr μ kpF (funext fun i => by fin_cases i <;> rfl) (uniq _ _)
  · rw [ev_rew]
    exact ev_congr μ φS (funext fun i => by fin_cases i; rfl) (uniq _ _)
  · rw [ev_all]; refine forall_congr' fun f' => ?_
    rw [ev_imp, ev_rew, ev_and]
    refine imp_congr
      (ev_congr μ (isAttempt φNext) (funext fun i => by fin_cases i <;> rfl) (funext fun _ => rfl))
      (and_congr ?_ ?_)
    · rw [ev_bexsMem]; refine exists_congr fun p => and_congr Iff.rfl ?_
      rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> rfl) (uniq _ _)
    · rw [ev_all]; refine forall_congr' fun y' => ?_
      rw [ev_imp, ev_bexsMem, ev_eq_op]
      refine imp_congr (exists_congr fun p => and_congr Iff.rfl ?_) Iff.rfl
      rw [ev_rew]
      exact ev_congr μ kpF (funext fun i => by fin_cases i <;> rfl) (uniq _ _)

lemma iter_omega_chain {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ)
    (φS: Sent 1) (φNext: Sent 2)
    (hNextFunc: ∀ X : V, ∃! Y : V, ev μ ![X,Y] nilE φNext)
    (hNextStage: ∀ X Y : V, ev μ ![X] nilE φS → ev μ ![X,Y] nilE φNext →
      ev μ ![Y] nilE φS)
    (X₀: V) (hX₀: ev μ ![X₀] nilE φS) :
    ∃ C : V, μ X₀ C ∧ (∀ Z: V, μ Z C → ev μ ![Z] nilE φS) ∧
      (∀ Z Y: V, μ Z C → ev μ ![Z,Y] nilE φNext → μ Y C) := by
  have hExt := zf_ext hZF
  obtain ⟨eV,heV⟩ := zf_empty hZF
  obtain ⟨ωV,hω_iff,hω_emp,hω_succ,hω_ind⟩ := exists_omega hZF
  obtain ⟨J,hJ⟩ := zf_sep hZF (φInd φS φNext) (fun _ => X₀) ωV
  have hJ_iff : ∀ n : V, μ n J ↔ μ n ωV ∧ ev μ ![n] (fun _ => X₀) (φInd φS φNext) := hJ
  have hJ_emp : ∀ e : V, (∀ y, ¬ μ y e) → μ e J := by
    intro e he
    refine (hJ_iff e).mpr ⟨hω_emp e he,(ev_φInd φS φNext X₀ e).mpr ?_⟩
    obtain ⟨p0,hp0⟩ := kpair_exists hZF e X₀
    obtain ⟨f0,hf0⟩ := zf_pair hZF p0 p0
    have hf0_iff : ∀ q : V, μ q f0 ↔ q = p0 := fun q => (hf0 q).trans or_self_iff
    have hf0_att : ev μ ![f0,e] (fun _ => X₀) (isAttempt φNext) := by
      rw [ev_isAttempt]
      refine ⟨?_,?_,?_⟩
      · intro e' he'
        have heq : e' = e := (hExt e' e).mpr fun z => ⟨fun h => False.elim (he' z h),fun h => False.elim (he z h)⟩
        subst heq
        exact ⟨p0,(hf0_iff p0).mpr rfl,hp0⟩
      · intro k hk; exact False.elim (he k hk)
      · intro k _ y₁ y₂ ⟨p1,hp1,hk1⟩ ⟨p2,hp2,hk2⟩
        rw [(hf0_iff p1).mp hp1] at hk1
        rw [(hf0_iff p2).mp hp2] at hk2
        exact (kpair_inj hZF hk1 hk2).2
    refine ⟨f0, X₀, hf0_att, ?_, ⟨p0,(hf0_iff p0).mpr rfl,hp0⟩, hX₀, ?_⟩
    · intro p hp
      rw [(hf0_iff p).mp hp]
      exact ⟨e,X₀,Or.inl rfl,hp0⟩
    · intro f' hf'
      obtain ⟨hBase,_,hUniq⟩ := (ev_isAttempt φNext X₀ f' e).mp hf'
      have h0 : ∃ p, μ p f' ∧ ev μ ![p,e,X₀] nilE kpF := hBase e he
      exact ⟨h0,fun y' hy' => hUniq e (Or.inl rfl) y' X₀ hy' h0⟩
  have hJ_succ : ∀ n : V, μ n J → ∀ n' : V, (∀ z, μ z n' ↔ z = n ∨ μ z n) → μ n' J := by
    intro n hnJ n' hn'
    obtain ⟨hnω,hnInd⟩ := (hJ_iff n).mp hnJ
    obtain ⟨f, y, hf_att, hf_dom, ⟨pn,hpnf,hpnk⟩, hyS, hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp hnInd
    obtain ⟨y',hy'Next,hy'Uniq⟩ := hNextFunc y
    have hy'S : ev μ ![y'] nilE φS := hNextStage y y' hyS hy'Next
    have hn'_ne_n : n' ≠ n := fun h => no_self_mem hZF n (h ▸ (hn' n).mpr (Or.inl rfl))
    have hn'_nmem_n : ¬ μ n' n := no_two_cycle hZF ((hn' n).mpr (Or.inl rfl))
    obtain ⟨p',hp'k⟩ := kpair_exists hZF n' y'
    obtain ⟨sp',hsp'⟩ := zf_pair hZF p' p'
    obtain ⟨dfp,hdfp⟩ := zf_pair hZF sp' f
    obtain ⟨f',hf'⟩ := zf_union hZF dfp
    have hf'_iff : ∀ q : V, μ q f' ↔ q = p' ∨ μ q f := by
      intro q
      rw [hf']
      constructor
      · rintro ⟨w,hwd,hqw⟩
        rcases (hdfp w).mp hwd with rfl | rfl
        · rcases (hsp' q).mp hqw with rfl | rfl <;> exact Or.inl rfl
        · exact Or.inr hqw
      · rintro (rfl | hqf)
        · exact ⟨sp',(hdfp sp').mpr (Or.inl rfl),(hsp' _).mpr (Or.inl rfl)⟩
        · exact ⟨f,(hdfp f).mpr (Or.inr rfl),hqf⟩
    have hf'_att : ev μ ![f',n'] (fun _ => X₀) (isAttempt φNext) := by
      obtain ⟨hBase,hStep,hUniq⟩ := (ev_isAttempt φNext X₀ f n).mp hf_att
      rw [ev_isAttempt]
      refine ⟨?_,?_,?_⟩
      · intro e he
        obtain ⟨p,hpf,hpk⟩ := hBase e he
        exact ⟨p,(hf'_iff p).mpr (Or.inr hpf),hpk⟩
      · intro k hkn' u ⟨p,hpf',hpk⟩ k' hk' u' hu'Next
        have hk_ne_n' : k ≠ n' := fun h => no_self_mem hZF n' (h ▸ hkn')
        have hpf : μ p f := by
          rcases (hf'_iff p).mp hpf' with rfl | hpf
          · exact False.elim (hk_ne_n' (kpair_inj hZF hpk hp'k).1)
          · exact hpf
        rcases (hn' k).mp hkn' with rfl | hkn
        · have hu_eq : u = y := hUniq k (Or.inl rfl) u y ⟨p,hpf,hpk⟩ ⟨pn,hpnf,hpnk⟩
          subst hu_eq
          have hk'_eq : k' = n' := (hExt k' n').mpr fun z => (hk' z).trans (hn' z).symm
          subst hk'_eq
          have hu'_eq : u' = y' := hy'Uniq u' hu'Next
          subst hu'_eq
          exact ⟨p',(hf'_iff p').mpr (Or.inl rfl),hp'k⟩
        · obtain ⟨q,hqf,hqk⟩ := hStep k hkn u ⟨p,hpf,hpk⟩ k' hk' u' hu'Next
          exact ⟨q,(hf'_iff q).mpr (Or.inr hqf),hqk⟩
      · intro k hkn' u₁ u₂ ⟨p1,hp1f',hp1k⟩ ⟨p2,hp2f',hp2k⟩
        rcases hkn' with rfl | hkn'
        · have hp1_eq : p1 = p' := by
            rcases (hf'_iff p1).mp hp1f' with rfl | hp1f
            · rfl
            · obtain ⟨k0,w0,hk0,hp1k0⟩ := hf_dom p1 hp1f
              have hkeq : k = k0 := (kpair_inj hZF hp1k hp1k0).1
              subst hkeq
              rcases hk0 with h1 | h2
              · exact False.elim (hn'_ne_n h1)
              · exact False.elim (hn'_nmem_n h2)
          have hp2_eq : p2 = p' := by
            rcases (hf'_iff p2).mp hp2f' with rfl | hp2f
            · rfl
            · obtain ⟨k0,w0,hk0,hp2k0⟩ := hf_dom p2 hp2f
              have hkeq : k = k0 := (kpair_inj hZF hp2k hp2k0).1
              subst hkeq
              rcases hk0 with h1 | h2
              · exact False.elim (hn'_ne_n h1)
              · exact False.elim (hn'_nmem_n h2)
          subst hp1_eq hp2_eq
          exact (kpair_inj hZF hp1k hp2k).2
        · have hk_ne_n' : k ≠ n' := fun h => no_self_mem hZF n' (h ▸ hkn')
          have hp1f : μ p1 f := by
            rcases (hf'_iff p1).mp hp1f' with rfl | hp1f
            · exact False.elim (hk_ne_n' (kpair_inj hZF hp1k hp'k).1)
            · exact hp1f
          have hp2f : μ p2 f := by
            rcases (hf'_iff p2).mp hp2f' with rfl | hp2f
            · exact False.elim (hk_ne_n' (kpair_inj hZF hp2k hp'k).1)
            · exact hp2f
          exact hUniq k ((hn' k).mp hkn') u₁ u₂ ⟨p1,hp1f,hp1k⟩ ⟨p2,hp2f,hp2k⟩
    refine (hJ_iff n').mpr ⟨hω_succ n hnω n' hn',(ev_φInd φS φNext X₀ n').mpr ?_⟩
    refine ⟨f', y', hf'_att, ?_, ⟨p',(hf'_iff p').mpr (Or.inl rfl),hp'k⟩, hy'S, ?_⟩
    · intro p hp
      rcases (hf'_iff p).mp hp with rfl | hpf
      · exact ⟨n',y',Or.inl rfl,hp'k⟩
      · obtain ⟨k0,w0,hk0,hpk0⟩ := hf_dom p hpf
        exact ⟨k0,w0,Or.inr ((hn' k0).mpr hk0),hpk0⟩
    · intro g hg_att
      have hg_att_n : ev μ ![g,n] (fun _ => X₀) (isAttempt φNext) := by
        obtain ⟨hBase,hStep,hUniq⟩ := (ev_isAttempt φNext X₀ g n').mp hg_att
        rw [ev_isAttempt]
        exact ⟨hBase, fun k hkn => hStep k ((hn' k).mpr (Or.inr hkn)),
          fun k hkn => hUniq k (Or.inr ((hn' k).mpr hkn))⟩
      obtain ⟨hgn,_⟩ := hUniqN g hg_att_n
      obtain ⟨_,hStepG,hUniqG⟩ := (ev_isAttempt φNext X₀ g n').mp hg_att
      have hgn' : ∃ p, μ p g ∧ ev μ ![p,n',y'] nilE kpF :=
        hStepG n ((hn' n).mpr (Or.inl rfl)) y hgn n' hn' y' hy'Next
      exact ⟨hgn',fun z hz => hUniqG n' (Or.inl rfl) z y' hz hgn'⟩
  have hω_ind_all : ∀ n : V, μ n ωV → ev μ ![n] (fun _ => X₀) (φInd φS φNext) :=
    fun n hn => ((hJ_iff n).mp (hω_ind J hJ_emp hJ_succ n hn)).2
  let φChain : PredN 2 :=
    ((bindV ![#0] nilE ▹ isInω) ⋏ φIter φNext) ⋎
    ((∼(bindV ![#0] nilE ▹ isInω)) ⋏ (bindV ![#1] nilE ▹ isEmpty))
  have hChain_iff : ∀ n y : V, ev μ ![n,y] (fun _ => X₀) φChain ↔
      (μ n ωV ∧ ev μ ![n,y] (fun _ => X₀) (φIter φNext)) ∨
      (¬ μ n ωV ∧ ∀ z: V, ¬ μ z y) := by
    intro n y
    dsimp only [φChain]
    rw [ev_or, ev_and, ev_and, ev_neg, ev_rew, ev_rew]
    have hIn : ev μ (fun i => tv ![n,y] (fun _: ℕ => X₀) (bindV ![#0] nilE #i))
        (fun w => tv ![n,y] (fun _: ℕ => X₀) (bindV ![#0] nilE &w)) isInω ↔ μ n ωV := by
      rw [hω_iff]
      exact ev_congr μ isInω (funext fun i => by fin_cases i; rfl) (uniq _ _)
    have hEmp : ev μ (fun i => tv ![n,y] (fun _: ℕ => X₀) (bindV ![#1] nilE #i))
        (fun w => tv ![n,y] (fun _: ℕ => X₀) (bindV ![#1] nilE &w)) isEmpty ↔
        ∀ z : V, ¬ μ z y := by
      refine (ev_congr _ _ (show _ = ![y] from ?_) (uniq _ nilE)).trans ?_
      · funext i; fin_cases i; rfl

      unfold isEmpty; rw [ev_all]; refine forall_congr' fun z => ?_; rw [ev_neg, ev_mem_op]; rfl
    rw [hIn, hEmp]
  have hChainFunc : ∀ n : V, ∃! y : V, ev μ ![n,y] (fun _ => X₀) φChain := by
    intro n
    by_cases hnω : μ n ωV
    · obtain ⟨f,y,hf_att,_,hfy,_,hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp (hω_ind_all n hnω)
      refine ⟨y, (hChain_iff n y).mpr (Or.inl ⟨hnω, (ev_φIter φNext X₀ n y).mpr ⟨f,hf_att,hfy⟩⟩), fun z hz => ?_⟩
      rcases (hChain_iff n z).mp hz with ⟨_,hIter⟩ | ⟨hno,_⟩
      · obtain ⟨f',hf'_att,hfz⟩ := (ev_φIter φNext X₀ n z).mp hIter
        exact (hUniqN f' hf'_att).2 z hfz
      · exact False.elim (hno hnω)
    · refine ⟨eV, (hChain_iff n eV).mpr (Or.inr ⟨hnω,heV⟩), fun z hz => ?_⟩
      rcases (hChain_iff n z).mp hz with ⟨hyes,_⟩ | ⟨_,hzEmp⟩
      · exact False.elim (hnω hyes)
      · exact (hExt z eV).mpr fun w => ⟨fun h => False.elim (hzEmp w h),fun h => False.elim (heV w h)⟩
  obtain ⟨C,hC⟩ := zf_rep hZF φChain (fun _ => X₀) hChainFunc ωV
  have hC_iff : ∀ Z : V, μ Z C ↔ ∃ n : V, μ n ωV ∧ ev μ ![n,Z] (fun _ => X₀) (φIter φNext) := by
    intro Z
    rw [hC]
    refine exists_congr fun n => ?_
    constructor
    · rintro ⟨hnω,hCh⟩
      rcases (hChain_iff n Z).mp hCh with ⟨_,hIt⟩ | ⟨hno,_⟩
      · exact ⟨hnω,hIt⟩
      · exact False.elim (hno hnω)
    · rintro ⟨hnω,hIt⟩
      exact ⟨hnω, (hChain_iff n Z).mpr (Or.inl ⟨hnω,hIt⟩)⟩
  refine ⟨C,?_,?_,?_⟩
  ·
    have heω : μ eV ωV := hω_emp eV heV
    obtain ⟨f,y,hf_att,_,hfy,_,_⟩ := (ev_φInd φS φNext X₀ eV).mp (hω_ind_all eV heω)
    obtain ⟨hBase,_,hUniq⟩ := (ev_isAttempt φNext X₀ f eV).mp hf_att
    have hyX₀ : y = X₀ := hUniq eV (Or.inl rfl) y X₀ hfy (hBase eV heV)
    rw [← hyX₀]
    exact (hC_iff y).mpr ⟨eV, heω, (ev_φIter φNext X₀ eV y).mpr ⟨f,hf_att,hfy⟩⟩
  ·
    intro Z hZC
    obtain ⟨n,hnω,hIt⟩ := (hC_iff Z).mp hZC
    obtain ⟨_,y,_,_,_,hyS,hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp (hω_ind_all n hnω)
    obtain ⟨f',hf'_att,hf'Z⟩ := (ev_φIter φNext X₀ n Z).mp hIt
    have hZy : Z = y := (hUniqN f' hf'_att).2 Z hf'Z
    rw [hZy]; exact hyS
  ·
    intro Z Y hZC hNextZY
    obtain ⟨n,hnω,hIt⟩ := (hC_iff Z).mp hZC
    obtain ⟨n',hn'⟩ := exists_succ hZF n
    have hn'ω : μ n' ωV := hω_succ n hnω n' hn'
    obtain ⟨f',y',hf'_att,_,_,_,_⟩ := (ev_φInd φS φNext X₀ n').mp (hω_ind_all n' hn'ω)
    have hf'_att_n : ev μ ![f',n] (fun _ => X₀) (isAttempt φNext) := by
      obtain ⟨hBase,hStep,hUniq⟩ := (ev_isAttempt φNext X₀ f' n').mp hf'_att
      rw [ev_isAttempt]
      exact ⟨hBase, fun k hkn => hStep k ((hn' k).mpr (Or.inr hkn)),
        fun k hkn => hUniq k (Or.inr ((hn' k).mpr hkn))⟩
    obtain ⟨_,y0,_,_,_,_,hUniqN⟩ := (ev_φInd φS φNext X₀ n).mp (hω_ind_all n hnω)
    obtain ⟨fZ,hfZ_att,hfZZ⟩ := (ev_φIter φNext X₀ n Z).mp hIt
    have hZy0 : Z = y0 := (hUniqN fZ hfZ_att).2 Z hfZZ
    subst hZy0
    have hf'Z : ∃ p, μ p f' ∧ ev μ ![p,n,Z] nilE kpF := (hUniqN f' hf'_att_n).1
    obtain ⟨_,hStep',_⟩ := (ev_isAttempt φNext X₀ f' n').mp hf'_att
    have hf'Y : ∃ p, μ p f' ∧ ev μ ![p,n',Y] nilE kpF :=
      hStep' n ((hn' n).mpr (Or.inl rfl)) Z hf'Z n' hn' Y hNextZY
    exact (hC_iff Y).mpr ⟨n', hn'ω, (ev_φIter φNext X₀ n' Y).mpr ⟨f',hf'_att,hf'Y⟩⟩

lemma tarski_vaught {V: Type} {μ: V → V → Prop} {S: V → Prop}
    (Y: V) (hY: S Y) :
    let P : V → Prop := fun x => ∃ X, S X ∧ μ x X
    ∀ {m: ℕ} (φ: Sent m),
      (∀ p ∈ witnessList φ, ∀ q: Fin p.1 → {x // μ x Y},
        (∃ d: {x // P x}, ev (fun a b: {x // P x} => μ a.1 b.1)
          (d :> fun i => ⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩) nilE p.2) →
        ∃ d : {x // μ x Y}, ev (fun a b: {x // P x} => μ a.1 b.1)
          (⟨d.1, ⟨Y,hY,d.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩) nilE p.2) →
      ∀ q : Fin m → {x // μ x Y},
        ev (fun a b: {x // μ x Y} => μ a.1 b.1) q nilE φ ↔
        ev (fun a b: {x // P x} => μ a.1 b.1)
          (fun i => ⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩) nilE φ := by
  intro P
  let memY : {x // μ x Y} → {x // μ x Y} → Prop := fun a b => μ a.1 b.1
  let memP : {x // P x} → {x // P x} → Prop := fun a b => μ a.1 b.1
  have htv : ∀ {m: ℕ} (q: Fin m → {x // μ x Y}) (t: TermN Empty m),
      (tv q nilE t).1 = (tv (fun i => (⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩ : {x // P x})) nilE t).1 := by
    intro m q t
    cases t with
    | bvar i => rfl
    | fvar x => exact x.elim
    | func f _ => exact f.elim
  intro m φ
  induction φ with
  | verum => intro _ _; exact Iff.rfl
  | falsum => intro _ _; exact Iff.rfl
  | rel r v =>
    intro _ q
    cases r with
    | eq =>
      change tv q nilE (v 0) = tv q nilE (v 1) ↔
        tv (fun i => (⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩ : {x // P x})) nilE (v 0) =
        tv (fun i => (⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩ : {x // P x})) nilE (v 1)
      rw [Subtype.ext_iff, Subtype.ext_iff, htv q (v 0), htv q (v 1)]
    | mem =>
      change μ (tv q nilE (v 0)).1 (tv q nilE (v 1)).1 ↔
        μ (tv (fun i => (⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩ : {x // P x})) nilE (v 0)).1
            (tv (fun i => (⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩ : {x // P x})) nilE (v 1)).1
      rw [htv q (v 0), htv q (v 1)]
  | nrel r v =>
    intro _ q
    cases r with
    | eq =>
      change tv q nilE (v 0) ≠ tv q nilE (v 1) ↔
        tv (fun i => (⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩ : {x // P x})) nilE (v 0) ≠
        tv (fun i => (⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩ : {x // P x})) nilE (v 1)
      rw [ne_eq, ne_eq, Subtype.ext_iff, Subtype.ext_iff, htv q (v 0), htv q (v 1)]
    | mem =>
      change ¬ μ (tv q nilE (v 0)).1 (tv q nilE (v 1)).1 ↔
        ¬ μ (tv (fun i => (⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩ : {x // P x})) nilE (v 0)).1
              (tv (fun i => (⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩ : {x // P x})) nilE (v 1)).1
      rw [htv q (v 0), htv q (v 1)]
  | and φ₁ φ₂ ih1 ih2 =>
    intro hw q
    exact and_congr
      (ih1 (fun p hp => hw p (List.mem_append_left _ hp)) q)
      (ih2 (fun p hp => hw p (List.mem_append_right _ hp)) q)
  | or φ₁ φ₂ ih1 ih2 =>
    intro hw q
    exact or_congr
      (ih1 (fun p hp => hw p (List.mem_append_left _ hp)) q)
      (ih2 (fun p hp => hw p (List.mem_append_right _ hp)) q)
  | all φ₁ ih =>
    intro hw q
    have hih : ∀ d : {x // μ x Y},
        ev memY (d :> q) nilE φ₁ ↔
        ev memP (⟨d.1, ⟨Y,hY,d.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩) nilE φ₁ := by
      intro d
      refine (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)) (d :> q)).trans ?_
      refine ev_congr memP φ₁ ?_ rfl
      funext i; cases i using Fin.cases <;> rfl
    constructor
    · intro hAll d
      by_contra hnd
      have hneg : ev memP (d :> fun i => ⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩) nilE (∼φ₁) :=
        (ev_neg memP _ nilE φ₁).mpr hnd
      obtain ⟨dY,hdY⟩ := hw ⟨_,∼φ₁⟩ (List.mem_cons_self ..) q ⟨d,hneg⟩
      have hndY : ¬ ev memP (⟨dY.1, ⟨Y,hY,dY.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩) nilE φ₁ :=
        (ev_neg memP _ nilE φ₁).mp hdY
      exact hndY ((hih dY).mp (hAll dY))
    · intro hAll d
      exact (hih d).mpr (hAll ⟨d.1, ⟨Y,hY,d.2⟩⟩)
  | exs φ₁ ih =>
    intro hw q
    have hih : ∀ d : {x // μ x Y},
        ev memY (d :> q) nilE φ₁ ↔
        ev memP (⟨d.1, ⟨Y,hY,d.2⟩⟩ :> fun i => ⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩) nilE φ₁ := by
      intro d
      refine (ih (fun p hp => hw p (List.mem_cons_of_mem _ hp)) (d :> q)).trans ?_
      refine ev_congr memP φ₁ ?_ rfl
      funext i; cases i using Fin.cases <;> rfl
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨⟨d.1, ⟨Y,hY,d.2⟩⟩, (hih d).mp hd⟩
    · rintro ⟨d,hd⟩
      obtain ⟨dY,hdY⟩ := hw ⟨_,φ₁⟩ (List.mem_cons_self ..) q ⟨d,hd⟩
      exact ⟨dY,(hih dY).mpr hdY⟩

def ReflProp : Prop :=
  let ev (V: Type) (m: V → V → Prop) {n: ℕ} (e: Fin n → V) (φ: Sent n) := rawEv m e φ
  ∀ (V: Type) (μ: V → V → Prop), (∀ ψ ∈ 𝗭𝗙, ev V μ Fin.elim0 ψ) →
    ∀ φS : Sent 1,
      let S (X: V) : Prop := ev V μ ![X] φS
      let P (x: V) : Prop := ∃ X, S X ∧ μ x X
      (∀ X, S X → ∀ u v, μ v X → μ u v → μ u X) →
      (∀ X Y, S X → S Y → X = Y ∨ μ X Y ∨ μ Y X) →
      (∀ C, (∀ X, μ X C → S X) → ∃ U, S U ∧ ∀ z, μ z U ↔ ∃ X, μ X C ∧ μ z X) →
      (∀ A, (∀ a, μ a A → P a) → ∃ X, S X ∧ ∀ a, μ a A → μ a X) →
      ∀ (k: ℕ) (ψ: Sent k) (X₀: V), S X₀ →
        ∃ Y, ∃ hY : S Y, (∀ u, μ u X₀ → μ u Y) ∧
          ∀ q : Fin k → {x // μ x Y},
            ev {x // μ x Y} (fun a b => μ a.1 b.1) q ψ ↔
            ev {x // P x} (fun a b => μ a.1 b.1)
              (fun i => ⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩) ψ

lemma refl_main : ReflProp := by
  intro V μ hZF_sat φS S_raw P_raw hTransS_raw hTrichS_raw hUnionS_raw _ k ψ X₀ hX₀_raw
  have hZF : ∀ σ ∈ 𝗭𝗙, C14Cert.exEv.choose μ Fin.elim0 nilE σ := fun σ hσ =>
    (Stages.ev_eq_raw μ σ Fin.elim0).mpr (hZF_sat σ hσ)
  let S : V → Prop := fun X => ev μ ![X] nilE φS
  let P : V → Prop := fun x => ∃ X, S X ∧ μ x X
  have hS_raw : ∀ X : V, S X ↔ S_raw X := fun X => ev_eq_raw μ φS ![X]
  have hTransS : ∀ X, S X → ∀ u v, μ v X → μ u v → μ u X :=
    fun X hX => hTransS_raw X ((hS_raw X).mp hX)
  have hTrichS : ∀ X Y, S X → S Y → X = Y ∨ μ X Y ∨ μ Y X :=
    fun X Y hX hY => hTrichS_raw X Y ((hS_raw X).mp hX) ((hS_raw Y).mp hY)
  have hUnionS : ∀ C, (∀ X, μ X C → S X) → ∃ U, S U ∧ ∀ z, μ z U ↔ ∃ X, μ X C ∧ μ z X := by
    intro C hC
    obtain ⟨U,hU,hUz⟩ := hUnionS_raw C fun X hXC => (hS_raw X).mp (hC X hXC)
    exact ⟨U,(hS_raw U).mpr hU,hUz⟩
  have hX₀ : S X₀ := (hS_raw X₀).mpr hX₀_raw

  let φP : Sent 1 :=
    ∃¹ ((bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE ▹ φS) ⋏
        op memOp ![#1,#0])
  have hφP : ∀ x : V, P x ↔ ev μ ![x] nilE φP := by
    intro x
    dsimp only [φP, P, S]
    rw [ev_exs]
    refine exists_congr fun W => ?_
    rw [ev_and, ev_rew, ev_mem_op]
    have he1 : (fun i: Fin 1 => tv (W :> ![x]) nilE
        (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE #i)) = ![W] := by
      funext i; fin_cases i; rfl
    have hε1 : (fun w: Empty => tv (W :> ![x]) nilE
        (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE &w)) = nilE := by
      exact uniq _ _
    rw [he1, hε1]; rfl
  let L := witnessList ψ
  let φGood : Sent 2 :=
    (bindV ![#1] nilE ▹ φS) ⋏
      ((bindV ![#0,#1] nilE ▹ isSubsetOf) ⋏ closedAll φP L)
  have hGood_iff : ∀ X Z : V, ev μ ![X,Z] nilE φGood ↔
      S Z ∧ (∀ u, μ u X → μ u Z) ∧ ev μ ![X,Z] nilE (closedAll φP L) := by
    intro X Z
    dsimp only [φGood]
    rw [ev_and, ev_and, ev_rew, ev_rew]
    have hS1 : ev μ (fun i => tv ![X,Z] nilE (bindV ![#1] nilE #i))
        (fun w => tv ![X,Z] nilE (bindV ![#1] nilE &w)) φS ↔ S Z :=
      ev_congr μ φS (funext fun i => by fin_cases i; rfl) (uniq _ _)
    have hSub1 : ev μ (fun i => tv ![X,Z] nilE (bindV ![#0,#1] nilE #i))
        (fun w => tv ![X,Z] nilE (bindV ![#0,#1] nilE &w)) isSubsetOf ↔
        ∀ u, μ u X → μ u Z := by
      refine (ev_congr _ _ (show _ = ![X,Z] from ?_) (uniq _ nilE)).trans ?_
      · funext i; fin_cases i <;> rfl

      unfold isSubsetOf; rw [ev_ballMem]
      refine forall_congr' fun u => imp_congr Iff.rfl ?_
      rw [ev_mem_op]; rfl
    rw [hS1, hSub1]
  let φNext : Sent 2 := scottLeast φGood
  have hGoodEmb : ∀ X Z : V,
      ev μ ![X,Z] (fun _: ℕ => X₀) (Rew.emb ▹ φGood) ↔ ev μ ![X,Z] nilE φGood := by
    intro X Z
    rw [ev_rew]
    exact ev_congr μ φGood (funext fun i => by fin_cases i <;> rfl) (uniq _ _)
  have hNextEmb : ∀ X Z : V,
      ev μ ![X,Z] (fun _: ℕ => X₀) (scottLeast (Rew.emb ▹ φGood)) ↔
      ev μ ![X,Z] nilE φNext := by
    intro X Z
    rw [ev_scottLeast, ev_scottLeast]
    simp_rw [hGoodEmb]
  have hΦS : ∀ X Z : V, ev μ ![X,Z] (fun _: ℕ => X₀) (Rew.emb ▹ φGood) → S Z :=
    fun X Z h => ((hGood_iff X Z).mp ((hGoodEmb X Z).mp h)).1
  have hNextFunc : ∀ X : V, ∃! Z : V, ev μ ![X,Z] nilE φNext := by
    intro X
    obtain ⟨Z,hZ,hUniq⟩ := (scottLeast_unique hZF hTransS hTrichS (Rew.emb ▹ φGood) (fun _ => X₀) hΦS X).1
    exact ⟨Z,(hNextEmb X Z).mp hZ,fun Z' hZ' => hUniq Z' ((hNextEmb X Z').mpr hZ')⟩
  have hNextProps : ∀ X Z : V, S X → ev μ ![X,Z] nilE φNext →
      S Z ∧ (∀ u, μ u X → μ u Z) ∧ ev μ ![X,Z] nilE (closedAll φP L) := by
    intro X Z hSX hNext
    obtain ⟨Z₀,hSZ₀,hXZ₀,hCl₀⟩ := exists_closedAll_stage hZF φS φP hφP hTransS hTrichS hUnionS L X hSX
    have hex : ∃ Z₀ : V, ev μ ![X,Z₀] (fun _: ℕ => X₀) (Rew.emb ▹ φGood) :=
      ⟨Z₀, (hGoodEmb X Z₀).mpr ((hGood_iff X Z₀).mpr ⟨hSZ₀,hXZ₀,hCl₀⟩)⟩
    have hG := (scottLeast_unique hZF hTransS hTrichS (Rew.emb ▹ φGood) (fun _ => X₀) hΦS X).2
      hex Z ((hNextEmb X Z).mpr hNext)
    exact (hGood_iff X Z).mp ((hGoodEmb X Z).mp hG)

  obtain ⟨C,hX₀C,hCS,hCNext⟩ :=
    iter_omega_chain hZF φS φNext hNextFunc (fun X Z hSX hN => (hNextProps X Z hSX hN).1) X₀ hX₀
  obtain ⟨Y,hSY,hY_iff⟩ := hUnionS C hCS
  have hY_raw := (hS_raw Y).mp hSY
  refine ⟨Y, hY_raw, fun u hu => (hY_iff u).mpr ⟨X₀,hX₀C,hu⟩, fun q => ?_⟩

  have hWitY : ∀ p ∈ L, ∀ q' : Fin p.1 → {x // μ x Y},
      (∃ d: {x // P x}, ev (fun a b: {x // P x} => μ a.1 b.1)
        (d :> fun i => ⟨(q' i).1, ⟨Y,hSY,(q' i).2⟩⟩) nilE p.2) →
      ∃ d : {x // μ x Y}, ev (fun a b: {x // P x} => μ a.1 b.1)
        (⟨d.1, ⟨Y,hSY,d.2⟩⟩ :> fun i => ⟨(q' i).1, ⟨Y,hSY,(q' i).2⟩⟩) nilE p.2 := by
    intro p hp q' ⟨d,hd⟩
    obtain ⟨Z,hZC,hqZ⟩ := stage_sup_fin hTransS hTrichS hCS hX₀C
      (fun i => (q' i).1) (fun i => (hY_iff (q' i).1).mp (q' i).2)
    have hSZ : S Z := hCS Z hZC
    obtain ⟨Z',hNextZZ',_⟩ := hNextFunc Z
    have hZ'C : μ Z' C := hCNext Z Z' hZC hNextZZ'
    obtain ⟨hSZ',_,hCl'⟩ := hNextProps Z Z' hSZ hNextZZ'
    have hAll := (ev_closedAll φS φP hφP L Z Z' hSZ hSZ').mp hCl' p hp
      (fun i => ⟨(q' i).1,hqZ i⟩)
    have hdZ : ev (fun a b: {x // P x} => μ a.1 b.1)
        (d :> fun i => ⟨(q' i).1, ⟨Z,hSZ,hqZ i⟩⟩) nilE p.2 := by
      refine (ev_congr _ p.2 ?_ rfl).mp hd
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => exact Subtype.ext rfl
    obtain ⟨d',hd'⟩ := hAll ⟨d,hdZ⟩
    have hd'Y : μ d'.1 Y := (hY_iff d'.1).mpr ⟨Z',hZ'C,d'.2⟩
    refine ⟨⟨d'.1,hd'Y⟩, ?_⟩
    refine (ev_congr _ p.2 ?_ rfl).mp hd'
    funext i; cases i using Fin.cases with
    | zero => exact Subtype.ext rfl
    | succ j => exact Subtype.ext rfl
  have hTV := tarski_vaught Y hSY ψ hWitY q
  have hP_eq : P = P_raw :=
    funext fun x => propext (exists_congr fun X => and_congr (hS_raw X) Iff.rfl)
  have hRawP : ∀ (Q: V → Prop) (hQ: P = Q) (hYQ: ∀ i : Fin k, Q (q i).1),
      ev (fun a b: {x // P x} => μ a.1 b.1)
        (fun i => ⟨(q i).1, ⟨Y,hSY,(q i).2⟩⟩) nilE ψ ↔
      rawEv (fun a b: {x // Q x} => μ a.1 b.1) (fun i => ⟨(q i).1,hYQ i⟩) ψ := by
    intro Q hQ hYQ
    subst hQ
    exact ev_eq_raw (fun a b: {x // P x} => μ a.1 b.1) ψ _
  exact ((ev_eq_raw (fun a b: {x // μ x Y} => μ a.1 b.1) ψ q).symm.trans hTV).trans
    (hRawP P_raw hP_eq (fun i => ⟨Y,hY_raw,(q i).2⟩))

end Refl

namespace ZFClosure
open C14Cert InnerZF.Stages
lemma exCloseFvars (φ: PredN 1) :
    ∃ (k: ℕ) (ψ: Sent (k + 1)),
      ∀ (W: Type) (mW: W → W → Prop) (ε: ℕ → W) (z: W),
        exEv.choose mW (z :> fun i: Fin k => ε i.val) nilE ψ ↔
        exEv.choose mW ![z] ε φ := by
  refine ⟨φ.fvSup,
    bindV (fun _: Fin 1 => (#0: TermN Empty (φ.fvSup + 1)))
      (fun x: ℕ => if h : x < φ.fvSup then #(Fin.succ ⟨x,h⟩) else #0) ▹ φ, ?_⟩
  intro W mW ε z
  rw [ev_rew]
  have he : (fun i: Fin 1 => exTv.choose (z :> fun i: Fin φ.fvSup => ε i.val) nilE
      (bindV (fun _: Fin 1 => (#0: TermN Empty (φ.fvSup + 1)))
        (fun x: ℕ => if h : x < φ.fvSup then #(Fin.succ ⟨x,h⟩) else #0) #i)) = ![z] := by
    funext i; fin_cases i; exact bval _ nilE 0
  rw [he]
  refine ev_congr_fv mW φ ![z] _ ε ?_
  intro x hx
  have hlt : x < φ.fvSup := lt_fvSup_of_mem hx
  change exTv.choose (z :> fun i: Fin φ.fvSup => ε i.val) nilE
    (if h: x < φ.fvSup then #(Fin.succ ⟨x,h⟩) else #0) = ε x
  rw [dif_pos hlt, bval]
  rfl

lemma zf_inf {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ) :
    ∃ I : V, (∀ e: V, (∀ y, ¬ μ y e) → μ e I) ∧
      (∀ x: V, μ x I → ∀ x' : V, (∀ z, μ z x' ↔ z = x ∨ μ z x) → μ x' I) := by
  have h := hZF Axiom.infinity ZermeloFraenkel.axiom_of_infinity
  unfold Axiom.infinity at h
  rw [ev_exs] at h
  obtain ⟨I,hI⟩ := h
  rw [ev_and] at hI
  refine ⟨I,?_,?_⟩
  · intro e he
    have h1 := hI.1
    rw [ev_all] at h1
    have h1e := h1 e
    rw [ev_imp, ev_isEmpty, ev_mem_op, bval, bval] at h1e
    exact h1e he
  · intro x hx x' hx'
    have h2 := hI.2
    rw [ev_ballMem] at h2
    have h2x := h2 x (by rw [bval]; exact hx)
    rw [ev_all] at h2x
    have h2x' := h2x x'
    rw [ev_imp, ev_isSucc, ev_mem_op, bval, bval, bval] at h2x'
    exact h2x' hx'

lemma v_finset_of_pred {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ)
    {P: V → Prop} {k: ℕ} (p: Fin k → {x // P x}) :
    ∃ A : V, ∀ a : V, μ a A ↔ ∃ i : Fin k, a = (p i).1 := by
  induction k with
  | zero =>
    obtain ⟨e,he⟩ := zf_empty hZF
    exact ⟨e, fun a => ⟨fun h => False.elim (he a h), fun ⟨i,_⟩ => i.elim0⟩⟩
  | succ k ih =>
    obtain ⟨A₀,hA₀⟩ := ih (fun i => p i.succ)
    obtain ⟨s0,hs0⟩ := zf_pair hZF (p 0).1 (p 0).1
    obtain ⟨d,hd⟩ := zf_pair hZF s0 A₀
    obtain ⟨U,hU⟩ := zf_union hZF d
    refine ⟨U,fun a => ?_⟩
    rw [hU]
    constructor
    · rintro ⟨w,hw,haw⟩
      rcases (hd w).mp hw with rfl | rfl
      · rcases (hs0 a).mp haw with rfl | rfl <;> exact ⟨0,rfl⟩
      · obtain ⟨i,hi⟩ := (hA₀ a).mp haw
        exact ⟨i.succ,hi⟩
    · rintro ⟨i,rfl⟩
      cases i using Fin.cases with
      | zero => exact ⟨s0,(hd s0).mpr (Or.inl rfl),(hs0 _).mpr (Or.inl rfl)⟩
      | succ j => exact ⟨A₀, (hd A₀).mpr (Or.inr rfl), (hA₀ _).mpr ⟨j,rfl⟩⟩

lemma exIsFinOrd :
    ∃ φFO : Sent 1,
      ∀ (V: Type) (μ: V → V → Prop) (x: V),
        exEv.choose μ ![x] nilE φFO ↔
          ((∀ a, μ a x → ∀ b, μ b a → μ b x) ∧
           (∀ a, μ a x → ∀ b, μ b a → ∀ c, μ c b → μ c a)) ∧
          (((∀ a, ¬ μ a x) ∨
            ∃ y, μ y x ∧ (∀ z, μ z x → z = y ∨ μ z y) ∧ (∀ z, μ z y → μ z x)) ∧
           (∀ u, μ u x →
            (∀ a, ¬ μ a u) ∨
            ∃ y, μ y u ∧ (∀ z, μ z u → z = y ∨ μ z y) ∧ (∀ z, μ z y → μ z u))) := by
  let isTr : Sent 1 :=
    ballMem #0 (ballMem #0
      (op memOp ![#0,#2]))
  let isO : Sent 1 :=
    isTr ⋏
      (ballMem #0
        (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE ▹ isTr))
  let isZS : Sent 1 :=
    (ballMem #0 ⊥) ⋎
      (bexsMem #0
        ((ballMem #1
            ((op eqOp ![#0,#1]) ⋎
              (op memOp ![#0,#1]))) ⋏
          (ballMem #0
            (op memOp ![#0,#2]))))
  let φFO : Sent 1 :=
    isO ⋏
      (isZS ⋏
        (ballMem #0
          (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE ▹ isZS)))
  have hTr : ∀ (V: Type) (μ: V → V → Prop) (u: V),
      exEv.choose μ ![u] nilE isTr ↔ ∀ a, μ a u → ∀ b, μ b a → μ b u := by
    intro V μ u
    dsimp only [isTr]
    rw [ev_ballMem, bval]
    refine forall_congr' fun a => imp_congr Iff.rfl ?_
    rw [ev_ballMem, bval]
    refine forall_congr' fun b => imp_congr Iff.rfl ?_
    rw [ev_mem_op, bval, bval]
    rfl
  have hZS : ∀ (V: Type) (μ: V → V → Prop) (u: V),
      exEv.choose μ ![u] nilE isZS ↔
        (∀ a, ¬ μ a u) ∨
        ∃ y, μ y u ∧ (∀ z, μ z u → z = y ∨ μ z y) ∧ (∀ z, μ z y → μ z u) := by
    intro V μ u
    dsimp only [isZS]
    rw [ev_or]
    refine or_congr ?_ ?_
    · rw [ev_ballMem, bval]
      refine forall_congr' fun a => imp_congr Iff.rfl (ev_falsum μ _ _)
    · rw [ev_bexsMem, bval]
      refine exists_congr fun y => and_congr Iff.rfl ?_
      rw [ev_and]
      refine and_congr ?_ ?_
      · rw [ev_ballMem, bval]
        refine forall_congr' fun z => imp_congr Iff.rfl ?_
        rw [ev_or, ev_eq_op, ev_mem_op, bval, bval]
        rfl
      · rw [ev_ballMem, bval]
        refine forall_congr' fun z => imp_congr Iff.rfl ?_
        rw [ev_mem_op, bval, bval]
        rfl
  refine ⟨φFO,fun V μ x => ?_⟩
  dsimp only [φFO, isO]
  rw [ev_and, ev_and, ev_and]
  refine and_congr (and_congr (hTr V μ x) ?_) (and_congr (hZS V μ x) ?_)
  · rw [ev_ballMem, bval]
    refine forall_congr' fun a => imp_congr Iff.rfl ?_
    rw [ev_rew]
    refine (ev_congr _ _ (show _ = ![a] from ?_) (uniq _ nilE)).trans ?_
    · funext i; fin_cases i; exact bval _ _ 0

    exact hTr V μ a
  · rw [ev_ballMem, bval]
    refine forall_congr' fun u => imp_congr Iff.rfl ?_
    rw [ev_rew]
    refine (ev_congr _ _ (show _ = ![u] from ?_) (uniq _ nilE)).trans ?_
    · funext i; fin_cases i; exact bval _ _ 0

    exact hZS V μ u

lemma isFinOrd_abs_trans {V: Type} {μ: V → V → Prop} (T: V → Prop)
    (hT: ∀ u v, T v → μ u v → T u) (x: V) (hx: T x) :
    exEv.choose (fun a b: {v // T v} => μ a.1 b.1) ![⟨x,hx⟩] nilE exIsFinOrd.choose ↔
    exEv.choose μ ![x] nilE exIsFinOrd.choose := by
  rw [exIsFinOrd.choose_spec {v // T v} (fun a b => μ a.1 b.1) ⟨x,hx⟩,
    exIsFinOrd.choose_spec V μ x]
  have hZS_abs : ∀ (u: V) (hu: T u),
      ((∀ a: {v // T v}, ¬ μ a.1 u) ∨
        ∃ y : {v // T v}, μ y.1 u ∧
          (∀ z: {v // T v}, μ z.1 u → z = y ∨ μ z.1 y.1) ∧
          (∀ z: {v // T v}, μ z.1 y.1 → μ z.1 u)) ↔
      ((∀ a: V, ¬ μ a u) ∨
        ∃ y : V, μ y u ∧
          (∀ z: V, μ z u → z = y ∨ μ z y) ∧
          (∀ z: V, μ z y → μ z u)) := by
    intro u hu
    refine or_congr ?_ ?_
    · exact ⟨fun h a ha => h ⟨a,hT a u hu ha⟩ ha, fun h a ha => h a.1 ha⟩
    · constructor
      · rintro ⟨y,hyu,h1,h2⟩
        refine ⟨y.1, hyu, fun z hz => ?_, fun z hz => h2 ⟨z,hT z y.1 y.2 hz⟩ hz⟩
        rcases h1 ⟨z,hT z u hu hz⟩ hz with hEq | hMem
        · exact Or.inl (congrArg Subtype.val hEq)
        · exact Or.inr hMem
      · rintro ⟨y,hyu,h1,h2⟩
        have hyT : T y := hT y u hu hyu
        refine ⟨⟨y,hyT⟩, hyu, fun z hz => ?_, fun z hz => h2 z.1 hz⟩
        rcases h1 z.1 hz with hEq | hMem
        · exact Or.inl (Subtype.ext hEq)
        · exact Or.inr hMem
  refine and_congr (and_congr ?_ ?_) (and_congr (hZS_abs x hx) ?_)
  · exact ⟨fun h a ha b hb => h ⟨a,hT a x hx ha⟩ ha ⟨b,hT b a (hT a x hx ha) hb⟩ hb,
      fun h a ha b hb => h a.1 ha b.1 hb⟩
  · exact ⟨fun h a ha b hb c hc =>
        have haT := hT a x hx ha
        have hbT := hT b a haT hb
        h ⟨a,haT⟩ ha ⟨b,hbT⟩ hb ⟨c,hT c b hbT hc⟩ hc,
      fun h a ha b hb c hc => h a.1 ha b.1 hb c.1 hc⟩
  · constructor
    · intro h u hu
      exact (hZS_abs u (hT u x hx hu)).mp (h ⟨u,hT u x hx hu⟩ hu)
    · intro h u hu
      exact (hZS_abs u.1 u.2).mpr (h u.1 hu)

lemma normal_eq_axioms {W: Type} (mW: W → W → Prop) :
    ∀ φ ∈ 𝗘𝗤 ℒₛₑₜ, exEv.choose mW Fin.elim0 nilE φ := by
  intro φ hφ
  cases hφ with
  | refl =>
    unfold Theory.Eq.refl
    rw [ev_all]
    intro x
    rw [ev_eq_op, bval]
  | symm =>
    unfold Theory.Eq.symm
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_imp, ev_eq_op, ev_eq_op, bval, bval]
    exact Eq.symm
  | trans =>
    unfold Theory.Eq.trans
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_all]; intro z
    rw [ev_imp, ev_imp, ev_eq_op, ev_eq_op, ev_eq_op, bval, bval, bval]
    exact Eq.trans
  | funcExt f => exact f.elim
  | relExt r =>
    unfold Theory.Eq.relExt
    rw [ev_allClosure_iff mW]
    intro b
    rw [ev_imp, ev_imp]
    cases r with
    | eq =>
      intro hconj hrel
      rw [ev_rel_eq] at hrel ⊢
      change exEv.choose mW b nilE
        (op eqOp
          ![#((0: Fin 2).addCast 2),#((0: Fin 2).addNat 2)] ⋏
         (op eqOp
          ![#((1: Fin 2).addCast 2),#((1: Fin 2).addNat 2)] ⋏ ⊤)) at hconj
      rw [ev_and, ev_and, ev_eq_op, ev_eq_op, bval, bval, bval, bval] at hconj
      rw [bval, bval] at hrel ⊢
      have h0 : b ((0: Fin 2).addCast 2) = b ((0: Fin 2).addNat 2) := hconj.1
      have h1 : b ((1: Fin 2).addCast 2) = b ((1: Fin 2).addNat 2) := hconj.2.1
      rw [← h0, ← h1]
      exact hrel
    | mem =>
      intro hconj hrel
      rw [ev_rel_mem] at hrel ⊢
      change exEv.choose mW b nilE
        (op eqOp
          ![#((0: Fin 2).addCast 2),#((0: Fin 2).addNat 2)] ⋏
         (op eqOp
          ![#((1: Fin 2).addCast 2),#((1: Fin 2).addNat 2)] ⋏ ⊤)) at hconj
      rw [ev_and, ev_and, ev_eq_op, ev_eq_op, bval, bval, bval, bval] at hconj
      rw [bval, bval] at hrel ⊢
      have h0 : b ((0: Fin 2).addCast 2) = b ((0: Fin 2).addNat 2) := hconj.1
      have h1 : b ((1: Fin 2).addCast 2) = b ((1: Fin 2).addNat 2) := hconj.2.1
      rw [← h0, ← h1]
      exact hrel

end ZFClosure

end Closure

open C14Cert InnerZF.Stages
open Closure.ZFClosure in
lemma closureZF : Stages.H2 := by
  intro V μ hZF_sat φS S P hTransS hSTrich hSUnion hCoverS hSDef
  have hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose μ Fin.elim0 nilE ψ := fun ψ hψ =>
    (ev_eq_raw μ ψ Fin.elim0).mpr (hZF_sat ψ hψ)
  have hDefS : ∀ X, S X → ∀ (k: ℕ) (ψ: Sent (k + 1)) (p: Fin k → {x // μ x X}),
      ∃ Y, S Y ∧ ∃ Z, μ Z Y ∧ ∀ u, μ u Z ↔
        ∃ hu : μ u X, exEv.choose (fun a b: {x // μ x X} => μ a.1 b.1) (⟨u,hu⟩ :> p) nilE ψ := by
    intro X hX k ψ p
    obtain ⟨Y,hY,Z,hZY,hZ⟩ := hSDef X hX k ψ p
    refine ⟨Y,hY,Z,hZY,fun u => (hZ u).trans ?_⟩
    exact exists_congr fun hu => (ev_eq_raw (fun a b: {x // μ x X} => μ a.1 b.1) ψ (⟨u,hu⟩ :> p)).symm
  have hReflS : ∀ (k: ℕ) (ψ: Sent k) (X₀: V), S X₀ →
      ∃ Y, ∃ hY : S Y, (∀ u, μ u X₀ → μ u Y) ∧
        ∀ q : Fin k → {x // μ x Y},
          exEv.choose (fun a b: {x // μ x Y} => μ a.1 b.1) q nilE ψ ↔
          exEv.choose (fun a b: {x // P x} => μ a.1 b.1)
            (fun i => ⟨(q i).1, ⟨Y,hY,(q i).2⟩⟩) nilE ψ := by
    intro k ψ X₀ hX₀
    obtain ⟨Y,hY,hsub,hrefl⟩ :=
      Closure.Refl.refl_main V μ hZF_sat φS hTransS hSTrich hSUnion hCoverS k ψ X₀ hX₀
    refine ⟨Y,hY,hsub,fun q => ?_⟩
    rw [ev_eq_raw (fun a b: {x // μ x Y} => μ a.1 b.1) ψ q,
        ev_eq_raw (fun a b: {x // P x} => μ a.1 b.1) ψ _]
    exact hrefl q
  have hPTrans : ∀ x y : V, P y → μ x y → P x := by
    rintro x y ⟨X,hSX,hyX⟩ hxy
    exact ⟨X,hSX,hTransS X hSX x y hyX hxy⟩
  have hExtV := zf_ext hZF
  have hPairV := zf_pair hZF
  have hUnionV := zf_union hZF
  have hPowerV := zf_power hZF
  have hFoundV := zf_found hZF

  let φP : Sent 1 :=
    ∃¹ ((bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE ▹ φS) ⋏
        (op memOp ![#1,#0]))
  have hφP_iff : ∀ x : V, P x ↔ exEv.choose μ ![x] nilE φP := by
    intro x
    dsimp only [φP, P, S]
    rw [ev_exs]
    refine exists_congr fun X => ?_
    rw [ev_and, ev_rew, ev_mem_op, bval, bval]
    have he1 : (fun i: Fin 1 => exTv.choose (X :> ![x]) nilE
        (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE #i)) = ![X] := by
      funext i; fin_cases i; exact bval _ _ 0
    have hε1 : (fun z: Empty => exTv.choose (X :> ![x]) nilE
        (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE &z)) = nilE := by
      exact uniq _ _
    rw [he1, hε1]
    exact and_congr (ev_eq_raw μ φS ![X]).symm Iff.rfl

  have hCoverFin : ∀ {k: ℕ} (p: Fin k → {x // P x}),
      ∃ X : V, S X ∧ ∀ i : Fin k, μ (p i).1 X := by
    intro k p
    obtain ⟨A,hA⟩ := v_finset_of_pred hZF p
    obtain ⟨X,hSX,hAX⟩ := hCoverS A (fun a ha => let ⟨i,hi⟩ := (hA a).mp ha; hi ▸ (p i).2)
    exact ⟨X, hSX, fun i => hAX (p i).1 ((hA (p i).1).mpr ⟨i,rfl⟩)⟩

  have hStageInP : ∀ X : V, S X → P X := by
    intro X hSX
    obtain ⟨Y,hSY,Z,hZY,hZ⟩ := hDefS X hSX 0 ⊤ Fin.elim0
    have hZX : Z = X := (hExtV Z X).mpr fun u =>
      (hZ u).trans ⟨fun ⟨hu,_⟩ => hu, fun hu => ⟨hu,(ev_verum _ _ _).mpr trivial⟩⟩
    rw [hZX] at hZY
    exact ⟨Y,hSY,hZY⟩

  let memL : {x // P x} → {x // P x} → Prop := fun a b => μ a.1 b.1

  have hEmptyL : ∃ e : {x // P x}, ∀ y : {x // P x}, ¬ memL y e := by
    obtain ⟨eV,heV⟩ := zf_empty hZF
    obtain ⟨X,hSX,_⟩ := hCoverS eV (fun a ha => False.elim (heV a ha))
    obtain ⟨Y,hSY,Z,hZY,hZ⟩ := hDefS X hSX 0 ⊥ Fin.elim0
    refine ⟨⟨Z, ⟨Y,hSY,hZY⟩⟩, fun y hy => ?_⟩
    obtain ⟨_,hbot⟩ := (hZ y.1).mp hy
    exact (ev_falsum _ _ _).mp hbot
  obtain ⟨eL,heL⟩ := hEmptyL
  have heL_V : ∀ y : V, ¬ μ y eL.1 := fun y hy => heL ⟨y,hPTrans y eL.1 eL.2 hy⟩ hy

  have hExtL : ∀ x y : {x // P x}, x = y ↔ ∀ z : {x // P x}, memL z x ↔ memL z y := by
    intro x y
    refine ⟨fun h => by subst h; intro _; exact Iff.rfl,fun h => Subtype.ext ?_⟩
    exact (hExtV x.1 y.1).mpr fun z =>
      ⟨fun hzx => (h ⟨z,hPTrans z x.1 x.2 hzx⟩).mp hzx,
       fun hzy => (h ⟨z,hPTrans z y.1 y.2 hzy⟩).mpr hzy⟩

  have hPairL : ∀ x y : {x // P x}, ∃ z : {x // P x}, ∀ w : {x // P x}, memL w z ↔ w = x ∨ w = y := by
    intro x y
    obtain ⟨X,hSX,hxyX⟩ := hCoverFin ![x,y]
    let ψPair : Sent 3 :=
      (op eqOp ![#0,#1]) ⋎
      (op eqOp ![#0,#2])
    let p : Fin 2 → {u // μ u X} := ![⟨x.1,hxyX 0⟩,⟨y.1,hxyX 1⟩]
    obtain ⟨Y,hSY,Z,hZY,hZ⟩ := hDefS X hSX 2 ψPair p
    refine ⟨⟨Z, ⟨Y,hSY,hZY⟩⟩, fun w => ?_⟩
    change μ w.1 Z ↔ w = x ∨ w = y
    rw [hZ w.1]
    constructor
    · rintro ⟨hwX,hdisj⟩
      dsimp only [ψPair] at hdisj
      rw [ev_or, ev_eq_op, ev_eq_op, bval, bval, bval] at hdisj
      rcases hdisj with h1 | h2
      · change (⟨w.1,hwX⟩: {u // μ u X}) = ⟨x.1,hxyX 0⟩ at h1
        exact Or.inl (Subtype.ext (congrArg (fun q: {u // μ u X} => q.1) h1))
      · change (⟨w.1,hwX⟩: {u // μ u X}) = ⟨y.1,hxyX 1⟩ at h2
        exact Or.inr (Subtype.ext (congrArg (fun q: {u // μ u X} => q.1) h2))
    · rintro (rfl | rfl)
      · refine ⟨hxyX 0,?_⟩
        dsimp only [ψPair]
        rw [ev_or, ev_eq_op, ev_eq_op, bval, bval, bval]
        exact Or.inl rfl
      · refine ⟨hxyX 1,?_⟩
        dsimp only [ψPair]
        rw [ev_or, ev_eq_op, ev_eq_op, bval, bval, bval]
        exact Or.inr rfl

  have hUnionL : ∀ x : {x // P x}, ∃ y : {x // P x}, ∀ z : {x // P x},
      memL z y ↔ ∃ w : {x // P x}, memL w x ∧ memL z w := by
    intro x
    obtain ⟨X,hSX,hxX⟩ := x.2
    let ψUn : Sent 2 :=
      bexsMem #1
        (op memOp ![#1,#0])
    obtain ⟨Y,hSY,Z,hZY,hZ⟩ := hDefS X hSX 1 ψUn ![⟨x.1,hxX⟩]
    refine ⟨⟨Z, ⟨Y,hSY,hZY⟩⟩, fun z => ?_⟩
    change μ z.1 Z ↔ ∃ w : {x // P x}, μ w.1 x.1 ∧ μ z.1 w.1
    rw [hZ z.1]
    constructor
    · rintro ⟨hzX,hUn⟩
      dsimp only [ψUn] at hUn
      rw [ev_bexsMem, bval] at hUn
      obtain ⟨w,hwx,hzw⟩ := hUn
      rw [ev_mem_op, bval, bval] at hzw
      exact ⟨⟨w.1, ⟨X,hSX,w.2⟩⟩, hwx, hzw⟩
    · rintro ⟨w,hwx,hzw⟩
      have hwX : μ w.1 X := hTransS X hSX w.1 x.1 hxX hwx
      have hzX : μ z.1 X := hTransS X hSX z.1 w.1 hwX hzw
      refine ⟨hzX,?_⟩
      dsimp only [ψUn]
      rw [ev_bexsMem, bval]
      refine ⟨⟨w.1,hwX⟩, hwx, ?_⟩
      rw [ev_mem_op, bval, bval]
      exact hzw

  have hSepL : ∀ (φ: PredN 1) (ε: ℕ → {x // P x}) (a: {x // P x}),
      ∃ y : {x // P x}, ∀ z : {x // P x}, memL z y ↔ memL z a ∧ exEv.choose memL ![z] ε φ := by
    intro φ ε a
    obtain ⟨k,ψ,hψ⟩ := exCloseFvars φ
    let pP : Fin (k + 1) → {x // P x} := a :> fun i : Fin k => ε i.val
    obtain ⟨X₀,hSX₀,hcov⟩ := hCoverFin pP
    obtain ⟨Y,hSY,hsub,hrefl⟩ := hReflS (k + 1) ψ X₀ hSX₀
    have haY : μ a.1 Y := hsub a.1 (hcov 0)
    have hpY : ∀ i : Fin k, μ (ε i.val).1 Y := fun i => hsub (ε i.val).1 (hcov i.succ)
    let ψ' : Sent (k + 2) :=
      (op memOp ![#0,#1]) ⋏
      (bindV (#0 :> fun i: Fin k => (#(i.succ.succ) : TermN Empty (k + 2))) nilE ▹ ψ)
    let paramsY : Fin (k + 1) → {u // μ u Y} := ⟨a.1,haY⟩ :> fun i : Fin k => ⟨(ε i.val).1,hpY i⟩
    obtain ⟨W,hSW,Z,hZW,hZ⟩ := hDefS Y hSY (k + 1) ψ' paramsY
    refine ⟨⟨Z, ⟨W,hSW,hZW⟩⟩, fun z => ?_⟩
    change μ z.1 Z ↔ μ z.1 a.1 ∧ exEv.choose memL ![z] ε φ
    rw [hZ z.1]
    constructor
    · rintro ⟨hzY,hand⟩
      dsimp only [ψ'] at hand
      rw [ev_and, ev_mem_op, bval, bval, ev_rew] at hand
      refine ⟨hand.1,?_⟩
      let qY : Fin (k + 1) → {u // μ u Y} := ⟨z.1,hzY⟩ :> fun j : Fin k => ⟨(ε j.val).1,hpY j⟩
      have harg : (fun i: Fin (k + 1) =>
          exTv.choose (⟨z.1,hzY⟩ :> paramsY) nilE
            (bindV (#0 :> fun j: Fin k => (#(j.succ.succ) : TermN Empty (k + 2))) nilE #i)) =
          qY := by
        funext i
        cases i using Fin.cases with
        | zero => exact bval _ _ 0
        | succ j => exact bval _ _ j.succ.succ
      have hε0 : (fun x: Empty =>
          exTv.choose (⟨z.1,hzY⟩ :> paramsY) nilE
            (bindV (#0 :> fun j: Fin k => (#(j.succ.succ) : TermN Empty (k + 2))) nilE &x)) =
          nilE := by exact uniq _ _
      rw [harg, hε0] at hand
      have hL := (hrefl qY).mp hand.2
      have hqL : (fun i: Fin (k + 1) =>
          (⟨(qY i).1, ⟨Y,hSY,(qY i).2⟩⟩ : {x // P x})) =
          z :> fun j : Fin k => ε j.val := by
        funext i
        cases i using Fin.cases with
        | zero => exact Subtype.ext rfl
        | succ j => exact Subtype.ext rfl
      rw [hqL] at hL
      exact (hψ {x // P x} memL ε z).mp hL
    · rintro ⟨hza,hφz⟩
      have hzY : μ z.1 Y := hTransS Y hSY z.1 a.1 haY hza
      refine ⟨hzY,?_⟩
      dsimp only [ψ']
      rw [ev_and, ev_mem_op, bval, bval, ev_rew]
      refine ⟨hza,?_⟩
      let qY : Fin (k + 1) → {u // μ u Y} := ⟨z.1,hzY⟩ :> fun j : Fin k => ⟨(ε j.val).1,hpY j⟩
      have harg : (fun i: Fin (k + 1) =>
          exTv.choose (⟨z.1,hzY⟩ :> paramsY) nilE
            (bindV (#0 :> fun j: Fin k => (#(j.succ.succ) : TermN Empty (k + 2))) nilE #i)) =
          qY := by
        funext i
        cases i using Fin.cases with
        | zero => exact bval _ _ 0
        | succ j => exact bval _ _ j.succ.succ
      have hε0 : (fun x: Empty =>
          exTv.choose (⟨z.1,hzY⟩ :> paramsY) nilE
            (bindV (#0 :> fun j: Fin k => (#(j.succ.succ) : TermN Empty (k + 2))) nilE &x)) =
          nilE := by exact uniq _ _
      rw [harg, hε0]
      have hL := (hψ {x // P x} memL ε z).mpr hφz
      have hqL : (fun i: Fin (k + 1) =>
          (⟨(qY i).1, ⟨Y,hSY,(qY i).2⟩⟩ : {x // P x})) =
          z :> fun j : Fin k => ε j.val := by
        funext i
        cases i using Fin.cases with
        | zero => exact Subtype.ext rfl
        | succ j => exact Subtype.ext rfl
      rw [← hqL] at hL
      exact (hrefl qY).mpr hL

  have hInfL : ∃ I : {x // P x},
      (∀ e: {x // P x}, (∀ y: {x // P x}, ¬ memL y e) → memL e I) ∧
      (∀ x: {x // P x}, memL x I → ∀ x' : {x // P x},
        (∀ z: {x // P x}, memL z x' ↔ z = x ∨ memL z x) → memL x' I) := by
    obtain ⟨I₀,hI₀_emp,hI₀_succ⟩ := zf_inf hZF

    let isInω : Sent 1 :=
      ∀¹ ((bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE ▹ SetTheory.IsInductive.dfn) 🡒
          op memOp ![#1,#0])
    obtain ⟨ωV,hωV⟩ := zf_sep hZF (Rew.emb ▹ isInω) (fun _ => eL.1) I₀
    have hω_eval : ∀ x : V,
        exEv.choose μ ![x] (fun _: ℕ => eL.1) (Rew.emb ▹ isInω) ↔
          ∀ J : V, ((∀ e, (∀ y, ¬ μ y e) → μ e J) ∧
            (∀ u, μ u J → ∀ u', (∀ z, μ z u' ↔ z = u ∨ μ z u) → μ u' J)) → μ x J := by
      intro x
      rw [ev_rew]
      have he1 : (fun i: Fin 1 => exTv.choose ![x] (fun _: ℕ => eL.1)
          (Rew.emb (#i: TermN Empty 1))) = ![x] := by
        funext i; fin_cases i; exact bval _ _ 0
      have hε1 : (fun z: Empty => exTv.choose ![x] (fun _: ℕ => eL.1)
          (Rew.emb (&z: TermN Empty 1))) = nilE := by
        exact uniq _ _
      rw [he1, hε1]
      dsimp only [isInω]
      rw [ev_all]
      refine forall_congr' fun J => ?_
      rw [ev_imp, ev_rew, ev_mem_op, bval, bval]
      refine imp_congr ?_ Iff.rfl
      have hJ : (fun i: Fin 1 => exTv.choose (J :> ![x]) nilE
          (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE #i)) = ![J] := by
        funext i; fin_cases i; exact bval _ _ 0
      have hJε : (fun z: Empty => exTv.choose (J :> ![x]) nilE
          (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE &z)) = nilE := by
        exact uniq _ _
      rw [hJ, hJε]
      unfold SetTheory.IsInductive.dfn
      rw [ev_and]
      refine and_congr ?_ ?_
      · rw [ev_all]
        refine forall_congr' fun e => ?_
        rw [ev_imp, ev_isEmpty, ev_mem_op, bval, bval]
        rfl
      · rw [ev_ballMem, bval]
        refine forall_congr' fun u => imp_congr Iff.rfl ?_
        rw [ev_all]
        refine forall_congr' fun u' => ?_
        rw [ev_imp, ev_isSucc, ev_mem_op, bval, bval, bval]
        rfl
    have hω_iff : ∀ x : V, μ x ωV ↔
        ∀ J : V, ((∀ e, (∀ y, ¬ μ y e) → μ e J) ∧
          (∀ u, μ u J → ∀ u', (∀ z, μ z u' ↔ z = u ∨ μ z u) → μ u' J)) → μ x J := by
      intro x
      rw [hωV, hω_eval]
      exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨h I₀ ⟨hI₀_emp,hI₀_succ⟩, h⟩⟩
    have hω_emp : ∀ e : V, (∀ y, ¬ μ y e) → μ e ωV :=
      fun e he => (hω_iff e).mpr fun J hJ => hJ.1 e he
    have hω_succ : ∀ u : V, μ u ωV → ∀ u' : V, (∀ z, μ z u' ↔ z = u ∨ μ z u) → μ u' ωV :=
      fun u hu u' hu' => (hω_iff u').mpr fun J hJ => hJ.2 u ((hω_iff u).mp hu J hJ) u' hu'

    have hω_sub_P : ∀ x : V, μ x ωV → P x := by
      obtain ⟨J,hJ⟩ := zf_sep hZF (Rew.emb ▹ φP) (fun _ => eL.1) ωV
      have hJ_iff : ∀ x : V, μ x J ↔ μ x ωV ∧ P x := by
        intro x
        rw [hJ, ev_rew]
        have he1 : (fun i: Fin 1 => exTv.choose ![x] (fun _: ℕ => eL.1)
            (Rew.emb (#i: TermN Empty 1))) = ![x] := by
          funext i; fin_cases i; exact bval _ _ 0
        have hε1 : (fun z: Empty => exTv.choose ![x] (fun _: ℕ => eL.1)
            (Rew.emb (&z: TermN Empty 1))) = nilE := by
          exact uniq _ _
        rw [he1, hε1, ← hφP_iff x]
      have hJ_ind : (∀ e, (∀ y, ¬ μ y e) → μ e J) ∧
          (∀ u, μ u J → ∀ u', (∀ z, μ z u' ↔ z = u ∨ μ z u) → μ u' J) := by
        refine ⟨fun e he => (hJ_iff e).mpr ⟨hω_emp e he,?_⟩, fun u hu u' hu' => ?_⟩
        · have heq : e = eL.1 := (hExtV e eL.1).mpr fun z => ⟨fun h => False.elim (he z h),fun h => False.elim (heL_V z h)⟩
          rw [heq]; exact eL.2
        · obtain ⟨huω,huP⟩ := (hJ_iff u).mp hu
          refine (hJ_iff u').mpr ⟨hω_succ u huω u' hu',?_⟩
          obtain ⟨sL,hsL⟩ := hPairL ⟨u,huP⟩ ⟨u,huP⟩
          obtain ⟨dL,hdL⟩ := hPairL sL ⟨u,huP⟩
          obtain ⟨u'L,hu'L⟩ := hUnionL dL
          have heq : u' = u'L.1 := (hExtV u' u'L.1).mpr fun z => by
            rw [hu' z]
            constructor
            · rintro (rfl | hzu)
              · exact (hu'L ⟨z,huP⟩).mpr ⟨sL, (hdL sL).mpr (Or.inl rfl), (hsL ⟨z,huP⟩).mpr (Or.inl rfl)⟩
              · exact (hu'L ⟨z,hPTrans z u huP hzu⟩).mpr ⟨⟨u,huP⟩, (hdL ⟨u,huP⟩).mpr (Or.inr rfl), hzu⟩
            · intro hz
              obtain ⟨w,hwd,hzw⟩ := (hu'L ⟨z,hPTrans z u'L.1 u'L.2 hz⟩).mp hz
              rcases (hdL w).mp hwd with rfl | rfl
              · rcases (hsL ⟨z,hPTrans z u'L.1 u'L.2 hz⟩).mp hzw with h1 | h1 <;>
                  exact Or.inl (congrArg Subtype.val h1)
              · exact Or.inr hzw
          rw [heq]; exact u'L.2
      intro x hx
      exact ((hJ_iff x).mp ((hω_iff x).mp hx J hJ_ind)).2

    have hω_to_FO : ∀ x : V, μ x ωV → exEv.choose μ ![x] nilE exIsFinOrd.choose := by
      obtain ⟨J,hJ⟩ := zf_sep hZF (Rew.emb ▹ exIsFinOrd.choose) (fun _ => eL.1) ωV
      have hJ_iff : ∀ x : V, μ x J ↔ μ x ωV ∧ exEv.choose μ ![x] nilE exIsFinOrd.choose := by
        intro x
        rw [hJ, ev_rew]
        have he1 : (fun i: Fin 1 => exTv.choose ![x] (fun _: ℕ => eL.1)
            (Rew.emb (#i: TermN Empty 1))) = ![x] := by
          funext i; fin_cases i; exact bval _ _ 0
        have hε1 : (fun z: Empty => exTv.choose ![x] (fun _: ℕ => eL.1)
            (Rew.emb (&z: TermN Empty 1))) = nilE := by
          exact uniq _ _
        rw [he1, hε1]
      have hJ_ind : (∀ e, (∀ y, ¬ μ y e) → μ e J) ∧
          (∀ u, μ u J → ∀ u', (∀ z, μ z u' ↔ z = u ∨ μ z u) → μ u' J) := by
        refine ⟨fun e he => (hJ_iff e).mpr ⟨hω_emp e he,?_⟩, fun u hu u' hu' => ?_⟩
        · rw [exIsFinOrd.choose_spec]
          exact ⟨⟨fun a ha => False.elim (he a ha),fun a ha => False.elim (he a ha)⟩,
            ⟨Or.inl he,fun a ha => False.elim (he a ha)⟩⟩
        · obtain ⟨huω,huFO⟩ := (hJ_iff u).mp hu
          refine (hJ_iff u').mpr ⟨hω_succ u huω u' hu',?_⟩
          rw [exIsFinOrd.choose_spec] at huFO ⊢
          rcases huFO with ⟨⟨hTrU,hElTrU⟩, ⟨hZSU,hElZSU⟩⟩
          refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩⟩
          · intro a ha b hb
            rcases (hu' a).mp ha with rfl | hau
            · exact (hu' b).mpr (Or.inr hb)
            · exact (hu' b).mpr (Or.inr (hTrU a hau b hb))
          · intro a ha b hb c hc
            rcases (hu' a).mp ha with rfl | hau
            · exact hTrU b hb c hc
            · exact hElTrU a hau b hb c hc
          · exact Or.inr ⟨u, (hu' u).mpr (Or.inl rfl), fun z hz => (hu' z).mp hz,
              fun z hz => (hu' z).mpr (Or.inr hz)⟩
          · intro v hv
            rcases (hu' v).mp hv with rfl | hvu
            · exact hZSU
            · exact hElZSU v hvu
      intro x hx
      exact ((hJ_iff x).mp ((hω_iff x).mp hx J hJ_ind)).2

    have hFO_to_ω : ∀ x : V, exEv.choose μ ![x] nilE exIsFinOrd.choose → μ x ωV := by
      intro x hxFO
      by_contra hxnω
      obtain ⟨sx,hsx⟩ := hPairV x x
      obtain ⟨dx,hdx⟩ := hPairV sx x
      obtain ⟨x',hx'⟩ := hUnionV dx
      have hx'_iff : ∀ z : V, μ z x' ↔ z = x ∨ μ z x := by
        intro z
        rw [hx']
        constructor
        · rintro ⟨w,hwd,hzw⟩
          rcases (hdx w).mp hwd with rfl | rfl
          · rcases (hsx z).mp hzw with rfl | rfl <;> exact Or.inl rfl
          · exact Or.inr hzw
        · rintro (rfl | hzx)
          · exact ⟨sx,(hdx sx).mpr (Or.inl rfl),(hsx _).mpr (Or.inl rfl)⟩
          · exact ⟨x,(hdx x).mpr (Or.inr rfl),hzx⟩
      obtain ⟨B,hB⟩ := zf_sep hZF (∼(Rew.emb ▹ isInω)) (fun _ => eL.1) x'
      have hB_iff : ∀ u : V, μ u B ↔ (u = x ∨ μ u x) ∧ ¬ μ u ωV := by
        intro u
        rw [hB, hx'_iff, ev_neg, hω_eval, ← hω_iff u]
      have hBne : ∃ u, μ u B := ⟨x, (hB_iff x).mpr ⟨Or.inl rfl,hxnω⟩⟩
      obtain ⟨m,hmB,hmMin⟩ := hFoundV B hBne
      obtain ⟨hmx,hmnω⟩ := (hB_iff m).mp hmB
      rw [exIsFinOrd.choose_spec] at hxFO
      rcases hxFO with ⟨⟨hTrX,_⟩, ⟨hZSX,hElZSX⟩⟩
      have hZSm : (∀ a, ¬ μ a m) ∨
          ∃ y, μ y m ∧ (∀ z, μ z m → z = y ∨ μ z y) ∧ (∀ z, μ z y → μ z m) := by
        rcases hmx with rfl | hmx'
        · exact hZSX
        · exact hElZSX m hmx'
      rcases hZSm with hmEmp | ⟨y,hym,h1,h2⟩
      · exact hmnω (hω_emp m hmEmp)
      · have hyx : μ y x := by
          rcases hmx with rfl | hmx'
          · exact hym
          · exact hTrX m hmx' y hym
        have hyω : μ y ωV := by
          by_contra hynω
          exact hmMin y ((hB_iff y).mpr ⟨Or.inr hyx,hynω⟩) hym
        have hmSucc : ∀ z, μ z m ↔ z = y ∨ μ z y :=
          fun z => ⟨h1 z,fun h => by rcases h with rfl | hzy; exact hym; exact h2 z hzy⟩
        exact hmnω (hω_succ y hyω m hmSucc)

    obtain ⟨X,hSX,hωX⟩ := hCoverS ωV hω_sub_P
    obtain ⟨Y,hSY,Z,hZY,hZ⟩ := hDefS X hSX 0 exIsFinOrd.choose Fin.elim0
    have hZω : Z = ωV := (hExtV Z ωV).mpr fun u => by
      rw [hZ u]
      constructor
      · rintro ⟨huX,hFO⟩
        have hFO_V := (isFinOrd_abs_trans (fun v => μ v X) (hTransS X hSX) u huX).mp
          ((ev_congr _ exIsFinOrd.choose (funext fun i => by fin_cases i; rfl) rfl).mp hFO)
        exact hFO_to_ω u hFO_V
      · intro huω
        have huX : μ u X := hωX u huω
        refine ⟨huX,?_⟩
        have hFO_X := (isFinOrd_abs_trans (fun v => μ v X) (hTransS X hSX) u huX).mpr
          (hω_to_FO u huω)
        exact (ev_congr _ exIsFinOrd.choose (funext fun i => by fin_cases i; rfl) rfl).mpr hFO_X
    rw [hZω] at hZY
    have hωP : P ωV := ⟨Y,hSY,hZY⟩
    refine ⟨⟨ωV,hωP⟩, ?_, ?_⟩
    · intro e he
      exact hω_emp e.1 (fun y hy => he ⟨y,hPTrans y e.1 e.2 hy⟩ hy)
    · intro x hx x' hx'
      refine hω_succ x.1 hx x'.1 fun z => ?_
      constructor
      · intro hzx'
        rcases (hx' ⟨z,hPTrans z x'.1 x'.2 hzx'⟩).mp hzx' with hEq | hMem
        · exact Or.inl (congrArg Subtype.val hEq)
        · exact Or.inr hMem
      · rintro (rfl | hzx)
        · exact (hx' x).mpr (Or.inl rfl)
        · exact (hx' ⟨z,hPTrans z x.1 x.2 hzx⟩).mpr (Or.inr hzx)

  have hPowerL : ∀ x : {x // P x}, ∃ y : {x // P x},
      ∀ z : {x // P x}, memL z y ↔ ∀ u : {x // P x}, memL u z → memL u x := by
    intro x
    obtain ⟨pV,hpV⟩ := hPowerV x.1
    obtain ⟨A,hA⟩ := zf_sep hZF (Rew.emb ▹ φP) (fun _ => eL.1) pV
    have hA_iff : ∀ z : V, μ z A ↔ (∀ u: V, μ u z → μ u x.1) ∧ P z := by
      intro z
      rw [hA, hpV, ev_rew]
      have he1 : (fun i: Fin 1 => exTv.choose ![z] (fun _: ℕ => eL.1)
          (Rew.emb (#i: TermN Empty 1))) = ![z] := by
        funext i; fin_cases i; exact bval _ _ 0
      have hε1 : (fun w: Empty => exTv.choose ![z] (fun _: ℕ => eL.1)
          (Rew.emb (&w: TermN Empty 1))) = nilE := by
        exact uniq _ _
      rw [he1, hε1, ← hφP_iff z]
    obtain ⟨sx,hsx⟩ := hPairV x.1 x.1
    obtain ⟨d,hd⟩ := hPairV sx A
    obtain ⟨Ax,hAx⟩ := hUnionV d
    have hAx_P : ∀ a : V, μ a Ax → P a := by
      intro a ha
      obtain ⟨w,hwd,haw⟩ := (hAx a).mp ha
      rcases (hd w).mp hwd with rfl | rfl
      · rcases (hsx a).mp haw with rfl | rfl <;> exact x.2
      · exact ((hA_iff a).mp haw).2
    obtain ⟨X,hSX,hAxX⟩ := hCoverS Ax hAx_P
    have hxX : μ x.1 X := hAxX x.1 ((hAx x.1).mpr ⟨sx,(hd sx).mpr (Or.inl rfl),(hsx x.1).mpr (Or.inl rfl)⟩)
    obtain ⟨Y,hSY,Z,hZY,hZ⟩ := hDefS X hSX 1 isSubsetOf ![⟨x.1,hxX⟩]
    refine ⟨⟨Z, ⟨Y,hSY,hZY⟩⟩, fun z => ?_⟩
    change μ z.1 Z ↔ ∀ u : {x // P x}, μ u.1 z.1 → μ u.1 x.1
    rw [hZ z.1]
    constructor
    · rintro ⟨hzX,hsub⟩ u huz
      unfold isSubsetOf at hsub
      rw [ev_ballMem, bval] at hsub
      have h1 := hsub ⟨u.1,hTransS X hSX u.1 z.1 hzX huz⟩ huz
      rw [ev_mem_op, bval, bval] at h1
      exact h1
    · intro hsub
      have hsubV : ∀ u : V, μ u z.1 → μ u x.1 := fun u huz => hsub ⟨u,hPTrans u z.1 z.2 huz⟩ huz
      have hzA : μ z.1 A := (hA_iff z.1).mpr ⟨hsubV,z.2⟩
      have hzX : μ z.1 X := hAxX z.1 ((hAx z.1).mpr ⟨A,(hd A).mpr (Or.inr rfl),hzA⟩)
      refine ⟨hzX,?_⟩
      unfold isSubsetOf
      rw [ev_ballMem, bval]
      intro u huz
      rw [ev_mem_op, bval, bval]
      exact hsubV u.1 huz

  have hRepL : ∀ (φ: PredN 2) (ε: ℕ → {x // P x}),
      (∀ x: {x // P x}, ∃! y : {x // P x}, exEv.choose memL ![x,y] ε φ) →
      ∀ A : {x // P x}, ∃ Y : {x // P x},
        ∀ y : {x // P x}, memL y Y ↔ ∃ x : {x // P x}, memL x A ∧ exEv.choose memL ![x,y] ε φ := by
    obtain ⟨rel,hrel⟩ := exRelativize φP
    intro φ ε hfunc A
    let φP0 : PredN 2 :=
      bindV (fun _: Fin 1 => (#0: TermN ℕ 2)) nilE ▹ φP
    let φP1 : PredN 2 :=
      bindV (fun _: Fin 1 => (#1: TermN ℕ 2)) nilE ▹ φP
    let isEmp1 : PredN 2 :=
      bindV (fun _: Fin 1 => (#1: TermN ℕ 2)) nilE ▹ isEmpty
    let ψRep : PredN 2 :=
      (φP0 ⋏ (φP1 ⋏ rel φ)) ⋎ ((∼φP0) ⋏ isEmp1)
    have hψRep_iff : ∀ x y : V,
        exEv.choose μ ![x,y] (fun j => (ε j).1) ψRep ↔
          (∃ hx: P x, ∃ hy : P y, exEv.choose memL ![⟨x,hx⟩,⟨y,hy⟩] ε φ) ∨
          (¬ P x ∧ ∀ z: V, ¬ μ z y) := by
      intro x y
      dsimp only [ψRep]
      rw [ev_or, ev_and, ev_and, ev_and, ev_neg]
      have h0 : exEv.choose μ ![x,y] (fun j => (ε j).1) φP0 ↔ P x := by
        dsimp only [φP0]
        rw [ev_rew]
        refine (ev_congr _ _ (show _ = ![x] from ?_) (uniq _ nilE)).trans ?_
        · funext i; fin_cases i; exact bval _ _ 0
        rw [← hφP_iff x]
      have h1 : exEv.choose μ ![x,y] (fun j => (ε j).1) φP1 ↔ P y := by
        dsimp only [φP1]
        rw [ev_rew]
        refine (ev_congr _ _ (show _ = ![y] from ?_) (uniq _ nilE)).trans ?_
        · funext i; fin_cases i; exact bval _ _ 1
        rw [← hφP_iff y]
      have hemp : exEv.choose μ ![x,y] (fun j => (ε j).1) isEmp1 ↔ ∀ z : V, ¬ μ z y := by
        dsimp only [isEmp1]
        rw [ev_rew]
        refine (ev_congr _ _ (show _ = ![y] from ?_) (uniq _ nilE)).trans ?_
        · funext i; fin_cases i; exact bval _ _ 1

        unfold isEmpty
        rw [ev_all]
        refine forall_congr' fun z => ?_
        rw [ev_neg, ev_mem_op, bval, bval]
        rfl
      rw [h0, h1, hemp]
      refine or_congr ?_ Iff.rfl
      constructor
      · rintro ⟨hx,hy,hr⟩
        refine ⟨hx,hy,?_⟩
        have hvec : (fun i: Fin 2 => ((![⟨x,hx⟩,⟨y,hy⟩]: Fin 2 → {v // P v}) i).1) = ![x,y] := by
          funext i; fin_cases i <;> rfl
        rw [← hvec] at hr
        exact (hrel μ P hφP_iff ![⟨x,hx⟩,⟨y,hy⟩] ε φ).mp hr
      · rintro ⟨hx,hy,hr⟩
        refine ⟨hx,hy,?_⟩
        have hvec : (fun i: Fin 2 => ((![⟨x,hx⟩,⟨y,hy⟩]: Fin 2 → {v // P v}) i).1) = ![x,y] := by
          funext i; fin_cases i <;> rfl
        rw [← hvec]
        exact (hrel μ P hφP_iff ![⟨x,hx⟩,⟨y,hy⟩] ε φ).mpr hr
    have hfuncV : ∀ x : V, ∃! y : V, exEv.choose μ ![x,y] (fun j => (ε j).1) ψRep := by
      intro x
      by_cases hx : P x
      · obtain ⟨yL,hyL,huniq⟩ := hfunc ⟨x,hx⟩
        refine ⟨yL.1, (hψRep_iff x yL.1).mpr (Or.inl ⟨hx,yL.2,hyL⟩), fun z hz => ?_⟩
        rcases (hψRep_iff x z).mp hz with ⟨_,hzP,hrz⟩ | ⟨hnx,_⟩
        · exact congrArg Subtype.val (huniq ⟨z,hzP⟩ hrz)
        · exact False.elim (hnx hx)
      · refine ⟨eL.1, (hψRep_iff x eL.1).mpr (Or.inr ⟨hx,heL_V⟩), fun z hz => ?_⟩
        rcases (hψRep_iff x z).mp hz with ⟨hx',_,_⟩ | ⟨_,hzEmp⟩
        · exact False.elim (hx hx')
        · exact (hExtV z eL.1).mpr fun w =>
            ⟨fun hw => False.elim (hzEmp w hw),fun hw => False.elim (heL_V w hw)⟩
    obtain ⟨B,hB⟩ := zf_rep hZF ψRep (fun j => (ε j).1) hfuncV A.1
    have hBP : ∀ y : V, μ y B → P y := by
      intro y hy
      obtain ⟨x,hxA,hxy⟩ := (hB y).mp hy
      have hxP : P x := hPTrans x A.1 A.2 hxA
      rcases (hψRep_iff x y).mp hxy with ⟨_,hyP,_⟩ | ⟨hnx,_⟩
      · exact hyP
      · exact False.elim (hnx hxP)
    obtain ⟨X,hSX,hBX⟩ := hCoverS B hBP
    have hXP : P X := hStageInP X hSX
    let K : ℕ := φ.fvSup
    let ε' : ℕ → {x // P x} := fun j => if j = K then A else ε j
    let φImg : PredN 1 :=
      bexsMem (&K: TermN ℕ 1) φ
    obtain ⟨Y,hY⟩ := hSepL φImg ε' ⟨X,hXP⟩
    refine ⟨Y,fun y => ?_⟩
    rw [hY y]
    have hImg_iff : exEv.choose memL ![y] ε' φImg ↔
        ∃ x : {x // P x}, memL x A ∧ exEv.choose memL ![x,y] ε φ := by
      dsimp only [φImg]
      rw [ev_bexsMem, tv_fvar]
      have hK : ε' K = A := if_pos rfl
      rw [hK]
      refine exists_congr fun x => and_congr Iff.rfl ?_
      have he2 : (x :> ![y]) = ![x,y] := by funext i; fin_cases i <;> rfl
      rw [he2]
      refine ev_congr_fv memL φ ![x,y] ε' ε fun j hj => ?_
      have hne : j ≠ K := ne_of_lt (lt_fvSup_of_mem hj)
      exact if_neg hne
    rw [hImg_iff]
    constructor
    · exact fun h => h.2
    · rintro ⟨x,hxA,hxy⟩
      have hyB : μ y.1 B :=
        (hB y.1).mpr ⟨x.1, hxA, (hψRep_iff x.1 y.1).mpr (Or.inl ⟨x.2,y.2,hxy⟩)⟩
      exact ⟨hBX y.1 hyB, ⟨x,hxA,hxy⟩⟩
  intro ψ hψZF
  refine (ev_eq_raw memL ψ Fin.elim0).mp ?_
  cases hψZF with
  | axiom_of_equality _ hφ => exact normal_eq_axioms memL ψ hφ
  | axiom_of_empty_set =>
    unfold Axiom.empty
    rw [ev_exs]
    refine ⟨eL,?_⟩
    rw [ev_all]
    intro y
    rw [ev_neg, ev_mem_op, bval, bval]
    exact heL y
  | axiom_of_extentionality =>
    unfold Axiom.extentionality
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_iff, ev_eq_op, bval, bval, ev_all]
    refine (hExtL x y).trans (forall_congr' fun z => ?_)
    rw [ev_iff, ev_mem_op, ev_mem_op, bval, bval, bval]
    rfl
  | axiom_of_pairing =>
    unfold Axiom.pairing
    rw [ev_all]; intro x
    rw [ev_all]; intro y
    rw [ev_exs]
    obtain ⟨z,hz⟩ := hPairL x y
    refine ⟨z,?_⟩
    rw [ev_all]; intro w
    rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, bval, bval, bval, bval]
    exact hz w
  | axiom_of_union =>
    unfold Axiom.union
    rw [ev_all]; intro x
    rw [ev_exs]
    obtain ⟨y,hy⟩ := hUnionL x
    refine ⟨y,?_⟩
    rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_bexsMem, bval, bval, bval]
    refine (hy z).trans (exists_congr fun w => and_congr Iff.rfl ?_)
    rw [ev_mem_op, bval, bval]
    rfl
  | axiom_of_power_set =>
    unfold Axiom.power
    rw [ev_all]; intro x
    rw [ev_exs]
    obtain ⟨y,hy⟩ := hPowerL x
    refine ⟨y,?_⟩
    rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_isSubsetOf, bval, bval, bval]
    exact hy z
  | axiom_of_infinity =>
    unfold Axiom.infinity
    rw [ev_exs]
    obtain ⟨I,hIemp,hIsucc⟩ := hInfL
    refine ⟨I,?_⟩
    rw [ev_and]
    refine ⟨?_,?_⟩
    · rw [ev_all]; intro e
      rw [ev_imp, ev_isEmpty, ev_mem_op, bval, bval]
      exact hIemp e
    · rw [ev_ballMem, bval]; intro x hx
      rw [ev_all]; intro x'
      rw [ev_imp, ev_isSucc, ev_mem_op, bval, bval, bval]
      exact hIsucc x hx x'
  | axiom_of_foundation =>
    unfold Axiom.foundation
    rw [ev_all]; intro x
    rw [ev_imp, ev_isNonempty, ev_bexsMem, bval]
    rintro ⟨y0,hy0⟩
    obtain ⟨y,hyx,hymin⟩ := hFoundV x.1 ⟨y0.1,hy0⟩
    refine ⟨⟨y,hPTrans y x.1 x.2 hyx⟩, hyx, ?_⟩
    rw [ev_ballMem, bval]; intro z hz
    rw [ev_neg, ev_mem_op, bval, bval]
    exact hymin z.1 hz
  | axiom_of_separation φ =>
    unfold Axiom.separationSchema
    refine (ev_univCl_iff memL eL _).mpr fun ε => ?_
    rw [ev_all]; intro a
    rw [ev_exs]
    obtain ⟨y,hy⟩ := hSepL φ ε a
    refine ⟨y,?_⟩
    rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst, bval, bval, bval]
    refine (hy z).trans (and_congr Iff.rfl ?_)
    refine ev_congr memL φ ?_ rfl
    funext i; fin_cases i; exact (bval (z :> y :> a :> Fin.elim0) ε 0).symm
  | axiom_of_replacement φ =>
    unfold Axiom.replacementSchema
    refine (ev_univCl_iff memL eL _).mpr fun ε => ?_
    rw [ev_imp]
    intro hdom
    have hfunc : ∀ x : {x // P x}, ∃! y : {x // P x}, exEv.choose memL ![x,y] ε φ := by
      intro x
      rw [ev_all] at hdom
      have hx := hdom x
      rw [ev_existsUnique] at hx
      obtain ⟨y,hy,huniq⟩ := hx
      refine ⟨y,?_,fun z hz => ?_⟩
      · rw [ev_subst] at hy
        refine (ev_congr memL φ ?_ rfl).mp hy
        funext i; fin_cases i <;> exact bval _ _ _
      · apply huniq z
        rw [ev_subst]
        refine (ev_congr memL φ ?_ rfl).mpr hz
        funext i; fin_cases i <;> exact bval _ _ _
    rw [ev_all]; intro A
    rw [ev_exs]
    obtain ⟨Y,hY⟩ := hRepL φ ε hfunc A
    refine ⟨Y,?_⟩
    rw [ev_all]; intro y
    rw [ev_iff, ev_mem_op, ev_bexsMem, bval, bval, bval]
    refine (hY y).trans (exists_congr fun x => and_congr Iff.rfl ?_)
    rw [ev_subst]
    refine ev_congr memL φ ?_ rfl
    funext i
    fin_cases i
    · exact (bval (x :> y :> Y :> A :> Fin.elim0) ε 0).symm
    · exact (bval (x :> y :> Y :> A :> Fin.elim0) ε 1).symm

end Reflection

lemma solvedHierarchy : Hierarchy.H1 :=
  Stages.main BuildStages.step Reflection.closureZF
end InnerZF
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/reductions/Constant14.c14_upper_bound.R1.H2.R1.H1.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @LordMike, @Narden91. Strengthened to retain definability and cofinality.
open C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
namespace InnerZF
open Stages
lemma kpair_abs {V: Type} {μ: V → V → Prop}
    (hZF: ModelsZF μ)
    (P: V → Prop) (hTrans: ∀ u v, P v → μ u v → P u)
    (hz: ∀ ψ ∈ 𝗭𝗙, exEv.choose (fun a b: Subtype P => μ a.val b.val) Fin.elim0 nilE ψ)
    (p x y: {v // P v}) :
    exEv.choose (fun a b: {v // P v} => μ a.1 b.1) ![p,x,y] nilE kpF ↔
    exEv.choose μ ![p.1,x.1,y.1] nilE kpF := by
  have hExtV := zf_ext hZF
  have hPairL := zf_pair hz
  rw [kpair_eval_iff hz p x y, kpair_eval_iff hZF p.1 x.1 y.1]
  constructor
  · rintro ⟨s,d,hs,hd,hp⟩
    refine ⟨s.1,d.1,?_,?_,?_⟩
    · intro w
      exact ⟨fun hw => congrArg Subtype.val ((hs ⟨w,hTrans w s.1 s.2 hw⟩).mp hw),
        fun hw => by subst hw; exact (hs x).mpr rfl⟩
    · intro w
      refine ⟨fun hw => ?_,fun hw => ?_⟩
      · rcases (hd ⟨w,hTrans w d.1 d.2 hw⟩).mp hw with h1 | h2
        · exact Or.inl (congrArg Subtype.val h1)
        · exact Or.inr (congrArg Subtype.val h2)
      · rcases hw with rfl | rfl
        · exact (hd x).mpr (Or.inl rfl)
        · exact (hd y).mpr (Or.inr rfl)
    · intro w
      refine ⟨fun hw => ?_,fun hw => ?_⟩
      · rcases (hp ⟨w,hTrans w p.1 p.2 hw⟩).mp hw with h1 | h2
        · exact Or.inl (congrArg Subtype.val h1)
        · exact Or.inr (congrArg Subtype.val h2)
      · rcases hw with rfl | rfl
        · exact (hp s).mpr (Or.inl rfl)
        · exact (hp d).mpr (Or.inr rfl)
  · rintro ⟨s,d,hs,hd,hp⟩
    obtain ⟨sL,hsL⟩ := hPairL x x
    have hsEq : sL.1 = s := (hExtV sL.1 s).mpr fun w =>
      ⟨fun hw => by
        rcases (hsL ⟨w,hTrans w sL.1 sL.2 hw⟩).mp hw with h1 | h1 <;>
          exact (hs w).mpr (congrArg Subtype.val h1),
       fun hw => by rw [(hs w).mp hw]; exact (hsL x).mpr (Or.inl rfl)⟩
    obtain ⟨dL,hdL⟩ := hPairL x y
    have hdEq : dL.1 = d := (hExtV dL.1 d).mpr fun w =>
      ⟨fun hw => by
        rcases (hdL ⟨w,hTrans w dL.1 dL.2 hw⟩).mp hw with h1 | h2
        · exact (hd w).mpr (Or.inl (congrArg Subtype.val h1))
        · exact (hd w).mpr (Or.inr (congrArg Subtype.val h2)),
       fun hw => by
        rcases (hd w).mp hw with rfl | rfl
        · exact (hdL x).mpr (Or.inl rfl)
        · exact (hdL y).mpr (Or.inr rfl)⟩
    refine ⟨sL,dL,fun w => ?_,fun w => ?_,fun w => ?_⟩
    · rw [hsEq, hs w.1, Subtype.ext_iff]
    · rw [hdEq, hd w.1, Subtype.ext_iff, Subtype.ext_iff]
    · rw [hp w.1, ← hsEq, ← hdEq, Subtype.ext_iff, Subtype.ext_iff]

end InnerZF
namespace C14Cert
open InnerZF InnerZF.Stages
lemma innerL : ∀ (W: Type) (w: W → W → Prop), (∀ ψ ∈ 𝗭𝗙, exEv.choose w ![] nilE ψ) →
    ∃ φ : Sent 1, let P := fun x => exEv.choose w ![x] nilE φ;
      (∀ x y, P y → w x y → P x) ∧
      (∀ ψ ∈ 𝗭𝗙𝗖, exEv.choose (fun a b: {x // P x} => w a.val b.val) ![] nilE ψ) ∧
      ∀ A, (∀ a, w a A → P a) → ∃ Y, P Y ∧ ∀ a, w a A → w a Y := by
  intro V μ hZF
  have h1 := solvedHierarchy
  let evRaw (V: Type) (m: V → V → Prop) {n: ℕ} (e: Fin n → V) (φ: Sent n) := rawEv m e φ
  have hZF_sat : ∀ ψ ∈ 𝗭𝗙, evRaw V μ ![] ψ := fun ψ hψ =>
    (ev_eq_raw μ ψ Fin.elim0).mp (hZF ψ hψ)
  obtain ⟨φS,hTransS,hSTrich,hSUnion,hCoverS,hSDef,hSWO⟩ := h1 V μ hZF_sat
  let S : V → Prop := fun X => evRaw V μ ![X] φS
  let P : V → Prop := fun x => ∃ X, S X ∧ μ x X
  have hDefS : ∀ X, S X → ∀ (k: ℕ) (ψ: Sent (k + 1)) (p: Fin k → {x // μ x X}),
      ∃ Y, S Y ∧ ∃ Z, μ Z Y ∧ ∀ u, μ u Z ↔
        ∃ hu : μ u X, exEv.choose (fun a b: {x // μ x X} => μ a.1 b.1) (⟨u,hu⟩ :> p) nilE ψ := by
    intro X hX k ψ p
    obtain ⟨Y,hY,Z,hZY,hZ⟩ := hSDef X hX k ψ p
    refine ⟨Y,hY,Z,hZY,fun u => (hZ u).trans ?_⟩
    exact exists_congr fun hu => (ev_eq_raw (fun a b: {x // μ x X} => μ a.1 b.1) ψ (⟨u,hu⟩ :> p)).symm
  have hWOS : ∀ X, S X → ∃ R, P R ∧
      (∀ a b, μ a X → μ b X →
        ¬ ((∃ q, μ q R ∧ exEv.choose μ ![q,a,b] nilE kpF) ∧
           (∃ q, μ q R ∧ exEv.choose μ ![q,b,a] nilE kpF))) ∧
      ∀ W, (∀ w, μ w W → μ w X) → (∃ w, μ w W) →
        ∃ m, μ m W ∧ ∀ y, μ y W → y ≠ m →
          ∃ q, μ q R ∧ exEv.choose μ ![q,m,y] nilE kpF := by
    intro X hX
    obtain ⟨R,hRP,hasym,hmin⟩ := hSWO X hX
    refine ⟨R,hRP,?_,?_⟩
    · intro a b ha hb ⟨⟨q1,hq1,hp1⟩, ⟨q2,hq2,hp2⟩⟩
      exact hasym a b ha hb
        ⟨⟨q1,hq1,(ev_eq_raw μ kpF ![q1,a,b]).mp hp1⟩,
         ⟨q2,hq2,(ev_eq_raw μ kpF ![q2,b,a]).mp hp2⟩⟩
    · intro W hWX hWne
      obtain ⟨m,hmW,hm⟩ := hmin W hWX hWne
      refine ⟨m,hmW,fun y hy hne => ?_⟩
      obtain ⟨q,hqR,hqp⟩ := hm y hy hne
      exact ⟨q,hqR,(ev_eq_raw μ kpF ![q,m,y]).mpr hqp⟩
  -- Transitivity of P
  have hPTrans : ∀ x y : V, P y → μ x y → P x := by
    rintro x y ⟨X,hSX,hyX⟩ hxy
    exact ⟨X,hSX,hTransS X hSX x y hyX hxy⟩
  have hExtV := zf_ext hZF
  have hPairV := zf_pair hZF
  let φP : Sent 1 :=
    ∃¹ ((bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE ▹ φS) ⋏
        (op memOp ![#1,#0]))
  have hφP_iff : ∀ x : V, P x ↔ exEv.choose μ ![x] nilE φP := by
    intro x
    dsimp only [φP, P, S]
    rw [ev_exs]
    refine exists_congr fun X => ?_
    rw [ev_and, ev_rew, ev_mem_op, bval, bval]
    have he1 : (fun i: Fin 1 => exTv.choose (X :> ![x]) nilE
        (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE #i)) = ![X] := by
      funext i; fin_cases i; exact bval _ _ 0
    have hε1 : (fun z: Empty => exTv.choose (X :> ![x]) nilE
        (bindV (fun _: Fin 1 => (#0: TermN Empty 2)) nilE &z)) = nilE := by
      exact uniq _ _
    rw [he1, hε1]
    exact and_congr (ev_eq_raw μ φS ![X]).symm Iff.rfl
  have hStageInP : ∀ X : V, S X → P X := by
    intro X hSX
    obtain ⟨Y,hSY,Z,hZY,hZ⟩ := hDefS X hSX 0 ⊤ Fin.elim0
    have hZX : Z = X := (hExtV Z X).mpr fun u =>
      (hZ u).trans ⟨fun ⟨hu,_⟩ => hu, fun hu => ⟨hu,(ev_verum _ _ _).mpr trivial⟩⟩
    rw [hZX] at hZY
    exact ⟨Y,hSY,hZY⟩
  -- Abbreviation for inner-model membership
  let memL : {x // P x} → {x // P x} → Prop := fun a b => μ a.1 b.1
  have hz : ∀ ψ ∈ 𝗭𝗙, exEv.choose memL Fin.elim0 nilE ψ :=
    fun ψ hψ => (ev_eq_raw memL ψ Fin.elim0).mpr
      (Reflection.closureZF V μ hZF_sat φS hTransS hSTrich hSUnion hCoverS hSDef ψ hψ)
  have hUnionL := zf_union hz
  have hSepL := zf_sep hz
  -- 9. Axiom of Choice in L (via L-Union + stage well-ordering R ∈ P + kpair_abs + L-Separation)
  have hChoiceL : exEv.choose memL Fin.elim0 nilE Axiom.choice := by
    unfold Axiom.choice
    rw [ev_all]
    intro fam
    rw [ev_imp, ev_and]
    rintro ⟨hNeRaw,hDisjRaw⟩
    have hNe : ∀ W : {x // P x}, memL W fam → ∃ y : {x // P x}, memL y W := by
      intro W hW
      rw [ev_ballMem, bval] at hNeRaw
      have h1 := hNeRaw W hW
      rw [ev_isNonempty, bval] at h1
      exact h1
    have hDisj : ∀ W₁ W₂ : {x // P x}, memL W₁ fam → memL W₂ fam →
        (∃ z: {x // P x}, memL z W₁ ∧ memL z W₂) → W₁ = W₂ := by
      intro W₁ W₂ hW₁ hW₂ hz
      rw [ev_ballMem, bval] at hDisjRaw
      have h1 := hDisjRaw W₁ hW₁
      rw [ev_ballMem, bval] at h1
      have h2 := h1 W₂ hW₂
      rw [ev_imp, ev_exs, ev_eq_op, bval, bval] at h2
      apply h2
      obtain ⟨z,hz1,hz2⟩ := hz
      refine ⟨z,?_⟩
      rw [ev_and, ev_mem_op, ev_mem_op, bval, bval, bval]
      exact ⟨hz1,hz2⟩
    obtain ⟨U,hU⟩ := hUnionL fam
    obtain ⟨X,hSX,hUX⟩ := U.2
    obtain ⟨R,hRP,hRasym,hRmin⟩ := hWOS X hSX
    let RL : {x // P x} := ⟨R,hRP⟩
    let εC : ℕ → {x // P x} := fun j => if j = 0 then fam else RL
    -- φC(z): ∃ W ∈ &0, z ∈ W ∧ ∀ y ∈ W, y ≠ z → ∃ q ∈ &1, kpair(q, z, y)
    let φC : PredN 1 :=
      bexsMem (&0: TermN ℕ 1)
        ((op memOp ![#1,#0]) ⋏
          (ballMem #0
            ((op eqOp ![#0,#2]) ⋎
              (bexsMem (&1: TermN ℕ 3)
                (bindV ![#0,#3,#1] nilE ▹ kpF)))))
    obtain ⟨C,hC⟩ := hSepL φC εC U
    have hC_iff : ∀ z : {x // P x}, memL z C ↔
        memL z U ∧ ∃ W : {x // P x}, memL W fam ∧ memL z W ∧
          ∀ y : {x // P x}, memL y W → y ≠ z →
            ∃ q : {x // P x}, memL q RL ∧
              exEv.choose μ ![q.1,z.1,y.1] nilE kpF := by
      intro z
      rw [hC z]
      refine and_congr Iff.rfl ?_
      dsimp only [φC]
      rw [ev_bexsMem, tv_fvar]
      have h0 : εC 0 = fam := if_pos rfl
      rw [h0]
      refine exists_congr fun W => and_congr Iff.rfl ?_
      rw [ev_and, ev_mem_op, bval, bval]
      refine and_congr Iff.rfl ?_
      rw [ev_ballMem, bval]
      refine forall_congr' fun y => imp_congr Iff.rfl ?_
      rw [ev_or, ev_eq_op, bval, bval]
      change (y = z ∨ _) ↔ _
      have hne_or : ∀ Q : Prop, (y = z ∨ Q) ↔ (y ≠ z → Q) := fun Q => by tauto
      rw [hne_or]
      refine imp_congr Iff.rfl ?_
      rw [ev_bexsMem, tv_fvar]
      have h1 : εC 1 = RL := if_neg (by decide)
      rw [h1]
      refine exists_congr fun q => and_congr Iff.rfl ?_
      rw [ev_rew]
      have he3 : (fun i: Fin 3 => exTv.choose (q :> y :> W :> ![z]) εC
          (bindV ![#0,#3,#1] nilE #i)) = ![q,z,y] := by
        funext i; fin_cases i <;> exact bval _ _ _
      have hε3 : (fun w: Empty => exTv.choose (q :> y :> W :> ![z]) εC
          (bindV ![#0,#3,#1] nilE &w)) = nilE := by
        exact uniq _ _
      rw [he3, hε3]
      exact InnerZF.kpair_abs hZF P hPTrans hz q z y
    rw [ev_exs]
    refine ⟨C,?_⟩
    rw [ev_ballMem, bval]
    intro W hW
    rw [ev_existsUnique]
    have hWX : ∀ w : V, μ w W.1 → μ w X := fun w hw =>
      have hwU : μ w U.1 := (hU ⟨w,hPTrans w W.1 W.2 hw⟩).mpr ⟨W,hW,hw⟩
      hTransS X hSX w U.1 hUX hwU
    obtain ⟨y0,hy0⟩ := hNe W hW
    obtain ⟨m,hmW,hmMin⟩ := hRmin W.1 hWX ⟨y0.1,hy0⟩
    have hmP : P m := hPTrans m W.1 W.2 hmW
    let mL : {x // P x} := ⟨m,hmP⟩
    have hmU : memL mL U := (hU mL).mpr ⟨W,hW,hmW⟩
    have hmC : memL mL C := (hC_iff mL).mpr ⟨hmU, W, hW, hmW, fun y hyW hne => by
      obtain ⟨q,hqR,hqp⟩ := hmMin y.1 hyW (fun h => hne (Subtype.ext h))
      exact ⟨⟨q,hPTrans q R hRP hqR⟩, hqR, hqp⟩⟩
    refine ⟨mL,?_,fun x hx => ?_⟩
    · dsimp only
      rw [ev_and, ev_mem_op, ev_mem_op, bval, bval, bval]
      exact ⟨hmC,hmW⟩
    · dsimp only at hx
      rw [ev_and, ev_mem_op, ev_mem_op, bval, bval, bval] at hx
      obtain ⟨hxC,hxW⟩ := hx
      obtain ⟨_,W',hW'fam,hxW',hxMin⟩ := (hC_iff x).mp hxC
      have hWW' : W' = W := hDisj W' W hW'fam hW ⟨x,hxW',hxW⟩
      subst hWW'
      by_contra hxm
      obtain ⟨q1,hq1,hp1⟩ := hmMin x.1 hxW (fun h => hxm (Subtype.ext h))
      obtain ⟨q2,hq2,hp2⟩ := hxMin mL hmW (Ne.symm hxm)
      exact hRasym m x.1 (hWX m hmW) (hWX x.1 hxW) ⟨⟨q1,hq1,hp1⟩, ⟨q2,hq2,hp2⟩⟩
  -- Assemble P and verify all axioms of ZFC in ({x // P x}, memL)
  refine ⟨φP,?_⟩
  have heq : (fun x => exEv.choose μ ![x] nilE φP) = P :=
    funext fun x => propext (hφP_iff x).symm
  rw [heq]
  refine ⟨hPTrans,?_,?_⟩
  · intro ψ hψ
    rcases hψ with hψZF | hψAC
    · exact hz ψ hψZF
    · have hEq : ψ = Axiom.choice := hψAC
      rw [hEq]
      exact hChoiceL
  · intro A hA
    obtain ⟨Y,hY,hAY⟩ := hCoverS A hA
    exact ⟨Y,hStageInP Y hY,hAY⟩
end C14Cert
end

/- Transfer of elementary classes through a quotient and a definable inner model. -/

section
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/reductions/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.lean#L1-L1001 (via LTS Wiki)
namespace RegZF
open C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
lemma zf_rep {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ)
    (φ : SetTheorySemiproposition 2) (ε : ℕ → V)
    (hfunc : ∀ x : V, ∃! y : V, exEv.choose mem ![x, y] ε φ) (X : V) :
    ∃ Y : V, ∀ y : V, mem y Y ↔ ∃ x : V, mem x X ∧ exEv.choose mem ![x, y] ε φ := by
  obtain ⟨v0, _⟩ := zf_empty hZF
  have h := hZF (Axiom.replacementSchema φ) (ZermeloFraenkel.axiom_of_replacement φ)
  unfold Axiom.replacementSchema at h
  have h1 := (ev_univCl_iff mem v0 _).mp h ε; rw [ev_imp] at h1
  have hdom : exEv.choose mem Fin.elim0 ε “∀ x, ∃! y, !φ x y” := by
    rw [ev_all]; intro x; rw [ev_existsUnique]
    obtain ⟨y, hy, huniq⟩ := hfunc x
    refine ⟨y, ?_, fun z hz => ?_⟩
    · dsimp only; rw [ev_subst]; refine (ev_congr mem φ ?_ rfl).mpr hy
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    · dsimp only at hz; rw [ev_subst] at hz; apply huniq z
      refine (ev_congr mem φ ?_ rfl).mp hz
      funext i; fin_cases i <;> exact tv_bvar _ _ _
  have h2 := h1 hdom; rw [ev_all] at h2; have h3 := h2 X; rw [ev_exs] at h3
  obtain ⟨Y, hY⟩ := h3; refine ⟨Y, fun y => ?_⟩; rw [ev_all] at hY; have hy := hY y
  rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar] at hy
  refine hy.trans (exists_congr fun x => and_congr Iff.rfl ?_)
  rw [ev_subst]; refine ev_congr mem φ ?_ rfl
  funext i; fin_cases i <;> exact tv_bvar _ _ _

end RegZF
end

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H2.lean#L4-L984 (via LTS Wiki)
-- Credit: @bigdegenenergy

/-
The theory K interprets `𝗭𝗙` on an extensional quotient.

Write `El y x` if some element of `x` is a singleton of `y`. A set that is not a singleton can then be a tag:
the instances of K give a collection set together with a tag, and the tag has no effect on `El`. Thus `El` satisfies
exact strong collection (`KK.sc`), separation, pairing, transitive closure and a weak power set, without extensionality.

`Bs x y` says that `x` and `y` are bisimilar. The witness is a transitive set `D` and a set `P` of classes, thus no
ordered pairs are necessary. `Bs` is an equivalence (`KK.bs_trans`) and satisfies extensionality (`KK.bs_ext`).
`WF` selects the well-founded sets. The quotient of the well-founded sets by `Bs` is a model of `𝗭𝗙` (`IQ.model`).
Sets that are not well-founded go to the empty set.
-/
namespace KQuot
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
open C14Cert RegZF
/- ## Definability -/
/-- uniform parameter-free definability -/
def Un (k : ℕ) (R : ∀ (V : Type) (_ : V → V → Prop), (Fin k → V) → Prop) : Prop :=
  ∃ φ : SetTheorySemisentence k, ∀ V m e, exEv.choose m e Empty.elim φ ↔ R V m e

/-- terms: a variable or a parameter -/
def Tm {V : Type} {k : ℕ} (t : (Fin k → V) → V) : Prop :=
  (∃ i, t = fun e => e i) ∨ ∃ c, t = fun _ => c

/-- definability with parameters in a structure -/
def Df {V : Type} (m : V → V → Prop) {k : ℕ} (R : (Fin k → V) → Prop) : Prop :=
  ∃ (φ : SetTheorySemiproposition k) (ε : ℕ → V), ∀ e, exEv.choose m e ε φ ↔ R e

lemma cons_eta {V : Type} {k : ℕ} (e : Fin (k + 1) → V) : (e 0 :> fun i => e i.succ) = e := by
  funext i; cases i using Fin.cases <;> rfl

lemma Un.and {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e ∧ S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a ⋏ b, fun V m e => by rw [ev_and, ha, hb]⟩
lemma Un.or {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e ∨ S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a ⋎ b, fun V m e => by rw [ev_or, ha, hb]⟩
lemma Un.imp {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e → S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a 🡒 b, fun V m e => by rw [ev_imp, ha, hb]⟩
lemma Un.iff {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e ↔ S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a 🡘 b, fun V m e => by rw [ev_iff, ha, hb]⟩
lemma Un.not {k R} (h1 : Un k R) : Un k (fun V m e => ¬ R V m e) := by
  obtain ⟨a, ha⟩ := h1
  exact ⟨∼a, fun V m e => by rw [ev_neg, ha]⟩
lemma Un.mem {k} (i j : Fin k) : Un k (fun _ m e => m (e i) (e j)) :=
  ⟨Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#i, #j], fun V m e => by
    rw [ev_mem_op, tv_bvar, tv_bvar]⟩
lemma Un.eq {k} (i j : Fin k) : Un k (fun _ _ e => e i = e j) :=
  ⟨Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#i, #j], fun V m e => by
    rw [ev_eq_op, tv_bvar, tv_bvar]⟩
lemma Un.all {k} {R : ∀ (V : Type) (_ : V → V → Prop), V → (Fin k → V) → Prop}
    (h : Un (k + 1) (fun V m e => R V m (e 0) (fun i => e i.succ))) :
    Un k (fun V m e => ∀ d, R V m d e) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨∀¹ a, fun V m e => by rw [ev_all]; exact forall_congr' fun d => ha V m (d :> e)⟩
lemma Un.ex {k} {R : ∀ (V : Type) (_ : V → V → Prop), V → (Fin k → V) → Prop}
    (h : Un (k + 1) (fun V m e => R V m (e 0) (fun i => e i.succ))) :
    Un k (fun V m e => ∃ d, R V m d e) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨∃¹ a, fun V m e => by rw [ev_exs]; exact exists_congr fun d => ha V m (d :> e)⟩
lemma Un.rw {k n} {R} (h : Un n R) (s : Fin n → Fin k) : Un k (fun V m e => R V m (fun i => e (s i))) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a ⇜ (fun i => #(s i)), fun V m e => by
    refine (ev_subst _ _ _ _ _).trans (Iff.trans ?_ (ha _ _ _)); exact ev_congr m a (funext fun i => tv_bvar _ _ _) rfl⟩

section
variable {V : Type} {m : V → V → Prop}
lemma Tm.v {k} (i : Fin k) : Tm (fun e : Fin k → V => e i) := Or.inl ⟨i, rfl⟩
lemma Tm.c {k} (c : V) : Tm (fun _ : Fin k → V => c) := Or.inr ⟨c, rfl⟩
lemma Df.two {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) :
    ∃ (φ ψ : SetTheorySemiproposition k) (ε : ℕ → V),
      (∀ e, exEv.choose m e ε φ ↔ R e) ∧ ∀ e, exEv.choose m e ε ψ ↔ S e := by
  obtain ⟨a, x, ha⟩ := h1; obtain ⟨b, y, hb⟩ := h2
  refine ⟨(Rew.bind (fun i => #i) (fun n => &(2 * n)) : Rew ℒₛₑₜ ℕ k ℕ k) ▹ a,
    (Rew.bind (fun i => #i) (fun n => &(2 * n + 1)) : Rew ℒₛₑₜ ℕ k ℕ k) ▹ b,
    fun n => if n % 2 = 0 then x (n / 2) else y (n / 2), fun e => ?_, fun e => ?_⟩
  · rw [ev_rew, ← ha]
    refine ev_congr m a (funext fun i => ?_) (funext fun n => ?_)
    · exact tv_bvar _ _ _
    · refine (tv_fvar _ _ _).trans ?_; rw [if_pos (by omega)]; congr 1; omega
  · rw [ev_rew, ← hb]
    refine ev_congr m b (funext fun i => ?_) (funext fun n => ?_)
    · exact tv_bvar _ _ _
    · refine (tv_fvar _ _ _).trans ?_; rw [if_neg (by omega)]; congr 1; omega
lemma Df.and {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e ∧ S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a ⋏ b, ε, fun e => by rw [ev_and, ha, hb]⟩
lemma Df.or {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e ∨ S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a ⋎ b, ε, fun e => by rw [ev_or, ha, hb]⟩
lemma Df.imp {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e → S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a 🡒 b, ε, fun e => by rw [ev_imp, ha, hb]⟩
lemma Df.iff {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e ↔ S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a 🡘 b, ε, fun e => by rw [ev_iff, ha, hb]⟩
lemma Df.not {k} {R : (Fin k → V) → Prop} (h1 : Df m R) : Df m (fun e => ¬ R e) := by
  obtain ⟨a, ε, ha⟩ := h1
  exact ⟨∼a, ε, fun e => by rw [ev_neg, ha]⟩
lemma Df.all {k} {R : V → (Fin k → V) → Prop}
    (h : Df m (fun e : Fin (k + 1) → V => R (e 0) (fun i => e i.succ))) :
    Df m (fun e => ∀ d, R d e) := by
  obtain ⟨a, ε, ha⟩ := h
  exact ⟨∀¹ a, ε, fun e => by rw [ev_all]; exact forall_congr' fun d => ha (d :> e)⟩
lemma Df.ex {k} {R : V → (Fin k → V) → Prop}
    (h : Df m (fun e : Fin (k + 1) → V => R (e 0) (fun i => e i.succ))) :
    Df m (fun e => ∃ d, R d e) := by
  obtain ⟨a, ε, ha⟩ := h
  exact ⟨∃¹ a, ε, fun e => by rw [ev_exs]; exact exists_congr fun d => ha (d :> e)⟩
lemma Un.df [Nonempty V] {n k} {R} (h : Un n R) (t : Fin n → (Fin k → V) → V) (ht : ∀ i, Tm (t i)) :
    Df m (fun e => R V m (fun i => t i e)) := by
  obtain ⟨a, ha⟩ := h
  have : ∃ (τ : Fin n → Semiterm ℒₛₑₜ ℕ k) (ε : ℕ → V), ∀ i e, exTv.choose e ε (τ i) = t i e := by
    refine ⟨fun i => if h : ∃ j, t i = fun e => e j then #h.choose else &i.val,
      fun x => if h : ∃ (hx : x < n) (c : V), t ⟨x, hx⟩ = fun _ => c then h.choose_spec.choose
        else Classical.arbitrary V, fun i e => ?_⟩
    by_cases h : ∃ j, t i = fun e => e j
    · dsimp only; rw [dif_pos h, tv_bvar]; exact (congrFun h.choose_spec e).symm
    · dsimp only; rw [dif_neg h, tv_fvar]
      have h' : ∃ (hx : i.val < n) (c : V), t ⟨i.val, hx⟩ = fun _ => c := ⟨i.2, (ht i).resolve_left h⟩
      rw [dif_pos h']; exact (congrFun h'.choose_spec.choose_spec e).symm
  obtain ⟨τ, ε, hτ⟩ := this
  refine ⟨(Rew.bind τ Empty.elim : Rew ℒₛₑₜ Empty n ℕ k) ▹ a, ε, fun e => ?_⟩
  rw [ev_rew]; refine Iff.trans ?_ (ha _ _ _)
  refine ev_congr m a (funext fun i => ?_) (funext fun x => x.elim)
  exact hτ i e
/-- substitution into a definable relation -/
lemma Df.sub {n k} {R : (Fin n → V) → Prop} (h : Df m R) (t : Fin n → (Fin k → V) → V) (ht : ∀ i, Tm (t i)) :
    Df m (fun e => R (fun i => t i e)) := by
  obtain ⟨a, δ, ha⟩ := h
  have : ∃ (τ : Fin n → Semiterm ℒₛₑₜ ℕ k) (ε : ℕ → V), (∀ x, ε (x + n) = δ x) ∧
      ∀ i e, exTv.choose e ε (τ i) = t i e := by
    refine ⟨fun i => if h : ∃ j, t i = fun e => e j then #h.choose else &i.val,
      fun x => if h : ∃ (hx : x < n) (c : V), t ⟨x, hx⟩ = fun _ => c then h.choose_spec.choose
        else δ (x - n), fun x => ?_, fun i e => ?_⟩
    · have : ¬ ∃ (hx : x + n < n) (c : V), t ⟨x + n, hx⟩ = fun _ => c := by rintro ⟨hx, -⟩; omega
      dsimp only; rw [dif_neg this, Nat.add_sub_cancel]
    by_cases h : ∃ j, t i = fun e => e j
    · dsimp only; rw [dif_pos h, tv_bvar]; exact (congrFun h.choose_spec e).symm
    · dsimp only; rw [dif_neg h, tv_fvar]
      have h' : ∃ (hx : i.val < n) (c : V), t ⟨i.val, hx⟩ = fun _ => c := ⟨i.2, (ht i).resolve_left h⟩
      rw [dif_pos h']; exact (congrFun h'.choose_spec.choose_spec e).symm
  obtain ⟨τ, ε, hδ, hτ⟩ := this
  refine ⟨(Rew.bind τ (fun x => &(x + n)) : Rew ℒₛₑₜ ℕ n ℕ k) ▹ a, ε, fun e => ?_⟩
  rw [ev_rew]; refine Iff.trans ?_ (ha _)
  refine ev_congr m a (funext fun i => ?_) (funext fun x => ?_)
  · exact hτ i e
  · exact (tv_fvar _ _ _).trans (hδ x)
lemma Df.sub1 {k} {R : V → Prop} (h : Df m (fun e : Fin 1 → V => R (e 0)))
    {a : (Fin k → V) → V} (ha : Tm a) : Df m (fun e => R (a e)) :=
  h.sub ![a] (by intro i; fin_cases i; exact ha)
lemma Df.sub2 {k} {R : V → V → Prop} (h : Df m (fun e : Fin 2 → V => R (e 0) (e 1)))
    {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) : Df m (fun e => R (a e) (b e)) :=
  h.sub ![a, b] (by intro i; fin_cases i <;> assumption)
variable [Nonempty V]
lemma Df.cst {k} (p : Prop) : Df m (fun _ : Fin k → V => p) := by
  by_cases h : p
  · exact ⟨⊤, fun _ => Classical.arbitrary V, fun e => by rw [ev_verum]; simp [h]⟩
  · exact ⟨⊥, fun _ => Classical.arbitrary V, fun e => by rw [ev_falsum]; simp [h]⟩
lemma Un.df1 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → Prop} (h : Un 1 (fun V m e => p V m (e 0)))
    {a : (Fin k → V) → V} (ha : Tm a) : Df m (fun e => p V m (a e)) :=
  h.df ![a] (by intro i; fin_cases i; exact ha)
lemma Un.df2 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → V → Prop} (h : Un 2 (fun V m e => p V m (e 0) (e 1)))
    {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) : Df m (fun e => p V m (a e) (b e)) :=
  h.df ![a, b] (by intro i; fin_cases i <;> assumption)
lemma Df.mem {k} {s t : (Fin k → V) → V} (h1 : Tm s) (h2 : Tm t) : Df m (fun e => m (s e) (t e)) :=
  Un.df2 (p := fun _ m a b => m a b) (Un.mem 0 1) h1 h2
lemma Df.eq {k} {s t : (Fin k → V) → V} (h1 : Tm s) (h2 : Tm t) : Df m (fun e => s e = t e) :=
  Un.df2 (p := fun _ _ a b => a = b) (Un.eq 0 1) h1 h2
lemma Un.df3 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → V → V → Prop} (h : Un 3 (fun V m e => p V m (e 0) (e 1) (e 2)))
    {a b c : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) : Df m (fun e => p V m (a e) (b e) (c e)) :=
  h.df ![a, b, c] (by intro i; fin_cases i <;> assumption)

/-- `𝗭𝗙` holds in `(V, m)` -/
def Z (V : Type) (m : V → V → Prop) : Prop := ∀ ψ ∈ 𝗭𝗙, exEv.choose m Fin.elim0 Empty.elim ψ

end

/- ## The predicates of the interpretation -/
def Sg {V : Type} (m : V → V → Prop) (t x : V) : Prop := ∀ z, m z x ↔ z = t
lemma un_Sg : Un 2 (fun _ m e => Sg m (e 0) (e 1)) := by unfold Sg; with_reducible repeat (first | refine Un.mem _ _ | refine Un.eq _ _ | refine Un.iff ?_ ?_ | refine Un.all ?_)
lemma Un.Sg {k} (i j : Fin k) : Un k (fun _ m e => Sg m (e i) (e j)) := un_Sg.rw ![i, j]
lemma Df.Sg {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) :
    Df m (fun e => Sg m (a e) (b e)) := un_Sg.df2 (p := fun _ m => KQuot.Sg m) ha hb
def El {V : Type} (m : V → V → Prop) (y x : V) : Prop := ∃ s, Sg m y s ∧ m s x
lemma un_El : Un 2 (fun _ m e => El m (e 0) (e 1)) := by unfold El; with_reducible repeat (first | refine Un.mem _ _ | refine Un.and ?_ ?_ | refine Un.ex ?_ | refine Un.Sg _ _)
lemma Un.El {k} (i j : Fin k) : Un k (fun _ m e => El m (e i) (e j)) := un_El.rw ![i, j]
lemma Df.El {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) :
    Df m (fun e => El m (a e) (b e)) := un_El.df2 (p := fun _ m => KQuot.El m) ha hb
def Eqp {V : Type} (m : V → V → Prop) (P u v : V) : Prop := ∀ c, El m c P → (El m u c ↔ El m v c)
lemma un_Eqp : Un 3 (fun _ m e => Eqp m (e 0) (e 1) (e 2)) := by unfold Eqp; with_reducible repeat (first | refine Un.iff ?_ ?_ | refine Un.imp ?_ ?_ | refine Un.all ?_ | refine Un.El _ _)
lemma Un.Eqp {k} (i j l : Fin k) : Un k (fun _ m e => Eqp m (e i) (e j) (e l)) := un_Eqp.rw ![i, j, l]
lemma Df.Eqp {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b c : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) :
    Df m (fun e => Eqp m (a e) (b e) (c e)) := un_Eqp.df3 (p := fun _ m => KQuot.Eqp m) ha hb hc
def Trn {V : Type} (m : V → V → Prop) (D : V) : Prop := ∀ u, El m u D → ∀ a, El m a u → El m a D
lemma un_Trn : Un 1 (fun _ m e => Trn m (e 0)) := by unfold Trn; with_reducible repeat (first | refine Un.imp ?_ ?_ | refine Un.all ?_ | refine Un.El _ _)
lemma Un.Trn {k} (i : Fin k) : Un k (fun _ m e => Trn m (e i)) := un_Trn.rw ![i]
def Bs {V : Type} (m : V → V → Prop) (x y : V) : Prop := ∃ D P, Trn m D ∧ El m x D ∧ El m y D ∧ Eqp m P x y ∧ ∀ u v, El m u D → El m v D → Eqp m P u v → ∀ a, El m a u → ∃ b, El m b v ∧ Eqp m P a b
lemma un_Bs : Un 2 (fun _ m e => Bs m (e 0) (e 1)) := by unfold Bs; with_reducible repeat (first | refine Un.and ?_ ?_ | refine Un.imp ?_ ?_ | refine Un.all ?_ | refine Un.ex ?_ | refine Un.El _ _ | refine Un.Eqp _ _ _ | refine Un.Trn _)
lemma Un.Bs {k} (i j : Fin k) : Un k (fun _ m e => Bs m (e i) (e j)) := un_Bs.rw ![i, j]
lemma Df.Bs {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) :
    Df m (fun e => Bs m (a e) (b e)) := un_Bs.df2 (p := fun _ m => KQuot.Bs m) ha hb
def WF {V : Type} (m : V → V → Prop) (x : V) : Prop := ∀ c, El m x c → ∃ y, El m y c ∧ ∀ z, El m z y → ¬ El m z c
lemma un_WF : Un 1 (fun _ m e => WF m (e 0)) := by unfold WF; with_reducible repeat (first | refine Un.and ?_ ?_ | refine Un.not ?_ | refine Un.imp ?_ ?_ | refine Un.all ?_ | refine Un.ex ?_ | refine Un.El _ _)
lemma Un.WF {k} (i : Fin k) : Un k (fun _ m e => WF m (e i)) := un_WF.rw ![i]
lemma Df.WF {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a : (Fin k → V) → V} (ha : Tm a) :
    Df m (fun e => WF m (a e)) := un_WF.df1 (p := fun _ m => KQuot.WF m) ha
def Nm {V : Type} (m : V → V → Prop) (x x' : V) : Prop := (WF m x ∧ x' = x) ∨ (¬ WF m x ∧ ∀ z, ¬ El m z x')
lemma un_Nm : Un 2 (fun _ m e => Nm m (e 0) (e 1)) := by unfold Nm; with_reducible repeat (first | refine Un.eq _ _ | refine Un.and ?_ ?_ | refine Un.or ?_ ?_ | refine Un.not ?_ | refine Un.all ?_ | refine Un.El _ _ | refine Un.WF _)
lemma Un.Nm {k} (i j : Fin k) : Un k (fun _ m e => Nm m (e i) (e j)) := un_Nm.rw ![i, j]
def Suc {V : Type} (m : V → V → Prop) (n n' : V) : Prop := ∀ z, El m z n' ↔ El m z n ∨ z = n
lemma un_Suc : Un 2 (fun _ m e => Suc m (e 0) (e 1)) := by unfold Suc; with_reducible repeat (first | refine Un.eq _ _ | refine Un.or ?_ ?_ | refine Un.iff ?_ ?_ | refine Un.all ?_ | refine Un.El _ _)
lemma Df.Suc {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) :
    Df m (fun e => Suc m (a e) (b e)) := un_Suc.df2 (p := fun _ m => KQuot.Suc m) ha hb
def Eqq {V : Type} (m : V → V → Prop) (x y : V) : Prop := ∃ x' y', Nm m x x' ∧ Nm m y y' ∧ Bs m x' y'
lemma un_Eqq : Un 2 (fun _ m e => Eqq m (e 0) (e 1)) := by unfold Eqq; with_reducible repeat (first | refine Un.and ?_ ?_ | refine Un.ex ?_ | refine Un.Bs _ _ | refine Un.Nm _ _)
lemma Df.Eqq {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) :
    Df m (fun e => Eqq m (a e) (b e)) := un_Eqq.df2 (p := fun _ m => KQuot.Eqq m) ha hb
def Ep {V : Type} (m : V → V → Prop) (x y : V) : Prop := WF m y ∧ ∃ x', Nm m x x' ∧ ∃ y', Bs m x' y' ∧ El m y' y
lemma un_Ep : Un 2 (fun _ m e => Ep m (e 0) (e 1)) := by unfold Ep; with_reducible repeat (first | refine Un.and ?_ ?_ | refine Un.ex ?_ | refine Un.El _ _ | refine Un.Bs _ _ | refine Un.WF _ | refine Un.Nm _ _)
lemma Df.Ep {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) :
    Df m (fun e => Ep m (a e) (b e)) := un_Ep.df2 (p := fun _ m => KQuot.Ep m) ha hb
namespace KS
variable {A : Type} {R : A → A → Prop}
def KF (R : A → A → Prop) (F : A → A → Prop) : Prop := ∀ a b, ∃ C, (F a b → R b C) ∧ ∀ u, R u C →
  (∃ x, F x u) ∧ ∀ x, (∀ z, R z x → R z u) → ∀ y, F x y → ∃ z, F x z ∧ R z C

lemma empty [Nonempty A] (h : KF R fun _ _ => False) : ∃ e, ∀ x, ¬ R x e := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨C, -, h⟩ := h a a
  exact ⟨C, fun x hx => (h x hx).1.elim fun _ => id⟩

lemma single (b : A) (h : KF R fun _ y => y = b) : ∃ s, Sg R b s := by
  obtain ⟨C, h0, h⟩ := h b b
  exact ⟨C, fun z => ⟨fun hz => (h z hz).1.elim fun _ => id, fun e => e ▸ h0 rfl⟩⟩

lemma pair (a b : A) (h : KF R fun x y => (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (hs : KF R fun _ y => y = b) : ∃ s, ∀ z, R z s ↔ z = a ∨ z = b := by
  by_cases hab : a = b
  · subst hab; obtain ⟨s, h⟩ := single a hs; exact ⟨s, fun z => by simp [h z]⟩
  obtain ⟨C, h0, h⟩ := h b a
  have ha := h0 (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨z, hz, hC⟩ := (h a ha).2 a (fun _ => id) b (Or.inl ⟨rfl, rfl⟩)
  have hb : R b C := by
    rcases hz with ⟨-, rfl⟩ | ⟨e, -⟩
    · exact hC
    · exact (hab e).elim
  refine ⟨C, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨x, h | h⟩ := (h z hz).1
    exacts [Or.inr h.2, Or.inl h.2]
  · rintro (rfl | rfl) <;> assumption

/-- Exact power set. -/
lemma power (b : A) (h : KF R fun x y => x = y ∧ ∀ z, R z y → R z b) :
    ∃ P, ∀ u, R u P ↔ ∀ z, R z u → R z b := by
  obtain ⟨C, h0, h⟩ := h b b
  have hb := h0 ⟨rfl, fun _ => id⟩
  refine ⟨C, fun u => ⟨fun hu => (h u hu).1.elim fun _ => And.right, fun hu => ?_⟩⟩
  obtain ⟨z, ⟨rfl, -⟩, hz⟩ := (h b hb).2 u hu u ⟨rfl, hu⟩
  exact hz

/-- Tagged collection: `b` itself is the tag. -/
lemma coll (b e : A) (he : ∀ x, ¬ R x e) (G : A → A → Prop) (hs : ∀ t, ∃ s, Sg R t s)
    (h : KF R fun x y => (∃ t, R t b ∧ Sg R t x ∧ G t y) ∨ (x = e ∧ y = b)) :
    ∃ C, R b C ∧ (∀ y, R y C → y = b ∨ ∃ t, R t b ∧ G t y) ∧
      ∀ t, R t b → (∃ y, G t y) → ∃ y, G t y ∧ R y C := by
  obtain ⟨C, h0, h⟩ := h e b
  have hb := h0 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨C, hb, fun y hy => ?_, fun t ht ⟨y, hy⟩ => ?_⟩
  · obtain ⟨x, ⟨t, ht, -, hg⟩ | h⟩ := (h y hy).1
    exacts [Or.inr ⟨t, ht, hg⟩, Or.inl h.2]
  · obtain ⟨s, hs⟩ := hs t
    obtain ⟨z, h | h, hz⟩ := (h b hb).2 s (fun z hz => (hs z).1 hz ▸ ht) y (Or.inl ⟨t, ht, hs, hy⟩)
    · obtain ⟨t', -, h1, h2⟩ := h
      obtain rfl := (h1 t).1 ((hs t).2 rfl)
      exact ⟨z, h2, hz⟩
    · exact (he t (h.1 ▸ (hs t).2 rfl)).elim

/-- Tagged separation: `C = {b} ∪ {t ∈ b : φ t}`. -/
lemma sep (b e : A) (he : ∀ x, ¬ R x e) (φ : A → Prop) (hs : ∀ t, ∃ s, Sg R t s)
    (h : KF R fun x y => (∃ t, R t b ∧ Sg R t x ∧ (y = t ∧ φ t)) ∨ (x = e ∧ y = b)) :
    ∃ C, ∀ y, R y C ↔ y = b ∨ (R y b ∧ φ y) := by
  obtain ⟨C, h0, h1, h2⟩ := coll b e he (fun t y => y = t ∧ φ t) hs h
  refine ⟨C, fun y => ⟨fun hy => (h1 y hy).imp_right ?_, ?_⟩⟩
  · rintro ⟨t, ht, rfl, hp⟩; exact ⟨ht, hp⟩
  · rintro (rfl | ⟨hy, hp⟩)
    · exact h0
    · obtain ⟨z, ⟨rfl, -⟩, hz⟩ := h2 y hy ⟨y, rfl, hp⟩; exact hz

/-- Each `b` is in a transitive set. -/
lemma trans (b e : A) (he : ∀ x, ¬ R x e) (hs : ∀ t, ∃ s, Sg R t s)
    (h : KF R fun x y => Sg R y x ∨ (x = e ∧ y = b)) :
    ∃ C, R b C ∧ ∀ u, R u C → ∀ t, R t u → R t C := by
  obtain ⟨C, h0, h⟩ := h e b
  refine ⟨C, h0 (Or.inr ⟨rfl, rfl⟩), fun u hu t ht => ?_⟩
  obtain ⟨s, hs⟩ := hs t
  obtain ⟨z, h | h, hz⟩ := (h u hu).2 s (fun z hz => (hs z).1 hz ▸ ht) t (Or.inl hs)
  · obtain rfl := (h t).1 ((hs t).2 rfl); exact hz
  · exact (he t (h.1 ▸ (hs t).2 rfl)).elim

end KS
section
variable {A : Type} {m : A → A → Prop}
/-- the schema K -/
structure KK {A : Type} (m : A → A → Prop) : Prop where
  ne : Nonempty A
  ir : ∀ x, ¬ m x x
  k : ∀ F : A → A → Prop, Df m (fun e : Fin 2 → A => F (e 0) (e 1)) → KS.KF m F
variable (H : KK m)

lemma KK.emp (H : KK m) : ∃ e, ∀ x, ¬ m x e := by
  have := H.ne
  exact KS.empty (H.k _ (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.cst _)))
lemma KK.sg (H : KK m) (b : A) : ∃ s, Sg m b s := by
  have := H.ne
  exact KS.single b (H.k _ (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.eq ?_ ?_)))
lemma KK.pr (H : KK m) (a b : A) : ∃ s, ∀ z, m z s ↔ z = a ∨ z = b := by
  have := H.ne
  exact KS.pair a b (H.k _ (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.eq ?_ ?_ | refine Df.and ?_ ?_ | refine Df.or ?_ ?_))) (H.k _ (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.eq ?_ ?_ | refine Df.and ?_ ?_ | refine Df.or ?_ ?_)))
lemma Sg.inj (_H : KK m) {a b s : A} (h1 : Sg m a s) (h2 : Sg m b s) : a = b := (h2 a).1 ((h1 a).2 rfl)
lemma KK.nons (H : KK m) (b : A) : ∃ b', (∀ z, m z b → m z b') ∧ ∀ t, ¬ Sg m t b' := by
  by_cases h : ∃ t, Sg m t b
  · obtain ⟨t, ht⟩ := h
    obtain ⟨e, he⟩ := H.emp
    obtain ⟨s, hs⟩ := H.sg e
    have : ∃ a, a ≠ t := by
      by_cases h : e = t
      · exact ⟨s, fun h' => he e (by have := (hs e).2 rfl; rwa [h', ← h] at this)⟩
      · exact ⟨e, h⟩
    obtain ⟨a, ha⟩ := this
    obtain ⟨p, hp⟩ := H.pr a t
    refine ⟨p, fun z hz => (hp z).2 (Or.inr ((ht z).1 hz)), fun u hu => ha ?_⟩
    exact ((hu a).1 ((hp a).2 (Or.inl rfl))).trans ((hu t).1 ((hp t).2 (Or.inr rfl))).symm
  · exact ⟨b, fun _ => id, fun t ht => h ⟨t, ht⟩⟩
/-- strong collection for `El` -/
lemma KK.sc (H : KK m) {G : A → A → Prop} (hG : Df m (fun e : Fin 2 → A => G (e 0) (e 1))) (b : A) :
    ∃ C, (∀ y, El m y C → ∃ t, El m t b ∧ G t y) ∧ ∀ t, El m t b → (∃ y, G t y) → ∃ y, G t y ∧ El m y C := by
  have := H.ne
  obtain ⟨e, he⟩ := H.emp
  obtain ⟨b', hb, hn⟩ := H.nons b
  obtain ⟨C, h0, h⟩ := H.k (fun x y => (∃ s t y0, m s b ∧ Sg m t s ∧ Sg m s x ∧ G t y0 ∧ Sg m y0 y) ∨ (x = e ∧ y = b'))
    (by with_reducible repeat first | refine Df.sub2 (R := G) hG ?_ ?_ | (first | exact Tm.v _ | exact Tm.c _ | refine Df.mem ?_ ?_ | refine Df.eq ?_ ?_ | refine Df.and ?_ ?_ | refine Df.or ?_ ?_ | refine Df.ex ?_ | refine Df.Sg ?_ ?_)) e b'
  have hb' := h0 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨C, ?_, ?_⟩
  · rintro y ⟨s, hs, hC⟩
    obtain ⟨x, ⟨s', t, y0, h1, h2, -, h4, h5⟩ | h1⟩ := (h s hC).1
    · obtain rfl := h5.inj H hs
      exact ⟨t, ⟨s', h2, h1⟩, h4⟩
    · exact (hn y (h1.2 ▸ hs)).elim
  · rintro t ⟨s, hs, hsb⟩ ⟨y0, hy⟩
    obtain ⟨x, hx⟩ := H.sg s
    obtain ⟨y, hyy⟩ := H.sg y0
    obtain ⟨z, h1 | h1, hz⟩ := (h b' hb').2 x (fun z hz => (hx z).1 hz ▸ hb _ hsb) y
      (Or.inl ⟨s, t, y0, hsb, hs, hx, hy, hyy⟩)
    · obtain ⟨s', t', y1, -, h2, h3, h4, h5⟩ := h1
      obtain rfl := h3.inj H hx
      obtain rfl := h2.inj H hs
      exact ⟨y1, h4, z, h5, hz⟩
    · exact (he s (h1.1 ▸ (hx s).2 rfl)).elim
lemma KK.sep (H : KK m) {p : A → Prop} (hp : Df m (fun e : Fin 1 → A => p (e 0))) (b : A) :
    ∃ C, ∀ y, El m y C ↔ El m y b ∧ p y := by
  have := H.ne
  obtain ⟨C, h1, h2⟩ := H.sc (G := fun t y => y = t ∧ p t)
    (by with_reducible repeat first | refine Df.sub1 (R := p) hp ?_ | (first | exact Tm.v _ | exact Tm.c _ | refine Df.eq ?_ ?_ | refine Df.and ?_ ?_)) b
  refine ⟨C, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨t, h3, rfl, h4⟩ := h1 y hy; exact ⟨h3, h4⟩
  · obtain ⟨z, ⟨rfl, -⟩, hz⟩ := h2 y hy.1 ⟨y, rfl, hy.2⟩; exact hz
lemma KK.pE (H : KK m) (a b : A) : ∃ s, ∀ z, El m z s ↔ z = a ∨ z = b := by
  obtain ⟨sa, ha⟩ := H.sg a; obtain ⟨sb, hb⟩ := H.sg b
  obtain ⟨c, hc⟩ := H.pr sa sb
  refine ⟨c, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs, h⟩
    rcases (hc s).1 h with rfl | rfl
    exacts [Or.inl (hs.inj H ha), Or.inr (hs.inj H hb)]
  · rintro (rfl | rfl)
    exacts [⟨sa, ha, (hc _).2 (Or.inl rfl)⟩, ⟨sb, hb, (hc _).2 (Or.inr rfl)⟩]
/-- each set is in a transitive set -/
lemma KK.tc (H : KK m) (x : A) : ∃ D, El m x D ∧ Trn m D := by
  have := H.ne
  obtain ⟨e, he⟩ := H.emp
  obtain ⟨s, hs⟩ := H.sg x
  obtain ⟨C, h1, h2⟩ := KS.trans s e he H.sg (H.k _ (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.eq ?_ ?_ | refine Df.and ?_ ?_ | refine Df.or ?_ ?_ | refine Df.Sg ?_ ?_)))
  refine ⟨C, ⟨s, hs, h1⟩, ?_⟩
  rintro u ⟨t, ht, htC⟩ a ⟨r, hr, hra⟩
  exact ⟨r, hr, h2 u (h2 t htC u ((ht u).2 rfl)) r hra⟩
lemma KK.ins (H : KK m) (a b : A) : ∃ C, ∀ y, El m y C ↔ El m y b ∨ y = a := by
  have := H.ne
  obtain ⟨p, hp⟩ := H.pE a b
  obtain ⟨D, hD, ht⟩ := H.tc p
  obtain ⟨C, hC⟩ := H.sep (p := fun y => El m y b ∨ y = a) (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.eq ?_ ?_ | refine Df.or ?_ ?_ | refine Df.El ?_ ?_)) D
  refine ⟨C, fun y => (hC y).trans ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  rcases h with h | rfl
  · exact ht b (ht p hD b ((hp b).2 (Or.inr rfl))) y h
  · exact ht p hD y ((hp y).2 (Or.inl rfl))
/-- weak power set for `El` -/
lemma KK.pow (H : KK m) (b : A) : ∃ P, ∀ x, (∀ a, El m a x → El m a b) → ∃ x', El m x' P ∧ ∀ a, El m a x' ↔ El m a x := by
  have := H.ne
  obtain ⟨e, he⟩ := H.emp
  obtain ⟨b', hb, hn⟩ := H.nons b
  obtain ⟨C, hC⟩ := KS.sep b' e he (fun s => m s b) H.sg (H.k _ (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.mem ?_ ?_ | refine Df.eq ?_ ?_ | refine Df.and ?_ ?_ | refine Df.or ?_ ?_ | refine Df.ex ?_ | refine Df.Sg ?_ ?_)))
  obtain ⟨Q, hQ⟩ := KS.power C (H.k _ (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.mem ?_ ?_ | refine Df.eq ?_ ?_ | refine Df.and ?_ ?_ | refine Df.imp ?_ ?_ | refine Df.all ?_)))
  obtain ⟨P, h0, h⟩ := H.k (fun x y => (∃ q, m q Q ∧ Sg m q x ∧ Sg m q y) ∨ (x = e ∧ y = Q)) (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.mem ?_ ?_ | refine Df.eq ?_ ?_ | refine Df.and ?_ ?_ | refine Df.or ?_ ?_ | refine Df.ex ?_ | refine Df.Sg ?_ ?_)) e Q
  have hQP := h0 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨P, fun x hx => ?_⟩
  obtain ⟨x', hx'⟩ := KS.sep b' e he (fun s => m s b ∧ ∃ a, Sg m a s ∧ El m a x) H.sg (H.k _ (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.mem ?_ ?_ | refine Df.eq ?_ ?_ | refine Df.and ?_ ?_ | refine Df.or ?_ ?_ | refine Df.ex ?_ | refine Df.Sg ?_ ?_ | refine Df.El ?_ ?_)))
  have hq : m x' Q := (hQ x').2 fun z hz => (hC z).2 (((hx' z).1 hz).imp_right fun h => ⟨h.1, h.2.1⟩)
  refine ⟨x', ?_, fun a => ⟨?_, fun ha => ?_⟩⟩
  · obtain ⟨s, hs⟩ := H.sg x'
    obtain ⟨z, h1 | h1, hz⟩ := (h Q hQP).2 s (fun z hz => (hs z).1 hz ▸ hq) s (Or.inl ⟨x', hq, hs, hs⟩)
    · obtain ⟨q, -, h2, h3⟩ := h1
      obtain rfl := h2.inj H hs
      exact ⟨z, h3, hz⟩
    · exact (he x' (h1.1 ▸ (hs x').2 rfl)).elim
  · rintro ⟨s, hs, h1⟩
    rcases (hx' s).1 h1 with rfl | ⟨-, -, a', h2, h3⟩
    · exact (hn a hs).elim
    · exact h2.inj H hs ▸ h3
  · obtain ⟨s, hs, h1⟩ := hx a ha
    exact ⟨s, hs, (hx' s).2 (Or.inr ⟨hb s h1, h1, a, hs, ha⟩)⟩
end

section
variable {A : Type} {m : A → A → Prop}
lemma Eqp.symm {P u v : A} (h : Eqp m P u v) : Eqp m P v u := fun c hc => (h c hc).symm
variable (H : KK m)

/-- a definable equivalence relation on a transitive set with the forward property is contained in `Bs` -/
lemma KK.mkB (H : KK m) {B : A → A → Prop} (hB : Df m (fun e : Fin 2 → A => B (e 0) (e 1))) {D : A} (hD : Trn m D)
    (hr : ∀ u, El m u D → B u u) (hs : ∀ u v, El m u D → El m v D → B u v → B v u)
    (ht : ∀ u v w, El m u D → El m v D → El m w D → B u v → B v w → B u w)
    (hf : ∀ u v, El m u D → El m v D → B u v → ∀ a, El m a u → ∃ b, El m b v ∧ B a b)
    {x y : A} (hx : El m x D) (hy : El m y D) (hxy : B x y) : Bs m x y := by
  have := H.ne
  obtain ⟨P, h1, h2⟩ := H.sc (G := fun t c => ∀ v, El m v c ↔ El m v D ∧ B t v)
    (by with_reducible repeat first | refine Df.sub2 (R := B) hB ?_ ?_ | (first | exact Tm.v _ | exact Tm.c _ | refine Df.and ?_ ?_ | refine Df.iff ?_ ?_ | refine Df.all ?_ | refine Df.El ?_ ?_)) D
  have key : ∀ u v, El m u D → El m v D → (Eqp m P u v ↔ B u v) := by
    intro u v hu hv
    constructor
    · intro h
      obtain ⟨c, hc, hcP⟩ := h2 u hu (H.sep (p := fun v => B u v)
        (by with_reducible repeat first | refine Df.sub2 (R := B) hB ?_ ?_ | (first | exact Tm.v _ | exact Tm.c _ | refine Df.eq ?_ ?_)) D)
      exact ((hc v).1 ((h c hcP).1 ((hc u).2 ⟨hu, hr u hu⟩))).2
    · intro h c hc
      obtain ⟨t, htD, hct⟩ := h1 c hc
      rw [hct u, hct v]
      exact ⟨fun h' => ⟨hv, ht t u v htD hu hv h'.2 h⟩, fun h' => ⟨hu, ht t v u htD hv hu h'.2 (hs u v hu hv h)⟩⟩
  refine ⟨D, P, hD, hx, hy, (key x y hx hy).2 hxy, fun u v hu hv huv a ha => ?_⟩
  obtain ⟨b, hb, hab⟩ := hf u v hu hv ((key u v hu hv).1 huv) a ha
  exact ⟨b, hb, (key a b (hD u hu a ha) (hD v hv b hb)).2 hab⟩
lemma KK.bs_refl (H : KK m) (x : A) : Bs m x x := by
  have := H.ne
  obtain ⟨D, hx, hD⟩ := H.tc x
  exact H.mkB (B := fun u v => u = v) (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.eq ?_ ?_)) hD (fun _ _ => rfl) (fun _ _ _ _ h => h.symm)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun u v _ _ h a ha => ⟨a, h ▸ ha, rfl⟩) hx hx rfl

lemma Bs.symm {x y : A} (h : Bs m x y) : Bs m y x := by
  obtain ⟨D, P, h1, h2, h3, h4, h5⟩ := h
  exact ⟨D, P, h1, h3, h2, h4.symm, h5⟩

lemma Bs.fwd {x y : A} (h : Bs m x y) : ∀ a, El m a x → ∃ b, El m b y ∧ Bs m a b := by
  obtain ⟨D, P, h1, h2, h3, h4, h5⟩ := h
  intro a ha
  obtain ⟨b, hb, hab⟩ := h5 x y h2 h3 h4 a ha
  exact ⟨b, hb, D, P, h1, h1 x h2 a ha, h1 y h3 b hb, hab, h5⟩
lemma KK.bs_trans (H : KK m) {x y z : A} (hxy : Bs m x y) (hyz : Bs m y z) : Bs m x z := by
  have := H.ne
  obtain ⟨D1, P, a1, a2, a3, a4, a5⟩ := hxy
  obtain ⟨D2, Q, b1, b2, b3, b4, b5⟩ := hyz
  obtain ⟨p, hp⟩ := H.pE D1 D2
  obtain ⟨D, hpD, hD⟩ := H.tc p
  have i1 : ∀ u, El m u D1 → El m u D := hD D1 (hD p hpD D1 ((hp _).2 (Or.inl rfl)))
  have i2 : ∀ u, El m u D2 → El m u D := hD D2 (hD p hpD D2 ((hp _).2 (Or.inr rfl)))
  let S : A → A → Prop := fun u v => (El m u D1 ∧ El m v D1 ∧ Eqp m P u v) ∨ (El m u D2 ∧ El m v D2 ∧ Eqp m Q u v)
  have hS : Df m (fun e : Fin 2 → A => S (e 0) (e 1)) := by
    change Df m (fun e : Fin 2 → A => (El m (e 0) D1 ∧ El m (e 1) D1 ∧ Eqp m P (e 0) (e 1)) ∨ (El m (e 0) D2 ∧ El m (e 1) D2 ∧ Eqp m Q (e 0) (e 1)))
    with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.and ?_ ?_ | refine Df.or ?_ ?_ | refine Df.El ?_ ?_ | refine Df.Eqp ?_ ?_ ?_)
  have Ss : ∀ u v, S u v → S v u := fun u v h => h.imp (fun h => ⟨h.2.1, h.1, h.2.2.symm⟩) (fun h => ⟨h.2.1, h.1, h.2.2.symm⟩)
  have SD : ∀ u v, S u v → El m v D := fun u v h => h.elim (fun h => i1 _ h.2.1) (fun h => i2 _ h.2.1)
  have Sf : ∀ u v, S u v → ∀ a, El m a u → ∃ b, El m b v ∧ S a b := by
    rintro u v (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) a ha
    · obtain ⟨b, hb, hh⟩ := a5 u v h1 h2 h3 a ha
      exact ⟨b, hb, Or.inl ⟨a1 u h1 a ha, a1 v h2 b hb, hh⟩⟩
    · obtain ⟨b, hb, hh⟩ := b5 u v h1 h2 h3 a ha
      exact ⟨b, hb, Or.inr ⟨b1 u h1 a ha, b1 v h2 b hb, hh⟩⟩
  have hR : Df m (fun e : Fin 2 → A => (fun u v => ∀ c, (∀ s t, El m s c → S s t → El m t c) → El m u c → El m v c) (e 0) (e 1)) := by
    beta_reduce
    with_reducible repeat first | refine Df.sub2 (R := S) hS ?_ ?_ | (first | exact Tm.v _ | exact Tm.c _ | refine Df.imp ?_ ?_ | refine Df.all ?_ | refine Df.El ?_ ?_)
  generalize hRR : (fun u v => ∀ c, (∀ s t, El m s c → S s t → El m t c) → El m u c → El m v c) = R at hR
  have R1 : ∀ u v, S u v → R u v := by subst hRR; exact fun u v h c hc hu => hc u v hu h
  have R2 : ∀ u, R u u := by subst hRR; exact fun u c _ => id
  have R3 : ∀ u v w, R u v → R v w → R u w := by subst hRR; exact fun u v w h h' c hc hu => h' c hc (h c hc hu)
  have R4 : ∀ u v, El m u D → El m v D → R u v → ∀ {p : A → Prop}, Df m (fun e : Fin 1 → A => p (e 0)) →
      (∀ s t, El m s D → p s → S s t → p t) → p u → p v := by
    subst hRR
    intro u v hu hv h p hp hc hpu
    obtain ⟨c, hcc⟩ := H.sep hp D
    exact ((hcc v).1 (h c (fun s t hs hst => (hcc t).2 ⟨SD s t hst, hc s t ((hcc s).1 hs).1 ((hcc s).1 hs).2 hst⟩)
      ((hcc u).2 ⟨hu, hpu⟩))).2
  refine H.mkB hR hD (fun u _ => R2 u) (fun u v hu hv h => ?_) (fun u v w _ _ _ => R3 u v w) (fun u v hu hv h a ha => ?_)
    (i1 x a2) (i2 z b3) (R3 x y z (R1 _ _ (Or.inl ⟨a2, a3, a4⟩)) (R1 _ _ (Or.inr ⟨b2, b3, b4⟩)))
  · exact R4 u v hu hv h (p := fun w => R w u) (by with_reducible repeat first | refine Df.sub2 (R := R) hR ?_ ?_ | (first | exact Tm.v _ | exact Tm.c _ | refine Df.eq ?_ ?_))
      (fun s t _ hs hst => R3 t s u (R1 _ _ (Ss _ _ hst)) hs) (R2 u)
  · refine R4 u v hu hv h (p := fun w => ∃ b, El m b w ∧ R a b)
      (by with_reducible repeat first | refine Df.sub2 (R := R) hR ?_ ?_ | (first | exact Tm.v _ | exact Tm.c _ | refine Df.and ?_ ?_ | refine Df.ex ?_ | refine Df.El ?_ ?_)) (fun s t _ hs hst => ?_) ⟨a, ha, R2 a⟩
    obtain ⟨b, hb, hab⟩ := hs
    obtain ⟨b', hb', hbb⟩ := Sf s t hst b hb
    exact ⟨b', hb', R3 _ _ _ hab (R1 _ _ hbb)⟩
/-- extensionality -/
lemma KK.bs_ext (H : KK m) {x y : A} (h1 : ∀ a, El m a x → ∃ b, El m b y ∧ Bs m a b)
    (h2 : ∀ a, El m a y → ∃ b, El m b x ∧ Bs m a b) : Bs m x y := by
  have := H.ne
  obtain ⟨p, hp⟩ := H.pE x y
  obtain ⟨D, hpD, hD⟩ := H.tc p
  have hx := hD p hpD x ((hp _).2 (Or.inl rfl))
  have hy := hD p hpD y ((hp _).2 (Or.inr rfl))
  have st : ∀ u, (Bs m u x ∨ Bs m u y) → ∀ a, El m a u → (∃ b, El m b x ∧ Bs m a b) ∧ ∃ b, El m b y ∧ Bs m a b := by
    rintro u (h | h) a ha
    · obtain ⟨b, hb, hab⟩ := h.fwd a ha
      obtain ⟨c, hc, hbc⟩ := h1 b hb
      exact ⟨⟨b, hb, hab⟩, c, hc, H.bs_trans hab hbc⟩
    · obtain ⟨b, hb, hab⟩ := h.fwd a ha
      obtain ⟨c, hc, hbc⟩ := h2 b hb
      exact ⟨⟨c, hc, H.bs_trans hab hbc⟩, b, hb, hab⟩
  have tr : ∀ u v, Bs m u v → (Bs m v x ∨ Bs m v y) → (Bs m u x ∨ Bs m u y) := fun u v h h' =>
    h'.imp (H.bs_trans h) (H.bs_trans h)
  refine H.mkB (B := fun u v => Bs m u v ∨ ((Bs m u x ∨ Bs m u y) ∧ (Bs m v x ∨ Bs m v y))) (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.and ?_ ?_ | refine Df.or ?_ ?_ | refine Df.Bs ?_ ?_)) hD
    (fun u _ => Or.inl (H.bs_refl u)) (fun u v _ _ h => h.imp Bs.symm And.symm) ?_ ?_ hx hy
    (Or.inr ⟨Or.inl (H.bs_refl x), Or.inr (H.bs_refl y)⟩)
  · rintro u v w _ _ _ (h | h) (h' | h')
    · exact Or.inl (H.bs_trans h h')
    · exact Or.inr ⟨tr _ _ h h'.1, h'.2⟩
    · exact Or.inr ⟨h.1, tr _ _ h'.symm h.2⟩
    · exact Or.inr ⟨h.1, h'.2⟩
  · rintro u v _ _ (h | h) a ha
    · obtain ⟨b, hb, hab⟩ := h.fwd a ha; exact ⟨b, hb, Or.inl hab⟩
    · obtain ⟨⟨b, hb, hab⟩, c, hc, hac⟩ := st u h.1 a ha
      rcases h.2 with h' | h'
      · obtain ⟨d, hd, hbd⟩ := h'.symm.fwd b hb; exact ⟨d, hd, Or.inl (H.bs_trans hab hbd)⟩
      · obtain ⟨d, hd, hbd⟩ := h'.symm.fwd c hc; exact ⟨d, hd, Or.inl (H.bs_trans hac hbd)⟩

/- ## Well-founded sets -/
lemma KK.wf_of (_H : KK m) {x : A} (h : ∀ y, El m y x → WF m y) : WF m x := by
  intro c hc
  by_cases hh : ∃ y, El m y x ∧ El m y c
  · obtain ⟨y, h1, h2⟩ := hh; exact h y h1 c h2
  · exact ⟨x, hc, fun z hz hzc => hh ⟨z, hz, hzc⟩⟩
lemma KK.wf_el (H : KK m) {x y : A} (h : WF m x) (hy : El m y x) : WF m y := by
  intro c hc
  obtain ⟨c', hc'⟩ := H.ins x c
  obtain ⟨z, hz, hmin⟩ := h c' ((hc' x).2 (Or.inr rfl))
  rcases (hc' z).1 hz with hz | rfl
  · exact ⟨z, hz, fun w hw hwc => hmin w hw ((hc' w).2 (Or.inl hwc))⟩
  · exact (hmin y hy ((hc' y).2 (Or.inl hc))).elim
lemma KK.found (H : KK m) {x y : A} (hw : WF m x) (hy : El m y x) :
    ∃ y, El m y x ∧ ∀ z, El m z y → ∀ v, El m v x → ¬ Bs m z v := by
  have := H.ne
  obtain ⟨D, hx, hD⟩ := H.tc x
  obtain ⟨c, hc⟩ := H.sep (p := fun v => ∃ w, El m w x ∧ Bs m v w) (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.and ?_ ?_ | refine Df.ex ?_ | refine Df.El ?_ ?_ | refine Df.Bs ?_ ?_)) D
  obtain ⟨z, hz, hmin⟩ := H.wf_el hw hy c ((hc y).2 ⟨hD x hx y hy, y, hy, H.bs_refl y⟩)
  obtain ⟨hzD, w, hw1, hw2⟩ := (hc z).1 hz
  refine ⟨w, hw1, fun a ha v hv hav => ?_⟩
  obtain ⟨b, hb, hab⟩ := hw2.symm.fwd a ha
  exact hmin b hb ((hc b).2 ⟨hD z hzD b hb, v, hv, H.bs_trans hab.symm hav⟩)
/-- a set with a well-founded empty set, closed under successors -/
lemma KK.inf (H : KK m) : ∃ I, (∃ e, El m e I ∧ ∀ z, ¬ El m z e) ∧ (∀ n, El m n I → WF m n) ∧
    ∀ n, El m n I → ∃ n', El m n' I ∧ Suc m n n' := by
  have := H.ne
  obtain ⟨e, he⟩ := H.emp
  have heE : ∀ z, ¬ El m z e := fun z ⟨s, _, h⟩ => he s h
  have hew : WF m e := H.wf_of fun y hy => (heE y hy).elim
  obtain ⟨se, hse⟩ := H.sg e
  obtain ⟨C, h0, h⟩ := H.k (fun x y => (∃ n n', Sg m n x ∧ WF m n ∧ Suc m n n' ∧ Sg m n' y) ∨ (x = e ∧ Sg m e y))
    (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.eq ?_ ?_ | refine Df.and ?_ ?_ | refine Df.or ?_ ?_ | refine Df.ex ?_ | refine Df.Sg ?_ ?_ | refine Df.WF ?_ | refine Df.Suc ?_ ?_)) e se
  have hw : ∀ n, El m n C → WF m n := by
    rintro n ⟨s, hs, hC⟩
    obtain ⟨x, ⟨k, n', -, h2, h3, h4⟩ | h1⟩ := (h s hC).1
    · obtain rfl := h4.inj H hs
      refine H.wf_of fun z hz => ?_
      rcases (h3 z).1 hz with hz | rfl
      exacts [H.wf_el h2 hz, h2]
    · exact h1.2.inj H hs ▸ hew
  refine ⟨C, ⟨e, ⟨se, hse, h0 (Or.inr ⟨rfl, hse⟩)⟩, heE⟩, hw, ?_⟩
  rintro n ⟨s, hs, hC⟩
  obtain ⟨n', hn'⟩ := H.ins n n
  obtain ⟨s', hs'⟩ := H.sg n'
  obtain ⟨z, h1 | h1, hz⟩ := (h s hC).2 s (fun _ => id) s' (Or.inl ⟨n, n', hs, hw n ⟨s, hs, hC⟩, hn', hs'⟩)
  · obtain ⟨k, k', h2, -, h3, h4⟩ := h1
    obtain rfl := h2.inj H hs
    exact ⟨k', ⟨z, h4, hz⟩, h3⟩
  · exact (he n (h1.1 ▸ (hs n).2 rfl)).elim
end

section
variable {A : Type} {m : A → A → Prop}
lemma Df.of {k} {R S : (Fin k → A) → Prop} (hR : Df m R) (hh : ∀ e, R e ↔ S e) : Df m S := by
  obtain ⟨φ, ε, h⟩ := hR; exact ⟨φ, ε, fun e => (h e).trans (hh e)⟩
/-- `π` maps the structure onto the extensional quotient `(W, w)` of its well-founded sets -/
structure IQ {A : Type} (m : A → A → Prop) {W : Type} (w : W → W → Prop) (π : A → W) : Prop where
  surj : ∀ X, ∃ x, WF m x ∧ π x = X
  eq : ∀ x y, WF m x → WF m y → (π x = π y ↔ Bs m x y)
  mem : ∀ X y, WF m y → (w X (π y) ↔ ∃ a, El m a y ∧ π a = X)
  eqq : ∀ x y, π x = π y ↔ Eqq m x y
  ep : ∀ x y, w (π x) (π y) ↔ Ep m x y
lemma KK.quot (H : KK m) : ∃ (W : Type) (w : W → W → Prop) (π : A → W), IQ m w π := by
  obtain ⟨e, he⟩ := H.emp
  have heE : ∀ z, ¬ El m z e := fun z ⟨s, _, h⟩ => he s h
  have hew : ∀ x, (∀ z, ¬ El m z x) → WF m x := fun x hx => H.wf_of fun y hy => (hx y hy).elim
  let st : Setoid {x // WF m x} := ⟨fun a b => Bs m a.1 b.1, fun a => H.bs_refl a.1, Bs.symm, H.bs_trans⟩
  have qe : ∀ a b : {x // WF m x}, (Quotient.mk st a = Quotient.mk st b ↔ Bs m a.1 b.1) := fun a b =>
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  obtain ⟨nm, hn1, hn2⟩ : ∃ nm : A → {x // WF m x}, (∀ x (h : WF m x), nm x = ⟨x, h⟩) ∧ ∀ x, ¬ WF m x → nm x = ⟨e, hew e heE⟩ :=
    ⟨fun x => if h : WF m x then ⟨x, h⟩ else ⟨e, hew e heE⟩, fun x h => dif_pos h, fun x h => dif_neg h⟩
  have n1 : ∀ x, Nm m x (nm x).1 := fun x => by
    by_cases h : WF m x
    · rw [hn1 x h]; exact Or.inl ⟨h, rfl⟩
    · rw [hn2 x h]; exact Or.inr ⟨h, heE⟩
  have n2 : ∀ x x', Nm m x x' → Bs m x' (nm x).1 := by
    rintro x x' (⟨h, rfl⟩ | ⟨h, h'⟩)
    · rw [hn1 _ h]; exact H.bs_refl _
    · rw [hn2 x h]; exact H.bs_ext (fun a ha => (h' a ha).elim) (fun a ha => (heE a ha).elim)
  let w : Quotient st → Quotient st → Prop := fun X Y => ∃ x y : {x // WF m x}, Quotient.mk st x = X ∧ Quotient.mk st y = Y ∧
    ∃ y', El m y' y.1 ∧ Bs m x.1 y'
  have wm : ∀ X (y : {x // WF m x}), w X (Quotient.mk st y) ↔ ∃ a, El m a y.1 ∧ Quotient.mk st (nm a) = X := by
    intro X y
    constructor
    · rintro ⟨x0, y0, rfl, h1, y', h2, h3⟩
      obtain ⟨a, ha, hab⟩ := ((qe _ _).1 h1).fwd y' h2
      refine ⟨a, ha, ?_⟩
      rw [hn1 a (H.wf_el y.2 ha), qe]; exact (H.bs_trans h3 hab).symm
    · rintro ⟨a, ha, rfl⟩
      refine ⟨nm a, y, rfl, rfl, a, ha, ?_⟩
      rw [hn1 a (H.wf_el y.2 ha)]; exact H.bs_refl a
  refine ⟨Quotient st, w, fun x => Quotient.mk st (nm x), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro X
    induction X using Quotient.inductionOn with
    | h x => exact ⟨x.1, x.2, by rw [hn1 _ x.2]⟩
  · intro x y hx hy
    rw [hn1 x hx, hn1 y hy]; exact qe _ _
  · intro X y hy

    rw [wm, hn1 y hy]
  · intro x y
    refine (qe _ _).trans ⟨fun h => ⟨_, _, n1 x, n1 y, h⟩, ?_⟩
    rintro ⟨x', y', h1, h2, h3⟩
    exact H.bs_trans (n2 _ _ h1).symm (H.bs_trans h3 (n2 _ _ h2))
  · intro x y
    refine (wm _ _).trans ?_
    by_cases hy : WF m y
    · rw [hn1 y hy]
      constructor
      · rintro ⟨a, ha, h⟩
        rw [qe, hn1 a (H.wf_el hy ha)] at h
        exact ⟨hy, _, n1 x, a, h.symm, ha⟩
      · rintro ⟨-, x', h1, a, h2, h3⟩
        refine ⟨a, h3, ?_⟩
        rw [qe, hn1 a (H.wf_el hy h3)]; exact H.bs_trans h2.symm (n2 _ _ h1)
    · rw [hn2 y hy]
      exact ⟨fun ⟨a, ha, _⟩ => (heE a ha).elim, fun h => (hy h.1).elim⟩
lemma tbf {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n) : (∃ i, t = #i) ∨ ∃ x, t = &x := by
  cases t with
  | bvar i => exact Or.inl ⟨i, rfl⟩
  | fvar x => exact Or.inr ⟨x, rfl⟩
  | func f _ => exact f.elim
variable {W : Type} {w : W → W → Prop} {π : A → W} (H : KK m) (q : IQ m w π)

/-- a relation definable in the quotient is definable in the structure -/
lemma IQ.pb (H : KK m) (q : IQ m w π) (ε : ℕ → W) : ∀ {n : ℕ} (φ : SetTheorySemiproposition n),
    Df m (fun e : Fin n → A => exEv.choose w (fun i => π (e i)) ε φ) := by
  have := H.ne
  have tm : ∀ {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n), ∃ s : (Fin n → A) → A, Tm s ∧
      ∀ e, π (s e) = exTv.choose (fun i => π (e i)) ε t := by
    intro n t
    rcases tbf t with ⟨i, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨fun e => e i, Tm.v i, fun e => (tv_bvar (fun i => π (e i)) ε i).symm⟩
    · obtain ⟨a, -, ha⟩ := q.surj (ε x)
      exact ⟨fun _ => a, Tm.c a, fun e => ha.trans (tv_fvar _ _ _).symm⟩
  intro n φ
  induction φ with
  | verum => exact (Df.cst True).of fun e => (iff_of_true trivial ((ev_verum_raw _ _ _).2 trivial))
  | falsum => exact (Df.cst False).of fun e => by rw [ev_falsum_raw]
  | rel r v =>
    cases r with
    | eq =>
      obtain ⟨s, hs, h1⟩ := tm (v 0); obtain ⟨t, ht, h2⟩ := tm (v 1)
      exact (Df.Eqq hs ht).of fun e => by rw [ev_rel_eq, ← h1, ← h2]; exact (q.eqq _ _).symm
    | mem =>
      obtain ⟨s, hs, h1⟩ := tm (v 0); obtain ⟨t, ht, h2⟩ := tm (v 1)
      exact (Df.Ep hs ht).of fun e => by rw [ev_rel_mem, ← h1, ← h2]; exact (q.ep _ _).symm
  | nrel r v =>
    cases r with
    | eq =>
      obtain ⟨s, hs, h1⟩ := tm (v 0); obtain ⟨t, ht, h2⟩ := tm (v 1)
      exact (Df.Eqq hs ht).not.of fun e => by rw [ev_nrel_eq, ← h1, ← h2]; exact not_congr (q.eqq _ _).symm
    | mem =>
      obtain ⟨s, hs, h1⟩ := tm (v 0); obtain ⟨t, ht, h2⟩ := tm (v 1)
      exact (Df.Ep hs ht).not.of fun e => by rw [ev_nrel_mem, ← h1, ← h2]; exact not_congr (q.ep _ _).symm
  | and φ ψ ih1 ih2 => exact (ih1.and ih2).of fun e => by rw [ev_and_raw]
  | or φ ψ ih1 ih2 => exact (ih1.or ih2).of fun e => by rw [ev_or_raw]
  | @all k φ ih =>
    refine (Df.all (R := fun d e => exEv.choose w (fun i => π ((d :> e) i)) ε φ) (ih.of fun e => by rw [cons_eta e])).of fun e => ?_
    rw [ev_all_raw]
    have hc : ∀ d, (fun i => π ((d :> e) i)) = (π d :> fun i => π (e i)) := fun d => by
      funext i; cases i using Fin.cases <;> rfl
    exact ⟨fun h X => by obtain ⟨d, -, rfl⟩ := q.surj X; rw [← hc]; exact h d, fun h d => by rw [hc]; exact h (π d)⟩
  | @exs k φ ih =>
    refine (Df.ex (R := fun d e => exEv.choose w (fun i => π ((d :> e) i)) ε φ) (ih.of fun e => by rw [cons_eta e])).of fun e => ?_
    rw [ev_exs_raw]
    have hc : ∀ d, (fun i => π ((d :> e) i)) = (π d :> fun i => π (e i)) := fun d => by
      funext i; cases i using Fin.cases <;> rfl
    exact ⟨fun ⟨d, h⟩ => ⟨π d, by rw [← hc]; exact h⟩, fun ⟨X, h⟩ => by
      obtain ⟨d, -, rfl⟩ := q.surj X; exact ⟨d, by rw [hc]; exact h⟩⟩
/-- strong collection in the quotient -/
lemma IQ.sc (H : KK m) (q : IQ m w π) {G : W → W → Prop} (hG : Df w (fun e : Fin 2 → W => G (e 0) (e 1))) (Z : W) :
    ∃ C, (∀ Y, w Y C → ∃ X, w X Z ∧ G X Y) ∧ ∀ X, w X Z → (∃ Y, G X Y) → ∃ Y, G X Y ∧ w Y C := by
  have := H.ne
  obtain ⟨φ, ε, h⟩ := hG
  obtain ⟨z, hz, rfl⟩ := q.surj Z
  obtain ⟨C, h1, h2⟩ := H.sc (G := fun t y => WF m y ∧ G (π t) (π y))
    ((Df.WF (Tm.v 1)).and ((q.pb H ε φ).of fun e => h _)) z
  have hC : WF m C := H.wf_of fun y hy => by obtain ⟨t, _, h, _⟩ := h1 y hy; exact h
  refine ⟨π C, fun Y hY => ?_, fun X hX ⟨Y, hY⟩ => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (q.mem _ _ hC).1 hY
    obtain ⟨t, ht, -, hh⟩ := h1 a ha
    exact ⟨π t, (q.mem _ _ hz).2 ⟨t, ht, rfl⟩, hh⟩
  · obtain ⟨t, ht, rfl⟩ := (q.mem _ _ hz).1 hX
    obtain ⟨y, hy, rfl⟩ := q.surj Y
    obtain ⟨y', hh, hy'⟩ := h2 t ht ⟨y, hy, hY⟩
    exact ⟨π y', hh.2, (q.mem _ _ hC).2 ⟨y', hy', rfl⟩⟩
lemma IQ.sep (H : KK m) (q : IQ m w π) {p : W → Prop} (hp : Df w (fun e : Fin 1 → W => p (e 0))) (Z : W) : ∃ C, ∀ Y, w Y C ↔ w Y Z ∧ p Y := by
  obtain ⟨a⟩ := H.ne
  have : Nonempty W := ⟨π a⟩
  obtain ⟨C, h1, h2⟩ := q.sc H (G := fun X Y => Y = X ∧ p X) (Df.and (Df.eq (Tm.v 1) (Tm.v 0)) (Df.sub1 (R := p) hp (Tm.v 0))) Z
  refine ⟨C, fun Y => ⟨fun hY => ?_, fun hY => ?_⟩⟩
  · obtain ⟨X, h3, rfl, h4⟩ := h1 Y hY; exact ⟨h3, h4⟩
  · obtain ⟨X, ⟨rfl, -⟩, h⟩ := h2 Y hY.1 ⟨Y, rfl, hY.2⟩; exact h
lemma IQ.ext (H : KK m) (q : IQ m w π) {X Y : W} (h : ∀ Z, w Z X ↔ w Z Y) : X = Y := by
  obtain ⟨x, hx, rfl⟩ := q.surj X; obtain ⟨y, hy, rfl⟩ := q.surj Y
  refine (q.eq _ _ hx hy).2 (H.bs_ext (fun a ha => ?_) (fun a ha => ?_))
  · obtain ⟨b, hb, hab⟩ := (q.mem _ _ hy).1 ((h _).1 ((q.mem _ _ hx).2 ⟨a, ha, rfl⟩))
    exact ⟨b, hb, ((q.eq _ _ (H.wf_el hy hb) (H.wf_el hx ha)).1 hab).symm⟩
  · obtain ⟨b, hb, hab⟩ := (q.mem _ _ hx).1 ((h _).2 ((q.mem _ _ hy).2 ⟨a, ha, rfl⟩))
    exact ⟨b, hb, ((q.eq _ _ (H.wf_el hx hb) (H.wf_el hy ha)).1 hab).symm⟩
lemma IQ.pair (H : KK m) (q : IQ m w π) (X Y : W) : ∃ Z, ∀ U, w U Z ↔ U = X ∨ U = Y := by
  obtain ⟨x, hx, rfl⟩ := q.surj X; obtain ⟨y, hy, rfl⟩ := q.surj Y
  obtain ⟨c, hc⟩ := H.pE x y
  have hC : WF m c := H.wf_of fun z hz => by rcases (hc z).1 hz with rfl | rfl <;> assumption
  refine ⟨π c, fun U => (q.mem _ _ hC).trans ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    rcases (hc a).1 ha with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨x, (hc _).2 (Or.inl rfl), rfl⟩, ⟨y, (hc _).2 (Or.inr rfl), rfl⟩]
lemma IQ.union (H : KK m) (q : IQ m w π) (X : W) : ∃ U, ∀ Z, w Z U ↔ ∃ V, w V X ∧ w Z V := by
  have := H.ne
  obtain ⟨x, hx, rfl⟩ := q.surj X
  obtain ⟨D, hxD, hD⟩ := H.tc x
  obtain ⟨u, hu⟩ := H.sep (p := fun a => ∃ b, El m b x ∧ El m a b) (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.and ?_ ?_ | refine Df.ex ?_ | refine Df.El ?_ ?_)) D
  have hU : WF m u := H.wf_of fun z hz => by
    obtain ⟨-, b, h1, h2⟩ := (hu z).1 hz; exact H.wf_el (H.wf_el hx h1) h2
  refine ⟨π u, fun Z => (q.mem _ _ hU).trans ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨-, b, h1, h2⟩ := (hu a).1 ha
    exact ⟨π b, (q.mem _ _ hx).2 ⟨b, h1, rfl⟩, (q.mem _ _ (H.wf_el hx h1)).2 ⟨a, h2, rfl⟩⟩
  · rintro ⟨V, h1, h2⟩
    obtain ⟨b, hb, rfl⟩ := (q.mem _ _ hx).1 h1
    obtain ⟨a, ha, rfl⟩ := (q.mem _ _ (H.wf_el hx hb)).1 h2
    exact ⟨a, (hu a).2 ⟨hD b (hD x hxD b hb) a ha, b, hb, ha⟩, rfl⟩
lemma IQ.pow (H : KK m) (q : IQ m w π) (X : W) : ∃ P, ∀ Z, w Z P ↔ ∀ U, w U Z → w U X := by
  have := H.ne
  obtain ⟨x, hx, rfl⟩ := q.surj X
  obtain ⟨P, hP⟩ := H.pow x
  obtain ⟨p, hp⟩ := H.sep (p := fun y => ∀ a, El m a y → El m a x) (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.imp ?_ ?_ | refine Df.all ?_ | refine Df.El ?_ ?_)) P
  have hW : ∀ y, (∀ a, El m a y → El m a x) → WF m y := fun y hy => H.wf_of fun a ha => H.wf_el hx (hy a ha)
  have hpW : WF m p := H.wf_of fun y hy => hW y ((hp y).1 hy).2
  refine ⟨π p, fun Z => (q.mem _ _ hpW).trans ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩ U hU
    have h1 := ((hp y).1 hy).2
    obtain ⟨a, ha, rfl⟩ := (q.mem _ _ (hW y h1)).1 hU
    exact (q.mem _ _ hx).2 ⟨a, h1 a ha, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := q.surj Z
    obtain ⟨y, hy⟩ := H.sep (p := fun a => ∃ c, El m c z ∧ Bs m a c) (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.and ?_ ?_ | refine Df.ex ?_ | refine Df.El ?_ ?_ | refine Df.Bs ?_ ?_)) x
    obtain ⟨y', hy', hyy⟩ := hP y fun a ha => ((hy a).1 ha).1
    have h1 : ∀ a, El m a y' → El m a x := fun a ha => ((hy a).1 ((hyy a).1 ha)).1
    refine ⟨y', (hp y').2 ⟨hy', h1⟩, (q.eq _ _ (hW y' h1) hz).2 (H.bs_ext (fun a ha => ((hy a).1 ((hyy a).1 ha)).2) fun c hc => ?_)⟩
    obtain ⟨a, ha, hac⟩ := (q.mem _ _ hx).1 (h _ ((q.mem _ _ hz).2 ⟨c, hc, rfl⟩))
    have := (q.eq _ _ (H.wf_el hx ha) (H.wf_el hz hc)).1 hac
    exact ⟨a, (hyy a).2 ((hy a).2 ⟨ha, c, hc, this⟩), this.symm⟩
lemma IQ.inf (H : KK m) (q : IQ m w π) : ∃ I, (∀ e, (∀ z, ¬ w z e) → w e I) ∧ ∀ X, w X I → ∀ Y, (∀ Z, w Z Y ↔ Z = X ∨ w Z X) → w Y I := by
  obtain ⟨I, ⟨e, he, hee⟩, hI, hs⟩ := H.inf
  have hIW : WF m I := H.wf_of hI
  refine ⟨π I, fun E hE => ?_, fun X hX Y hY => ?_⟩
  · refine (q.mem _ _ hIW).2 ⟨e, he, q.ext H fun Z => iff_of_false (fun hZ => ?_) (hE Z)⟩
    obtain ⟨a, ha, -⟩ := (q.mem _ _ (hI e he)).1 hZ
    exact hee a ha
  · obtain ⟨n, hn, rfl⟩ := (q.mem _ _ hIW).1 hX
    obtain ⟨n', hn', hh⟩ := hs n hn
    refine (q.mem _ _ hIW).2 ⟨n', hn', q.ext H fun Z => ?_⟩
    rw [q.mem _ _ (hI n' hn'), hY, q.mem _ _ (hI n hn)]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases (hh a).1 ha with ha | rfl
      exacts [Or.inr ⟨a, ha, rfl⟩, Or.inl rfl]
    · rintro (rfl | ⟨a, ha, rfl⟩)
      exacts [⟨n, (hh n).2 (Or.inr rfl), rfl⟩, ⟨a, (hh a).2 (Or.inl ha), rfl⟩]
lemma IQ.found (H : KK m) (q : IQ m w π) (X : W) (h : ∃ Y, w Y X) : ∃ Y, w Y X ∧ ∀ Z, w Z X → ¬ w Z Y := by
  obtain ⟨x, hx, rfl⟩ := q.surj X
  obtain ⟨Y, hY⟩ := h
  obtain ⟨a, ha, -⟩ := (q.mem _ _ hx).1 hY
  obtain ⟨y, hy, hmin⟩ := H.found hx ha
  refine ⟨π y, (q.mem _ _ hx).2 ⟨y, hy, rfl⟩, fun Z hZ hZy => ?_⟩
  obtain ⟨v, hv, rfl⟩ := (q.mem _ _ hx).1 hZ
  obtain ⟨z, hz, hzv⟩ := (q.mem _ _ (H.wf_el hx hy)).1 hZy
  exact hmin z hz v hv ((q.eq _ _ (H.wf_el (H.wf_el hx hy) hz) (H.wf_el hx hv)).1 hzv)
end

section
variable {A : Type} {m : A → A → Prop} {W : Type} {w : W → W → Prop} {π : A → W} (H : KK m) (q : IQ m w π)

/-- the quotient is a model of `𝗭𝗙` -/
lemma IQ.model (H : KK m) (q : IQ m w π) : Z W w := by
  obtain ⟨a0⟩ := H.ne
  have : Nonempty W := ⟨π a0⟩
  intro ψ hψ
  cases hψ with
  | axiom_of_equality φ hE =>
    cases hE with
    | refl => unfold Theory.Eq.refl; rw [ev_all]; intro x; rw [ev_eq_op]
    | symm =>
      unfold Theory.Eq.symm; rw [ev_all]; intro x; rw [ev_all]; intro y
      rw [ev_imp, ev_eq_op, ev_eq_op]; exact Eq.symm
    | trans =>
      unfold Theory.Eq.trans; rw [ev_all]; intro x; rw [ev_all]; intro y; rw [ev_all]; intro z
      rw [ev_imp, ev_imp, ev_eq_op, ev_eq_op, ev_eq_op]; exact Eq.trans
    | funcExt f => exact f.elim
    | relExt r =>
      unfold Theory.Eq.relExt
      rw [ev_allClosure_iff]; intro b
      cases r with
      | eq =>
        rw [ev_imp, ev_imp]; intro hc hr
        simp only [Matrix.conj, Matrix.vecTail, Function.comp_apply, ev_and, ev_verum, ev_eq_op, tv_bvar] at hc
        rw [ev_rel_eq, tv_bvar, tv_bvar] at hr ⊢
        exact hc.1.symm.trans (hr.trans hc.2.1)
      | mem =>
        rw [ev_imp, ev_imp]; intro hc hr
        simp only [Matrix.conj, Matrix.vecTail, Function.comp_apply, ev_and, ev_verum, ev_eq_op, tv_bvar] at hc
        rw [ev_rel_mem, tv_bvar, tv_bvar] at hr ⊢
        have h1 := hc.1; have h2 := hc.2.1
        exact h1 ▸ h2 ▸ hr
  | axiom_of_empty_set =>
    unfold Axiom.empty; rw [ev_exs]
    obtain ⟨o, ho⟩ := q.sep H (p := fun _ => False) (Df.cst False) (π a0)
    refine ⟨o, ?_⟩
    rw [ev_all]; intro y; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; exact fun h => ((ho y).1 h).2
  | axiom_of_extentionality =>
    unfold Axiom.extentionality; rw [ev_all]; intro x; rw [ev_all]; intro y
    rw [ev_iff, ev_eq_op, tv_bvar, tv_bvar, ev_all]
    refine ⟨fun e z => ?_, fun hh => q.ext H fun z => ?_⟩
    · rw [ev_iff, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
      have e' : x = y := e
      subst e'; exact Iff.rfl
    · have := hh z
      rw [ev_iff, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar] at this; exact this
  | axiom_of_pairing =>
    unfold Axiom.pairing; rw [ev_all]; intro x; rw [ev_all]; intro y; rw [ev_exs]
    obtain ⟨z, hz⟩ := q.pair H x y
    refine ⟨z, ?_⟩; rw [ev_all]; intro w
    rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar]; exact hz w
  | axiom_of_union =>
    unfold Axiom.union; rw [ev_all]; intro x; rw [ev_exs]
    obtain ⟨y, hy⟩ := q.union H x
    refine ⟨y, ?_⟩; rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
    refine (hy z).trans (exists_congr fun w => and_congr Iff.rfl ?_)
    rw [ev_mem_op, tv_bvar, tv_bvar]; rfl
  | axiom_of_power_set =>
    unfold Axiom.power; rw [ev_all]; intro x; rw [ev_exs]
    obtain ⟨y, hy⟩ := q.pow H x
    refine ⟨y, ?_⟩; rw [ev_all]; intro z
    unfold isSubsetOf
    rw [ev_iff, ev_mem_op, ev_subst, ev_ballMem, tv_bvar, tv_bvar]
    refine (hy z).trans (forall_congr' fun v => ?_)
    rw [ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
    change _ ↔ (w v (exTv.choose (z :> y :> x :> (Fin.elim0 : Fin 0 → W)) Empty.elim #0) →
      w v (exTv.choose (z :> y :> x :> (Fin.elim0 : Fin 0 → W)) Empty.elim #2))
    rw [tv_bvar, tv_bvar]; exact Iff.rfl
  | axiom_of_infinity =>
    unfold Axiom.infinity; rw [ev_exs]
    obtain ⟨I, h1, h2⟩ := q.inf H
    refine ⟨I, ?_⟩
    rw [ev_and, ev_all, ev_ballMem]
    refine ⟨fun e => ?_, fun x hx => ?_⟩
    · rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar]
      exact h1 e
    · rw [tv_bvar] at hx
      rw [ev_all]; intro x'
      rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
      exact h2 x hx x'
  | axiom_of_foundation =>
    unfold Axiom.foundation; rw [ev_all]; intro x
    rw [ev_imp, ev_isNonempty, ev_bexsMem, tv_bvar]
    intro hy
    obtain ⟨y0, hy0, hmin⟩ := q.found H x hy
    refine ⟨y0, hy0, ?_⟩
    rw [ev_ballMem]; intro z hz; rw [tv_bvar] at hz
    rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; exact hmin z hz
  | axiom_of_separation φ =>
    unfold Axiom.separationSchema
    refine (ev_univCl_iff _ (π a0) _).2 fun ε => ?_
    rw [ev_all]; intro x; rw [ev_exs]
    obtain ⟨y, hy⟩ := q.sep H (p := fun z => exEv.choose w ![z] ε φ)
      ⟨φ, ε, fun e => by rw [show e = ![e 0] from funext fun i => by fin_cases i; rfl]; rfl⟩ x
    refine ⟨y, ?_⟩; rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst, tv_bvar, tv_bvar, tv_bvar]
    refine (hy z).trans (and_congr Iff.rfl (ev_congr _ φ ?_ rfl))
    funext i; fin_cases i
    change z = exTv.choose _ _ #0
    exact (tv_bvar (z :> y :> x :> Fin.elim0) ε 0).symm
  | axiom_of_replacement φ =>
    unfold Axiom.replacementSchema
    refine (ev_univCl_iff _ (π a0) _).2 fun ε => ?_
    rw [ev_imp]; intro hdom
    let F : W → W → Prop := fun x y => exEv.choose w ![x, y] ε φ
    have hF : Df w (fun e : Fin 2 → W => F (e 0) (e 1)) :=
      ⟨φ, ε, fun e => ev_congr _ φ (funext fun i => by fin_cases i <;> rfl) rfl⟩
    have hF' : ∀ x, ∃! y, F x y := by
      intro x
      rw [ev_all] at hdom
      have := hdom x; rw [ev_existsUnique] at this
      have e : ∀ y, exEv.choose w (y :> x :> Fin.elim0) ε (φ ⇜ ![#1, #0]) ↔ F x y := fun y => by
        rw [ev_subst]
        refine ev_congr _ φ ?_ rfl
        funext i; fin_cases i <;> exact tv_bvar _ _ _
      obtain ⟨y, hy, hu⟩ := this
      exact ⟨y, (e y).1 hy, fun z hz => hu z ((e z).2 hz)⟩
    rw [ev_all]; intro X; rw [ev_exs]
    obtain ⟨Y, h1, h2⟩ := q.sc H hF X
    refine ⟨Y, ?_⟩; rw [ev_all]; intro y
    rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
    have e : ∀ x, exEv.choose w (x :> y :> Y :> X :> Fin.elim0) ε (φ ⇜ ![#0, #1]) ↔ F x y := fun x => by
      rw [ev_subst]
      refine ev_congr _ φ ?_ rfl
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    refine ⟨fun h => ?_, fun ⟨x, h3, h4⟩ => ?_⟩
    · obtain ⟨x, h3, h4⟩ := h1 y h; exact ⟨x, h3, (e x).2 h4⟩
    · obtain ⟨z, h5, h6⟩ := h2 x h3 ⟨y, (e x).1 h4⟩
      obtain ⟨u, -, hu⟩ := hF' x
      rwa [hu y ((e x).1 h4), ← hu z h5]
end
end KQuot
end

section
/- Elementary classes and total graphs. -/
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

structure Elementary {D : Type} (R : D → D → Prop)
    (G : ∀ n : ℕ, ((Fin n → D) → Prop) → Prop) : Prop where
  atom : ∀ n (i j : Fin n), G n (fun e => e i = e j) ∧ G n (fun e => R (e i) (e j))
  nand : ∀ n (P Q : (Fin n → D) → Prop), G n P → G n Q → G n (fun e => ¬(P e ∧ Q e))
  ex : ∀ n (P : (Fin (n + 1) → D) → Prop), G (n + 1) P → G n (fun e => ∃ x, P (x :> e))
  sub : ∀ n k (P : (Fin n → D) → Prop), G n P → ∀ s : Fin n → Fin k ⊕ D,
    G k (fun e => P (fun i => Sum.elim e id (s i)))

namespace Elementary
variable {D : Type} {R : D → D → Prop} {G : ∀ n : ℕ, ((Fin n → D) → Prop) → Prop}
    (H : Elementary R G) {n : ℕ} {P Q : (Fin n → D) → Prop}

lemma cong (_H : Elementary R G) (hp : G n P) (h : ∀ e, P e ↔ Q e) : G n Q :=
  (show P = Q from funext fun e => propext (h e)) ▸ hp

lemma neg (H : Elementary R G) (hp : G n P) : G n (fun e => ¬P e) :=
  H.cong (H.nand n P P hp hp) fun _ => by tauto

lemma conj (H : Elementary R G) (hp : G n P) (hq : G n Q) : G n (fun e => P e ∧ Q e) :=
  H.cong (H.neg (H.nand n P Q hp hq)) fun _ => not_not

lemma disj (H : Elementary R G) (hp : G n P) (hq : G n Q) : G n (fun e => P e ∨ Q e) :=
  H.cong (H.nand n _ _ (H.neg hp) (H.neg hq)) fun _ => by tauto

lemma equiv (H : Elementary R G) (hp : G n P) (hq : G n Q) : G n (fun e => P e ↔ Q e) :=
  H.cong (H.disj (H.conj hp hq) (H.conj (H.neg hp) (H.neg hq))) fun _ => by tauto

lemma univ (H : Elementary R G) {p : (Fin (n+1) → D) → Prop} (hp : G (n+1) p) :
    G n (fun e => ∀ x, p (x :> e)) :=
  H.cong (H.neg (H.ex n _ (H.neg hp))) fun _ => by simp

lemma one (H : Elementary R G) {p : D → Prop} (hp : G 1 (fun e => p (e 0))) (i : Fin n) :
    G n (fun e => p (e i)) :=
  H.sub 1 n _ hp ![Sum.inl i]

lemma two (H : Elementary R G) {p : D → D → Prop} (hp : G 2 (fun e => p (e 0) (e 1))) (i j : Fin n) :
    G n (fun e => p (e i) (e j)) :=
  H.sub 2 n _ hp ![Sum.inl i,Sum.inl j]

lemma param (H : Elementary R G) (i : Fin n) (a : D) : G n (fun e => e i = a) :=
  H.sub 2 n _ (H.atom 2 0 1).1 ![Sum.inl i,Sum.inr a]

def upair (R : D → D → Prop) (p a b : D) := ∀ w, R w p ↔ w = a ∨ w = b
def kp (R : D → D → Prop) (p a b : D) :=
  ∃ s d, upair R s a a ∧ upair R d a b ∧ upair R p s d

lemma up (H : Elementary R G) (p a b : Fin n) : G n (fun e => upair R (e p) (e a) (e b)) :=
  H.univ (H.equiv (H.atom (n+1) 0 p.succ).2
    (H.disj (H.atom _ 0 a.succ).1 (H.atom _ 0 b.succ).1))

lemma pair (H : Elementary R G) (p a b : Fin n) : G n (fun e => kp R (e p) (e a) (e b)) :=
  H.ex n _ (H.ex (n+1) _ (H.conj (H.up 1 a.succ.succ a.succ.succ)
    (H.conj (H.up 0 a.succ.succ b.succ.succ) (H.up p.succ.succ 1 0))))

end Elementary
end C14Cert
end

section
namespace KInner
open C14Cert KQuot FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {A : Type} {m : A → A → Prop} {G : ∀ n : ℕ, ((Fin n → A) → Prop) → Prop}
lemma df (L : Elementary m G) {n} {P : (Fin n → A) → Prop} (h : Df m P) : G n P := by
  obtain ⟨φ, ε, hp⟩ := h
  rw [← funext (fun e => propext (hp e))]
  clear hp
  have tm : ∀ {k} (t : Semiterm ℒₛₑₜ ℕ k), ∃ s : Fin k ⊕ A, ∀ e : Fin k → A,
      exTv.choose e ε t = Sum.elim e id s := by
    intro k t
    rcases KQuot.tbf t with ⟨i,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨.inl i, fun e => tv_bvar _ _ _⟩
    · exact ⟨.inr (ε x), fun e => tv_fvar _ _ _⟩
  suffices main : ∀ {k} (ψ : SetTheorySemiproposition k), G k (fun e => exEv.choose m e ε ψ) from main φ
  intro k ψ
  induction ψ with
  | @verum k =>
    have h := L.sub 1 k _ (L.atom 1 0 0).1 (fun _ => .inr (ε 0))
    simpa only [ev_verum_raw, eq_self] using h
  | @falsum k =>
    have h := L.neg (L.sub 1 k _ (L.atom 1 0 0).1 (fun _ => .inr (ε 0)))
    simpa only [ev_falsum_raw, eq_self, not_true] using h
  | rel r v =>
    cases r <;> obtain ⟨s,hs⟩ := tm (v 0) <;> obtain ⟨t,ht⟩ := tm (v 1)
    · simp only [ev_rel_eq, hs, ht]; exact L.sub 2 _ _ (L.atom 2 0 1).1 ![s,t]
    · simp only [ev_rel_mem, hs, ht]; exact L.sub 2 _ _ (L.atom 2 0 1).2 ![s,t]
  | nrel r v =>
    cases r <;> obtain ⟨s,hs⟩ := tm (v 0) <;> obtain ⟨t,ht⟩ := tm (v 1)
    · simp only [ev_nrel_eq, hs, ht]; exact L.neg (L.sub 2 _ _ (L.atom 2 0 1).1 ![s,t])
    · simp only [ev_nrel_mem, hs, ht]; exact L.neg (L.sub 2 _ _ (L.atom 2 0 1).2 ![s,t])
  | and _ _ h k => simp only [ev_and_raw]; exact L.conj h k
  | or _ _ h k => simp only [ev_or_raw]; exact L.disj h k
  | all _ h => simpa only [ev_all_raw, not_exists, not_not] using L.neg (L.ex _ _ (L.neg h))
  | exs _ h => simp only [ev_exs_raw]; exact L.ex _ _ h

end KInner
end

section
namespace KQuot
open C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {A : Type} {m : A → A → Prop} {G : ∀ n : ℕ, ((Fin n → A) → Prop) → Prop}
structure Laws (m : A → A → Prop) (G : ∀ n : ℕ, ((Fin n → A) → Prop) → Prop) : Prop where
  ne : Nonempty A
  ir : ∀ x, ¬m x x
  atom : ∀ n (i j : Fin n), G n (fun e => e i = e j) ∧ G n (fun e => m (e i) (e j))
  nand : ∀ n P Q, G n P → G n Q → G n (fun e => ¬(P e ∧ Q e))
  ex : ∀ n P, G (n+1) P → G n (fun e => ∃ x, P (x :> e))
  sub : ∀ n k P, G n P → ∀ s : Fin n → Fin k ⊕ A, G k (fun e => P (fun i => Sum.elim e id (s i)))
  schema : ∀ P, G 2 P → KS.KF m (fun x y => P ![x,y])
namespace Laws
variable (L : Laws m G) {n : ℕ} {P Q : (Fin n → A) → Prop}

lemma neg (L : Laws m G) (h : G n P) : G n (fun e => ¬ P e) := by simpa using L.nand _ _ _ h h
lemma conj (L : Laws m G) (h : G n P) (k : G n Q) : G n (fun e => P e ∧ Q e) := by
  simpa only [not_not] using L.neg (L.nand _ _ _ h k)
lemma disj (L : Laws m G) (h : G n P) (k : G n Q) : G n (fun e => P e ∨ Q e) := by
  convert L.nand _ _ _ (L.neg h) (L.neg k) using 1
  funext e; exact propext (by tauto)
lemma df (L : Laws m G) (h : Df m P) : G n P := by
  exact KInner.df (m := m) ⟨L.atom, L.nand, L.ex, L.sub⟩ h
lemma kk (L : Laws m G) : KK m := ⟨L.ne,L.ir,fun _ h => L.schema _ (L.df h)⟩
end Laws
end KQuot
end

section
-- Adapted from @bigdegenenergy, refs/24.lean lines 370–394 and 747–770
-- https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H2.lean#L370-L394
-- https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H2.lean#L747-L770
namespace KQuot
open C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {A : Type} {m : A → A → Prop} {G : ∀ n : ℕ, ((Fin n → A) → Prop) → Prop}
variable (L : Laws m G)

lemma Laws.collectEl (L : Laws m G) {F : A → A → Prop} (hF : G 2 (fun e => F (e 0) (e 1))) (b : A) :
    ∃ C, (∀ y, El m y C → ∃ t, El m t b ∧ F t y) ∧ ∀ t, El m t b → (∃ y, F t y) → ∃ y, F t y ∧ El m y C := by
  have H := L.kk
  have := H.ne
  obtain ⟨e, he⟩ := H.emp
  obtain ⟨b', hb, hn⟩ := H.nons b
  let T := fun x y => (∃ s t y0, m s b ∧ Sg m t s ∧ Sg m s x ∧ F t y0 ∧ Sg m y0 y) ∨ (x = e ∧ y = b')
  have ht : G 2 (fun d => T (d 0) (d 1)) := by
    exact L.disj (L.ex 2 _ (L.ex 3 _ (L.ex 4 _ (L.conj
      (L.df (Df.mem (Tm.v 2) (Tm.c b))) (L.conj
      (L.df (Df.Sg (Tm.v 1) (Tm.v 2))) (L.conj
      (L.df (Df.Sg (Tm.v 2) (Tm.v 3))) (L.conj
      (L.sub 2 5 _ hF ![.inl 1,.inl 0]) (L.df (Df.Sg (Tm.v 0) (Tm.v 4))))))))))
      (L.df (Df.and (Df.eq (Tm.v 0) (Tm.c e)) (Df.eq (Tm.v 1) (Tm.c b'))))
  have k : KS.KF m T := L.schema _ ht
  obtain ⟨C, h0, h⟩ := k e b'
  have hb' := h0 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨C, ?_, ?_⟩
  · rintro y ⟨s, hs, hC⟩
    obtain ⟨x, ⟨s', t, y0, h1, h2, -, h4, h5⟩ | h1⟩ := (h s hC).1
    · obtain rfl := h5.inj H hs
      exact ⟨t, ⟨s', h2, h1⟩, h4⟩
    · exact (hn y (h1.2 ▸ hs)).elim
  · rintro t ⟨s, hs, hsb⟩ ⟨y0, hy⟩
    obtain ⟨x, hx⟩ := H.sg s
    obtain ⟨y, hyy⟩ := H.sg y0
    obtain ⟨z, h1 | h1, hz⟩ := (h b' hb').2 x (fun z hz => (hx z).1 hz ▸ hb _ hsb) y
      (Or.inl ⟨s, t, y0, hsb, hs, hx, hy, hyy⟩)
    · obtain ⟨s', t', y1, -, h2, h3, h4, h5⟩ := h1
      obtain rfl := h3.inj H hx
      obtain rfl := h2.inj H hs
      exact ⟨y1, h4, z, h5, hz⟩
    · exact (he s (h1.1 ▸ (hx s).2 rfl)).elim
variable {W : Type} {w : W → W → Prop} {π : A → W} (q : IQ m w π)
section

lemma IQ.collect (L : Laws m G) (q : IQ m w π) {F : W → W → Prop} (hF : G 2 (fun e => F (π (e 0)) (π (e 1)))) (Z : W) :
    ∃ C, (∀ Y, w Y C → ∃ X, w X Z ∧ F X Y) ∧ ∀ X, w X Z → (∃ Y, F X Y) → ∃ Y, F X Y ∧ w Y C := by
  have H := L.kk
  have := H.ne
  obtain ⟨z, hz, rfl⟩ := q.surj Z
  obtain ⟨C, h1, h2⟩ := L.collectEl (F := fun t y => WF m y ∧ F (π t) (π y))
    (L.conj (L.df (Df.WF (Tm.v 1))) hF) z
  have hC : WF m C := H.wf_of fun y hy => by obtain ⟨t, _, h, _⟩ := h1 y hy; exact h
  refine ⟨π C, fun Y hY => ?_, fun X hX ⟨Y, hY⟩ => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (q.mem _ _ hC).1 hY
    obtain ⟨t, ht, -, hh⟩ := h1 a ha
    exact ⟨π t, (q.mem _ _ hz).2 ⟨t, ht, rfl⟩, hh⟩
  · obtain ⟨t, ht, rfl⟩ := (q.mem _ _ hz).1 hX
    obtain ⟨y, hy, rfl⟩ := q.surj Y
    obtain ⟨y', hh, hy'⟩ := h2 t ht ⟨y, hy, hY⟩
    exact ⟨π y', hh.2, (q.mem _ _ hC).2 ⟨y', hy', rfl⟩⟩
end
end KQuot
end

section
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
abbrev Sat {V : Type} (m : V → V → Prop) (φ : SetTheorySentence) :=
  exEv.choose m Fin.elim0 Empty.elim φ
abbrev ZFM {V : Type} (m : V → V → Prop) := ∀ ψ ∈ 𝗭𝗙, Sat m ψ
abbrev Eval {V : Type} (m : V → V → Prop) {n : ℕ} (e : Fin n → V)
    (φ : SetTheorySemisentence n) := exEv.choose m e Empty.elim φ
abbrev Dom {V : Type} (m : V → V → Prop) (A : V) := {x // m x A}
def edge {V : Type} (m : V → V → Prop) (E x y : V) :=
  ∃ p, m p E ∧ Eval m ![p, x, y] kpair.dfn
def graph {V : Type} (m : V → V → Prop) (A E : V) (x y : Dom m A) :=
  edge m E x.val y.val
def qForm : SetTheorySemisentence 3 := “x y E. ∃ p ∈ E, !kpair.dfn p x y”

lemma qEval {V : Type} (m : V → V → Prop) (x y E : V) :
    Eval m ![x,y,E] qForm ↔ edge m E x y := by
  unfold Eval qForm edge
  simp only [ev_bexsMem, tv_bvar, call3]
  rfl
variable {V : Type} {m : V → V → Prop}

lemma cut (h : ZFM m) (a : V) {n : ℕ} (p : Fin n → V) (φ : SetTheorySemisentence (n+1)) :
    ∃ y, ∀ x, m x y ↔ m x a ∧ Eval m (x :> p) φ := by
  let ε := fun i : ℕ => if hi : i < n then p ⟨i,hi⟩ else a
  let ts : Fin (n+1) → Semiterm ℒₛₑₜ ℕ 1 := #0 :> fun i => &i.val
  obtain ⟨y,hy⟩ := zf_sep h ((Rewriting.emb φ : Semiproposition ℒₛₑₜ (n+1)) ⇜ ts) ε a
  refine ⟨y, fun x => (hy x).trans (and_congr Iff.rfl ?_)⟩
  rw [ev_subst]
  refine (ev_rew m _ _ Rew.emb _).trans (ev_congr m φ ?_ (funext fun i => i.elim))
  funext i
  refine (tv_bvar _ _ i).trans ?_
  cases i using Fin.cases with
  | zero => exact tv_bvar _ _ 0
  | succ j =>
    refine (tv_fvar _ _ j.val).trans ?_
    dsimp only [ε]; rw [dif_pos j.isLt]; rfl

end C14Cert
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}

def productRel (m : V → V → Prop) (W A p : V) :=
  ∃ i, m i W ∧ ∃ x, m x A ∧ Eval m ![p,i,x] kpair.dfn

lemma productEval (m : V → V → Prop) (P W A : V) :
    Eval m ![P,W,A] prod.dfn ↔ ∀ p, m p P ↔ productRel m W A p := by
  unfold Eval prod.dfn productRel
  simp only [ev_all,ev_iff,ev_mem_op,ev_bexsMem,call3,tv_bvar,Matrix.cons_val]

lemma productSet (h : ZFM m) (W A : V) :
    ∃ P, ∀ p, m p P ↔ productRel m W A p := by
  obtain ⟨d,hd⟩ := zf_pair h W A
  obtain ⟨u,hu⟩ := zf_union h d
  obtain ⟨q,hq⟩ := prod_ex h u
  let φ : SetTheorySemisentence 3 := “p W A. ∃ i ∈ W, ∃ x ∈ A, !kpair.dfn p i x”
  obtain ⟨P,hP⟩ := cut h q ![W,A] φ
  refine ⟨P,fun p => ?_⟩
  have he : Eval m ![p,W,A] φ ↔ productRel m W A p := by
    unfold Eval φ productRel
    simp only [ev_bexsMem,call3,tv_bvar,Matrix.cons_val]
  rw [hP,he]
  refine ⟨And.right,fun hp => ⟨(hq p).mpr ?_,hp⟩⟩
  obtain ⟨i,hi,x,hx,hk⟩ := hp
  exact ⟨i,(hu i).mpr ⟨W,(hd W).mpr (Or.inl rfl),hi⟩,
    x,(hu x).mpr ⟨A,(hd A).mpr (Or.inr rfl),hx⟩,hk⟩

lemma universalEdge (h : ZFM m) (E x y : V) :
    (∀ p, Eval m ![p,x,y] kpair.dfn → m p E) ↔ edge m E x y := by
  constructor
  · intro H
    obtain ⟨p,hp⟩ := kpair_exists h x y
    exact ⟨p,H p hp,hp⟩
  · rintro ⟨p,hp,hk⟩ q hq
    rwa [kpair_uniq h hq hk]

def Func (m : V → V → Prop) (W A f : V) :=
  (∀ p, m p f → productRel m W A p) ∧
    ∀ i, m i W → ∃! x, edge m f i x

lemma Func.typed (h : ZFM m) {W A f i x : V} (hf : Func m W A f)
    (hx : edge m f i x) : m i W ∧ m x A := by
  obtain ⟨p,hp,hk⟩ := hx
  obtain ⟨j,hj,y,hy,hk'⟩ := hf.1 _ hp
  obtain ⟨rfl,rfl⟩ := kpair_inj h hk hk'
  exact ⟨hj,hy⟩

lemma funcEval (h : ZFM m) (S W A : V) :
    Eval m ![S,A,W] function.dfn ↔ ∀ f, m f S ↔ Func m W A f := by
  unfold Eval function.dfn
  simp only [ev_all,ev_imp,ev_iff,ev_and,ev_mem_op,ev_eq_op,ev_ballMem,
    ev_existsUnique,nest2,nestF2,tv_bvar,Matrix.cons_val,forall_eq]
  refine forall_congr' fun f => iff_congr Iff.rfl (and_congr ?_ ?_)
  · have hsub : ∀ P, Eval m ![f,P] isSubsetOf ↔ ∀ p, m p f → m p P := by
      intro P; unfold Eval isSubsetOf
      simp only [ev_ballMem,ev_mem_op,tv_bvar,Matrix.cons_val]
    constructor
    · intro H p hp
      obtain ⟨P,hP⟩ := productSet h W A
      exact (hP p).mp ((hsub P).mp (H P ((productEval m P W A).mpr hP)) p hp)
    · intro H P hP
      exact (hsub P).mpr fun p hp => ((productEval m P W A).mp hP p).mpr (H p hp)
  · refine forall_congr' fun i => imp_congr Iff.rfl ?_
    have he := universalEdge h f i
    unfold Eval at he
    simp only [he]

lemma funcSet (h : ZFM m) (W A : V) : ∃ S, Eval m ![S,A,W] function.dfn := by
  obtain ⟨P,hP⟩ := productSet h W A
  obtain ⟨Q,hQ⟩ := zf_power h P
  let φ : SetTheorySemisentence 2 := “f W. ∀ i ∈ W, ∃! x, !qForm i x f”
  obtain ⟨S,hS⟩ := cut h Q ![W] φ
  refine ⟨S,(funcEval h S W A).mpr fun f => ?_⟩
  rw [hS,hQ]
  refine and_congr (forall_congr' fun p => imp_congr Iff.rfl (hP p)) ?_
  unfold Eval φ
  simp only [ev_ballMem,ev_existsUnique,call3,tv_bvar,Matrix.cons_val]
  have he := qEval m
  unfold Eval at he
  simp only [he]

end C14Cert
end

section
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

def edgeF : SetTheorySemisentence 3 := f“x y E. !kpair.dfn x y ∈ E”
def stdF : SetTheorySemisentence 2 :=
  let e := edgeF
  “A E. (∀ x ∈ A, ∀ y ∈ A, (∀ z, !e z x E ↔ !e z y E) → x = y) ∧
   (∀ x ∈ A, ∀ y ∈ A, ∃ z ∈ A, ∀ t, !e t z E ↔ t = x ∨ t = y) ∧
   (∀ x ∈ A, ∃ y ∈ A, ∀ z, !e z y E ↔ ∃ t, !e t x E ∧ !e z t E) ∧
   (∀ x ∈ A, ∃ y ∈ A, ∀ z ∈ A, !e z y E ↔ ∀ t, !e t z E → !e t x E) ∧
   (∃ I ∈ A, (∃ x, !e x I E ∧ ∀ z, ¬!e z x E) ∧ ∀ x, !e x I E →
   ∀ y ∈ A, (∀ z, !e z y E ↔ z = x ∨ !e z x E) → !e y I E) ∧
   (∀ x t, !e t x E → ∃ y, !e y x E ∧ ∀ z, !e z x E → ¬!e z y E) ∧
   ∀ F ∈ A, (∀ x, !e x F E → ∃ y, !e y x E) →
   (∀ x y z, !e x F E → !e y F E → !e z x E → !e z y E → x = y) →
   ∃ c ∈ A, ∀ x, !e x F E → ∃! y, !e y c E ∧ !e y x E”

end C14Cert
end

section
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}

def atmLaw (m : V → V → Prop) (A E F B : V) :=
  ∀ u, m u F → ∀ v, m v F →
    (∃ U, m U B ∧ ∀ b, m b A → (m b U ↔ ∃ x, edge m u b x ∧ edge m v b x)) ∧
    ∃ U, m U B ∧ ∀ b, m b A → (m b U ↔ ∃ x y, edge m u b x ∧ edge m v b y ∧ edge m E x y)

def nandLaw (m : V → V → Prop) (A B : V) :=
  ∀ U, m U B → ∀ T, m T B → ∃ D, m D B ∧ ∀ b, m b A → (m b D ↔ ¬(m b U ∧ m b T))

def projLaw (m : V → V → Prop) (A L B : V) :=
  ∀ U, m U B → ∃ D, m D B ∧ ∀ b, m b A → (m b D ↔ ∃ c, m c A ∧ m c U ∧ edge m L c b)

def constLaw (m : V → V → Prop) (A F : V) :=
  ∀ x, m x A → ∃ u, m u F ∧ ∀ b, m b A → ∀ y, edge m u b y ↔ y = x

def compLaw (m : V → V → Prop) (A L F : V) :=
  ∀ u, m u F → ∃ v, m v F ∧ ∀ c, m c A → ∀ b, m b A → edge m L c b →
    ∀ y, edge m v c y ↔ edge m u b y

def ontoLaw (m : V → V → Prop) (A L R : V) :=
  ∀ b, m b A → ∀ x, m x A → ∃ c, m c A ∧ edge m L c b ∧ edge m R c x

def binRel (m : V → V → Prop) (A L R U x y : V) :=
  ∃ c, m c A ∧ m c U ∧ edge m L c x ∧ edge m R c y

def imgLaw (m : V → V → Prop) (A E L R B : V) :=
  ∀ U, m U B → (∀ x, m x A → ∃! y, m y A ∧ binRel m A L R U x y) →
    ∀ a, m a A → ∃ b, m b A ∧ ∀ y, m y A →
      (edge m E y b ↔ ∃ x, edge m E x a ∧ binRel m A L R U x y)

def finiteLaws (m : V → V → Prop) (A E L R F B : V) :=
  (∀ p, m p E → productRel m A A p) ∧ Eval m ![A,E] stdF ∧
  Func m A A L ∧ Func m A A R ∧ m L F ∧ m R F ∧ ontoLaw m A L R ∧
  constLaw m A F ∧ compLaw m A L F ∧ atmLaw m A E F B ∧ nandLaw m A B ∧
  projLaw m A L B ∧ imgLaw m A E L R B

end C14Cert
end

section
/- Total decoding of internal ordered pairs. -/
namespace C14Cert.Elementary
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {D : Type} {R : D → D → Prop} {G : ∀ n : ℕ, ((Fin n → D) → Prop) → Prop}

lemma kpInj {p a b c d : D} (h : kp R p a b) (k : kp R p c d) : a = c ∧ b = d := by
  obtain ⟨s,t,hs,ht,hp⟩ := h
  obtain ⟨u,v,hu,hv,hq⟩ := k
  have ac : a = c := by
    have hau : R a u := by
      rcases (hp u).mp ((hq u).mpr (.inl rfl)) with rfl | rfl
      · exact (hs _).mpr (.inl rfl)
      · exact (ht _).mpr (.inl rfl)
    exact or_self_iff.mp ((hu a).mp hau)
  subst c
  have hb : b = a ∨ b = d := by
    have hbt := (ht b).mpr (.inr rfl)
    rcases (hq t).mp ((hp t).mpr (.inr rfl)) with rfl | rfl
    · exact .inl (or_self_iff.mp ((hu b).mp hbt))
    · exact (hv b).mp hbt
  have hd : d = a ∨ d = b := by
    have hdv := (hv d).mpr (.inr rfl)
    rcases (hp v).mp ((hq v).mpr (.inr rfl)) with rfl | rfl
    · exact .inl (or_self_iff.mp ((hs d).mp hdv))
    · exact (ht d).mp hdv
  exact ⟨rfl,hb.elim (fun e => hd.elim (fun f => e.trans f.symm) Eq.symm) id⟩

def total (P : D → D → Prop) (a x y : D) := P x y ∨ (¬∃ z, P x z) ∧ y = a

lemma totalGraph (H : Elementary R G) {P : D → D → Prop}
    (hp : G 2 (fun e => P (e 0) (e 1))) (a : D) :
    G 2 (fun e => total P a (e 0) (e 1)) :=
  H.disj hp (H.conj (H.neg (H.ex 2 _ (H.two (p := P) hp 1 0))) (H.param 1 a))

lemma totalUnique {P : D → D → Prop} (hu : ∀ x y z, P x y → P x z → y = z)
    (a x : D) : ∃! y, total P a x y := by
  by_cases h : ∃ y, P x y
  · obtain ⟨y,hy⟩ := h
    exact ⟨y,.inl hy,fun z hz => hz.elim (fun t => hu x z y t hy)
      (fun t => (t.1 ⟨y,hy⟩).elim)⟩
  · exact ⟨a,.inr ⟨h,rfl⟩,fun z hz => hz.elim (fun t => (h ⟨z,t⟩).elim) And.right⟩

lemma projections (H : Elementary R G) (a : D) (hp : ∀ x y, ∃ p, upair R p x y) :
    ∃ L T : D → D → Prop, G 2 (fun e => L (e 0) (e 1)) ∧ G 2 (fun e => T (e 0) (e 1)) ∧
      (∀ x, ∃! y, L x y) ∧ (∀ x, ∃! y, T x y) ∧ ∀ x y, ∃ c, L c x ∧ T c y := by
  let l := fun p x => ∃ y, kp R p x y
  let r := fun p y => ∃ x, kp R p x y
  refine ⟨total l a,total r a,H.totalGraph (P := l) (H.ex 2 _ (H.pair 1 2 0)) a,
    H.totalGraph (P := r) (H.ex 2 _ (H.pair 1 0 2)) a,
    totalUnique (P := l) ?_ a,totalUnique (P := r) ?_ a,?_⟩
  · rintro p x y ⟨_,h⟩ ⟨_,k⟩; exact (kpInj h k).1
  · rintro p x y ⟨_,h⟩ ⟨_,k⟩; exact (kpInj h k).2
  · intro x y
    obtain ⟨s,hs⟩ := hp x x
    obtain ⟨t,ht⟩ := hp x y
    obtain ⟨p,he⟩ := hp s t
    have hk : kp R p x y := ⟨s,t,hs,ht,he⟩
    exact ⟨p,.inl ⟨y,hk⟩,.inl ⟨x,hk⟩⟩
end C14Cert.Elementary
end

section
/- Separate total maps by agreement on the domain square. -/
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop} {A E B U F : V}
    {G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop}

def pwUnary (m : V → V → Prop) (A B : V)
    (G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop) :=
  ∀ P, G 1 P ↔ ∃ u, m u B ∧ ∀ x : Dom m A, P ![x] ↔ m x.val u

def pwBinary (m : V → V → Prop) (A U : V)
    (G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop) :=
  ∀ P, G 2 P ↔ ∃ u, m u U ∧ ∀ x y : Dom m A, P ![x,y] ↔ edge m u x.val y.val

def pwMaps (m : V → V → Prop) (A F : V)
    (G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop) :=
  ∀ f, m f F ↔ Func m A A f ∧ G 2 (fun e => edge m f (e 0).val (e 1).val)

lemma pwMapSet (h : ZFM m) (hc : pwBinary m A U G) : ∃ F, pwMaps m A F G := by
  obtain ⟨S,hS⟩ := funcSet h A A
  let φ : SetTheorySemisentence 3 :=
    “f A U. ∃ u ∈ U, ∀ x ∈ A, ∀ y ∈ A, !qForm x y f ↔ !qForm x y u”
  obtain ⟨F,hF⟩ := cut h S ![A,U] φ
  refine ⟨F,fun f => (hF f).trans (and_congr ((funcEval h S A A).mp hS f) ?_)⟩
  have he := qEval m
  unfold Eval at he
  unfold Eval φ
  simp only [ev_bexsMem,ev_ballMem,ev_iff,call3,tv_bvar,Matrix.cons_val,he]
  rw [hc]
  constructor
  · rintro ⟨u,hu,hh⟩
    exact ⟨u,hu,fun x y => hh _ x.property _ y.property⟩
  · rintro ⟨u,hu,hh⟩
    exact ⟨u,hu,fun x hx y hy => hh ⟨x,hx⟩ ⟨y,hy⟩⟩

lemma pwRealize (h : ZFM m) (hc : pwBinary m A U G) (hm : pwMaps m A F G)
    {P : Dom m A → Dom m A → Prop} (hp : G 2 (fun e => P (e 0) (e 1)))
    (ht : ∀ x, ∃! y, P x y) :
    ∃ f, m f F ∧ ∀ x y : Dom m A, edge m f x.val y.val ↔ P x y := by
  obtain ⟨u,hu,hp'⟩ := (hc _).mp hp
  obtain ⟨T,hT⟩ := productSet h A A
  let φ : SetTheorySemisentence 2 := “p u. p ∈ u”
  obtain ⟨f,hf⟩ := cut h T ![u] φ
  unfold Eval φ at hf
  simp only [ev_mem_op,tv_bvar,Matrix.cons_val] at hf
  have sub : ∀ p, m p f → productRel m A A p := fun p t => (hT p).mp ((hf p).mp t).1
  have he : ∀ x y : Dom m A, edge m f x.val y.val ↔ edge m u x.val y.val := by
    intro x y
    constructor
    · rintro ⟨p,t,k⟩; exact ⟨p,((hf p).mp t).2,k⟩
    · rintro ⟨p,t,k⟩
      exact ⟨p,(hf p).mpr ⟨(hT p).mpr ⟨_,x.property,_,y.property,k⟩,t⟩,k⟩
  have eq : ∀ x y : Dom m A, edge m f x.val y.val ↔ P x y :=
    fun x y => (he x y).trans (hp' x y).symm
  refine ⟨f,(hm f).mpr ⟨⟨sub,?_⟩,(hc _).mpr ⟨u,hu,he⟩⟩,eq⟩
  intro x hx
  obtain ⟨y,hy,uniq⟩ := ht ⟨x,hx⟩
  refine ⟨y.val,(eq _ _).mpr hy,?_⟩
  rintro z ⟨p,t,k⟩
  obtain ⟨a,ha,b,hb,k'⟩ := sub p t
  obtain ⟨rfl,rfl⟩ := kpair_inj h k k'
  exact congrArg Subtype.val (uniq ⟨z,hb⟩ ((eq _ _).mp ⟨p,t,k⟩))
end C14Cert
end

section
/- Extract the pairing axiom and describe a world with class replacement. -/
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop} {A E : V}

def pwReplacement {D : Type} (R : D → D → Prop)
    (G : ∀ n : ℕ, ((Fin n → D) → Prop) → Prop) :=
  ∀ P, G 2 P → (∀ x, ∃! y, P ![x,y]) →
    ∀ a, ∃ b, ∀ y, R y b ↔ ∃ x, R x a ∧ P ![x,y]

def exZWorld (m : V → V → Prop) :=
  ∃ A E : V, let D := Dom m A
    let R := graph m A E
    Nonempty D ∧ (∀ p, m p E → productRel m A A p) ∧ Eval m ![A,E] stdF ∧
    ∃ G : ∀ n : ℕ, ((Fin n → D) → Prop) → Prop,
      Elementary R G ∧ (∃ B, pwUnary m A B G) ∧ (∃ U, pwBinary m A U G) ∧ pwReplacement R G

lemma pwPairing (h : ZFM m) (hz : Eval m ![A,E] stdF) :
    ∀ x y, ∃ p, Elementary.upair (graph m A E) p x y := by
  unfold Eval stdF at hz
  rw [ev_and] at hz
  obtain ⟨_,hz⟩ := hz
  rw [ev_and] at hz
  obtain ⟨hp,_⟩ := hz
  have ee : ∀ x y, Eval m ![x,y,E] edgeF ↔ edge m E x y := fun x y => e_sem h x y E
  unfold Eval at ee
  simp only [ev_ballMem,ev_bexsMem,ev_all,ev_iff,ev_or,ev_eq_op,call3,tv_bvar,Matrix.cons_val,ee] at hp
  intro x y
  obtain ⟨p,hpA,t⟩ := hp _ x.property _ y.property
  exact ⟨⟨p,hpA⟩,fun w => (t w.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)⟩

lemma pwZF (h : ∀ φ ∈ 𝗭𝗙𝗖, exEv.choose m ![] Empty.elim φ) : ZFM m :=
  fun φ hφ => h φ (Or.inl hφ)
end C14Cert
end

section
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/proofs/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.lean#L1-L1012 (via LTS Wiki)
namespace KQuot
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
open C14Cert RegZF

/- ## Set theory inside a model -/
/-- `q` is the Kuratowski pair of `a`, `b` -/
def isP {V : Type} (m : V → V → Prop) (q a b : V) : Prop :=
  ∃ s d, (∀ w, m w s ↔ w = a) ∧ (∀ w, m w d ↔ w = a ∨ w = b) ∧ ∀ w, m w q ↔ w = s ∨ w = d

lemma un_isP : Un 3 (fun _ m e => isP m (e 0) (e 1) (e 2)) := by
  unfold isP; with_reducible repeat (first | refine Un.mem _ _ | refine Un.eq _ _ | refine Un.and ?_ ?_ | refine Un.or ?_ ?_ | refine Un.iff ?_ ?_ | refine Un.all ?_ | refine Un.ex ?_)
lemma Df.pair {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b c : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) :
    Df m (fun e => isP m (a e) (b e) (c e)) := un_isP.df3 (p := fun _ m => isP m) ha hb hc

lemma Z.ne {V : Type} {m : V → V → Prop} (h : Z V m) : Nonempty V := (zf_empty h).nonempty
lemma Z.kp {V : Type} {m : V → V → Prop} (h : Z V m) {q a b : V} :
    exEv.choose m ![q, a, b] Empty.elim SetTheory.kpair.dfn ↔ isP m q a b := kpair_eval_iff h q a b

section
variable {V : Type} {m : V → V → Prop} (h : Z V m)

lemma Z.pex (h : Z V m) (a b : V) : ∃ q, isP m q a b := by
  obtain ⟨q, hq⟩ := kpair_exists h a b; exact ⟨q, h.kp.1 hq⟩
lemma Z.pinj (h : Z V m) {q a b c d : V} (h1 : isP m q a b) (h2 : isP m q c d) : a = c ∧ b = d :=
  kpair_inj h (h.kp.2 h1) (h.kp.2 h2)
lemma Z.puq (h : Z V m) {q r a b : V} (h1 : isP m q a b) (h2 : isP m r a b) : q = r :=
  kpair_uniq h (h.kp.2 h1) (h.kp.2 h2)
lemma Z.ext (h : Z V m) {x y : V} (hh : ∀ z, m z x ↔ m z y) : x = y := (zf_ext h x y).2 hh
lemma Z.sep (h : Z V m) {p : V → Prop} (hp : Df m (fun e : Fin 1 → V => p (e 0))) (x : V) :
    ∃ y, ∀ z, m z y ↔ m z x ∧ p z := by
  obtain ⟨φ, ε, hφ⟩ := hp
  obtain ⟨y, hy⟩ := zf_sep h φ ε x
  exact ⟨y, fun z => (hy z).trans (and_congr Iff.rfl (hφ ![z]))⟩
/-- a definable class inside a set is a set -/
lemma Z.sep' (h : Z V m) {p : V → Prop} (hp : Df m (fun e : Fin 1 → V => p (e 0))) (x : V) (hx : ∀ z, p z → m z x) :
    ∃ y, ∀ z, m z y ↔ p z := by
  obtain ⟨y, hy⟩ := h.sep hp x
  exact ⟨y, fun z => (hy z).trans ⟨fun a => a.2, fun a => ⟨hx z a, a⟩⟩⟩
lemma Z.rep (h : Z V m) {p : V → V → Prop} (hp : Df m (fun e : Fin 2 → V => p (e 0) (e 1))) (hf : ∀ x, ∃! y, p x y) (X : V) :
    ∃ Y, ∀ y, m y Y ↔ ∃ x, m x X ∧ p x y := by
  obtain ⟨φ, ε, hφ⟩ := hp
  obtain ⟨Y, hY⟩ := zf_rep h φ ε (fun x => by
    obtain ⟨y, h1, h2⟩ := hf x
    exact ⟨y, (hφ ![x, y]).2 h1, fun z hz => h2 z ((hφ ![x, z]).1 hz)⟩) X
  exact ⟨Y, fun y => (hY y).trans (exists_congr fun x => and_congr Iff.rfl (hφ ![x, y]))⟩
lemma Z.un2 (h : Z V m) (a b : V) : ∃ c, ∀ z, m z c ↔ m z a ∨ m z b := by
  obtain ⟨d, hd⟩ := zf_pair h a b
  obtain ⟨c, hc⟩ := zf_union h d
  refine ⟨c, fun z => (hc z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, hz⟩; rcases (hd w).1 hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨a, (hd a).2 (Or.inl rfl), hz⟩
    · exact ⟨b, (hd b).2 (Or.inr rfl), hz⟩
lemma Z.pow (h : Z V m) (x : V) : ∃ y, ∀ z, m z y ↔ ∀ w, m w z → m w x := by
  exact zf_power h x
end

section
variable {V : Type} {m : V → V → Prop} (h : Z V m)

lemma Z.prod (h : Z V m) (a b : V) : ∃ c, ∀ q, m q c ↔ ∃ x y, m x a ∧ m y b ∧ isP m q x y := by
  have := h.ne
  obtain ⟨u, hu⟩ := h.un2 a b
  obtain ⟨p, hp⟩ := h.pow u
  obtain ⟨r, hr⟩ := h.pow p
  refine h.sep' (p := fun q => ∃ x y, m x a ∧ m y b ∧ isP m q x y) (by with_reducible repeat (first | exact Tm.v _ | exact Tm.c _ | refine Df.pair ?_ ?_ ?_ | refine Df.mem ?_ ?_ | refine Df.and ?_ ?_ | refine Df.ex ?_)) r ?_
  rintro q ⟨x, y, hx, hy, s, d, hs, hd, hw⟩
  rw [hr]; intro w hq; rw [hp]; intro t ht
  rcases (hw w).1 hq with rfl | rfl
  · rw [(hs t).1 ht]; exact (hu x).2 (Or.inl hx)
  · rcases (hd t).1 ht with rfl | rfl
    · exact (hu _).2 (Or.inl hx)
    · exact (hu _).2 (Or.inr hy)
end

end KQuot
end

section
namespace KInner
open C14Cert KQuot
open scoped Classical
variable {D : Type} {R : D → D → Prop} {G : ∀ n : ℕ, ((Fin n → D) → Prop) → Prop}
abbrev Defs (R : D → D → Prop) (n : ℕ) := @Df D R n
def Map (R : D → D → Prop) (f : D → D) := Defs R 2 (fun e => f (e 0) = e 1)

lemma elementary [Nonempty D] : Elementary R (Defs R) := by
  refine ⟨fun _ i j => ⟨Df.eq (Tm.v i) (Tm.v j),Df.mem (Tm.v i) (Tm.v j)⟩,
    fun _ _ _ h k => Df.not (Df.and h k),?_,?_⟩
  · intro n P h
    apply Df.ex (R := fun x e => P (x :> e))
    simpa only [KQuot.cons_eta] using h
  · intro n k P h s
    apply Df.sub h (fun i e => Sum.elim e id (s i))
    intro i
    cases s i with
    | inl j => exact Tm.v j
    | inr a => exact Tm.c a

lemma substMaps (H : Elementary R G) {n k : ℕ} {P : (Fin n → D) → Prop} (hp : G n P)
    (f : Fin n → D → D) (hf : ∀ i, G 2 (fun e => f i (e 0) = e 1)) (j : Fin n → Fin k) :
    G k (fun e => P (fun i => f i (e (j i)))) := by
  suffices aux : ∀ S : Finset (Fin n), ∀ {r} (a b : Fin n → Fin r),
      G r (fun e => P (fun i => if i ∈ S then f i (e (a i)) else e (b i))) by
    simpa using aux Finset.univ j j
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro r a b
    simpa using H.sub n r P hp (fun i => .inl (b i))
  | @insert i S hi ih =>
    intro r a b
    have h := ih (r := r+1) (fun l => (a l).succ) (fun l => if l = i then 0 else (b l).succ)
    refine H.cong (H.ex r _ (H.conj (H.two (p := fun x y => f i x = y) (hf i) (a i).succ 0) h)) ?_
    intro e
    have elim (v : D) (Q : D → Prop) : (∃ x, v = x ∧ Q x) ↔ Q v := by simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, elim]
    apply iff_of_eq
    apply congrArg P
    funext l
    by_cases hl : l = i
    · subst l; simp [hi]
    · simp [hl]

lemma comp [Nonempty D] {f g : D → D} (hf : Map R f) (hg : Map R g) : Map R (fun x => f (g x)) := by
  let H : Elementary R (Defs R) := elementary
  refine H.cong (H.ex 2 _ (H.conj (H.two (p := fun x y => g x = y) hg 1 0)
    (H.two (p := fun x y => f x = y) hf 0 2))) ?_
  intro e; simp

lemma projs (z : Z D R) : ∃ l r : D → D, Map R l ∧ Map R r ∧
    ∀ p x y, isP R p x y → l p = x ∧ r p = y := by
  have := z.ne
  let H : Elementary R (Defs R) := elementary
  let a := Classical.arbitrary D
  let L := fun p x => ∃ y, isP R p x y
  let T := fun p y => ∃ x, isP R p x y
  have hl := Elementary.totalUnique (P := L) (by rintro p x y ⟨_,h⟩ ⟨_,k⟩; exact (z.pinj h k).1) a
  have hr := Elementary.totalUnique (P := T) (by rintro p x y ⟨_,h⟩ ⟨_,k⟩; exact (z.pinj h k).2) a
  let l := fun p => (hl p).choose
  let r := fun p => (hr p).choose
  refine ⟨l,r,?_,?_,fun p x y h => ⟨((hl p).choose_spec.2 x (.inl ⟨y,h⟩)).symm,
    ((hr p).choose_spec.2 y (.inl ⟨x,h⟩)).symm⟩⟩
  · refine H.cong (H.totalGraph (P := L) (H.ex 2 _ (Df.pair (Tm.v 1) (Tm.v 2) (Tm.v 0))) a) ?_
    exact fun e => ⟨fun h => ((hl _).choose_spec.2 _ h).symm,fun h => h ▸ (hl _).choose_spec.1⟩
  · refine H.cong (H.totalGraph (P := T) (H.ex 2 _ (Df.pair (Tm.v 1) (Tm.v 0) (Tm.v 2))) a) ?_
    exact fun e => ⟨fun h => ((hr _).choose_spec.2 _ h).symm,fun h => h ▸ (hr _).choose_spec.1⟩
end KInner
end

section
namespace KInner
open C14Cert KQuot FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {A : Type} {m : A → A → Prop} {G : ∀ n : ℕ, ((Fin n → A) → Prop) → Prop}
def Amen (m : A → A → Prop) {n} (P : (Fin n → A) → Prop) :=
  ∀ (X : A) (f : Fin n → A → A), (∀ i, Map m (f i)) →
    ∃ Z, ∀ u, m u X → (m u Z ↔ P (fun i => f i u))

def Classes (m : A → A → Prop) (G : ∀ n : ℕ, ((Fin n → A) → Prop) → Prop)
    (n : ℕ) (P : (Fin n → A) → Prop) := G n P ∧ Amen m P

def Bound (m : A → A → Prop) (G : ∀ n : ℕ, ((Fin n → A) → Prop) → Prop) :=
  ∀ F : A → A → Prop, G 2 (fun e => F (e 0) (e 1)) →
    ∀ X, ∃ Y, ∀ x, m x X → (∃ y, F x y) → ∃ y, m y Y ∧ F x y

variable (z : Z A m) (H : Elementary m G) (B : Bound m G)

lemma amenDf (z : Z A m) {n} {P : (Fin n → A) → Prop} (h : Df m P) : Amen m P := by
  have := z.ne
  intro X f hf
  obtain ⟨Y,hY⟩ := z.sep (p := fun u => P (fun i => f i u))
    (substMaps elementary h f hf (fun _ => 0)) X
  exact ⟨Y,fun u hu => (hY u).trans (and_iff_right hu)⟩

lemma prodTest (z : Z A m) {F : A → A → Prop} (X Y : A)
    (h : ∀ C l r, Map m l → Map m r → ∃ U, ∀ p, m p C → (m p U ↔ F (l p) (r p))) :
    ∃ U, ∀ x y, m x X → m y Y → ((∃ p, isP m p x y ∧ m p U) ↔ F x y) := by
  obtain ⟨l,r,hl,hr,hp⟩ := projs z
  obtain ⟨C,hC⟩ := z.prod X Y
  obtain ⟨U,hU⟩ := h C l r hl hr
  refine ⟨U,fun x y hx hy => ?_⟩
  have step (p) (k : isP m p x y) := hU p ((hC p).2 ⟨x,y,hx,hy,k⟩)
  constructor
  · rintro ⟨p,k,hp'⟩
    simpa only [(hp p x y k).1,(hp p x y k).2] using (step p k).1 hp'
  · intro hf
    obtain ⟨p,k⟩ := z.pex x y
    exact ⟨p,k,(step p k).2 (by rwa [(hp p x y k).1,(hp p x y k).2])⟩

lemma closed (z : Z A m) (H : Elementary m G) (B : Bound m G) : Elementary m (Classes m G) := by
  have := z.ne
  refine ⟨fun n i j => ⟨⟨(H.atom n i j).1,amenDf z (Df.eq (Tm.v i) (Tm.v j))⟩,
    ⟨(H.atom n i j).2,amenDf z (Df.mem (Tm.v i) (Tm.v j))⟩⟩,?_,?_,?_⟩
  · rintro n P Q ⟨a,b⟩ ⟨c,d⟩
    refine ⟨H.nand n _ _ a c,fun X f hf => ?_⟩
    obtain ⟨Y,hY⟩ := b X f hf
    obtain ⟨U,hU⟩ := d X f hf
    obtain ⟨V,hV⟩ := z.sep (p := fun u => ¬(m u Y ∧ m u U))
      (Df.not (Df.and (Df.mem (Tm.v 0) (Tm.c Y)) (Df.mem (Tm.v 0) (Tm.c U)))) X
    exact ⟨V,fun u hu => by rw [hV, and_iff_right hu,hY u hu,hU u hu]⟩
  · rintro n P ⟨a,b⟩
    refine ⟨H.ex n _ a,fun X f hf => ?_⟩
    let F := fun x y => P (y :> fun i => f i x)
    have g : G 2 (fun e => F (e 0) (e 1)) := by
      have mid : Map m id := Df.eq (Tm.v 0) (Tm.v 1)
      have maps : ∀ i, Map m ((id :> f) i) := by
        intro i; cases i using Fin.cases with
        | zero => exact mid
        | succ j => exact hf j
      refine H.cong (substMaps H a (id :> f) (fun i => df H (maps i)) (1 :> fun _ => 0)) ?_
      intro e; apply iff_of_eq; apply congrArg P; funext i; cases i using Fin.cases <;> rfl
    obtain ⟨Y,hY⟩ := B F g X
    obtain ⟨U,hU⟩ := prodTest z (F := F) X Y (by
      intro C l r hl hr
      have maps : ∀ i, Map m ((r :> fun j => fun x => f j (l x)) i) := by
        intro i; cases i using Fin.cases with
        | zero => exact hr
        | succ j => exact comp (f := f j) (g := l) (hf j) hl
      obtain ⟨U,hU⟩ := b C _ maps
      refine ⟨U,fun p hp => (hU p hp).trans ?_⟩
      apply iff_of_eq; apply congrArg P; funext i; cases i using Fin.cases <;> rfl)
    let T := fun x => ∃ y, m y Y ∧ ∃ p, isP m p x y ∧ m p U
    have dt : Defs m 1 (fun e => T (e 0)) :=
      elementary.ex 1 _ (Df.and (Df.mem (Tm.v 0) (Tm.c Y))
        (elementary.ex 2 _ (Df.and (Df.pair (Tm.v 0) (Tm.v 2) (Tm.v 1)) (Df.mem (Tm.v 0) (Tm.c U)))))
    obtain ⟨V,hV⟩ := z.sep (p := T) dt X
    refine ⟨V,fun x hx => (hV x).trans ((and_iff_right hx).trans ?_)⟩
    constructor
    · rintro ⟨y,hy,k⟩; exact ⟨y,(hU x y hx hy).1 k⟩
    · intro k; obtain ⟨y,hy,t⟩ := hY x hx k; exact ⟨y,hy,(hU x y hx hy).2 t⟩
  · rintro n k P ⟨a,b⟩ s
    refine ⟨H.sub _ _ _ a s,fun X f hf => ?_⟩
    let g := fun i => Sum.elim f (fun c _ => c) (s i)
    have hg : ∀ i, Map m (g i) := by
      intro i; unfold g; cases s i with
      | inl j => exact hf j
      | inr c => exact Df.eq (Tm.c c) (Tm.v 1)
    obtain ⟨U,hU⟩ := b X g hg
    refine ⟨U,fun x hx => (hU x hx).trans ?_⟩
    apply iff_of_eq; apply congrArg P; funext i; unfold g; cases s i <;> rfl
end KInner
end

section
namespace KInner
open C14Cert KQuot
variable {A : Type} {m : A → A → Prop} {G : ∀ n : ℕ, ((Fin n → A) → Prop) → Prop}
variable (z : Z A m)

lemma unary (z : Z A m) (P : (Fin 1 → A) → Prop) : Amen m P ↔
    ∀ X, ∃ U, ∀ x, m x X → (m x U ↔ P ![x]) := by
  have := z.ne
  constructor
  · intro h X
    obtain ⟨U,hU⟩ := h X (fun _ => id) (fun _ => Df.eq (Tm.v 0) (Tm.v 1))
    refine ⟨U,fun x hx => (hU x hx).trans ?_⟩
    apply iff_of_eq; apply congrArg P; funext i; fin_cases i; rfl
  · intro h X f hf
    obtain ⟨Y,hY⟩ := z.rep (p := fun x y => f 0 x = y) (hf 0)
      (fun x => ⟨_,rfl,fun _ h => h.symm⟩) X
    obtain ⟨U,hU⟩ := h Y
    have d := substMaps (elementary (R := m)) (P := fun e : Fin 1 → A => m (e 0) U)
      (Df.mem (Tm.v 0) (Tm.c U)) f hf (k := 1) (fun _ => 0)
    obtain ⟨V,hV⟩ := z.sep (p := fun x => m (f 0 x) U) d X
    refine ⟨V,fun x hx => (hV x).trans ((and_iff_right hx).trans
      ((hU _ ((hY _).2 ⟨x,hx,rfl⟩)).trans ?_))⟩
    apply iff_of_eq; apply congrArg P; funext i; fin_cases i; rfl

lemma binary (z : Z A m) (P : (Fin 2 → A) → Prop) : Amen m P ↔
    ∀ X, ∃ U, ∀ x y, m x X → m y X → ((∃ p, isP m p x y ∧ m p U) ↔ P ![x,y]) := by
  have := z.ne
  constructor
  · intro h X
    apply prodTest z (F := fun x y => P ![x,y]) X X
    intro C l r hl hr
    have maps : ∀ i, Map m (![l,r] i) := by intro i; fin_cases i; exact hl; exact hr
    obtain ⟨U,hU⟩ := h C _ maps
    refine ⟨U,fun x hx => (hU x hx).trans ?_⟩
    apply iff_of_eq; apply congrArg P; funext i; fin_cases i <;> rfl
  · intro h X f hf
    have image (i : Fin 2) := z.rep (p := fun x y => f i x = y) (hf i)
      (fun x => ⟨_,rfl,fun _ h => h.symm⟩) X
    obtain ⟨Y,hY⟩ := image 0
    obtain ⟨T,hT⟩ := image 1
    obtain ⟨B,hB⟩ := z.un2 Y T
    obtain ⟨U,hU⟩ := h B
    let Q := fun e : Fin 2 → A => ∃ p, isP m p (e 0) (e 1) ∧ m p U
    have d : Defs m 2 Q := elementary.ex 2 _
      (Df.and (Df.pair (Tm.v 0) (Tm.v 1) (Tm.v 2)) (Df.mem (Tm.v 0) (Tm.c U)))
    obtain ⟨V,hV⟩ := z.sep (p := fun x => Q (fun i => f i x))
      (substMaps elementary d f hf (fun _ => 0)) X
    refine ⟨V,fun x hx => (hV x).trans ((and_iff_right hx).trans
      ((hU _ _ ((hB _).2 (.inl ((hY _).2 ⟨x,hx,rfl⟩)))
        ((hB _).2 (.inr ((hT _).2 ⟨x,hx,rfl⟩)))).trans ?_))⟩
    apply iff_of_eq; apply congrArg P; funext i; fin_cases i <;> rfl

lemma replacement (z : Z A m) (H : Elementary m G) (B : Bound m G) : pwReplacement m (Classes m G) := by
  have := z.ne
  intro P hP hu X
  let F := fun x y => P ![x,y]
  have E := closed z H B
  have hf : Classes m G 2 (fun e => F (e 0) (e 1)) := by
    apply E.cong hP; intro e; apply iff_of_eq; apply congrArg P; funext i; fin_cases i <;> rfl
  have hg := hf.1
  obtain ⟨Y,hY⟩ := B F hg X
  have a : Classes m G 1 (fun e => ∃ x, m x X ∧ F x (e 0)) :=
    E.ex 1 _ (E.conj (df E (Df.mem (Tm.v 0) (Tm.c X))) hf)
  obtain ⟨U,hU⟩ := ((unary z _).1 a.2) Y
  obtain ⟨V,hV⟩ := z.sep (p := fun y => m y U) (Df.mem (Tm.v 0) (Tm.c U)) Y
  refine ⟨V,fun y => (hV y).trans ⟨fun h => (hU y h.1).1 h.2,?_⟩⟩
  rintro ⟨x,hx,h⟩
  obtain ⟨t,ht,k⟩ := hY x hx ⟨y,h⟩
  have eq : t = y := (hu x).unique k h
  subst t
  exact ⟨ht,(hU y ht).2 ⟨x,hx,h⟩⟩
end KInner
end

section
namespace KInner
open C14Cert KQuot
open scoped Classical
variable {A W : Type} {m : A → A → Prop} {w : W → W → Prop}
  {G : ∀ n : ℕ, ((Fin n → A) → Prop) → Prop} {π : A → W}
def Pull (G : ∀ n : ℕ, ((Fin n → A) → Prop) → Prop) (π : A → W)
    (n : ℕ) (P : (Fin n → W) → Prop) := G n (fun e => P (fun i => π (e i)))

lemma pull (L : KQuot.Laws m G) (q : KQuot.IQ m w π) : Elementary w (Pull G π) := by
  have := L.ne
  have H : Elementary m G := ⟨L.atom,L.nand,L.ex,L.sub⟩
  refine ⟨fun n i j => ⟨L.df ((KQuot.Df.Eqq (KQuot.Tm.v i) (KQuot.Tm.v j)).of fun _ => (q.eqq _ _).symm),
    L.df ((KQuot.Df.Ep (KQuot.Tm.v i) (KQuot.Tm.v j)).of fun _ => (q.ep _ _).symm)⟩,
    fun n _ _ h k => L.nand n _ _ h k,?_,?_⟩
  · intro n P h
    unfold Pull at *
    refine H.cong (H.ex n _ h) ?_
    intro e
    have eq (x : A) : (fun i => π ((x :> e) i)) = (π x :> fun i => π (e i)) := by
      funext i; cases i using Fin.cases <;> rfl
    constructor
    · rintro ⟨x,hx⟩; exact ⟨π x,by rwa [← eq]⟩
    · rintro ⟨y,hy⟩; obtain ⟨x,_,rfl⟩ := q.surj y; exact ⟨x,by rwa [eq]⟩
  · intro n k P h s
    have sur : Function.Surjective π := fun y => (q.surj y).imp fun _ => And.right
    choose t ht using sur
    unfold Pull at *
    refine H.cong (H.sub n k _ h (fun i => Sum.map id t (s i))) ?_
    intro e; apply iff_of_eq; apply congrArg P; funext i
    dsimp only
    cases s i with
    | inl j => rfl
    | inr x => exact ht x

variable {J : ∀ n : ℕ, ((Fin n → W) → Prop) → Prop} {D : W → Prop}
def rel (w : W → W → Prop) (D : W → Prop) (x y : Subtype D) := w x.val y.val
def guard (D : W → Prop) {n} (P : (Fin n → Subtype D) → Prop) (e : Fin n → W) :=
  ∃ h : ∀ i, D (e i), P (fun i => ⟨e i,h i⟩)
def Restr (J : ∀ n : ℕ, ((Fin n → W) → Prop) → Prop) (D : W → Prop)
    (n : ℕ) (P : (Fin n → Subtype D) → Prop) := J n (guard D P)

lemma restrict (H : Elementary w J) (hd : J 1 (fun e => D (e 0))) :
    Elementary (rel w D) (Restr J D) := by
  have allD (n) : J n (fun e => ∀ i, D (e i)) := by
    suffices h : ∀ s : Finset (Fin n), J n (fun e => ∀ i ∈ s, D (e i)) by simpa using h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have c := H.ex 0 _ hd
      have u := H.sub 0 n _ c Fin.elim0
      exact H.cong (H.disj u (H.neg u)) fun e => by simp; tauto
    | @insert i s _ ih =>
      exact H.cong (H.conj (H.one (p := D) hd i) ih) fun e => by simp
  constructor
  · intro n i j
    constructor
    · refine H.cong (H.conj (allD n) (H.atom n i j).1) ?_
      exact fun e => ⟨fun h => ⟨h.1,Subtype.ext h.2⟩,fun ⟨h,t⟩ => ⟨h,congrArg Subtype.val t⟩⟩
    · refine H.cong (H.conj (allD n) (H.atom n i j).2) ?_
      exact fun e => ⟨fun h => ⟨h.1,h.2⟩,fun ⟨h,t⟩ => ⟨h,t⟩⟩
  · intro n P Q h k
    unfold Restr at *
    refine H.cong (H.conj (allD n) (H.nand n _ _ h k)) ?_
    intro e
    exact ⟨fun ⟨a,b⟩ => ⟨a,fun ⟨p,q⟩ => b ⟨⟨a,p⟩,⟨a,q⟩⟩⟩,
      fun ⟨a,b⟩ => ⟨a,fun ⟨⟨_,p⟩,⟨_,q⟩⟩ => b ⟨p,q⟩⟩⟩
  · intro n P h
    unfold Restr at *
    refine H.cong (H.ex n _ h) ?_
    intro e
    constructor
    · rintro ⟨x,hx,p⟩
      refine ⟨fun i => hx i.succ,⟨x,hx 0⟩,?_⟩
      convert p using 1
      funext i; cases i using Fin.cases <;> rfl
    · rintro ⟨he,x,p⟩
      refine ⟨x.val,Fin.cases x.property (fun i => he i),?_⟩
      convert p using 1
      funext i; cases i using Fin.cases <;> rfl
  · intro n k P h s
    unfold Restr at *
    let t := fun i => Sum.map id Subtype.val (s i)
    refine H.cong (H.conj (allD k) (H.sub n k _ h t)) ?_
    intro e
    have aux (he : ∀ i, D (e i)) : ∀ i, D (Sum.elim e id (t i)) := by
      intro i; unfold t; cases s i with
      | inl j => exact he j
      | inr x => exact x.property
    have eq (he : ∀ i, D (e i)) :
        (fun i => (⟨Sum.elim e id (t i),aux he i⟩ : Subtype D)) =
        (fun i => Sum.elim (fun j => (⟨e j,he j⟩ : Subtype D)) id (s i)) := by
      funext i; apply Subtype.ext; simp only [t]; cases s i <;> rfl
    exact ⟨fun ⟨a,_,b⟩ => ⟨a,by exact (congrArg P (eq a)).mp b⟩,fun ⟨a,b⟩ => ⟨a,aux a,by rw [eq]; exact b⟩⟩
end KInner
end

section
namespace KInner
open C14Cert KQuot
variable {A W : Type} {m : A → A → Prop} {w : W → W → Prop}
  {G : ∀ n : ℕ, ((Fin n → A) → Prop) → Prop} {π : A → W} {D : W → Prop}

def Cover (w : W → W → Prop) (D : W → Prop) :=
  ∀ C, (∀ u, w u C → D u) → ∃ Y, D Y ∧ ∀ u, w u C → w u Y

lemma bound (L : KQuot.Laws m G) (q : KQuot.IQ m w π)
    (_tr : ∀ x y, D y → w x y → D x) (cover : Cover w D) :
    Bound (rel w D) (Restr (Pull G π) D) := by
  intro F h X
  let T := fun x y => ∃ hx : D x, ∃ hy : D y, F ⟨x,hx⟩ ⟨y,hy⟩
  have H := pull L q
  have ht : Pull G π 2 (fun e => T (e 0) (e 1)) := by
    unfold Restr at h
    apply H.cong h
    intro e
    exact ⟨fun ⟨k,t⟩ => ⟨k 0,k 1,t⟩,fun ⟨a,b,t⟩ => ⟨by intro i; fin_cases i; exact a; exact b,t⟩⟩
  obtain ⟨C,hC,k⟩ := q.collect L (F := T) ht X.val
  obtain ⟨Y,hy,hY⟩ := cover C (by
    intro u hu
    obtain ⟨_,_,_,d,_⟩ := hC u hu
    exact d)
  refine ⟨⟨Y,hy⟩,?_⟩
  rintro x hx ⟨y,h⟩
  obtain ⟨u,⟨_,d,t⟩,hu⟩ := k x.val hx ⟨y.val,x.property,y.property,h⟩
  exact ⟨⟨u,d⟩,hY u hu,t⟩

def Inner (w : W → W → Prop) (G : ∀ n : ℕ, ((Fin n → A) → Prop) → Prop)
    (π : A → W) (D : W → Prop) := Classes (rel w D) (Restr (Pull G π) D)

theorem transfer (L : KQuot.Laws m G) (q : KQuot.IQ m w π)
    (hd : Df w (fun e : Fin 1 → W => D (e 0)))
    (tr : ∀ x y, D y → w x y → D x) (cover : Cover w D)
    (z : Z (Subtype D) (rel w D)) :
    Elementary (rel w D) (Inner w G π D) ∧ pwReplacement (rel w D) (Inner w G π D) := by
  have H := pull L q
  have J := restrict (D := D) H (df H hd)
  have B := bound L q tr cover
  exact ⟨closed z J B,replacement z J B⟩
end KInner
end

section
namespace KInner
open C14Cert KQuot
variable {A W : Type} {m : A → A → Prop} {w : W → W → Prop}
  {G : ∀ n : ℕ, ((Fin n → A) → Prop) → Prop} {π : A → W} {D : W → Prop}
lemma unaryCode (z : Z (Subtype D) (rel w D))
    (P : (Fin 1 → Subtype D) → Prop) :
    Inner w G π D 1 P ↔
      G 1 (fun e => ∃ h : D (π (e 0)), P ![⟨π (e 0),h⟩]) ∧
      ∀ X : Subtype D, ∃ U : Subtype D, ∀ x : Subtype D, w x.val X.val → (w x.val U.val ↔ P ![x]) := by
  unfold Inner Classes Restr Pull
  rw [unary z]
  apply and_congr _ Iff.rfl
  apply iff_of_eq; apply congrArg (G 1); funext e; apply propext
  constructor
  · rintro ⟨h,k⟩; refine ⟨h 0,?_⟩
    convert k using 1; funext i; fin_cases i; rfl
  · rintro ⟨h,k⟩; refine ⟨by intro i; fin_cases i; exact h,?_⟩
    convert k using 1; funext i; fin_cases i; rfl

end KInner
end

section
namespace KAmbient
open C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory KQuot
open scoped Classical
variable {V : Type} {m : V → V → Prop} {A : V}
lemma de [Nonempty V] {n} {a b c : (Fin n → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) :
    Df m (fun e => edge m (a e) (b e) (c e)) := by
  have u : Un 3 (fun _ r e => edge r (e 0) (e 1) (e 2)) := by
    refine ⟨“E x y. !qForm x y E”,?_⟩
    intro W r e; rw [ev_subst]; refine Iff.trans ?_ (qEval r (e 1) (e 2) (e 0)); apply ev_congr _ _ _ rfl; funext i; fin_cases i <;> exact tv_bvar _ _ _
  exact u.df3 (p := fun _ r => edge r) ha hb hc
lemma relation (z : Z V m) (C : V) {P : V → V → Prop}
    (h : Df m (fun e : Fin 2 → V => P (e 0) (e 1))) :
    ∃ U, (∀ p, m p U → productRel m C C p) ∧
      ∀ x y, m x C → m y C → (edge m U x y ↔ P x y) := by
  have := z.ne
  obtain ⟨T,hT⟩ := z.prod C C
  let Q := fun p => ∃ x y, isP m p x y ∧ P x y
  have d : Df m (fun e : Fin 1 → V => Q (e 0)) :=
    KInner.elementary.ex 1 _ (KInner.elementary.ex 2 _ (Df.and (Df.pair (Tm.v 2) (Tm.v 1) (Tm.v 0))
      (Df.sub2 (R := P) h (Tm.v 1) (Tm.v 0))))
  obtain ⟨U,hU⟩ := z.sep (p := Q) d T
  refine ⟨U,?_,fun x y hx hy => ⟨?_,?_⟩⟩
  · intro p hp
    obtain ⟨x,y,hx,hy,k⟩ := (hT p).1 ((hU p).1 hp).1
    exact ⟨x,hx,y,hy,z.kp.mpr k⟩
  · rintro ⟨p,hp,k⟩
    obtain ⟨u,v,l,t⟩ := ((hU p).1 hp).2
    obtain ⟨rfl,rfl⟩ := z.pinj l (z.kp.mp k)
    exact t
  · intro k
    obtain ⟨p,hp⟩ := z.pex x y
    exact ⟨p,(hU p).2 ⟨(hT p).2 ⟨x,y,hx,hy,hp⟩,x,y,hp,k⟩,z.kp.mpr hp⟩

variable {W : Type} {π : Dom m A → W} {D : W → Prop}
def Fiber (m : V → V → Prop) (A : V) (π : Dom m A → W) (t : W) (X : V) :=
  (∀ x, m x X → m x A) ∧ ∀ x : Dom m A, m x.val X ↔ π x = t

lemma fibers (z : Z V m) (onto : Function.Surjective π) (I Q : V)
    (hi : ∀ x : Dom m A, D (π x) ↔ m x.val I)
    (hq : ∀ x y : Dom m A, π x = π y ↔ edge m Q x.val y.val) :
    ∃ C, ∃ j : Subtype D ≃ Dom m C, ∀ t, Fiber m A π t.val (j t).val := by
  have := z.ne
  let P := fun X => ∃ a, m a A ∧ m a I ∧ ∀ x, m x X ↔ m x A ∧ edge m Q x a
  have dp : Df m (fun e : Fin 1 → V => P (e 0)) := by
    unfold P
    repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _       | with_reducible refine Df.mem ?_ ?_ | with_reducible refine de ?_ ?_ ?_       | with_reducible refine Df.ex ?_ | with_reducible refine Df.all ?_       | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.iff ?_ ?_)
  obtain ⟨B,hB⟩ := z.pow A
  obtain ⟨C,hC⟩ := z.sep' (p := P) dp B (by
    rintro X ⟨a,_,_,k⟩; exact (hB X).2 fun x hx => ((k x).1 hx).1)
  have ex (t : Subtype D) : ∃ X : Dom m C, Fiber m A π t.val X.val := by
    obtain ⟨a,ha⟩ := onto t.val
    obtain ⟨X,hX⟩ := z.sep (p := fun x => edge m Q x a.val)
      (de (Tm.c Q) (Tm.v 0) (Tm.c a.val)) A
    have k := (hi a).1 (ha.symm ▸ t.property)
    exact ⟨⟨X,(hC X).2 ⟨a.val,a.property,k,hX⟩⟩,fun x h => ((hX x).1 h).1,
      fun x => (hX _).trans ((and_iff_right x.property).trans ((hq x a).symm.trans (by rw [ha])))⟩
  choose j hj using ex
  have inj : Function.Injective j := by
    intro x y e
    obtain ⟨a,ha⟩ := onto x.val
    have k := ((hj x).2 a).2 ha
    rw [e] at k
    exact Subtype.ext (ha.symm.trans (((hj y).2 a).1 k))
  have sur : Function.Surjective j := by
    intro X
    obtain ⟨a,ha,hi',k⟩ := (hC _).1 X.property
    let t : Subtype D := ⟨π ⟨a,ha⟩,(hi ⟨a,ha⟩).2 hi'⟩
    refine ⟨t,Subtype.ext (z.ext fun x => ?_)⟩
    rw [k]
    exact ⟨fun h => let hx := (hj t).1 x h; ⟨hx,(hq ⟨x,hx⟩ ⟨a,ha⟩).1 (((hj t).2 ⟨x,hx⟩).1 h)⟩,
      fun ⟨hx,l⟩ => ((hj t).2 ⟨x,hx⟩).2 ((hq _ _).2 l)⟩
  exact ⟨C,Equiv.ofBijective j ⟨inj,sur⟩,hj⟩
end KAmbient
end

section
namespace KAmbient
open C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory KQuot
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop} {G : ∀ n : ℕ, ((Fin n → X) → Prop) → Prop}
variable (j : X ≃ Y) (hj : ∀ x y, s (j x) (j y) ↔ r x y)

lemma elem (hj : ∀ x y, s (j x) (j y) ↔ r x y) (H : Elementary r G) : Elementary s (KInner.Pull G j) := by
  refine ⟨fun n a b => ⟨H.cong (H.atom n a b).1 (fun _ => j.injective.eq_iff.symm),
    H.cong (H.atom n a b).2 (fun _ => (hj _ _).symm)⟩,fun n _ _ h k => H.nand n _ _ h k,?_,?_⟩
  · intro n P h
    unfold KInner.Pull at *
    refine H.cong (H.ex n _ h) ?_
    intro e
    have eq (x : X) : (fun i => j ((x :> e) i)) = (j x :> fun i => j (e i)) := by
      funext i; cases i using Fin.cases <;> rfl
    constructor
    · rintro ⟨x,hx⟩; exact ⟨j x,by rwa [← eq]⟩
    · rintro ⟨y,hy⟩; obtain ⟨x,rfl⟩ := j.surjective y; exact ⟨x,by rwa [eq]⟩
  · intro n k P h t
    unfold KInner.Pull at *
    refine H.cong (H.sub n k _ h (fun i => Sum.map id j.symm (t i))) ?_
    intro e; apply iff_of_eq; apply congrArg P; funext i; dsimp only
    cases t i with
    | inl a => rfl
    | inr y => exact j.apply_symm_apply y

lemma rep (hj : ∀ x y, s (j x) (j y) ↔ r x y) (h : pwReplacement r G) : pwReplacement s (KInner.Pull G j) := by
  intro P hp hu a
  obtain ⟨x,rfl⟩ := j.surjective a
  let Q := fun e : Fin 2 → X => P (fun i => j (e i))
  have eq (a b) : Q ![a,b] ↔ P ![j a,j b] := by
    apply iff_of_eq; apply congrArg P; funext i; fin_cases i <;> rfl
  have u (a) : ∃! b, Q ![a,b] := by
    obtain ⟨y,hy,uniq⟩ := hu (j a)
    obtain ⟨b,rfl⟩ := j.surjective y
    exact ⟨b,(eq _ _).2 hy,fun c hc => j.injective (uniq _ ((eq _ _).1 hc))⟩
  obtain ⟨b,hb⟩ := h Q hp u x
  refine ⟨j b,fun y => ?_⟩
  obtain ⟨t,rfl⟩ := j.surjective y
  rw [hj,hb]
  constructor
  · rintro ⟨a,k,l⟩; exact ⟨j a,(hj _ _).2 k,(eq _ _).1 l⟩
  · rintro ⟨a,k,l⟩; obtain ⟨v,rfl⟩ := j.surjective a; exact ⟨v,(hj _ _).1 k,(eq _ _).2 l⟩

lemma eval (hj : ∀ x y, s (j x) (j y) ↔ r x y) {n} (φ : SetTheorySemisentence n) (e : Fin n → X) :
    Eval s (fun i => j (e i)) φ ↔ Eval r e φ := by
  have tv : ∀ {k} (t : Semiterm ℒₛₑₜ Empty k) (v : Fin k → X),
      exTv.choose (fun i => j (v i)) Empty.elim t = j (exTv.choose v Empty.elim t) := by
    intro k t v
    cases t with
    | bvar i => rw [tv_bvar,tv_bvar]
    | fvar x => exact x.elim
    | func g _ => exact g.elim
  have eq {k} (x : X) (v : Fin k → X) :
      (fun i => j ((x :> v) i)) = (j x :> fun i => j (v i)) := by
    funext i; cases i using Fin.cases <;> rfl
  unfold Eval
  induction φ with
  | verum => rw [ev_verum_raw,ev_verum_raw]
  | falsum => rw [ev_falsum_raw,ev_falsum_raw]
  | rel a v =>
    cases a
    · rw [ev_rel_eq,ev_rel_eq,tv,tv,j.injective.eq_iff]
    · rw [ev_rel_mem,ev_rel_mem,tv,tv,hj]
  | nrel a v =>
    cases a
    · rw [ev_nrel_eq,ev_nrel_eq,tv,tv,ne_eq,ne_eq,j.injective.eq_iff]
    · rw [ev_nrel_mem,ev_nrel_mem,tv,tv,hj]
  | and _ _ ha hb => rw [ev_and_raw,ev_and_raw]; exact and_congr (ha e) (hb e)
  | or _ _ ha hb => rw [ev_or_raw,ev_or_raw]; exact or_congr (ha e) (hb e)
  | all _ h =>
    rw [ev_all_raw,ev_all_raw,j.surjective.forall]
    exact forall_congr' fun x => by rw [← eq]; exact h _
  | exs _ h =>
    rw [ev_exs_raw,ev_exs_raw,j.surjective.exists]
    exact exists_congr fun x => by rw [← eq]; exact h _
end KAmbient
end

section
namespace KAmbient
open C14Cert KQuot
variable {V : Type} {m : V → V → Prop} {A C E : V}

def test1 (m : V → V → Prop) (A B C E U : V) :=
  (∃ b, m b B ∧ ∀ x, m x A → (m x b ↔ ∃ X, m X C ∧ m x X ∧ m X U)) ∧
  ∀ X, m X C → ∃ Y, m Y C ∧ ∀ x, m x C → edge m E x X → (edge m E x Y ↔ m x U)

def kp (m : V → V → Prop) (C E p a b : V) :=
  ∃ s, m s C ∧ ∃ d, m d C ∧
    (∀ u, m u C → (edge m E u s ↔ u = a)) ∧
    (∀ u, m u C → (edge m E u d ↔ u = a ∨ u = b)) ∧
    ∀ u, m u C → (edge m E u p ↔ u = s ∨ u = d)

def test2 (m : V → V → Prop) (A B C E U : V) :=
  (∃ b, m b B ∧ ∀ x, m x A → ∀ y, m y A →
    (edge m b x y ↔ ∃ X, m X C ∧ ∃ Y, m Y C ∧ m x X ∧ m y Y ∧ edge m U X Y)) ∧
  ∀ X, m X C → ∃ Y, m Y C ∧ ∀ x, m x C → ∀ y, m y C → edge m E x X → edge m E y X →
    ((∃ p, m p C ∧ kp m C E p x y ∧ edge m E p Y) ↔ edge m U x y)

lemma dt1 [Nonempty V] (A B C E : V) : Df m (fun e : Fin 1 → V => test1 m A B C E (e 0)) := by
  unfold test1
  repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _       | with_reducible refine Df.mem ?_ ?_ | with_reducible refine de ?_ ?_ ?_       | with_reducible refine Df.ex ?_ | with_reducible refine Df.all ?_       | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.eq ?_ ?_)
lemma dt2 [Nonempty V] (A B C E : V) : Df m (fun e : Fin 1 → V => test2 m A B C E (e 0)) := by
  unfold test2 kp
  repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _       | with_reducible refine Df.mem ?_ ?_ | with_reducible refine de ?_ ?_ ?_       | with_reducible refine Df.ex ?_ | with_reducible refine Df.all ?_       | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.eq ?_ ?_)

variable {X : Type} {r : X → X → Prop} (j : X ≃ Dom m C)
lemma allC (P : V → Prop) : (∀ x, m x C → P x) ↔ ∀ x, P (j x).val := by
  constructor
  · exact fun h x => h _ (j x).property
  · intro h x hx; obtain ⟨a,ha⟩ := j.surjective ⟨x,hx⟩; simpa only [ha] using h a
lemma exC (P : V → Prop) : (∃ x, m x C ∧ P x) ↔ ∃ x, P (j x).val := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨a,ha⟩ := j.surjective ⟨x,hx⟩
    exact ⟨a,by rw [ha];exact h⟩
  · rintro ⟨a,h⟩; exact ⟨_,(j a).property,h⟩
lemma eqC (a b : X) : (j a).val = (j b).val ↔ a = b :=
  ⟨fun h => j.injective (Subtype.ext h),fun h => by rw [h]⟩
lemma kpC (hj : ∀ a b, edge m E (j a).val (j b).val ↔ r a b) (p x y : X) :
    kp m C E (j p).val (j x).val (j y).val ↔ isP r p x y := by
  simp only [kp,exC j,allC j,hj,eqC j,isP]

variable {W : Type} {D : W → Prop} {π : Dom m A → W} {i : Subtype D ≃ Dom m C}
variable (hi : ∀ t, Fiber m A π t.val (i t).val)

lemma sat1 (hi : ∀ t, Fiber m A π t.val (i t).val) (b : V) {P : Subtype D → Prop} (h : ∀ x : Dom m A, (∃ d, P ⟨π x,d⟩) ↔ m x.val b)
    (t : Subtype D) (onto : Function.Surjective π) :
    (∃ x, m x (i t).val ∧ m x b) ↔ P t := by
  constructor
  · rintro ⟨x,hx,k⟩
    let u : Dom m A := ⟨x,(hi t).1 _ hx⟩
    obtain ⟨d,p⟩ := (h u).2 k
    exact (show (⟨π u,d⟩ : Subtype D) = t from Subtype.ext (((hi t).2 u).1 hx)) ▸ p
  · intro p
    obtain ⟨x,hx⟩ := onto t.val
    refine ⟨x.val,((hi t).2 x).2 hx,(h x).1 ?_⟩
    exact ⟨hx.symm ▸ t.property,by simpa only [hx] using p⟩

lemma guard1 (hi : ∀ t, Fiber m A π t.val (i t).val) (P : Subtype D → Prop) (x : Dom m A) :
    (∃ t, m x.val (i t).val ∧ P t) ↔ ∃ d, P ⟨π x,d⟩ := by
  simp only [(hi _).2]
  constructor
  · rintro ⟨t,h,p⟩
    exact ⟨h.symm ▸ t.property,by simpa only [h] using p⟩
  · rintro ⟨d,p⟩; exact ⟨⟨_,d⟩,rfl,p⟩
end KAmbient
end

section
namespace KAmbient
open C14Cert KQuot KInner
variable {V W : Type} {m : V → V → Prop} {w : W → W → Prop} {A C E B : V}
  {D : W → Prop} {π : Dom m A → W} {j : Subtype D ≃ Dom m C}
  {G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop}
  (hi : ∀ t, Fiber m A π t.val (j t).val)
  (hj : ∀ x y, edge m E (j x).val (j y).val ↔ rel w D x y)
  (z : Z (Subtype D) (rel w D))

lemma guard2 (hi : ∀ t, Fiber m A π t.val (j t).val) (P : Subtype D → Subtype D → Prop) (x y : Dom m A) :
    (∃ u v, m x.val (j u).val ∧ m y.val (j v).val ∧ P u v) ↔
    ∃ d k, P ⟨π x,d⟩ ⟨π y,k⟩ := by
  simp only [(hi _).2]
  constructor
  · rintro ⟨u,v,h,k,p⟩
    exact ⟨h.symm ▸ u.property,k.symm ▸ v.property,by simpa only [h,k] using p⟩
  · rintro ⟨d,k,p⟩; exact ⟨⟨_,d⟩,⟨_,k⟩,rfl,rfl,p⟩

lemma sat2 (hi : ∀ t, Fiber m A π t.val (j t).val) (b : V) {P : Subtype D → Subtype D → Prop}
    (h : ∀ x y : Dom m A, (∃ d k, P ⟨π x,d⟩ ⟨π y,k⟩) ↔ edge m b x.val y.val)
    (t u : Subtype D) (onto : Function.Surjective π) :
    (∃ x y, m x (j t).val ∧ m y (j u).val ∧ edge m b x y) ↔ P t u := by
  constructor
  · rintro ⟨x,y,hx,hy,k⟩
    let a : Dom m A := ⟨x,(hi t).1 _ hx⟩
    let c : Dom m A := ⟨y,(hi u).1 _ hy⟩
    obtain ⟨d,e,p⟩ := (h a c).2 k
    have eq1 : (⟨π a,d⟩ : Subtype D) = t := Subtype.ext (((hi t).2 a).1 hx)
    have eq2 : (⟨π c,e⟩ : Subtype D) = u := Subtype.ext (((hi u).2 c).1 hy)
    rwa [eq1,eq2] at p
  · intro p
    obtain ⟨x,hx⟩ := onto t.val
    obtain ⟨y,hy⟩ := onto u.val
    refine ⟨x.val,y.val,((hi t).2 x).2 hx,((hi u).2 y).2 hy,(h x y).1 ?_⟩
    exact ⟨hx.symm ▸ t.property,hy.symm ▸ u.property,by simpa only [hx,hy] using p⟩

lemma char1 (hi : ∀ t, Fiber m A π t.val (j t).val) (hj : ∀ x y, edge m E (j x).val (j y).val ↔ rel w D x y) (z : Z (Subtype D) (rel w D)) (hb : pwUnary m A B G) (U : V) (P : (Fin 1 → Subtype D) → Prop)
    (hp : ∀ t, P ![t] ↔ m (j t).val U) :
    test1 m A B C E U ↔ Inner w G π D 1 P := by
  rw [unaryCode z,hb]
  simp only [test1,allC j,exC j,hj,← hp,allC (Equiv.refl (Dom m A)),Equiv.refl_apply]
  refine and_congr (exists_congr fun b => and_congr Iff.rfl (forall_congr' fun x => ?_)) Iff.rfl
  exact (iff_congr Iff.rfl (guard1 hi (fun t => P ![t]) x)).trans iff_comm

lemma char2 (hi : ∀ t, Fiber m A π t.val (j t).val) (hj : ∀ x y, edge m E (j x).val (j y).val ↔ rel w D x y) (z : Z (Subtype D) (rel w D)) (hb : pwBinary m A B G) (U : V) (P : (Fin 2 → Subtype D) → Prop)
    (hp : ∀ t u, P ![t,u] ↔ edge m U (j t).val (j u).val) :
    test2 m A B C E U ↔ Inner w G π D 2 P := by
  unfold KInner.Inner Classes Restr Pull
  rw [binary z]
  have hg : G 2 (fun e => guard D P (fun i => π (e i))) ↔
      G 2 (fun e => ∃ d k, P ![⟨π (e 0),d⟩,⟨π (e 1),k⟩]) := by
    apply iff_of_eq; apply congrArg (G 2); funext e; apply propext
    constructor
    · rintro ⟨h,k⟩; refine ⟨h 0,h 1,?_⟩
      convert k using 1; funext i; fin_cases i <;> rfl
    · rintro ⟨h,k,t⟩; refine ⟨by intro i; fin_cases i; exact h; exact k,?_⟩
      convert t using 1; funext i; fin_cases i <;> rfl
  rw [hg,hb]
  simp only [test2,allC j,exC j,kpC j hj,hj,← hp,allC (Equiv.refl (Dom m A)),Equiv.refl_apply]
  refine and_congr (exists_congr fun b => and_congr Iff.rfl (forall_congr' fun x =>
    forall_congr' fun y => ?_)) Iff.rfl
  exact (iff_congr Iff.rfl (guard2 hi (fun t u => P ![t,u]) x y)).trans iff_comm
end KAmbient
end

section
namespace KAmbient
open C14Cert KQuot KInner
variable {V W : Type} {m : V → V → Prop} {w : W → W → Prop} {A C E B : V}
  {D : W → Prop} {π : Dom m A → W} {j : Subtype D ≃ Dom m C}
  {G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop}
  (v : Z V m) (onto : Function.Surjective π)
  (hi : ∀ t, Fiber m A π t.val (j t).val)
  (hj : ∀ x y, edge m E (j x).val (j y).val ↔ rel w D x y)
  (z : Z (Subtype D) (rel w D))

lemma push2 (v : Z V m) (C b : V) :
    ∃ U, (∀ p, m p U → productRel m C C p) ∧ ∀ X Y, m X C → m Y C →
      (edge m U X Y ↔ ∃ x y, m x X ∧ m y Y ∧ edge m b x y) := by
  have := v.ne
  apply relation v C (P := fun X Y => ∃ x y, m x X ∧ m y Y ∧ edge m b x y)
  repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine de ?_ ?_ ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.and ?_ ?_)

lemma family1 (v : Z V m) (onto : Function.Surjective π) (hi : ∀ t, Fiber m A π t.val (j t).val) (hj : ∀ x y, edge m E (j x).val (j y).val ↔ rel w D x y) (z : Z (Subtype D) (rel w D)) (hb : pwUnary m A B G) :
    ∃ U, pwUnary m C U (Pull (KInner.Inner w G π D) j) := by
  have := v.ne
  obtain ⟨T,hT⟩ := v.pow C
  obtain ⟨U,hU⟩ := v.sep (p := test1 m A B C E) (dt1 A B C E) T
  refine ⟨U,fun P => ?_⟩
  let Q := fun e : Fin 1 → Subtype D => P (fun i => j (e i))
  have eq (x) : Q ![x] ↔ P ![j x] := by
    apply iff_of_eq; apply congrArg P; funext i; fin_cases i; rfl
  change KInner.Inner w G π D 1 Q ↔ _
  constructor
  · intro h
    obtain ⟨b,_,k⟩ := (hb _).1 (((unaryCode z Q).1 h).1)
    obtain ⟨S,hS⟩ := v.sep (p := fun X => ∃ x, m x X ∧ m x b)
      (KInner.elementary.ex 1 _ (Df.and (Df.mem (Tm.v 0) (Tm.v 1)) (Df.mem (Tm.v 0) (Tm.c b)))) C
    have t (a) : Q ![a] ↔ m (j a).val S :=
      (sat1 hi b (P := fun a => Q ![a]) k a onto).symm.trans
        (((and_iff_right (j a).property).symm).trans (hS _).symm)
    refine ⟨S,(hU S).2 ⟨(hT S).2 (fun x hx => ((hS x).1 hx).1),(char1 hi hj z hb S Q t).2 h⟩,?_⟩
    intro x; obtain ⟨a,rfl⟩ := j.surjective x
    exact (eq a).symm.trans (t a)
  · rintro ⟨S,hS,t⟩
    exact (char1 hi hj z hb S Q (fun a => (eq a).trans (t _))).1 ((hU S).1 hS).2

lemma family2 (v : Z V m) (onto : Function.Surjective π) (hi : ∀ t, Fiber m A π t.val (j t).val) (hj : ∀ x y, edge m E (j x).val (j y).val ↔ rel w D x y) (z : Z (Subtype D) (rel w D)) (hb : pwBinary m A B G) :
    ∃ U, pwBinary m C U (Pull (KInner.Inner w G π D) j) := by
  have := v.ne
  obtain ⟨R,hR⟩ := v.prod C C
  obtain ⟨T,hT⟩ := v.pow R
  obtain ⟨U,hU⟩ := v.sep (p := test2 m A B C E) (dt2 A B C E) T
  refine ⟨U,fun P => ?_⟩
  let Q := fun e : Fin 2 → Subtype D => P (fun i => j (e i))
  have eq (x y) : Q ![x,y] ↔ P ![j x,j y] := by
    apply iff_of_eq; apply congrArg P; funext i; fin_cases i <;> rfl
  change KInner.Inner w G π D 2 Q ↔ _
  constructor
  · intro h
    obtain ⟨b,_,k⟩ := (hb _).1 h.1
    have k' (x y : Dom m A) : (∃ d e, Q ![⟨π x,d⟩,⟨π y,e⟩]) ↔ edge m b x.val y.val := by
      refine Iff.trans ?_ (k x y)
      constructor
      · rintro ⟨d,e,t⟩
        refine ⟨by intro i; fin_cases i; exact d; exact e,?_⟩
        convert t using 1; funext i; fin_cases i <;> rfl
      · rintro ⟨a,t⟩; refine ⟨a 0,a 1,?_⟩
        convert t using 1; funext i; fin_cases i <;> rfl
    obtain ⟨S,hS,l⟩ := push2 v C b
    have t (a c) : Q ![a,c] ↔ edge m S (j a).val (j c).val :=
      (sat2 hi b (P := fun a c => Q ![a,c]) k' a c onto).symm.trans
        (l _ _ (j a).property (j c).property).symm
    have sub : m S T := by
      apply (hT S).2
      intro p hp
      obtain ⟨x,hx,y,hy,kp⟩ := hS p hp
      exact (hR p).2 ⟨x,y,hx,hy,v.kp.mp kp⟩
    refine ⟨S,(hU S).2 ⟨sub,(char2 hi hj z hb S Q t).2 h⟩,?_⟩
    intro x y; obtain ⟨a,rfl⟩ := j.surjective x; obtain ⟨c,rfl⟩ := j.surjective y
    exact (eq a c).symm.trans (t a c)
  · rintro ⟨S,hS,t⟩
    exact (char2 hi hj z hb S Q (fun a c => (eq a c).trans (t _ _))).1 ((hU S).1 hS).2
end KAmbient
end

section
namespace KAmbient
open C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory KQuot KInner
open OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1
variable {V W : Type} {m : V → V → Prop} {w : W → W → Prop} {A C : V}
  {D : W → Prop} {π : Dom m A → W} {j : Subtype D ≃ Dom m C}

lemma dfL (z : Z W w) (φ : SetTheorySemisentence 1) :
    Df w (fun e : Fin 1 → W => Eval w ![e 0] φ) := by
  have := z.ne
  have h : Un 1 (fun _ r e => Eval r ![e 0] φ) := by
    refine ⟨φ,fun X r e => ?_⟩
    have he : ![e 0] = e := by funext i; fin_cases i; rfl
    exact iff_of_eq (congrArg (fun v => Eval r v φ) he.symm)
  exact h.df1 (p := fun _ r x => Eval r ![x] φ) (Tm.v 0)

lemma member (v : Z V m) (onto : Function.Surjective π)
    (hi : ∀ t, Fiber m A π t.val (j t).val)
    (b : V) (hb : ∀ x y : Dom m A, w (π x) (π y) ↔ edge m b x.val y.val) :
    ∃ E, (∀ p, m p E → productRel m C C p) ∧
      ∀ x y, edge m E (j x).val (j y).val ↔ rel w D x y := by
  obtain ⟨E,hE,k⟩ := push2 v C b
  refine ⟨E,hE,fun x y => (k _ _ (j x).property (j y).property).trans ⟨?_,?_⟩⟩
  · rintro ⟨a,c,ha,hc,h⟩
    let u : Dom m A := ⟨a,(hi x).1 _ ha⟩
    let t : Dom m A := ⟨c,(hi y).1 _ hc⟩
    have hw := (hb u t).2 h
    rwa [((hi x).2 u).1 ha,((hi y).2 t).1 hc] at hw
  · intro h
    obtain ⟨a,ha⟩ := onto x.val
    obtain ⟨c,hc⟩ := onto y.val
    exact ⟨a.val,c.val,((hi x).2 a).2 ha,((hi y).2 c).2 hc,(hb a c).1 (by rw [ha,hc];exact h)⟩

theorem assemble (innerL : ∀ (W : Type) (w : W → W → Prop), (∀ ψ ∈ 𝗭𝗙, C14Cert.exEv.choose w ![] Empty.elim ψ) →
    ∃ φ : SetTheorySemisentence 1, let P := fun x => C14Cert.exEv.choose w ![x] Empty.elim φ;
      (∀ x y, P y → w x y → P x) ∧
      (∀ ψ ∈ 𝗭𝗙𝗖, C14Cert.exEv.choose (fun a b : {x // P x} => w a.val b.val) ![] Empty.elim ψ) ∧
      ∀ A, (∀ a, w a A → P a) → ∃ Y, P Y ∧ ∀ a, w a A → w a Y) (v : Z V m)
    (std : ∀ (A E : V), (∀ p, m p E → productRel m A A p) →
      (∀ φ ∈ 𝗭𝗙𝗖, exEv.choose (graph m A E) ![] Empty.elim φ) → Eval m ![A,E] stdF)
    (hw : exWorld.choose m) : exZWorld m := by
  obtain ⟨A,R,ne,ir,G,atg,ng,eg,sg,⟨B,hB⟩,⟨F,hF⟩,sk⟩ := (exWorld.choose_spec m).1 hw
  have L : KQuot.Laws (graph m A R) G := ⟨ne,ir,atg,ng,eg,sg,sk⟩
  have hb : pwUnary m A B G := hB
  have hf : pwBinary m A F G := hF
  obtain ⟨W,w,π,q⟩ := L.kk.quot
  have zw : Z W w := q.model L.kk
  have onto : Function.Surjective π := fun y => (q.surj y).imp fun _ => And.right
  obtain ⟨φ,tr,hz,cover⟩ := innerL W w (by
    intro ψ hψ; rw [show (![] : Fin 0 → W) = Fin.elim0 from Subsingleton.elim _ _]; exact zw ψ hψ)
  let D := fun x => Eval w ![x] φ
  have z : Z (Subtype D) (rel w D) := by
    intro ψ hψ
    rw [show (Fin.elim0 : Fin 0 → Subtype D) = ![] from Subsingleton.elim _ _]
    exact hz ψ (Or.inl hψ)
  have hd : Df w (fun e : Fin 1 → W => D (e 0)) := dfL zw φ
  have H := pull L q
  obtain ⟨I,_,hi⟩ := (hb _).1 (df H hd)
  obtain ⟨Q,_,hq⟩ := (hf _).1 (H.atom 2 0 1).1
  obtain ⟨b,_,hk⟩ := (hf _).1 (H.atom 2 0 1).2
  obtain ⟨C,j,fib⟩ := fibers (D := D) v onto I Q hi hq
  obtain ⟨E,hE,hj⟩ := member (w := w) v onto fib b hk
  have iso : ∀ x y, graph m C E (j x) (j y) ↔ rel w D x y := hj
  obtain ⟨el,repl⟩ := transfer L q hd tr cover z
  refine ⟨C,E,z.ne.map j,hE,std C E hE ?_,Pull (KInner.Inner w G π D) j,
    elem j iso el,family1 v onto fib hj z hb,family2 v onto fib hj z hf,rep j iso repl⟩
  intro ψ hψ
  have h := (eval j iso ψ ![]).2 (hz ψ hψ)
  rwa [show (fun i : Fin 0 => j ((![] : Fin 0 → Subtype D) i)) = ![] from Subsingleton.elim _ _] at h
end KAmbient
end

section
/- Transfer the seven fixed clauses of stdF from the induced graph.
Uses the C14Cert evaluation lemmas from Kit (@oneski), Base and Sem. -/
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}

lemma stdInfinity {D : Type} {R : D → D → Prop} (h : ZFM R) :
    ∃ I, (∃ x, R x I ∧ ∀ y, ¬ R y x) ∧
      ∀ x, R x I → ∀ y, (∀ z, R z y ↔ z = x ∨ R z x) → R y I := by
  have hi := h Axiom.infinity ZermeloFraenkel.axiom_of_infinity
  unfold Sat Axiom.infinity at hi
  simp only [ev_exs,ev_and,ev_all,ev_imp,ev_isEmpty,ev_mem_op,ev_ballMem,
    ev_isSucc,tv_bvar,Matrix.cons_val] at hi
  obtain ⟨I,he,hs⟩ := hi
  obtain ⟨x,hx⟩ := zf_empty h
  exact ⟨I,⟨x,he x hx,hx⟩,hs⟩

lemma stdChoice {D : Type} {R : D → D → Prop} (h : Sat R Axiom.choice) :
    ∀ F, (∀ x, R x F → ∃ y, R y x) →
      (∀ x y z, R x F → R y F → R z x → R z y → x = y) →
      ∃ c, ∀ x, R x F → ∃! y, R y c ∧ R y x := by
  unfold Sat Axiom.choice at h
  simp only [ev_all,ev_imp,ev_and,ev_ballMem,ev_isNonempty,ev_exs,ev_mem_op,
    ev_eq_op,ev_existsUnique,tv_bvar,Matrix.cons_val] at h
  intro F hn hd
  exact h F ⟨hn,fun x hx y hy ⟨z,hzx,hzy⟩ => hd x y z hx hy hzx hzy⟩

theorem stdOfZFC (z : ZFM m) (A E : V)
    (hE : ∀ p, m p E → productRel m A A p)
    (hz : ∀ φ ∈ 𝗭𝗙𝗖, exEv.choose (graph m A E) ![] Empty.elim φ) :
    Eval m ![A,E] stdF := by
  have hf : ZFM (graph m A E) := pwZF hz
  have bound : ∀ {x y}, edge m E x y → m x A ∧ m y A := by
    rintro x y ⟨p,hp,hxy⟩
    obtain ⟨a,ha,b,hb,hab⟩ := hE p hp
    obtain ⟨rfl,rfl⟩ := kpair_inj z hxy hab
    exact ⟨ha,hb⟩
  have ee : ∀ x y, Eval m ![x,y,E] edgeF ↔ edge m E x y := fun x y => e_sem z x y E
  unfold Eval at ee
  unfold Eval stdF
  simp only [ev_and,ev_ballMem,ev_bexsMem,ev_all,ev_exs,ev_imp,ev_iff,ev_or,
    ev_eq_op,ev_neg,ev_existsUnique,call3,tv_bvar,Matrix.cons_val,ee]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx y hy he
    exact congrArg Subtype.val ((zf_ext hf ⟨x,hx⟩ ⟨y,hy⟩).mpr fun t => he t.val)
  · intro x hx y hy
    obtain ⟨p,hp⟩ := zf_pair hf ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨p.val,p.property,fun t => ⟨fun ht => ?_,?_⟩⟩
    · exact ((hp ⟨t,(bound ht).1⟩).mp ht).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl|rfl)
      · exact (hp ⟨_,hx⟩).mpr (Or.inl rfl)
      · exact (hp ⟨_,hy⟩).mpr (Or.inr rfl)
  · intro x hx
    obtain ⟨y,hy⟩ := zf_union hf ⟨x,hx⟩
    refine ⟨y.val,y.property,fun t => ⟨fun ht => ?_,?_⟩⟩
    · obtain ⟨u,hu,htu⟩ := (hy ⟨t,(bound ht).1⟩).mp ht
      exact ⟨u.val,hu,htu⟩
    · rintro ⟨u,hu,htu⟩
      exact (hy ⟨t,(bound htu).1⟩).mpr ⟨⟨u,(bound hu).1⟩,hu,htu⟩
  · intro x hx
    obtain ⟨y,hy⟩ := zf_power hf ⟨x,hx⟩
    refine ⟨y.val,y.property,fun t ht => (hy ⟨t,ht⟩).trans ?_⟩
    exact ⟨fun f u hu => f ⟨u,(bound hu).1⟩ hu,fun f u => f u.val⟩
  · obtain ⟨I,⟨x,hx,he⟩,hs⟩ := stdInfinity hf
    refine ⟨I.val,I.property,⟨x.val,hx,fun u hu => he ⟨u,(bound hu).1⟩ hu⟩,?_⟩
    intro a ha b hb e
    exact hs ⟨a,(bound ha).1⟩ ha ⟨b,hb⟩ fun t =>
      (e t.val).trans (or_congr ⟨fun h => Subtype.ext h,congrArg Subtype.val⟩ Iff.rfl)
  · intro x t ht
    obtain ⟨y,hy,he⟩ := zf_found hf ⟨x,(bound ht).2⟩ ⟨⟨t,(bound ht).1⟩,ht⟩
    exact ⟨y.val,hy,fun u hu => he ⟨u,(bound hu).1⟩ hu⟩
  · intro F hF hn hd
    have hc : Sat (graph m A E) Axiom.choice := hz _ (Or.inr rfl)
    obtain ⟨c,hc'⟩ := stdChoice hc ⟨F,hF⟩ (fun x hx => by
      obtain ⟨y,hy⟩ := hn x.val hx
      exact ⟨⟨y,(bound hy).1⟩,hy⟩)
      (fun x y t hx hy htx hty => Subtype.ext (hd x.val y.val t.val hx hy htx hty))
    refine ⟨c.val,c.property,?_⟩
    intro x hx
    obtain ⟨y,hy,hu⟩ := hc' ⟨x,(bound hx).1⟩ hx
    exact ⟨y.val,hy,fun t ht => congrArg Subtype.val (hu ⟨t,(bound ht.1).1⟩ ht)⟩
end C14Cert
end

section
/- Unary classes, atoms, projection, and replacement along encoded pairs. -/
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop} {A E B U F L T : V}
    {G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop}

lemma pwAt (H : Elementary (graph m A E) G) (hm : pwMaps m A F G)
    {u : V} (hu : m u F) {n : ℕ} (i j : Fin n) :
    G n (fun e => edge m u (e i).val (e j).val) :=
  H.two (p := graph m A u) ((hm _).mp hu).2 i j

lemma pwMem (H : Elementary (graph m A E) G) (hb : pwUnary m A B G)
    {u : V} (hu : m u B) {n : ℕ} (i : Fin n) :
    G n (fun e => m (e i).val u) :=
  H.one (p := fun x => m x.val u) ((hb _).mpr ⟨u,hu,fun _ => Iff.rfl⟩) i

lemma pwNand (H : Elementary (graph m A E) G) (hb : pwUnary m A B G) :
    nandLaw m A B := by
  intro u hu t ht
  obtain ⟨d,hd,he⟩ := (hb _).mp (H.nand 1 _ _ (pwMem H hb hu 0) (pwMem H hb ht 0))
  exact ⟨d,hd,fun b h => (he ⟨b,h⟩).symm⟩

lemma pwProj (H : Elementary (graph m A E) G) (hb : pwUnary m A B G)
    (hm : pwMaps m A F G) (hl : m L F) : projLaw m A L B := by
  intro u hu
  obtain ⟨d,hd,he⟩ := (hb _).mp (H.ex 1 _ (H.conj (pwMem H hb hu 0) (pwAt H hm hl 0 1)))
  refine ⟨d,hd,fun b h => (he ⟨b,h⟩).symm.trans ?_⟩
  constructor
  · rintro ⟨c,hc,ht⟩; exact ⟨_,c.property,hc,ht⟩
  · rintro ⟨c,hc,hu',ht⟩; exact ⟨⟨c,hc⟩,hu',ht⟩

lemma pwAtoms (h : ZFM m) (H : Elementary (graph m A E) G) (hb : pwUnary m A B G)
    (hm : pwMaps m A F G) : atmLaw m A E F B := by
  intro u hu v hv
  have fu := ((hm u).mp hu).1
  have fv := ((hm v).mp hv).1
  constructor
  · obtain ⟨d,hd,he⟩ := (hb _).mp (H.ex 1 _ (H.conj (pwAt H hm hu 1 0) (pwAt H hm hv 1 0)))
    refine ⟨d,hd,fun b t => (he ⟨b,t⟩).symm.trans ?_⟩
    constructor
    · rintro ⟨x,hx,hy⟩; exact ⟨x.val,hx,hy⟩
    · rintro ⟨x,hx,hy⟩; exact ⟨⟨x,(fu.typed h hx).2⟩,hx,hy⟩
  · obtain ⟨d,hd,he⟩ := (hb _).mp (H.ex 1 _ (H.ex 2 _ (H.conj (pwAt H hm hu 2 1)
      (H.conj (pwAt H hm hv 2 0) (H.atom 3 1 0).2))))
    refine ⟨d,hd,fun b t => (he ⟨b,t⟩).symm.trans ?_⟩
    constructor
    · rintro ⟨x,y,hx,hy,hxy⟩; exact ⟨x.val,y.val,hx,hy,hxy⟩
    · rintro ⟨x,y,hx,hy,hxy⟩; exact ⟨⟨x,(fu.typed h hx).2⟩,⟨y,(fv.typed h hy).2⟩,hx,hy,hxy⟩

lemma pwImage (h : ZFM m) (H : Elementary (graph m A E) G) (hb : pwUnary m A B G)
    (hm : pwMaps m A F G) (hl : m L F) (ht : m T F)
    (hr : pwReplacement (graph m A E) G) : imgLaw m A E L T B := by
  intro u hu tot a ha
  let P := fun e : Fin 2 → Dom m A => binRel m A L T u (e 0).val (e 1).val
  have hp : G 2 P := by
    refine H.cong (H.ex 2 _ (H.conj (pwMem H hb hu 0)
      (H.conj (pwAt H hm hl 0 1) (pwAt H hm ht 0 2)))) ?_
    intro e
    constructor
    · rintro ⟨c,hc,h1,h2⟩; exact ⟨_,c.property,hc,h1,h2⟩
    · rintro ⟨c,hc,hc',h1,h2⟩; exact ⟨⟨c,hc⟩,hc',h1,h2⟩
  have t : ∀ x, ∃! y, P ![x,y] := by
    intro x
    obtain ⟨y,⟨hy,hy'⟩,uniq⟩ := tot _ x.property
    exact ⟨⟨y,hy⟩,hy',fun z hz => Subtype.ext (uniq _ ⟨z.property,hz⟩)⟩
  obtain ⟨b,he⟩ := hr P hp t ⟨a,ha⟩
  refine ⟨_,b.property,fun y hy => (he ⟨y,hy⟩).trans ?_⟩
  constructor
  · rintro ⟨x,hx,hxy⟩; exact ⟨x.val,hx,hxy⟩
  · rintro ⟨x,hx,c,hc,hu',hl',ht'⟩
    exact ⟨⟨x,(((hm L).mp hl).1.typed h hl').2⟩,hx,c,hc,hu',hl',ht'⟩
end C14Cert
end

section
/- From a class model with replacement to the finite coding laws. -/
namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop} {A E B U F L T : V}
    {G : ∀ n : ℕ, ((Fin n → Dom m A) → Prop) → Prop}

lemma pwConst (h : ZFM m) (H : Elementary (graph m A E) G) (hc : pwBinary m A U G)
    (hm : pwMaps m A F G) : constLaw m A F := by
  intro x hx
  let a : Dom m A := ⟨x,hx⟩
  obtain ⟨u,hu,he⟩ := pwRealize h hc hm (P := fun _ y => y = a)
    (H.param 1 a) (fun _ => ⟨a,rfl,fun _ hy => hy⟩)
  refine ⟨u,hu,fun b hb y => ?_⟩
  have t : edge m u b x := (he ⟨b,hb⟩ a).mpr rfl
  exact ⟨fun hy => (((hm u).mp hu).1.2 b hb).unique hy t,by rintro rfl; exact t⟩

lemma pwComp (h : ZFM m) (H : Elementary (graph m A E) G) (hc : pwBinary m A U G)
    (hm : pwMaps m A F G) (hl : m L F) : compLaw m A L F := by
  intro u hu
  have fl := ((hm L).mp hl).1
  have fu := ((hm u).mp hu).1
  let P := fun c y : Dom m A => ∃ b : Dom m A, graph m A L c b ∧ graph m A u b y
  have hp : G 2 (fun e => P (e 0) (e 1)) :=
    H.ex 2 _ (H.conj (pwAt H hm hl 1 0) (pwAt H hm hu 0 2))
  have tot : ∀ c, ∃! y, P c y := by
    intro c
    obtain ⟨b,hb,ub⟩ := fl.2 _ c.property
    have ba := (fl.typed h hb).2
    obtain ⟨y,hy,uy⟩ := fu.2 b ba
    refine ⟨⟨y,(fu.typed h hy).2⟩,⟨⟨b,ba⟩,hb,hy⟩,?_⟩
    rintro z ⟨d,hd,hz⟩
    exact Subtype.ext (uy _ (show edge m u b z.val from (ub d.val hd) ▸
      (show edge m u d.val z.val from hz)))
  obtain ⟨v,hv,he⟩ := pwRealize h hc hm hp tot
  refine ⟨v,hv,fun c hc' b hb hcb y => ?_⟩
  obtain ⟨z,hz,uz⟩ := fu.2 b hb
  have t : edge m v c z := (he ⟨c,hc'⟩ ⟨z,(fu.typed h hz).2⟩).mpr ⟨⟨b,hb⟩,hcb,hz⟩
  exact ⟨fun hy => ((((hm v).mp hv).1.2 c hc').unique hy t).symm ▸ hz,
    fun hy => (uz y hy).symm ▸ t⟩

lemma pwFinite (h : ZFM m) (hw : exZWorld m) :
    ∃ A E L T F B, finiteLaws m A E L T F B := by
  obtain ⟨A,E,⟨a⟩,he,hz,G,H,⟨B,hb⟩,⟨U,hc⟩,hr⟩ := hw
  obtain ⟨F,hm⟩ := pwMapSet h hc
  obtain ⟨l,t,gl,gt,ul,ut,onto⟩ := H.projections a (pwPairing h hz)
  obtain ⟨L,hl,el⟩ := pwRealize h hc hm (P := l) gl ul
  obtain ⟨T,ht,et⟩ := pwRealize h hc hm (P := t) gt ut
  refine ⟨A,E,L,T,F,B,he,hz,((hm L).mp hl).1,((hm T).mp ht).1,hl,ht,?_,
    pwConst h H hc hm,pwComp h H hc hm hl,pwAtoms h H hb hm,pwNand H hb,
    pwProj H hb hm hl,pwImage h H hb hm hl ht hr⟩
  intro b hb' x hx
  obtain ⟨c,h1,h2⟩ := onto ⟨b,hb'⟩ ⟨x,hx⟩
  exact ⟨_,c.property,(el c ⟨b,hb'⟩).mpr h1,(et c ⟨x,hx⟩).mpr h2⟩

theorem lawsOfZWorld (m : V → V → Prop)
    (h : ∀ φ ∈ 𝗭𝗙𝗖, exEv.choose m ![] Empty.elim φ) :
    exZWorld m → exLaws.choose m :=
  fun hw => (exLaws.choose_spec m).mpr (pwFinite (pwZF h) hw)
end C14Cert
end

open C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
theorem ClassTransfer.solve :
  (∀ (W : Type) (w : W → W → Prop), (∀ ψ ∈ 𝗭𝗙, C14Cert.exEv.choose w ![] Empty.elim ψ) →
    ∃ φ : SetTheorySemisentence 1, let P := fun x => C14Cert.exEv.choose w ![x] Empty.elim φ;
      (∀ x y, P y → w x y → P x) ∧
      (∀ ψ ∈ 𝗭𝗙𝗖, C14Cert.exEv.choose (fun a b : {x // P x} => w a.val b.val) ![] Empty.elim ψ) ∧
      ∀ A, (∀ a, w a A → P a) → ∃ Y, P Y ∧ ∀ a, w a A → w a Y) →
  OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1.H4 := by
  intro innerL V m h hw
  exact lawsOfZWorld m h (KAmbient.assemble innerL (pwZF h) (stdOfZFC (pwZF h)) hw)

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H2_R1.H4 := by
  exact ClassTransfer.solve C14Cert.innerL
