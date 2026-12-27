import OMAStatements.S_mo_182718
import Mathlib

namespace OMA.P_mo_182718

open OMA.S_mo_182718

/-! ### Section 1: Basic properties of `IsComputableOrdinal` and `omega1CK` -/

lemma typein_principalSeg_eq {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    [wo_r : IsWellOrder α r] [wo_s : IsWellOrder β s] (p : PrincipalSeg r s) (a : α) :
    (Ordinal.typein s).toRelEmbedding (p a) = (Ordinal.typein r).toRelEmbedding a := by
  induction a using wo_r.wf.induction with
  | h a ih =>
    apply le_antisymm
    · apply le_of_forall_lt
      intro o ho
      have hlt : o < Ordinal.type s := lt_trans ho (Ordinal.typein_lt_type s (p a))
      let b := Ordinal.enum s ⟨o, hlt⟩
      have hb : (Ordinal.typein s).toRelEmbedding b = o := Ordinal.typein_enum s hlt
      have hbs : s b (p a) := (Ordinal.typein_lt_typein s).1 (by rw [hb]; exact ho)
      have hbtop : s b p.top := _root_.trans hbs (p.lt_top a)
      obtain ⟨a', ha'⟩ := (p.mem_range_iff_rel' b).2 hbtop
      have hra' : r a' a := p.map_rel_iff.1 (by rw [ha']; exact hbs)
      have heq := ih a' hra'
      rw [← hb, ← ha', heq]
      exact (Ordinal.typein_lt_typein r).2 hra'
    · apply le_of_forall_lt
      intro o ho
      have hlt : o < Ordinal.type r := lt_trans ho (Ordinal.typein_lt_type r a)
      let a' := Ordinal.enum r ⟨o, hlt⟩
      have ha' : (Ordinal.typein r).toRelEmbedding a' = o := Ordinal.typein_enum r hlt
      have hra' : r a' a := (Ordinal.typein_lt_typein r).1 (by rw [ha']; exact ho)
      rw [← ha', ← ih a' hra']
      exact (Ordinal.typein_lt_typein s).2 (p.map_rel_iff.2 hra')

lemma type_eq_of_principalSeg {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    [IsWellOrder α r] [IsWellOrder β s] (p : PrincipalSeg r s) :
    Ordinal.type r = (Ordinal.typein s).toRelEmbedding p.top := by
  have h1 : ∀ o : Ordinal.{0}, o < Ordinal.type r ↔
      o < (Ordinal.typein s).toRelEmbedding p.top := by
    intro o
    constructor
    · intro ho
      let a := Ordinal.enum r ⟨o, ho⟩
      have ha : (Ordinal.typein r).toRelEmbedding a = o := Ordinal.typein_enum r ho
      rw [← ha, ← typein_principalSeg_eq p a]
      exact (Ordinal.typein_lt_typein s).2 (p.lt_top a)
    · intro ho
      have hlt : o < Ordinal.type s := lt_trans ho (Ordinal.typein_lt_type s p.top)
      let b := Ordinal.enum s ⟨o, hlt⟩
      have hb : (Ordinal.typein s).toRelEmbedding b = o := Ordinal.typein_enum s hlt
      have hbs : s b p.top := (Ordinal.typein_lt_typein s).1 (by rw [hb]; exact ho)
      obtain ⟨a, ha⟩ := (p.mem_range_iff_rel' b).2 hbs
      rw [← hb, ← ha, typein_principalSeg_eq p a]
      exact Ordinal.typein_lt_type r a
  exact le_antisymm
    (le_of_forall_lt fun o ho => (h1 o).1 ho)
    (le_of_forall_lt fun o ho => (h1 o).2 ho)

lemma isComputableOrdinal_downward {α β : Ordinal.{0}}
    (hβ : IsComputableOrdinal β) (hαβ : α < β) : IsComputableOrdinal α := by
  rcases hβ with ⟨D, lt, hD, hlt, wo, rfl⟩
  let _ : IsWellOrder {n : ℕ // D n = true} (fun a b => lt a.1 b.1 = true) := wo
  let r : {n : ℕ // D n = true} → {n : ℕ // D n = true} → Prop :=
    fun a b => lt a.1 b.1 = true
  let x : {n : ℕ // D n = true} := Ordinal.enum r ⟨α, hαβ⟩
  let D' : ℕ → Bool := fun n => D n && lt n x.1
  have hD' : Computable D' := by
    have h1 : Computable (fun n : ℕ => (D n, lt n x.1)) :=
      Computable.pair hD (hlt.comp Computable.id (Computable.const x.1))
    have h2 : Primrec (fun p : Bool × Bool => p.1 && p.2) :=
      Primrec.and.comp Primrec.fst Primrec.snd
    exact h2.to_comp.comp h1
  let r' : {n : ℕ // D' n = true} → {n : ℕ // D' n = true} → Prop :=
    fun a b => lt a.1 b.1 = true
  let emb : {n : ℕ // D' n = true} → {n : ℕ // D n = true} :=
    fun a => ⟨a.1, (Bool.and_eq_true _ _ ▸ a.2).1⟩
  have hemb_inj : Function.Injective emb := by
    intro a b h
    exact Subtype.ext (congrArg (fun z : {n : ℕ // D n = true} => z.1) h)
  have _ : Std.Irrefl r' := ⟨fun a => Std.Irrefl.irrefl (r := r) (emb a)⟩
  have _ : IsTrans _ r' :=
    ⟨fun a b c hab hbc => IsTrans.trans (r := r) (emb a) (emb b) (emb c) hab hbc⟩
  have _ : Std.Trichotomous r' :=
    ⟨fun a b h1 h2 => hemb_inj (Std.Trichotomous.trichotomous (r := r) (emb a) (emb b) h1 h2)⟩
  have _ : IsWellFounded _ r' := ⟨InvImage.wf emb wo.wf⟩
  have hwo' : IsWellOrder {n : ℕ // D' n = true} r' := ⟨⟩
  let _ : IsWellOrder {n : ℕ // D' n = true} r' := hwo'
  let p : PrincipalSeg r' r :=
    { toFun := emb
      inj' := hemb_inj
      map_rel_iff' := Iff.rfl
      top := x
      mem_range_iff_rel' := by
        intro b
        constructor
        · rintro ⟨a, rfl⟩
          exact (Bool.and_eq_true _ _ ▸ a.2).2
        · intro hb
          refine ⟨⟨b.1, (Bool.and_eq_true _ _).symm ▸ ⟨b.2, hb⟩⟩, Subtype.ext rfl⟩ }
  refine ⟨D', lt, hD', hlt, hwo', ?_⟩
  rw [type_eq_of_principalSeg p]
  exact Ordinal.typein_enum r hαβ

lemma isComputableOrdinal_le {α β : Ordinal.{0}}
    (hβ : IsComputableOrdinal β) (hαβ : α ≤ β) : IsComputableOrdinal α := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · exact hβ
  · exact isComputableOrdinal_downward hβ hlt

lemma exists_not_isComputableOrdinal : ∃ α : Ordinal.{0}, ¬ IsComputableOrdinal α := by
  classical
  let codeOrd : Nat.Partrec.Code × Nat.Partrec.Code → Ordinal.{0} := fun p =>
    if h : ∃ (D : ℕ → Bool) (lt : ℕ → ℕ → Bool),
        (∀ n, p.1.eval n = Part.some (Encodable.encode (D n))) ∧
        (∀ n, p.2.eval n = Part.some (Encodable.encode (lt (Nat.unpair n).1 (Nat.unpair n).2))) ∧
        Nonempty (IsWellOrder {n : ℕ // D n = true} (fun a b => lt a.1 b.1 = true)) then
      let D := Classical.choose h
      let lt := Classical.choose (Classical.choose_spec h)
      let wo := Classical.choice (Classical.choose_spec (Classical.choose_spec h)).2.2
      @Ordinal.type _ _ wo
    else 0
  let B : Ordinal.{0} := (⨆ p : Nat.Partrec.Code × Nat.Partrec.Code, codeOrd p) + 1
  refine ⟨B, fun hB => ?_⟩
  rcases hB with ⟨D, lt, hD, hlt, wo, htype⟩
  have hD_part : Nat.Partrec (fun n => Part.some (Encodable.encode (D n))) := by
    have h := hD
    rw [Computable] at h
    simpa [Partrec, Nat.Partrec'] using h
  have hlt_part : Nat.Partrec (fun n =>
      Part.some (Encodable.encode (lt (Nat.unpair n).1 (Nat.unpair n).2))) := by
    have h := hlt
    rw [Computable₂, Computable] at h
    simpa [Partrec, Nat.Partrec'] using h
  obtain ⟨c1, hc1⟩ := Nat.Partrec.Code.exists_code.1 hD_part
  obtain ⟨c2, hc2⟩ := Nat.Partrec.Code.exists_code.1 hlt_part
  have hex : ∃ (D' : ℕ → Bool) (lt' : ℕ → ℕ → Bool),
      (∀ n, c1.eval n = Part.some (Encodable.encode (D' n))) ∧
      (∀ n, c2.eval n = Part.some (Encodable.encode (lt' (Nat.unpair n).1 (Nat.unpair n).2))) ∧
      Nonempty (IsWellOrder {n : ℕ // D' n = true} (fun a b => lt' a.1 b.1 = true)) :=
    ⟨D, lt, fun n => congrFun hc1 n, fun n => congrFun hc2 n, ⟨wo⟩⟩
  have hval : codeOrd (c1, c2) = B := by
    dsimp [codeOrd]
    rw [dif_pos hex]
    set D' := Classical.choose hex
    set lt' := Classical.choose (Classical.choose_spec hex)
    have hspec := Classical.choose_spec (Classical.choose_spec hex)
    have hDeq : D' = D := by
      funext n
      have h1 := hspec.1 n
      have h2 : c1.eval n = Part.some (Encodable.encode (D n)) := congrFun hc1 n
      rw [h1] at h2
      exact Encodable.encode_injective (Part.some_inj.1 h2)
    have hlteq : lt' = lt := by
      funext a b
      have h1 := hspec.2.1 (Nat.pair a b)
      have h2 : c2.eval (Nat.pair a b) =
          Part.some (Encodable.encode (lt (Nat.unpair (Nat.pair a b)).1
            (Nat.unpair (Nat.pair a b)).2)) := congrFun hc2 (Nat.pair a b)
      rw [h1] at h2
      have h3 := Encodable.encode_injective (Part.some_inj.1 h2)
      simpa [Nat.unpair_pair] using h3
    subst hDeq; subst hlteq
    rw [← htype]
  have hle : codeOrd (c1, c2) ≤ ⨆ p : Nat.Partrec.Code × Nat.Partrec.Code, codeOrd p :=
    le_ciSup Ordinal.bddAbove_of_small (c1, c2)
  rw [hval] at hle
  exact not_lt_of_ge hle (Order.lt_succ _)

lemma not_isComputableOrdinal_omega1CK : ¬ IsComputableOrdinal omega1CK :=
  csInf_mem exists_not_isComputableOrdinal

lemma lt_omega1CK_iff (α : Ordinal.{0}) : α < omega1CK ↔ IsComputableOrdinal α := by
  constructor
  · intro h
    by_contra hnc
    exact not_lt_of_ge (csInf_le' hnc) h
  · intro hc
    by_contra hge
    have hle : omega1CK ≤ α := not_lt.1 hge
    exact not_isComputableOrdinal_omega1CK (isComputableOrdinal_le hc hle)

/-! ### Section 2: Syntactic reduction `stepSyn`, `runTrace`, and `rankPair` -/

inductive SynStep : Type
  | normal : SynStep
  | ok : Tree → SynStep
  | query : Tree → Tree → Tree → SynStep
  deriving DecidableEq

def stepSyn : Tree → SynStep
  | .S => .normal
  | .K => .normal
  | .I => .normal
  | .Ω => .normal
  | .app .I x => .ok x
  | .app (.app .K x) _ => .ok x
  | .app (.app (.app .S x) y) z => .ok (.app (.app x z) (.app y z))
  | .app (.app (.app .Ω x) y) z => .query x y z
  | .app f x =>
      match stepSyn f with
      | .ok f' => .ok (.app f' x)
      | .query q onT onF => .query q (.app onT x) (.app onF x)
      | .normal =>
          match stepSyn x with
          | .ok x' => .ok (.app f x')
          | .query q onT onF => .query q (.app f onT) (.app f onF)
          | .normal => .normal

def evalSyn (O : Tree → Option Bool) : SynStep → StepResult
  | .normal => .normal
  | .ok t' => .ok t'
  | .query q onT onF =>
      match O q with
      | some true => .ok onT
      | some false => .ok onF
      | none => .bad

lemma step_app_combine (O : Tree → Option Bool) (f x : Tree)
    (sf : SynStep) (sx : SynStep) :
    (match evalSyn O sf with
     | .ok f' => .ok (.app f' x)
     | .bad => .bad
     | .normal =>
         match evalSyn O sx with
         | .ok x' => .ok (.app f x')
         | .bad => .bad
         | .normal => .normal) =
    evalSyn O
      (match sf with
       | .ok f' => .ok (.app f' x)
       | .query q onT onF => .query q (.app onT x) (.app onF x)
       | .normal =>
           match sx with
           | .ok x' => .ok (.app f x')
           | .query q onT onF => .query q (.app f onT) (.app f onF)
           | .normal => .normal) := by
  cases sf with
  | ok f' => rfl
  | query q onT onF =>
    simp only [evalSyn]
    cases O q with
    | none => rfl
    | some b => cases b <;> rfl
  | normal =>
    cases sx with
    | ok x' => rfl
    | normal => rfl
    | query q onT onF =>
      simp only [evalSyn]
      cases O q with
      | none => rfl
      | some b => cases b <;> rfl

lemma step_eq_evalSyn (O : Tree → Option Bool) (t : Tree) :
    step O t = evalSyn O (stepSyn t) := by
  induction t with
  | S | K | I | Ω => rfl
  | app f x ihf ihx =>
    have hstep_comb := step_app_combine O f x (stepSyn f) (stepSyn x)
    rw [← ihf, ← ihx] at hstep_comb
    cases f with
    | I => rfl
    | S | K | Ω => exact hstep_comb
    | app f1 f2 =>
      cases f1 with
      | K => rfl
      | S | I | Ω => exact hstep_comb
      | app f11 f12 =>
        cases f11 with
        | S => rfl
        | Ω => rfl
        | K | I | app _ _ => exact hstep_comb

abbrev Elem := Bool × Tree

noncomputable def oracleOf (X : Set Elem) : Tree → Option Bool :=
  open Classical in
  fun x =>
    if (true, x) ∈ X then some true
    else if (false, x) ∈ X then some false
    else none

def PSet (α : Ordinal.{0}) : Set Tree := (rankPair α).1
def NSet (α : Ordinal.{0}) : Set Tree := (rankPair α).2
def PLt (α : Ordinal.{0}) : Set Tree := {x | ∃ β < α, x ∈ PSet β}
def NLt (α : Ordinal.{0}) : Set Tree := {x | ∃ β < α, x ∈ NSet β}

open Classical in
noncomputable def OLt (α : Ordinal.{0}) : Tree → Option Bool :=
  fun x => if x ∈ PLt α then some true else if x ∈ NLt α then some false else none

open Classical in
lemma rankPair_unfold (α : Ordinal.{0}) :
    rankPair α =
      ({t | ∃ n : ℕ, evalN (OLt α) n t = .halted .I},
       {t | (∀ n : ℕ, evalN (OLt α) n t ≠ .stuck) ∧
            ¬ ∃ n : ℕ, evalN (OLt α) n t = .halted .I}) := by
  conv_lhs => unfold rankPair
  rw [WellFounded.fix_eq]
  have hP : {x | ∃ (β : Ordinal.{0}) (h : β < α), x ∈ (rankPair β).1} = PLt α := by
    ext x
    constructor
    · rintro ⟨β, h, hx⟩; exact ⟨β, h, hx⟩
    · rintro ⟨β, h, hx⟩; exact ⟨β, h, hx⟩
  have hN : {x | ∃ (β : Ordinal.{0}) (h : β < α), x ∈ (rankPair β).2} = NLt α := by
    ext x
    constructor
    · rintro ⟨β, h, hx⟩; exact ⟨β, h, hx⟩
    · rintro ⟨β, h, hx⟩; exact ⟨β, h, hx⟩
  have hO :
      (fun x =>
        if x ∈ {x | ∃ (β : Ordinal.{0}) (h : β < α), x ∈ (rankPair β).1} then some true
        else if x ∈ {x | ∃ (β : Ordinal.{0}) (h : β < α), x ∈ (rankPair β).2} then some false
        else none) = OLt α := by
    funext x
    simp only [OLt, hP, hN]
  exact congrArg (fun O =>
    ({t | ∃ n : ℕ, evalN O n t = .halted .I},
     {t | (∀ n : ℕ, evalN O n t ≠ .stuck) ∧
          ¬ ∃ n : ℕ, evalN O n t = .halted .I})) hO

lemma PSet_def (α : Ordinal.{0}) :
    PSet α = {t | ∃ n : ℕ, evalN (OLt α) n t = .halted .I} := by
  dsimp [PSet]; rw [rankPair_unfold]

lemma NSet_def (α : Ordinal.{0}) :
    NSet α = {t | (∀ n : ℕ, evalN (OLt α) n t ≠ .stuck) ∧
      ¬ ∃ n : ℕ, evalN (OLt α) n t = .halted .I} := by
  dsimp [NSet]; rw [rankPair_unfold]

lemma disjoint_PSet_NSet (α : Ordinal.{0}) : Disjoint (PSet α) (NSet α) := by
  rw [Set.disjoint_left]
  intro t htP htN
  rw [PSet_def] at htP
  rw [NSet_def] at htN
  exact htN.2 htP

lemma advance_halted (O : Tree → Option Bool) (t : Tree) :
    advance O (.halted t) = .halted t := rfl

lemma advance_stuck (O : Tree → Option Bool) :
    advance O .stuck = .stuck := rfl

lemma iter_halted (O : Tree → Option Bool) (k : ℕ) (t : Tree) :
    (advance O)^[k] (.halted t) = .halted t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, advance_halted, ih]

lemma iter_stuck (O : Tree → Option Bool) (k : ℕ) :
    (advance O)^[k] .stuck = .stuck := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, advance_stuck, ih]

lemma evalN_add (O : Tree → Option Bool) (m k : ℕ) (t : Tree) :
    evalN O (m + k) t = (advance O)^[k] (evalN O m t) := by
  unfold evalN
  rw [add_comm, Function.iterate_add_apply]

lemma evalN_halted_not_stuck {O : Tree → Option Bool} {n : ℕ} {t v : Tree}
    (h : evalN O n t = .halted v) :
    (∀ m, evalN O m t ≠ .stuck) ∧ (∀ m w, evalN O m t = .halted w → w = v) := by
  constructor
  · intro m hm
    rcases le_total m n with hmn | hnm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [evalN_add, hm, iter_stuck] at h
      exact EvalState.noConfusion h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [evalN_add, h, iter_halted] at hm
      exact EvalState.noConfusion hm
  · intro m w hm
    rcases le_total m n with hmn | hnm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [evalN_add, hm, iter_halted] at h
      exact EvalState.halted.inj h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      rw [evalN_add, h, iter_halted] at hm
      exact (EvalState.halted.inj hm).symm

lemma evalN_mono_oracle {O₁ O₂ : Tree → Option Bool}
    (hO : ∀ x b, O₁ x = some b → O₂ x = some b) :
    ∀ n t, evalN O₁ n t ≠ .stuck → evalN O₂ n t = evalN O₁ n t := by
  intro n
  induction n with
  | zero => intro t _; rfl
  | succ n ih =>
    intro t hne
    have hstep : step O₁ t ≠ .bad := by
      intro hbad
      apply hne
      unfold evalN
      rw [Function.iterate_succ_apply]
      simp [advance, hbad, iter_stuck]
    have hstep_eq : step O₂ t = step O₁ t := by
      rw [step_eq_evalSyn O₁ t] at hstep
      rw [step_eq_evalSyn O₂ t, step_eq_evalSyn O₁ t]
      cases hs : stepSyn t with
      | normal => rfl
      | ok t' => rfl
      | query q onT onF =>
        rw [hs] at hstep
        simp only [evalSyn] at hstep ⊢
        cases hq : O₁ q with
        | none => simp [hq] at hstep
        | some b =>
          rw [hO q b hq]
    unfold evalN at hne ⊢
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [Function.iterate_succ_apply] at hne
    simp only [advance, hstep_eq]
    cases hs : step O₁ t with
    | bad => exact (hstep hs).elim
    | normal =>
      simp only [iter_halted]
    | ok t' =>
      simp only [advance, hs] at hne
      exact ih t' hne

lemma rankPair_mono_and_disjoint (α : Ordinal.{0}) :
    (∀ β < α, PSet β ⊆ PSet α ∧ NSet β ⊆ NSet α) ∧ Disjoint (PLt α) (NLt α) := by
  induction α using Ordinal.lt_wf.induction with
  | h α ih =>
  have hdisj : Disjoint (PLt α) (NLt α) := by
    rw [Set.disjoint_left]
    rintro x ⟨β₁, hβ₁, hx₁⟩ ⟨β₂, hβ₂, hx₂⟩
    rcases le_total β₁ β₂ with hle | hle
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Set.disjoint_left.1 (disjoint_PSet_NSet β₁) hx₁ hx₂
      · have hx1' : x ∈ PSet β₂ := ((ih β₂ hβ₂).1 β₁ hlt).1 hx₁
        exact Set.disjoint_left.1 (disjoint_PSet_NSet β₂) hx1' hx₂
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Set.disjoint_left.1 (disjoint_PSet_NSet β₂) hx₁ hx₂
      · have hx2' : x ∈ NSet β₁ := ((ih β₁ hβ₁).1 β₂ hlt).2 hx₂
        exact Set.disjoint_left.1 (disjoint_PSet_NSet β₁) hx₁ hx2'
  refine ⟨?_, hdisj⟩
  intro β hβα
  have hO : ∀ x b, OLt β x = some b → OLt α x = some b := by
    intro x b hxb
    dsimp [OLt] at hxb ⊢
    by_cases hp : x ∈ PLt β
    · have hp' : x ∈ PLt α := by
        rcases hp with ⟨γ, hγβ, hxγ⟩
        exact ⟨γ, lt_trans hγβ hβα, hxγ⟩
      simp only [if_pos hp] at hxb
      simp only [if_pos hp', hxb]
    · simp only [if_neg hp] at hxb
      by_cases hn : x ∈ NLt β
      · have hn' : x ∈ NLt α := by
          rcases hn with ⟨γ, hγβ, hxγ⟩
          exact ⟨γ, lt_trans hγβ hβα, hxγ⟩
        have hnp' : x ∉ PLt α := fun h => Set.disjoint_left.1 hdisj h hn'
        simp only [if_pos hn] at hxb
        simp only [if_neg hnp', if_pos hn', hxb]
      · simp only [if_neg hn] at hxb
        cases hxb
  constructor
  · intro t ht
    rw [PSet_def] at ht ⊢
    rcases ht with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [evalN_mono_oracle hO n t (by rw [hn]; exact EvalState.noConfusion), hn]
  · intro t ht
    rw [NSet_def] at ht ⊢
    constructor
    · intro n
      rw [evalN_mono_oracle hO n t (ht.1 n)]
      exact ht.1 n
    · rintro ⟨n, hn⟩
      rw [evalN_mono_oracle hO n t (ht.1 n)] at hn
      exact ht.2 ⟨n, hn⟩

lemma HasRank_mono {α β : Ordinal.{0}} (h : α ≤ β) {t : Tree} (ht : HasRank α t) :
    HasRank β t := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact ht
  · have hm := (rankPair_mono_and_disjoint β).1 α hlt
    rcases ht with hP | hN
    · exact Or.inl (hm.1 hP)
    · exact Or.inr (hm.2 hN)

lemma HasRank_iff_not_stuck (α : Ordinal.{0}) (t : Tree) :
    HasRank α t ↔ ∀ n : ℕ, evalN (OLt α) n t ≠ .stuck := by
  unfold HasRank
  change t ∈ PSet α ∨ t ∈ NSet α ↔ _
  rw [PSet_def, NSet_def]
  constructor
  · rintro (⟨n, hn⟩ | ⟨hns, _⟩)
    · exact (evalN_halted_not_stuck hn).1
    · exact hns
  · intro hns
    by_cases h : ∃ n, evalN (OLt α) n t = .halted .I
    · exact Or.inl h
    · exact Or.inr ⟨hns, h⟩

/-! ### Encoding `Tree ≃ ℕ` and primitive recursiveness of `stepSyn` and `runTrace` -/

def treeToNat : Tree → ℕ
  | .S => 0
  | .K => 1
  | .I => 2
  | .Ω => 3
  | .app f x => 4 + Nat.pair (treeToNat f) (treeToNat x)

def natToTree : ℕ → Tree
  | 0 => .S
  | 1 => .K
  | 2 => .I
  | 3 => .Ω
  | n + 4 =>
      have h1 : (Nat.unpair n).1 < n + 4 :=
        lt_of_le_of_lt (Nat.unpair_left_le n) (by omega)
      have h2 : (Nat.unpair n).2 < n + 4 :=
        lt_of_le_of_lt (Nat.unpair_right_le n) (by omega)
      .app (natToTree (Nat.unpair n).1) (natToTree (Nat.unpair n).2)

lemma natToTree_treeToNat (t : Tree) : natToTree (treeToNat t) = t := by
  induction t with
  | S | K | I | Ω => simp [treeToNat, natToTree]
  | app f x ihf ihx =>
    simp only [treeToNat]
    have h : 4 + Nat.pair (treeToNat f) (treeToNat x) =
        Nat.pair (treeToNat f) (treeToNat x) + 4 := Nat.add_comm _ _
    rw [h, natToTree, Nat.unpair_pair, ihf, ihx]

lemma treeToNat_natToTree (n : ℕ) : treeToNat (natToTree n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => simp [natToTree, treeToNat]
    | m + 4 =>
      have h1 : (Nat.unpair m).1 < m + 4 :=
        lt_of_le_of_lt (Nat.unpair_left_le m) (by omega)
      have h2 : (Nat.unpair m).2 < m + 4 :=
        lt_of_le_of_lt (Nat.unpair_right_le m) (by omega)
      rw [natToTree, treeToNat, ih _ h1, ih _ h2, Nat.pair_unpair]
      omega

def treeEquivNat : Tree ≃ ℕ where
  toFun := treeToNat
  invFun := natToTree
  left_inv := natToTree_treeToNat
  right_inv := treeToNat_natToTree

instance : Primcodable Tree := Primcodable.ofEquiv ℕ treeEquivNat

/-- Run `m` steps of `stepSyn` from `t` consuming oracle answers from `ans`. -/
def runTrace : ℕ → Tree → List Bool → Option (EvalState × List Elem)
  | 0, t, _ => some (.running t, [])
  | m + 1, t, ans =>
      match stepSyn t with
      | .normal => some (.halted t, [])
      | .ok t' => runTrace m t' ans
      | .query x onT onF =>
          match ans with
          | [] => none
          | b :: rest =>
              match runTrace m (if b then onT else onF) rest with
              | none => none
              | some (st, qs) => some (st, (b, x) :: qs)

lemma evalN_iff_runTrace {X : Set Elem}
    (hdisj : ∀ x, ¬ ((true, x) ∈ X ∧ (false, x) ∈ X)) :
    ∀ (m : ℕ) (t : Tree) (st : EvalState), st ≠ .stuck →
      (evalN (oracleOf X) m t = st ↔
        ∃ (ans : List Bool) (qs : List Elem),
          runTrace m t ans = some (st, qs) ∧ ∀ q ∈ qs, q ∈ X) := by
  intro m
  induction m with
  | zero =>
    intro t st hne
    simp only [evalN, Function.iterate_zero, id_eq, runTrace]
    constructor
    · rintro rfl
      exact ⟨[], [], rfl, by simp⟩
    · rintro ⟨ans, qs, h, _⟩
      injection h with h'
      exact (Prod.mk.inj h').1
  | succ m ih =>
    intro t st hne
    unfold evalN
    rw [Function.iterate_succ_apply]
    simp only [advance, step_eq_evalSyn]
    cases hs : stepSyn t with
    | normal =>
      simp only [evalSyn, iter_halted, runTrace, hs]
      constructor
      · rintro rfl
        exact ⟨[], [], rfl, by simp⟩
      · rintro ⟨ans, qs, h, _⟩
        injection h with h'
        exact (Prod.mk.inj h').1
    | ok t' =>
      simp only [evalSyn, runTrace, hs]
      exact ih t' st hne
    | query q onT onF =>
      simp only [evalSyn, runTrace, hs]
      constructor
      · intro heval
        cases hO : oracleOf X q with
        | none =>
          rw [hO] at heval
          simp only [iter_stuck] at heval
          exact (hne heval.symm).elim
        | some b =>
          have hqX : (b, q) ∈ X := by
            dsimp [oracleOf] at hO
            split_ifs at hO with hT hF
            · injection hO with hb; subst hb; exact hT
            · injection hO with hb; subst hb; exact hF
          rw [hO] at heval
          have heval' : evalN (oracleOf X) m (if b then onT else onF) = st := by
            cases b <;> exact heval
          obtain ⟨rest, qs, hrun, hqs⟩ := (ih (if b then onT else onF) st hne).1 heval'
          refine ⟨b :: rest, (b, q) :: qs, ?_, ?_⟩
          · simp [hrun]
          · intro z hz
            rcases List.mem_cons.1 hz with rfl | hz'
            · exact hqX
            · exact hqs z hz'
      · rintro ⟨ans, qs, hrun, hqs⟩
        cases ans with
        | nil => simp at hrun
        | cons b rest =>
          cases hrec : runTrace m (if b then onT else onF) rest with
          | none => simp [hrec] at hrun
          | some p =>
            rcases p with ⟨st', qs'⟩
            simp only [hrec] at hrun
            injection hrun with hpair
            rcases Prod.mk.inj hpair with ⟨hst, hqs_eq⟩
            subst hst; subst hqs_eq
            have hqX : (b, q) ∈ X := hqs (b, q) (List.mem_cons_self ..)
            have hO : oracleOf X q = some b := by
              dsimp [oracleOf]
              cases b
              · have hnotT : (true, q) ∉ X := fun hT => hdisj q ⟨hT, hqX⟩
                simp [hnotT, hqX]
              · simp [hqX]
            rw [hO]
            have hrec' := (ih (if b then onT else onF) st' hne).2
              ⟨rest, qs', hrec, fun z hz => hqs z (List.mem_cons_of_mem _ hz)⟩
            cases b <;> exact hrec'

end OMA.P_mo_182718


/-! ### Section 3: Primitive recursive syntactic traces and Moschovakis stage comparison -/

namespace OMA.P_mo_182718

open OMA.S_mo_182718

/-- Encode `Elem = Bool × Tree` bijectively as `ℕ`. -/
def elemToNat (u : Elem) : ℕ :=
  Nat.pair (if u.1 then 1 else 0) (treeToNat u.2)

def natToElem (n : ℕ) : Elem :=
  ((Nat.unpair n).1 != 0, natToTree (Nat.unpair n).2)

lemma natToElem_elemToNat (u : Elem) : natToElem (elemToNat u) = u := by
  rcases u with ⟨b, t⟩
  cases b <;> simp [elemToNat, natToElem, Nat.unpair_pair, natToTree_treeToNat]

/-- Encode `SynStep` as `ℕ`:
`0` = `.normal`, `1 + 2 * t'` = `.ok t'`, `2 + 2 * pair q (pair onT onF)` = `.query q onT onF`. -/
def synStepToNat : SynStep → ℕ
  | .normal => 0
  | .ok t' => 1 + 2 * treeToNat t'
  | .query q onT onF =>
      2 + 2 * Nat.pair (treeToNat q) (Nat.pair (treeToNat onT) (treeToNat onF))

def stepSynNat (n : ℕ) : ℕ :=
  synStepToNat (stepSyn (natToTree n))

def combineAppNat (f x sf sx : ℕ) : ℕ :=
  if sf = 0 then
    if sx = 0 then 0
    else if sx % 2 = 1 then
      1 + 2 * (4 + Nat.pair f (sx / 2))
    else
      let p := (sx - 2) / 2
      let q := (Nat.unpair p).1
      let r := (Nat.unpair p).2
      let onT := (Nat.unpair r).1
      let onF := (Nat.unpair r).2
      2 + 2 * Nat.pair q (Nat.pair (4 + Nat.pair f onT) (4 + Nat.pair f onF))
  else if sf % 2 = 1 then
    1 + 2 * (4 + Nat.pair (sf / 2) x)
  else
    let p := (sf - 2) / 2
    let q := (Nat.unpair p).1
    let r := (Nat.unpair p).2
    let onT := (Nat.unpair r).1
    let onF := (Nat.unpair r).2
    2 + 2 * Nat.pair q (Nat.pair (4 + Nat.pair onT x) (4 + Nat.pair onF x))

lemma combineAppNat_spec (f x : Tree) :
    combineAppNat (treeToNat f) (treeToNat x)
      (synStepToNat (stepSyn f)) (synStepToNat (stepSyn x)) =
    synStepToNat
      (match stepSyn f with
       | .ok f' => .ok (.app f' x)
       | .query q onT onF => .query q (.app onT x) (.app onF x)
       | .normal =>
           match stepSyn x with
           | .ok x' => .ok (.app f x')
           | .query q onT onF => .query q (.app f onT) (.app f onF)
           | .normal => .normal) := by
  cases stepSyn f with
  | ok f' =>
    simp [combineAppNat, synStepToNat, treeToNat]
    omega
  | query q onT onF =>
    simp [combineAppNat, synStepToNat, treeToNat, Nat.unpair_pair]
  | normal =>
    cases stepSyn x with
    | normal => simp [combineAppNat, synStepToNat]
    | ok x' =>
      simp [combineAppNat, synStepToNat, treeToNat]
      omega
    | query q onT onF =>
      simp [combineAppNat, synStepToNat, treeToNat, Nat.unpair_pair]

def stepSynRecStep (L : List ℕ) : Option ℕ :=
  let n := L.length
  if n < 4 then some 0
  else
    let m := n - 4
    let f := (Nat.unpair m).1
    let x := (Nat.unpair m).2
    if f = 2 then
      some (1 + 2 * x)
    else if 4 ≤ f ∧ (Nat.unpair (f - 4)).1 = 1 then
      some (1 + 2 * (Nat.unpair (f - 4)).2)
    else if 4 ≤ f ∧ 4 ≤ (Nat.unpair (f - 4)).1 ∧
        (Nat.unpair ((Nat.unpair (f - 4)).1 - 4)).1 = 0 then
      let y := (Nat.unpair (f - 4)).2
      let a := (Nat.unpair ((Nat.unpair (f - 4)).1 - 4)).2
      some (1 + 2 * (4 + Nat.pair (4 + Nat.pair a x) (4 + Nat.pair y x)))
    else if 4 ≤ f ∧ 4 ≤ (Nat.unpair (f - 4)).1 ∧
        (Nat.unpair ((Nat.unpair (f - 4)).1 - 4)).1 = 3 then
      let y := (Nat.unpair (f - 4)).2
      let a := (Nat.unpair ((Nat.unpair (f - 4)).1 - 4)).2
      some (2 + 2 * Nat.pair a (Nat.pair y x))
    else
      match L[f]?, L[x]? with
      | some sf, some sx => some (combineAppNat f x sf sx)
      | _, _ => none

lemma primrec_natPair : Primrec₂ Nat.pair := by
  have h : Primrec (fun p : ℕ × ℕ => Encodable.encode p) := Primrec.encode
  exact h.of_eq fun ⟨a, b⟩ => rfl

lemma primrec_combineAppNat :
    Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => combineAppNat p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hf : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) := Primrec.fst.comp Primrec.fst
  have hx : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.2) := Primrec.snd.comp Primrec.fst
  have hsf : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hsx : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) := Primrec.snd.comp Primrec.snd
  have hpair := primrec_natPair
  have hunp := Primrec.unpair
  have hdiv2 : Primrec (fun n : ℕ => n / 2) := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  have hmod2 : Primrec (fun n : ℕ => n % 2) := Primrec.nat_mod.comp Primrec.id (Primrec.const 2)
  have hsub2 : Primrec (fun n : ℕ => n - 2) := Primrec.nat_sub.comp Primrec.id (Primrec.const 2)
  have hadd1_2 : Primrec (fun n : ℕ => 1 + 2 * n) :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
  have hadd2_2 : Primrec (fun n : ℕ => 2 + 2 * n) :=
    Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
  have hadd4 : Primrec (fun n : ℕ => 4 + n) :=
    Primrec.nat_add.comp (Primrec.const 4) Primrec.id
  unfold combineAppNat
  refine Primrec.ite (Primrec.eq.comp hsf (Primrec.const 0)) ?_ ?_
  · refine Primrec.ite (Primrec.eq.comp hsx (Primrec.const 0)) (Primrec.const 0) ?_
    refine Primrec.ite (Primrec.eq.comp (hmod2.comp hsx) (Primrec.const 1)) ?_ ?_
    · exact hadd1_2.comp (hadd4.comp (hpair.comp hf (hdiv2.comp hsx)))
    · have hp : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.2.2 - 2) / 2) :=
        hdiv2.comp (hsub2.comp hsx)
      have hq : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (Nat.unpair ((p.2.2 - 2) / 2)).1) :=
        Primrec.fst.comp (hunp.comp hp)
      have hr : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (Nat.unpair ((p.2.2 - 2) / 2)).2) :=
        Primrec.snd.comp (hunp.comp hp)
      have honT := Primrec.fst.comp (hunp.comp hr)
      have honF := Primrec.snd.comp (hunp.comp hr)
      exact hadd2_2.comp (hpair.comp hq (hpair.comp
        (hadd4.comp (hpair.comp hf honT))
        (hadd4.comp (hpair.comp hf honF))))
  · refine Primrec.ite (Primrec.eq.comp (hmod2.comp hsf) (Primrec.const 1)) ?_ ?_
    · exact hadd1_2.comp (hadd4.comp (hpair.comp (hdiv2.comp hsf) hx))
    · have hp : Primrec (fun p : (ℕ × ℕ) × (ℕ × ℕ) => (p.2.1 - 2) / 2) :=
        hdiv2.comp (hsub2.comp hsf)
      have hq := Primrec.fst.comp (hunp.comp hp)
      have hr := Primrec.snd.comp (hunp.comp hp)
      have honT := Primrec.fst.comp (hunp.comp hr)
      have honF := Primrec.snd.comp (hunp.comp hr)
      exact hadd2_2.comp (hpair.comp hq (hpair.comp
        (hadd4.comp (hpair.comp honT hx))
        (hadd4.comp (hpair.comp honF hx))))

lemma primrec_stepSynRecStep : Primrec stepSynRecStep := by
  have hlen : Primrec (fun L : List ℕ => L.length) := Primrec.list_length
  have hm : Primrec (fun L : List ℕ => L.length - 4) :=
    Primrec.nat_sub.comp hlen (Primrec.const 4)
  have hf : Primrec (fun L : List ℕ => (Nat.unpair (L.length - 4)).1) :=
    Primrec.fst.comp (Primrec.unpair.comp hm)
  have hx : Primrec (fun L : List ℕ => (Nat.unpair (L.length - 4)).2) :=
    Primrec.snd.comp (Primrec.unpair.comp hm)
  have hf4 : Primrec (fun L : List ℕ => (Nat.unpair (L.length - 4)).1 - 4) :=
    Primrec.nat_sub.comp hf (Primrec.const 4)
  have hf1 : Primrec (fun L : List ℕ => (Nat.unpair ((Nat.unpair (L.length - 4)).1 - 4)).1) :=
    Primrec.fst.comp (Primrec.unpair.comp hf4)
  have hy : Primrec (fun L : List ℕ => (Nat.unpair ((Nat.unpair (L.length - 4)).1 - 4)).2) :=
    Primrec.snd.comp (Primrec.unpair.comp hf4)
  have hf14 : Primrec (fun L : List ℕ =>
      (Nat.unpair ((Nat.unpair (L.length - 4)).1 - 4)).1 - 4) :=
    Primrec.nat_sub.comp hf1 (Primrec.const 4)
  have hf11 := Primrec.fst.comp (Primrec.unpair.comp hf14)
  have ha := Primrec.snd.comp (Primrec.unpair.comp hf14)
  have hadd1_2 : Primrec (fun n : ℕ => 1 + 2 * n) :=
    Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
  have hadd2_2 : Primrec (fun n : ℕ => 2 + 2 * n) :=
    Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
  have hadd4 : Primrec (fun n : ℕ => 4 + n) :=
    Primrec.nat_add.comp (Primrec.const 4) Primrec.id
  unfold stepSynRecStep
  refine Primrec.ite (Primrec.nat_lt.comp hlen (Primrec.const 4)) (Primrec.const (some 0)) ?_
  refine Primrec.ite (Primrec.eq.comp hf (Primrec.const 2))
    (Primrec.option_some.comp (hadd1_2.comp hx)) ?_
  refine Primrec.ite
    (PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 4) hf)
      (Primrec.eq.comp hf1 (Primrec.const 1)))
    (Primrec.option_some.comp (hadd1_2.comp hy)) ?_
  refine Primrec.ite
    (PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 4) hf)
      (PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 4) hf1)
        (Primrec.eq.comp hf11 (Primrec.const 0))))
    (Primrec.option_some.comp (hadd1_2.comp (hadd4.comp (primrec_natPair.comp
      (hadd4.comp (primrec_natPair.comp ha hx))
      (hadd4.comp (primrec_natPair.comp hy hx)))))) ?_
  refine Primrec.ite
    (PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 4) hf)
      (PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 4) hf1)
        (Primrec.eq.comp hf11 (Primrec.const 3))))
    (Primrec.option_some.comp (hadd2_2.comp (primrec_natPair.comp ha
      (primrec_natPair.comp hy hx)))) ?_
  have hgetf : Primrec (fun L : List ℕ => L[(Nat.unpair (L.length - 4)).1]?) :=
    Primrec.list_getElem?.comp Primrec.id hf
  have hgetx : Primrec (fun L : List ℕ => L[(Nat.unpair (L.length - 4)).2]?) :=
    Primrec.list_getElem?.comp Primrec.id hx
  have hgetx' : Primrec (fun p : List ℕ × ℕ => p.1[(Nat.unpair (p.1.length - 4)).2]?) :=
    hgetx.comp Primrec.fst
  have hcomb2 : Primrec₂ (fun (p : List ℕ × ℕ) (sx : ℕ) =>
      some (combineAppNat (Nat.unpair (p.1.length - 4)).1
        (Nat.unpair (p.1.length - 4)).2 p.2 sx)) :=
    Primrec.option_some.comp (primrec_combineAppNat.comp
      (Primrec.pair
        (Primrec.pair (hf.comp (Primrec.fst.comp Primrec.fst))
          (hx.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
  have hinner0 := Primrec.option_casesOn hgetx' (Primrec.const (none : Option ℕ)) hcomb2
  have hinner : Primrec₂ (fun (L : List ℕ) (sf : ℕ) =>
      Option.casesOn (motive := fun _ => Option ℕ) L[(Nat.unpair (L.length - 4)).2]? none fun sx =>
        some (combineAppNat (Nat.unpair (L.length - 4)).1 (Nat.unpair (L.length - 4)).2 sf sx)) :=
    hinner0
  have hmatch := Primrec.option_casesOn hgetf (Primrec.const (none : Option ℕ)) hinner
  refine hmatch.of_eq fun L => ?_
  cases L[(Nat.unpair (L.length - 4)).1]? <;> cases L[(Nat.unpair (L.length - 4)).2]? <;> rfl

lemma primrec_stepSynNat : Primrec stepSynNat := by
  have h2 : Primrec₂ (fun (_ : Unit) (n : ℕ) => stepSynNat n) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) => stepSynNat n)
      (g := fun _ L => stepSynRecStep L) (primrec_stepSynRecStep.comp Primrec.snd) ?_
    intro _ n
    dsimp [stepSynRecStep]
    simp only [List.length_map, List.length_range]
    match n with
    | 0 | 1 | 2 | 3 =>
      simp [stepSynNat, natToTree, stepSyn, synStepToNat]
    | m + 4 =>
      have hlt4 : ¬ (m + 4 < 4) := by omega
      simp only [if_neg hlt4, Nat.add_sub_cancel]
      have hf_lt : (Nat.unpair m).1 < m + 4 := lt_of_le_of_lt (Nat.unpair_left_le m) (by omega)
      have hx_lt : (Nat.unpair m).2 < m + 4 := lt_of_le_of_lt (Nat.unpair_right_le m) (by omega)
      have htree : natToTree (m + 4) =
          .app (natToTree (Nat.unpair m).1) (natToTree (Nat.unpair m).2) := by
        simp [natToTree]
      generalize (Nat.unpair m).1 = f at hf_lt htree ⊢
      generalize (Nat.unpair m).2 = x at hx_lt htree ⊢
      have hLf : (List.map stepSynNat (List.range (m + 4)))[f]? = some (stepSynNat f) := by
        simp [hf_lt]
      have hLx : (List.map stepSynNat (List.range (m + 4)))[x]? = some (stepSynNat x) := by
        simp [hx_lt]
      have hfallback :
          combineAppNat f x (stepSynNat f) (stepSynNat x) =
          synStepToNat
            (match stepSyn (natToTree f) with
             | .ok f' => .ok (.app f' (natToTree x))
             | .query q onT onF => .query q (.app onT (natToTree x)) (.app onF (natToTree x))
             | .normal =>
                 match stepSyn (natToTree x) with
                 | .ok x' => .ok (.app (natToTree f) x')
                 | .query q onT onF => .query q (.app (natToTree f) onT) (.app (natToTree f) onF)
                 | .normal => .normal) := by
        have hspec := combineAppNat_spec (natToTree f) (natToTree x)
        rw [treeToNat_natToTree, treeToNat_natToTree] at hspec
        exact hspec
      match f with
      | 0 | 1 | 3 =>
        rw [if_neg (by omega), if_neg (by rintro ⟨h1, _⟩; omega),
          if_neg (by rintro ⟨h1, _⟩; omega), if_neg (by rintro ⟨h1, _⟩; omega)]
        rw [hLf, hLx]
        dsimp only
        rw [hfallback]
        simp [stepSynNat, htree, natToTree, stepSyn]
      | 2 =>
        simp [stepSynNat, htree, natToTree, stepSyn, synStepToNat, treeToNat_natToTree]
      | m1 + 4 =>
        have h4f : 4 ≤ m1 + 4 := by omega
        have hf_ne2 : m1 + 4 ≠ 2 := by omega
        simp only [if_neg hf_ne2, Nat.add_sub_cancel]
        have hf_tree : natToTree (m1 + 4) =
            .app (natToTree (Nat.unpair m1).1) (natToTree (Nat.unpair m1).2) := by
          simp [natToTree]
        generalize (Nat.unpair m1).1 = f1 at hf_tree ⊢
        generalize (Nat.unpair m1).2 = y at hf_tree ⊢
        match f1 with
        | 1 =>
          simp [stepSynNat, htree, hf_tree, natToTree, stepSyn, synStepToNat,
            treeToNat_natToTree, h4f]
        | 0 | 2 | 3 =>
          rw [if_neg (by rintro ⟨_, h2⟩; omega), if_neg (by rintro ⟨_, h2, _⟩; omega),
            if_neg (by rintro ⟨_, h2, _⟩; omega)]
          rw [hLf, hLx]
          dsimp only
          rw [hfallback]
          simp [stepSynNat, htree, hf_tree, natToTree, stepSyn]
        | m2 + 4 =>
          have h4f1 : 4 ≤ m2 + 4 := by omega
          have hf1_ne1 : m2 + 4 ≠ 1 := by omega
          simp only [Nat.add_sub_cancel]
          have hf1_tree : natToTree (m2 + 4) =
              .app (natToTree (Nat.unpair m2).1) (natToTree (Nat.unpair m2).2) := by
            simp [natToTree]
          generalize (Nat.unpair m2).1 = f11 at hf1_tree ⊢
          generalize (Nat.unpair m2).2 = a at hf1_tree ⊢
          match f11 with
          | 0 =>
            simp [stepSynNat, htree, hf_tree, hf1_tree, natToTree, stepSyn, synStepToNat,
              treeToNat, treeToNat_natToTree, h4f, h4f1, hf1_ne1]
          | 3 =>
            simp [stepSynNat, htree, hf_tree, hf1_tree, natToTree, stepSyn, synStepToNat,
              treeToNat_natToTree, h4f, h4f1, hf1_ne1]
          | 1 | 2 | _ + 4 =>
            rw [if_neg (by rintro ⟨_, h2⟩; omega), if_neg (by rintro ⟨_, _, h3⟩; omega),
              if_neg (by rintro ⟨_, _, h3⟩; omega)]
            rw [hLf, hLx]
            dsimp only
            rw [hfallback]
            simp [stepSynNat, htree, hf_tree, hf1_tree, natToTree, stepSyn]
  exact h2.comp (Primrec.const ()) Primrec.id

/-- Forward-stepping trace simulator on `ℕ`-encoded trees.
State: `some (halted, curTree, remAns, accQueries)`. -/
abbrev TraceState := Option (Bool × ℕ × List Bool × List ℕ)

def stepTraceState : TraceState → TraceState
  | none => none
  | some (true, cur, rem, qs) => some (true, cur, rem, qs)
  | some (false, cur, rem, qs) =>
      let s := stepSynNat cur
      if s = 0 then
        some (true, cur, rem, qs)
      else if s % 2 = 1 then
        some (false, s / 2, rem, qs)
      else
        match rem with
        | [] => none
        | b :: rest =>
            let p := (s - 2) / 2
            let q := (Nat.unpair p).1
            let r := (Nat.unpair p).2
            let onT := (Nat.unpair r).1
            let onF := (Nat.unpair r).2
            let next := if b then onT else onF
            some (false, next, rest, Nat.pair (if b then 1 else 0) q :: qs)

def runTraceFwd (m : ℕ) (tCode : ℕ) (ans : List Bool) : TraceState :=
  (stepTraceState)^[m] (some (false, tCode, ans, []))

lemma primrec_stepTraceState : Primrec stepTraceState := by
  have hhalted : Primrec (fun p : TraceState × (Bool × ℕ × List Bool × List ℕ) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hcur : Primrec (fun p : TraceState × (Bool × ℕ × List Bool × List ℕ) => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hrem : Primrec (fun p : TraceState × (Bool × ℕ × List Bool × List ℕ) => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hqs : Primrec (fun p : TraceState × (Bool × ℕ × List Bool × List ℕ) => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hs : Primrec (fun p : TraceState × (Bool × ℕ × List Bool × List ℕ) =>
      stepSynNat p.2.2.1) := primrec_stepSynNat.comp hcur
  have hdiv2 : Primrec (fun n : ℕ => n / 2) := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  have hmod2 : Primrec (fun n : ℕ => n % 2) := Primrec.nat_mod.comp Primrec.id (Primrec.const 2)
  have hsub2 : Primrec (fun n : ℕ => n - 2) := Primrec.nat_sub.comp Primrec.id (Primrec.const 2)
  let Z := (TraceState × (Bool × ℕ × List Bool × List ℕ)) × (Bool × List Bool × TraceState)
  have hzfst : Primrec (fun z : Z => z.1) := Primrec.fst
  have hb : Primrec (fun z : Z => z.2.1) := Primrec.fst.comp Primrec.snd
  have hrest : Primrec (fun z : Z => z.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hs' : Primrec (fun z : Z => stepSynNat z.1.2.2.1) := hs.comp hzfst
  have hqs' : Primrec (fun z : Z => z.1.2.2.2.2) := hqs.comp hzfst
  have hp := hdiv2.comp (hsub2.comp hs')
  have hq := Primrec.fst.comp (Primrec.unpair.comp hp)
  have hr := Primrec.snd.comp (Primrec.unpair.comp hp)
  have honT := Primrec.fst.comp (Primrec.unpair.comp hr)
  have honF := Primrec.snd.comp (Primrec.unpair.comp hr)
  have hnext := Primrec.ite (Primrec.eq.comp hb (Primrec.const true)) honT honF
  have hbNat := Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
    (Primrec.const 1) (Primrec.const 0)
  have hnewq := primrec_natPair.comp hbNat hq
  have hcons_body : Primrec₂ (fun (p : TraceState × (Bool × ℕ × List Bool × List ℕ))
      (c : Bool × List Bool × TraceState) =>
      some (false,
        (if c.1 = true then (Nat.unpair (Nat.unpair ((stepSynNat p.2.2.1 - 2) / 2)).2).1
         else (Nat.unpair (Nat.unpair ((stepSynNat p.2.2.1 - 2) / 2)).2).2),
        c.2.1,
        Nat.pair (if c.1 = true then 1 else 0) (Nat.unpair ((stepSynNat p.2.2.1 - 2) / 2)).1 ::
          p.2.2.2.2)) :=
    Primrec.option_some.comp (Primrec.pair (Primrec.const false)
      (Primrec.pair hnext (Primrec.pair hrest (Primrec.list_cons.comp hnewq hqs'))))
  have hlist := Primrec.list_rec hrem (Primrec.const (none : TraceState)) hcons_body
  have hbody : Primrec₂ (fun (_ : TraceState) (x : Bool × ℕ × List Bool × List ℕ) =>
      if x.1 = true then some x
      else if stepSynNat x.2.1 = 0 then some (true, x.2.1, x.2.2.1, x.2.2.2)
      else if stepSynNat x.2.1 % 2 = 1 then some (false, stepSynNat x.2.1 / 2, x.2.2.1, x.2.2.2)
      else List.recOn x.2.2.1 (none : TraceState) fun b rest _ =>
        some (false,
          (if b = true then (Nat.unpair (Nat.unpair ((stepSynNat x.2.1 - 2) / 2)).2).1
           else (Nat.unpair (Nat.unpair ((stepSynNat x.2.1 - 2) / 2)).2).2),
          rest,
          Nat.pair (if b = true then 1 else 0) (Nat.unpair ((stepSynNat x.2.1 - 2) / 2)).1 ::
            x.2.2.2)) :=
    Primrec.ite (Primrec.eq.comp hhalted (Primrec.const true))
      (Primrec.option_some.comp Primrec.snd)
      (Primrec.ite (Primrec.eq.comp hs (Primrec.const 0))
        (Primrec.option_some.comp (Primrec.pair (Primrec.const true)
          (Primrec.pair hcur (Primrec.pair hrem hqs))))
        (Primrec.ite (Primrec.eq.comp (hmod2.comp hs) (Primrec.const 1))
          (Primrec.option_some.comp (Primrec.pair (Primrec.const false)
            (Primrec.pair (hdiv2.comp hs) (Primrec.pair hrem hqs))))
          hlist))
  have hrec := Primrec.option_casesOn Primrec.id (Primrec.const (none : TraceState)) hbody
  refine hrec.of_eq fun st => ?_
  cases st with
  | none => rfl
  | some x =>
    rcases x with ⟨b, cur, rem, qs⟩
    cases b with
    | true => rfl
    | false =>
      dsimp [stepTraceState]
      split_ifs <;> try rfl
      cases rem <;> rfl

lemma primrec_runTraceFwd :
    Primrec (fun p : ℕ × ℕ × List Bool => runTraceFwd p.1 p.2.1 p.2.2) := by
  have hg : Primrec (fun p : ℕ × List Bool => (some (false, p.1, p.2, []) : TraceState)) :=
    Primrec.option_some.comp (Primrec.pair (Primrec.const false)
      (Primrec.pair Primrec.fst (Primrec.pair Primrec.snd (Primrec.const []))))
  have hh : Primrec₂ (fun (_ : ℕ × List Bool) (q : ℕ × TraceState) => stepTraceState q.2) :=
    primrec_stepTraceState.comp (Primrec.snd.comp Primrec.snd)
  have h := Primrec.nat_rec hg hh
  have hcomp :=
    h.comp (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)) Primrec.fst
  refine hcomp.of_eq ?_
  intro ⟨m, t, ans⟩
  dsimp [runTraceFwd]
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only
    rw [Function.iterate_succ_apply', ← ih]

/-- Relate `runTraceFwd` to `runTrace`. -/
lemma runTraceFwd_eq_runTrace (m : ℕ) (t : Tree) (ans : List Bool) (acc : List ℕ) :
    (stepTraceState)^[m] (some (false, treeToNat t, ans, acc)) =
      match runTrace m t ans with
      | none => none
      | some (.running v, qs) =>
          some (false, treeToNat v, ans.drop qs.length,
            (qs.map elemToNat).reverse ++ acc)
      | some (.halted v, qs) =>
          some (true, treeToNat v, ans.drop qs.length,
            (qs.map elemToNat).reverse ++ acc)
      | some (.stuck, _) => none := by
  induction m generalizing t ans acc with
  | zero => simp [runTrace]
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    dsimp [stepTraceState, stepSynNat, runTrace]
    simp only [natToTree_treeToNat]
    cases hs : stepSyn t with
    | normal =>
      simp only [synStepToNat, ↓reduceIte, List.length_nil, List.drop_zero,
        List.map_nil, List.reverse_nil, List.nil_append]
      clear ih
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, stepTraceState, ihm]
    | ok t' =>
      have h1 : 1 + 2 * treeToNat t' ≠ 0 := by omega
      have h2 : (1 + 2 * treeToNat t') % 2 = 1 := by omega
      have h3 : (1 + 2 * treeToNat t') / 2 = treeToNat t' := by omega
      simp only [synStepToNat, if_neg h1, if_pos h2, h3]
      exact ih t' ans acc
    | query q onT onF =>
      have h1 : 2 + 2 * Nat.pair (treeToNat q) (Nat.pair (treeToNat onT) (treeToNat onF)) ≠ 0 :=
        by omega
      have h2 : (2 + 2 * Nat.pair (treeToNat q)
          (Nat.pair (treeToNat onT) (treeToNat onF))) % 2 ≠ 1 := by omega
      have h3 : (2 + 2 * Nat.pair (treeToNat q)
          (Nat.pair (treeToNat onT) (treeToNat onF)) - 2) / 2 =
          Nat.pair (treeToNat q) (Nat.pair (treeToNat onT) (treeToNat onF)) := by omega
      simp only [synStepToNat, if_neg h1, if_neg h2, h3, Nat.unpair_pair]
      cases ans with
      | nil =>
        clear ih
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply, stepTraceState, ihm]
      | cons b rest =>
        dsimp only
        have hnext : (if b then treeToNat onT else treeToNat onF) =
            treeToNat (if b then onT else onF) := by cases b <;> rfl
        rw [hnext]
        have hrec := ih (if b then onT else onF) rest (elemToNat (b, q) :: acc)
        have hpair_eq : Nat.pair (if b then 1 else 0) (treeToNat q) = elemToNat (b, q) := rfl
        rw [hpair_eq, hrec]
        cases runTrace m (if b then onT else onF) rest with
        | none => rfl
        | some p =>
          rcases p with ⟨st, qs⟩
          cases st with
          | running v => simp [List.append_assoc]
          | halted v => simp [List.append_assoc]
          | stuck => rfl

/-- Decode `ℕ` to `List Bool` via Mathlib's `Encodable` (returning `[]` on `none`). -/
def decodeBoolList (n : ℕ) : List Bool :=
  (Encodable.decode (α := List Bool) n).getD []

lemma primrec_decodeBoolList : Primrec decodeBoolList := by
  have h := Primrec.option_casesOn
    (Primrec.decode : Primrec (Encodable.decode (α := List Bool)))
    (Primrec.const ([] : List Bool))
    (Primrec₂.right : Primrec₂ (fun (_ : ℕ) (l : List Bool) => l))
  refine h.of_eq fun n => ?_
  dsimp [decodeBoolList]
  cases Encodable.decode (α := List Bool) n <;> rfl

/-- Unified primitive-recursive syntactic witness function `SynNat uCode k w : Option (List ℕ)`.
For `u = (true, t)`: `w` encodes `(m, ansCode)`, returns `some qs` iff `t` reaches `.halted .I`
in `m` steps with `ans`.
For `u = (false, t)`: `w` encodes `ansCode`, returns `some qs` iff `t` runs `k` steps without
hitting `.halted .I`. -/
def SynNat (uCode k w : ℕ) : Option (List ℕ) :=
  let tCode := (Nat.unpair uCode).2
  if (Nat.unpair uCode).1 ≠ 0 then
    let m := (Nat.unpair w).1
    let ans := decodeBoolList (Nat.unpair w).2
    match runTraceFwd m tCode ans with
    | some (b1, n2, _, qs) => if b1 = true ∧ n2 = 2 then some qs else none
    | none => none
  else
    let ans := decodeBoolList w
    match runTraceFwd k tCode ans with
    | some (b1, n2, _, qs) => if b1 = true ∧ n2 = 2 then none else some qs
    | none => none

lemma primrec_SynNat : Primrec (fun p : (ℕ × ℕ) × ℕ => SynNat p.1.1 p.1.2 p.2) := by
  have hu : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hk : Primrec (fun p : (ℕ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hw : Primrec (fun p : (ℕ × ℕ) × ℕ => p.2) := Primrec.snd
  have hb : PrimrecPred (fun p : (ℕ × ℕ) × ℕ => (Nat.unpair p.1.1).1 ≠ 0) :=
    PrimrecPred.not (Primrec.eq.comp (Primrec.fst.comp (Primrec.unpair.comp hu)) (Primrec.const 0))
  have ht : Primrec (fun p : (ℕ × ℕ) × ℕ => (Nat.unpair p.1.1).2) :=
    Primrec.snd.comp (Primrec.unpair.comp hu)
  have hm := Primrec.fst.comp (Primrec.unpair.comp hw)
  have hans1 := primrec_decodeBoolList.comp (Primrec.snd.comp (Primrec.unpair.comp hw))
  have hrun1 := primrec_runTraceFwd.comp (Primrec.pair hm (Primrec.pair ht hans1))
  have h1 : Primrec (fun z : ((ℕ × ℕ) × ℕ) × (Bool × ℕ × List Bool × List ℕ) => z.2.1) :=
    Primrec.fst.comp Primrec.snd
  have h2 : Primrec (fun z : ((ℕ × ℕ) × ℕ) × (Bool × ℕ × List Bool × List ℕ) => z.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hqs : Primrec (fun z : ((ℕ × ℕ) × ℕ) × (Bool × ℕ × List Bool × List ℕ) => z.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hcond := PrimrecPred.and (Primrec.eq.comp h1 (Primrec.const true))
    (Primrec.eq.comp h2 (Primrec.const 2))
  have hb1_fn : Primrec₂ (fun (_ : (ℕ × ℕ) × ℕ) (x : Bool × ℕ × List Bool × List ℕ) =>
      if x.1 = true ∧ x.2.1 = 2 then some x.2.2.2 else none) :=
    Primrec.ite hcond (Primrec.option_some.comp hqs) (Primrec.const none)
  have hbranch1 := Primrec.option_casesOn hrun1 (Primrec.const (none : Option (List ℕ))) hb1_fn
  have hans2 := primrec_decodeBoolList.comp hw
  have hrun2 := primrec_runTraceFwd.comp (Primrec.pair hk (Primrec.pair ht hans2))
  have hb2_fn : Primrec₂ (fun (_ : (ℕ × ℕ) × ℕ) (x : Bool × ℕ × List Bool × List ℕ) =>
      if x.1 = true ∧ x.2.1 = 2 then none else some x.2.2.2) :=
    Primrec.ite hcond (Primrec.const none) (Primrec.option_some.comp hqs)
  have hbranch2 := Primrec.option_casesOn hrun2 (Primrec.const (none : Option (List ℕ))) hb2_fn
  have hrec := Primrec.ite hb hbranch1 hbranch2
  refine hrec.of_eq fun ⟨⟨u, k⟩, w⟩ => ?_
  dsimp only [SynNat]
  split_ifs with hb0
  · cases runTraceFwd (Nat.unpair w).1 (Nat.unpair u).2 (decodeBoolList (Nat.unpair w).2) <;> rfl
  · cases runTraceFwd k (Nat.unpair u).2 (decodeBoolList w) <;> rfl

/-- Positive Π⁰₂ operator `Ψ` on `Set ℕ` (elements are `elemToNat u`). -/
def Psi (X : Set ℕ) : Set ℕ :=
  {u | ∀ k : ℕ, ∃ (w : ℕ) (qs : List ℕ), SynNat u k w = some qs ∧ ∀ q ∈ qs, q ∈ X}

lemma Psi_mono {X Y : Set ℕ} (h : X ⊆ Y) : Psi X ⊆ Psi Y := by
  intro u hu k
  rcases hu k with ⟨w, qs, hsyn, hqs⟩
  exact ⟨w, qs, hsyn, fun q hq => h (hqs q hq)⟩

/-- Stage `S α : Set ℕ` of encoded `(b, t)` pairs at ordinal `α`. -/
def SStage (α : Ordinal.{0}) : Set ℕ :=
  {u | (Nat.unpair u).1 ≤ 1 ∧
    if (Nat.unpair u).1 = 1 then natToTree (Nat.unpair u).2 ∈ PSet α
    else natToTree (Nat.unpair u).2 ∈ NSet α}

def SLt (α : Ordinal.{0}) : Set ℕ := {u | ∃ β < α, u ∈ SStage β}
def SInf : Set ℕ := {u | ∃ α : Ordinal.{0}, u ∈ SStage α}

noncomputable def stageRank (u : ℕ) : Ordinal.{0} :=
  sInf {α : Ordinal.{0} | u ∈ SStage α}

lemma elemToNat_mem_SStage (b : Bool) (t : Tree) (α : Ordinal.{0}) :
    elemToNat (b, t) ∈ SStage α ↔ (if b then t ∈ PSet α else t ∈ NSet α) := by
  cases b <;> simp [SStage, elemToNat, Nat.unpair_pair, natToTree_treeToNat]

lemma SStage_mono {α β : Ordinal.{0}} (h : α ≤ β) : SStage α ⊆ SStage β := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact Set.Subset.rfl
  · intro u hu
    have hm := (rankPair_mono_and_disjoint β).1 α hlt
    rcases hu with ⟨hu1, hu2⟩
    refine ⟨hu1, ?_⟩
    by_cases h1 : (Nat.unpair u).1 = 1
    · simp only [if_pos h1] at hu2 ⊢
      exact hm.1 hu2
    · simp only [if_neg h1] at hu2 ⊢
      exact hm.2 hu2

lemma SStage_eq_Psi_SLt (α : Ordinal.{0}) :
    ∀ u : ℕ, (Nat.unpair u).1 ≤ 1 → (u ∈ SStage α ↔ u ∈ Psi (SLt α)) := by
  intro u hu1
  set bNat := (Nat.unpair u).1
  set tCode := (Nat.unpair u).2
  set t := natToTree tCode
  have htCode : treeToNat t = tCode := treeToNat_natToTree tCode
  let X : Set Elem := {e | elemToNat e ∈ SLt α}
  have hdisj_X : ∀ x, ¬ ((true, x) ∈ X ∧ (false, x) ∈ X) := by
    intro x ⟨hT, hF⟩
    rcases hT with ⟨β₁, hβ₁, h1⟩
    rcases hF with ⟨β₂, hβ₂, h2⟩
    rw [elemToNat_mem_SStage] at h1 h2
    simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
    exact Set.disjoint_left.1 (rankPair_mono_and_disjoint α).2 ⟨β₁, hβ₁, h1⟩ ⟨β₂, hβ₂, h2⟩
  have hO_eq : oracleOf X = OLt α := by
    funext x
    dsimp [oracleOf, OLt]
    have hT : (true, x) ∈ X ↔ x ∈ PLt α := by
      constructor
      · rintro ⟨β, hβ, hx⟩
        rw [elemToNat_mem_SStage] at hx
        exact ⟨β, hβ, hx⟩
      · rintro ⟨β, hβ, hx⟩
        exact ⟨β, hβ, (elemToNat_mem_SStage true x β).2 hx⟩
    have hF : (false, x) ∈ X ↔ x ∈ NLt α := by
      constructor
      · rintro ⟨β, hβ, hx⟩
        rw [elemToNat_mem_SStage] at hx
        exact ⟨β, hβ, hx⟩
      · rintro ⟨β, hβ, hx⟩
        exact ⟨β, hβ, (elemToNat_mem_SStage false x β).2 hx⟩
    by_cases h1 : x ∈ PLt α
    · simp only [if_pos h1, if_pos (hT.2 h1)]
    · by_cases h2 : x ∈ NLt α
      · simp only [if_neg h1, if_neg (fun h => h1 (hT.1 h)), if_pos h2, if_pos (hF.2 h2)]
      · simp only [if_neg h1, if_neg (fun h => h1 (hT.1 h)),
          if_neg h2, if_neg (fun h => h2 (hF.1 h))]
  have hSyn_true : bNat = 1 → (u ∈ Psi (SLt α) ↔ ∃ n, evalN (OLt α) n t = .halted .I) := by
    intro hb1
    have hbne : bNat ≠ 0 := by omega
    constructor
    · intro hu
      rcases hu 0 with ⟨w, qs, hsyn, hqs⟩
      dsimp [SynNat] at hsyn
      change (if bNat ≠ 0 then _ else _) = some qs at hsyn
      rw [if_pos hbne] at hsyn
      set m := (Nat.unpair w).1
      set ans := decodeBoolList (Nat.unpair w).2
      have hfwd := runTraceFwd_eq_runTrace m t ans []
      rw [htCode] at hfwd
      dsimp [runTraceFwd] at hsyn
      rw [hfwd] at hsyn
      cases hrun : runTrace m t ans with
      | none => rw [hrun] at hsyn; simp at hsyn
      | some p =>
        rcases p with ⟨st, qs0⟩
        rw [hrun] at hsyn
        cases st with
        | running v => simp at hsyn
        | stuck => simp at hsyn
        | halted v =>
          by_cases hv : treeToNat v = 2
          · have hvI : v = .I := by
              rw [← natToTree_treeToNat v, hv]; simp [natToTree]
            subst hvI
            simp only [hv] at hsyn
            injection hsyn with hqseq
            subst hqseq
            refine ⟨m, ?_⟩
            rw [← hO_eq]
            refine (evalN_iff_runTrace hdisj_X m t (.halted .I) EvalState.noConfusion).2 ?_
            refine ⟨ans, qs0, hrun, fun q hq => ?_⟩
            apply hqs (elemToNat q)
            rw [List.append_nil]
            exact List.mem_reverse.2 (List.mem_map.2 ⟨q, hq, rfl⟩)
          · simp [hv] at hsyn
    · rintro ⟨m, hm⟩
      rw [← hO_eq] at hm
      obtain ⟨ans, qs0, hrun, hqs0⟩ :=
        (evalN_iff_runTrace hdisj_X m t (.halted .I) EvalState.noConfusion).1 hm
      intro _k
      refine ⟨Nat.pair m (Encodable.encode ans), (qs0.map elemToNat).reverse, ?_, ?_⟩
      · dsimp [SynNat]
        change (if bNat ≠ 0 then _ else _) = _
        rw [if_pos hbne, Nat.unpair_pair]
        have hdec : decodeBoolList (Encodable.encode ans) = ans := by
          simp [decodeBoolList, Encodable.encodek]
        rw [hdec]
        dsimp [runTraceFwd]
        have hfwd := runTraceFwd_eq_runTrace m t ans []
        rw [htCode] at hfwd
        rw [hfwd, hrun]
        simp [treeToNat]
      · intro q hq
        simp only [List.mem_reverse, List.mem_map] at hq
        rcases hq with ⟨e, he, rfl⟩
        exact hqs0 e he
  have hSyn_false : bNat = 0 → (u ∈ Psi (SLt α) ↔
      (∀ k, evalN (OLt α) k t ≠ .stuck) ∧ ¬ ∃ k, evalN (OLt α) k t = .halted .I) := by
    intro hb0
    have hbne : ¬ (bNat ≠ 0) := by omega
    constructor
    · intro hu
      have hall : ∀ k, evalN (OLt α) k t ≠ .stuck ∧ evalN (OLt α) k t ≠ .halted .I := by
        intro k
        rcases hu k with ⟨w, qs, hsyn, hqs⟩
        dsimp [SynNat] at hsyn
        change (if bNat ≠ 0 then _ else _) = some qs at hsyn
        rw [if_neg hbne] at hsyn
        set ans := decodeBoolList w
        dsimp [runTraceFwd] at hsyn
        have hfwd := runTraceFwd_eq_runTrace k t ans []
        rw [htCode] at hfwd
        rw [hfwd] at hsyn
        cases hrun : runTrace k t ans with
        | none => rw [hrun] at hsyn; simp at hsyn
        | some p =>
          rcases p with ⟨st, qs0⟩
          rw [hrun] at hsyn
          cases st with
          | stuck => simp at hsyn
          | running v =>
            simp only at hsyn
            injection hsyn with hqseq
            subst hqseq
            have hev : evalN (OLt α) k t = .running v := by
              rw [← hO_eq]
              refine (evalN_iff_runTrace hdisj_X k t (.running v) EvalState.noConfusion).2 ?_
              refine ⟨ans, qs0, hrun, fun q hq => ?_⟩
              apply hqs (elemToNat q)
              rw [List.append_nil]
              exact List.mem_reverse.2 (List.mem_map.2 ⟨q, hq, rfl⟩)
            rw [hev]
            exact ⟨EvalState.noConfusion, EvalState.noConfusion⟩
          | halted v =>
            by_cases hv : treeToNat v = 2
            · simp [hv] at hsyn
            · have hvne : v ≠ .I := fun h => hv (by subst h; rfl)
              have hqseq : (qs0.map elemToNat).reverse = qs := by
                simp [hv] at hsyn
                exact hsyn
              have hev : evalN (OLt α) k t = .halted v := by
                rw [← hO_eq]
                refine (evalN_iff_runTrace hdisj_X k t (.halted v) EvalState.noConfusion).2 ?_
                refine ⟨ans, qs0, hrun, fun q hq => ?_⟩
                apply hqs (elemToNat q)
                rw [← hqseq]
                exact List.mem_reverse.2 (List.mem_map.2 ⟨q, hq, rfl⟩)
              rw [hev]
              exact ⟨EvalState.noConfusion, fun h => hvne (EvalState.halted.inj h)⟩
      exact ⟨fun k => (hall k).1, fun ⟨k, hk⟩ => (hall k).2 hk⟩
    · rintro ⟨hns, hnh⟩ k
      set st := evalN (OLt α) k t
      have hst_ns : st ≠ .stuck := hns k
      have hst_nh : st ≠ .halted .I := fun h => hnh ⟨k, h⟩
      have hev : evalN (oracleOf X) k t = st := by rw [hO_eq]
      obtain ⟨ans, qs0, hrun, hqs0⟩ := (evalN_iff_runTrace hdisj_X k t st hst_ns).1 hev
      refine ⟨Encodable.encode ans, (qs0.map elemToNat).reverse, ?_, ?_⟩
      · dsimp [SynNat]
        change (if bNat ≠ 0 then _ else _) = _
        rw [if_neg hbne]
        have hdec : decodeBoolList (Encodable.encode ans) = ans := by
          simp [decodeBoolList, Encodable.encodek]
        rw [hdec]
        dsimp [runTraceFwd]
        have hfwd := runTraceFwd_eq_runTrace k t ans []
        rw [htCode] at hfwd
        rw [hfwd, hrun]
        cases hst_eq : st with
        | stuck => exact (hst_ns hst_eq).elim
        | running v => simp
        | halted v =>
          have hvne : treeToNat v ≠ 2 := by
            intro hv2
            apply hst_nh
            rw [hst_eq]
            congr 1
            rw [← natToTree_treeToNat v, hv2]; simp [natToTree]
          simp [hvne]
      · intro q hq
        simp only [List.mem_reverse, List.mem_map] at hq
        rcases hq with ⟨e, he, rfl⟩
        exact hqs0 e he
  by_cases hb1 : bNat = 1
  · rw [hSyn_true hb1]
    dsimp [SStage]
    change (bNat ≤ 1 ∧ if bNat = 1 then t ∈ PSet α else t ∈ NSet α) ↔ _
    rw [if_pos hb1, PSet_def]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  · have hb0 : bNat = 0 := by omega
    rw [hSyn_false hb0]
    dsimp [SStage]
    change (bNat ≤ 1 ∧ if bNat = 1 then t ∈ PSet α else t ∈ NSet α) ↔ _
    rw [if_neg hb1, NSet_def]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- Restrict `Psi` to valid codes `(Nat.unpair u).1 ≤ 1` so `SStage α = PsiV (SLt α)`. -/
def SynV (u k w : ℕ) : Option (List ℕ) :=
  if (Nat.unpair u).1 ≤ 1 then SynNat u k w else none

lemma primrec_SynV : Primrec (fun p : (ℕ × ℕ) × ℕ => SynV p.1.1 p.1.2 p.2) :=
  Primrec.ite
    (Primrec.nat_le.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const 1))
    primrec_SynNat (Primrec.const none)

def PsiV (X : Set ℕ) : Set ℕ :=
  {u | ∀ k : ℕ, ∃ (w : ℕ) (qs : List ℕ), SynV u k w = some qs ∧ ∀ q ∈ qs, q ∈ X}

lemma PsiV_mono {X Y : Set ℕ} (h : X ⊆ Y) : PsiV X ⊆ PsiV Y := by
  intro u hu k
  rcases hu k with ⟨w, qs, hsyn, hqs⟩
  exact ⟨w, qs, hsyn, fun q hq => h (hqs q hq)⟩

lemma SStage_eq_PsiV_SLt (α : Ordinal.{0}) : SStage α = PsiV (SLt α) := by
  ext u
  by_cases hu1 : (Nat.unpair u).1 ≤ 1
  · have h1 := SStage_eq_Psi_SLt α u hu1
    have h2 : u ∈ PsiV (SLt α) ↔ u ∈ Psi (SLt α) := by
      simp [PsiV, Psi, SynV, hu1]
    exact h1.trans h2.symm
  · constructor
    · intro hu; exact (hu1 hu.1).elim
    · intro hu
      rcases hu 0 with ⟨w, qs, hsyn, _⟩
      simp [SynV, hu1] at hsyn

lemma SStage_mem_of_stageRank {u : ℕ} (hu : u ∈ SInf) : u ∈ SStage (stageRank u) :=
  csInf_mem hu

lemma stageRank_le {u : ℕ} {α : Ordinal.{0}} (h : u ∈ SStage α) : stageRank u ≤ α :=
  csInf_le' h

lemma mem_SStage_iff_stageRank_le {u : ℕ} (α : Ordinal.{0}) :
    u ∈ SStage α ↔ u ∈ SInf ∧ stageRank u ≤ α := by
  constructor
  · intro h; exact ⟨⟨α, h⟩, stageRank_le h⟩
  · rintro ⟨hu, hle⟩; exact SStage_mono hle (SStage_mem_of_stageRank hu)

lemma mem_SLt_iff_stageRank_lt {u : ℕ} (α : Ordinal.{0}) :
    u ∈ SLt α ↔ u ∈ SInf ∧ stageRank u < α := by
  constructor
  · rintro ⟨β, hβα, hβ⟩
    exact ⟨⟨β, hβ⟩, lt_of_le_of_lt (stageRank_le hβ) hβα⟩
  · rintro ⟨hu, hlt⟩
    exact ⟨stageRank u, hlt, SStage_mem_of_stageRank hu⟩

lemma SInf_least {X : Set ℕ} (hX : PsiV X ⊆ X) : SInf ⊆ X := by
  rintro u ⟨α, hu⟩
  revert u
  induction α using Ordinal.lt_wf.induction with
  | h α ih =>
    intro u hu
    rw [SStage_eq_PsiV_SLt] at hu
    apply hX
    refine PsiV_mono ?_ hu
    rintro q ⟨β, hβα, hqβ⟩
    exact ih β hβα hqβ

lemma SInf_eq_PsiV_SInf : SInf = PsiV SInf := by
  apply Set.Subset.antisymm
  · rintro u ⟨α, hu⟩
    rw [SStage_eq_PsiV_SLt] at hu
    refine PsiV_mono ?_ hu
    rintro q ⟨β, _, hq⟩
    exact ⟨β, hq⟩
  · intro u hu
    have hbound : ∀ k, ∃ β : Ordinal.{0}, ∃ w qs,
        SynV u k w = some qs ∧ ∀ q ∈ qs, q ∈ SStage β := by
      intro k
      rcases hu k with ⟨w, qs, hsyn, hqs⟩
      let β := qs.foldl (fun acc q => max acc (stageRank q)) 0
      have hle_β : ∀ q ∈ qs, stageRank q ≤ β := by
        have hgen : ∀ (l : List ℕ) (init : Ordinal.{0}),
            init ≤ l.foldl (fun acc q => max acc (stageRank q)) init ∧
            ∀ q ∈ l, stageRank q ≤ l.foldl (fun acc q => max acc (stageRank q)) init := by
          intro l
          induction l with
          | nil => intro init; exact ⟨le_rfl, by simp⟩
          | cons a t ih =>
            intro init
            have hstep := ih (max init (stageRank a))
            refine ⟨le_trans (le_max_left _ _) hstep.1, ?_⟩
            intro q hq
            rcases List.mem_cons.1 hq with rfl | hqt
            · exact le_trans (le_max_right _ _) hstep.1
            · exact hstep.2 q hqt
        exact (hgen qs 0).2
      refine ⟨β, w, qs, hsyn, fun q hq => ?_⟩
      exact (mem_SStage_iff_stageRank_le β).2 ⟨hqs q hq, hle_β q hq⟩
    choose fβ hfβ using hbound
    let γ : Ordinal.{0} := (⨆ k : ℕ, fβ k) + 1
    refine ⟨γ, ?_⟩
    rw [SStage_eq_PsiV_SLt]
    intro k
    rcases hfβ k with ⟨w, qs, hsyn, hqs⟩
    refine ⟨w, qs, hsyn, fun q hq => ⟨fβ k, ?_, hqs q hq⟩⟩
    exact lt_of_le_of_lt (le_ciSup Ordinal.bddAbove_of_small k) (Order.lt_succ _)

lemma stageRank_no_gaps {u : ℕ} (hu : u ∈ SInf) {β : Ordinal.{0}} (hβ : β < stageRank u) :
    ∃ a ∈ SInf, stageRank a = β := by
  by_contra hnone
  have hsub : PsiV (SLt β) ⊆ SLt β := by
    rw [← SStage_eq_PsiV_SLt]
    intro a ha
    have hle : stageRank a ≤ β := stageRank_le ha
    have hne : stageRank a ≠ β := fun heq => hnone ⟨a, ⟨β, ha⟩, heq⟩
    exact (mem_SLt_iff_stageRank_lt β).2 ⟨(⟨β, ha⟩ : a ∈ SInf), lt_of_le_of_ne hle hne⟩
  have hinf : SInf ⊆ SLt β := SInf_least hsub
  have hu_lt := (mem_SLt_iff_stageRank_lt β).1 (hinf hu)
  exact not_lt_of_gt hβ hu_lt.2

lemma properRank_eq_stageRank {t : Tree} (ht : IsWellFounded t) :
    ∃ b : Bool, elemToNat (b, t) ∈ SInf ∧ stageRank (elemToNat (b, t)) = properRank t := by
  have hmem : HasRank (properRank t) t := csInf_mem ht
  rcases hmem with hP | hN
  · refine ⟨true, ⟨properRank t, (elemToNat_mem_SStage true t _).2 hP⟩, ?_⟩
    apply le_antisymm
    · exact stageRank_le ((elemToNat_mem_SStage true t _).2 hP)
    · apply csInf_le'
      have hs := SStage_mem_of_stageRank ⟨properRank t, (elemToNat_mem_SStage true t _).2 hP⟩
      rw [elemToNat_mem_SStage] at hs
      exact Or.inl hs
  · refine ⟨false, ⟨properRank t, (elemToNat_mem_SStage false t _).2 hN⟩, ?_⟩
    apply le_antisymm
    · exact stageRank_le ((elemToNat_mem_SStage false t _).2 hN)
    · apply csInf_le'
      have hs := SStage_mem_of_stageRank ⟨properRank t, (elemToNat_mem_SStage false t _).2 hN⟩
      rw [elemToNat_mem_SStage] at hs
      exact Or.inr hs

/-! ### Moschovakis Stage Comparison Theorem (`leStar` and `ltStar`) -/

def leStar (u v : ℕ) : Prop :=
  u ∈ SInf ∧ (v ∉ SInf ∨ stageRank u ≤ stageRank v)

def ltStar (u v : ℕ) : Prop :=
  u ∈ SInf ∧ (v ∉ SInf ∨ stageRank u < stageRank v)

def GammaLe (Rlt : ℕ → ℕ → Prop) (u v : ℕ) : Prop :=
  ∀ k : ℕ, ∃ (w : ℕ) (qs : List ℕ), SynV u k w = some qs ∧ ∀ q ∈ qs, Rlt q v

def GammaLt (Rle : ℕ → ℕ → Prop) (u v : ℕ) : Prop :=
  Rle u u ∧ ∃ k : ℕ, ∀ (w : ℕ) (qs : List ℕ), SynV v k w = some qs → ∃ q ∈ qs, Rle u q

def IsPreFixed (Rle Rlt : ℕ → ℕ → Prop) : Prop :=
  (∀ u v, GammaLe Rlt u v → Rle u v) ∧ (∀ u v, GammaLt Rle u v → Rlt u v)

def RleInf (u v : ℕ) : Prop :=
  ∀ Rle Rlt, IsPreFixed Rle Rlt → Rle u v

def RltInf (u v : ℕ) : Prop :=
  ∀ Rle Rlt, IsPreFixed Rle Rlt → Rlt u v

lemma isPreFixed_RInf : IsPreFixed RleInf RltInf := by
  constructor
  · intro u v h Rle Rlt hpf
    apply hpf.1
    intro k
    rcases h k with ⟨w, qs, hsyn, hqs⟩
    exact ⟨w, qs, hsyn, fun q hq => hqs q hq Rle Rlt hpf⟩
  · intro u v ⟨huu, k, hk⟩ Rle Rlt hpf
    apply hpf.2
    refine ⟨huu Rle Rlt hpf, k, fun w qs hsyn => ?_⟩
    rcases hk w qs hsyn with ⟨q, hq, hle⟩
    exact ⟨q, hq, hle Rle Rlt hpf⟩

lemma isPreFixed_star : IsPreFixed leStar ltStar := by
  constructor
  · intro u v h
    have hu_inf : u ∈ SInf := by
      rw [SInf_eq_PsiV_SInf]
      intro k
      rcases h k with ⟨w, qs, hsyn, hqs⟩
      exact ⟨w, qs, hsyn, fun q hq => (hqs q hq).1⟩
    refine ⟨hu_inf, ?_⟩
    by_cases hv : v ∈ SInf
    · right
      have hu_stage : u ∈ SStage (stageRank v) := by
        rw [SStage_eq_PsiV_SLt]
        intro k
        rcases h k with ⟨w, qs, hsyn, hqs⟩
        refine ⟨w, qs, hsyn, fun q hq => ?_⟩
        have hqv := hqs q hq
        refine (mem_SLt_iff_stageRank_lt (stageRank v)).2 ⟨hqv.1, ?_⟩
        rcases hqv.2 with hvnot | hlt
        · exact (hvnot hv).elim
        · exact hlt
      exact stageRank_le hu_stage
    · exact Or.inl hv
  · intro u v ⟨huu, k, hk⟩
    have hu_inf : u ∈ SInf := huu.1
    refine ⟨hu_inf, ?_⟩
    by_cases hv : v ∈ SInf
    · right
      by_contra hnotlt
      have hvle : stageRank v ≤ stageRank u := not_lt.1 hnotlt
      have hv_stage : v ∈ SStage (stageRank u) :=
        (mem_SStage_iff_stageRank_le (stageRank u)).2 ⟨hv, hvle⟩
      rw [SStage_eq_PsiV_SLt] at hv_stage
      rcases hv_stage k with ⟨w, qs, hsyn, hqs⟩
      rcases hk w qs hsyn with ⟨q, hq, huq⟩
      have hqlt := (mem_SLt_iff_stageRank_lt (stageRank u)).1 (hqs q hq)
      rcases huq.2 with hqnot | huleq
      · exact hqnot hqlt.1
      · exact not_lt_of_ge huleq hqlt.2
    · exact Or.inl hv

lemma RInf_le_star (u v : ℕ) : RleInf u v → leStar u v :=
  fun h => h leStar ltStar isPreFixed_star

lemma RInf_lt_star (u v : ℕ) : RltInf u v → ltStar u v :=
  fun h => h leStar ltStar isPreFixed_star

lemma star_subset_RInf :
    ∀ α : Ordinal.{0}, ∀ u ∈ SStage α,
      (∀ v, (v ∉ SInf ∨ stageRank u ≤ stageRank v) → RleInf u v) ∧
      (∀ v, (v ∉ SInf ∨ stageRank u < stageRank v) → RltInf u v) := by
  intro α
  induction α using Ordinal.lt_wf.induction with
  | h α ih =>
    intro u hu
    have hu_inf : u ∈ SInf := ⟨α, hu⟩
    have hle_u : ∀ v, (v ∉ SInf ∨ stageRank u ≤ stageRank v) → RleInf u v := by
      intro v hv
      apply isPreFixed_RInf.1
      have hu_exact : u ∈ SStage (stageRank u) := SStage_mem_of_stageRank hu_inf
      rw [SStage_eq_PsiV_SLt] at hu_exact
      intro k
      rcases hu_exact k with ⟨w, qs, hsyn, hqs⟩
      refine ⟨w, qs, hsyn, fun q hq => ?_⟩
      have hqlt := (mem_SLt_iff_stageRank_lt (stageRank u)).1 (hqs q hq)
      have hqα : stageRank q < α := lt_of_lt_of_le hqlt.2 (stageRank_le hu)
      refine (ih (stageRank q) hqα q (SStage_mem_of_stageRank hqlt.1)).2 v ?_
      rcases hv with hvnot | huv
      · exact Or.inl hvnot
      · exact Or.inr (lt_of_lt_of_le hqlt.2 huv)
    refine ⟨hle_u, ?_⟩
    intro v hv
    apply isPreFixed_RInf.2
    refine ⟨hle_u u (Or.inr le_rfl), ?_⟩
    have hv_not : v ∉ SStage (stageRank u) := by
      intro hv_mem
      have h := (mem_SStage_iff_stageRank_le (stageRank u)).1 hv_mem
      rcases hv with hvnot | huv
      · exact hvnot h.1
      · exact not_lt_of_ge h.2 huv
    rw [SStage_eq_PsiV_SLt] at hv_not
    dsimp [PsiV] at hv_not
    push Not at hv_not
    rcases hv_not with ⟨k, hk⟩
    refine ⟨k, fun w qs hsyn => ?_⟩
    rcases hk w qs hsyn with ⟨q, hq, hqnot⟩
    refine ⟨q, hq, hle_u q ?_⟩
    by_cases hqinf : q ∈ SInf
    · right
      by_contra hnotle
      exact hqnot ((mem_SLt_iff_stageRank_lt (stageRank u)).2 ⟨hqinf, not_le.1 hnotle⟩)
    · exact Or.inl hqinf

lemma leStar_iff_RleInf (u v : ℕ) : leStar u v ↔ RleInf u v := by
  constructor
  · rintro ⟨⟨α, hu⟩, hv⟩
    exact (star_subset_RInf α u hu).1 v hv
  · exact RInf_le_star u v

lemma ltStar_iff_RltInf (u v : ℕ) : ltStar u v ↔ RltInf u v := by
  constructor
  · rintro ⟨⟨α, hu⟩, hv⟩
    exact (star_subset_RInf α u hu).2 v hv
  · exact RInf_lt_star u v

end OMA.P_mo_182718


/-! ### Section 4: Σ¹₁ Skolemization, computable well-founded tree `Tree_y`, and Kleene–Brouwer -/

namespace OMA.P_mo_182718

open OMA.S_mo_182718

/-! #### Bounded-quantifier primitive-recursive combinators -/

lemma primrec_list_range : Primrec List.range := by
  have hg : Primrec (fun _ : Unit => ([] : List ℕ)) := Primrec.const []
  have hh : Primrec₂ (fun (_ : Unit) (q : ℕ × List ℕ) => q.2 ++ [q.1]) :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))
  have h := (Primrec.nat_rec hg hh).comp (Primrec.const ()) Primrec.id
  refine h.of_eq fun n => ?_
  dsimp only [id]
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only
    rw [ih, List.range_succ]

def listAll (l : List ℕ) (p : ℕ → Bool) : Bool :=
  l.foldl (fun acc x => acc && p x) true

def listAny (l : List ℕ) (p : ℕ → Bool) : Bool :=
  l.foldl (fun acc x => acc || p x) false

def forallLt (n : ℕ) (p : ℕ → Bool) : Bool :=
  listAll (List.range n) p

lemma listAll_foldl_eq (l : List ℕ) (p : ℕ → Bool) (init : Bool) :
    l.foldl (fun acc x => acc && p x) init = true ↔ init = true ∧ ∀ x ∈ l, p x = true := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hi, ha⟩, ht⟩
      refine ⟨hi, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hxt
      · exact ha
      · exact ht x hxt
    · rintro ⟨hi, hall⟩
      exact ⟨⟨hi, hall a (List.mem_cons_self ..)⟩, fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩

lemma listAll_eq_true (l : List ℕ) (p : ℕ → Bool) :
    listAll l p = true ↔ ∀ x ∈ l, p x = true := by
  simpa [listAll] using listAll_foldl_eq l p true

lemma listAny_foldl_eq (l : List ℕ) (p : ℕ → Bool) (init : Bool) :
    l.foldl (fun acc x => acc || p x) init = true ↔ init = true ∨ ∃ x ∈ l, p x = true := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, ih, Bool.or_eq_true]
    constructor
    · rintro ((hi | ha) | ⟨x, hxt, hx⟩)
      · exact Or.inl hi
      · exact Or.inr ⟨a, List.mem_cons_self .., ha⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hxt, hx⟩
    · rintro (hi | ⟨x, hx, hpx⟩)
      · exact Or.inl (Or.inl hi)
      · rcases List.mem_cons.1 hx with rfl | hxt
        · exact Or.inl (Or.inr hpx)
        · exact Or.inr ⟨x, hxt, hpx⟩

lemma listAny_eq_true (l : List ℕ) (p : ℕ → Bool) :
    listAny l p = true ↔ ∃ x ∈ l, p x = true := by
  simpa [listAny] using listAny_foldl_eq l p false

lemma forallLt_eq_true (n : ℕ) (p : ℕ → Bool) :
    forallLt n p = true ↔ ∀ i < n, p i = true := by
  simp [forallLt, listAll_eq_true, List.mem_range]

lemma primrec_listAll {α : Type} [Primcodable α] {f : α → List ℕ} {p : α → ℕ → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec (fun a => listAll (f a) (p a)) := by
  have hh : Primrec₂ (fun (a : α) (q : Bool × ℕ) => q.1 && p a q.2) :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl hf (Primrec.const true) hh

lemma primrec_listAny {α : Type} [Primcodable α] {f : α → List ℕ} {p : α → ℕ → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec (fun a => listAny (f a) (p a)) := by
  have hh : Primrec₂ (fun (a : α) (q : Bool × ℕ) => q.1 || p a q.2) :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  exact Primrec.list_foldl hf (Primrec.const false) hh

lemma primrec_forallLt {α : Type} [Primcodable α] {f : α → ℕ} {p : α → ℕ → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec (fun a => forallLt (f a) (p a)) :=
  primrec_listAll (primrec_list_range.comp hf) hp

/-! #### Σ¹₁ witness encoding for `¬ leStar b a` -/

def getRle (c : ℕ) : Bool := decide ((Nat.unpair c).1 % 2 = 1)
def getRlt (c : ℕ) : Bool := decide ((Nat.unpair (Nat.unpair c).2).1 % 2 = 1)
def getK1 (c : ℕ) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair c).2).2).1
def getTS2 (c : ℕ) : ℕ := (Nat.unpair (Nat.unpair (Nat.unpair c).2).2).2

def packEntry (rle rlt : Bool) (k1 ts2 : ℕ) : ℕ :=
  Nat.pair (if rle then 1 else 0)
    (Nat.pair (if rlt then 1 else 0) (Nat.pair k1 ts2))

lemma getRle_pack (rle rlt : Bool) (k1 ts2 : ℕ) :
    getRle (packEntry rle rlt k1 ts2) = rle := by
  cases rle <;> simp [getRle, packEntry, Nat.unpair_pair]

lemma getRlt_pack (rle rlt : Bool) (k1 ts2 : ℕ) :
    getRlt (packEntry rle rlt k1 ts2) = rlt := by
  cases rlt <;> simp [getRlt, packEntry, Nat.unpair_pair]

lemma getK1_pack (rle rlt : Bool) (k1 ts2 : ℕ) :
    getK1 (packEntry rle rlt k1 ts2) = k1 := by
  simp [getK1, packEntry, Nat.unpair_pair]

lemma getTS2_pack (rle rlt : Bool) (k1 ts2 : ℕ) :
    getTS2 (packEntry rle rlt k1 ts2) = ts2 := by
  simp [getTS2, packEntry, Nat.unpair_pair]

lemma primrec_getRle : Primrec getRle :=
  Primrec.ite (Primrec.eq.comp
    (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 2))
    (Primrec.const 1)) (Primrec.const true) (Primrec.const false) |>.of_eq fun c => by
      dsimp [getRle]; split_ifs with h <;> simp [h]

lemma primrec_getRlt : Primrec getRlt :=
  Primrec.ite (Primrec.eq.comp
    (Primrec.nat_mod.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
      (Primrec.const 2))
    (Primrec.const 1)) (Primrec.const true) (Primrec.const false) |>.of_eq fun c => by
      dsimp [getRlt]; split_ifs with h <;> simp [h]

lemma primrec_getK1 : Primrec getK1 :=
  Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.snd.comp Primrec.unpair))))

lemma primrec_getTS2 : Primrec getTS2 :=
  Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp
    (Primrec.snd.comp Primrec.unpair))))

def getNat (s : List ℕ) (i : ℕ) : ℕ := (s[i]?).getD 0

lemma primrec_getNat : Primrec₂ getNat := by
  have h := Primrec.option_casesOn
    (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const 0)
    (Primrec₂.right : Primrec₂ (fun (_ : List ℕ × ℕ) (x : ℕ) => x))
  exact h.of_eq fun ⟨s, i⟩ => by dsimp [getNat]; cases s[i]? <;> rfl

def pairIdx (u v : ℕ) : ℕ := Nat.pair u v
def tripleIdx (u v k : ℕ) : ℕ := Nat.pair u (Nat.pair v k)

def checkCond0 (a b : ℕ) (s : List ℕ) : Bool :=
  match s[pairIdx b a]? with
  | none => true
  | some c => !(getRle c)

def checkCond1One (s : List ℕ) (u v w : ℕ) : Bool :=
  if pairIdx u v < s.length then
    let cuv := getNat s (pairIdx u v)
    if getRle cuv then true
    else
      match SynV u (getK1 cuv) w with
      | none => true
      | some qs =>
          if listAll qs (fun q => decide (pairIdx q v < s.length)) then
            listAny qs (fun q => !(getRlt (getNat s (pairIdx q v))))
          else true
  else true

def checkCond2One (s : List ℕ) (u v k : ℕ) : Bool :=
  if pairIdx u u < s.length ∧ pairIdx u v < s.length ∧ tripleIdx u v k < s.length then
    let cuu := getNat s (pairIdx u u)
    let cuv := getNat s (pairIdx u v)
    let cuvk := getNat s (tripleIdx u v k)
    if getRle cuu && !(getRlt cuv) then
      match SynV v k (getTS2 cuvk) with
      | none => false
      | some qs =>
          listAll qs (fun q =>
            !(decide (pairIdx u q < s.length)) || !(getRle (getNat s (pairIdx u q))))
    else true
  else true

def validPrefix (a b : ℕ) (s : List ℕ) : Bool :=
  checkCond0 a b s &&
  forallLt s.length (fun u => forallLt s.length (fun v =>
    forallLt s.length (fun w => checkCond1One s u v w))) &&
  forallLt s.length (fun u => forallLt s.length (fun v =>
    forallLt s.length (fun k => checkCond2One s u v k)))

lemma primrec_checkCond0 : Primrec (fun p : (ℕ × ℕ) × List ℕ => checkCond0 p.1.1 p.1.2 p.2) := by
  have hget : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.2[pairIdx p.1.2 p.1.1]?) :=
    Primrec.list_getElem?.comp Primrec.snd
      (primrec_natPair.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
  have hf : Primrec₂ (fun (_ : (ℕ × ℕ) × List ℕ) (c : ℕ) => !(getRle c)) :=
    Primrec.not.comp (primrec_getRle.comp Primrec.snd)
  have h := Primrec.option_casesOn hget (Primrec.const true) hf
  refine h.of_eq fun ⟨⟨a, b⟩, s⟩ => ?_
  dsimp [checkCond0]
  cases s[pairIdx b a]? <;> rfl

lemma primrec_checkCond1One :
    Primrec (fun p : ((List ℕ × ℕ) × ℕ) × ℕ => checkCond1One p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let A := ((List ℕ × ℕ) × ℕ) × ℕ
  have hs : Primrec (fun p : A => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hu : Primrec (fun p : A => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hv : Primrec (fun p : A => p.1.2) := Primrec.snd.comp Primrec.fst
  have hw : Primrec (fun p : A => p.2) := Primrec.snd
  have hlen : Primrec (fun p : A => p.1.1.1.length) := Primrec.list_length.comp hs
  have hpuv : Primrec (fun p : A => pairIdx p.1.1.2 p.1.2) := primrec_natPair.comp hu hv
  have hcuv : Primrec (fun p : A => getNat p.1.1.1 (pairIdx p.1.1.2 p.1.2)) :=
    primrec_getNat.comp hs hpuv
  have hsyn : Primrec (fun p : A =>
      SynV p.1.1.2 (getK1 (getNat p.1.1.1 (pairIdx p.1.1.2 p.1.2))) p.2) :=
    primrec_SynV.comp (Primrec.pair (Primrec.pair hu (primrec_getK1.comp hcuv)) hw)
  have hall_bound : Primrec₂ (fun (z : A × List ℕ) (q : ℕ) =>
      decide (pairIdx q z.1.1.2 < z.1.1.1.1.length)) := by
    have hA : Primrec (fun y : (A × List ℕ) × ℕ => y.1.1) := Primrec.fst.comp Primrec.fst
    have hlt := Primrec.nat_lt.comp (primrec_natPair.comp Primrec.snd (hv.comp hA)) (hlen.comp hA)
    exact (Primrec.ite hlt (Primrec.const true) (Primrec.const false)).of_eq fun ⟨z, q⟩ => by
      split_ifs with h <;> simp [h, pairIdx]
  have hany_fn : Primrec₂ (fun (z : A × List ℕ) (q : ℕ) =>
      !(getRlt (getNat z.1.1.1.1 (pairIdx q z.1.1.2)))) := by
    have hA : Primrec (fun y : (A × List ℕ) × ℕ => y.1.1) := Primrec.fst.comp Primrec.fst
    exact Primrec.not.comp (primrec_getRlt.comp (primrec_getNat.comp
      (hs.comp hA) (primrec_natPair.comp Primrec.snd (hv.comp hA))))
  have hqs_body0 := Primrec.ite
    (Primrec.eq.comp (primrec_listAll Primrec.snd hall_bound) (Primrec.const true))
    (primrec_listAny Primrec.snd hany_fn)
    (Primrec.const true)
  have hqs_body : Primrec₂ (fun (p : A) (qs : List ℕ) =>
      if listAll qs (fun q => decide (pairIdx q p.1.2 < p.1.1.1.length)) = true then
        listAny qs (fun q => !(getRlt (getNat p.1.1.1 (pairIdx q p.1.2))))
      else true) := hqs_body0
  have hsyn_case := Primrec.option_casesOn hsyn (Primrec.const true) hqs_body
  have hrle_case := Primrec.ite
    (Primrec.eq.comp (primrec_getRle.comp hcuv) (Primrec.const true))
    (Primrec.const true) hsyn_case
  have hfinal := Primrec.ite (Primrec.nat_lt.comp hpuv hlen) hrle_case (Primrec.const true)
  refine hfinal.of_eq fun ⟨⟨⟨s, u⟩, v⟩, w⟩ => ?_
  dsimp [checkCond1One]
  split_ifs with h1 h2
  · rfl
  · cases SynV u (getK1 (getNat s (pairIdx u v))) w <;> rfl
  · rfl

lemma primrec_checkCond2One :
    Primrec (fun p : ((List ℕ × ℕ) × ℕ) × ℕ => checkCond2One p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let A := ((List ℕ × ℕ) × ℕ) × ℕ
  have hs : Primrec (fun p : A => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hu : Primrec (fun p : A => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hv : Primrec (fun p : A => p.1.2) := Primrec.snd.comp Primrec.fst
  have hk : Primrec (fun p : A => p.2) := Primrec.snd
  have hlen : Primrec (fun p : A => p.1.1.1.length) := Primrec.list_length.comp hs
  have hpuu : Primrec (fun p : A => pairIdx p.1.1.2 p.1.1.2) := primrec_natPair.comp hu hu
  have hpuv : Primrec (fun p : A => pairIdx p.1.1.2 p.1.2) := primrec_natPair.comp hu hv
  have hpuvk : Primrec (fun p : A => tripleIdx p.1.1.2 p.1.2 p.2) :=
    primrec_natPair.comp hu (primrec_natPair.comp hv hk)
  have hcuu : Primrec (fun p : A => getNat p.1.1.1 (pairIdx p.1.1.2 p.1.1.2)) :=
    primrec_getNat.comp hs hpuu
  have hcuv : Primrec (fun p : A => getNat p.1.1.1 (pairIdx p.1.1.2 p.1.2)) :=
    primrec_getNat.comp hs hpuv
  have hcuvk : Primrec (fun p : A => getNat p.1.1.1 (tripleIdx p.1.1.2 p.1.2 p.2)) :=
    primrec_getNat.comp hs hpuvk
  have hsyn : Primrec (fun p : A =>
      SynV p.1.2 p.2 (getTS2 (getNat p.1.1.1 (tripleIdx p.1.1.2 p.1.2 p.2)))) :=
    primrec_SynV.comp (Primrec.pair (Primrec.pair hv hk) (primrec_getTS2.comp hcuvk))
  have hqs_fn : Primrec₂ (fun (z : A × List ℕ) (q : ℕ) =>
      !(decide (pairIdx z.1.1.1.2 q < z.1.1.1.1.length)) ||
      !(getRle (getNat z.1.1.1.1 (pairIdx z.1.1.1.2 q)))) := by
    have hA : Primrec (fun y : (A × List ℕ) × ℕ => y.1.1) := Primrec.fst.comp Primrec.fst
    have hlt := Primrec.nat_lt.comp (primrec_natPair.comp (hu.comp hA) Primrec.snd) (hlen.comp hA)
    have hdec : Primrec (fun y : (A × List ℕ) × ℕ =>
        decide (pairIdx y.1.1.1.1.2 y.2 < y.1.1.1.1.1.length)) :=
      (Primrec.ite hlt (Primrec.const true) (Primrec.const false)).of_eq fun ⟨z, q⟩ => by
        split_ifs with h <;> simp [h, pairIdx]
    have hnrle := Primrec.not.comp (primrec_getRle.comp (primrec_getNat.comp
      (hs.comp hA) (primrec_natPair.comp (hu.comp hA) Primrec.snd)))
    exact Primrec.or.comp (Primrec.not.comp hdec) hnrle
  have hqs_all : Primrec₂ (fun (p : A) (qs : List ℕ) =>
      listAll qs (fun q =>
        !(decide (pairIdx p.1.1.2 q < p.1.1.1.length)) ||
        !(getRle (getNat p.1.1.1 (pairIdx p.1.1.2 q))))) :=
    primrec_listAll Primrec.snd hqs_fn
  have hsyn_case := Primrec.option_casesOn hsyn (Primrec.const false) hqs_all
  have hguard : PrimrecPred (fun p : A =>
      (getRle (getNat p.1.1.1 (pairIdx p.1.1.2 p.1.1.2)) &&
       !(getRlt (getNat p.1.1.1 (pairIdx p.1.1.2 p.1.2)))) = true) :=
    Primrec.eq.comp
      (Primrec.and.comp (primrec_getRle.comp hcuu) (Primrec.not.comp (primrec_getRlt.comp hcuv)))
      (Primrec.const true)
  have hinner := Primrec.ite hguard hsyn_case (Primrec.const true)
  have hbounds : PrimrecPred (fun p : A =>
      pairIdx p.1.1.2 p.1.1.2 < p.1.1.1.length ∧
      pairIdx p.1.1.2 p.1.2 < p.1.1.1.length ∧
      tripleIdx p.1.1.2 p.1.2 p.2 < p.1.1.1.length) :=
    PrimrecPred.and (Primrec.nat_lt.comp hpuu hlen)
      (PrimrecPred.and (Primrec.nat_lt.comp hpuv hlen) (Primrec.nat_lt.comp hpuvk hlen))
  have hfinal := Primrec.ite hbounds hinner (Primrec.const true)
  refine hfinal.of_eq fun ⟨⟨⟨s, u⟩, v⟩, k⟩ => ?_
  dsimp [checkCond2One]
  split_ifs with h1 h2
  · cases SynV v k (getTS2 (getNat s (tripleIdx u v k))) <;> rfl
  · rfl
  · rfl

lemma primrec_validPrefix :
    Primrec (fun p : (ℕ × ℕ) × List ℕ => validPrefix p.1.1 p.1.2 p.2) := by
  have hc1_w : Primrec₂ (fun (z : (List ℕ × ℕ) × ℕ) (w : ℕ) =>
      checkCond1One z.1.1 z.1.2 z.2 w) := primrec_checkCond1One
  have hc1_v : Primrec₂ (fun (z : List ℕ × ℕ) (v : ℕ) =>
      forallLt z.1.length (fun w => checkCond1One z.1 z.2 v w)) :=
    primrec_forallLt (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) hc1_w
  have hc1_u : Primrec₂ (fun (s : List ℕ) (u : ℕ) =>
      forallLt s.length (fun v => forallLt s.length (fun w => checkCond1One s u v w))) :=
    primrec_forallLt (Primrec.list_length.comp Primrec.fst) hc1_v
  have hc1 : Primrec (fun s : List ℕ =>
      forallLt s.length (fun u => forallLt s.length (fun v =>
        forallLt s.length (fun w => checkCond1One s u v w)))) :=
    primrec_forallLt Primrec.list_length hc1_u
  have hc2_k : Primrec₂ (fun (z : (List ℕ × ℕ) × ℕ) (k : ℕ) =>
      checkCond2One z.1.1 z.1.2 z.2 k) := primrec_checkCond2One
  have hc2_v : Primrec₂ (fun (z : List ℕ × ℕ) (v : ℕ) =>
      forallLt z.1.length (fun k => checkCond2One z.1 z.2 v k)) :=
    primrec_forallLt (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) hc2_k
  have hc2_u : Primrec₂ (fun (s : List ℕ) (u : ℕ) =>
      forallLt s.length (fun v => forallLt s.length (fun k => checkCond2One s u v k))) :=
    primrec_forallLt (Primrec.list_length.comp Primrec.fst) hc2_v
  have hc2 : Primrec (fun s : List ℕ =>
      forallLt s.length (fun u => forallLt s.length (fun v =>
        forallLt s.length (fun k => checkCond2One s u v k)))) :=
    primrec_forallLt Primrec.list_length hc2_u
  exact Primrec.and.comp
    (Primrec.and.comp primrec_checkCond0 (hc1.comp Primrec.snd))
    (hc2.comp Primrec.snd)

lemma not_leStar_iff_exists_witness (a b : ℕ) :
    ¬ leStar b a ↔
      ∃ f : ℕ → ℕ, ∀ L : ℕ, validPrefix a b (List.ofFn (fun i : Fin L => f i)) = true := by
  classical
  constructor
  · intro hnot
    rw [leStar_iff_RleInf] at hnot
    dsimp [RleInf] at hnot
    push Not at hnot
    rcases hnot with ⟨Rle, Rlt, hpf, hnba⟩
    have hK1 : ∀ u v, ∃ k : ℕ, ¬ Rle u v →
        ∀ w qs, SynV u k w = some qs → ∃ q ∈ qs, ¬ Rlt q v := by
      intro u v
      by_cases h : Rle u v
      · exact ⟨0, fun hn => (hn h).elim⟩
      · have hng : ¬ GammaLe Rlt u v := fun hg => h (hpf.1 u v hg)
        dsimp [GammaLe] at hng
        push Not at hng
        rcases hng with ⟨k, hk⟩
        exact ⟨k, fun _ => hk⟩
    choose K1 hK1_spec using hK1
    have hTS2 : ∀ u v k, ∃ w : ℕ, (Rle u u ∧ ¬ Rlt u v) →
        ∃ qs, SynV v k w = some qs ∧ ∀ q ∈ qs, ¬ Rle u q := by
      intro u v k
      by_cases h : Rle u u ∧ ¬ Rlt u v
      · have hng : ¬ GammaLt Rle u v := fun hg => h.2 (hpf.2 u v hg)
        dsimp [GammaLt] at hng
        push Not at hng
        rcases hng h.1 k with ⟨w, qs, hsyn, hqs⟩
        exact ⟨w, fun _ => ⟨qs, hsyn, hqs⟩⟩
      · exact ⟨0, fun h' => (h h').elim⟩
    choose TS2 hTS2_spec using hTS2
    let f : ℕ → ℕ := fun n =>
      let p := Nat.unpair n
      let q := Nat.unpair p.2
      packEntry (decide (Rle p.1 p.2)) (decide (Rlt p.1 p.2))
        (K1 p.1 p.2) (TS2 p.1 q.1 q.2)
    refine ⟨f, fun L => ?_⟩
    set s := List.ofFn (fun i : Fin L => f i)
    have hs_len : s.length = L := List.length_ofFn
    have hs_get : ∀ i : ℕ, s[i]? = if i < L then some (f i) else none := by
      intro i
      by_cases hi : i < L
      · simp [s, hi]
      · simp [s, hi]
    have hs_getNat : ∀ i < L, getNat s i = f i := by
      intro i hi
      simp [getNat, s, hi]
    have h0 : checkCond0 a b s = true := by
      dsimp [checkCond0]
      rw [hs_get]
      split_ifs with h
      · simp [f, pairIdx, Nat.unpair_pair, getRle_pack, hnba]
      · rfl
    have h1 : forallLt s.length (fun u => forallLt s.length (fun v =>
        forallLt s.length (fun w => checkCond1One s u v w))) = true := by
      simp only [forallLt_eq_true]
      intro u _ v _ w _
      dsimp [checkCond1One]
      rw [hs_len]
      by_cases huv : pairIdx u v < L
      · rw [if_pos huv, hs_getNat _ huv]
        have hf_rle : getRle (f (pairIdx u v)) = decide (Rle u v) := by
          simp [f, pairIdx, Nat.unpair_pair, getRle_pack]
        have hf_k1 : getK1 (f (pairIdx u v)) = K1 u v := by
          simp [f, pairIdx, Nat.unpair_pair, getK1_pack]
        rw [hf_rle, hf_k1]
        by_cases hr : Rle u v
        · simp [hr]
        · simp only [decide_eq_false hr, Bool.false_eq_true, ↓reduceIte]
          cases hsyn : SynV u (K1 u v) w with
          | none => rfl
          | some qs =>
            dsimp only
            by_cases hall : listAll qs (fun q => decide (pairIdx q v < L)) = true
            · rw [if_pos hall, listAny_eq_true]
              rw [listAll_eq_true] at hall
              obtain ⟨q, hq, hnq⟩ := hK1_spec u v hr w qs hsyn
              refine ⟨q, hq, ?_⟩
              have hqlt : pairIdx q v < L := of_decide_eq_true (hall q hq)
              rw [hs_getNat _ hqlt]
              simp [f, pairIdx, Nat.unpair_pair, getRlt_pack, hnq]
            · simp [hall]
      · rw [if_neg huv]
    have h2 : forallLt s.length (fun u => forallLt s.length (fun v =>
        forallLt s.length (fun k => checkCond2One s u v k))) = true := by
      simp only [forallLt_eq_true]
      intro u _ v _ k _
      dsimp [checkCond2One]
      rw [hs_len]
      by_cases hbounds : pairIdx u u < L ∧ pairIdx u v < L ∧ tripleIdx u v k < L
      · rw [if_pos hbounds]
        rcases hbounds with ⟨huu, huv, huvk⟩
        rw [hs_getNat _ huu, hs_getNat _ huv, hs_getNat _ huvk]
        have hf_rle : getRle (f (pairIdx u u)) = decide (Rle u u) := by
          simp [f, pairIdx, Nat.unpair_pair, getRle_pack]
        have hf_rlt : getRlt (f (pairIdx u v)) = decide (Rlt u v) := by
          simp [f, pairIdx, Nat.unpair_pair, getRlt_pack]
        have hf_ts2 : getTS2 (f (tripleIdx u v k)) = TS2 u v k := by
          simp [f, tripleIdx, Nat.unpair_pair, getTS2_pack]
        rw [hf_rle, hf_rlt, hf_ts2]
        by_cases hcond : Rle u u ∧ ¬ Rlt u v
        · have hbool : (decide (Rle u u) && !decide (Rlt u v)) = true := by
            simp [hcond.1, hcond.2]
          rw [if_pos hbool]
          obtain ⟨qs, hsyn, hqs⟩ := hTS2_spec u v k hcond
          rw [hsyn, listAll_eq_true]
          intro q hq
          by_cases huq : pairIdx u q < L
          · rw [hs_getNat _ huq]
            simp [f, pairIdx, Nat.unpair_pair, getRle_pack, hqs q hq]
          · simp [huq]
        · have hbool : (decide (Rle u u) && !decide (Rlt u v)) = false := by
            by_cases h1 : Rle u u <;> by_cases h2 : Rlt u v <;> simp_all
          simp [hbool]
      · rw [if_neg hbounds]
    simp [validPrefix, h0, h1, h2]
  · rintro ⟨f, hf⟩
    rw [leStar_iff_RleInf]
    intro hinf
    let Rle : ℕ → ℕ → Prop := fun u v => getRle (f (pairIdx u v)) = true
    let Rlt : ℕ → ℕ → Prop := fun u v => getRlt (f (pairIdx u v)) = true
    have hofFn_getNat : ∀ (L i : ℕ), i < L →
        getNat (List.ofFn (fun j : Fin L => f j)) i = f i := by
      intro L i hi
      simp [getNat, hi]
    have hvalid : ∀ L, checkCond0 a b (List.ofFn (fun i : Fin L => f i)) = true ∧
        (∀ u < L, ∀ v < L, ∀ w < L,
          checkCond1One (List.ofFn (fun i : Fin L => f i)) u v w = true) ∧
        (∀ u < L, ∀ v < L, ∀ k < L,
          checkCond2One (List.ofFn (fun i : Fin L => f i)) u v k = true) := by
      intro L
      have hv := hf L
      dsimp [validPrefix] at hv
      rw [Bool.and_eq_true, Bool.and_eq_true] at hv
      rcases hv with ⟨⟨h0, h1⟩, h2⟩
      simp only [List.length_ofFn, forallLt_eq_true] at h1 h2
      exact ⟨h0, h1, h2⟩
    have hnba : ¬ Rle b a := by
      have h0 := (hvalid (pairIdx b a + 1)).1
      dsimp [checkCond0] at h0
      simp only [List.getElem?_ofFn, Nat.lt_succ_self, ↓reduceDIte] at h0
      intro hr
      simp [Rle, hr] at h0
    have hpf : IsPreFixed Rle Rlt := by
      constructor
      · intro u v hgam
        by_contra hn
        have hfalse : getRle (f (pairIdx u v)) = false := Bool.eq_false_iff.2 hn
        set k := getK1 (f (pairIdx u v))
        rcases hgam k with ⟨w, qs, hsyn, hqs⟩
        let M := qs.foldl (fun acc q => max acc (pairIdx q v)) 0
        have hM : ∀ q ∈ qs, pairIdx q v ≤ M := by
          have hgen : ∀ (l : List ℕ) (init : ℕ),
              init ≤ l.foldl (fun acc q => max acc (pairIdx q v)) init ∧
              ∀ q ∈ l, pairIdx q v ≤ l.foldl (fun acc q => max acc (pairIdx q v)) init := by
            intro l
            induction l with
            | nil => intro init; exact ⟨le_rfl, by simp⟩
            | cons x t ih =>
              intro init
              have hs := ih (max init (pairIdx x v))
              refine ⟨le_trans (le_max_left _ _) hs.1, fun q hq => ?_⟩
              rcases List.mem_cons.1 hq with rfl | hqt
              · exact le_trans (le_max_right _ _) hs.1
              · exact hs.2 q hqt
          exact (hgen qs 0).2
        let L := max (max u v) (max w (max (pairIdx u v) M)) + 1
        have huL : u < L := by omega
        have hvL : v < L := by omega
        have hwL : w < L := by omega
        have huvL : pairIdx u v < L := by omega
        have hc1 := (hvalid L).2.1 u huL v hvL w hwL
        dsimp [checkCond1One] at hc1
        rw [List.length_ofFn, if_pos huvL, hofFn_getNat L _ huvL, hfalse] at hc1
        simp only [Bool.false_eq_true, ↓reduceIte] at hc1
        have hsyn' : SynV u (getK1 (f (pairIdx u v))) w = some qs := hsyn
        rw [hsyn'] at hc1
        dsimp only at hc1
        have hall : listAll qs (fun q => decide (pairIdx q v < L)) = true := by
          rw [listAll_eq_true]
          intro q hq
          rw [decide_eq_true_eq]
          have := hM q hq
          omega
        rw [if_pos hall, listAny_eq_true] at hc1
        rcases hc1 with ⟨q, hq, hbad⟩
        have hqvL : pairIdx q v < L := by have := hM q hq; omega
        rw [hofFn_getNat L _ hqvL] at hbad
        have hrt : getRlt (f (pairIdx q v)) = true := hqs q hq
        simp [hrt] at hbad
      · intro u v ⟨huu, k, hk⟩
        by_contra hn
        have hfalse : getRlt (f (pairIdx u v)) = false := Bool.eq_false_iff.2 hn
        set w := getTS2 (f (tripleIdx u v k))
        let L0 := max (max u v)
          (max k (max (pairIdx u u) (max (pairIdx u v) (tripleIdx u v k)))) + 1
        have hc20 := (hvalid L0).2.2 u (by omega) v (by omega) k (by omega)
        dsimp [checkCond2One] at hc20
        have huu0 : pairIdx u u < L0 := by omega
        have huv0 : pairIdx u v < L0 := by omega
        have huvk0 : tripleIdx u v k < L0 := by omega
        have huu_true : getRle (f (pairIdx u u)) = true := huu
        have hguard : (getRle (f (pairIdx u u)) && !getRlt (f (pairIdx u v))) = true := by
          simp [huu_true, hfalse]
        rw [List.length_ofFn, if_pos ⟨huu0, huv0, huvk0⟩, hofFn_getNat L0 _ huu0,
          hofFn_getNat L0 _ huv0, hofFn_getNat L0 _ huvk0, if_pos hguard] at hc20
        cases hsyn : SynV v k w with
        | none =>
          rw [hsyn] at hc20
          cases hc20
        | some qs =>
          obtain ⟨q, hq, hruq⟩ := hk w qs hsyn
          let L1 := max L0 (pairIdx u q + 1)
          have hc21 := (hvalid L1).2.2 u (by omega) v (by omega) k (by omega)
          dsimp [checkCond2One] at hc21
          have huu1 : pairIdx u u < L1 := by omega
          have huv1 : pairIdx u v < L1 := by omega
          have huvk1 : tripleIdx u v k < L1 := by omega
          have huq1 : pairIdx u q < L1 := by omega
          rw [List.length_ofFn, if_pos ⟨huu1, huv1, huvk1⟩, hofFn_getNat L1 _ huu1,
            hofFn_getNat L1 _ huv1, hofFn_getNat L1 _ huvk1, if_pos hguard, hsyn,
            listAll_eq_true] at hc21
          have hbad := hc21 q hq
          rw [hofFn_getNat L1 _ huq1] at hbad
          have hrt : getRle (f (pairIdx u q)) = true := hruq
          simp [huq1, hrt] at hbad
    exact hnba (hinf Rle Rlt hpf)

/-! #### Computable well-founded tree `Tree_y` -/

def decodeNatList (n : ℕ) : List ℕ :=
  (Encodable.decode (α := List ℕ) n).getD []

lemma primrec_decodeNatList : Primrec decodeNatList := by
  have h := Primrec.option_casesOn
    (Primrec.decode : Primrec (Encodable.decode (α := List ℕ)))
    (Primrec.const ([] : List ℕ))
    (Primrec₂.right : Primrec₂ (fun (_ : ℕ) (l : List ℕ) => l))
  refine h.of_eq fun n => ?_
  dsimp [decodeNatList]
  cases Encodable.decode (α := List ℕ) n <;> rfl

/-- Extract the `j`-th witness prefix from `node : List ℕ` (length `node.length - j`). -/
def extractPref (node : List ℕ) (j : ℕ) : List ℕ :=
  (List.range (node.length - j)).map fun t =>
    match node[j + t]? with
    | none => 0
    | some c => ((decodeNatList (Nat.unpair c).2)[j]?).getD 0

def checkNodeStep (y : ℕ) (node : List ℕ) : Bool :=
  forallLt node.length fun j =>
    let prev := if j = 0 then y else (Nat.unpair ((node[j - 1]?).getD 0)).1
    let curr := (Nat.unpair ((node[j]?).getD 0)).1
    validPrefix curr prev (extractPref node j)

def inTreeY (y : ℕ) (node : List ℕ) : Bool :=
  forallLt (node.length + 1) fun L => checkNodeStep y (node.take L)

lemma primrec_list_take : Primrec₂ (fun (l : List ℕ) (n : ℕ) => l.take n) := by
  have h : Primrec (fun p : List ℕ × ℕ =>
      (List.range (min p.2 p.1.length)).foldl
        (fun acc i => acc ++ [Option.casesOn (motive := fun _ => ℕ) p.1[i]? 0 id]) []) := by
    have hmin : Primrec (fun p : List ℕ × ℕ => min p.2 p.1.length) :=
      Primrec.ite (Primrec.nat_le.comp Primrec.snd (Primrec.list_length.comp Primrec.fst))
        Primrec.snd (Primrec.list_length.comp Primrec.fst) |>.of_eq fun ⟨l, n⟩ => by
          split_ifs with h <;> simp [Nat.min_def, h]
    have hget : Primrec (fun z : (List ℕ × ℕ) × (List ℕ × ℕ) => z.1.1[z.2.2]?) :=
      Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
    have hval := Primrec.option_casesOn hget (Primrec.const 0)
      (Primrec₂.right : Primrec₂ (fun (_ : (List ℕ × ℕ) × (List ℕ × ℕ)) (x : ℕ) => x))
    have hh : Primrec₂ (fun (p : List ℕ × ℕ) (q : List ℕ × ℕ) =>
        q.1 ++ [Option.casesOn (motive := fun _ => ℕ) p.1[q.2]? 0 id]) :=
      Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp hval (Primrec.const []))
    exact Primrec.list_foldl (primrec_list_range.comp hmin) (Primrec.const []) hh
  refine h.of_eq fun ⟨l, n⟩ => ?_
  have hfold : ∀ k ≤ l.length,
      (List.range k).foldl
        (fun acc i => acc ++ [Option.casesOn (motive := fun _ => ℕ) l[i]? 0 id]) [] = l.take k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      have hlt : k < l.length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]
      rfl
  dsimp only
  rw [hfold (min n l.length) (Nat.min_le_right _ _)]
  rcases le_total n l.length with hle | hle
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right hle]
    simp [hle]

lemma primrec_extractPref : Primrec₂ extractPref := by
  have hget : Primrec (fun z : (List ℕ × ℕ) × (List ℕ × ℕ) => z.1.1[z.1.2 + z.2.2]?) :=
    Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  have hrow_get : Primrec (fun y : ((List ℕ × ℕ) × (List ℕ × ℕ)) × ℕ =>
      (decodeNatList (Nat.unpair y.2).2)[y.1.1.2]?) :=
    Primrec.list_getElem?.comp
      (primrec_decodeNatList.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hrow_val0 := Primrec.option_casesOn hrow_get (Primrec.const 0)
    (Primrec₂.right : Primrec₂ (fun (_ : ((List ℕ × ℕ) × (List ℕ × ℕ)) × ℕ) (x : ℕ) => x))
  have hrow_val : Primrec₂ (fun (z : (List ℕ × ℕ) × (List ℕ × ℕ)) (c : ℕ) =>
      Option.casesOn (motive := fun _ => ℕ) ((decodeNatList (Nat.unpair c).2)[z.1.2]?) 0 id) :=
    hrow_val0
  have hval := Primrec.option_casesOn hget (Primrec.const 0) hrow_val
  have hh : Primrec₂ (fun (p : List ℕ × ℕ) (q : List ℕ × ℕ) =>
      q.1 ++ [Option.casesOn (motive := fun _ => ℕ) p.1[p.2 + q.2]? 0 fun c =>
        Option.casesOn (motive := fun _ => ℕ) ((decodeNatList (Nat.unpair c).2)[p.2]?) 0 id]) :=
    Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp hval (Primrec.const []))
  have hlen : Primrec (fun p : List ℕ × ℕ => p.1.length - p.2) :=
    Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd
  have h := Primrec.list_foldl (primrec_list_range.comp hlen) (Primrec.const []) hh
  refine h.of_eq fun ⟨node, j⟩ => ?_
  dsimp [extractPref]
  have hgen : ∀ (l : List ℕ) (f : ℕ → ℕ) (acc : List ℕ),
      l.foldl (fun a t => a ++ [f t]) acc = acc ++ l.map f := by
    intro l f
    induction l with
    | nil => intro acc; simp
    | cons x r ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.map_cons, List.append_assoc, List.singleton_append]
  rw [hgen (List.range (node.length - j)) _ [], List.nil_append]
  congr 1
  funext t
  cases node[j + t]? with
  | none => rfl
  | some c =>
    dsimp only
    cases (decodeNatList (Nat.unpair c).2)[j]? <;> rfl

lemma primrec_inTreeY (y : ℕ) : Primrec (inTreeY y) := by
  have hstep_j : Primrec₂ (fun (node : List ℕ) (j : ℕ) =>
      let prev := if j = 0 then y else (Nat.unpair ((node[j - 1]?).getD 0)).1
      let curr := (Nat.unpair ((node[j]?).getD 0)).1
      validPrefix curr prev (extractPref node j)) := by
    have hget_m1 : Primrec (fun p : List ℕ × ℕ =>
        Option.casesOn (motive := fun _ => ℕ) p.1[p.2 - 1]? 0 id) :=
      Primrec.option_casesOn
        (Primrec.list_getElem?.comp Primrec.fst
          (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
        (Primrec.const 0)
        (Primrec₂.right : Primrec₂ (fun (_ : List ℕ × ℕ) (x : ℕ) => x))
    have hget_j : Primrec (fun p : List ℕ × ℕ =>
        Option.casesOn (motive := fun _ => ℕ) p.1[p.2]? 0 id) :=
      Primrec.option_casesOn
        (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
        (Primrec.const 0)
        (Primrec₂.right : Primrec₂ (fun (_ : List ℕ × ℕ) (x : ℕ) => x))
    have hprev := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      (Primrec.const y) (Primrec.fst.comp (Primrec.unpair.comp hget_m1))
    have hcurr := Primrec.fst.comp (Primrec.unpair.comp hget_j)
    have h := primrec_validPrefix.comp
      (Primrec.pair (Primrec.pair hcurr hprev) primrec_extractPref)
    refine h.of_eq fun ⟨node, j⟩ => ?_
    dsimp only
    cases node[j - 1]? <;> cases node[j]? <;> rfl
  have hcheck : Primrec (checkNodeStep y) :=
    primrec_forallLt Primrec.list_length hstep_j
  have htake : Primrec₂ (fun (node : List ℕ) (L : ℕ) => checkNodeStep y (node.take L)) :=
    hcheck.comp primrec_list_take
  exact primrec_forallLt (Primrec.nat_add.comp Primrec.list_length (Primrec.const 1)) htake

lemma inTreeY_take (y : ℕ) {node : List ℕ} (h : inTreeY y node = true) (L : ℕ) :
    inTreeY y (node.take L) = true := by
  dsimp [inTreeY] at h ⊢
  rw [forallLt_eq_true] at h ⊢
  intro K hK
  have hK' : K ≤ min L node.length := by
    rw [List.length_take] at hK; omega
  rw [List.take_take, Nat.min_eq_left (by omega)]
  exact h K (by omega)

lemma not_wf_of_dec_seq {α : Type*} {r : α → α → Prop}
    (seq : ℕ → α) (hdec : ∀ k, r (seq (k + 1)) (seq k)) : ¬ WellFounded r := by
  intro hwf
  obtain ⟨x, hx, hmin⟩ := hwf.has_min (Set.range seq) ⟨seq 0, 0, rfl⟩
  rcases hx with ⟨k, rfl⟩
  exact hmin (seq (k + 1)) ⟨k + 1, rfl⟩ (hdec k)

lemma exists_dec_seq_of_not_wf {α : Type*} {r : α → α → Prop} (h : ¬ WellFounded r) :
    ∃ seq : ℕ → α, ∀ k, r (seq (k + 1)) (seq k) := by
  classical
  have hS : ∃ S : Set α, S.Nonempty ∧ ∀ x ∈ S, ∃ y ∈ S, r y x := by
    by_contra hno
    apply h
    refine ⟨fun a => ?_⟩
    by_contra hna
    let S : Set α := {x | ¬ Acc r x}
    apply hno
    refine ⟨S, ⟨a, hna⟩, fun x hx => ?_⟩
    by_contra hmin
    apply hx
    refine ⟨x, fun y hyx => ?_⟩
    by_contra hny
    exact hmin ⟨y, hny, hyx⟩
  rcases hS with ⟨S, ⟨x0, hx0⟩, hstep⟩
  let nxt : {x // x ∈ S} → {x // x ∈ S} := fun x =>
    ⟨Classical.choose (hstep x.1 x.2), (Classical.choose_spec (hstep x.1 x.2)).1⟩
  let seqS : ℕ → {x // x ∈ S} := fun k => nxt^[k] ⟨x0, hx0⟩
  refine ⟨fun k => (seqS k).1, fun k => ?_⟩
  have hsucc : seqS (k + 1) = nxt (seqS k) := Function.iterate_succ_apply' nxt k ⟨x0, hx0⟩
  dsimp only
  rw [hsucc]
  exact (Classical.choose_spec (hstep (seqS k).1 (seqS k).2)).2

lemma treeY_no_inf_branch {y : ℕ} (hy : y ∈ SInf) :
    ¬ ∃ g : ℕ → ℕ, ∀ L : ℕ, inTreeY y (List.ofFn (fun i : Fin L => g i)) = true := by
  rintro ⟨g, hg⟩
  let a : ℕ → ℕ := fun i => (Nat.unpair (g i)).1
  let f : ℕ → ℕ → ℕ := fun j t => ((decodeNatList (Nat.unpair (g (j + t))).2)[j]?).getD 0
  have hnot_le : ∀ j : ℕ, ¬ leStar (if j = 0 then y else a (j - 1)) (a j) := by
    intro j
    rw [not_leStar_iff_exists_witness]
    refine ⟨f j, fun L => ?_⟩
    have hstep := hg (j + L)
    dsimp [inTreeY] at hstep
    rw [forallLt_eq_true] at hstep
    have hc := hstep (j + L) (by simp)
    rw [List.take_of_length_le (by simp)] at hc
    by_cases hL : L = 0
    · subst hL
      have hnil : (List.ofFn (fun i : Fin 0 => f j i)) = [] := rfl
      rw [hnil]
      simp [validPrefix, checkCond0, forallLt, listAll]
    · dsimp [checkNodeStep] at hc
      rw [forallLt_eq_true] at hc
      have hj := hc j (by simp; omega)
      have hcurr : (Nat.unpair (((List.ofFn (fun i : Fin (j + L) => g i))[j]?).getD 0)).1 =
          a j := by
        simp [a, show j < j + L by omega]
      have hprev : (if j = 0 then y
          else (Nat.unpair (((List.ofFn (fun i : Fin (j + L) => g i))[j - 1]?).getD 0)).1) =
          (if j = 0 then y else a (j - 1)) := by
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp [hj0, a, show j - 1 < j + L by omega]
      have hpref : extractPref (List.ofFn (fun i : Fin (j + L) => g i)) j =
          List.ofFn (fun t : Fin L => f j t) := by
        apply List.ext_getElem
        · simp [extractPref]
        · intro t ht1 ht2
          simp only [List.length_ofFn] at ht2
          have hjt : j + t < j + L := by omega
          simp only [extractPref, List.getElem_map, List.getElem_range, List.getElem?_ofFn,
            hjt, ↓reduceDIte, List.getElem_ofFn, f]
      rw [hcurr, hprev, hpref] at hj
      exact hj
  have hdec : ∀ j : ℕ, a j ∈ SInf ∧
      (j = 0 → stageRank (a 0) < stageRank y) ∧
      (∀ k, j = k + 1 → stageRank (a (k + 1)) < stageRank (a k)) := by
    intro j
    induction j with
    | zero =>
      have h0 := hnot_le 0
      simp only [↓reduceIte] at h0
      have ha0 : a 0 ∈ SInf := by
        by_contra hn
        exact h0 ⟨hy, Or.inl hn⟩
      have hlt : stageRank (a 0) < stageRank y := by
        by_contra hge
        exact h0 ⟨hy, Or.inr (not_lt.1 hge)⟩
      exact ⟨ha0, fun _ => hlt, fun _ h => Nat.noConfusion h⟩
    | succ k ih =>
      have hk := hnot_le (k + 1)
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hk
      have hak1 : a (k + 1) ∈ SInf := by
        by_contra hn
        exact hk ⟨ih.1, Or.inl hn⟩
      have hlt : stageRank (a (k + 1)) < stageRank (a k) := by
        by_contra hge
        exact hk ⟨ih.1, Or.inr (not_lt.1 hge)⟩
      exact ⟨hak1, fun h => Nat.noConfusion h, fun k' heq => by
        injection heq with hkk; subst hkk; exact hlt⟩
  have hstrict : ∀ k : ℕ, stageRank (a (k + 1)) < stageRank (a k) :=
    fun k => (hdec (k + 1)).2.2 k rfl
  exact not_wf_of_dec_seq (fun k => stageRank (a k)) hstrict Ordinal.lt_wf

/-! #### Kleene–Brouwer ordering on `List ℕ` -/

def kbLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => false
  | _ :: _, [] => true
  | a :: s, b :: t =>
      if a < b then true
      else if b < a then false
      else kbLt s t

lemma kbLt_irrefl (s : List ℕ) : kbLt s s = false := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [kbLt, ih]

lemma kbLt_trans {s t u : List ℕ} (h1 : kbLt s t = true) (h2 : kbLt t u = true) :
    kbLt s u = true := by
  induction s generalizing t u with
  | nil => cases t <;> simp [kbLt] at h1
  | cons a s ih =>
    cases t with
    | nil => cases u <;> simp [kbLt] at h2
    | cons b t =>
      cases u with
      | nil => rfl
      | cons c u =>
        simp only [kbLt] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢ <;> first | omega | exact ih h1 h2

lemma kbLt_trichotomous (s t : List ℕ) :
    kbLt s t = true ∨ s = t ∨ kbLt t s = true := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b t => exact Or.inr (Or.inr rfl)
  | cons a s ih =>
    cases t with
    | nil => exact Or.inl rfl
    | cons b t =>
      simp only [kbLt]
      by_cases hab : a < b
      · exact Or.inl (by simp [hab])
      · by_cases hba : b < a
        · exact Or.inr (Or.inr (by simp [hba]))
        · have heq : a = b := by omega
          subst heq
          simp only [lt_irrefl, ↓reduceIte]
          rcases ih t with h | rfl | h
          · exact Or.inl h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h)

lemma kbLt_append_cons (s : List ℕ) (x : ℕ) : kbLt (s ++ [x]) s = true := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [kbLt, ih]

lemma kbLt_eq_nonrec (s t : List ℕ) :
    kbLt s t =
      ((decide (t.length < s.length) &&
          forallLt t.length (fun i => decide (s[i]? = t[i]?))) ||
       listAny (List.range (min s.length t.length)) (fun i =>
          forallLt i (fun j => decide (s[j]? = t[j]?)) &&
          decide ((s[i]?).getD 0 < (t[i]?).getD 0))) := by
  apply Bool.eq_iff_iff.2
  rw [Bool.or_eq_true, Bool.and_eq_true, listAny_eq_true]
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => simp [kbLt]
    | cons b t => simp [kbLt]
  | cons a s ih =>
    cases t with
    | nil =>
      simp [kbLt, forallLt_eq_true]
    | cons b t =>
      simp only [kbLt]
      by_cases hab : a < b
      · simp only [hab, ↓reduceIte, true_iff]
        right
        refine ⟨0, ?_, ?_⟩
        · simp
        · simp [forallLt_eq_true, hab]
      · by_cases hba : b < a
        · simp only [hab, hba, ↓reduceIte, Bool.false_eq_true, false_iff]
          rintro (⟨_, hall⟩ | ⟨i, hi, hpre⟩)
          · rw [forallLt_eq_true] at hall
            have h0 := of_decide_eq_true (hall 0 (by simp))
            simp at h0
            omega
          · rw [Bool.and_eq_true, forallLt_eq_true] at hpre
            cases i with
            | zero =>
              have hlt := of_decide_eq_true hpre.2
              simp at hlt
              omega
            | succ i =>
              have h0 := of_decide_eq_true (hpre.1 0 (by omega))
              simp at h0
              omega
        · have heq : a = b := by omega
          subst heq
          simp only [lt_irrefl, ↓reduceIte, ih t]
          constructor
          · rintro (⟨hlen, hall⟩ | ⟨i, hi, hpre⟩)
            · left
              refine ⟨by simp at hlen ⊢; omega, ?_⟩
              rw [forallLt_eq_true] at hall ⊢
              intro i hi
              cases i with
              | zero => simp
              | succ i => exact hall i (by simp at hi; omega)
            · right
              rw [List.mem_range] at hi
              rw [Bool.and_eq_true, forallLt_eq_true] at hpre
              refine ⟨i + 1, ?_, ?_⟩
              · rw [List.mem_range]; simp; omega
              · rw [Bool.and_eq_true, forallLt_eq_true]
                refine ⟨fun j hj => ?_, by simpa using hpre.2⟩
                cases j with
                | zero => simp
                | succ j => exact hpre.1 j (by omega)
          · rintro (⟨hlen, hall⟩ | ⟨i, hi, hpre⟩)
            · left
              refine ⟨by simp at hlen ⊢; omega, ?_⟩
              rw [forallLt_eq_true] at hall ⊢
              intro i hi
              exact hall (i + 1) (by simp; omega)
            · right
              rw [List.mem_range] at hi
              rw [Bool.and_eq_true, forallLt_eq_true] at hpre
              cases i with
              | zero => simp at hpre
              | succ i =>
                refine ⟨i, ?_, ?_⟩
                · rw [List.mem_range]; simp at hi; omega
                · rw [Bool.and_eq_true, forallLt_eq_true]
                  exact ⟨fun j hj => hpre.1 (j + 1) (by omega), by simpa using hpre.2⟩

lemma primrec_kbLt : Primrec₂ kbLt := by
  have hlen1 : Primrec (fun p : List ℕ × List ℕ => p.1.length) :=
    Primrec.list_length.comp Primrec.fst
  have hlen2 : Primrec (fun p : List ℕ × List ℕ => p.2.length) :=
    Primrec.list_length.comp Primrec.snd
  have hmin : Primrec (fun p : List ℕ × List ℕ => min p.1.length p.2.length) :=
    Primrec.ite (Primrec.nat_le.comp hlen1 hlen2) hlen1 hlen2 |>.of_eq fun ⟨s, t⟩ => by
      split_ifs with h <;> simp [Nat.min_def, h]
  have heq_at : Primrec₂ (fun (p : List ℕ × List ℕ) (i : ℕ) => decide (p.1[i]? = p.2[i]?)) := by
    let Z := (List ℕ × List ℕ) × ℕ
    have h1 : Primrec (fun z : Z => z.1.1[z.2]?) :=
      Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    have h2 : Primrec (fun z : Z => z.1.2[z.2]?) :=
      Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    exact (Primrec.ite (Primrec.eq.comp h1 h2) (Primrec.const true) (Primrec.const false)).of_eq
      fun ⟨p, i⟩ => by split_ifs with h <;> simp [h]
  have hlt_len : Primrec (fun p : List ℕ × List ℕ => decide (p.2.length < p.1.length)) :=
    (Primrec.ite (Primrec.nat_lt.comp hlen2 hlen1) (Primrec.const true) (Primrec.const false)).of_eq
      fun p => by split_ifs with h <;> simp [h]
  have hpart1 := Primrec.and.comp hlt_len (primrec_forallLt hlen2 heq_at)
  have hpre_i : Primrec₂ (fun (p : List ℕ × List ℕ) (i : ℕ) =>
      forallLt i (fun j => decide (p.1[j]? = p.2[j]?))) :=
    primrec_forallLt Primrec.snd (heq_at.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hval1 : Primrec (fun z : (List ℕ × List ℕ) × ℕ => getNat z.1.1 z.2) :=
    primrec_getNat.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hval2 : Primrec (fun z : (List ℕ × List ℕ) × ℕ => getNat z.1.2 z.2) :=
    primrec_getNat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hlt_i : Primrec₂ (fun (p : List ℕ × List ℕ) (i : ℕ) =>
      decide ((p.1[i]?).getD 0 < (p.2[i]?).getD 0)) :=
    (Primrec.ite (Primrec.nat_lt.comp hval1 hval2) (Primrec.const true) (Primrec.const false)).of_eq
      fun ⟨⟨s, t⟩, i⟩ => by
        dsimp [getNat]
        split_ifs with h <;> simp [h]
  have hand_i : Primrec₂ (fun (p : List ℕ × List ℕ) (i : ℕ) =>
      forallLt i (fun j => decide (p.1[j]? = p.2[j]?)) &&
      decide ((p.1[i]?).getD 0 < (p.2[i]?).getD 0)) :=
    Primrec.and.comp hpre_i hlt_i
  have hpart2 := primrec_listAny (primrec_list_range.comp hmin) hand_i
  exact (Primrec.or.comp hpart1 hpart2).of_eq fun ⟨s, t⟩ => (kbLt_eq_nonrec s t).symm

/-- Kleene–Brouwer well-foundedness for any prefix-closed tree with no infinite branch. -/
lemma kbLt_wf {T : List ℕ → Bool}
    (hpref : ∀ s, T s = true → ∀ L, T (s.take L) = true)
    (hnobranch : ¬ ∃ g : ℕ → ℕ, ∀ L, T (List.ofFn (fun i : Fin L => g i)) = true) :
    WellFounded (fun a b : {s : List ℕ // T s = true} => kbLt a.1 b.1 = true) := by
  classical
  by_contra hnotwf
  obtain ⟨seqSub, hstepSub⟩ := exists_dec_seq_of_not_wf hnotwf
  let seq : ℕ → List ℕ := fun n => (seqSub n).1
  have hT_seq : ∀ n, T (seq n) = true := fun n => (seqSub n).2
  have hstep : ∀ n, kbLt (seq (n + 1)) (seq n) = true := hstepSub
  have hdesc : ∀ m n, m < n → kbLt (seq n) (seq m) = true := by
    intro m n hmn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hmn)
    induction d with
    | zero => exact hstep m
    | succ d ih => exact kbLt_trans (hstep (m + 1 + d)) (ih (by omega))
  -- Coordinate-by-coordinate stabilization of `seq`
  have hcoord_step : ∀ (p : List ℕ) (N : ℕ),
      (∀ n ≥ N, (seq n).take p.length = p) →
      ∃ (x : ℕ) (N' : ℕ), ∀ n ≥ N', (seq n).take (p.length + 1) = p ++ [x] := by
    intro p N hp
    -- First, `seq n` has length `≥ p.length + 1` for all `n ≥ N + 1`
    have hlen_ge : ∀ n ≥ N + 1, p.length < (seq n).length := by
      intro n hn
      have h1 := hp (n - 1) (by omega)
      have h2 := hp n (by omega)
      have hlt := hdesc (n - 1) n (by omega)
      by_contra hle
      have hlen_n : (seq n).length ≤ p.length := not_lt.1 hle
      have heq_n : seq n = p := by
        have htake : (seq n).take p.length = seq n := List.take_of_length_le hlen_n
        rw [← htake, h2]
      have hlen_m : p.length ≤ (seq (n - 1)).length := by
        have := congrArg List.length h1
        rw [List.length_take] at this; omega
      have hkb : kbLt p (seq (n - 1)) = true := heq_n ▸ hlt
      rw [kbLt_eq_nonrec] at hkb
      rw [Bool.or_eq_true, Bool.and_eq_true, listAny_eq_true] at hkb
      rcases hkb with ⟨hlen_lt, _⟩ | ⟨i, hi, hpre⟩
      · simp at hlen_lt; omega
      · rw [List.mem_range] at hi
        rw [Bool.and_eq_true] at hpre
        have hi_p : i < p.length := lt_of_lt_of_le hi (Nat.min_le_left _ _)
        have hget : (seq (n - 1))[i]? = p[i]? := by
          have := congrArg (fun l => l[i]?) h1
          simpa [hi_p] using this
        have hlt_i := of_decide_eq_true hpre.2
        rw [hget] at hlt_i
        exact lt_irrefl _ hlt_i
    -- For `n ≥ N + 1`, the `p.length`-th coordinate is weakly decreasing
    let val : ℕ → ℕ := fun k => ((seq (N + 1 + k))[p.length]?).getD 0
    have hval_anti : ∀ k, val (k + 1) ≤ val k := by
      intro k
      have hn1 := hlen_ge (N + 1 + k) (by omega)
      have hn2 := hlen_ge (N + 1 + k + 1) (by omega)
      have hp1 := hp (N + 1 + k) (by omega)
      have hp2 := hp (N + 1 + k + 1) (by omega)
      have hkb := hstep (N + 1 + k)
      rw [kbLt_eq_nonrec] at hkb
      rw [Bool.or_eq_true, Bool.and_eq_true, listAny_eq_true] at hkb
      rcases hkb with ⟨_, hall⟩ | ⟨i, hi, hpre⟩
      · rw [forallLt_eq_true] at hall
        have heq := of_decide_eq_true (hall p.length hn1)
        dsimp [val]
        rw [← Nat.add_assoc, heq]
      · rw [List.mem_range] at hi
        rw [Bool.and_eq_true, forallLt_eq_true] at hpre
        rcases lt_trichotomy i p.length with hilt | rfl | higt
        · exfalso
          have h1 : (seq (N + 1 + k))[i]? = p[i]? := by
            have := congrArg (fun l => l[i]?) hp1; simpa [hilt] using this
          have h2 : (seq (N + 1 + k + 1))[i]? = p[i]? := by
            have := congrArg (fun l => l[i]?) hp2; simpa [hilt] using this
          have hlt_i := of_decide_eq_true hpre.2
          rw [h1, h2] at hlt_i
          exact lt_irrefl _ hlt_i
        · exact le_of_lt (of_decide_eq_true hpre.2)
        · have heq := of_decide_eq_true (hpre.1 p.length higt)
          dsimp [val]
          rw [← Nat.add_assoc, heq]
    -- Choose `k0` minimizing `val k`
    have hmin_ex : ∃ m, ∃ k, val k = m := ⟨val 0, 0, rfl⟩
    let x := Nat.find hmin_ex
    obtain ⟨k0, hk0⟩ := Nat.find_spec hmin_ex
    have hval_ge : ∀ k, x ≤ val k := fun k => Nat.find_min' hmin_ex ⟨k, rfl⟩
    have hval_eq : ∀ k ≥ k0, val k = x := by
      intro k hk
      apply le_antisymm _ (hval_ge k)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => exact le_of_eq hk0
      | succ d ihd => exact le_trans (hval_anti (k0 + d)) (ihd (by omega))
    refine ⟨x, N + 1 + k0, fun n hn => ?_⟩
    have htake_p := hp n (by omega)
    have hlen_n := hlen_ge n (by omega)
    have hidx : (seq n)[p.length]? = some x := by
      have hk : n = N + 1 + (n - (N + 1)) := by omega
      have hv := hval_eq (n - (N + 1)) (by omega)
      dsimp [val] at hv
      rw [← hk] at hv
      have hsome : (seq n)[p.length]? = some (seq n)[p.length] := List.getElem?_eq_getElem hlen_n
      rw [hsome] at hv ⊢
      simpa using hv
    rw [List.take_add_one, htake_p, hidx]
    rfl
  -- Recursively build the infinite branch `(prefix_k, N_k)`
  let stepPair : (p : List ℕ) → (N : ℕ) → (∀ n ≥ N, (seq n).take p.length = p) →
      {q : (List ℕ × ℕ) // q.1.length = p.length + 1 ∧ q.1.take p.length = p ∧
        ∀ n ≥ q.2, (seq n).take q.1.length = q.1} := fun p N hp =>
    let x := Classical.choose (hcoord_step p N hp)
    let N' := Classical.choose (Classical.choose_spec (hcoord_step p N hp))
    let hspec := Classical.choose_spec (Classical.choose_spec (hcoord_step p N hp))
    ⟨(p ++ [x], N'), by simp, by simp, fun n hn => by
      have := hspec n hn; simpa using this⟩
  let build : (k : ℕ) →
      {q : List ℕ × ℕ // q.1.length = k ∧ ∀ n ≥ q.2, (seq n).take q.1.length = q.1} :=
    fun k => Nat.rec (motive := fun k =>
      {q : List ℕ × ℕ // q.1.length = k ∧ ∀ n ≥ q.2, (seq n).take q.1.length = q.1})
      ⟨([], 0), rfl, fun _ _ => rfl⟩
      (fun _ prev =>
        let nxt := stepPair prev.1.1 prev.1.2 prev.2.2
        ⟨nxt.1, by rw [nxt.2.1, prev.2.1], nxt.2.2.2⟩)
      k
  have hbuild_prefix : ∀ k, (build (k + 1)).1.1.take k = (build k).1.1 := by
    intro k
    change (stepPair (build k).1.1 (build k).1.2 (build k).2.2).1.1.take k = (build k).1.1
    conv_lhs => arg 1; rw [← (build k).2.1]
    exact (stepPair (build k).1.1 (build k).1.2 (build k).2.2).2.2.1
  have hbuild_get : ∀ i k, i < k → (build k).1.1[i]? = (build (i + 1)).1.1[i]? := by
    intro i k hik
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hik)
    induction d with
    | zero => rfl
    | succ d ihd =>
      have htake := hbuild_prefix (i + 1 + d)
      have h1 := congrArg (fun l => l[i]?) htake
      simp only [List.getElem?_take_of_lt (by omega : i < i + 1 + d)] at h1
      rw [← Nat.add_assoc, h1, ihd (by omega)]
  let g : ℕ → ℕ := fun i => ((build (i + 1)).1.1[i]?).getD 0
  apply hnobranch
  refine ⟨g, fun L => ?_⟩
  have heq_ofFn : List.ofFn (fun i : Fin L => g i) = (build L).1.1 := by
    apply List.ext_getElem
    · simp [(build L).2.1]
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi1
      have hget := hbuild_get i L hi1
      have hlt_i : i < (build (i + 1)).1.1.length := by rw [(build (i + 1)).2.1]; omega
      have hlt_L : i < (build L).1.1.length := hi2
      rw [List.getElem?_eq_getElem hlt_L, List.getElem?_eq_getElem hlt_i] at hget
      injection hget with hv
      simp [g, List.getElem?_eq_getElem hlt_i, hv]
  rw [heq_ofFn]
  have htake_seq := (build L).2.2 (build L).1.2 le_rfl
  rw [← htake_seq]
  exact hpref _ (hT_seq _) _

/-! #### Final Upper Bound Theorem: `properRank t < omega1CK` -/

lemma isComputableOrdinal_treeY (y : ℕ) (hy : y ∈ SInf) :
    ∃ wo : IsWellOrder {s : List ℕ // inTreeY y s = true} (fun a b => kbLt a.1 b.1 = true),
      IsComputableOrdinal (@Ordinal.type _ _ wo) := by
  let r : {s : List ℕ // inTreeY y s = true} → {s : List ℕ // inTreeY y s = true} → Prop :=
    fun a b => kbLt a.1 b.1 = true
  have _ : Std.Irrefl r := ⟨fun a h => by simp [r, kbLt_irrefl] at h⟩
  have _ : IsTrans _ r := ⟨fun _ _ _ h1 h2 => kbLt_trans h1 h2⟩
  have _ : Std.Trichotomous r := ⟨fun a b h1 h2 => by
    rcases kbLt_trichotomous a.1 b.1 with h | h | h
    · exact (h1 h).elim
    · exact Subtype.ext h
    · exact (h2 h).elim⟩
  have _ : IsWellFounded _ r := ⟨kbLt_wf (fun _ => inTreeY_take y) (treeY_no_inf_branch hy)⟩
  have wo : IsWellOrder {s : List ℕ // inTreeY y s = true} r := ⟨⟩
  refine ⟨wo, ?_⟩
  let D : ℕ → Bool := fun n =>
    match Encodable.decode (α := List ℕ) n with
    | none => false
    | some s => decide (Encodable.encode s = n) && inTreeY y s
  let lt : ℕ → ℕ → Bool := fun m n =>
    match Encodable.decode (α := List ℕ) m, Encodable.decode (α := List ℕ) n with
    | some s, some t => kbLt s t
    | _, _ => false
  have hD : Computable D := by
    have heq : Primrec₂ (fun (n : ℕ) (s : List ℕ) => decide (Encodable.encode s = n)) :=
      (Primrec.ite (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)
        (Primrec.const true) (Primrec.const false)).of_eq fun ⟨n, s⟩ => by
          split_ifs with h <;> simp [h]
    have hbody : Primrec₂ (fun (n : ℕ) (s : List ℕ) =>
        decide (Encodable.encode s = n) && inTreeY y s) :=
      Primrec.and.comp heq ((primrec_inTreeY y).comp Primrec.snd)
    have h := Primrec.option_casesOn
      (Primrec.decode : Primrec (Encodable.decode (α := List ℕ)))
      (Primrec.const false) hbody
    exact (h.of_eq fun n => by dsimp [D]; cases Encodable.decode (α := List ℕ) n <;> rfl).to_comp
  have hlt : Computable₂ lt := by
    have hd1 : Primrec (fun p : ℕ × ℕ => Encodable.decode (α := List ℕ) p.1) :=
      Primrec.decode.comp Primrec.fst
    have hd2 : Primrec (fun z : (ℕ × ℕ) × List ℕ => Encodable.decode (α := List ℕ) z.1.2) :=
      Primrec.decode.comp (Primrec.snd.comp Primrec.fst)
    have hkb : Primrec₂ (fun (z : (ℕ × ℕ) × List ℕ) (t : List ℕ) => kbLt z.2 t) :=
      primrec_kbLt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
    have hinner0 := Primrec.option_casesOn hd2 (Primrec.const false) hkb
    have hinner : Primrec₂ (fun (p : ℕ × ℕ) (s : List ℕ) =>
        Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := List ℕ) p.2) false
          (fun t => kbLt s t)) := hinner0
    have h := Primrec.option_casesOn hd1 (Primrec.const false) hinner
    exact (h.of_eq fun ⟨m, n⟩ => by
      dsimp [lt]
      cases Encodable.decode (α := List ℕ) m <;>
        cases Encodable.decode (α := List ℕ) n <;> rfl).to_comp
  let rN : {n : ℕ // D n = true} → {n : ℕ // D n = true} → Prop :=
    fun a b => lt a.1 b.1 = true
  let toN : {s : List ℕ // inTreeY y s = true} → {n : ℕ // D n = true} :=
    fun s => ⟨Encodable.encode s.1, by simp [D, s.2]⟩
  let fromN : {n : ℕ // D n = true} → {s : List ℕ // inTreeY y s = true} :=
    fun n => ⟨decodeNatList n.1, by simpa [D, decodeNatList] using n.2⟩
  have hleft : Function.LeftInverse fromN toN :=
    fun s => Subtype.ext (by simp [fromN, toN, decodeNatList])
  have hright : Function.RightInverse fromN toN :=
    fun n => Subtype.ext (by simp [fromN, toN, decodeNatList])
  have hmap : ∀ a b, rN (toN a) (toN b) ↔ r a b := by
    intro a b
    simp [rN, r, lt, toN]
  let iso : r ≃r rN :=
    { toEquiv := ⟨toN, fromN, hleft, hright⟩
      map_rel_iff' := hmap _ _ }
  have _ : Std.Irrefl rN := ⟨fun a h => Std.Irrefl.irrefl (r := r) (iso.symm a)
    (by simpa [← iso.symm.map_rel_iff] using h)⟩
  have _ : IsTrans _ rN := ⟨fun a b c h1 h2 => by
    rw [← iso.symm.map_rel_iff] at h1 h2 ⊢
    exact IsTrans.trans (r := r) _ _ _ h1 h2⟩
  have _ : Std.Trichotomous rN := ⟨fun a b h1 h2 => by
    rw [← iso.symm.map_rel_iff] at h1 h2
    exact iso.symm.injective (Std.Trichotomous.trichotomous (r := r) _ _ h1 h2)⟩
  have _ : IsWellFounded _ rN :=
    ⟨Subrelation.wf (fun h => iso.symm.map_rel_iff.2 h) (InvImage.wf iso.symm wo.wf)⟩
  have woN : IsWellOrder {n : ℕ // D n = true} rN := ⟨⟩
  refine ⟨D, lt, hD, hlt, woN, ?_⟩
  exact (Ordinal.type_eq.2 ⟨iso⟩).symm

/-- Construct a node in `Tree_y` from a chain `a_0, ..., a_{k-1}` and witnesses `f_i`. -/
def makeNode (k : ℕ) (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ) : List ℕ :=
  List.ofFn fun i : Fin k =>
    Nat.pair (a i.1) (Encodable.encode (List.ofFn fun j : Fin (i.1 + 1) => f j.1 (i.1 - j.1)))

lemma makeNode_inTreeY (y : ℕ) (k : ℕ) (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ)
    (hw : ∀ j < k, ∀ L : ℕ,
      validPrefix (a j) (if j = 0 then y else a (j - 1))
        (List.ofFn fun t : Fin L => f j t) = true) :
    inTreeY y (makeNode k a f) = true := by
  dsimp [inTreeY]
  rw [forallLt_eq_true]
  intro L hL
  rw [makeNode, List.length_ofFn] at hL
  dsimp [checkNodeStep]
  rw [forallLt_eq_true]
  intro j hj
  rw [List.length_take, makeNode, List.length_ofFn] at hj
  have hLk : min L k = L := Nat.min_eq_left (by omega)
  rw [hLk] at hj
  have hjk : j < k := by omega
  have hcurr : (Nat.unpair (((makeNode k a f).take L)[j]?.getD 0)).1 = a j := by
    simp [makeNode, List.getElem?_take_of_lt hj, hjk, Nat.unpair_pair]
  have hprev : (if j = 0 then y else (Nat.unpair (((makeNode k a f).take L)[j - 1]?.getD 0)).1) =
      (if j = 0 then y else a (j - 1)) := by
    by_cases hj0 : j = 0
    · simp [hj0]
    · have hj1L : j - 1 < L := by omega
      have hj1k : j - 1 < k := by omega
      simp [hj0, makeNode, List.getElem?_take_of_lt hj1L, hj1k, Nat.unpair_pair]
  have hpref : extractPref ((makeNode k a f).take L) j =
      List.ofFn (fun t : Fin (L - j) => f j t) := by
    apply List.ext_getElem
    · simp [extractPref, makeNode, hLk]
    · intro t ht1 ht2
      simp only [List.length_ofFn] at ht2
      have hjtL : j + t < L := by omega
      have hjtk : j + t < k := by omega
      have hsub : j + t - j = t := by omega
      have hlt_j : j < j + t + 1 := by omega
      simp only [extractPref, makeNode, List.getElem_map, List.getElem_range,
        List.getElem?_take_of_lt hjtL, List.getElem?_ofFn, hjtk, ↓reduceDIte,
        Nat.unpair_pair, decodeNatList, Encodable.encodek, hlt_j, hsub,
        Option.getD_some, List.getElem_ofFn]
  rw [hcurr, hprev, hpref]
  exact hw j hjk (L - j)

lemma makeNode_succ (k : ℕ) (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ) :
    makeNode (k + 1) a f =
      makeNode k a f ++
        [Nat.pair (a k) (Encodable.encode (List.ofFn fun j : Fin (k + 1) => f j.1 (k - j.1)))] := by
  apply List.ext_getElem
  · simp [makeNode]
  · intro i hi1 hi2
    simp only [makeNode, List.length_ofFn] at hi1
    by_cases hik : i < k
    · have hlen : i < (makeNode k a f).length := by simp [makeNode, hik]
      rw [List.getElem_append_left hlen]
      simp only [makeNode, List.getElem_ofFn]
    · have heq : i = k := by omega
      subst i
      have hlen : (makeNode k a f).length ≤ k := by simp [makeNode]
      rw [List.getElem_append_right hlen]
      simp only [makeNode, List.length_ofFn, Nat.sub_self, List.getElem_singleton,
        List.getElem_ofFn]

lemma stageRank_lt_omega1CK {y : ℕ} (hy : y ∈ SInf) : stageRank y < omega1CK := by
  obtain ⟨wo, hcomp⟩ := isComputableOrdinal_treeY y hy
  let _ : IsWellOrder {s : List ℕ // inTreeY y s = true} (fun a b => kbLt a.1 b.1 = true) := wo
  let r : {s : List ℕ // inTreeY y s = true} → {s : List ℕ // inTreeY y s = true} → Prop :=
    fun a b => kbLt a.1 b.1 = true
  have hkey : ∀ α : Ordinal.{0}, ∀ (k : ℕ) (a : ℕ → ℕ) (f : ℕ → ℕ → ℕ)
      (hw : ∀ j < k + 1, ∀ L : ℕ,
        validPrefix (a j) (if j = 0 then y else a (j - 1))
          (List.ofFn fun t : Fin L => f j t) = true),
      a k ∈ SInf → stageRank (a k) = α →
      α ≤ (Ordinal.typein r).toRelEmbedding
        ⟨makeNode (k + 1) a f, makeNode_inTreeY y (k + 1) a f hw⟩ := by
    intro α
    induction α using Ordinal.lt_wf.induction with
    | h α ih =>
      intro k a f hw hak hrank
      apply le_of_forall_lt
      intro β hβα
      have hβ_lt : β < stageRank (a k) := hrank.symm ▸ hβα
      obtain ⟨a_next, ha_next, hrank_next⟩ := stageRank_no_gaps hak hβ_lt
      have hnotle : ¬ leStar (a k) a_next := by
        rintro ⟨_, hnot | hle⟩
        · exact hnot ha_next
        · exact not_lt_of_ge hle (hrank_next.symm ▸ hβ_lt)
      obtain ⟨f_next, hf_next⟩ := (not_leStar_iff_exists_witness a_next (a k)).1 hnotle
      let a' : ℕ → ℕ := fun i => if i = k + 1 then a_next else a i
      let f' : ℕ → ℕ → ℕ := fun j t => if j = k + 1 then f_next t else f j t
      have hw' : ∀ j < k + 2, ∀ L : ℕ,
          validPrefix (a' j) (if j = 0 then y else a' (j - 1))
            (List.ofFn fun t : Fin L => f' j t) = true := by
        intro j hj L
        by_cases hjk : j = k + 1
        · subst hjk
          simp only [a', f', ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel,
            show k ≠ k + 1 by omega]
          exact hf_next L
        · have hjlt : j < k + 1 := by omega
          have hj1 : j - 1 ≠ k + 1 := by omega
          simp only [a', f', if_neg hjk, if_neg hj1]
          exact hw j hjlt L
      have hak' : a' (k + 1) ∈ SInf := by simp [a', ha_next]
      have hrank' : stageRank (a' (k + 1)) = β := by simp [a', hrank_next]
      have hle_next := ih β hβα (k + 1) a' f' hw' hak' hrank'
      have hmake_eq : makeNode (k + 1) a' f' = makeNode (k + 1) a f := by
        apply List.ext_getElem
        · simp [makeNode]
        · intro i hi1 hi2
          simp only [makeNode, List.length_ofFn] at hi1
          have hik : i ≠ k + 1 := by omega
          simp only [makeNode, List.getElem_ofFn, a', if_neg hik]
          congr 2
          apply List.ext_getElem
          · simp only [List.length_ofFn]
          · intro j hj1 hj2
            simp only [List.length_ofFn] at hj1
            have hjk : j ≠ k + 1 := by omega
            simp only [List.getElem_ofFn, f', if_neg hjk]
      have hrel : r ⟨makeNode (k + 2) a' f', makeNode_inTreeY y (k + 2) a' f' hw'⟩
          ⟨makeNode (k + 1) a f, makeNode_inTreeY y (k + 1) a f hw⟩ := by
        dsimp [r]
        rw [makeNode_succ, hmake_eq]
        exact kbLt_append_cons _ _
      exact lt_of_le_of_lt hle_next ((Ordinal.typein_lt_typein r).2 hrel)
  have hle_type : stageRank y ≤ @Ordinal.type _ _ wo := by
    apply le_of_forall_lt
    intro β hβy
    obtain ⟨a0, ha0, hrank0⟩ := stageRank_no_gaps hy hβy
    have hnotle : ¬ leStar y a0 := by
      rintro ⟨_, hnot | hle⟩
      · exact hnot ha0
      · exact not_lt_of_ge hle (hrank0.symm ▸ hβy)
    obtain ⟨f0, hf0⟩ := (not_leStar_iff_exists_witness a0 y).1 hnotle
    let a : ℕ → ℕ := fun _ => a0
    let f : ℕ → ℕ → ℕ := fun _ t => f0 t
    have hw : ∀ j < 1, ∀ L : ℕ,
        validPrefix (a j) (if j = 0 then y else a (j - 1))
          (List.ofFn fun t : Fin L => f j t) = true := by
      intro j hj L
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [a, f] using hf0 L
    have hle0 := hkey β 0 a f hw ha0 hrank0
    exact lt_of_le_of_lt hle0 (Ordinal.typein_lt_type r _)
  exact (lt_omega1CK_iff (stageRank y)).2 (isComputableOrdinal_le hcomp hle_type)

theorem upper_bound : ∀ t : Tree, IsWellFounded t → properRank t < omega1CK := by
  intro t ht
  obtain ⟨b, hinf, hrank⟩ := properRank_eq_stageRank ht
  rw [← hrank]
  exact stageRank_lt_omega1CK hinf

end OMA.P_mo_182718

/-! ## Section 5: Lower Bound — Every Computable Ordinal Is a Proper Rank -/

namespace OMA.P_mo_182718

open OMA.S_mo_182718

/-! ### 5.1 Oracle-independent head reduction -/

inductive HeadStep : Tree → Tree → Prop
  | redI (x : Tree) : HeadStep (.app .I x) x
  | redK (x y : Tree) : HeadStep (.app (.app .K x) y) x
  | redS (x y z : Tree) : HeadStep (.app (.app (.app .S x) y) z) (.app (.app x z) (.app y z))
  | appL {f f' : Tree} (x : Tree) (h : HeadStep f f') : HeadStep (.app f x) (.app f' x)

abbrev HeadSteps : Tree → Tree → Prop := Relation.ReflTransGen HeadStep
abbrev HeadStepsPos : Tree → Tree → Prop := Relation.TransGen HeadStep

lemma headStep_not_atom {t t' : Tree} (h : HeadStep t t') :
    t ≠ .S ∧ t ≠ .K ∧ t ≠ .I ∧ t ≠ .Ω := by
  cases h <;> exact ⟨by simp, by simp, by simp, by simp⟩

lemma headStep_not_prefix {f f' : Tree} (h : HeadStep f f') :
    f ≠ .I ∧ (∀ a, f ≠ .app .K a) ∧
    (∀ a b, f ≠ .app (.app .S a) b) ∧ (∀ a b, f ≠ .app (.app .Ω a) b) := by
  cases h with
  | redI _ => exact ⟨by simp, fun _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩
  | redK _ _ => exact ⟨by simp, fun _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩
  | redS _ _ _ => exact ⟨by simp, fun _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩
  | appL _ h' =>
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro a heq
      injection heq with h1 _
      exact (headStep_not_atom h').2.1 h1
    · intro a b heq
      injection heq with h1 _
      cases h1
      cases h' with
      | appL _ h'' => exact (headStep_not_atom h'').1 rfl
    · intro a b heq
      injection heq with h1 _
      cases h1
      cases h' with
      | appL _ h'' => exact (headStep_not_atom h'').2.2.2 rfl

lemma headStep_step (O : Tree → Option Bool) {t t' : Tree} (h : HeadStep t t') :
    step O t = .ok t' := by
  induction h with
  | redI _ => rfl
  | redK _ _ => rfl
  | redS _ _ _ => rfl
  | @appL f f' x hf ih =>
    obtain ⟨hnI, hnK, hnS, hnΩ⟩ := headStep_not_prefix hf
    cases f with
    | S => exact ((headStep_not_atom hf).1 rfl).elim
    | K => exact ((headStep_not_atom hf).2.1 rfl).elim
    | Ω => exact ((headStep_not_atom hf).2.2.2 rfl).elim
    | I => exact (hnI rfl).elim
    | app g y =>
      cases g with
      | K => exact (hnK y rfl).elim
      | S =>
        cases hf with
        | appL _ h' => exact ((headStep_not_atom h').1 rfl).elim
      | Ω =>
        cases hf with
        | appL _ h' => exact ((headStep_not_atom h').2.2.2 rfl).elim
      | I =>
        cases hf with
        | redI _ => rfl
        | appL _ h' => exact ((headStep_not_atom h').2.2.1 rfl).elim
      | app h z =>
        cases h with
        | S => exact (hnS z y rfl).elim
        | Ω => exact (hnΩ z y rfl).elim
        | K =>
          cases hf with
          | redK _ _ => rfl
          | appL _ h' =>
            cases h' with
            | appL _ h'' => exact ((headStep_not_atom h'').2.1 rfl).elim
        | I =>
          cases hf with
          | appL _ h' =>
            cases h' with
            | redI _ => rfl
            | appL _ h'' => exact ((headStep_not_atom h'').2.2.1 rfl).elim
        | app _ _ =>
          dsimp [step]
          rw [ih]

lemma headSteps_appL {f f' : Tree} (x : Tree) (h : HeadSteps f f') :
    HeadSteps (.app f x) (.app f' x) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.appL x hstep)

lemma headStepsPos_appL {f f' : Tree} (x : Tree) (h : HeadStepsPos f f') :
    HeadStepsPos (.app f x) (.app f' x) := by
  induction h with
  | single hstep => exact .single (.appL x hstep)
  | tail _ hstep ih => exact .tail ih (.appL x hstep)

lemma headSteps_trans_pos {a b c : Tree} (h1 : HeadSteps a b) (h2 : HeadStepsPos b c) :
    HeadStepsPos a c := by
  induction h1 generalizing c with
  | refl => exact h2
  | tail _ hstep ih => exact ih (Relation.TransGen.head hstep h2)

lemma headSteps_pos_trans {a b c : Tree} (h1 : HeadStepsPos a b) (h2 : HeadSteps b c) :
    HeadStepsPos a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact .tail ih hstep

lemma headSteps_evalN (O : Tree → Option Bool) {t t' : Tree} (h : HeadSteps t t') :
    ∃ k : ℕ, (∀ i < k, ∃ u, evalN O i t = .running u) ∧
      ∀ m : ℕ, evalN O (k + m) t = evalN O m t' := by
  induction h with
  | refl => exact ⟨0, fun _ hi => (Nat.not_lt_zero _ hi).elim, fun m => by simp⟩
  | @tail b c _ hstep ih =>
    rcases ih with ⟨k, hrun, heq⟩
    refine ⟨k + 1, ?_, ?_⟩
    · intro i hi
      by_cases hik : i < k
      · exact hrun i hik
      · have heqi : i = k := by omega
        subst heqi
        have hk0 := heq 0
        simp only [Nat.add_zero] at hk0
        exact ⟨b, hk0⟩
    · intro m
      have h1 : k + 1 + m = k + (1 + m) := by omega
      rw [h1, heq (1 + m)]
      dsimp [evalN]
      rw [Nat.add_comm 1 m, Function.iterate_add_apply, Function.iterate_one]
      dsimp [advance]
      rw [headStep_step O hstep]

lemma headStepsPos_evalN (O : Tree → Option Bool) {t t' : Tree} (h : HeadStepsPos t t') :
    ∃ k : ℕ, 0 < k ∧ (∀ i < k, ∃ u, evalN O i t = .running u) ∧
      ∀ m : ℕ, evalN O (k + m) t = evalN O m t' := by
  cases h with
  | single hstep =>
    refine ⟨1, Nat.zero_lt_one, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨t, rfl⟩
    · intro m
      dsimp [evalN]
      rw [Nat.add_comm 1 m, Function.iterate_add_apply, Function.iterate_one]
      dsimp [advance]
      rw [headStep_step O hstep]
  | @tail b c hpre hstep =>
    rcases headSteps_evalN O hpre.to_reflTransGen with ⟨k, hrun, heq⟩
    refine ⟨k + 1, Nat.succ_pos k, ?_, ?_⟩
    · intro i hi
      by_cases hik : i < k
      · exact hrun i hik
      · have heqi : i = k := by omega
        subst heqi
        have hk0 := heq 0
        simp only [Nat.add_zero] at hk0
        exact ⟨b, hk0⟩
    · intro m
      have h1 : k + 1 + m = k + (1 + m) := by omega
      rw [h1, heq (1 + m)]
      dsimp [evalN]
      rw [Nat.add_comm 1 m, Function.iterate_add_apply, Function.iterate_one]
      dsimp [advance]
      rw [headStep_step O hstep]

lemma headSteps_not_stuck_iff (O : Tree → Option Bool) {t t' : Tree} (h : HeadSteps t t') :
    (∀ m, evalN O m t ≠ .stuck) ↔ (∀ m, evalN O m t' ≠ .stuck) := by
  rcases headSteps_evalN O h with ⟨k, hrun, heq⟩
  constructor
  · intro ht m
    rw [← heq m]
    exact ht (k + m)
  · intro ht' m
    by_cases hmk : m < k
    · rcases hrun m hmk with ⟨u, hu⟩
      rw [hu]
      simp
    · have hm : m = k + (m - k) := by omega
      rw [hm, heq (m - k)]
      exact ht' (m - k)

/-! ### 5.2 Lazy bracket abstraction and `ThunkOf` -/

inductive Lam : Type
  | var : ℕ → Lam
  | trm : Tree → Lam
  | app : Lam → Lam → Lam

def abs (v : ℕ) : Lam → Lam
  | .var w => if w = v then .trm .I else .app (.trm .K) (.var w)
  | .trm t => .app (.trm .K) (.trm t)
  | .app f x => .app (.app (.trm .S) (abs v f)) (abs v x)

def toTree : Lam → Tree
  | .var _ => .I
  | .trm t => t
  | .app f x => .app (toTree f) (toTree x)

def hasVar (v : ℕ) : Lam → Bool
  | .var w => decide (w = v)
  | .trm _ => false
  | .app f x => hasVar v f || hasVar v x

def isClosed : Lam → Bool
  | .var _ => false
  | .trm _ => true
  | .app f x => isClosed f && isClosed x

def lam (vs : List ℕ) (e : Lam) : Tree :=
  toTree (vs.foldr abs e)

inductive ThunkOf (env : ℕ → Tree) : Lam → Tree → Prop
  | of_headSteps {e : Lam} {t t' : Tree} (h : HeadSteps t t') (ht : ThunkOf env e t') :
      ThunkOf env e t
  | var (w : ℕ) : ThunkOf env (.var w) (env w)
  | trm (c : Tree) : ThunkOf env (.trm c) c
  | app {f x : Lam} {tf tx : Tree} (hf : ThunkOf env f tf) (hx : ThunkOf env x tx) :
      ThunkOf env (.app f x) (.app tf tx)

lemma thunkOf_var_iff (env : ℕ → Tree) (w : ℕ) (t : Tree) :
    ThunkOf env (.var w) t ↔ HeadSteps t (env w) := by
  constructor
  · intro h
    generalize he : Lam.var w = e at h
    induction h with
    | of_headSteps hs _ ih => exact Relation.ReflTransGen.trans hs (ih he)
    | var w' => injection he with hw; subst hw; exact .refl
    | trm _ => cases he
    | app _ _ _ _ => cases he
  · intro h
    exact .of_headSteps h (.var w)

lemma thunkOf_trm_iff (env : ℕ → Tree) (c t : Tree) :
    ThunkOf env (.trm c) t ↔ HeadSteps t c := by
  constructor
  · intro h
    generalize he : Lam.trm c = e at h
    induction h with
    | of_headSteps hs _ ih => exact Relation.ReflTransGen.trans hs (ih he)
    | var _ => cases he
    | trm c' => injection he with hc; subst hc; exact .refl
    | app _ _ _ _ => cases he
  · intro h
    exact .of_headSteps h (.trm c)

lemma thunkOf_app_iff (env : ℕ → Tree) (f x : Lam) (t : Tree) :
    ThunkOf env (.app f x) t ↔
      ∃ tf tx, HeadSteps t (.app tf tx) ∧ ThunkOf env f tf ∧ ThunkOf env x tx := by
  constructor
  · intro h
    generalize he : Lam.app f x = e at h
    induction h with
    | of_headSteps hs _ ih =>
      rcases ih he with ⟨tf, tx, hst, hf, hx⟩
      exact ⟨tf, tx, Relation.ReflTransGen.trans hs hst, hf, hx⟩
    | var _ => cases he
    | trm _ => cases he
    | app hf hx _ _ =>
      injection he with h1 h2
      subst h1; subst h2
      exact ⟨_, _, .refl, hf, hx⟩
  · rintro ⟨tf, tx, hs, hf, hx⟩
    exact .of_headSteps hs (.app hf hx)

lemma thunkOf_toTree_closed (env : ℕ → Tree) (e : Lam) (hc : isClosed e = true) :
    ThunkOf env e (toTree e) := by
  induction e with
  | var _ => simp [isClosed] at hc
  | trm c => exact .trm c
  | app f x ihf ihx =>
    simp only [isClosed, Bool.and_eq_true] at hc
    exact .app (ihf hc.1) (ihx hc.2)

lemma thunkOf_abs_app (env : ℕ → Tree) (v : ℕ) (a : Tree) (e : Lam) {t : Tree}
    (ht : ThunkOf env (abs v e) t) :
    ThunkOf (Function.update env v a) e (.app t a) := by
  induction e generalizing t with
  | var w =>
    dsimp [abs] at ht
    by_cases hwv : w = v
    · subst hwv
      rw [if_pos rfl, thunkOf_trm_iff] at ht
      rw [thunkOf_var_iff, Function.update_self]
      exact Relation.ReflTransGen.tail (headSteps_appL a ht) (.redI a)
    · rw [if_neg hwv, thunkOf_app_iff] at ht
      rcases ht with ⟨tk, tw, hst, htk, htw⟩
      rw [thunkOf_trm_iff] at htk
      rw [thunkOf_var_iff] at htw ⊢
      rw [Function.update_of_ne hwv]
      have h1 : HeadSteps (.app t a) (.app (.app .K tw) a) :=
        Relation.ReflTransGen.trans (headSteps_appL a hst)
          (headSteps_appL a (headSteps_appL tw htk))
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.tail h1 (.redK tw a)) htw
  | trm c =>
    dsimp [abs] at ht
    rw [thunkOf_app_iff] at ht
    rcases ht with ⟨tk, tc, hst, htk, htc⟩
    rw [thunkOf_trm_iff] at htk htc ⊢
    have h1 : HeadSteps (.app t a) (.app (.app .K tc) a) :=
      Relation.ReflTransGen.trans (headSteps_appL a hst) (headSteps_appL a (headSteps_appL tc htk))
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.tail h1 (.redK tc a)) htc
  | app f x ihf ihx =>
    dsimp [abs] at ht
    rw [thunkOf_app_iff] at ht
    rcases ht with ⟨tsf, tx, hst, htsf, htx⟩
    rw [thunkOf_app_iff] at htsf
    rcases htsf with ⟨ts, tf, hst2, hts, htf⟩
    rw [thunkOf_trm_iff] at hts
    have h1 : HeadSteps (.app t a) (.app (.app (.app .S tf) tx) a) :=
      Relation.ReflTransGen.trans (headSteps_appL a hst)
        (Relation.ReflTransGen.trans (headSteps_appL a (headSteps_appL tx hst2))
          (headSteps_appL a (headSteps_appL tx (headSteps_appL tf hts))))
    have h2 : HeadSteps (.app t a) (.app (.app tf a) (.app tx a)) :=
      Relation.ReflTransGen.tail h1 (.redS tf tx a)
    exact .of_headSteps h2 (.app (ihf htf) (ihx htx))

lemma isClosed_abs_aux (v : ℕ) (e : Lam) :
    ∀ w, w ≠ v → hasVar w (abs v e) = hasVar w e := by
  induction e with
  | var u =>
    intro w hwv
    dsimp [abs]
    split_ifs with huv
    · subst huv
      simp [hasVar, Ne.symm hwv]
    · simp [hasVar]
  | trm _ => intro _ _; simp [abs, hasVar]
  | app f x ihf ihx =>
    intro w hwv
    simp [abs, hasVar, ihf w hwv, ihx w hwv]

lemma hasVar_abs_self (v : ℕ) (e : Lam) : hasVar v (abs v e) = false := by
  induction e with
  | var u =>
    dsimp [abs]
    split_ifs with huv
    · simp [hasVar]
    · simp [hasVar, huv]
  | trm _ => simp [abs, hasVar]
  | app f x ihf ihx => simp [abs, hasVar, ihf, ihx]

lemma isClosed_iff_no_var (e : Lam) : isClosed e = true ↔ ∀ w, hasVar w e = false := by
  induction e with
  | var u =>
    simp only [isClosed, Bool.false_eq_true, false_iff, hasVar]
    intro h
    have := h u
    simp at this
  | trm _ => simp [isClosed, hasVar]
  | app f x ihf ihx =>
    simp only [isClosed, hasVar, Bool.and_eq_true, Bool.or_eq_false_iff, ihf, ihx]
    constructor
    · rintro ⟨hf, hx⟩ w; exact ⟨hf w, hx w⟩
    · intro h; exact ⟨fun w => (h w).1, fun w => (h w).2⟩

lemma hasVar_foldr_abs (vs : List ℕ) (e : Lam) (w : ℕ) :
    hasVar w (vs.foldr abs e) = true → hasVar w e = true ∧ w ∉ vs := by
  induction vs with
  | nil => intro h; exact ⟨h, List.not_mem_nil⟩
  | cons v vs ih =>
    dsimp [List.foldr]
    intro h
    by_cases hwv : w = v
    · subst hwv
      rw [hasVar_abs_self] at h
      cases h
    · rw [isClosed_abs_aux v _ w hwv] at h
      rcases ih h with ⟨he, hnot⟩
      exact ⟨he, by simp [hwv, hnot]⟩

lemma isClosed_foldr_abs (vs : List ℕ) (e : Lam)
    (h : ∀ w, hasVar w e = true → w ∈ vs) :
    isClosed (vs.foldr abs e) = true := by
  rw [isClosed_iff_no_var]
  intro w
  cases hw : hasVar w (vs.foldr abs e) with
  | false => rfl
  | true =>
    rcases hasVar_foldr_abs vs e w hw with ⟨he, hnot⟩
    exact (hnot (h w he)).elim

def emptyEnv : ℕ → Tree := fun _ => .I

lemma thunkOf_lam1 (e : Lam) (hc : ∀ w, hasVar w e = true → w ∈ [0]) (a : Tree) :
    ThunkOf (Function.update emptyEnv 0 a) e (.app (lam [0] e) a) :=
  thunkOf_abs_app emptyEnv 0 a e
    (thunkOf_toTree_closed emptyEnv (abs 0 e) (isClosed_foldr_abs [0] e hc))

lemma thunkOf_lam2 (e : Lam) (hc : ∀ w, hasVar w e = true → w ∈ [0, 1]) (a b : Tree) :
    ThunkOf (Function.update (Function.update emptyEnv 0 a) 1 b) e
      (.app (.app (lam [0, 1] e) a) b) :=
  thunkOf_abs_app _ 1 b e
    (thunkOf_abs_app emptyEnv 0 a (abs 1 e)
      (thunkOf_toTree_closed emptyEnv (abs 0 (abs 1 e)) (isClosed_foldr_abs [0, 1] e hc)))

lemma thunkOf_lam3 (e : Lam) (hc : ∀ w, hasVar w e = true → w ∈ [0, 1, 2]) (a b c : Tree) :
    ThunkOf (Function.update (Function.update (Function.update emptyEnv 0 a) 1 b) 2 c) e
      (.app (.app (.app (lam [0, 1, 2] e) a) b) c) :=
  thunkOf_abs_app _ 2 c e
    (thunkOf_abs_app _ 1 b (abs 2 e)
      (thunkOf_abs_app emptyEnv 0 a (abs 1 (abs 2 e))
        (thunkOf_toTree_closed emptyEnv (abs 0 (abs 1 (abs 2 e)))
          (isClosed_foldr_abs [0, 1, 2] e hc))))

lemma thunkOf_lam4 (e : Lam) (hc : ∀ w, hasVar w e = true → w ∈ [0, 1, 2, 3])
    (a b c d : Tree) :
    ThunkOf
      (Function.update (Function.update (Function.update (Function.update emptyEnv 0 a) 1 b) 2 c)
        3 d)
      e (.app (.app (.app (.app (lam [0, 1, 2, 3] e) a) b) c) d) :=
  thunkOf_abs_app _ 3 d e
    (thunkOf_abs_app _ 2 c (abs 3 e)
      (thunkOf_abs_app _ 1 b (abs 2 (abs 3 e))
        (thunkOf_abs_app emptyEnv 0 a (abs 1 (abs 2 (abs 3 e)))
          (thunkOf_toTree_closed emptyEnv (abs 0 (abs 1 (abs 2 (abs 3 e))))
            (isClosed_foldr_abs [0, 1, 2, 3] e hc)))))

/-! ### 5.3 Booleans, Scott numerals, and lazy fixed points -/

def IsBool (b : Bool) (t : Tree) : Prop :=
  ∀ x y : Tree, HeadSteps (.app (.app t x) y) (if b then x else y)

lemma IsBool.of_headSteps {b : Bool} {t t' : Tree} (h : HeadSteps t t') (hb : IsBool b t') :
    IsBool b t := fun x y =>
  Relation.ReflTransGen.trans (headSteps_appL y (headSteps_appL x h)) (hb x y)

def trueT : Tree := .K
def falseT : Tree := .app .K .I

lemma isBool_trueT : IsBool true trueT := fun x y =>
  Relation.ReflTransGen.single (.redK x y)

lemma isBool_falseT : IsBool false falseT := fun x y =>
  Relation.ReflTransGen.tail (Relation.ReflTransGen.single (.appL y (.redK .I x))) (.redI y)

def IsNum : ℕ → Tree → Prop
  | 0, t => ∀ z s : Tree, HeadSteps (.app (.app t z) s) z
  | n + 1, t => ∀ z s : Tree, ∃ u : Tree, IsNum n u ∧ HeadSteps (.app (.app t z) s) (.app s u)

lemma IsNum.of_headSteps {n : ℕ} {t t' : Tree} (h : HeadSteps t t') (hn : IsNum n t') :
    IsNum n t := by
  cases n with
  | zero =>
    intro z s
    exact Relation.ReflTransGen.trans (headSteps_appL s (headSteps_appL z h)) (hn z s)
  | succ n =>
    intro z s
    rcases hn z s with ⟨u, hu, hs⟩
    exact ⟨u, hu, Relation.ReflTransGen.trans (headSteps_appL s (headSteps_appL z h)) hs⟩

def zeroT : Tree := .K

lemma isNum_zeroT : IsNum 0 zeroT := fun z s =>
  Relation.ReflTransGen.single (.redK z s)

def succT : Tree := lam [0, 1, 2] (.app (.var 2) (.var 0))

lemma isNum_succT {n : ℕ} {t : Tree} (ht : IsNum n t) : IsNum (n + 1) (.app succT t) := by
  intro z s
  have h := thunkOf_lam3 (.app (.var 2) (.var 0)) (by
    intro w hw; simp [hasVar] at hw; rcases hw with rfl | rfl <;> simp) t z s
  rw [thunkOf_app_iff] at h
  rcases h with ⟨ts, tu, hst, hts, htu⟩
  rw [thunkOf_var_iff] at hts htu
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at hts htu
  refine ⟨tu, IsNum.of_headSteps htu ht, ?_⟩
  exact Relation.ReflTransGen.trans hst (headSteps_appL tu hts)

def isZeroT : Tree :=
  lam [0] (.app (.app (.var 0) (.trm trueT)) (.trm (lam [0] (.trm falseT))))

lemma isBool_isZeroT {n : ℕ} {t : Tree} (ht : IsNum n t) :
    IsBool (decide (n = 0)) (.app isZeroT t) := by
  have h := thunkOf_lam1 (.app (.app (.var 0) (.trm trueT)) (.trm (lam [0] (.trm falseT))))
    (by intro w hw; simp [hasVar] at hw; subst hw; simp) t
  rw [thunkOf_app_iff] at h
  rcases h with ⟨t1, ts, hst, ht1, hts⟩
  rw [thunkOf_app_iff] at ht1
  rcases ht1 with ⟨tn, tz, hst1, htn, htz⟩
  rw [thunkOf_var_iff] at htn
  rw [thunkOf_trm_iff] at htz hts
  simp only [Function.update_self] at htn
  have hbase : HeadSteps (.app isZeroT t) (.app (.app tn tz) ts) :=
    Relation.ReflTransGen.trans hst (headSteps_appL ts hst1)
  have htn_num : IsNum n tn := IsNum.of_headSteps htn ht
  cases n with
  | zero =>
    have hstep :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hbase (htn_num tz ts)) htz
    exact IsBool.of_headSteps hstep isBool_trueT
  | succ m =>
    rcases htn_num tz ts with ⟨u, _, hstep⟩
    have h1 : HeadSteps (.app isZeroT t) (.app (lam [0] (.trm falseT)) u) :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hbase hstep) (headSteps_appL u hts)
    have h2 := thunkOf_lam1 (.trm falseT) (by intro w hw; simp [hasVar] at hw) u
    rw [thunkOf_trm_iff] at h2
    exact IsBool.of_headSteps (Relation.ReflTransGen.trans h1 h2) isBool_falseT

def predT : Tree := lam [0] (.app (.app (.var 0) (.trm zeroT)) (.trm .I))

lemma isNum_predT {n : ℕ} {t : Tree} (ht : IsNum n t) : IsNum (n - 1) (.app predT t) := by
  have h := thunkOf_lam1 (.app (.app (.var 0) (.trm zeroT)) (.trm .I))
    (by intro w hw; simp [hasVar] at hw; subst hw; simp) t
  rw [thunkOf_app_iff] at h
  rcases h with ⟨t1, ts, hst, ht1, hts⟩
  rw [thunkOf_app_iff] at ht1
  rcases ht1 with ⟨tn, tz, hst1, htn, htz⟩
  rw [thunkOf_var_iff] at htn
  rw [thunkOf_trm_iff] at htz hts
  simp only [Function.update_self] at htn
  have hbase : HeadSteps (.app predT t) (.app (.app tn tz) ts) :=
    Relation.ReflTransGen.trans hst (headSteps_appL ts hst1)
  have htn_num : IsNum n tn := IsNum.of_headSteps htn ht
  cases n with
  | zero =>
    exact IsNum.of_headSteps
      (Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hbase (htn_num tz ts)) htz)
      isNum_zeroT
  | succ m =>
    rcases htn_num tz ts with ⟨u, hu, hstep⟩
    have h1 : HeadSteps (.app predT t) (.app .I u) :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hbase hstep) (headSteps_appL u hts)
    have h2 : HeadSteps (.app predT t) u := Relation.ReflTransGen.tail h1 (.redI u)
    simpa using IsNum.of_headSteps h2 hu

/-! #### Lazy fixed-point combinator -/

def fixCore (f : Tree) : Tree :=
  .app (.app .S (.app .K f)) (.app (.app .S .I) .I)

def fixOf (f : Tree) : Tree :=
  .app (fixCore f) (fixCore f)

def IsFix (f t : Tree) : Prop :=
  ∃ x : Tree, HeadSteps x (fixCore f) ∧ HeadSteps t (.app x x)

lemma IsFix.of_headSteps {f t t' : Tree} (h : HeadSteps t t') (hf : IsFix f t') :
    IsFix f t := by
  rcases hf with ⟨x, hx, htx⟩
  exact ⟨x, hx, Relation.ReflTransGen.trans h htx⟩

lemma isFix_fixOf (f : Tree) : IsFix f (fixOf f) :=
  ⟨fixCore f, .refl, .refl⟩

lemma IsFix.unfold {f t : Tree} (h : IsFix f t) :
    ∃ t' : Tree, IsFix f t' ∧ HeadStepsPos t (.app f t') := by
  rcases h with ⟨x, hx, htx⟩
  let t' : Tree := .app (.app (.app .S .I) .I) x
  have hpos : HeadStepsPos t (.app f t') := by
    have h1 : HeadSteps t (.app (fixCore f) x) :=
      Relation.ReflTransGen.trans htx (headSteps_appL x hx)
    have h2 : HeadStepsPos (.app (fixCore f) x) (.app f t') :=
      Relation.TransGen.tail
        (Relation.TransGen.single (.redS (.app .K f) (.app (.app .S .I) .I) x))
        (.appL t' (.redK f x))
    exact headSteps_trans_pos h1 h2
  have hfix' : IsFix f t' := by
    refine ⟨.app .I x, Relation.ReflTransGen.head (.redI x) hx, ?_⟩
    exact Relation.ReflTransGen.single (.redS .I .I x)
  exact ⟨t', hfix', hpos⟩

/-! ### 5.4 Scott-numeral arithmetic and Cantor pairing -/

def addStep : Tree :=
  lam [0, 1, 2]
    (.app (.app (.var 1) (.var 2))
      (abs 3 (.app (.trm succT) (.app (.app (.var 0) (.var 3)) (.var 2)))))

def addT : Tree := fixOf addStep

lemma isNum_addAux : ∀ (n m : ℕ) {f tn tm : Tree},
    IsFix addStep f → IsNum n tn → IsNum m tm → IsNum (n + m) (.app (.app f tn) tm) := by
  intro n
  induction n with
  | zero =>
    intro m f tn tm hf htn htm
    rcases hf.unfold with ⟨f', _, hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.var 1) (.var 2))
        (abs 3 (.app (.trm succT) (.app (.app (.var 0) (.var 3)) (.var 2)))))
      (by
        intro w hw
        simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with (rfl | rfl) | hw2
        · simp
        · simp
        · by_cases hw3 : w = 3
          · subst hw3; rw [hasVar_abs_self] at hw2; cases hw2
          · rw [isClosed_abs_aux 3 _ w hw3] at hw2
            simp [hasVar] at hw2 ⊢
            omega)
      f' tn tm
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, ts, hst, ht1, _⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tn', tz, hst1, htn', htz⟩
    rw [thunkOf_var_iff] at htn' htz
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at htn' htz
    have h0 : HeadSteps (.app (.app f tn) tm) (.app (.app tn' tz) ts) :=
      Relation.ReflTransGen.trans
        (headSteps_appL tm (headSteps_appL tn hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst (headSteps_appL ts hst1))
    have h1 := Relation.ReflTransGen.trans (Relation.ReflTransGen.trans h0
      ((IsNum.of_headSteps htn' htn) tz ts)) htz
    simpa using IsNum.of_headSteps h1 htm
  | succ n ih =>
    intro m f tn tm hf htn htm
    rcases hf.unfold with ⟨f', hf', hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.var 1) (.var 2))
        (abs 3 (.app (.trm succT) (.app (.app (.var 0) (.var 3)) (.var 2)))))
      (by
        intro w hw
        simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with (rfl | rfl) | hw2
        · simp
        · simp
        · by_cases hw3 : w = 3
          · subst hw3; rw [hasVar_abs_self] at hw2; cases hw2
          · rw [isClosed_abs_aux 3 _ w hw3] at hw2
            simp [hasVar] at hw2 ⊢
            omega)
      f' tn tm
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, ts, hst, ht1, hts⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tn', tz, hst1, htn', _⟩
    rw [thunkOf_var_iff] at htn'
    simp only [Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Function.update_self] at htn'
    rcases (IsNum.of_headSteps htn' htn) tz ts with ⟨u, hu, hstep⟩
    have hbody := thunkOf_abs_app _ 3 u
      (.app (.trm succT) (.app (.app (.var 0) (.var 3)) (.var 2))) hts
    rw [thunkOf_app_iff] at hbody
    rcases hbody with ⟨tsuc, trec, hsb, htsuc, htrec⟩
    rw [thunkOf_trm_iff] at htsuc
    rw [thunkOf_app_iff] at htrec
    rcases htrec with ⟨tfu, tm', hsr, htfu, htm'⟩
    rw [thunkOf_app_iff] at htfu
    rcases htfu with ⟨tf', tu', hsf, htf', htu'⟩
    rw [thunkOf_var_iff] at htf' htu' htm'
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 3)] at htf' htu' htm'
    have hrec_num : IsNum (n + m) trec :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hsr (headSteps_appL tm' hsf))
        (ih m (IsFix.of_headSteps htf' hf') (IsNum.of_headSteps htu' hu)
          (IsNum.of_headSteps htm' htm))
    have h0 : HeadSteps (.app (.app f tn) tm) (.app succT trec) :=
      Relation.ReflTransGen.trans
        (headSteps_appL tm (headSteps_appL tn hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst
          (Relation.ReflTransGen.trans (headSteps_appL ts hst1)
            (Relation.ReflTransGen.trans hstep
              (Relation.ReflTransGen.trans hsb (headSteps_appL trec htsuc)))))
    have hsuc := isNum_succT hrec_num
    rw [Nat.add_assoc, Nat.add_comm m 1, ← Nat.add_assoc] at hsuc
    exact IsNum.of_headSteps h0 hsuc

lemma isNum_addT {n m : ℕ} {tn tm : Tree} (hn : IsNum n tn) (hm : IsNum m tm) :
    IsNum (n + m) (.app (.app addT tn) tm) :=
  isNum_addAux n m (isFix_fixOf addStep) hn hm

def mulStep : Tree :=
  lam [0, 1, 2]
    (.app (.app (.var 1) (.trm zeroT))
      (abs 3 (.app (.app (.trm addT) (.var 2)) (.app (.app (.var 0) (.var 3)) (.var 2)))))

def mulT : Tree := fixOf mulStep

lemma isNum_mulAux : ∀ (n m : ℕ) {f tn tm : Tree},
    IsFix mulStep f → IsNum n tn → IsNum m tm → IsNum (n * m) (.app (.app f tn) tm) := by
  intro n
  induction n with
  | zero =>
    intro m f tn tm hf htn _
    rcases hf.unfold with ⟨f', _, hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.var 1) (.trm zeroT))
        (abs 3 (.app (.app (.trm addT) (.var 2)) (.app (.app (.var 0) (.var 3)) (.var 2)))))
      (by
        intro w hw
        simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with (rfl | hw0) | hw2
        · simp
        · cases hw0
        · by_cases hw3 : w = 3
          · subst hw3; rw [hasVar_abs_self] at hw2; cases hw2
          · rw [isClosed_abs_aux 3 _ w hw3] at hw2
            simp [hasVar] at hw2 ⊢
            omega)
      f' tn tm
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, ts, hst, ht1, _⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tn', tz, hst1, htn', htz⟩
    rw [thunkOf_var_iff] at htn'
    rw [thunkOf_trm_iff] at htz
    simp only [Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Function.update_self] at htn'
    have h0 : HeadSteps (.app (.app f tn) tm) zeroT :=
      Relation.ReflTransGen.trans
        (headSteps_appL tm (headSteps_appL tn hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst
          (Relation.ReflTransGen.trans (headSteps_appL ts hst1)
            (Relation.ReflTransGen.trans ((IsNum.of_headSteps htn' htn) tz ts) htz)))
    simpa using IsNum.of_headSteps h0 isNum_zeroT
  | succ n ih =>
    intro m f tn tm hf htn htm
    rcases hf.unfold with ⟨f', hf', hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.var 1) (.trm zeroT))
        (abs 3 (.app (.app (.trm addT) (.var 2)) (.app (.app (.var 0) (.var 3)) (.var 2)))))
      (by
        intro w hw
        simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with (rfl | hw0) | hw2
        · simp
        · cases hw0
        · by_cases hw3 : w = 3
          · subst hw3; rw [hasVar_abs_self] at hw2; cases hw2
          · rw [isClosed_abs_aux 3 _ w hw3] at hw2
            simp [hasVar] at hw2 ⊢
            omega)
      f' tn tm
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, ts, hst, ht1, hts⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tn', tz, hst1, htn', _⟩
    rw [thunkOf_var_iff] at htn'
    simp only [Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Function.update_self] at htn'
    rcases (IsNum.of_headSteps htn' htn) tz ts with ⟨u, hu, hstep⟩
    have hbody := thunkOf_abs_app _ 3 u
      (.app (.app (.trm addT) (.var 2)) (.app (.app (.var 0) (.var 3)) (.var 2))) hts
    rw [thunkOf_app_iff] at hbody
    rcases hbody with ⟨taddm, trec, hsb, htaddm, htrec⟩
    rw [thunkOf_app_iff] at htaddm
    rcases htaddm with ⟨tadd, tm1, hsa, htadd, htm1⟩
    rw [thunkOf_trm_iff] at htadd
    rw [thunkOf_var_iff] at htm1
    rw [thunkOf_app_iff] at htrec
    rcases htrec with ⟨tfu, tm2, hsr, htfu, htm2⟩
    rw [thunkOf_app_iff] at htfu
    rcases htfu with ⟨tf', tu', hsf, htf', htu'⟩
    rw [thunkOf_var_iff] at htf' htu' htm2
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 3)] at htm1 htf' htu' htm2
    have hrec_num : IsNum (n * m) trec :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hsr (headSteps_appL tm2 hsf))
        (ih m (IsFix.of_headSteps htf' hf') (IsNum.of_headSteps htu' hu)
          (IsNum.of_headSteps htm2 htm))
    have h0 : HeadSteps (.app (.app f tn) tm) (.app (.app addT tm1) trec) :=
      Relation.ReflTransGen.trans
        (headSteps_appL tm (headSteps_appL tn hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst
          (Relation.ReflTransGen.trans (headSteps_appL ts hst1)
            (Relation.ReflTransGen.trans hstep
              (Relation.ReflTransGen.trans hsb
                (Relation.ReflTransGen.trans (headSteps_appL trec hsa)
                  (headSteps_appL trec (headSteps_appL tm1 htadd)))))))
    have hres := isNum_addT (IsNum.of_headSteps htm1 htm) hrec_num
    rw [show m + n * m = (n + 1) * m by ring] at hres
    exact IsNum.of_headSteps h0 hres

lemma isNum_mulT {n m : ℕ} {tn tm : Tree} (hn : IsNum n tn) (hm : IsNum m tm) :
    IsNum (n * m) (.app (.app mulT tn) tm) :=
  isNum_mulAux n m (isFix_fixOf mulStep) hn hm

def subStep : Tree :=
  lam [0, 1, 2]
    (.app (.app (.var 2) (.var 1))
      (abs 3 (.app (.app (.var 0) (.app (.trm predT) (.var 1))) (.var 3))))

def subT : Tree := fixOf subStep

lemma isNum_subAux : ∀ (m n : ℕ) {f tn tm : Tree},
    IsFix subStep f → IsNum n tn → IsNum m tm → IsNum (n - m) (.app (.app f tn) tm) := by
  intro m
  induction m with
  | zero =>
    intro n f tn tm hf htn htm
    rcases hf.unfold with ⟨f', _, hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.var 2) (.var 1))
        (abs 3 (.app (.app (.var 0) (.app (.trm predT) (.var 1))) (.var 3))))
      (by
        intro w hw
        simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with (rfl | rfl) | hw2
        · simp
        · simp
        · by_cases hw3 : w = 3
          · subst hw3; rw [hasVar_abs_self] at hw2; cases hw2
          · rw [isClosed_abs_aux 3 _ w hw3] at hw2
            simp [hasVar] at hw2 ⊢
            omega)
      f' tn tm
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, ts, hst, ht1, _⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tm', tz, hst1, htm', htz⟩
    rw [thunkOf_var_iff] at htm' htz
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at htm' htz
    have h0 : HeadSteps (.app (.app f tn) tm) tn :=
      Relation.ReflTransGen.trans
        (headSteps_appL tm (headSteps_appL tn hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst
          (Relation.ReflTransGen.trans (headSteps_appL ts hst1)
            (Relation.ReflTransGen.trans ((IsNum.of_headSteps htm' htm) tz ts) htz)))
    simpa using IsNum.of_headSteps h0 htn
  | succ m ih =>
    intro n f tn tm hf htn htm
    rcases hf.unfold with ⟨f', hf', hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.var 2) (.var 1))
        (abs 3 (.app (.app (.var 0) (.app (.trm predT) (.var 1))) (.var 3))))
      (by
        intro w hw
        simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with (rfl | rfl) | hw2
        · simp
        · simp
        · by_cases hw3 : w = 3
          · subst hw3; rw [hasVar_abs_self] at hw2; cases hw2
          · rw [isClosed_abs_aux 3 _ w hw3] at hw2
            simp [hasVar] at hw2 ⊢
            omega)
      f' tn tm
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, ts, hst, ht1, hts⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tm', tz, hst1, htm', _⟩
    rw [thunkOf_var_iff] at htm'
    simp only [Function.update_self] at htm'
    rcases (IsNum.of_headSteps htm' htm) tz ts with ⟨u, hu, hstep⟩
    have hbody := thunkOf_abs_app _ 3 u
      (.app (.app (.var 0) (.app (.trm predT) (.var 1))) (.var 3)) hts
    rw [thunkOf_app_iff] at hbody
    rcases hbody with ⟨tfp, tu', hsb, htfp, htu'⟩
    rw [thunkOf_app_iff] at htfp
    rcases htfp with ⟨tf', tpn, hsf, htf', htpn⟩
    rw [thunkOf_app_iff] at htpn
    rcases htpn with ⟨tp, tn', hsp, htp, htn'⟩
    rw [thunkOf_trm_iff] at htp
    rw [thunkOf_var_iff] at htf' htn' htu'
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at htf' htn' htu'
    have hpn_num : IsNum (n - 1) tpn :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hsp (headSteps_appL tn' htp))
        (isNum_predT (IsNum.of_headSteps htn' htn))
    have h0 : HeadSteps (.app (.app f tn) tm) (.app (.app tf' tpn) tu') :=
      Relation.ReflTransGen.trans
        (headSteps_appL tm (headSteps_appL tn hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst
          (Relation.ReflTransGen.trans (headSteps_appL ts hst1)
            (Relation.ReflTransGen.trans hstep
              (Relation.ReflTransGen.trans hsb (headSteps_appL tu' hsf)))))
    have hres := ih (n - 1) (IsFix.of_headSteps htf' hf') hpn_num (IsNum.of_headSteps htu' hu)
    rw [show n - 1 - m = n - (m + 1) by omega] at hres
    exact IsNum.of_headSteps h0 hres

lemma isNum_subT {n m : ℕ} {tn tm : Tree} (hn : IsNum n tn) (hm : IsNum m tm) :
    IsNum (n - m) (.app (.app subT tn) tm) :=
  isNum_subAux m n (isFix_fixOf subStep) hn hm

def ltStep : Tree :=
  lam [0, 1, 2]
    (.app (.app (.var 2) (.trm falseT))
      (abs 3 (.app (.app (.var 1) (.trm trueT))
        (abs 4 (.app (.app (.var 0) (.var 4)) (.var 3))))))

def ltT : Tree := fixOf ltStep

lemma isBool_ltAux : ∀ (m n : ℕ) {f tn tm : Tree},
    IsFix ltStep f → IsNum n tn → IsNum m tm → IsBool (decide (n < m)) (.app (.app f tn) tm) := by
  intro m
  induction m with
  | zero =>
    intro n f tn tm hf _ htm
    rcases hf.unfold with ⟨f', _, hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.var 2) (.trm falseT))
        (abs 3 (.app (.app (.var 1) (.trm trueT))
          (abs 4 (.app (.app (.var 0) (.var 4)) (.var 3))))))
      (by
        intro w hw
        simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with (rfl | hw0) | hw2
        · simp
        · cases hw0
        · by_cases hw3 : w = 3
          · subst hw3; rw [hasVar_abs_self] at hw2; cases hw2
          · rw [isClosed_abs_aux 3 _ w hw3] at hw2
            simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw2
            rcases hw2 with (rfl | hw0) | hw4
            · simp
            · cases hw0
            · by_cases h4 : w = 4
              · subst h4; rw [hasVar_abs_self] at hw4; cases hw4
              · rw [isClosed_abs_aux 4 _ w h4] at hw4
                simp [hasVar] at hw4 ⊢
                omega)
      f' tn tm
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, ts, hst, ht1, _⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tm', tz, hst1, htm', htz⟩
    rw [thunkOf_var_iff] at htm'
    rw [thunkOf_trm_iff] at htz
    simp only [Function.update_self] at htm'
    have h0 : HeadSteps (.app (.app f tn) tm) falseT :=
      Relation.ReflTransGen.trans
        (headSteps_appL tm (headSteps_appL tn hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst
          (Relation.ReflTransGen.trans (headSteps_appL ts hst1)
            (Relation.ReflTransGen.trans ((IsNum.of_headSteps htm' htm) tz ts) htz)))
    simpa using IsBool.of_headSteps h0 isBool_falseT
  | succ m ih =>
    intro n f tn tm hf htn htm
    rcases hf.unfold with ⟨f', hf', hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.var 2) (.trm falseT))
        (abs 3 (.app (.app (.var 1) (.trm trueT))
          (abs 4 (.app (.app (.var 0) (.var 4)) (.var 3))))))
      (by
        intro w hw
        simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with (rfl | hw0) | hw2
        · simp
        · cases hw0
        · by_cases hw3 : w = 3
          · subst hw3; rw [hasVar_abs_self] at hw2; cases hw2
          · rw [isClosed_abs_aux 3 _ w hw3] at hw2
            simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw2
            rcases hw2 with (rfl | hw0) | hw4
            · simp
            · cases hw0
            · by_cases h4 : w = 4
              · subst h4; rw [hasVar_abs_self] at hw4; cases hw4
              · rw [isClosed_abs_aux 4 _ w h4] at hw4
                simp [hasVar] at hw4 ⊢
                omega)
      f' tn tm
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, ts, hst, ht1, hts⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tm', tz, hst1, htm', _⟩
    rw [thunkOf_var_iff] at htm'
    simp only [Function.update_self] at htm'
    rcases (IsNum.of_headSteps htm' htm) tz ts with ⟨um, hum, hstepm⟩
    have hbody := thunkOf_abs_app _ 3 um
      (.app (.app (.var 1) (.trm trueT)) (abs 4 (.app (.app (.var 0) (.var 4)) (.var 3)))) hts
    rw [thunkOf_app_iff] at hbody
    rcases hbody with ⟨tnz, ts2, hsb, htnz, hts2⟩
    rw [thunkOf_app_iff] at htnz
    rcases htnz with ⟨tn', ttr, hsn, htn', httr⟩
    rw [thunkOf_var_iff] at htn'
    rw [thunkOf_trm_iff] at httr
    simp only [Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), Function.update_self] at htn'
    have hbase : HeadSteps (.app (.app f tn) tm) (.app (.app tn' ttr) ts2) :=
      Relation.ReflTransGen.trans
        (headSteps_appL tm (headSteps_appL tn hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst
          (Relation.ReflTransGen.trans (headSteps_appL ts hst1)
            (Relation.ReflTransGen.trans hstepm
              (Relation.ReflTransGen.trans hsb (headSteps_appL ts2 hsn)))))
    have htn_num : IsNum n tn' := IsNum.of_headSteps htn' htn
    cases n with
    | zero =>
      have h0 :=
        Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hbase (htn_num ttr ts2)) httr
      simpa using IsBool.of_headSteps h0 isBool_trueT
    | succ k =>
      rcases htn_num ttr ts2 with ⟨uk, huk, hstepk⟩
      have hbody2 := thunkOf_abs_app _ 4 uk (.app (.app (.var 0) (.var 4)) (.var 3)) hts2
      rw [thunkOf_app_iff] at hbody2
      rcases hbody2 with ⟨tfk, tum', hsb2, htfk, htum'⟩
      rw [thunkOf_app_iff] at htfk
      rcases htfk with ⟨tf', tuk', hsf, htf', htuk'⟩
      rw [thunkOf_var_iff] at htf' htuk' htum'
      simp only [Function.update_self,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 4)] at htf' htuk' htum'
      have h0 : HeadSteps (.app (.app f tn) tm) (.app (.app tf' tuk') tum') :=
        Relation.ReflTransGen.trans hbase
          (Relation.ReflTransGen.trans hstepk
            (Relation.ReflTransGen.trans hsb2 (headSteps_appL tum' hsf)))
      have hres := ih k (IsFix.of_headSteps htf' hf') (IsNum.of_headSteps htuk' huk)
        (IsNum.of_headSteps htum' hum)
      have hdec : decide (k < m) = decide (k + 1 < m + 1) := by simp
      rw [hdec] at hres
      exact IsBool.of_headSteps h0 hres

lemma isBool_ltT {n m : ℕ} {tn tm : Tree} (hn : IsNum n tn) (hm : IsNum m tm) :
    IsBool (decide (n < m)) (.app (.app ltT tn) tm) :=
  isBool_ltAux m n (isFix_fixOf ltStep) hn hm

def pairT : Tree :=
  lam [0, 1]
    (.app (.app (.app (.app (.trm ltT) (.var 0)) (.var 1))
      (.app (.app (.trm addT) (.app (.app (.trm mulT) (.var 1)) (.var 1))) (.var 0)))
      (.app (.app (.trm addT) (.app (.app (.trm addT) (.app (.app (.trm mulT) (.var 0)) (.var 0)))
        (.var 0))) (.var 1)))

lemma isNum_pairT {a b : ℕ} {ta tb : Tree} (ha : IsNum a ta) (hb : IsNum b tb) :
    IsNum (Nat.pair a b) (.app (.app pairT ta) tb) := by
  have hlam := thunkOf_lam2
    (.app (.app (.app (.app (.trm ltT) (.var 0)) (.var 1))
      (.app (.app (.trm addT) (.app (.app (.trm mulT) (.var 1)) (.var 1))) (.var 0)))
      (.app (.app (.trm addT) (.app (.app (.trm addT) (.app (.app (.trm mulT) (.var 0)) (.var 0)))
        (.var 0))) (.var 1)))
    (by intro w hw; simp [hasVar] at hw ⊢; omega)
    ta tb
  rw [thunkOf_app_iff] at hlam
  rcases hlam with ⟨t1, tF, hst, ht1, htF⟩
  rw [thunkOf_app_iff] at ht1
  rcases ht1 with ⟨tcond, tT, hst1, htcond, htT⟩
  -- Evaluate condition
  rw [thunkOf_app_iff] at htcond
  rcases htcond with ⟨tlta, tb1, hsc, htlta, htb1⟩
  rw [thunkOf_app_iff] at htlta
  rcases htlta with ⟨tlt, ta1, hsc1, htlt, hta1⟩
  rw [thunkOf_trm_iff] at htlt
  rw [thunkOf_var_iff] at hta1 htb1
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at hta1 htb1
  have hcond_bool : IsBool (decide (a < b)) tcond :=
    IsBool.of_headSteps
      (Relation.ReflTransGen.trans hsc
        (headSteps_appL tb1 (Relation.ReflTransGen.trans hsc1 (headSteps_appL ta1 htlt))))
      (isBool_ltT (IsNum.of_headSteps hta1 ha) (IsNum.of_headSteps htb1 hb))
  have hbranch : HeadSteps (.app (.app pairT ta) tb) (if decide (a < b) then tT else tF) :=
    Relation.ReflTransGen.trans
      (Relation.ReflTransGen.trans hst (headSteps_appL tF hst1))
      (hcond_bool tT tF)
  dsimp [Nat.pair]
  by_cases hab : a < b
  · simp only [hab, decide_true, ↓reduceIte] at hbranch ⊢
    rw [thunkOf_app_iff] at htT
    rcases htT with ⟨taddm, ta2, hsT, htaddm, hta2⟩
    rw [thunkOf_app_iff] at htaddm
    rcases htaddm with ⟨tadd, tmul, hsT1, htadd, htmul⟩
    rw [thunkOf_app_iff] at htmul
    rcases htmul with ⟨tmulb, tb2, hsm, htmulb, htb2⟩
    rw [thunkOf_app_iff] at htmulb
    rcases htmulb with ⟨tmul0, tb3, hsm1, htmul0, htb3⟩
    rw [thunkOf_trm_iff] at htadd htmul0
    rw [thunkOf_var_iff] at hta2 htb2 htb3
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      at hta2 htb2 htb3
    have hbb : IsNum (b * b) tmul :=
      IsNum.of_headSteps
        (Relation.ReflTransGen.trans hsm
          (headSteps_appL tb2 (Relation.ReflTransGen.trans hsm1 (headSteps_appL tb3 htmul0))))
        (isNum_mulT (IsNum.of_headSteps htb3 hb) (IsNum.of_headSteps htb2 hb))
    exact IsNum.of_headSteps
      (Relation.ReflTransGen.trans hbranch
        (Relation.ReflTransGen.trans hsT
          (headSteps_appL ta2 (Relation.ReflTransGen.trans hsT1 (headSteps_appL tmul htadd)))))
      (isNum_addT hbb (IsNum.of_headSteps hta2 ha))
  · simp only [hab, decide_false, Bool.false_eq_true, ↓reduceIte] at hbranch ⊢
    rw [thunkOf_app_iff] at htF
    rcases htF with ⟨tadd1, tb2, hsF, htadd1, htb2⟩
    rw [thunkOf_app_iff] at htadd1
    rcases htadd1 with ⟨tadd0, taa, hsF1, htadd0, htaa⟩
    rw [thunkOf_app_iff] at htaa
    rcases htaa with ⟨taddm, ta2, hsaa, htaddm, hta2⟩
    rw [thunkOf_app_iff] at htaddm
    rcases htaddm with ⟨tadd2, tmul, hsaa1, htadd2, htmul⟩
    rw [thunkOf_app_iff] at htmul
    rcases htmul with ⟨tmula, ta3, hsm, htmula, hta3⟩
    rw [thunkOf_app_iff] at htmula
    rcases htmula with ⟨tmul0, ta4, hsm1, htmul0, hta4⟩
    rw [thunkOf_trm_iff] at htadd0 htadd2 htmul0
    rw [thunkOf_var_iff] at htb2 hta2 hta3 hta4
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
      at htb2 hta2 hta3 hta4
    have haa_mul : IsNum (a * a) tmul :=
      IsNum.of_headSteps
        (Relation.ReflTransGen.trans hsm
          (headSteps_appL ta3 (Relation.ReflTransGen.trans hsm1 (headSteps_appL ta4 htmul0))))
        (isNum_mulT (IsNum.of_headSteps hta4 ha) (IsNum.of_headSteps hta3 ha))
    have haa_add : IsNum (a * a + a) taa :=
      IsNum.of_headSteps
        (Relation.ReflTransGen.trans hsaa
          (headSteps_appL ta2 (Relation.ReflTransGen.trans hsaa1 (headSteps_appL tmul htadd2))))
        (isNum_addT haa_mul (IsNum.of_headSteps hta2 ha))
    exact IsNum.of_headSteps
      (Relation.ReflTransGen.trans hbranch
        (Relation.ReflTransGen.trans hsF
          (headSteps_appL tb2 (Relation.ReflTransGen.trans hsF1 (headSteps_appL taa htadd0)))))
      (isNum_addT haa_add (IsNum.of_headSteps htb2 hb))

def sqrtStep : Tree :=
  lam [0, 1, 2]
    (.app (.app (.app (.app (.trm ltT) (.var 1))
      (.app (.app (.trm mulT) (.app (.trm succT) (.var 2))) (.app (.trm succT) (.var 2))))
      (.var 2))
      (.app (.app (.var 0) (.var 1)) (.app (.trm succT) (.var 2))))

def sqrtAuxT : Tree := fixOf sqrtStep
def sqrtT : Tree := lam [0] (.app (.app (.trm sqrtAuxT) (.var 0)) (.trm zeroT))

lemma isNum_sqrtAux : ∀ (d n s : ℕ) {f tn ts : Tree},
    s ≤ Nat.sqrt n → Nat.sqrt n - s = d →
    IsFix sqrtStep f → IsNum n tn → IsNum s ts →
    IsNum (Nat.sqrt n) (.app (.app f tn) ts) := by
  intro d
  induction d with
  | zero =>
    intro n s f tn ts hle hd hf htn hts
    have hseq : s = Nat.sqrt n := by omega
    subst hseq
    rcases hf.unfold with ⟨f', _, hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.app (.app (.trm ltT) (.var 1))
        (.app (.app (.trm mulT) (.app (.trm succT) (.var 2))) (.app (.trm succT) (.var 2))))
        (.var 2))
        (.app (.app (.var 0) (.var 1)) (.app (.trm succT) (.var 2))))
      (by intro w hw; simp [hasVar] at hw ⊢; omega)
      f' tn ts
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, tF, hst, ht1, _⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tcond, tT, hst1, htcond, htT⟩
    rw [thunkOf_app_iff] at htcond
    rcases htcond with ⟨tltn, tmul, hsc, htltn, htmul⟩
    rw [thunkOf_app_iff] at htltn
    rcases htltn with ⟨tlt, tn1, hsc1, htlt, htn1⟩
    rw [thunkOf_app_iff] at htmul
    rcases htmul with ⟨tmul1, tsuc2, hsm, htmul1, htsuc2⟩
    rw [thunkOf_app_iff] at htmul1
    rcases htmul1 with ⟨tmul0, tsuc1, hsm1, htmul0, htsuc1⟩
    rw [thunkOf_app_iff] at htsuc1 htsuc2
    rcases htsuc1 with ⟨ts1, tv1, hss1, hts1, htv1⟩
    rcases htsuc2 with ⟨ts2, tv2, hss2, hts2, htv2⟩
    rw [thunkOf_trm_iff] at htlt htmul0 hts1 hts2
    rw [thunkOf_var_iff] at htn1 htv1 htv2 htT
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
      at htn1 htv1 htv2 htT
    have hns1 : IsNum (Nat.sqrt n + 1) tsuc1 :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hss1 (headSteps_appL tv1 hts1))
        (isNum_succT (IsNum.of_headSteps htv1 hts))
    have hns2 : IsNum (Nat.sqrt n + 1) tsuc2 :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hss2 (headSteps_appL tv2 hts2))
        (isNum_succT (IsNum.of_headSteps htv2 hts))
    have hmul_num : IsNum ((Nat.sqrt n + 1) * (Nat.sqrt n + 1)) tmul :=
      IsNum.of_headSteps
        (Relation.ReflTransGen.trans hsm
          (headSteps_appL tsuc2 (Relation.ReflTransGen.trans hsm1 (headSteps_appL tsuc1 htmul0))))
        (isNum_mulT hns1 hns2)
    have hcond_bool : IsBool (decide (n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1))) tcond :=
      IsBool.of_headSteps
        (Relation.ReflTransGen.trans hsc
          (headSteps_appL tmul (Relation.ReflTransGen.trans hsc1 (headSteps_appL tn1 htlt))))
        (isBool_ltT (IsNum.of_headSteps htn1 htn) hmul_num)
    have hlt_true : decide (n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1)) = true :=
      decide_eq_true (Nat.lt_succ_sqrt n)
    rw [hlt_true] at hcond_bool
    have h0 : HeadSteps (.app (.app f tn) ts) ts :=
      Relation.ReflTransGen.trans
        (headSteps_appL ts (headSteps_appL tn hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst
          (Relation.ReflTransGen.trans (headSteps_appL tF hst1)
            (Relation.ReflTransGen.trans (hcond_bool tT tF) htT)))
    exact IsNum.of_headSteps h0 hts
  | succ d ih =>
    intro n s f tn ts hle hd hf htn hts
    have hslt : s + 1 ≤ Nat.sqrt n := by omega
    rcases hf.unfold with ⟨f', hf', hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.app (.app (.trm ltT) (.var 1))
        (.app (.app (.trm mulT) (.app (.trm succT) (.var 2))) (.app (.trm succT) (.var 2))))
        (.var 2))
        (.app (.app (.var 0) (.var 1)) (.app (.trm succT) (.var 2))))
      (by intro w hw; simp [hasVar] at hw ⊢; omega)
      f' tn ts
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, tF, hst, ht1, htF⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tcond, tT, hst1, htcond, _⟩
    rw [thunkOf_app_iff] at htcond
    rcases htcond with ⟨tltn, tmul, hsc, htltn, htmul⟩
    rw [thunkOf_app_iff] at htltn
    rcases htltn with ⟨tlt, tn1, hsc1, htlt, htn1⟩
    rw [thunkOf_app_iff] at htmul
    rcases htmul with ⟨tmul1, tsuc2, hsm, htmul1, htsuc2⟩
    rw [thunkOf_app_iff] at htmul1
    rcases htmul1 with ⟨tmul0, tsuc1, hsm1, htmul0, htsuc1⟩
    rw [thunkOf_app_iff] at htsuc1 htsuc2
    rcases htsuc1 with ⟨ts1, tv1, hss1, hts1, htv1⟩
    rcases htsuc2 with ⟨ts2, tv2, hss2, hts2, htv2⟩
    rw [thunkOf_trm_iff] at htlt htmul0 hts1 hts2
    rw [thunkOf_var_iff] at htn1 htv1 htv2
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
      at htn1 htv1 htv2
    have hns1 : IsNum (s + 1) tsuc1 :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hss1 (headSteps_appL tv1 hts1))
        (isNum_succT (IsNum.of_headSteps htv1 hts))
    have hns2 : IsNum (s + 1) tsuc2 :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hss2 (headSteps_appL tv2 hts2))
        (isNum_succT (IsNum.of_headSteps htv2 hts))
    have hmul_num : IsNum ((s + 1) * (s + 1)) tmul :=
      IsNum.of_headSteps
        (Relation.ReflTransGen.trans hsm
          (headSteps_appL tsuc2 (Relation.ReflTransGen.trans hsm1 (headSteps_appL tsuc1 htmul0))))
        (isNum_mulT hns1 hns2)
    have hcond_bool : IsBool (decide (n < (s + 1) * (s + 1))) tcond :=
      IsBool.of_headSteps
        (Relation.ReflTransGen.trans hsc
          (headSteps_appL tmul (Relation.ReflTransGen.trans hsc1 (headSteps_appL tn1 htlt))))
        (isBool_ltT (IsNum.of_headSteps htn1 htn) hmul_num)
    have hnotlt : ¬ (n < (s + 1) * (s + 1)) := by
      have h1 : (s + 1) * (s + 1) ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul hslt hslt
      have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      omega
    rw [decide_eq_false hnotlt] at hcond_bool
    rw [thunkOf_app_iff] at htF
    rcases htF with ⟨tfn, tsuc3, hsF, htfn, htsuc3⟩
    rw [thunkOf_app_iff] at htfn
    rcases htfn with ⟨tf', tn2, hsf, htf', htn2⟩
    rw [thunkOf_app_iff] at htsuc3
    rcases htsuc3 with ⟨ts3, tv3, hss3, hts3, htv3⟩
    rw [thunkOf_trm_iff] at hts3
    rw [thunkOf_var_iff] at htf' htn2 htv3
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at htf' htn2 htv3
    have hns3 : IsNum (s + 1) tsuc3 :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hss3 (headSteps_appL tv3 hts3))
        (isNum_succT (IsNum.of_headSteps htv3 hts))
    have h0 : HeadSteps (.app (.app f tn) ts) (.app (.app tf' tn2) tsuc3) :=
      Relation.ReflTransGen.trans
        (headSteps_appL ts (headSteps_appL tn hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst
          (Relation.ReflTransGen.trans (headSteps_appL tF hst1)
            (Relation.ReflTransGen.trans (hcond_bool tT tF)
              (Relation.ReflTransGen.trans hsF (headSteps_appL tsuc3 hsf)))))
    exact IsNum.of_headSteps h0
      (ih n (s + 1) hslt (by omega) (IsFix.of_headSteps htf' hf')
        (IsNum.of_headSteps htn2 htn) hns3)

lemma isNum_sqrtT {n : ℕ} {tn : Tree} (hn : IsNum n tn) :
    IsNum (Nat.sqrt n) (.app sqrtT tn) := by
  have hlam := thunkOf_lam1 (.app (.app (.trm sqrtAuxT) (.var 0)) (.trm zeroT))
    (by intro w hw; simp [hasVar] at hw; subst hw; simp) tn
  rw [thunkOf_app_iff] at hlam
  rcases hlam with ⟨t1, tz, hst, ht1, htz⟩
  rw [thunkOf_app_iff] at ht1
  rcases ht1 with ⟨tsq, tn1, hst1, htsq, htn1⟩
  rw [thunkOf_trm_iff] at htsq htz
  rw [thunkOf_var_iff] at htn1
  simp only [Function.update_self] at htn1
  have h0 : HeadSteps (.app sqrtT tn) (.app (.app sqrtAuxT tn1) tz) :=
    Relation.ReflTransGen.trans hst
      (headSteps_appL tz (Relation.ReflTransGen.trans hst1 (headSteps_appL tn1 htsq)))
  exact IsNum.of_headSteps h0
    (isNum_sqrtAux (Nat.sqrt n) n 0 (Nat.zero_le _) (Nat.sub_zero _)
      (isFix_fixOf sqrtStep) (IsNum.of_headSteps htn1 hn) (IsNum.of_headSteps htz isNum_zeroT))

def unpairLTerm : Tree :=
  lam [0]
    (.app (abs 1 (.app (abs 2
        (.app (.app (.app (.app (.trm ltT) (.var 2)) (.var 1)) (.var 2)) (.var 1)))
      (.app (.app (.trm subT) (.var 0)) (.app (.app (.trm mulT) (.var 1)) (.var 1)))))
      (.app (.trm sqrtT) (.var 0)))

def unpairRTerm : Tree :=
  lam [0]
    (.app (abs 1 (.app (abs 2
        (.app (.app (.app (.app (.trm ltT) (.var 2)) (.var 1)) (.var 1))
          (.app (.app (.trm subT) (.var 2)) (.var 1))))
      (.app (.app (.trm subT) (.var 0)) (.app (.app (.trm mulT) (.var 1)) (.var 1)))))
      (.app (.trm sqrtT) (.var 0)))

lemma isNum_unpairLTerm {n : ℕ} {tn : Tree} (hn : IsNum n tn) :
    IsNum (Nat.unpair n).1 (.app unpairLTerm tn) := by
  let body2 : Lam := .app (.app (.app (.app (.trm ltT) (.var 2)) (.var 1)) (.var 2)) (.var 1)
  let exprR : Lam := .app (.app (.trm subT) (.var 0)) (.app (.app (.trm mulT) (.var 1)) (.var 1))
  let body1 : Lam := .app (abs 2 body2) exprR
  have hlam := thunkOf_lam1 (.app (abs 1 body1) (.app (.trm sqrtT) (.var 0))) (by
    intro w hw
    simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw
    rcases hw with hw1 | (hw0 | rfl)
    · by_cases h1 : w = 1
      · subst h1; rw [hasVar_abs_self] at hw1; cases hw1
      · rw [isClosed_abs_aux 1 _ w h1] at hw1
        simp only [body1, hasVar, Bool.or_eq_true] at hw1
        rcases hw1 with hw2 | hwr
        · by_cases h2 : w = 2
          · subst h2; rw [hasVar_abs_self] at hw2; cases hw2
          · rw [isClosed_abs_aux 2 _ w h2] at hw2
            simp [body2, hasVar] at hw2
            omega
        · simp [exprR, hasVar] at hwr ⊢
          omega
    · cases hw0
    · simp) tn
  rw [thunkOf_app_iff] at hlam
  rcases hlam with ⟨tf1, tsq, hst, htf1, htsq⟩
  rw [thunkOf_app_iff] at htsq
  rcases htsq with ⟨tsq0, tn0, hssq, htsq0, htn0⟩
  rw [thunkOf_trm_iff] at htsq0
  rw [thunkOf_var_iff] at htn0
  simp only [Function.update_self] at htn0
  have hsq_num : IsNum (Nat.sqrt n) tsq :=
    IsNum.of_headSteps (Relation.ReflTransGen.trans hssq (headSteps_appL tn0 htsq0))
      (isNum_sqrtT (IsNum.of_headSteps htn0 hn))
  have hb1 := thunkOf_abs_app _ 1 tsq body1 htf1
  rw [thunkOf_app_iff] at hb1
  rcases hb1 with ⟨tf2, tr, hsb1, htf2, htr⟩
  -- Evaluate tr : IsNum (n - s * s)
  rw [thunkOf_app_iff] at htr
  rcases htr with ⟨tsubn, tmul, hsr, htsubn, htmul⟩
  rw [thunkOf_app_iff] at htsubn
  rcases htsubn with ⟨tsub0, tn1, hsr1, htsub0, htn1⟩
  rw [thunkOf_app_iff] at htmul
  rcases htmul with ⟨tmul1, ts1, hsm, htmul1, hts1⟩
  rw [thunkOf_app_iff] at htmul1
  rcases htmul1 with ⟨tmul0, ts2, hsm1, htmul0, hts2⟩
  rw [thunkOf_trm_iff] at htsub0 htmul0
  rw [thunkOf_var_iff] at htn1 hts1 hts2
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
    at htn1 hts1 hts2
  have hss_num : IsNum (Nat.sqrt n * Nat.sqrt n) tmul :=
    IsNum.of_headSteps
      (Relation.ReflTransGen.trans hsm
        (headSteps_appL ts1 (Relation.ReflTransGen.trans hsm1 (headSteps_appL ts2 htmul0))))
      (isNum_mulT (IsNum.of_headSteps hts2 hsq_num) (IsNum.of_headSteps hts1 hsq_num))
  have hr_num : IsNum (n - Nat.sqrt n * Nat.sqrt n) tr :=
    IsNum.of_headSteps
      (Relation.ReflTransGen.trans hsr
        (headSteps_appL tmul (Relation.ReflTransGen.trans hsr1 (headSteps_appL tn1 htsub0))))
      (isNum_subT (IsNum.of_headSteps htn1 hn) hss_num)
  have hb2 := thunkOf_abs_app _ 2 tr body2 htf2
  rw [thunkOf_app_iff] at hb2
  rcases hb2 with ⟨t1, tF, hsb2, ht1, htF⟩
  rw [thunkOf_app_iff] at ht1
  rcases ht1 with ⟨tcond, tT, hsb21, htcond, htT⟩
  rw [thunkOf_app_iff] at htcond
  rcases htcond with ⟨tltr, ts3, hsc, htltr, hts3⟩
  rw [thunkOf_app_iff] at htltr
  rcases htltr with ⟨tlt0, tr1, hsc1, htlt0, htr1⟩
  rw [thunkOf_trm_iff] at htlt0
  rw [thunkOf_var_iff] at htr1 hts3 htT htF
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
    at htr1 hts3 htT htF
  have hcond_bool : IsBool (decide (n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n)) tcond :=
    IsBool.of_headSteps
      (Relation.ReflTransGen.trans hsc
        (headSteps_appL ts3 (Relation.ReflTransGen.trans hsc1 (headSteps_appL tr1 htlt0))))
      (isBool_ltT (IsNum.of_headSteps htr1 hr_num) (IsNum.of_headSteps hts3 hsq_num))
  have h0 : HeadSteps (.app unpairLTerm tn)
      (if decide (n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n) then tT else tF) :=
    Relation.ReflTransGen.trans hst
      (Relation.ReflTransGen.trans hsb1
        (Relation.ReflTransGen.trans hsb2
          (Relation.ReflTransGen.trans (headSteps_appL tF hsb21) (hcond_bool tT tF))))
  dsimp [Nat.unpair]
  by_cases hlt : n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n
  · simp only [hlt, decide_true, ↓reduceIte] at h0 ⊢
    exact IsNum.of_headSteps (Relation.ReflTransGen.trans h0 htT) hr_num
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    exact IsNum.of_headSteps (Relation.ReflTransGen.trans h0 htF) hsq_num

lemma isNum_unpairRTerm {n : ℕ} {tn : Tree} (hn : IsNum n tn) :
    IsNum (Nat.unpair n).2 (.app unpairRTerm tn) := by
  let body2 : Lam := .app (.app (.app (.app (.trm ltT) (.var 2)) (.var 1)) (.var 1))
    (.app (.app (.trm subT) (.var 2)) (.var 1))
  let exprR : Lam := .app (.app (.trm subT) (.var 0)) (.app (.app (.trm mulT) (.var 1)) (.var 1))
  let body1 : Lam := .app (abs 2 body2) exprR
  have hlam := thunkOf_lam1 (.app (abs 1 body1) (.app (.trm sqrtT) (.var 0))) (by
    intro w hw
    simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw
    rcases hw with hw1 | (hw0 | rfl)
    · by_cases h1 : w = 1
      · subst h1; rw [hasVar_abs_self] at hw1; cases hw1
      · rw [isClosed_abs_aux 1 _ w h1] at hw1
        simp only [body1, hasVar, Bool.or_eq_true] at hw1
        rcases hw1 with hw2 | hwr
        · by_cases h2 : w = 2
          · subst h2; rw [hasVar_abs_self] at hw2; cases hw2
          · rw [isClosed_abs_aux 2 _ w h2] at hw2
            simp [body2, hasVar] at hw2
            omega
        · simp [exprR, hasVar] at hwr ⊢
          omega
    · cases hw0
    · simp) tn
  rw [thunkOf_app_iff] at hlam
  rcases hlam with ⟨tf1, tsq, hst, htf1, htsq⟩
  rw [thunkOf_app_iff] at htsq
  rcases htsq with ⟨tsq0, tn0, hssq, htsq0, htn0⟩
  rw [thunkOf_trm_iff] at htsq0
  rw [thunkOf_var_iff] at htn0
  simp only [Function.update_self] at htn0
  have hsq_num : IsNum (Nat.sqrt n) tsq :=
    IsNum.of_headSteps (Relation.ReflTransGen.trans hssq (headSteps_appL tn0 htsq0))
      (isNum_sqrtT (IsNum.of_headSteps htn0 hn))
  have hb1 := thunkOf_abs_app _ 1 tsq body1 htf1
  rw [thunkOf_app_iff] at hb1
  rcases hb1 with ⟨tf2, tr, hsb1, htf2, htr⟩
  rw [thunkOf_app_iff] at htr
  rcases htr with ⟨tsubn, tmul, hsr, htsubn, htmul⟩
  rw [thunkOf_app_iff] at htsubn
  rcases htsubn with ⟨tsub0, tn1, hsr1, htsub0, htn1⟩
  rw [thunkOf_app_iff] at htmul
  rcases htmul with ⟨tmul1, ts1, hsm, htmul1, hts1⟩
  rw [thunkOf_app_iff] at htmul1
  rcases htmul1 with ⟨tmul0, ts2, hsm1, htmul0, hts2⟩
  rw [thunkOf_trm_iff] at htsub0 htmul0
  rw [thunkOf_var_iff] at htn1 hts1 hts2
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
    at htn1 hts1 hts2
  have hss_num : IsNum (Nat.sqrt n * Nat.sqrt n) tmul :=
    IsNum.of_headSteps
      (Relation.ReflTransGen.trans hsm
        (headSteps_appL ts1 (Relation.ReflTransGen.trans hsm1 (headSteps_appL ts2 htmul0))))
      (isNum_mulT (IsNum.of_headSteps hts2 hsq_num) (IsNum.of_headSteps hts1 hsq_num))
  have hr_num : IsNum (n - Nat.sqrt n * Nat.sqrt n) tr :=
    IsNum.of_headSteps
      (Relation.ReflTransGen.trans hsr
        (headSteps_appL tmul (Relation.ReflTransGen.trans hsr1 (headSteps_appL tn1 htsub0))))
      (isNum_subT (IsNum.of_headSteps htn1 hn) hss_num)
  have hb2 := thunkOf_abs_app _ 2 tr body2 htf2
  rw [thunkOf_app_iff] at hb2
  rcases hb2 with ⟨t1, tF, hsb2, ht1, htF⟩
  rw [thunkOf_app_iff] at ht1
  rcases ht1 with ⟨tcond, tT, hsb21, htcond, htT⟩
  rw [thunkOf_app_iff] at htcond
  rcases htcond with ⟨tltr, ts3, hsc, htltr, hts3⟩
  rw [thunkOf_app_iff] at htltr
  rcases htltr with ⟨tlt0, tr1, hsc1, htlt0, htr1⟩
  rw [thunkOf_trm_iff] at htlt0
  rw [thunkOf_var_iff] at htr1 hts3 htT
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at htr1 hts3 htT
  have hcond_bool : IsBool (decide (n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n)) tcond :=
    IsBool.of_headSteps
      (Relation.ReflTransGen.trans hsc
        (headSteps_appL ts3 (Relation.ReflTransGen.trans hsc1 (headSteps_appL tr1 htlt0))))
      (isBool_ltT (IsNum.of_headSteps htr1 hr_num) (IsNum.of_headSteps hts3 hsq_num))
  have h0 : HeadSteps (.app unpairRTerm tn)
      (if decide (n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n) then tT else tF) :=
    Relation.ReflTransGen.trans hst
      (Relation.ReflTransGen.trans hsb1
        (Relation.ReflTransGen.trans hsb2
          (Relation.ReflTransGen.trans (headSteps_appL tF hsb21) (hcond_bool tT tF))))
  dsimp [Nat.unpair]
  by_cases hlt : n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n
  · simp only [hlt, decide_true, ↓reduceIte] at h0 ⊢
    exact IsNum.of_headSteps (Relation.ReflTransGen.trans h0 htT) hsq_num
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    rw [thunkOf_app_iff] at htF
    rcases htF with ⟨tsubr, ts4, hsF, htsubr, hts4⟩
    rw [thunkOf_app_iff] at htsubr
    rcases htsubr with ⟨tsub1, tr2, hsF1, htsub1, htr2⟩
    rw [thunkOf_trm_iff] at htsub1
    rw [thunkOf_var_iff] at htr2 hts4
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at htr2 hts4
    exact IsNum.of_headSteps
      (Relation.ReflTransGen.trans h0
        (Relation.ReflTransGen.trans hsF
          (headSteps_appL ts4 (Relation.ReflTransGen.trans hsF1 (headSteps_appL tr2 htsub1)))))
      (isNum_subT (IsNum.of_headSteps htr2 hr_num) (IsNum.of_headSteps hts4 hsq_num))

/-! ### 5.5 Compiling `Nat.Partrec.Code` into pure SKI -/

def precStep (F G : Tree) : Tree :=
  lam [0, 1, 2]
    (.app (.app (.var 2) (.app (.trm F) (.var 1)))
      (abs 3 (.app (.trm G) (.app (.app (.trm pairT) (.var 1))
        (.app (.app (.trm pairT) (.var 3)) (.app (.app (.var 0) (.var 1)) (.var 3)))))))

def rfindStep (F : Tree) : Tree :=
  lam [0, 1, 2]
    (.app (.app (.app (.trm isZeroT) (.app (.trm F) (.app (.app (.trm pairT) (.var 1)) (.var 2))))
      (.var 2))
      (.app (.app (.var 0) (.var 1)) (.app (.trm succT) (.var 2))))

def compCode : Nat.Partrec.Code → Tree
  | .zero => lam [0] (.trm zeroT)
  | .succ => succT
  | .left => unpairLTerm
  | .right => unpairRTerm
  | .pair cf cg =>
      lam [0] (.app (.app (.trm pairT) (.app (.trm (compCode cf)) (.var 0)))
        (.app (.trm (compCode cg)) (.var 0)))
  | .comp cf cg =>
      lam [0] (.app (.trm (compCode cf)) (.app (.trm (compCode cg)) (.var 0)))
  | .prec cf cg =>
      lam [0] (.app (.app (.trm (fixOf (precStep (compCode cf) (compCode cg))))
        (.app (.trm unpairLTerm) (.var 0))) (.app (.trm unpairRTerm) (.var 0)))
  | .rfind' cf =>
      lam [0] (.app (.app (.trm (fixOf (rfindStep (compCode cf))))
        (.app (.trm unpairLTerm) (.var 0))) (.app (.trm unpairRTerm) (.var 0)))

lemma isNum_precAux (F G : Tree) (cf cg : Nat.Partrec.Code)
    (hF : ∀ {n m : ℕ} {t : Tree}, IsNum n t → m ∈ cf.eval n → IsNum m (.app F t))
    (hG : ∀ {n m : ℕ} {t : Tree}, IsNum n t → m ∈ cg.eval n → IsNum m (.app G t)) :
    ∀ (m a res : ℕ) {f ta tm : Tree},
      IsFix (precStep F G) f → IsNum a ta → IsNum m tm →
      res ∈ Nat.rec (motive := fun _ => Part ℕ) (cf.eval a)
        (fun y IH => do let i ← IH; cg.eval (Nat.pair a (Nat.pair y i))) m →
      IsNum res (.app (.app f ta) tm) := by
  intro m
  induction m with
  | zero =>
    intro a res f ta tm hf hta htm hres
    rcases hf.unfold with ⟨f', _, hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.var 2) (.app (.trm F) (.var 1)))
        (abs 3 (.app (.trm G) (.app (.app (.trm pairT) (.var 1))
          (.app (.app (.trm pairT) (.var 3)) (.app (.app (.var 0) (.var 1)) (.var 3)))))))
      (by
        intro w hw
        simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with (rfl | (hw0 | rfl)) | hw2
        · simp
        · cases hw0
        · simp
        · by_cases h3 : w = 3
          · subst h3; rw [hasVar_abs_self] at hw2; cases hw2
          · rw [isClosed_abs_aux 3 _ w h3] at hw2
            simp [hasVar] at hw2 ⊢
            omega)
      f' ta tm
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, ts, hst, ht1, _⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tm', tFa, hst1, htm', htFa⟩
    rw [thunkOf_app_iff] at htFa
    rcases htFa with ⟨tF0, ta1, hsF, htF0, hta1⟩
    rw [thunkOf_trm_iff] at htF0
    rw [thunkOf_var_iff] at htm' hta1
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at htm' hta1
    have h0 : HeadSteps (.app (.app f ta) tm) (.app F ta1) :=
      Relation.ReflTransGen.trans
        (headSteps_appL tm (headSteps_appL ta hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst
          (Relation.ReflTransGen.trans (headSteps_appL ts hst1)
            (Relation.ReflTransGen.trans ((IsNum.of_headSteps htm' htm) tFa ts)
              (Relation.ReflTransGen.trans hsF (headSteps_appL ta1 htF0)))))
    exact IsNum.of_headSteps h0 (hF (IsNum.of_headSteps hta1 hta) hres)
  | succ m ih =>
    intro a res f ta tm hf hta htm hres
    simp only [Bind.bind, Part.mem_bind_iff] at hres
    rcases hres with ⟨i, hi, hcg⟩
    rcases hf.unfold with ⟨f', hf', hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.var 2) (.app (.trm F) (.var 1)))
        (abs 3 (.app (.trm G) (.app (.app (.trm pairT) (.var 1))
          (.app (.app (.trm pairT) (.var 3)) (.app (.app (.var 0) (.var 1)) (.var 3)))))))
      (by
        intro w hw
        simp only [hasVar, Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with (rfl | (hw0 | rfl)) | hw2
        · simp
        · cases hw0
        · simp
        · by_cases h3 : w = 3
          · subst h3; rw [hasVar_abs_self] at hw2; cases hw2
          · rw [isClosed_abs_aux 3 _ w h3] at hw2
            simp [hasVar] at hw2 ⊢
            omega)
      f' ta tm
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, ts, hst, ht1, hts⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tm', tz, hst1, htm', _⟩
    rw [thunkOf_var_iff] at htm'
    simp only [Function.update_self] at htm'
    rcases (IsNum.of_headSteps htm' htm) tz ts with ⟨um, hum, hstep⟩
    have hbody := thunkOf_abs_app _ 3 um
      (.app (.trm G) (.app (.app (.trm pairT) (.var 1))
        (.app (.app (.trm pairT) (.var 3)) (.app (.app (.var 0) (.var 1)) (.var 3))))) hts
    rw [thunkOf_app_iff] at hbody
    rcases hbody with ⟨tG0, tp1, hsb, htG0, htp1⟩
    rw [thunkOf_app_iff] at htp1
    rcases htp1 with ⟨tp1a, tp2, hsp1, htp1a, htp2⟩
    rw [thunkOf_app_iff] at htp1a
    rcases htp1a with ⟨tp01, ta1, hsp11, htp01, hta1⟩
    rw [thunkOf_app_iff] at htp2
    rcases htp2 with ⟨tp2m, trec, hsp2, htp2m, htrec⟩
    rw [thunkOf_app_iff] at htp2m
    rcases htp2m with ⟨tp02, tm1, hsp21, htp02, htm1⟩
    rw [thunkOf_app_iff] at htrec
    rcases htrec with ⟨tfa, tm2, hsr, htfa, htm2⟩
    rw [thunkOf_app_iff] at htfa
    rcases htfa with ⟨tf', ta2, hsf, htf', hta2⟩
    rw [thunkOf_trm_iff] at htG0 htp01 htp02
    rw [thunkOf_var_iff] at hta1 htm1 htf' hta2 htm2
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at hta1 htm1 htf' hta2 htm2
    have hrec_num : IsNum i trec :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hsr (headSteps_appL tm2 hsf))
        (ih a i (IsFix.of_headSteps htf' hf') (IsNum.of_headSteps hta2 hta)
          (IsNum.of_headSteps htm2 hum) hi)
    have hp2_num : IsNum (Nat.pair m i) tp2 :=
      IsNum.of_headSteps
        (Relation.ReflTransGen.trans hsp2
          (headSteps_appL trec (Relation.ReflTransGen.trans hsp21 (headSteps_appL tm1 htp02))))
        (isNum_pairT (IsNum.of_headSteps htm1 hum) hrec_num)
    have hp1_num : IsNum (Nat.pair a (Nat.pair m i)) tp1 :=
      IsNum.of_headSteps
        (Relation.ReflTransGen.trans hsp1
          (headSteps_appL tp2 (Relation.ReflTransGen.trans hsp11 (headSteps_appL ta1 htp01))))
        (isNum_pairT (IsNum.of_headSteps hta1 hta) hp2_num)
    have h0 : HeadSteps (.app (.app f ta) tm) (.app G tp1) :=
      Relation.ReflTransGen.trans
        (headSteps_appL tm (headSteps_appL ta hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst
          (Relation.ReflTransGen.trans (headSteps_appL ts hst1)
            (Relation.ReflTransGen.trans hstep
              (Relation.ReflTransGen.trans hsb (headSteps_appL tp1 htG0)))))
    exact IsNum.of_headSteps h0 (hG hp1_num hcg)

lemma isNum_rfindAux (F : Tree) (cf : Nat.Partrec.Code)
    (hF : ∀ {n m : ℕ} {t : Tree}, IsNum n t → m ∈ cf.eval n → IsNum m (.app F t)) :
    ∀ (d a k res : ℕ) {f ta tk : Tree},
      k ≤ res → res - k = d →
      0 ∈ cf.eval (Nat.pair a res) →
      (∀ j, k ≤ j → j < res → ∃ v, v ≠ 0 ∧ v ∈ cf.eval (Nat.pair a j)) →
      IsFix (rfindStep F) f → IsNum a ta → IsNum k tk →
      IsNum res (.app (.app f ta) tk) := by
  intro d
  induction d with
  | zero =>
    intro a k res f ta tk hle hd hzero _ hf hta htk
    have hk : k = res := by omega
    subst hk
    rcases hf.unfold with ⟨f', _, hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.app (.trm isZeroT) (.app (.trm F) (.app (.app (.trm pairT) (.var 1)) (.var 2))))
        (.var 2))
        (.app (.app (.var 0) (.var 1)) (.app (.trm succT) (.var 2))))
      (by intro w hw; simp [hasVar] at hw ⊢; omega)
      f' ta tk
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, tF, hst, ht1, _⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tcond, tT, hst1, htcond, htT⟩
    rw [thunkOf_app_iff] at htcond
    rcases htcond with ⟨tiz, tFp, hsc, htiz, htFp⟩
    rw [thunkOf_app_iff] at htFp
    rcases htFp with ⟨tF0, tp, hsF, htF0, htp⟩
    rw [thunkOf_app_iff] at htp
    rcases htp with ⟨tpa, tk1, hsp, htpa, htk1⟩
    rw [thunkOf_app_iff] at htpa
    rcases htpa with ⟨tp0, ta1, hsp1, htp0, hta1⟩
    rw [thunkOf_trm_iff] at htiz htF0 htp0
    rw [thunkOf_var_iff] at hta1 htk1 htT
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
      at hta1 htk1 htT
    have hp_num : IsNum (Nat.pair a k) tp :=
      IsNum.of_headSteps
        (Relation.ReflTransGen.trans hsp
          (headSteps_appL tk1 (Relation.ReflTransGen.trans hsp1 (headSteps_appL ta1 htp0))))
        (isNum_pairT (IsNum.of_headSteps hta1 hta) (IsNum.of_headSteps htk1 htk))
    have hFp_num : IsNum 0 tFp :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hsF (headSteps_appL tp htF0))
        (hF hp_num hzero)
    have hcond_bool : IsBool true tcond := by
      have hb := isBool_isZeroT hFp_num
      simpa using IsBool.of_headSteps (Relation.ReflTransGen.trans hsc (headSteps_appL tFp htiz)) hb
    have h0 : HeadSteps (.app (.app f ta) tk) tk :=
      Relation.ReflTransGen.trans
        (headSteps_appL tk (headSteps_appL ta hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst
          (Relation.ReflTransGen.trans (headSteps_appL tF hst1)
            (Relation.ReflTransGen.trans (hcond_bool tT tF) htT)))
    exact IsNum.of_headSteps h0 htk
  | succ d ih =>
    intro a k res f ta tk hle hd hzero hprev hf hta htk
    have hklt : k < res := by omega
    obtain ⟨v, hvne, hvmem⟩ := hprev k le_rfl hklt
    rcases hf.unfold with ⟨f', hf', hpos⟩
    have hlam := thunkOf_lam3
      (.app (.app (.app (.trm isZeroT) (.app (.trm F) (.app (.app (.trm pairT) (.var 1)) (.var 2))))
        (.var 2))
        (.app (.app (.var 0) (.var 1)) (.app (.trm succT) (.var 2))))
      (by intro w hw; simp [hasVar] at hw ⊢; omega)
      f' ta tk
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, tF, hst, ht1, htF⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tcond, tT, hst1, htcond, _⟩
    rw [thunkOf_app_iff] at htcond
    rcases htcond with ⟨tiz, tFp, hsc, htiz, htFp⟩
    rw [thunkOf_app_iff] at htFp
    rcases htFp with ⟨tF0, tp, hsF, htF0, htp⟩
    rw [thunkOf_app_iff] at htp
    rcases htp with ⟨tpa, tk1, hsp, htpa, htk1⟩
    rw [thunkOf_app_iff] at htpa
    rcases htpa with ⟨tp0, ta1, hsp1, htp0, hta1⟩
    rw [thunkOf_trm_iff] at htiz htF0 htp0
    rw [thunkOf_var_iff] at hta1 htk1
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at hta1 htk1
    have hp_num : IsNum (Nat.pair a k) tp :=
      IsNum.of_headSteps
        (Relation.ReflTransGen.trans hsp
          (headSteps_appL tk1 (Relation.ReflTransGen.trans hsp1 (headSteps_appL ta1 htp0))))
        (isNum_pairT (IsNum.of_headSteps hta1 hta) (IsNum.of_headSteps htk1 htk))
    have hFp_num : IsNum v tFp :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hsF (headSteps_appL tp htF0))
        (hF hp_num hvmem)
    have hcond_bool : IsBool false tcond := by
      have hb := isBool_isZeroT hFp_num
      rw [decide_eq_false hvne] at hb
      exact IsBool.of_headSteps (Relation.ReflTransGen.trans hsc (headSteps_appL tFp htiz)) hb
    rw [thunkOf_app_iff] at htF
    rcases htF with ⟨tfa, tsuc, hsF2, htfa, htsuc⟩
    rw [thunkOf_app_iff] at htfa
    rcases htfa with ⟨tf', ta2, hsf, htf', hta2⟩
    rw [thunkOf_app_iff] at htsuc
    rcases htsuc with ⟨ts0, tk2, hss, hts0, htk2⟩
    rw [thunkOf_trm_iff] at hts0
    rw [thunkOf_var_iff] at htf' hta2 htk2
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at htf' hta2 htk2
    have hsuc_num : IsNum (k + 1) tsuc :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hss (headSteps_appL tk2 hts0))
        (isNum_succT (IsNum.of_headSteps htk2 htk))
    have h0 : HeadSteps (.app (.app f ta) tk) (.app (.app tf' ta2) tsuc) :=
      Relation.ReflTransGen.trans
        (headSteps_appL tk (headSteps_appL ta hpos.to_reflTransGen))
        (Relation.ReflTransGen.trans hst
          (Relation.ReflTransGen.trans (headSteps_appL tF hst1)
            (Relation.ReflTransGen.trans (hcond_bool tT tF)
              (Relation.ReflTransGen.trans hsF2 (headSteps_appL tsuc hsf)))))
    exact IsNum.of_headSteps h0
      (ih a (k + 1) res (by omega) (by omega) hzero
        (fun j hj1 hj2 => hprev j (by omega) hj2)
        (IsFix.of_headSteps htf' hf') (IsNum.of_headSteps hta2 hta) hsuc_num)

theorem compCode_spec (c : Nat.Partrec.Code) :
    ∀ {n m : ℕ} {t : Tree}, IsNum n t → m ∈ c.eval n → IsNum m (.app (compCode c) t) := by
  induction c with
  | zero =>
    intro n m t _ hm
    have hm0 : m ∈ Part.some 0 := hm
    rw [Part.mem_some_iff] at hm0
    subst hm0
    have hlam := thunkOf_lam1 (.trm zeroT) (by intro w hw; simp [hasVar] at hw) t
    rw [thunkOf_trm_iff] at hlam
    exact IsNum.of_headSteps hlam isNum_zeroT
  | succ =>
    intro n m t ht hm
    simp [Nat.Partrec.Code.eval] at hm
    subst hm
    exact isNum_succT ht
  | left =>
    intro n m t ht hm
    simp [Nat.Partrec.Code.eval] at hm
    subst hm
    exact isNum_unpairLTerm ht
  | right =>
    intro n m t ht hm
    simp [Nat.Partrec.Code.eval] at hm
    subst hm
    exact isNum_unpairRTerm ht
  | pair cf cg ihf ihg =>
    intro n m t ht hm
    dsimp [Nat.Partrec.Code.eval] at hm
    rcases hm with ⟨⟨h1, h2⟩, rfl⟩
    rcases (Part.mem_map_iff Nat.pair).1 (Part.get_mem h1) with ⟨a, ha, hfa⟩
    have hm2 : (Part.map Nat.pair (cf.eval n) <*> cg.eval n).get ⟨h1, h2⟩ ∈
        Part.map ((Part.map Nat.pair (cf.eval n)).get h1) (cg.eval n) := Part.get_mem h2
    rw [← hfa] at hm2
    rcases (Part.mem_map_iff (Nat.pair a)).1 hm2 with ⟨b, hb, hpair⟩
    rw [← hpair]
    have hlam := thunkOf_lam1
      (.app (.app (.trm pairT) (.app (.trm (compCode cf)) (.var 0)))
        (.app (.trm (compCode cg)) (.var 0)))
      (by intro w hw; simp [hasVar] at hw; subst hw; simp) t
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨tp1, tgn, hst, htp1, htgn⟩
    rw [thunkOf_app_iff] at htp1
    rcases htp1 with ⟨tp0, tfn, hst1, htp0, htfn⟩
    rw [thunkOf_app_iff] at htfn htgn
    rcases htfn with ⟨tf0, tn1, hsf, htf0, htn1⟩
    rcases htgn with ⟨tg0, tn2, hsg, htg0, htn2⟩
    rw [thunkOf_trm_iff] at htp0 htf0 htg0
    rw [thunkOf_var_iff] at htn1 htn2
    simp only [Function.update_self] at htn1 htn2
    have hfa : IsNum a tfn :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hsf (headSteps_appL tn1 htf0))
        (ihf (IsNum.of_headSteps htn1 ht) ha)
    have hgb : IsNum b tgn :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hsg (headSteps_appL tn2 htg0))
        (ihg (IsNum.of_headSteps htn2 ht) hb)
    exact IsNum.of_headSteps
      (Relation.ReflTransGen.trans hst
        (headSteps_appL tgn (Relation.ReflTransGen.trans hst1 (headSteps_appL tfn htp0))))
      (isNum_pairT hfa hgb)
  | comp cf cg ihf ihg =>
    intro n m t ht hm
    dsimp [Nat.Partrec.Code.eval] at hm
    rcases hm with ⟨⟨h1, h2⟩, rfl⟩
    let k := (cg.eval n).get h1
    have hk : k ∈ cg.eval n := Part.get_mem h1
    have hfm : (cf.eval k).get h2 ∈ cf.eval k := Part.get_mem h2
    have hlam := thunkOf_lam1
      (.app (.trm (compCode cf)) (.app (.trm (compCode cg)) (.var 0)))
      (by intro w hw; simp [hasVar] at hw; subst hw; simp) t
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨tf0, tgn, hst, htf0, htgn⟩
    rw [thunkOf_app_iff] at htgn
    rcases htgn with ⟨tg0, tn1, hsg, htg0, htn1⟩
    rw [thunkOf_trm_iff] at htf0 htg0
    rw [thunkOf_var_iff] at htn1
    simp only [Function.update_self] at htn1
    have hgk : IsNum k tgn :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hsg (headSteps_appL tn1 htg0))
        (ihg (IsNum.of_headSteps htn1 ht) hk)
    exact IsNum.of_headSteps
      (Relation.ReflTransGen.trans hst (headSteps_appL tgn htf0))
      (ihf hgk hfm)
  | prec cf cg ihf ihg =>
    intro n m t ht hm
    rw [Nat.Partrec.Code.eval.eq_7] at hm
    dsimp [Nat.unpaired] at hm
    have hlam := thunkOf_lam1
      (.app (.app (.trm (fixOf (precStep (compCode cf) (compCode cg))))
        (.app (.trm unpairLTerm) (.var 0))) (.app (.trm unpairRTerm) (.var 0)))
      (by intro w hw; simp [hasVar] at hw; subst hw; simp) t
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, tr, hst, ht1, htr⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tfx, tl, hst1, htfx, htl⟩
    rw [thunkOf_app_iff] at htl htr
    rcases htl with ⟨tl0, tn1, hsl, htl0, htn1⟩
    rcases htr with ⟨tr0, tn2, hsr, htr0, htn2⟩
    rw [thunkOf_trm_iff] at htfx htl0 htr0
    rw [thunkOf_var_iff] at htn1 htn2
    simp only [Function.update_self] at htn1 htn2
    have hl_num : IsNum (Nat.unpair n).1 tl :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hsl (headSteps_appL tn1 htl0))
        (isNum_unpairLTerm (IsNum.of_headSteps htn1 ht))
    have hr_num : IsNum (Nat.unpair n).2 tr :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hsr (headSteps_appL tn2 htr0))
        (isNum_unpairRTerm (IsNum.of_headSteps htn2 ht))
    have h0 : HeadSteps (.app (compCode (cf.prec cg)) t)
        (.app (.app (fixOf (precStep (compCode cf) (compCode cg))) tl) tr) :=
      Relation.ReflTransGen.trans hst
        (headSteps_appL tr (Relation.ReflTransGen.trans hst1 (headSteps_appL tl htfx)))
    exact IsNum.of_headSteps h0
      (isNum_precAux (compCode cf) (compCode cg) cf cg ihf ihg (Nat.unpair n).2 (Nat.unpair n).1 m
        (isFix_fixOf _) hl_num hr_num hm)
  | rfind' cf ihf =>
    intro n res t ht hm
    rw [Nat.Partrec.Code.eval.eq_8] at hm
    dsimp [Nat.unpaired] at hm
    rw [Part.mem_map_iff] at hm
    rcases hm with ⟨x, hx, rfl⟩
    let p : ℕ →. Bool := fun n_1 =>
      Part.map (fun m => decide (m = 0))
        (cf.eval (Nat.pair (Nat.unpair n).1 (n_1 + (Nat.unpair n).2)))
    have hx' : x ∈ Nat.rfind p := hx
    rw [Nat.mem_rfind] at hx'
    rcases hx' with ⟨hzero, hprev⟩
    dsimp [p] at hzero hprev
    rw [Part.mem_map_iff] at hzero
    rcases hzero with ⟨z, hz, hzeq⟩
    have hz0 : z = 0 := of_decide_eq_true hzeq
    subst hz0
    have hprev' : ∀ j, (Nat.unpair n).2 ≤ j → j < x + (Nat.unpair n).2 →
        ∃ v, v ≠ 0 ∧ v ∈ cf.eval (Nat.pair (Nat.unpair n).1 j) := by
      intro j hj1 hj2
      have hlt : j - (Nat.unpair n).2 < x := by omega
      have hp := hprev hlt
      rw [Part.mem_map_iff] at hp
      rcases hp with ⟨v, hv, hveq⟩
      have hsub : j - (Nat.unpair n).2 + (Nat.unpair n).2 = j := by omega
      rw [hsub] at hv
      exact ⟨v, of_decide_eq_false hveq, hv⟩
    have hlam := thunkOf_lam1
      (.app (.app (.trm (fixOf (rfindStep (compCode cf))))
        (.app (.trm unpairLTerm) (.var 0))) (.app (.trm unpairRTerm) (.var 0)))
      (by intro w hw; simp [hasVar] at hw; subst hw; simp) t
    rw [thunkOf_app_iff] at hlam
    rcases hlam with ⟨t1, tr, hst, ht1, htr⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨tfx, tl, hst1, htfx, htl⟩
    rw [thunkOf_app_iff] at htl htr
    rcases htl with ⟨tl0, tn1, hsl, htl0, htn1⟩
    rcases htr with ⟨tr0, tn2, hsr, htr0, htn2⟩
    rw [thunkOf_trm_iff] at htfx htl0 htr0
    rw [thunkOf_var_iff] at htn1 htn2
    simp only [Function.update_self] at htn1 htn2
    have hl_num : IsNum (Nat.unpair n).1 tl :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hsl (headSteps_appL tn1 htl0))
        (isNum_unpairLTerm (IsNum.of_headSteps htn1 ht))
    have hr_num : IsNum (Nat.unpair n).2 tr :=
      IsNum.of_headSteps (Relation.ReflTransGen.trans hsr (headSteps_appL tn2 htr0))
        (isNum_unpairRTerm (IsNum.of_headSteps htn2 ht))
    have h0 : HeadSteps (.app (compCode cf.rfind') t)
        (.app (.app (fixOf (rfindStep (compCode cf))) tl) tr) :=
      Relation.ReflTransGen.trans hst
        (headSteps_appL tr (Relation.ReflTransGen.trans hst1 (headSteps_appL tl htfx)))
    exact IsNum.of_headSteps h0
      (isNum_rfindAux (compCode cf) cf ihf x (Nat.unpair n).1 (Nat.unpair n).2
        (x + (Nat.unpair n).2) (by omega) (by omega) hz hprev'
        (isFix_fixOf _) hl_num hr_num)

/-! ### 5.6 Realizing any computable ordinal as a proper rank -/

def rankLoopStep (E : Tree) : Tree :=
  lam [0, 1, 2, 3]
    (.app (.app (.app (.trm isZeroT) (.app (.trm E) (.app (.app (.trm pairT) (.var 2)) (.var 3))))
      (.app (.app (.app (.var 0) (.var 1)) (.var 2)) (.app (.trm succT) (.var 3))))
      (.app (.app (.app (.trm .Ω) (.app (.var 1) (.app (.trm succT) (.var 3))))
        (.app (.app (.app (.var 0) (.var 1)) (.var 2)) (.app (.trm succT) (.var 3))))
        (.app (.app (.app (.var 0) (.var 1)) (.var 2)) (.app (.trm succT) (.var 3)))))

def rankGenStep (E : Tree) : Tree :=
  lam [0, 1]
    (.app (.app (.app (.trm (fixOf (rankLoopStep E))) (.var 0)) (.var 1)) (.trm zeroT))

def IsGenApp (E : Tree) (c : ℕ) (q : Tree) : Prop :=
  ∃ self tc, IsFix (rankGenStep E) self ∧ IsNum c tc ∧ HeadSteps q (.app self tc)

lemma rankLoop_one_iter {E : Tree} {edgeFn : ℕ → ℕ}
    (hE : ∀ c n tp, IsNum (Nat.pair c n) tp → IsNum (edgeFn (Nat.pair c n)) (.app E tp))
    {c n : ℕ} {lp self tc tn : Tree}
    (hlp : IsFix (rankLoopStep E) lp) (hself : IsFix (rankGenStep E) self)
    (htc : IsNum c tc) (htn : IsNum n tn) :
    (edgeFn (Nat.pair c n) = 0 →
      ∃ lp' self' tc' tn',
        IsFix (rankLoopStep E) lp' ∧ IsFix (rankGenStep E) self' ∧
        IsNum c tc' ∧ IsNum (n + 1) tn' ∧
        HeadStepsPos (.app (.app (.app lp self) tc) tn)
          (.app (.app (.app lp' self') tc') tn')) ∧
    (edgeFn (Nat.pair c n) ≠ 0 →
      ∃ q nxt1 nxt2,
        IsGenApp E (n + 1) q ∧
        (∃ lp1 self1 tc1 tn1, IsFix (rankLoopStep E) lp1 ∧ IsFix (rankGenStep E) self1 ∧
          IsNum c tc1 ∧ IsNum (n + 1) tn1 ∧ HeadSteps nxt1 (.app (.app (.app lp1 self1) tc1) tn1)) ∧
        (∃ lp2 self2 tc2 tn2, IsFix (rankLoopStep E) lp2 ∧ IsFix (rankGenStep E) self2 ∧
          IsNum c tc2 ∧ IsNum (n + 1) tn2 ∧ HeadSteps nxt2 (.app (.app (.app lp2 self2) tc2) tn2)) ∧
        HeadStepsPos (.app (.app (.app lp self) tc) tn)
          (.app (.app (.app .Ω q) nxt1) nxt2)) := by
  rcases hlp.unfold with ⟨lp', hlp', hpos⟩
  let nextExpr : Lam := .app (.app (.app (.var 0) (.var 1)) (.var 2)) (.app (.trm succT) (.var 3))
  let queryExpr : Lam := .app (.var 1) (.app (.trm succT) (.var 3))
  let condExpr : Lam :=
    .app (.trm isZeroT) (.app (.trm E) (.app (.app (.trm pairT) (.var 2)) (.var 3)))
  let bodyExpr : Lam :=
    .app (.app condExpr nextExpr) (.app (.app (.app (.trm .Ω) queryExpr) nextExpr) nextExpr)
  have hlam := thunkOf_lam4 bodyExpr (by
    intro w hw
    simp [bodyExpr, condExpr, nextExpr, queryExpr, hasVar] at hw
    rcases hw with (((rfl | rfl) | (((rfl | rfl) | rfl) | rfl)) |
      (((rfl | rfl) | (((rfl | rfl) | rfl) | rfl)) | (((rfl | rfl) | rfl) | rfl))) <;> simp)
    lp' self tc tn
  have hnext_spec : ∀ {t : Tree},
      ThunkOf (Function.update (Function.update (Function.update (Function.update emptyEnv 0 lp')
        1 self) 2 tc) 3 tn) nextExpr t →
      ∃ lp1 self1 tc1 tn1, IsFix (rankLoopStep E) lp1 ∧ IsFix (rankGenStep E) self1 ∧
        IsNum c tc1 ∧ IsNum (n + 1) tn1 ∧ HeadSteps t (.app (.app (.app lp1 self1) tc1) tn1) := by
    intro t ht
    rw [thunkOf_app_iff] at ht
    rcases ht with ⟨t1, tsuc, hs1, ht1, htsuc⟩
    rw [thunkOf_app_iff] at ht1
    rcases ht1 with ⟨t2, tc1, hs2, ht2, htc1⟩
    rw [thunkOf_app_iff] at ht2
    rcases ht2 with ⟨lp1, self1, hs3, hlp1, hself1⟩
    rw [thunkOf_app_iff] at htsuc
    rcases htsuc with ⟨ts0, tn1, hss, hts0, htn1⟩
    rw [thunkOf_trm_iff] at hts0
    rw [thunkOf_var_iff] at hlp1 hself1 htc1 htn1
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 3)] at hlp1 hself1 htc1 htn1
    refine ⟨lp1, self1, tc1, tsuc, IsFix.of_headSteps hlp1 hlp',
      IsFix.of_headSteps hself1 hself, IsNum.of_headSteps htc1 htc,
      IsNum.of_headSteps (Relation.ReflTransGen.trans hss (headSteps_appL tn1 hts0))
        (isNum_succT (IsNum.of_headSteps htn1 htn)), ?_⟩
    exact Relation.ReflTransGen.trans hs1
      (headSteps_appL tsuc (Relation.ReflTransGen.trans hs2 (headSteps_appL tc1 hs3)))
  rw [thunkOf_app_iff] at hlam
  rcases hlam with ⟨t1, tF, hst, ht1, htF⟩
  rw [thunkOf_app_iff] at ht1
  rcases ht1 with ⟨tcond, tT, hst1, htcond, htT⟩
  rw [thunkOf_app_iff] at htcond
  rcases htcond with ⟨tiz, tEp, hsc, htiz, htEp⟩
  rw [thunkOf_app_iff] at htEp
  rcases htEp with ⟨tE0, tp, hsE, htE0, htp⟩
  rw [thunkOf_app_iff] at htp
  rcases htp with ⟨tpc, tn0, hsp, htpc, htn0⟩
  rw [thunkOf_app_iff] at htpc
  rcases htpc with ⟨tp0, tc0, hsp1, htp0, htc0⟩
  rw [thunkOf_trm_iff] at htiz htE0 htp0
  rw [thunkOf_var_iff] at htc0 htn0
  simp only [Function.update_self, Function.update_of_ne (by decide : (2 : ℕ) ≠ 3)] at htc0 htn0
  have htp_num : IsNum (Nat.pair c n) tp :=
    IsNum.of_headSteps
      (Relation.ReflTransGen.trans hsp
        (headSteps_appL tn0 (Relation.ReflTransGen.trans hsp1 (headSteps_appL tc0 htp0))))
      (isNum_pairT (IsNum.of_headSteps htc0 htc) (IsNum.of_headSteps htn0 htn))
  have hEp_num : IsNum (edgeFn (Nat.pair c n)) tEp :=
    IsNum.of_headSteps (Relation.ReflTransGen.trans hsE (headSteps_appL tp htE0))
      (hE c n tp htp_num)
  have hcond_bool : IsBool (decide (edgeFn (Nat.pair c n) = 0)) tcond :=
    IsBool.of_headSteps (Relation.ReflTransGen.trans hsc (headSteps_appL tEp htiz))
      (isBool_isZeroT hEp_num)
  have hbase : HeadStepsPos (.app (.app (.app lp self) tc) tn)
      (if decide (edgeFn (Nat.pair c n) = 0) then tT else tF) :=
    headSteps_pos_trans
      (headStepsPos_appL tn (headStepsPos_appL tc (headStepsPos_appL self hpos)))
      (Relation.ReflTransGen.trans hst
        (Relation.ReflTransGen.trans (headSteps_appL tF hst1) (hcond_bool tT tF)))
  constructor
  · intro hzero
    simp only [hzero, decide_true, ↓reduceIte] at hbase
    rcases hnext_spec htT with ⟨lp1, self1, tc1, tn1, h1, h2, h3, h4, h5⟩
    exact ⟨lp1, self1, tc1, tn1, h1, h2, h3, h4, headSteps_pos_trans hbase h5⟩
  · intro hne
    simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] at hbase
    rw [thunkOf_app_iff] at htF
    rcases htF with ⟨tOm1, nxt2, hsF, htOm1, hnxt2⟩
    rw [thunkOf_app_iff] at htOm1
    rcases htOm1 with ⟨tOm2, nxt1, hsF1, htOm2, hnxt1⟩
    rw [thunkOf_app_iff] at htOm2
    rcases htOm2 with ⟨tOm0, q, hsF2, htOm0, hq⟩
    rw [thunkOf_trm_iff] at htOm0
    rw [thunkOf_app_iff] at hq
    rcases hq with ⟨self_q, tsuc_q, hsq, hself_q, htsuc_q⟩
    rw [thunkOf_app_iff] at htsuc_q
    rcases htsuc_q with ⟨ts0_q, tn0_q, hssq, hts0_q, htn0_q⟩
    rw [thunkOf_trm_iff] at hts0_q
    rw [thunkOf_var_iff] at hself_q htn0_q
    simp only [Function.update_self,
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at hself_q htn0_q
    have hq_spec : IsGenApp E (n + 1) q :=
      ⟨self_q, tsuc_q, IsFix.of_headSteps hself_q hself,
        IsNum.of_headSteps (Relation.ReflTransGen.trans hssq (headSteps_appL tn0_q hts0_q))
          (isNum_succT (IsNum.of_headSteps htn0_q htn)), hsq⟩
    have hΩ : HeadStepsPos (.app (.app (.app lp self) tc) tn) (.app (.app (.app .Ω q) nxt1) nxt2) :=
      headSteps_pos_trans hbase
        (Relation.ReflTransGen.trans hsF
          (headSteps_appL nxt2
            (Relation.ReflTransGen.trans hsF1
              (headSteps_appL nxt1 (Relation.ReflTransGen.trans hsF2 (headSteps_appL q htOm0))))))
    exact ⟨q, nxt1, nxt2, hq_spec, hnext_spec hnxt1, hnext_spec hnxt2, hΩ⟩

lemma rankLoop_not_stuck_of_oracle {E : Tree} {edgeFn : ℕ → ℕ}
    (hE : ∀ c n tp, IsNum (Nat.pair c n) tp → IsNum (edgeFn (Nat.pair c n)) (.app E tp))
    (O : Tree → Option Bool) (c : ℕ)
    (hO : ∀ n, edgeFn (Nat.pair c n) ≠ 0 → ∀ q, IsGenApp E (n + 1) q → O q ≠ none) :
    ∀ (m n : ℕ) {lp self tc tn : Tree},
      IsFix (rankLoopStep E) lp → IsFix (rankGenStep E) self →
      IsNum c tc → IsNum n tn →
      evalN O m (.app (.app (.app lp self) tc) tn) ≠ .stuck := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n lp self tc tn hlp hself htc htn
    have hiter := rankLoop_one_iter hE hlp hself htc htn
    by_cases h0 : edgeFn (Nat.pair c n) = 0
    · rcases hiter.1 h0 with ⟨lp', self', tc', tn', h1, h2, h3, h4, hpos⟩
      rcases headStepsPos_evalN O hpos with ⟨k, hkpos, hrun, heq⟩
      by_cases hmk : m < k
      · rcases hrun m hmk with ⟨u, hu⟩
        rw [hu]; simp
      · have hm : m = k + (m - k) := by omega
        rw [hm, heq (m - k)]
        exact ih (m - k) (by omega) (n + 1) h1 h2 h3 h4
    · rcases hiter.2 h0 with ⟨q, nxt1, nxt2, hq, hn1, hn2, hpos⟩
      rcases headStepsPos_evalN O hpos with ⟨k, hkpos, hrun, heq⟩
      by_cases hmk : m < k
      · rcases hrun m hmk with ⟨u, hu⟩
        rw [hu]; simp
      · by_cases hmeq : m = k
        · subst hmeq
          have hk0 := heq 0
          simp only [Nat.add_zero] at hk0
          rw [hk0]; simp [evalN]
        · have hm : m = k + (1 + (m - k - 1)) := by omega
          rw [hm, heq (1 + (m - k - 1))]
          dsimp [evalN]
          rw [Nat.add_comm 1 (m - k - 1), Function.iterate_add_apply, Function.iterate_one]
          dsimp [advance, step]
          cases hOq : O q with
          | none => exact (hO n h0 q hq hOq).elim
          | some b =>
            cases b with
            | true =>
              rcases hn1 with ⟨lp1, self1, tc1, tn1, h1, h2, h3, h4, hs1⟩
              rcases headSteps_evalN O hs1 with ⟨k1, hrun1, heq1⟩
              change evalN O (m - k - 1) nxt1 ≠ .stuck
              by_cases hlt1 : m - k - 1 < k1
              · rcases hrun1 (m - k - 1) hlt1 with ⟨u, hu⟩
                rw [hu]; simp
              · have hm1 : m - k - 1 = k1 + (m - k - 1 - k1) := by omega
                rw [hm1, heq1 (m - k - 1 - k1)]
                exact ih (m - k - 1 - k1) (by omega) (n + 1) h1 h2 h3 h4
            | false =>
              rcases hn2 with ⟨lp2, self2, tc2, tn2, h1, h2, h3, h4, hs2⟩
              rcases headSteps_evalN O hs2 with ⟨k2, hrun2, heq2⟩
              change evalN O (m - k - 1) nxt2 ≠ .stuck
              by_cases hlt2 : m - k - 1 < k2
              · rcases hrun2 (m - k - 1) hlt2 with ⟨u, hu⟩
                rw [hu]; simp
              · have hm2 : m - k - 1 = k2 + (m - k - 1 - k2) := by omega
                rw [hm2, heq2 (m - k - 1 - k2)]
                exact ih (m - k - 1 - k2) (by omega) (n + 1) h1 h2 h3 h4

lemma rankLoop_stuck_of_oracle {E : Tree} {edgeFn : ℕ → ℕ}
    (hE : ∀ c n tp, IsNum (Nat.pair c n) tp → IsNum (edgeFn (Nat.pair c n)) (.app E tp))
    (O : Tree → Option Bool) (c target : ℕ)
    (htarget_edge : edgeFn (Nat.pair c target) ≠ 0)
    (htarget_none : ∀ q, IsGenApp E (target + 1) q → O q = none) :
    ∀ (d n : ℕ) {lp self tc tn : Tree},
      n ≤ target → target - n = d →
      IsFix (rankLoopStep E) lp → IsFix (rankGenStep E) self →
      IsNum c tc → IsNum n tn →
      ∃ m : ℕ, evalN O m (.app (.app (.app lp self) tc) tn) = .stuck := by
  intro d
  induction d with
  | zero =>
    intro n lp self tc tn hle hd hlp hself htc htn
    have hnt : n = target := by omega
    subst hnt
    have hiter := (rankLoop_one_iter hE hlp hself htc htn).2 htarget_edge
    rcases hiter with ⟨q, nxt1, nxt2, hq, _, _, hpos⟩
    rcases headStepsPos_evalN O hpos with ⟨k, _, _, heq⟩
    refine ⟨k + 1, ?_⟩
    rw [heq 1]
    dsimp [evalN, advance, step]
    rw [htarget_none q hq]
  | succ d ih =>
    intro n lp self tc tn hle hd hlp hself htc htn
    have hiter := rankLoop_one_iter hE hlp hself htc htn
    by_cases h0 : edgeFn (Nat.pair c n) = 0
    · rcases hiter.1 h0 with ⟨lp', self', tc', tn', h1, h2, h3, h4, hpos⟩
      rcases headStepsPos_evalN O hpos with ⟨k, _, _, heq⟩
      obtain ⟨m, hm⟩ := ih (n + 1) (by omega) (by omega) h1 h2 h3 h4
      exact ⟨k + m, by rw [heq m, hm]⟩
    · rcases hiter.2 h0 with ⟨q, nxt1, nxt2, _, hn1, hn2, hpos⟩
      rcases headStepsPos_evalN O hpos with ⟨k, _, _, heq⟩
      cases hOq : O q with
      | none =>
        refine ⟨k + 1, ?_⟩
        rw [heq 1]
        dsimp [evalN, advance, step]
        rw [hOq]
      | some b =>
        cases b with
        | true =>
          rcases hn1 with ⟨lp1, self1, tc1, tn1, h1, h2, h3, h4, hs1⟩
          rcases headSteps_evalN O hs1 with ⟨k1, _, heq1⟩
          obtain ⟨m, hm⟩ := ih (n + 1) (by omega) (by omega) h1 h2 h3 h4
          refine ⟨k + (1 + (k1 + m)), ?_⟩
          rw [heq (1 + (k1 + m))]
          dsimp [evalN]
          rw [Nat.add_comm 1 (k1 + m), Function.iterate_add_apply, Function.iterate_one]
          dsimp [advance, step]
          rw [hOq]
          change evalN O (k1 + m) nxt1 = .stuck
          rw [heq1 m, hm]
        | false =>
          rcases hn2 with ⟨lp2, self2, tc2, tn2, h1, h2, h3, h4, hs2⟩
          rcases headSteps_evalN O hs2 with ⟨k2, _, heq2⟩
          obtain ⟨m, hm⟩ := ih (n + 1) (by omega) (by omega) h1 h2 h3 h4
          refine ⟨k + (1 + (k2 + m)), ?_⟩
          rw [heq (1 + (k2 + m))]
          dsimp [evalN]
          rw [Nat.add_comm 1 (k2 + m), Function.iterate_add_apply, Function.iterate_one]
          dsimp [advance, step]
          rw [hOq]
          change evalN O (k2 + m) nxt2 = .stuck
          rw [heq2 m, hm]

lemma isGenApp_to_loop {E : Tree} {c : ℕ} {q : Tree} (hq : IsGenApp E c q) :
    ∃ lp self' tc' tz,
      IsFix (rankLoopStep E) lp ∧ IsFix (rankGenStep E) self' ∧
      IsNum c tc' ∧ IsNum 0 tz ∧
      HeadSteps q (.app (.app (.app lp self') tc') tz) := by
  rcases hq with ⟨self, tc, hself, htc, hqs⟩
  rcases hself.unfold with ⟨self', hself', hpos⟩
  have hlam := thunkOf_lam2
    (.app (.app (.app (.trm (fixOf (rankLoopStep E))) (.var 0)) (.var 1)) (.trm zeroT))
    (by intro w hw; simp [hasVar] at hw; rcases hw with rfl | rfl <;> simp)
    self' tc
  rw [thunkOf_app_iff] at hlam
  rcases hlam with ⟨t1, tz, hs1, ht1, htz⟩
  rw [thunkOf_app_iff] at ht1
  rcases ht1 with ⟨t2, tc', hs2, ht2, htc'⟩
  rw [thunkOf_app_iff] at ht2
  rcases ht2 with ⟨tlp, tself', hs3, htlp, htself'⟩
  rw [thunkOf_trm_iff] at htlp htz
  rw [thunkOf_var_iff] at htself' htc'
  simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at htself' htc'
  refine ⟨tlp, tself', tc', tz,
    IsFix.of_headSteps htlp (isFix_fixOf _),
    IsFix.of_headSteps htself' hself',
    IsNum.of_headSteps htc' htc,
    IsNum.of_headSteps htz isNum_zeroT, ?_⟩
  exact Relation.ReflTransGen.trans hqs
    (Relation.ReflTransGen.trans (headSteps_appL tc hpos.to_reflTransGen)
      (Relation.ReflTransGen.trans hs1
        (headSteps_appL tz (Relation.ReflTransGen.trans hs2 (headSteps_appL tc' hs3)))))

theorem lower_bound_of_computable {α : Ordinal.{0}} (hcomp : IsComputableOrdinal α)
    (O_of : Ordinal.{0} → Tree → Option Bool)
    (h_not_stuck : ∀ β t, HasRank β t ↔ ∀ m, evalN (O_of β) m t ≠ .stuck)
    (h_olt : ∀ β q, O_of β q ≠ none ↔ ∃ γ < β, HasRank γ q) :
    ∃ t : Tree, IsWellFounded t ∧ properRank t = α := by
  rcases hcomp with ⟨D, lt, hD, hlt, wo, htype⟩
  let _ : IsWellOrder {n : ℕ // D n = true} (fun a b => lt a.1 b.1 = true) := wo
  let r : {n : ℕ // D n = true} → {n : ℕ // D n = true} → Prop := fun a b => lt a.1 b.1 = true
  let edgeFn : ℕ → ℕ := fun p =>
    let c := (Nat.unpair p).1
    let n := (Nat.unpair p).2
    if c = 0 then (if D n then 1 else 0)
    else (if D n && lt n (c - 1) then 1 else 0)
  have hEdge_comp : Computable edgeFn := by
    have hifBool : Computable (fun q : (Bool × ℕ) × ℕ => if q.1.1 = true then q.1.2 else q.2) :=
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const true))
        (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp
    have hifZero : Computable (fun q : (ℕ × ℕ) × ℕ => if q.1.1 = 0 then q.1.2 else q.2) :=
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
        (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp
    have hc : Computable (fun p : ℕ => (Nat.unpair p).1) :=
      (Primrec.fst.comp Primrec.unpair).to_comp
    have hn : Computable (fun p : ℕ => (Nat.unpair p).2) :=
      (Primrec.snd.comp Primrec.unpair).to_comp
    have hDn : Computable (fun p : ℕ => D (Nat.unpair p).2) := hD.comp hn
    have hcm1 : Computable (fun p : ℕ => (Nat.unpair p).1 - 1) :=
      (Primrec.nat_sub.to_comp).comp hc (Computable.const 1)
    have hltn : Computable (fun p : ℕ => lt (Nat.unpair p).2 ((Nat.unpair p).1 - 1)) :=
      hlt.comp hn hcm1
    have h0 : Computable (fun p : ℕ => if D (Nat.unpair p).2 = true then 1 else 0) :=
      hifBool.comp (Computable.pair (Computable.pair hDn (Computable.const 1)) (Computable.const 0))
    have hand : Computable (fun p : ℕ =>
        D (Nat.unpair p).2 && lt (Nat.unpair p).2 ((Nat.unpair p).1 - 1)) :=
      Primrec.and.to_comp.comp hDn hltn
    have h1 : Computable (fun p : ℕ =>
        if (D (Nat.unpair p).2 && lt (Nat.unpair p).2 ((Nat.unpair p).1 - 1)) = true
        then 1 else 0) :=
      hifBool.comp
        (Computable.pair (Computable.pair hand (Computable.const 1)) (Computable.const 0))
    exact (hifZero.comp (Computable.pair (Computable.pair hc h0) h1)).of_eq fun p => rfl
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.1 hEdge_comp.partrec
  let E : Tree := compCode code
  have hE : ∀ c n tp, IsNum (Nat.pair c n) tp → IsNum (edgeFn (Nat.pair c n)) (.app E tp) := by
    intro c n tp htp
    have hmem : edgeFn (Nat.pair c n) ∈ code.eval (Nat.pair c n) := by
      simp [hcode]
    exact compCode_spec code htp hmem
  -- Well-founded induction on `x : {n // D n = true}`
  have hnode : ∀ (x : {n : ℕ // D n = true}) (β : Ordinal.{0}) (q : Tree),
      IsGenApp E (x.1 + 1) q → (HasRank β q ↔ (Ordinal.typein r).toRelEmbedding x ≤ β) := by
    intro x
    induction x using wo.wf.induction with
    | h x ih =>
      intro β q hq
      rcases isGenApp_to_loop hq with ⟨lp, self', tc', tz, hlp, hself', htc', htz, hsteps⟩
      rw [h_not_stuck β q, headSteps_not_stuck_iff (O_of β) hsteps]
      constructor
      · intro hnot
        by_contra hlt_ord
        have hβlt : β < (Ordinal.typein r).toRelEmbedding x := not_le.1 hlt_ord
        have hβlt_type : β < Ordinal.type r := lt_trans hβlt (Ordinal.typein_lt_type r x)
        obtain ⟨y, hy_eq⟩ := Ordinal.typein_surj r hβlt_type
        have hryx : r y x := by
          rw [← Ordinal.typein_lt_typein r, hy_eq]
          exact hβlt
        have hedge : edgeFn (Nat.pair (x.1 + 1) y.1) ≠ 0 := by
          dsimp [edgeFn]
          simp [Nat.unpair_pair, y.2, show lt y.1 x.1 = true from hryx]
        have hnone : ∀ q', IsGenApp E (y.1 + 1) q' → O_of β q' = none := by
          intro q' hq'
          by_contra hne
          obtain ⟨γ, hγβ, hγrank⟩ := (h_olt β q').1 hne
          have hle := (ih y hryx γ q' hq').1 hγrank
          rw [hy_eq] at hle
          exact not_lt_of_ge hle hγβ
        obtain ⟨m, hm⟩ := rankLoop_stuck_of_oracle hE (O_of β) (x.1 + 1) y.1 hedge hnone
          y.1 0 (Nat.zero_le _) (Nat.sub_zero _) hlp hself' htc' htz
        exact hnot m hm
      · intro hle m
        refine rankLoop_not_stuck_of_oracle hE (O_of β) (x.1 + 1) ?_ m 0 hlp hself' htc' htz
        intro n hn q' hq'
        dsimp [edgeFn] at hn
        simp only [Nat.unpair_pair, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hn
        have hcond : (D n && lt n x.1) = true := by
          by_contra hfalse
          have hf : (D n && lt n x.1) = false := Bool.eq_false_iff.2 hfalse
          simp [hf] at hn
        rw [Bool.and_eq_true] at hcond
        let y : {k : ℕ // D k = true} := ⟨n, hcond.1⟩
        have hryx : r y x := hcond.2
        rw [h_olt β q']
        refine ⟨(Ordinal.typein r).toRelEmbedding y,
          lt_of_lt_of_le ((Ordinal.typein_lt_typein r).2 hryx) hle,
          (ih y hryx _ q' hq').2 le_rfl⟩
  -- Root tree for `c = 0`
  let tRoot : Tree := .app (fixOf (rankGenStep E)) zeroT
  have hRoot_gen : IsGenApp E 0 tRoot :=
    ⟨fixOf (rankGenStep E), zeroT, isFix_fixOf _, isNum_zeroT, .refl⟩
  have hRoot_rank : ∀ β : Ordinal.{0}, HasRank β tRoot ↔ Ordinal.type r ≤ β := by
    intro β
    rcases isGenApp_to_loop hRoot_gen with ⟨lp, self', tc', tz, hlp, hself', htc', htz, hsteps⟩
    rw [h_not_stuck β tRoot, headSteps_not_stuck_iff (O_of β) hsteps]
    constructor
    · intro hnot
      by_contra hlt_ord
      have hβlt : β < Ordinal.type r := not_le.1 hlt_ord
      obtain ⟨y, hy_eq⟩ := Ordinal.typein_surj r hβlt
      have hedge : edgeFn (Nat.pair 0 y.1) ≠ 0 := by
        dsimp [edgeFn]
        simp [Nat.unpair_pair, y.2]
      have hnone : ∀ q', IsGenApp E (y.1 + 1) q' → O_of β q' = none := by
        intro q' hq'
        by_contra hne
        obtain ⟨γ, hγβ, hγrank⟩ := (h_olt β q').1 hne
        have hle := (hnode y γ q' hq').1 hγrank
        rw [hy_eq] at hle
        exact not_lt_of_ge hle hγβ
      obtain ⟨m, hm⟩ := rankLoop_stuck_of_oracle hE (O_of β) 0 y.1 hedge hnone
        y.1 0 (Nat.zero_le _) (Nat.sub_zero _) hlp hself' htc' htz
      exact hnot m hm
    · intro hle m
      refine rankLoop_not_stuck_of_oracle hE (O_of β) 0 ?_ m 0 hlp hself' htc' htz
      intro n hn q' hq'
      dsimp [edgeFn] at hn
      simp only [Nat.unpair_pair, ↓reduceIte] at hn
      have hDn : D n = true := by
        by_contra hfalse
        have hf : D n = false := Bool.eq_false_iff.2 hfalse
        simp [hf] at hn
      let y : {k : ℕ // D k = true} := ⟨n, hDn⟩
      rw [h_olt β q']
      refine ⟨(Ordinal.typein r).toRelEmbedding y,
        lt_of_lt_of_le (Ordinal.typein_lt_type r y) hle,
        (hnode y _ q' hq').2 le_rfl⟩
  refine ⟨tRoot, ⟨Ordinal.type r, (hRoot_rank _).2 le_rfl⟩, ?_⟩
  rw [properRank, ← htype]
  apply le_antisymm
  · exact csInf_le' ((hRoot_rank _).2 le_rfl)
  · exact le_csInf ⟨Ordinal.type r, (hRoot_rank _).2 le_rfl⟩ fun β hβ => (hRoot_rank β).1 hβ


lemma OLt_ne_none_iff (β : Ordinal.{0}) (q : Tree) :
    OLt β q ≠ none ↔ ∃ γ < β, HasRank γ q := by
  by_cases h1 : q ∈ PLt β
  · have hO : OLt β q = some true := by simp [OLt, h1]
    rw [hO]
    exact ⟨fun _ => let ⟨γ, hγ, hq⟩ := h1; ⟨γ, hγ, Or.inl hq⟩, fun _ => by simp⟩
  · by_cases h2 : q ∈ NLt β
    · have hO : OLt β q = some false := by simp [OLt, h1, h2]
      rw [hO]
      exact ⟨fun _ => let ⟨γ, hγ, hq⟩ := h2; ⟨γ, hγ, Or.inr hq⟩, fun _ => by simp⟩
    · have hO : OLt β q = none := by simp [OLt, h1, h2]
      rw [hO]
      refine ⟨fun h => (h rfl).elim, ?_⟩
      rintro ⟨γ, hγ, hq | hq⟩
      · exact (h1 ⟨γ, hγ, hq⟩).elim
      · exact (h2 ⟨γ, hγ, hq⟩).elim

theorem lower_bound :
    ∀ α : Ordinal.{0}, α < omega1CK → ∃ t : Tree, IsWellFounded t ∧ properRank t = α := by
  intro α hα
  exact lower_bound_of_computable ((lt_omega1CK_iff α).1 hα) OLt
    HasRank_iff_not_stuck OLt_ne_none_iff

theorem sInf_unrealized_eq :
    sInf {α : Ordinal.{0} | ¬ ∃ t : Tree, IsWellFounded t ∧ properRank t = α} = omega1CK := by
  have hmem : ¬ ∃ t : Tree, IsWellFounded t ∧ properRank t = omega1CK := by
    rintro ⟨t, ht, heq⟩
    exact lt_irrefl omega1CK (heq ▸ upper_bound t ht)
  apply le_antisymm
  · exact csInf_le' hmem
  · refine le_csInf ⟨omega1CK, hmem⟩ fun α hα => ?_
    by_contra hlt
    exact hα (lower_bound α (not_le.1 hlt))

theorem sInf_strict_bound_eq :
    sInf {α : Ordinal.{0} | ∀ t : Tree, IsWellFounded t → ∃ β < α, HasRank β t} = omega1CK := by
  have hmem : ∀ t : Tree, IsWellFounded t → ∃ β < omega1CK, HasRank β t := by
    intro t ht
    exact ⟨properRank t, upper_bound t ht, csInf_mem ht⟩
  apply le_antisymm
  · exact csInf_le' hmem
  · refine le_csInf ⟨omega1CK, hmem⟩ fun α hα => ?_
    by_contra hlt
    obtain ⟨t, ht, hrank⟩ := lower_bound α (not_le.1 hlt)
    obtain ⟨β, hβα, hβrank⟩ := hα t ht
    have hle : properRank t ≤ β := csInf_le' hβrank
    rw [hrank] at hle
    exact not_lt_of_ge hle hβα

end OMA.P_mo_182718

theorem OMA.solution : type_of% @OMA.S_mo_182718.main :=
  ⟨OMA.P_mo_182718.upper_bound, OMA.P_mo_182718.lower_bound,
   OMA.P_mo_182718.sInf_unrealized_eq, OMA.P_mo_182718.sInf_strict_bound_eq⟩
