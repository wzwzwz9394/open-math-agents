import OMAReductions.R_mo_506971_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_506971

namespace OMA.R_mo_506971_R1_H2_R1

private def TheoryEq {L : List ℕ} {M N : Type} (R : Relations M L) (S : Relations N L) : Prop :=
  ∀ f : Formula L 0 [], f.holds R Fin.elim0 (fun i => Fin.elim0 i) ↔
    f.holds S Fin.elim0 (fun i => Fin.elim0 i)

private def Rigid {L : List ℕ} {M : Type} (R : Relations M L) : Prop :=
  ∀ e : M ≃ M, PreservesRelations R R e → ∀ x, e x = x

private def Orbit {L : List ℕ} (R : Relations ℕ L) {n : ℕ} (x y : Fin n → ℕ) : Prop :=
  ∃ e : ℕ ≃ ℕ, PreservesRelations R R e ∧ e ∘ x = y

private def AutomorphismGraph {L : List ℕ} (R : Relations ℕ L) (g : ℕ → ℕ → Prop) : Prop :=
  (∀ a, ∃ b, g a b) ∧ (∀ b, ∃ a, g a b) ∧
  (∀ a b c d, g a b → g c d → (a = c ↔ b = d)) ∧
  ∀ (i : Fin L.length) (u v : Fin (L.get i) → ℕ),
    (∀ j, g (u j) (v j)) → (R i u ↔ R i v)

theorem orbit_iff_graph {L : List ℕ} {R : Relations ℕ L} {n : ℕ} {x y : Fin n → ℕ} :
    Orbit R x y ↔ ∃ g, AutomorphismGraph R g ∧ ∀ j, g (x j) (y j) := by
  constructor
  · rintro ⟨e, he, hxy⟩
    refine ⟨fun a b => e a = b, ⟨fun a => ⟨e a, rfl⟩, e.surjective, ?_, ?_⟩, ?_⟩
    · rintro a _ c _ rfl rfl
      exact e.injective.eq_iff.symm
    · intro i u v huv
      have hv : e ∘ u = v := funext huv
      simpa only [hv] using he i u
    · exact fun j => congrFun hxy j
  · rintro ⟨g, ⟨ht, hs, hu, hr⟩, hxy⟩
    choose f hf using ht
    have hi : Function.Injective f := fun {_ _} h => (hu _ _ _ _ (hf _) (hf _)).mpr h
    have hsurj : Function.Surjective f := by
      intro b
      obtain ⟨a, ha⟩ := hs b
      exact ⟨a, (hu _ _ _ _ (hf a) ha).mp rfl⟩
    refine ⟨Equiv.ofBijective f ⟨hi, hsurj⟩, fun i u => hr i u (f ∘ u) (fun j => hf (u j)), ?_⟩
    funext j
    exact (hu _ _ _ _ (hf (x j)) (hxy j)).mp rfl

private def orbitSetoid {L : List ℕ} (R : Relations ℕ L) (n : ℕ) : Setoid (Fin n → ℕ) where
  r := Orbit R
  iseqv := by
    constructor
    · intro x
      exact ⟨Equiv.refl ℕ, fun _ _ => Iff.rfl, rfl⟩
    · rintro x y ⟨e, he, hxy⟩
      refine ⟨e.symm, fun i v => ?_, ?_⟩
      · simpa [Function.comp_def] using (he i (e.symm ∘ v)).symm
      · rw [← hxy]
        funext i
        exact e.symm_apply_apply (x i)
    · rintro x y z ⟨e, he, hxy⟩ ⟨d, hd, hyz⟩
      exact ⟨e.trans d, fun i v => (he i v).trans (hd i (e ∘ v)),
        by rw [← hyz, ← hxy]; rfl⟩

private abbrev Domain {L : List ℕ} (R : Relations ℕ L) :=
  ℕ ⊕ (Σ n : ℕ, Quotient (orbitSetoid R n))

private def node {L : List ℕ} (R : Relations ℕ L) {n : ℕ} (x : Fin n → ℕ) : Domain R :=
  Sum.inr ⟨n, Quotient.mk _ x⟩

private abbrev Atom (L : List ℕ) (n : ℕ) :=
  (Fin n × Fin n) ⊕ (Σ i : Fin L.length, Fin (L.get i) → Fin n)

private def atomHolds {L : List ℕ} (R : Relations ℕ L) {n : ℕ} (x : Fin n → ℕ) :
    Atom L n → Prop
  | .inl (i, j) => x i = x j
  | .inr ⟨i, t⟩ => R i (x ∘ t)

private def tag (L : List ℕ) : (Σ n : ℕ, Atom L n) ↪ ℕ :=
  ⟨Encodable.encode, Encodable.encode_injective⟩

private def succEdge {L : List ℕ} {R : Relations ℕ L} (u v : Domain R) : Prop :=
  ∃ n : ℕ, u = Sum.inl n ∧ v = Sum.inl (n + 1)

private def tupleEdge {L : List ℕ} {R : Relations ℕ L} (u v : Domain R) : Prop :=
  ∃ (n : ℕ) (x : Fin n → ℕ) (a : ℕ), u = node R x ∧ v = node R (Fin.cons a x)

private def flag {L : List ℕ} {R : Relations ℕ L} (u v : Domain R) : Prop :=
  ∃ (n : ℕ) (x : Fin n → ℕ) (p : Atom L n),
    u = node R x ∧ v = Sum.inl (tag L ⟨n, p⟩) ∧ atomHolds R x p

private abbrev CodeLanguage : List ℕ := [1, 2, 1, 2, 2]

private def code {L : List ℕ} (R : Relations ℕ L) : Relations (Domain R) CodeLanguage :=
  pushRelation (fun t => t 0 = Sum.inl 0)
    (pushRelation (fun t => succEdge (t 0) (t 1))
      (pushRelation (fun t => t 0 = node R Fin.elim0)
        (pushRelation (fun t => tupleEdge (t 0) (t 1))
          (pushRelation (fun t => flag (t 0) (t 1)) (fun i => Fin.elim0 i)))))

private def notF {L A : List ℕ} {n : ℕ} (f : Formula L n A) : Formula L n A :=
  .implies f .falsum

private def andF {L A : List ℕ} {n : ℕ} (f g : Formula L n A) : Formula L n A :=
  notF (.implies f (notF g))

theorem holds_notF {L A : List ℕ} {M : Type} {n : ℕ}
    (R : Relations M L) (v : Fin n → M) (rs : Relations M A) (f : Formula L n A) :
    (notF f).holds R v rs ↔ ¬ f.holds R v rs := Iff.rfl

theorem holds_andF {L A : List ℕ} {M : Type} {n : ℕ}
    (R : Relations M L) (v : Fin n → M) (rs : Relations M A) (f g : Formula L n A) :
    (andF f g).holds R v rs ↔ f.holds R v rs ∧ g.holds R v rs := by
  classical
  change (¬ (f.holds R v rs → ¬ g.holds R v rs)) ↔ _
  rw [Classical.not_imp, not_not]

private def exR {L A : List ℕ} {n a : ℕ} (f : Formula L n (a :: A)) : Formula L n A :=
  notF (.allRelations a (notF f))

theorem holds_exR {L A : List ℕ} {M : Type} {n a : ℕ}
    (R : Relations M L) (v : Fin n → M) (rs : Relations M A) (f : Formula L n (a :: A)) :
    (exR f).holds R v rs ↔ ∃ r, f.holds R v (pushRelation r rs) := by
  classical
  change (¬ ∀ r, ¬ f.holds R v (pushRelation r rs)) ↔ _
  simp only [not_forall, not_not]

private def IsSuccessor (s : (Fin 2 → ℕ) → Prop) : Prop :=
  ∃ e : ℕ ≃ ℕ, ∀ n m, s ![e n, e m] ↔ m = n + 1

private def PresentedCode {L : List ℕ} (R : Relations ℕ L) (label : ℕ → ℕ)
    (rep : ∀ n : ℕ, (Fin n → ℕ) → ℕ) : Relations ℕ CodeLanguage :=
  pushRelation (fun t => t 0 = label 0)
    (pushRelation (fun t => ∃ n, t 0 = label n ∧ t 1 = label (n + 1))
      (pushRelation (fun t => t 0 = rep 0 Fin.elim0)
        (pushRelation
          (fun t => ∃ (n : ℕ) (x : Fin n → ℕ) (a : ℕ),
            t 0 = rep n x ∧ t 1 = rep (n + 1) (Fin.cons a x))
          (pushRelation
            (fun t => ∃ (n : ℕ) (x : Fin n → ℕ) (p : Atom L n),
              t 0 = rep n x ∧ t 1 = label (tag L ⟨n, p⟩) ∧ atomHolds R x p)
            (fun i => Fin.elim0 i)))))

private structure Presentation {L : List ℕ} (R : Relations ℕ L) (T : Relations ℕ CodeLanguage) where
  label : ℕ → ℕ
  rep : ∀ n : ℕ, (Fin n → ℕ) → ℕ
  injective_label : Function.Injective label
  disjoint (a n : ℕ) (x : Fin n → ℕ) : label a ≠ rep n x
  level (n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ) : rep n x = rep m y → n = m
  kernel (n : ℕ) (x y : Fin n → ℕ) : rep n x = rep n y ↔ Orbit R x y
  covers (u : ℕ) : (∃ a, label a = u) ∨ ∃ n x, rep n x = u
  relations : T = PresentedCode R label rep

theorem node_compare {L : List ℕ} {R : Relations ℕ L} {n : ℕ} {x y : Fin n → ℕ} :
    node R x = node R y ↔ Orbit R x y := by
  change Sum.inr (⟨n, Quotient.mk (orbitSetoid R n) x⟩ : Σ n, Quotient (orbitSetoid R n)) =
    Sum.inr ⟨n, Quotient.mk (orbitSetoid R n) y⟩ ↔ _
  rw [Sum.inr.injEq, Sigma.mk.inj_iff, heq_iff_eq]
  exact ⟨fun h => Quotient.exact h.2, fun h => ⟨rfl, Quotient.sound h⟩⟩

private def encodeCode {L : List ℕ} {R : Relations ℕ L} {T : Relations ℕ CodeLanguage}
    (d : Presentation R T) : Domain R → ℕ :=
  Sum.elim d.label (fun q => Quotient.lift (d.rep q.1) (fun x y h => (d.kernel _ x y).mpr h) q.2)

private theorem encode_label {L : List ℕ} {R : Relations ℕ L} {T : Relations ℕ CodeLanguage}
    (d : Presentation R T) (n : ℕ) : encodeCode d (Sum.inl n) = d.label n := rfl

private theorem encode_node {L : List ℕ} {R : Relations ℕ L} {T : Relations ℕ CodeLanguage}
    (d : Presentation R T) {n : ℕ} (x : Fin n → ℕ) : encodeCode d (node R x) = d.rep n x := rfl

theorem presentation_iff {L : List ℕ} {R : Relations ℕ L} {T : Relations ℕ CodeLanguage} :
    Nonempty (Presentation R T) ↔ ∃ E : Domain R ≃ ℕ, PreservesRelations (code R) T E := by
  constructor
  · rintro ⟨d⟩
    have inj : Function.Injective (encodeCode d) := by
      rintro (a | ⟨n, q⟩) (b | ⟨m, r⟩) he
      · exact congrArg Sum.inl (d.injective_label he)
      · obtain ⟨y, rfl⟩ := Quotient.exists_rep r
        exact (d.disjoint a m y he).elim
      · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        exact (d.disjoint b n x he.symm).elim
      · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        obtain ⟨y, rfl⟩ := Quotient.exists_rep r
        obtain rfl := d.level n m x y he
        exact node_compare.mpr ((d.kernel n x y).mp he)
    have surj : Function.Surjective (encodeCode d) := by
      intro u
      rcases d.covers u with ⟨n, hn⟩ | ⟨n, x, hx⟩
      · exact ⟨Sum.inl n, hn⟩
      · exact ⟨node R x, hx⟩
    refine ⟨Equiv.ofBijective _ ⟨inj, surj⟩, ?_⟩
    intro i v
    refine Iff.trans ?_ (Iff.of_eq (congrArg
      (fun U : Relations ℕ CodeLanguage => U i (encodeCode d ∘ v)) d.relations.symm))
    fin_cases i
    · change Fin 1 → Domain R at v
      change v 0 = Sum.inl 0 ↔ encodeCode d (v 0) = d.label 0
      rw [← encode_label d 0, inj.eq_iff]
    · change Fin 2 → Domain R at v
      change succEdge (v 0) (v 1) ↔ ∃ n,
        encodeCode d (v 0) = d.label n ∧ encodeCode d (v 1) = d.label (n + 1)
      simp only [succEdge, ← encode_label d, inj.eq_iff]
    · change Fin 1 → Domain R at v
      change v 0 = node R Fin.elim0 ↔ encodeCode d (v 0) = d.rep 0 Fin.elim0
      rw [← encode_node d Fin.elim0, inj.eq_iff]
    · change Fin 2 → Domain R at v
      change tupleEdge (v 0) (v 1) ↔ ∃ (n : ℕ) (x : Fin n → ℕ) (a : ℕ),
        encodeCode d (v 0) = d.rep n x ∧ encodeCode d (v 1) = d.rep (n + 1) (Fin.cons a x)
      simp only [tupleEdge, ← encode_node d, inj.eq_iff]
    · change Fin 2 → Domain R at v
      change flag (v 0) (v 1) ↔ ∃ (n : ℕ) (x : Fin n → ℕ) (p : Atom L n),
        encodeCode d (v 0) = d.rep n x ∧
          encodeCode d (v 1) = d.label (tag L ⟨n, p⟩) ∧ atomHolds R x p
      simp only [flag, ← encode_node d, ← encode_label d, inj.eq_iff]
  · rintro ⟨E, he⟩
    refine ⟨⟨fun n => E (Sum.inl n), fun _ x => E (node R x), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact fun _ _ h => Sum.inl.inj (E.injective h)
    · exact fun _ _ _ h => Sum.inl_ne_inr (E.injective h)
    · exact fun _ _ _ _ h => congrArg Sigma.fst (Sum.inr.inj (E.injective h))
    · exact fun _ _ _ => E.injective.eq_iff.trans node_compare
    · intro u
      obtain ⟨v, rfl⟩ := E.surjective u
      rcases v with a | ⟨n, q⟩
      · exact Or.inl ⟨a, rfl⟩
      · obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        exact Or.inr ⟨n, x, rfl⟩
    · funext i v
      apply propext
      have hv := (he i (E.symm ∘ v)).symm
      have hcomp : E ∘ (E.symm ∘ v) = v := by
        funext j
        exact E.apply_symm_apply (v j)
      rw [hcomp] at hv
      refine hv.trans ?_
      fin_cases i
      · change Fin 1 → ℕ at v
        change E.symm (v 0) = Sum.inl 0 ↔ v 0 = E (Sum.inl 0)
        exact E.symm_apply_eq
      · change Fin 2 → ℕ at v
        change succEdge (E.symm (v 0)) (E.symm (v 1)) ↔
          ∃ n, v 0 = E (Sum.inl n) ∧ v 1 = E (Sum.inl (n + 1))
        simp only [succEdge, E.symm_apply_eq]
      · change Fin 1 → ℕ at v
        change E.symm (v 0) = node R Fin.elim0 ↔ v 0 = E (node R Fin.elim0)
        exact E.symm_apply_eq
      · change Fin 2 → ℕ at v
        change tupleEdge (E.symm (v 0)) (E.symm (v 1)) ↔
          ∃ (n : ℕ) (x : Fin n → ℕ) (a : ℕ),
            v 0 = E (node R x) ∧ v 1 = E (node R (Fin.cons a x))
        simp only [tupleEdge, E.symm_apply_eq]
      · change Fin 2 → ℕ at v
        change flag (E.symm (v 0)) (E.symm (v 1)) ↔ ∃ (n : ℕ) (x : Fin n → ℕ) (p : Atom L n),
          v 0 = E (node R x) ∧ v 1 = E (Sum.inl (tag L ⟨n, p⟩)) ∧ atomHolds R x p
        simp only [flag, E.symm_apply_eq]


private def emptyR : Relations ℕ [] := fun i => Fin.elim0 i

def H1 : Prop :=
  ∀ (L : List ℕ) (R : Relations ℕ L), Rigid (code R) ∧
    ∀ S : Relations ℕ L,
      (∃ E : Domain R ≃ Domain S, PreservesRelations (code R) (code S) E) →
        ∃ e : ℕ ≃ ℕ, PreservesRelations R S e

-- Recognize the code using an auxiliary standard numbering of the source domain.
-- Quantify graphs for the labels and the images of the finite tuple codes.
-- The kernel condition quantifies a bijection graph, checks each named
-- relation, and requires matching entries at every position in the tuples.
-- The five predicate clauses specify the code using these images.
def H2 : Prop :=
  ∀ L : List ℕ, ∃ p : Formula L 0 (2 :: CodeLanguage),
    ∀ (R : Relations ℕ L) (T : Relations ℕ CodeLanguage) (s : (Fin 2 → ℕ) → Prop),
      IsSuccessor s → (p.holds R Fin.elim0 (pushRelation s T) ↔
        Nonempty (Presentation R T))

def H3 : Prop :=
  ∃ q : Formula [] 0 [2], ∀ s : (Fin 2 → ℕ) → Prop,
    q.holds emptyR Fin.elim0 (pushRelation s emptyR) ↔
      IsSuccessor s

def H4 : Prop :=
  Leibnizianity →
    ∀ (L : List ℕ) (R S : Relations ℕ L),
      Rigid (code R) → Rigid (code S) → TheoryEq (code R) (code S) →
        ∃ E : Domain R ≃ Domain S, PreservesRelations (code R) (code S) E

theorem push_congr {M N : Type} {A : List ℕ} {a : ℕ} (e : M ≃ N)
    {r : (Fin a → M) → Prop} {s : (Fin a → N) → Prop}
    {rs : Relations M A} {ss : Relations N A}
    (h : ∀ x, r x ↔ s (e ∘ x)) (hrs : PreservesRelations rs ss e) :
    PreservesRelations (pushRelation r rs) (pushRelation s ss) e := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h
  · exact hrs j

private theorem holds_congr {L : List ℕ} {M N : Type} {R : Relations M L}
    {S : Relations N L} (e : M ≃ N) (h : PreservesRelations R S e)
    {n : ℕ} {A : List ℕ} (f : Formula L n A) (v : Fin n → M)
    (rs : Relations M A) (ss : Relations N A) (hrs : PreservesRelations rs ss e) :
    f.holds R v rs ↔ f.holds S (e ∘ v) ss := by
  induction f with
  | falsum => rfl
  | equal i j => exact e.injective.eq_iff.symm
  | namedRelation i xs => exact h i (v ∘ xs)
  | boundRelation i xs => exact hrs i (v ∘ xs)
  | implies f g hf hg => exact (hf v rs ss hrs).imp (hg v rs ss hrs)
  | allIndividuals f hf =>
    have hc (x : M) : e ∘ Fin.cons x v = Fin.cons (e x) (e ∘ v) := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    change (∀ x, f.holds R (Fin.cons x v) rs) ↔ ∀ y, f.holds S (Fin.cons y (e ∘ v)) ss
    constructor
    · intro hv y
      obtain ⟨x, rfl⟩ := e.surjective y
      simpa only [hc] using (hf (Fin.cons x v) rs ss hrs).mp (hv x)
    · intro hv x
      exact (hf (Fin.cons x v) rs ss hrs).mpr (by rw [hc]; exact hv (e x))
  | allRelations a f hf =>
    change (∀ r, f.holds R v (pushRelation r rs)) ↔
      ∀ s, f.holds S (e ∘ v) (pushRelation s ss)
    constructor
    · intro h₀ s
      have hr (x : Fin a → M) : (fun z => s (e ∘ z)) x ↔ s (e ∘ x) := Iff.rfl
      exact (hf v _ _ (push_congr e hr hrs)).mp (h₀ _)
    · intro h₀ r
      have hr (x : Fin a → M) : r x ↔ (fun z => r (e.symm ∘ z)) (e ∘ x) := by
        simp [Function.comp_def]
      exact (hf v _ _ (push_congr e (s := fun z => r (e.symm ∘ z)) hr hrs)).mpr (h₀ _)

private structure Slot (A : List ℕ) (a : ℕ) where
  index : Fin A.length
  arity : A.get index = a

private def Slot.up {A : List ℕ} {a b : ℕ} (s : Slot A a) : Slot (b :: A) a :=
  ⟨s.index.succ, s.arity⟩

private def Slot.args {A : List ℕ} {a : ℕ} {M : Type} (s : Slot A a) (x : Fin a → M) :
    Fin (A.get s.index) → M := x ∘ Fin.cast s.arity

private def Slot.holds {A : List ℕ} {a : ℕ} {M : Type} (s : Slot A a)
    (rs : Relations M A) (x : Fin a → M) : Prop :=
  rs s.index (s.args x)

private def addSlot {A B : List ℕ} {a : ℕ} (ρ : ∀ i : Fin A.length, Slot B (A.get i)) :
    ∀ i : Fin (a :: A).length, Slot (a :: B) ((a :: A).get i) :=
  Fin.cases ⟨0, rfl⟩ (fun j => (ρ j).up)

private def rebind {C L : List ℕ} :
    {n : ℕ} → {A B : List ℕ} → Formula C n A →
      (∀ i : Fin C.length, Slot B (C.get i)) →
      (∀ i : Fin A.length, Slot B (A.get i)) → Formula L n B
  | _, _, _, .falsum, _, _ => .falsum
  | _, _, _, .equal i j, _, _ => .equal i j
  | _, _, _, .namedRelation i t, σ, _ => .boundRelation (σ i).index ((σ i).args t)
  | _, _, _, .boundRelation i t, _, ρ => .boundRelation (ρ i).index ((ρ i).args t)
  | _, _, _, .implies f g, σ, ρ => .implies (rebind f σ ρ) (rebind g σ ρ)
  | _, _, _, .allIndividuals f, σ, ρ => .allIndividuals (rebind f σ ρ)
  | _, _, _, .allRelations a f, σ, ρ =>
      .allRelations a (rebind f (fun i => (σ i).up) (addSlot ρ))

private theorem rebind_holds {C L : List ℕ} {M : Type} (R : Relations M L)
    (T : Relations M C) {n : ℕ} {A : List ℕ} (f : Formula C n A) {B : List ℕ}
    (σ : ∀ i : Fin C.length, Slot B (C.get i)) (ρ : ∀ i : Fin A.length, Slot B (A.get i))
    (v : Fin n → M) (rs : Relations M A) (bs : Relations M B)
    (hσ : ∀ i x, (σ i).holds bs x ↔ T i x)
    (hρ : ∀ i x, (ρ i).holds bs x ↔ rs i x) :
    (rebind (L := L) f σ ρ).holds R v bs ↔ f.holds T v rs := by
  induction f generalizing B with
  | falsum => rfl
  | equal i j => rfl
  | namedRelation i t => exact hσ i (v ∘ t)
  | boundRelation i t => exact hρ i (v ∘ t)
  | implies f g hf hg => exact (hf σ ρ v rs bs hσ hρ).imp (hg σ ρ v rs bs hσ hρ)
  | allIndividuals f hf =>
    exact forall_congr' fun x => hf σ ρ (Fin.cons x v) rs bs hσ hρ
  | allRelations a f hf =>
    refine forall_congr' fun u => hf (fun i => (σ i).up) (addSlot ρ)
      v (pushRelation u rs) (pushRelation u bs) (fun i x => hσ i x) ?_
    intro i
    exact Fin.cases (fun _ => Iff.rfl) hρ i

private def closed {L : List ℕ} : {A : List ℕ} → Formula L 0 A → Formula L 0 []
  | [], f => f
  | a :: _, f => closed (.implies (.allRelations a (.implies f .falsum)) .falsum)

private theorem closed_holds {L : List ℕ} {M : Type} (R : Relations M L)
    {A : List ℕ} (f : Formula L 0 A) :
    (closed f).holds R Fin.elim0 (fun i => Fin.elim0 i) ↔
      ∃ rs : Relations M A, f.holds R Fin.elim0 rs := by
  classical
  induction A with
  | nil =>
    constructor
    · exact fun h => ⟨_, h⟩
    · rintro ⟨rs, hr⟩
      have he : rs = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      exact Eq.mp (congrArg (fun r => f.holds R Fin.elim0 r) he) hr
  | cons a A ih =>
    unfold closed
    rw [ih]
    change (∃ rs : Relations M A, ¬ ∀ u, ¬ f.holds R Fin.elim0 (pushRelation u rs)) ↔ _
    simp only [not_forall, not_not]
    constructor
    · rintro ⟨rs, u, hu⟩
      exact ⟨pushRelation u rs, hu⟩
    · rintro ⟨rs, hr⟩
      refine ⟨fun i => rs i.succ, rs 0, ?_⟩
      have he : pushRelation (rs 0) (fun i => rs i.succ) = rs := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      exact Eq.mpr (congrArg (fun r => f.holds R Fin.elim0 r) he) hr

private def combine {L : List ℕ} (p : Formula L 0 CodeLanguage)
    (f : Formula CodeLanguage 0 []) : Formula L 0 [] :=
  let g := rebind (L := L) f (fun i => ⟨i, rfl⟩) (fun i => Fin.elim0 i)
  closed (.implies (.implies p (.implies g .falsum)) .falsum)

private theorem combine_holds {L : List ℕ} (R : Relations ℕ L)
    (p : Formula L 0 CodeLanguage) (f : Formula CodeLanguage 0 []) :
    (combine p f).holds R Fin.elim0 (fun i => Fin.elim0 i) ↔
      ∃ T : Relations ℕ CodeLanguage, p.holds R Fin.elim0 T ∧
        f.holds T Fin.elim0 (fun i => Fin.elim0 i) := by
  classical
  unfold combine
  rw [closed_holds]
  refine exists_congr fun T => ?_
  change (¬ (_ → ¬ _)) ↔ _
  rw [Classical.not_imp, not_not]
  exact and_congr_right fun _ => rebind_holds R T f (fun i => ⟨i, rfl⟩) (fun i => Fin.elim0 i)
      Fin.elim0 (fun i => Fin.elim0 i) T (fun _ _ => Iff.rfl) (fun i => Fin.elim0 i)

private theorem presentation_exists (h : H2) (hs : H3) (L : List ℕ) :
    ∃ p : Formula L 0 CodeLanguage,
      ∀ (R : Relations ℕ L) (T : Relations ℕ CodeLanguage),
        p.holds R Fin.elim0 T ↔ ∃ E : Domain R ≃ ℕ, PreservesRelations (code R) T E := by
  obtain ⟨p, hp⟩ := h L
  obtain ⟨q, hq⟩ := hs
  let ρ : ∀ i : Fin ([2] : List ℕ).length, Slot (2 :: CodeLanguage) ([2].get i) :=
    Fin.cases ⟨0, rfl⟩ (fun i => Fin.elim0 i)
  let q' := rebind (L := L) q (fun i => Fin.elim0 i) ρ
  refine ⟨exR (andF q' p), ?_⟩
  intro R T
  rw [holds_exR]
  have hnum (s : (Fin 2 → ℕ) → Prop) :
      q'.holds R Fin.elim0 (pushRelation s T) ↔ IsSuccessor s := by
    refine (rebind_holds R emptyR q (fun i => Fin.elim0 i) ρ
      Fin.elim0 (pushRelation s emptyR) (pushRelation s T)
      (fun i => Fin.elim0 i) ?_).trans (hq s)
    intro i
    exact Fin.cases (fun _ => Iff.rfl) (fun j => Fin.elim0 j) i
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hs', hps⟩ := (holds_andF _ _ _ _ _).mp hs
    exact presentation_iff.mp ((hp R T s ((hnum s).mp hs')).mp hps)
  · intro ht
    let s : (Fin 2 → ℕ) → Prop := fun x => x 1 = x 0 + 1
    have hstandard : IsSuccessor s := ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
    exact ⟨s, (holds_andF _ _ _ _ _).mpr
      ⟨(hnum s).mpr hstandard, (hp R T s hstandard).mpr (presentation_iff.mpr ht)⟩⟩

private theorem transfer_code {L : List ℕ} (h : H2) (hs : H3) {R S : Relations ℕ L}
    (hRS : TheoryEq R S) : TheoryEq (code R) (code S) := by
  obtain ⟨p, hp⟩ := presentation_exists h hs L
  have present (T : Relations ℕ L) (f : Formula CodeLanguage 0 []) :
      (combine p f).holds T Fin.elim0 (fun i => Fin.elim0 i) ↔
        f.holds (code T) Fin.elim0 (fun i => Fin.elim0 i) := by
    rw [combine_holds]
    have eval (U : Relations ℕ CodeLanguage) (E : Domain T ≃ ℕ)
        (he : PreservesRelations (code T) U E) :
        f.holds (code T) Fin.elim0 (fun i => Fin.elim0 i) ↔
          f.holds U Fin.elim0 (fun i => Fin.elim0 i) := by
      have he0 : E ∘ (Fin.elim0 : Fin 0 → Domain T) = Fin.elim0 := Subsingleton.elim _ _
      simpa only [he0] using holds_congr E he f Fin.elim0
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    constructor
    · rintro ⟨U, hU, hf⟩
      obtain ⟨E, he⟩ := (hp T U).mp hU
      exact (eval U E he).mpr hf
    · intro hf
      let : Infinite (Domain T) :=
        Infinite.of_injective (Sum.inl : ℕ → Domain T) Sum.inl_injective
      let E : Domain T ≃ ℕ := Classical.choice inferInstance
      let U : Relations ℕ CodeLanguage := fun i x => code T i (E.symm ∘ x)
      have he : PreservesRelations (code T) U E := by
        intro i x
        simp [U, Function.comp_def]
      exact ⟨U, (hp T U).mpr ⟨E, he⟩, (eval U E he).mp hf⟩
  intro f
  exact (present R f).symm.trans ((hRS (combine p f)).trans (present S f))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_506971_R1.H2 := by
  intro h₁ h₂ h₃ h₄ hl k m R S ht a _
  have hr := (h₁ _ R).1
  have hs := (h₁ _ S).1
  obtain ⟨E, hE⟩ := h₄ hl _ R S hr hs (transfer_code h₂ h₃ ht)
  obtain ⟨e, he⟩ := (h₁ _ R).2 S ⟨E, hE⟩
  exact ⟨e a, fun f => holds_congr e he f (fun _ => a) _ _ (fun i => Fin.elim0 i)⟩

end OMA.R_mo_506971_R1_H2_R1
