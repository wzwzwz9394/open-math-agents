import OMAReductions.R_arxiv_2502_05875_R1_H2_R2

/-!
# Affine separation and constraints on larger covers

H1 asserts profinite semidistributivity for the connected affine
case of rank at least three, with the Cartan form conditions stated
directly. A surjective complete lattice homomorphism has both
adjoints. To see that its target is also semidistributive, lift
the join equation along the left adjoint and the meet equation
along the right adjoint. This lets H1 handle any choice of lattice
structure giving the required order.

H2 asserts that a cover changing at least two roots requires an
infinite lower set, an upper set with infinite complement, and a
nonpositive direction of the geometric form on the simplex.

H3 gives a finite obstruction in arbitrary rank. Two distinct
changed roots have the same strict signs and the same zero set
against all linear functionals respecting a finite signed subset
of the unchanged roots. A strictly positive combination of at
least three of those signed roots gives zero or one of the two
signs of the first changed root.

H4 restricts the remaining separation question to indefinite
diagrams with both kinds of obstructions. It retains the full
support requirement on the possibly different cover to separate.

The theoretical researcher supplied the decomposition, quotient
argument and finite trace obstruction. The independent researcher
supplied the finite cone analysis and geometric representation
components. The affine proof builds on our earlier formalizations
of the lattice and positive definite cases.
-/

namespace OMA.R_arxiv_2502_05875_R1_H2_R2_H3_R1

open OMA.S_arxiv_2502_05875

namespace Threshold229

theorem onto_sd {A B : Type} [CompleteLattice A] [CompleteLattice B]
    (p : CompleteLatticeHom A B) (s : Function.Surjective p) (h : IsSemidistributive A) :
    IsSemidistributive B := by
  let l := fun y => sInf {x | y ≤ p x}
  let u := fun y => sSup {x | p x ≤ y}
  have eq (y : B) : p (l y) = y := by
    obtain ⟨x,rfl⟩ := s y
    unfold l
    rw [map_sInf]
    exact le_antisymm (sInf_le ⟨x,le_rfl,rfl⟩)
      (le_sInf (by rintro _ ⟨a,m,rfl⟩; exact m))
  have er (y : B) : p (u y) = y := by
    obtain ⟨x,rfl⟩ := s y
    unfold u
    rw [map_sSup]
    exact le_antisymm (sSup_le (by rintro _ ⟨a,m,rfl⟩; exact m)) (le_sSup ⟨x,le_rfl,rfl⟩)
  have mono : Monotone p := by
    intro x y le
    rw [← sup_eq_right,← map_sup,sup_eq_right.mpr le]
  have gl : GaloisConnection l p :=
    fun y x => ⟨fun m => (eq y).ge.trans (mono m),fun m => sInf_le m⟩
  have gu : GaloisConnection p u :=
    fun x y => ⟨fun m => le_sSup m,fun m => (mono m).trans (er y).le⟩
  constructor
  · intro a b c e
    have d := h.1 (l a) (l b) (l c) (by rw [← gl.l_sup,← gl.l_sup,e])
    simpa only [map_sup,map_inf,eq] using congrArg p d
  intro a b c e
  have d := h.2 (u a) (u b) (u c) (by rw [← gu.u_inf,← gu.u_inf,e])
  simpa only [map_sup,map_inf,er] using congrArg p d

theorem send {A B : Type} [CompleteLattice A] [CompleteLattice B] (e : A ≃o B)
    (h : IsSemidistributive B) (q : HasSeparatingFiniteQuotients B)
    {x y : A} (n : x ≠ y) :
    ∃ (k : ℕ) (F : CompleteLattice (Fin k))
      (f : @CompleteLatticeHom A (Fin k) _ F),
      Function.Surjective f ∧ f x ≠ f y ∧ @IsSemidistributive _ F.toLattice := by
  obtain ⟨k,F,p,s,d⟩ := q (e x) (e y) (fun i => n (e.injective i))
  let _ := F
  let t : CompleteLatticeHom A B :=
    { toFun := e
      map_sInf' := fun a => by rw [e.map_sInf,sInf_image]
      map_sSup' := fun a => by rw [e.map_sSup,sSup_image] }
  exact ⟨k,F,p.comp t,s.comp e.surjective,d,onto_sd p s h⟩

theorem carry {A : Type} (L R : CompleteLattice A)
    (e : ∀ a b, L.le a b ↔ R.le a b)
    (h : @IsSemidistributive _ R.toLattice)
    (q : @HasSeparatingFiniteQuotients _ R)
    {x y : A} (n : x ≠ y) :
    ∃ (k : ℕ) (F : CompleteLattice (Fin k))
      (f : @CompleteLatticeHom A (Fin k) L F),
      Function.Surjective f ∧ f x ≠ f y ∧ @IsSemidistributive _ F.toLattice := by
  exact @send A A L R ⟨Equiv.refl _,fun {_ _} => (e _ _).symm⟩ h q x y n

end Threshold229

def H1 : Prop :=
  ∀ (T : Type) [Finite T], 3 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
    (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
    (∀ (J : Finset T) (t : ↥J → ℝ), 0 ≤ ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j) →
    (∃ (J : Finset T) (t : ↥J → ℝ), t ≠ 0 ∧
      ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j = 0) →
    ∃ L : CompleteLattice (Biclosed D), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L

def H2 : Prop :=
  ∀ (T : Type) [Finite T] (D : CoxeterMatrix T) (x y : Biclosed D), x ⋖ y →
    ∀ a ∈ y.val, a ∉ x.val → ∀ b ∈ y.val, b ∉ x.val → a ≠ b →
    x.val.Infinite ∧ (positiveRoots D \ y.val).Infinite ∧
    ∃ (J : Finset T) (t : ↥J → ℝ), (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
      ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j ≤ 0

def H3 : Prop :=
  ∀ (T : Type) (D : CoxeterMatrix T) (x y : Biclosed D), x ⋖ y →
    x.val.Nonempty → (positiveRoots D \ y.val).Nonempty →
    ∀ a ∈ y.val, a ∉ x.val → ∀ b ∈ y.val, b ∉ x.val → a ≠ b →
    ∃ U : Set (RootSpace T), U.Finite ∧
      U ⊆ x.val ∪ (fun z => -z) '' (positiveRoots D \ y.val) ∧
      (∀ g : RootSpace T →ₗ[ℝ] ℝ, (∀ w ∈ U, 0 ≤ g w) →
        (0 < g a ↔ 0 < g b) ∧ (g a < 0 ↔ g b < 0)) ∧
      ∃ (s : Finset (RootSpace T)) (w : RootSpace T → ℝ),
        3 ≤ s.card ∧ (↑s : Set (RootSpace T)) ⊆ U ∧ (∀ r ∈ s, 0 < w r) ∧
        ∑ r ∈ s, w r • r ∈ ({0, a, -a} : Set (RootSpace T))

def H4 : Prop :=
  ∀ (T : Type) [Finite T], 3 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
    (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
    (∃ (J : Finset T) (t : ↥J → ℝ), ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j < 0) →
    (∃ (i : T) (a b : Biclosed D) (v : RootSpace T),
       a ⋖ b ∧ simpleRoot i ∉ a.val ∧ simpleRoot i ∈ b.val ∧
       v ∈ b.val ∧ v ∉ a.val ∧ v ≠ simpleRoot i ∧
       a.val.Infinite ∧ (positiveRoots D \ b.val).Infinite ∧
       ∀ p ∈ b.val, p ∉ a.val → ∀ q ∈ b.val, q ∉ a.val → p ≠ q →
       ∃ U : Set (RootSpace T), U.Finite ∧
         U ⊆ a.val ∪ (fun z => -z) '' (positiveRoots D \ b.val) ∧
         (∀ g : RootSpace T →ₗ[ℝ] ℝ, (∀ w ∈ U, 0 ≤ g w) →
           (0 < g p ↔ 0 < g q) ∧ (g p < 0 ↔ g q < 0)) ∧
         ∃ (s : Finset (RootSpace T)) (w : RootSpace T → ℝ),
           3 ≤ s.card ∧ (↑s : Set (RootSpace T)) ⊆ U ∧ (∀ r ∈ s, 0 < w r) ∧
           ∑ r ∈ s, w r • r ∈ ({0, p, -p} : Set (RootSpace T))) →
    ∀ L : CompleteLattice (Biclosed D), (∀ a b, L.le a b ↔ a.val ⊆ b.val) →
      ∀ x y : Biclosed D, x ⋖ y → (∀ v ∈ y.val, v ∉ x.val → ∀ i : T, v i ≠ 0) →
        ∃ (k : ℕ) (F : CompleteLattice (Fin k))
          (f : @CompleteLatticeHom (Biclosed D) (Fin k) L F),
          Function.Surjective f ∧ f x ≠ f y ∧ @IsSemidistributive _ F.toLattice

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2502_05875_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4 T _ sz D cn bad L ord x y h xy
  obtain ⟨i,a,b,v,c,n,m,k,e,ne⟩ := bad
  obtain ⟨f,g,J,t,_,sm,lo⟩ := h2 T D a b c v k e _ m n ne
  by_cases ps : ∀ (K : Finset T) (r : ↥K → ℝ),
      0 ≤ ∑ l : ↥K, r l * ∑ j : ↥K, cartan D l.val j.val * r j
  · have nt : t ≠ 0 := by intro z; simp [z] at sm
    obtain ⟨P,pr,sd,sep⟩ := h1 T sz D cn ps ⟨J,t,nt,le_antisymm lo (ps J t)⟩
    exact Threshold229.carry L P (fun u w => (ord u w).trans (pr u w).symm) sd sep h.1.ne
  push Not at ps
  exact h4 T sz D cn ps
    ⟨i,a,b,v,c,n,m,k,e,ne,f,g,h3 T D a b c f.nonempty g.nonempty⟩ L ord x y h xy

end OMA.R_arxiv_2502_05875_R1_H2_R2_H3_R1
