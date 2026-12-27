import OMAReductions.R_arxiv_2502_05875_R1_H2_R2_H1_R1

/-!
Profinite semidistributivity for positive definite Coxeter systems.

We assume positive definiteness on each finite principal submatrix.
Neither a bound uniform in the rank nor a finite label set is needed.

Normalize each root of a finite subsystem by its height. Compactness
of the nonnegative simplex gives a positive minimum of the form. Unit
norm bounds the height, and descent proves that bounded-height root
sets are finite. A finite maximal common lower bound is greatest. Every
cover changes just one root, by moving the lower set down across its
simple walls.

Refining finite observations across simple walls now gives the two
semidistributive identities and complete finite quotients separating
the biclosed sets. In arbitrary rank parabolic support gives two
adjoints of every finite restriction. Directed unions and these
adjoints lift the result from finite subsystems.

The theoretical researcher developed the positive form argument,
height descent, interpolation, wall refinements and transfer. The
independent researcher developed the Tits representation, finite
parabolic support and the finite maximum extraction used here. We
reuse our joint proofs of the H2 and H4 branches of
arxiv-2502.05875.R1.H2.R2, with the original component maps from
@bigdegenenergy in the first reduction. All supporting results are
proved here or supplied by the imported reductions.
-/

/-! ### Refining complete finite quotients across a simple wall -/

namespace Refinement222

/-- An observation is exact if equality is a lattice congruence with
interval fibers and the observed operations obey both semidistributive
laws. No order on the observation space is specified. -/
structure Exact {A B : Type} [Lattice A] (p : A → B) : Prop where
  join : ∀ {w x y z : A}, p w = p x → p y = p z → p (w ⊔ y) = p (x ⊔ z)
  meet : ∀ {w x y z : A}, p w = p x → p y = p z → p (w ⊓ y) = p (x ⊓ z)
  interval : ∀ x, ∃ l u : A, ∀ y, p y = p x ↔ l ≤ y ∧ y ≤ u
  joinSD : ∀ x y z, p (x ⊔ y) = p (x ⊔ z) → p (x ⊔ (y ⊓ z)) = p (x ⊔ y)
  meetSD : ∀ x y z, p (x ⊓ y) = p (x ⊓ z) → p (x ⊓ (y ⊔ z)) = p (x ⊓ y)

variable {A B C : Type} [CompleteLattice A] {p : A → B}

theorem Exact.recode (h : Exact p) (q : A → C)
    (same : ∀ a b, q a = q b ↔ p a = p b) : Exact q := by
  constructor
  · intro w x y z wx yz
    exact (same _ _).mpr (h.join ((same _ _).mp wx) ((same _ _).mp yz))
  · intro w x y z wx yz
    exact (same _ _).mpr (h.meet ((same _ _).mp wx) ((same _ _).mp yz))
  · intro x
    obtain ⟨l,u,b⟩ := h.interval x
    exact ⟨l,u,fun y => (same _ _).trans (b y)⟩
  · intro x y z e
    exact (same _ _).mpr (h.joinSD _ _ _ ((same _ _).mp e))
  · intro x y z e
    exact (same _ _).mpr (h.meetSD _ _ _ ((same _ _).mp e))

theorem Exact.realize (h : Exact p) (sur : Function.Surjective p) :
    ∃ (L : CompleteLattice B) (f : @CompleteLatticeHom A B _ L),
      (∀ a, f a = p a) ∧ Function.Surjective f := by
  choose v hv using sur
  choose bot top bounds using fun b => h.interval (v b)
  have cut (b : B) (x : A) : p x = b ↔ bot b ≤ x ∧ x ≤ top b := by
    simpa only [hv] using bounds b x
  have lu (b : B) : bot b ≤ top b := (le_trans ((cut b _).mp (hv b)).1 ((cut b _).mp (hv b)).2)
  have pl (b : B) : p (bot b) = b := (cut _ _).mpr ⟨le_rfl,lu b⟩
  have pu (b : B) : p (top b) = b := (cut _ _).mpr ⟨lu b,le_rfl⟩
  let : PartialOrder B := PartialOrder.lift top (Function.LeftInverse.injective pu)
  have m : Monotone p := by
    intro x y le
    have e : p (top (p x) ⊔ y) = p y :=
      (h.join (pu _) (rfl : p y = p y)).trans (congrArg p (sup_eq_right.mpr le))
    exact le_sup_left.trans ((cut _ _).mp e).2
  have gc : GaloisConnection p top := by
    intro x b
    exact ⟨fun le => ((cut (p x) x).mp rfl).2.trans le,
      fun le => (m le).trans (pu b).le⟩
  have gc' : GaloisConnection bot p := by
    intro b x
    refine ⟨fun le => (pl b).ge.trans (m le), fun le => ?_⟩
    have e : p (top b ⊓ x) = b := by
      have eq := h.meet (rfl : p (top b) = p (top b)) (pu (p x)).symm
      exact eq.trans ((congrArg p (inf_eq_left.mpr (show top b ≤ top (p x) from le))).trans (pu b))
    exact ((cut _ _).mp e).1.trans inf_le_right
  let : CompleteLattice B := (gc.toGaloisInsertion fun b => (pu b).ge).liftCompleteLattice
  exact ⟨inferInstance,
    { toFun := p
      map_sInf' := fun s => by rw [gc'.u_sInf,sInf_image]
      map_sSup' := fun s => by rw [gc.l_sSup,sSup_image] }, fun _ => rfl,fun b => ⟨_,hv b⟩⟩

theorem Exact.with_laws (h : Exact p) (sur : Function.Surjective p) :
    ∃ (L : CompleteLattice B), let _ := L
    ∃ f : CompleteLatticeHom A B, (∀ a, f a = p a) ∧ Function.Surjective f ∧
      (∀ x y z : B, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
      (∀ x y z : B, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y) := by
  obtain ⟨L,f,e,hf⟩ := h.realize sur
  let _ := L
  refine ⟨L,f,e,hf,?_,?_⟩
  · intro x y z
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,rfl⟩ := hf y
    obtain ⟨c,rfl⟩ := hf z
    simp only [← map_sup,← map_inf]
    simpa only [e] using h.joinSD a b c
  · intro x y z
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,rfl⟩ := hf y
    obtain ⟨c,rfl⟩ := hf z
    simp only [← map_inf,← map_sup]
    simpa only [e] using h.meetSD a b c

end Refinement222

namespace Refinement222

/-- Two principal intervals interchanged by a simple reflection.
The only hypothesis about covers is for a cover crossing the cut. -/
structure Wall {A : Type} [Lattice A] (P : A → Prop) (s : A → A) (a b : A) : Prop where
  up : ∀ x, P x ↔ a ≤ x
  down : ∀ x, ¬ P x ↔ x ≤ b
  inv : ∀ x, s (s x) = x
  flip : ∀ x, P (s x) ↔ ¬ P x
  mono : ∀ {x y}, (P x ↔ P y) → x ≤ y → s x ≤ s y
  cross : ∀ {x y}, ¬ P x → P y → x ≤ y → x ≤ s y
  jump : ∀ {x y}, ¬ P x → P y → x ⋖ y → s x = y

variable {A : Type} [Lattice A] {P : A → Prop} {s : A → A} {a b : A}

namespace Wall

theorem cross' (w : Wall P s a b) {x y} (hx : ¬ P x) (hy : P y) (le : x ≤ y) :
    s x ≤ y := by
  have t := w.mono (show P x ↔ P (s y) by rw [w.flip]; simp [hx,hy]) (w.cross hx hy le)
  rwa [w.inv] at t

theorem dual (w : Wall P s a b) : Wall (A := Aᵒᵈ) (fun x => ¬P x) s b a := by
  constructor
  · exact w.down
  · intro x
    exact not_not.trans (w.up _)
  · exact w.inv
  · intro x
    exact not_congr (w.flip _)
  · intro x y he le
    exact w.mono (not_iff_not.mp he.symm) le
  · intro x y hx hy le
    exact w.cross' hy (not_not.mp hx) le
  · intro x y hx hy cov
    have e := w.jump hy (not_not.mp hx) (show @CovBy A _ y x from
      ⟨cov.1,fun {_} h g => cov.2 g h⟩)
    exact (congrArg s e).symm.trans (w.inv _)

theorem join_bit (w : Wall P s a b) (x y : A) : P (x ⊔ y) ↔ P x ∨ P y := by
  apply not_iff_not.mp
  rw [not_or,w.down,w.down,w.down,sup_le_iff]

theorem meet_bit (w : Wall P s a b) (x y : A) : P (x ⊓ y) ↔ P x ∧ P y := by
  rw [w.up,w.up,w.up,le_inf_iff]

theorem same_join (w : Wall P s a b) {x y} (h : P x ↔ P y) :
    s (x ⊔ y) = s x ⊔ s y := by
  have ex : P (x ⊔ y) ↔ P x := by rw [w.join_bit,← h,or_self]
  have ey := ex.trans h
  have dualbit : P (s (s x ⊔ s y)) ↔ P x := by
    rw [w.flip,w.join_bit,w.flip,w.flip,← h,or_self,not_not]
  refine le_antisymm ?_ (sup_le (w.mono ex.symm le_sup_left) (w.mono ey.symm le_sup_right))
  have sub : x ⊔ y ≤ s (s x ⊔ s y) := by
    have p : P (s x) ↔ P (s x ⊔ s y) := by rw [w.join_bit,w.flip,w.flip,← h,or_self]
    have q : P (s y) ↔ P (s x ⊔ s y) := by rw [w.join_bit,w.flip,w.flip,← h,or_self]
    exact sup_le (by simpa only [w.inv] using w.mono p le_sup_left)
      (by simpa only [w.inv] using w.mono q le_sup_right)
  simpa only [w.inv] using w.mono (ex.trans dualbit.symm) sub

theorem same_meet (w : Wall P s a b) {x y} (h : P x ↔ P y) :
    s (x ⊓ y) = s x ⊓ s y :=
  w.dual.same_join (x:=x) (y:=y) (not_congr h)

theorem jump_join (w : Wall P s a b) {y} (hy : ¬ P y) :
    s (a ⊔ y) = b ⊓ (a ⊔ y) := by
  let v := a ⊔ y
  have hv : P v := (w.up _).mpr le_sup_left
  have hn : ¬ P (b ⊓ v) := (w.down _).mpr inf_le_left
  have c : b ⊓ v ⋖ v := by
    refine ⟨lt_of_le_of_ne inf_le_right (fun e => hn (e.symm ▸ hv)),?_⟩
    intro z l g
    by_cases hz : P z
    · have yz : y ≤ z := (le_inf ((w.down _).mp hy) (show y ≤ v from le_sup_right)).trans l.le
      exact g.not_ge (sup_le ((w.up _).mp hz) yz)
    · exact l.not_ge (le_inf ((w.down _).mp hz) g.le)
  exact (congrArg s (w.jump hn hv c)).symm.trans (w.inv _)

theorem mixed_join (w : Wall P s a b) {x y} (hx : P x) (hy : ¬ P y) :
    s (x ⊔ y) = s x ⊔ (b ⊓ (a ⊔ y)) := by
  have p := w.same_join (x:=x) (y:=a ⊔ y)
    (iff_of_true hx ((w.up _).mpr le_sup_left))
  rwa [w.jump_join hy,← sup_assoc,sup_eq_left.mpr ((w.up _).mp hx)] at p

theorem mixed_join' (w : Wall P s a b) {x y} (hx : P x) (hy : ¬ P y) :
    s (x ⊔ y) = s x ⊔ (b ⊓ (x ⊔ y)) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [w.mixed_join hx hy]
    exact sup_le_sup_left (inf_le_inf_left b
      (sup_le_sup_right ((w.up _).mp hx) y)) (s x)
  · exact w.mono (by rw [w.join_bit]; simp [hx]) le_sup_left
  · exact w.cross ((w.down _).mpr inf_le_left)
      ((w.join_bit _ _).mpr (Or.inl hx)) inf_le_right

end Wall
end Refinement222

namespace Refinement222

variable {A B : Type} [Lattice A] {P : A → Prop} {s : A → A} {a b : A} {f : A → B}

theorem Exact.dual (h : Exact f) : Exact (A := Aᵒᵈ) (B := B) f := by
  refine ⟨h.meet,h.join,?_,h.meetSD,h.joinSD⟩
  intro x
  obtain ⟨l,u,bds⟩ := h.interval x
  exact ⟨u,l,fun y => (bds _).trans and_comm⟩

namespace Wall

theorem reflected_join (w : Wall P s a b) (h : Exact f)
    {x y x' y' : A} (xx : P x ↔ P x') (yy : P y ↔ P y')
    (fx : f x = f x') (fy : f y = f y')
    (sx : f (s x) = f (s x')) (sy : f (s y) = f (s y')) :
    f (s (x ⊔ y)) = f (s (x' ⊔ y')) := by
  by_cases hx : P x <;> by_cases hy : P y
  · rw [w.same_join (iff_of_true hx hy),
        w.same_join (iff_of_true (xx.mp hx) (yy.mp hy))]
    exact h.join sx sy
  · rw [w.mixed_join hx hy,w.mixed_join (xx.mp hx) (mt yy.mpr hy)]
    exact h.join sx (h.meet rfl (h.join rfl fy))
  · rw [sup_comm x y,sup_comm x' y',w.mixed_join hy hx,
        w.mixed_join (yy.mp hy) (mt xx.mpr hx)]
    exact h.join sy (h.meet rfl (h.join rfl fx))
  · rw [w.same_join (iff_of_false hx hy),
        w.same_join (iff_of_false (mt xx.mpr hx) (mt yy.mpr hy))]
    exact h.join sx sy

/-- This second mixed formula compares just the two outputs. The
additional reflected coordinate in the hypothesis is used only when
the other two inputs belong to the same half. -/
theorem reflected_joinSD (w : Wall P s a b) (h : Exact f) (x y z : A)
    (side : P (x ⊔ y) ↔ P (x ⊔ z)) (eq : f (x ⊔ y) = f (x ⊔ z))
    (se : f (s (x ⊔ y)) = f (s (x ⊔ z))) :
    f (s (x ⊔ (y ⊓ z))) = f (s (x ⊔ y)) := by
  have same (t : P y ↔ P z) (u : P x ↔ P y) :
      f (s (x ⊔ (y ⊓ z))) = f (s (x ⊔ y)) := by
    have e : P x ↔ P (y ⊓ z) := by rw [w.meet_bit,← t,and_self]; exact u
    rw [w.same_join e,w.same_meet t,w.same_join u]
    rw [w.same_join u,w.same_join (u.trans t)] at se
    exact h.joinSD _ _ _ se
  have base := h.joinSD x y z eq
  by_cases hx : P x
  · by_cases hy : P y
    · by_cases hz : P z
      · exact same (iff_of_true hy hz) (iff_of_true hx hy)
      · have ht : ¬P (y ⊓ z) := fun c => hz ((w.meet_bit _ _).mp c).2
        apply Eq.trans _ se.symm
        rw [w.mixed_join' hx ht,w.mixed_join' hx hz]
        exact h.join rfl (h.meet rfl (base.trans eq))
    · have ht : ¬P (y ⊓ z) := fun c => hy ((w.meet_bit _ _).mp c).1
      rw [w.mixed_join' hx ht,w.mixed_join' hx hy]
      exact h.join rfl (h.meet rfl base)
  · have t : P y ↔ P z := by simpa only [w.join_bit,hx,false_or] using side
    by_cases hy : P y
    · have hz := t.mp hy
      have ht := (w.meet_bit _ _).mpr ⟨hy,hz⟩
      rw [sup_comm x y,sup_comm x z,w.mixed_join hy hx,w.mixed_join hz hx] at se
      rw [sup_comm x _,sup_comm x y,w.mixed_join ht hx,w.mixed_join hy hx,w.same_meet t]
      rw [sup_comm (s y),sup_comm (s z)] at se
      rw [sup_comm (s y ⊓ s z),sup_comm (s y)]
      exact h.joinSD _ _ _ se
    · exact same t (iff_of_false hx hy)

end Wall
end Refinement222

namespace Refinement222

variable {A B : Type} [Lattice A] {P : A → Prop} {s : A → A} {a b : A} {f : A → B}

namespace Wall

theorem clip (w : Wall P s a b) (h : Exact f) (x : A) :
    ∃ l u : A, (P l ↔ P x) ∧ (P u ↔ P x) ∧
      ∀ y : A, ((P y ↔ P x) ∧ f y = f x) ↔ l ≤ y ∧ y ≤ u := by
  obtain ⟨l,u,bds⟩ := h.interval x
  obtain ⟨lx,xu⟩ := (bds x).mp rfl
  by_cases hx : P x
  · refine ⟨a ⊔ l,u,iff_of_true ((w.up _).mpr le_sup_left) hx,
      iff_of_true ((w.up _).mpr (((w.up _).mp hx).trans xu)) hx,?_⟩
    intro y
    rw [bds,sup_le_iff,← w.up]
    tauto
  · refine ⟨l,b ⊓ u,iff_of_false ((w.down _).mpr (lx.trans ((w.down _).mp hx))) hx,
      iff_of_false ((w.down _).mpr inf_le_left) hx,?_⟩
    intro y
    rw [bds,le_inf_iff,← w.down]
    tauto

theorem refine_interval (w : Wall P s a b) (h : Exact f) (x : A) :
    ∃ l u : A, ∀ y : A, ((P y ↔ P x) ∧ f y = f x ∧ f (s y) = f (s x)) ↔ l ≤ y ∧ y ≤ u := by
  obtain ⟨l,u,_,_,one⟩ := w.clip h x
  obtain ⟨r,t,hr,ht,two⟩ := w.clip h (s x)
  refine ⟨l ⊔ s r,u ⊓ s t,?_⟩
  intro y
  rw [sup_le_iff,le_inf_iff]
  constructor
  · rintro ⟨side,e,g⟩
    have d : P (s y) ↔ P (s x) := by rw [w.flip,w.flip]; exact not_congr side
    obtain ⟨ly,yu⟩ := (one y).mp ⟨side,e⟩
    obtain ⟨ry,yt⟩ := (two (s y)).mp ⟨d,g⟩
    exact ⟨⟨ly,by simpa only [w.inv] using w.mono (hr.trans d.symm) ry⟩,
      yu,by simpa only [w.inv] using w.mono (d.trans ht.symm) yt⟩
  · rintro ⟨⟨ly,ry⟩,yu,yt⟩
    obtain ⟨side,e⟩ := (one y).mpr ⟨ly,yu⟩
    have a1 : P (s r) ↔ P x := by rw [w.flip,hr,w.flip,not_not]
    have a2 : P (s t) ↔ P x := by rw [w.flip,ht,w.flip,not_not]
    have g := (two (s y)).mpr ⟨by simpa only [w.inv] using w.mono (a1.trans side.symm) ry,
      by simpa only [w.inv] using w.mono (side.trans a2.symm) yt⟩
    exact ⟨side,e,g.2⟩

def observe (P : A → Prop) (s : A → A) (f : A → B) (x : A) : Prop × B × B :=
  (P x,f x,f (s x))

omit [Lattice A] in
theorem same_observe {x y : A} : observe P s f x = observe P s f y ↔
    (P x ↔ P y) ∧ f x = f y ∧ f (s x) = f (s y) := by simp [observe]

/-- Reflection refinement of a semidistributive observation. -/
theorem refine_exact (w : Wall P s a b) (h : Exact f) : Exact (observe P s f) := by
  constructor
  · intro x x' y y' e t
    obtain ⟨xx,fx,sx⟩ := same_observe.mp e
    obtain ⟨yy,fy,sy⟩ := same_observe.mp t
    exact same_observe.mpr ⟨by rw [w.join_bit,w.join_bit,xx,yy], h.join fx fy,
      w.reflected_join h xx yy fx fy sx sy⟩
  · intro x x' y y' e t
    obtain ⟨xx,fx,sx⟩ := same_observe.mp e
    obtain ⟨yy,fy,sy⟩ := same_observe.mp t
    exact same_observe.mpr ⟨by rw [w.meet_bit,w.meet_bit,xx,yy],h.meet fx fy,
      w.dual.reflected_join h.dual (not_congr xx) (not_congr yy) fx fy sx sy⟩
  · intro x
    obtain ⟨l,u,g⟩ := w.refine_interval h x
    exact ⟨l,u,fun y => same_observe.trans (g y)⟩
  · intro x y z e
    obtain ⟨side,eq,se⟩ := same_observe.mp e
    refine same_observe.mpr ⟨?_,h.joinSD x y z eq,w.reflected_joinSD h x y z side eq se⟩
    rw [w.join_bit,w.join_bit] at side
    rw [w.join_bit,w.join_bit,w.meet_bit]
    tauto
  · intro x y z e
    obtain ⟨side,eq,se⟩ := same_observe.mp e
    refine same_observe.mpr ⟨?_,h.meetSD x y z eq,
      w.dual.reflected_joinSD h.dual x y z (not_congr side) eq se⟩
    rw [w.meet_bit,w.meet_bit] at side
    rw [w.meet_bit,w.meet_bit,w.join_bit]
    tauto

end Wall
end Refinement222

namespace Projection222

variable {A : Type*} [CompleteLattice A]

/-- Joint order reflection needs only separating strictly comparable elements.
The separating quotients for the two laws can depend on the pair. -/
theorem semidistributive_of_strict (T : ℕ → Type)
    (sep : ∀ a b : A, a < b → ∃ (k : ℕ) (F : CompleteLattice (T k)),
      let _ := F
      ∃ f : CompleteLatticeHom A (T k), Function.Surjective f ∧ f a ≠ f b ∧
        (∀ x y z : T k, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
        (∀ x y z : T k, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)) :
    ((∀ x y z : A, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
     (∀ x y z : A, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)) ∧
    (∀ x y : A, x ≠ y →
      ∃ (k : ℕ) (F : CompleteLattice (T k)), let _ := F
      ∃ f : CompleteLatticeHom A (T k), Function.Surjective f ∧ f x ≠ f y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y z eq
    by_contra bad
    have lt : x ⊔ (y ⊓ z) < x ⊔ y := lt_of_le_of_ne (sup_le_sup_left inf_le_left x) bad
    obtain ⟨k,F,f,_,ne,sd,_⟩ := sep _ _ lt
    let _ := F
    apply ne
    rw [map_sup,map_inf,map_sup]
    exact sd _ _ _ (by simpa only [map_sup] using congrArg f eq)
  · intro x y z eq
    by_contra bad
    have lt : x ⊓ y < x ⊓ (y ⊔ z) :=
      lt_of_le_of_ne (inf_le_inf_left x le_sup_left) (Ne.symm bad)
    obtain ⟨k,F,f,_,ne,_,sd⟩ := sep _ _ lt
    let _ := F
    apply ne
    rw [map_inf,map_inf,map_sup]
    exact (sd _ _ _ (by simpa only [map_inf] using congrArg f eq)).symm
  · intro x y ne
    by_cases h : x ≤ y
    · obtain ⟨k,F,f,hf,d,_⟩ := sep x y (lt_of_le_of_ne h ne)
      exact ⟨k,F,f,hf,d⟩
    · have lt : x ⊓ y < x := lt_of_le_of_ne inf_le_left fun e =>
        h (e ▸ (inf_le_right : x ⊓ y ≤ y))
      obtain ⟨k,F,f,hf,d,_⟩ := sep _ _ lt
      let _ := F
      refine ⟨k,F,f,hf,fun e => d ?_⟩
      rw [map_inf,e,inf_idem]

end Projection222

namespace Refinement222

variable {A B I : Type} [CompleteLattice A] {f : A → B}

/-- Recode the realized finite alphabet by Fin k. -/
theorem Exact.separate [Finite B] (h : Exact f) {x y : A} (ne : f x ≠ f y) :
    ∃ (k : ℕ) (F : CompleteLattice (Fin k)), let _ := F
      ∃ q : CompleteLatticeHom A (Fin k), Function.Surjective q ∧ q x ≠ q y ∧
        (∀ x y z : Fin k, F.sup x y = F.sup x z → F.sup x (F.inf y z) = F.sup x y) ∧
        (∀ x y z : Fin k, F.inf x y = F.inf x z → F.inf x (F.sup y z) = F.inf x y) := by
  let e := Finite.equivFin (Set.range f)
  let p : A → Fin (Nat.card (Set.range f)) := e ∘ Set.rangeFactorization f
  have s : Function.Surjective p := e.surjective.comp Set.rangeFactorization_surjective
  have same (a b : A) : p a = p b ↔ f a = f b :=
    e.injective.eq_iff.trans Subtype.ext_iff
  obtain ⟨L,q,g,sq,sd⟩ := (h.recode p same).with_laws s
  exact ⟨_,L,q,sq,fun t => ne ((same _ _).mp ((g x).symm.trans (t.trans (g y)))),sd⟩

theorem unit_exact : Exact (fun _ : A => ()) := by
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => ⟨⊥,⊤,fun y =>
    ⟨fun _ => ⟨bot_le,le_top⟩,fun _ => rfl⟩⟩,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

/-- A word of wall involutions admits a common finite observation that
recovers a chosen final side. It also recovers the intermediate sides. -/
theorem word_observation (P : I → A → Prop) (s : I → A → A)
    (a b : I → A) (walls : ∀ i, Wall (P i) (s i) (a i) (b i))
    (i : I) (w : List I) :
    ∃ (D : Type) (_ : Finite D) (p : A → D), Exact p ∧
      ∀ x y, p x = p y →
        (P i (w.foldl (fun u j => s j u) x) ↔ P i (w.foldl (fun u j => s j u) y)) := by
  induction w with
  | nil =>
    refine ⟨_,inferInstance,_,(walls i).refine_exact unit_exact,?_⟩
    exact fun _ _ e => (Wall.same_observe.mp e).1
  | cons j w ih =>
    obtain ⟨D,fin,p,h,r⟩ := ih
    refine ⟨_,inferInstance,_,(walls j).refine_exact h,?_⟩
    exact fun _ _ e => r _ _ (Wall.same_observe.mp e).2.2

/-- A separating family of transported side tests suffices.
No continuity of binary operations or compactness is assumed. -/
theorem wall_criterion (P : I → A → Prop) (s : I → A → A)
    (a b : I → A) (walls : ∀ i, Wall (P i) (s i) (a i) (b i))
    (reach : ∀ x y : A, x < y → ∃ (i : I) (w : List I),
      ¬ (P i (w.foldl (fun u j => s j u) x) ↔ P i (w.foldl (fun u j => s j u) y))) :
    ((∀ x y z : A, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
     (∀ x y z : A, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)) ∧
    (∀ x y : A, x ≠ y →
      ∃ (k : ℕ) (F : CompleteLattice (Fin k)), let _ := F
      ∃ f : CompleteLatticeHom A (Fin k), Function.Surjective f ∧ f x ≠ f y) := by
  apply Projection222.semidistributive_of_strict Fin
  intro x y le
  obtain ⟨i,w,no⟩ := reach x y le
  obtain ⟨D,fin,p,h,r⟩ := word_observation P s a b walls i w
  exact h.separate (fun e => no (r x y e))

end Refinement222

noncomputable section

namespace Positive227

open CoxeterSystem Finset OMA.S_arxiv_2502_05875

/-! ### Part 1. Basic Root Properties in `OMA.S_arxiv_2502_05875` -/

private lemma simpleRoot_eq_single {I : Type*} [DecidableEq I] (i : I) :
    simpleRoot i = Finsupp.single i (1 : ℝ) := by
  classical
  unfold simpleRoot
  congr

private lemma simpleRoot_mem_positiveRoots {I : Type*} (M : CoxeterMatrix I) (i : I) :
    simpleRoot i ∈ positiveRoots M := by
  classical
  refine ⟨fun j => ?_, i, [], rfl⟩
  rw [simpleRoot_eq_single, Finsupp.single_apply]
  split_ifs <;> norm_num

private lemma cartan_diag {I : Type*} (M : CoxeterMatrix I) (i : I) :
    cartan M i i = 2 := by
  unfold cartan
  rw [M.diagonal i]
  simp [Real.cos_pi]

private lemma reflect_involutive {I : Type*} (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    reflect M (reflect M v i) i = v := by
  classical
  set s : ℝ := v.sum fun j z => z * cartan M j i
  have hsingle : s • simpleRoot i = Finsupp.single i s := by
    rw [simpleRoot_eq_single, Finsupp.smul_single', mul_one]
  have hsum : ((v - s • simpleRoot i).sum fun j z => z * cartan M j i) = -s := by
    have hadd : (v - s • simpleRoot i).sum (fun j z => z * cartan M j i) =
        v.sum (fun j z => z * cartan M j i) +
        (-(s • simpleRoot i)).sum (fun j z => z * cartan M j i) := by
      rw [sub_eq_add_neg]
      exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    have hneg : (-(s • simpleRoot i)).sum (fun j z => z * cartan M j i) = -2 * s := by
      rw [hsingle, ← Finsupp.single_neg, Finsupp.sum_single_index (zero_mul _), cartan_diag]
      ring
    rw [hadd, hneg]
    change s + -2 * s = -s
    ring
  unfold reflect
  change (v - s • simpleRoot i) -
    ((v - s • simpleRoot i).sum fun j z => z * cartan M j i) • simpleRoot i = v
  rw [hsum]
  simp [neg_smul, sub_eq_add_neg, add_assoc]

private lemma reflect_zero {I : Type*} (M : CoxeterMatrix I) (i : I) :
    reflect M 0 i = 0 := by
  simp [reflect]

private lemma foldl_reflect_ne_zero {I : Type*} (M : CoxeterMatrix I) :
    ∀ (w : List I) (v : RootSpace I), v ≠ 0 → w.foldl (reflect M) v ≠ 0
  | [], v, hv => hv
  | i :: w, v, hv => by
      refine foldl_reflect_ne_zero M w _ ?_
      intro h0
      apply hv
      have := congrArg (fun u => reflect M u i) h0
      simpa [reflect_involutive, reflect_zero] using this

private lemma ne_zero_of_mem_positiveRoots {I : Type*} {M : CoxeterMatrix I}
    {v : RootSpace I} (hv : v ∈ positiveRoots M) : v ≠ 0 := by
  classical
  rcases hv.2 with ⟨i, w, rfl⟩
  refine foldl_reflect_ne_zero M w _ ?_
  intro h0
  have h1 := congrArg (fun u : RootSpace I => u i) h0
  rw [simpleRoot_eq_single, Finsupp.single_eq_same] at h1
  norm_num at h1

private def botBiclosed {I : Type} (M : CoxeterMatrix I) : Biclosed M :=
  ⟨∅, Set.empty_subset _, fun _ _ hu => hu.elim, by
    rw [Set.sdiff_empty]
    intro _ _ _ _ _ _ _ _ hr
    exact hr⟩

private def opp {I : Type} {M : CoxeterMatrix I} (x : Biclosed M) : Biclosed M :=
  ⟨positiveRoots M \ x.val, Set.sdiff_subset, x.property.2.2, by
    rw [Set.sdiff_sdiff_cancel_left x.property.1]
    exact x.property.2.1⟩

private lemma untouched {I : Type} (M : CoxeterMatrix I) (u : RootSpace I) {i j : I}
    (e : i ≠ j) : reflect M u j i = u i := by
  classical
  simp [reflect, Finsupp.sub_apply, simpleRoot_eq_single, e]

/-! ### Part 2. Finite-Rank Tits Geometric Representation -/

section TitsRep

variable {B : Type*} [Fintype B] [DecidableEq B]

omit [Fintype B] in
private def cEntry (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if i = j then 1
  else if M i j = 0 then -1
  else -Real.cos (Real.pi / (M i j : ℝ))

omit [Fintype B] in
private lemma cEntry_self (M : CoxeterMatrix B) (i : B) : cEntry M i i = 1 := by
  simp [cEntry]

omit [Fintype B] in
private lemma cEntry_symm (M : CoxeterMatrix B) (i j : B) : cEntry M i j = cEntry M j i := by
  unfold cEntry
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', M.symmetric i j]

omit [Fintype B] in
private lemma cEntry_nonpos_of_ne (M : CoxeterMatrix B) {i j : B} (h : i ≠ j) :
    cEntry M i j ≤ 0 := by
  unfold cEntry
  rw [if_neg h]
  by_cases h0 : M i j = 0
  · rw [if_pos h0]; norm_num
  · rw [if_neg h0]
    have h2 : 2 ≤ M i j := by
      have h1 : M i j ≠ 1 := M.off_diagonal i j h
      omega
    have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 2 := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      exact_mod_cast h2
    have hcos : 0 ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, div_nonneg Real.pi_pos.le (Nat.cast_nonneg (M i j))], hle⟩
    linarith

private def bilin (M : CoxeterMatrix B) (i : B) (v : B → ℝ) : ℝ :=
  ∑ j : B, cEntry M i j * v j

private lemma bilin_add (M : CoxeterMatrix B) (i : B) (v w : B → ℝ) :
    bilin M i (v + w) = bilin M i v + bilin M i w := by
  simp [bilin, mul_add, Finset.sum_add_distrib]

private lemma bilin_smul (M : CoxeterMatrix B) (i : B) (a : ℝ) (v : B → ℝ) :
    bilin M i (a • v) = a * bilin M i v := by
  simp only [bilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma bilin_single (M : CoxeterMatrix B) (i j : B) :
    bilin M i (Pi.single j (1 : ℝ)) = cEntry M i j := by
  simp [bilin, Pi.single_apply]

private def sRefl (M : CoxeterMatrix B) (i : B) : Module.End ℝ (B → ℝ) where
  toFun v := v - (2 * bilin M i v) • Pi.single i (1 : ℝ)
  map_add' v w := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bilin_add]
    ring
  map_smul' a v := by
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, bilin_smul]
    ring

private lemma sRefl_apply (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    sRefl M i v = v - (2 * bilin M i v) • Pi.single i (1 : ℝ) := rfl

private lemma bilin_sRefl (M : CoxeterMatrix B) (i j : B) (v : B → ℝ) :
    bilin M j (sRefl M i v) = bilin M j v - 2 * cEntry M j i * bilin M i v := by
  have hsub : bilin M j (v - (2 * bilin M i v) • Pi.single i (1 : ℝ)) =
      bilin M j v - bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
    rw [sub_eq_add_neg, bilin_add]
    have hneg : bilin M j (-((2 * bilin M i v) • Pi.single i (1 : ℝ))) =
        -bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
      have := bilin_smul M j (-1) ((2 * bilin M i v) • Pi.single i (1 : ℝ))
      simpa using this
    rw [hneg, sub_eq_add_neg]
  rw [sRefl_apply, hsub, bilin_smul, bilin_single]
  ring

private lemma bilin_sRefl_self (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    bilin M i (sRefl M i v) = -bilin M i v := by
  rw [bilin_sRefl, cEntry_self]
  ring

private lemma sRefl_mul_self (M : CoxeterMatrix B) (i : B) :
    sRefl M i * sRefl M i = 1 := by
  apply LinearMap.ext; intro v; ext k
  change sRefl M i (sRefl M i v) k = v k
  rw [sRefl_apply, bilin_sRefl_self, sRefl_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def chebS (θ : ℝ) (r : ℤ) : ℝ :=
  Real.sin ((r : ℝ) * θ) / Real.sin θ

private lemma chebS_rec (θ : ℝ) (hsin : Real.sin θ ≠ 0) (r : ℤ) :
    chebS θ (r + 1) + chebS θ (r - 1) = 2 * Real.cos θ * chebS θ r := by
  unfold chebS
  field_simp [hsin]
  have h1 : ((r + 1 : ℤ) : ℝ) * θ = (r : ℝ) * θ + θ := by push_cast; ring
  have h2 : θ * ((r - 1 : ℤ) : ℝ) = (r : ℝ) * θ - θ := by push_cast; ring
  have h3 : θ * (r : ℝ) = (r : ℝ) * θ := by ring
  rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
  ring

private lemma chebS_zero (θ : ℝ) : chebS θ 0 = 0 := by simp [chebS]

private lemma chebS_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ 1 = 1 := by
  simp [chebS, hsin]

private lemma chebS_neg_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ (-1) = -1 := by
  simp [chebS, hsin]

omit [Fintype B] [DecidableEq B] in
private lemma coxeter_two_le (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) :
    2 ≤ M i j := by
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  omega

private lemma bilin_pow_sRefl_mul (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
    (hm : M i j ≠ 0) (v : B → ℝ) (k : ℕ) :
    let θ := Real.pi / (M i j : ℝ)
    bilin M i (((sRefl M i * sRefl M j) ^ k) v) =
      -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v ∧
    bilin M j (((sRefl M i * sRefl M j) ^ k) v) =
      chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v := by
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    exact div_lt_self Real.pi_pos hm1
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  have hc_ji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hc_ij]
  induction k with
  | zero =>
    simp [chebS_neg_one θ hsin, chebS_zero, chebS_one θ hsin]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    dsimp only
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have hb1 : bilin M i (sRefl M i (sRefl M j w)) =
        -(bilin M i w + 2 * Real.cos θ * bilin M j w) := by
      rw [bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hb2 : bilin M j (sRefl M i (sRefl M j w)) =
        2 * Real.cos θ * bilin M i w + (4 * (Real.cos θ) ^ 2 - 1) * bilin M j w := by
      rw [bilin_sRefl, hc_ji, bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have hr3 := chebS_rec θ hsin (2 * (k : ℤ) + 2)
    have hz1 : (2 * ((k + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) + 1 := by push_cast; ring
    have hz2 : (2 * ((k + 1 : ℕ) : ℤ)) = 2 * (k : ℤ) + 2 := by push_cast; ring
    have hz3 : (2 * (k : ℤ) + 2 + 1) = 2 * (k : ℤ) + 3 := by ring
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    have he3 : 2 * (k : ℤ) + 2 + 1 = 2 * (k : ℤ) + 3 := by ring
    have he4 : 2 * (k : ℤ) + 2 - 1 = 2 * (k : ℤ) + 1 := by ring
    rw [he1, he2] at hr2
    rw [he3, he4] at hr3
    rw [hz1, hz2, hz3]
    constructor
    · rw [hb1, ih1, ih2]
      linear_combination (bilin M i v) * hr1 + (bilin M j v) * hr2
    · rw [hb2, ih1, ih2]
      linear_combination -(2 * Real.cos θ * bilin M i v) * hr1 -
        (2 * Real.cos θ * bilin M j v) * hr2 - (bilin M i v) * hr2 - (bilin M j v) * hr3

private lemma sRefl_mul_pow_eq_one (M : CoxeterMatrix B) (i j : B) :
    (sRefl M i * sRefl M j) ^ (M i j) = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one, sRefl_mul_self]
  by_cases hm : M i j = 0
  · rw [hm, pow_zero]
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  apply LinearMap.ext; intro v; ext t
  change ((sRefl M i * sRefl M j) ^ m) v t = v t
  have hstep : ∀ k : ℕ, ((sRefl M i * sRefl M j) ^ (k + 1)) v t -
      ((sRefl M i * sRefl M j) ^ k) v t =
      -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
        (if t = i then 1 else 0) -
      2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
        (if t = j then 1 else 0) := by
    intro k
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have h1 : bilin M i w =
        -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).1
    have h2 : bilin M j w =
        chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).2
    have hbi : bilin M i (sRefl M j w) = bilin M i w + 2 * Real.cos θ * bilin M j w := by
      rw [bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    rw [he1, he2] at hr2
    have hbi' : bilin M i (sRefl M j w) =
        chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v := by
      rw [hbi, h1, h2]
      linear_combination -(bilin M i v) * hr1 - (bilin M j v) * hr2
    rw [sRefl_apply, hbi', sRefl_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [h2]
    ring
  have hteles : ((sRefl M i * sRefl M j) ^ m) v t - v t =
      ∑ k ∈ Finset.range m,
        (((sRefl M i * sRefl M j) ^ (k + 1)) v t - ((sRefl M i * sRefl M j) ^ k) v t) := by
    rw [Finset.sum_range_sub (fun k => ((sRefl M i * sRefl M j) ^ k) v t)]
    simp
  have hsum_cheb : ∀ a : ℤ, ∑ k ∈ Finset.range m, chebS θ (2 * (k : ℤ) + a) = 0 := by
    intro a
    have hterm : ∀ k : ℕ, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) =
        Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
        Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
      intro k
      have hL : (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) = ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ - θ := by
        push_cast; ring
      have hR : (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
          ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ + θ := by
        push_cast; ring
      rw [hL, hR, Real.cos_sub, Real.cos_add]
      ring
    have hmul : 2 * Real.sin θ * (∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range m, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)
        _ = ∑ k ∈ Finset.range m, (Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
              Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ)) :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = Real.cos (((a - 1 : ℤ) : ℝ) * θ) -
            Real.cos (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
            rw [Finset.sum_range_sub' (fun k => Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ))]
            simp
        _ = 0 := by
            have h2m : (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
                (((a - 1 : ℤ) : ℝ) * θ) + 2 * Real.pi := by
              have hm0 : (m : ℝ) ≠ 0 := by positivity
              simp only [θ]; push_cast; field_simp [hm0]; ring
            rw [h2m, Real.cos_add_two_pi, sub_self]
    have h2s : 2 * Real.sin θ ≠ 0 := mul_ne_zero two_ne_zero hsin
    have hsum0 : ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left h2s
    simp only [chebS, ← Finset.sum_div, hsum0, zero_div]
  have hdiff : ((sRefl M i * sRefl M j) ^ m) v t - v t = 0 := by
    rw [hteles]
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib]
    have hA : ∑ k ∈ Finset.range m,
        -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
          (if t = i then (1 : ℝ) else 0) = 0 := by
      have : ∀ k, -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 2) * bilin M j v) * (if t = i then (1 : ℝ) else 0) =
          (-2 * bilin M i v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) +
          (-2 * bilin M j v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 2) := fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 1, hsum_cheb 2]
      ring
    have hB : ∑ k ∈ Finset.range m,
        2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
          (if t = j then (1 : ℝ) else 0) = 0 := by
      have : ∀ k : ℕ, 2 * (chebS θ (2 * (k : ℤ)) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 1) * bilin M j v) * (if t = j then (1 : ℝ) else 0) =
          (2 * bilin M i v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 0) +
          (2 * bilin M j v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) := fun k => by
        simp only [add_zero]; split_ifs <;> ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 0, hsum_cheb 1]
      ring
    rw [hA, hB, sub_zero]
  linarith

private def titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : W →* Module.End ℝ (B → ℝ) :=
  cs.lift ⟨sRefl M, fun i j => sRefl_mul_pow_eq_one M i j⟩

private lemma titsRep_simple {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    titsRep cs (cs.simple i) = sRefl M i :=
  cs.lift_apply_simple _ i

omit [Fintype B] [DecidableEq B] in
private def IsPosVec (v : B → ℝ) : Prop :=
  (∀ k : B, 0 ≤ v k) ∧ v ≠ 0

omit [Fintype B] in
private lemma isPosVec_single (i : B) : IsPosVec (Pi.single i (1 : ℝ)) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h : k = i <;> simp [h]
  · intro h0
    have := congrFun h0 i
    simp at this

omit [Fintype B] [DecidableEq B] in
private lemma isPosVec_add_smul {u v : B → ℝ} (hu : IsPosVec u) (hv : IsPosVec v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) :
    IsPosVec (a • u + b • v) := by
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hu.1 k)) (mul_nonneg hb (hv.1 k)), ?_⟩
  intro h0
  rcases hab with ha' | hb'
  · apply hu.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg (le_of_lt ha') (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.1 k)
    have h3 : a * u k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt ha')
  · apply hv.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg (le_of_lt hb') (hv.1 k)
    have h3 : b * v k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hb')

private lemma titsRep_alternatingWord_pos {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) {k : ℕ}
    (hk : M i j = 0 ∨ k < M i j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b) ∧
      titsRep cs (cs.wordProd (alternatingWord i j k)) (Pi.single i 1) =
        a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) := by
  classical
  by_cases hm : M i j = 0
  · have hcij : cEntry M i j = -1 := by simp [cEntry, hij, hm]
    have hcji : cEntry M j i = -1 := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then ((r + 1 : ℕ) : ℝ) • Pi.single i 1 + (r : ℝ) • Pi.single j 1
           else (r : ℝ) • Pi.single i 1 + ((r + 1 : ℕ) : ℝ) • Pi.single j 1) by
      rw [hrec k]
      by_cases he : Even k
      · refine ⟨(k + 1 : ℕ), k, by positivity, by positivity, Or.inl (by positivity), ?_⟩
        simp [he]
      · refine ⟨k, (k + 1 : ℕ), by positivity, by positivity, Or.inr (by positivity), ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]
        · simp [htj, Ne.symm hij]; ring
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; ring
        · simp [htj, Ne.symm hij]
        · simp [hti, htj]
  · have hkm : k < M i j := hk.resolve_left hm
    have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
    set m := M i j
    set θ := Real.pi / (m : ℝ)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
    have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
    have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
    have hcij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
    have hcji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then chebS θ (r + 1 : ℤ) • Pi.single i 1 + chebS θ (r : ℤ) • Pi.single j 1
           else chebS θ (r : ℤ) • Pi.single i 1 + chebS θ (r + 1 : ℤ) • Pi.single j 1) by
      rw [hrec k]
      have hnonneg : ∀ r : ℕ, r ≤ m → 0 ≤ chebS θ (r : ℤ) := by
        intro r hr
        unfold chebS
        apply div_nonneg
        · apply Real.sin_nonneg_of_nonneg_of_le_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hle : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
            nlinarith [Real.pi_pos]
        · exact Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ_pos) (le_of_lt hθ_lt)
      have hpos : ∀ r : ℕ, 0 < r → r < m → 0 < chebS θ (r : ℤ) := by
        intro r hr0 hrm
        unfold chebS
        apply div_pos
        · apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hlt : (r : ℝ) / (m : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hrm)
            nlinarith [Real.pi_pos]
        · exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have h_or : 0 < chebS θ (k : ℤ) ∨ 0 < chebS θ ((k + 1 : ℕ) : ℤ) := by
        by_cases hk0 : k = 0
        · right; subst hk0; exact hpos 1 (by omega) (by omega)
        · left; exact hpos k (by omega) hkm
      have hk_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even k
      · refine ⟨chebS θ (k + 1 : ℤ), chebS θ (k : ℤ),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact h_or.symm, ?_⟩
        simp [he]
      · refine ⟨chebS θ (k : ℤ), chebS θ (k + 1 : ℤ),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          by rw [← hk_cast]; exact h_or, ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord, chebS_one θ hsin, chebS_zero]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      have hrec_step := chebS_rec θ hsin (r + 1 : ℤ)
      have he1 : ((r + 1 : ℤ) + 1) = (((r + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      have he2 : ((r + 1 : ℤ) - 1) = (r : ℤ) := by ring
      rw [he1, he2] at hrec_step
      have hrc : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij, hrc]
        · simp [htj, Ne.symm hij]; rw [← he1] at hrec_step; linarith
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; rw [← he1] at hrec_step; linarith
        · simp [htj, Ne.symm hij, hrc]
        · simp [hti, htj]

omit [Fintype B] [DecidableEq B] in
private lemma peel_dihedral {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (w : W)
    (hni : ¬ cs.IsRightDescent w i) :
    ∃ (u : W) (k : ℕ),
      w = u * cs.wordProd (alternatingWord i j k) ∧
      cs.length w = cs.length u + k ∧
      ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
      (M i j = 0 ∨ k < M i j) := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ (i j : B), i ≠ j → ∀ w : W, cs.length w = n →
      ¬ cs.IsRightDescent w i →
      ∃ (u : W) (k : ℕ),
        w = u * cs.wordProd (alternatingWord i j k) ∧
        cs.length w = cs.length u + k ∧
        ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
        (M i j = 0 ∨ k < M i j) from hgen (cs.length w) i j hij w rfl hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j hij w hlen hni
    by_cases hnj : ¬ cs.IsRightDescent w j
    · refine ⟨w, 0, by simp [alternatingWord], by simp, hni, hnj, ?_⟩
      by_cases hm : M i j = 0
      · exact Or.inl hm
      · exact Or.inr (Nat.pos_of_ne_zero hm)
    · push Not at hnj
      set w' := w * cs.simple j
      have hlen' : cs.length w' + 1 = cs.length w := cs.isRightDescent_iff.mp hnj
      have hnj' : ¬ cs.IsRightDescent w' j :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp hnj
      obtain ⟨u, k, hw', hlu', hnu_j, hnu_i, _⟩ :=
        ih (cs.length w') (by omega) j i (Ne.symm hij) w' rfl hnj'
      have hw : w = u * cs.wordProd (alternatingWord i j (k + 1)) := by
        have h1 : w = w' * cs.simple j := by simp [w', mul_assoc]
        rw [h1, hw', mul_assoc, ← wordProd_concat, alternatingWord_succ]
      have hlu : cs.length w = cs.length u + (k + 1) := by omega
      have hkm : M i j = 0 ∨ k + 1 < M i j := by
        by_cases hm : M i j = 0
        · exact Or.inl hm
        · right
          by_contra hge
          push Not at hge
          have hred : cs.IsReduced (alternatingWord i j (k + 1)) := by
            unfold CoxeterSystem.IsReduced
            have hle := cs.length_wordProd_le (alternatingWord i j (k + 1))
            have hlen_alt := length_alternatingWord i j (k + 1)
            have hge' : cs.length w ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (k + 1))) := by
              rw [hw]; exact cs.length_mul_le _ _
            omega
          by_cases hgt : M i j < k + 1
          · exact cs.not_isReduced_alternatingWord i j hm hgt hred
          · have heq : k + 1 = M i j := by omega
            have hbraid : cs.wordProd (alternatingWord i j (k + 1)) =
                cs.wordProd (alternatingWord j i (M i j)) := by
              rw [heq]; simpa [braidWord, M.symmetric i j] using cs.wordProd_braidWord_eq i j
            have hmpos : 0 < M i j := Nat.pos_of_ne_zero hm
            have hwi : w * cs.simple i = u * cs.wordProd (alternatingWord i j (M i j - 1)) := by
              rw [hw, hbraid, mul_assoc]
              congr 1
              have hsucc : M i j = (M i j - 1) + 1 := by omega
              conv_lhs => rw [hsucc, alternatingWord_succ, wordProd_concat]
              simp [mul_assoc]
            have hlt : cs.length (w * cs.simple i) < cs.length w := by
              rw [hwi]
              calc cs.length (u * cs.wordProd (alternatingWord i j (M i j - 1)))
                _ ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (M i j - 1))) :=
                    cs.length_mul_le _ _
                _ ≤ cs.length u + (alternatingWord i j (M i j - 1)).length :=
                    Nat.add_le_add_left (cs.length_wordProd_le _) _
                _ = cs.length u + (M i j - 1) := by rw [length_alternatingWord]
                _ < cs.length u + (k + 1) := by omega
                _ = cs.length w := hlu.symm
            exact hni hlt
      exact ⟨u, k + 1, hw, hlu, hnu_i, hnu_j, hkm⟩

private theorem titsRep_pos_of_not_isRightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) (hni : ¬ cs.IsRightDescent w i) :
    IsPosVec (titsRep cs w (Pi.single i 1)) := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ w : W, cs.length w = n → ∀ i : B,
      ¬ cs.IsRightDescent w i → IsPosVec (titsRep cs w (Pi.single i 1)) from
    hgen (cs.length w) w rfl i hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen i hni
    by_cases hw1 : w = 1
    · subst hw1; simpa using isPosVec_single i
    · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := fun h => hni (h ▸ hj)
      obtain ⟨u, k, hw, hlu, hnu_i, hnu_j, hkm⟩ := peel_dihedral cs hij w hni
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        simp [alternatingWord] at hw
        exact hnu_j (hw ▸ hj)
      have hlu_lt : cs.length u < n := by omega
      have hpi : IsPosVec (titsRep cs u (Pi.single i 1)) := ih (cs.length u) hlu_lt u rfl i hnu_i
      have hpj : IsPosVec (titsRep cs u (Pi.single j 1)) := ih (cs.length u) hlu_lt u rfl j hnu_j
      obtain ⟨a, b, ha, hb, hab, halt⟩ := titsRep_alternatingWord_pos cs hij hkm
      rw [hw, map_mul, Module.End.mul_apply, halt, map_add, map_smul, map_smul]
      exact isPosVec_add_smul hpi hpj ha hb hab

omit [Fintype B] [DecidableEq B] in
private def IsNegVec (v : B → ℝ) : Prop :=
  IsPosVec (-v)

private lemma eq_smul_single_of_pos_of_sRefl_neg (M : CoxeterMatrix B) {a : B} {v : B → ℝ}
    (hp : IsPosVec v) (hn : IsNegVec (sRefl M a v)) :
    ∃ c : ℝ, 0 < c ∧ v = c • Pi.single a (1 : ℝ) := by
  have hzero : ∀ k : B, k ≠ a → v k = 0 := by
    intro k hka
    have h1 : 0 ≤ v k := hp.1 k
    have h2 : 0 ≤ -(sRefl M a v k) := hn.1 k
    simp only [sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      if_neg hka, mul_zero, sub_zero] at h2
    linarith
  have hva_pos : 0 < v a := by
    by_contra hle
    push Not at hle
    have hva0 : v a = 0 := le_antisymm hle (hp.1 a)
    apply hp.2; ext k
    by_cases hka : k = a
    · exact hka ▸ hva0
    · exact hzero k hka
  refine ⟨v a, hva_pos, ?_⟩
  ext k
  by_cases hka : k = a
  · subst hka; simp
  · simp [hka, hzero k hka]

private lemma sRefl_single_self (M : CoxeterMatrix B) (b : B) :
    sRefl M b (Pi.single b (1 : ℝ)) = -(Pi.single b (1 : ℝ)) := by
  rw [sRefl_apply, bilin_single, cEntry_self]
  ext k; simp [Pi.single_apply]; split_ifs <;> ring

private lemma titsRep_root_pos_or_neg {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (u : W) (b : B) :
    IsPosVec (titsRep cs u (Pi.single b 1)) ∨ IsNegVec (titsRep cs u (Pi.single b 1)) := by
  classical
  by_cases h : cs.IsRightDescent u b
  · right
    set u' := u * cs.simple b
    have hni' : ¬ cs.IsRightDescent u' b :=
      (cs.isRightDescent_iff_not_isRightDescent_mul).mp h
    have hpos := titsRep_pos_of_not_isRightDescent cs u' b hni'
    have heq : -(titsRep cs u (Pi.single b 1)) = titsRep cs u' (Pi.single b 1) := by
      have hu : u' = u * cs.simple b := rfl
      rw [hu, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
    unfold IsNegVec
    rw [heq]
    exact hpos
  · left; exact titsRep_pos_of_not_isRightDescent cs u b h

private def bilinForm (M : CoxeterMatrix B) (v y : B → ℝ) : ℝ :=
  ∑ i : B, v i * bilin M i y

private lemma bilinForm_sRefl (M : CoxeterMatrix B) (k : B) (v y : B → ℝ) :
    bilinForm M (sRefl M k v) (sRefl M k y) = bilinForm M v y := by
  unfold bilinForm
  have h1 : ∀ i : B, sRefl M k v i * bilin M i (sRefl M k y) =
      v i * bilin M i y - 2 * cEntry M i k * v i * bilin M k y -
      (if i = k then 2 * bilin M k v * bilin M k y -
        4 * cEntry M k k * bilin M k v * bilin M k y else 0) := by
    intro i
    rw [sRefl_apply, bilin_sRefl]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl, if_pos rfl, cEntry_self]; ring
    · rw [if_neg hik, if_neg hik]; ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    cEntry_self]
  have hsum : ∑ i : B, 2 * cEntry M i k * v i * bilin M k y = 2 * bilin M k v * bilin M k y := by
    calc ∑ i : B, 2 * cEntry M i k * v i * bilin M k y
      _ = (∑ i : B, cEntry M k i * v i) * (2 * bilin M k y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [cEntry_symm]; ring
      _ = 2 * bilin M k v * bilin M k y := by unfold bilin; ring
  rw [hsum]; ring

private theorem bilinForm_titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x : W) (v y : B → ℝ) :
    bilinForm M (titsRep cs x v) (titsRep cs x y) = bilinForm M v y := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective x
  induction ω generalizing v y with
  | nil => simp
  | cons k ω ih =>
    rw [wordProd_cons, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple]
    rw [bilinForm_sRefl, ih]

private lemma bilinForm_single_self (M : CoxeterMatrix B) (i : B) :
    bilinForm M (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := by
  unfold bilinForm
  simp [Pi.single_apply, bilin_single, cEntry_self]

private lemma bilinForm_root {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) :
    bilinForm M (titsRep cs w (Pi.single i 1)) (titsRep cs w (Pi.single i 1)) = 1 := by
  rw [bilinForm_titsRep, bilinForm_single_self]

private lemma bilinForm_zero_left (M : CoxeterMatrix B) (y : B → ℝ) :
    bilinForm M 0 y = 0 := by
  unfold bilinForm
  simp

private theorem exists_parabolic_word_of_support {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {w : W} {i : B} (J : Finset B)
    (hpos : IsPosVec (titsRep cs w (Pi.single i 1)))
    (hsupp : ∀ j ∉ J, titsRep cs w (Pi.single i 1) j = 0) :
    ∃ (l : List B) (k : B), (∀ j ∈ l, j ∈ J) ∧ k ∈ J ∧
      titsRep cs w (Pi.single i 1) = titsRep cs (cs.wordProd l) (Pi.single k 1) := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ (w : W) (i : B),
      IsPosVec (titsRep cs w (Pi.single i 1)) →
      (∀ j ∉ J, titsRep cs w (Pi.single i 1) j = 0) →
      (∃ v : W, cs.length v = n ∧ IsNegVec (titsRep cs v (titsRep cs w (Pi.single i 1)))) →
      ∃ (l : List B) (k : B), (∀ j ∈ l, j ∈ J) ∧ k ∈ J ∧
        titsRep cs w (Pi.single i 1) = titsRep cs (cs.wordProd l) (Pi.single k 1) by
    refine hgen (cs.length (cs.simple i * w⁻¹)) w i hpos hsupp
      ⟨cs.simple i * w⁻¹, rfl, ?_⟩
    have heq : titsRep cs (cs.simple i * w⁻¹) (titsRep cs w (Pi.single i 1)) =
        -(Pi.single i (1 : ℝ)) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one,
        titsRep_simple, sRefl_single_self]
    rw [heq]
    unfold IsNegVec
    simpa using isPosVec_single i
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w i hpos hsupp ⟨v, hvlen, hvneg⟩
    set q := titsRep cs w (Pi.single i 1)
    have hv1 : v ≠ 1 := by
      intro h1
      subst h1
      simp only [map_one, Module.End.one_apply] at hvneg
      apply hpos.2
      ext r
      have h1 : 0 ≤ q r := hpos.1 r
      have h2 : 0 ≤ -(q r) := hvneg.1 r
      change q r = 0
      linarith
    obtain ⟨t, ht⟩ := cs.exists_rightDescent_of_ne_one hv1
    set z := v * cs.simple t
    have hzl : cs.length z + 1 = cs.length v := cs.isRightDescent_iff.mp ht
    have hzt : ¬ cs.IsRightDescent z t :=
      (cs.isRightDescent_iff_not_isRightDescent_mul).mp ht
    have hvz : v = z * cs.simple t := by simp [z, mul_assoc]
    have hzv : titsRep cs z (sRefl M t q) = titsRep cs v q := by
      rw [← titsRep_simple cs t, ← Module.End.mul_apply, ← map_mul, ← hvz]
    by_cases htJ : t ∈ J
    · have hq'eq : sRefl M t q = titsRep cs (cs.simple t * w) (Pi.single i 1) := by
        rw [map_mul, Module.End.mul_apply, titsRep_simple]
      rcases titsRep_root_pos_or_neg cs (cs.simple t * w) i with hq'_pos | hq'_neg
      · have hq'_supp : ∀ j ∉ J, titsRep cs (cs.simple t * w) (Pi.single i 1) j = 0 := by
          intro j hjJ
          have hjt : j ≠ t := fun h => hjJ (h ▸ htJ)
          rw [← hq'eq, sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_of_ne hjt, mul_zero, sub_zero]
          exact hsupp j hjJ
        have hvneg' : IsNegVec (titsRep cs z (titsRep cs (cs.simple t * w) (Pi.single i 1))) := by
          rwa [← hq'eq, hzv]
        obtain ⟨l', k, hl'J, hkJ, hrep'⟩ :=
          ih (cs.length z) (by omega) (cs.simple t * w) i hq'_pos hq'_supp ⟨z, rfl, hvneg'⟩
        refine ⟨t :: l', k, ?_, hkJ, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact htJ
          · exact hl'J j hj'
        · calc q = sRefl M t (sRefl M t q) := by
                rw [← Module.End.mul_apply, sRefl_mul_self, Module.End.one_apply]
            _ = titsRep cs (cs.simple t) (titsRep cs (cs.wordProd l') (Pi.single k 1)) := by
                rw [titsRep_simple, hq'eq, hrep']
            _ = titsRep cs (cs.wordProd (t :: l')) (Pi.single k 1) := by
                rw [wordProd_cons, map_mul, Module.End.mul_apply]
      · rw [← hq'eq] at hq'_neg
        obtain ⟨c, hcpos, hqc⟩ := eq_smul_single_of_pos_of_sRefl_neg M hpos hq'_neg
        have hnorm : bilinForm M q q = 1 := bilinForm_root cs w i
        have hc2 : c * c = 1 := by
          rw [hqc] at hnorm
          unfold bilinForm at hnorm
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bilin_smul,
            bilin_single, cEntry_self] at hnorm
          linarith
        have hc1 : c = 1 := by nlinarith
        refine ⟨[], t, by simp, htJ, ?_⟩
        rw [hqc, hc1, one_smul, wordProd_nil, map_one, Module.End.one_apply]
    · have hbilin_le : bilin M t q ≤ 0 := by
        unfold bilin
        refine Finset.sum_nonpos fun j _ => ?_
        by_cases hjt : j = t
        · subst hjt
          rw [hsupp j htJ, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (cEntry_nonpos_of_ne M (Ne.symm hjt)) (hpos.1 j)
      have hc : 0 ≤ -2 * bilin M t q := by linarith
      have hzq_neg : IsNegVec (titsRep cs z q) := by
        have hdecomp : -(titsRep cs z q) =
            (1 : ℝ) • (-(titsRep cs v q)) +
            (-2 * bilin M t q) • titsRep cs z (Pi.single t 1) := by
          have hs : sRefl M t q = q + (-2 * bilin M t q) • Pi.single t 1 := by
            rw [sRefl_apply]
            ext r
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          have h1 : titsRep cs v q =
              titsRep cs z q + (-2 * bilin M t q) • titsRep cs z (Pi.single t 1) := by
            rw [← hzv, hs, map_add, map_smul]
          ext r
          have h1r := congrFun h1 r
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1r
          simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        unfold IsNegVec
        rw [hdecomp]
        exact isPosVec_add_smul hvneg (titsRep_pos_of_not_isRightDescent cs z t hzt)
          zero_le_one hc (Or.inl zero_lt_one)
      exact ih (cs.length z) (by omega) w i hpos hsupp ⟨z, rfl, hzq_neg⟩

end TitsRep

section FiniteCarrier

private def restrictMatrix {I : Type*} (M : CoxeterMatrix I) (K : Finset I) : CoxeterMatrix ↥K where
  M := Matrix.of fun a b => M a.1 b.1
  isSymm := by
    ext a b
    exact M.symmetric b.1 a.1
  diagonal := fun a => M.diagonal a.1
  off_diagonal := fun a b hab => M.off_diagonal a.1 b.1 (Subtype.coe_ne_coe.mpr hab)

private lemma restrictMatrix_apply {I : Type*} (M : CoxeterMatrix I) (K : Finset I) (a b : ↥K) :
    restrictMatrix M K a b = M a.1 b.1 := rfl

private lemma cartan_eq_two_mul_cEntry {I : Type*} [DecidableEq I]
    (M : CoxeterMatrix I) (i j : I) :
    cartan M i j = 2 * cEntry M i j := by
  unfold cartan cEntry
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, M.diagonal i]
    simp [Real.cos_pi]
  · rw [if_neg hij]
    by_cases h0 : M i j = 0
    · rw [if_pos h0, if_pos h0]; ring
    · rw [if_neg h0, if_neg h0]; ring

private lemma cEntry_restrictMatrix {I : Type*} [DecidableEq I]
    (M : CoxeterMatrix I) (K : Finset I) (a b : ↥K) :
    cEntry (restrictMatrix M K) a b = cEntry M a.1 b.1 := by
  by_cases hab : a = b
  · subst hab; simp [cEntry]
  · have hval : a.1 ≠ b.1 := Subtype.coe_ne_coe.mpr hab
    by_cases h0 : M a.1 b.1 = 0 <;>
      simp [cEntry, hab, hval, restrictMatrix_apply, h0]

private def emb {I : Type*} (K : Finset I) (v : ↥K → ℝ) : RootSpace I := by
  classical
  exact Finsupp.mapDomain Subtype.val (Finsupp.equivFunOnFinite.symm v)

private lemma emb_apply_mem {I : Type*} (K : Finset I) (v : ↥K → ℝ) {a : I} (ha : a ∈ K) :
    emb K v a = v ⟨a, ha⟩ := by
  classical
  unfold emb
  change (Finsupp.mapDomain Subtype.val (Finsupp.equivFunOnFinite.symm v))
    (Subtype.val (⟨a, ha⟩ : ↥K)) = v ⟨a, ha⟩
  rw [Finsupp.mapDomain_apply Subtype.val_injective]
  rfl

private lemma emb_apply_notMem {I : Type*} (K : Finset I) (v : ↥K → ℝ) {a : I} (ha : a ∉ K) :
    emb K v a = 0 := by
  classical
  unfold emb
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨b, rfl⟩
  exact ha b.2

private lemma emb_single {I : Type*} [DecidableEq I] (K : Finset I) (s : ↥K) :
    emb K (Pi.single s (1 : ℝ)) = simpleRoot s.1 := by
  classical
  ext a
  unfold simpleRoot
  by_cases ha : a ∈ K
  · rw [emb_apply_mem K _ ha, Pi.single_apply, Finsupp.single_apply]
    by_cases h : (⟨a, ha⟩ : ↥K) = s
    · have h1 : s.1 = a := by simpa using (congrArg Subtype.val h).symm
      rw [if_pos h, if_pos h1]
    · have h1 : s.1 ≠ a := fun h' => h (Subtype.ext h'.symm)
      rw [if_neg h, if_neg h1]
  · rw [emb_apply_notMem K _ ha, Finsupp.single_apply]
    have h1 : s.1 ≠ a := fun h' => ha (h' ▸ s.2)
    rw [if_neg h1]

private lemma emb_sum {I : Type*} (K : Finset I) (v : ↥K → ℝ) (f : I → ℝ → ℝ)
    (hf : ∀ i, f i 0 = 0) :
    (emb K v).sum f = ∑ s : ↥K, f s.1 (v s) := by
  have hsub : (emb K v).support ⊆ K := by
    intro a ha
    by_contra haK
    exact Finsupp.mem_support_iff.mp ha (emb_apply_notMem K v haK)
  rw [Finsupp.sum_of_support_subset (emb K v) hsub f (fun i _ => hf i)]
  rw [← Finset.sum_coe_sort K (fun a => f a (emb K v a))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [emb_apply_mem K v s.2]

private lemma emb_sRefl {I : Type*} [DecidableEq I]
    (M : CoxeterMatrix I) (K : Finset I) (s : ↥K) (v : ↥K → ℝ) :
    emb K (sRefl (restrictMatrix M K) s v) = reflect M (emb K v) s.1 := by
  classical
  have hcoeff : ((emb K v).sum fun j z => z * cartan M j s.1) =
      2 * bilin (restrictMatrix M K) s v := by
    rw [emb_sum K v (fun j z => z * cartan M j s.1) (fun j => zero_mul _)]
    unfold bilin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cartan_eq_two_mul_cEntry, ← cEntry_restrictMatrix M K j s, cEntry_symm]
    ring
  ext a
  unfold reflect simpleRoot
  rw [hcoeff]
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
  by_cases ha : a ∈ K
  · rw [emb_apply_mem K _ ha, emb_apply_mem K _ ha, sRefl_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases h : (⟨a, ha⟩ : ↥K) = s
    · have h1 : s.1 = a := by simpa using (congrArg Subtype.val h).symm
      rw [if_pos h, if_pos h1]
    · have h1 : s.1 ≠ a := fun h' => h (Subtype.ext h'.symm)
      rw [if_neg h, if_neg h1]
  · rw [emb_apply_notMem K _ ha, emb_apply_notMem K _ ha]
    have h1 : s.1 ≠ a := fun h' => ha (h' ▸ s.2)
    rw [if_neg h1]; ring

private lemma foldl_reflect_emb {I : Type*} [DecidableEq I]
    (M : CoxeterMatrix I) (K : Finset I) (L : List ↥K) (v : ↥K → ℝ) :
    (L.map Subtype.val).foldl (reflect M) (emb K v) =
      emb K (titsRep (restrictMatrix M K).toCoxeterSystem
        ((restrictMatrix M K).toCoxeterSystem.wordProd L.reverse) v) := by
  let cs := (restrictMatrix M K).toCoxeterSystem
  induction L generalizing v with
  | nil =>
    simp
  | cons s L ih =>
    simp only [List.map_cons, List.foldl_cons, List.reverse_cons]
    rw [← emb_sRefl M K s v, ih (sRefl (restrictMatrix M K) s v)]
    congr 1
    change titsRep cs (cs.wordProd L.reverse) (sRefl (restrictMatrix M K) s v) =
      titsRep cs (cs.wordProd (L.reverse ++ [s])) v
    rw [wordProd_append, wordProd_singleton, map_mul, Module.End.mul_apply, titsRep_simple]

private lemma lift_list_mem {I : Type*} (K : Finset I) (w : List I) (hw : ∀ j ∈ w, j ∈ K) :
    ∃ L : List ↥K, L.map Subtype.val = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons a w ih =>
    obtain ⟨L, hL⟩ := ih fun j hj => hw j (List.mem_cons_of_mem a hj)
    exact ⟨⟨a, hw a (List.mem_cons_self ..)⟩ :: L, by simp [hL]⟩

end FiniteCarrier

private theorem parabolic_support_h2 : OMA.R_arxiv_2502_05875_R1_H2_R2.H2 := by
  intro I M J x hx hsupp
  classical
  rcases hx with ⟨hx_nn, i0, w0, hw0⟩
  let K : Finset I := J ∪ {i0} ∪ w0.toFinset
  have hi0K : i0 ∈ K := by simp [K]
  have hw0K : ∀ j ∈ w0, j ∈ K := by
    intro j hj
    simp [K, hj]
  let s0 : ↥K := ⟨i0, hi0K⟩
  obtain ⟨L0, hL0⟩ := lift_list_mem K w0 hw0K
  let MK := restrictMatrix M K
  let cs := MK.toCoxeterSystem
  let q : ↥K → ℝ := titsRep cs (cs.wordProd L0.reverse) (Pi.single s0 1)
  have hemb_q : emb K q = x := by
    calc emb K q
      _ = (L0.map Subtype.val).foldl (reflect M) (emb K (Pi.single s0 1)) := by
            rw [foldl_reflect_emb M K L0 (Pi.single s0 1)]
      _ = w0.foldl (reflect M) (simpleRoot i0) := by
            rw [hL0, emb_single K s0]
      _ = x := hw0
  have hq_val : ∀ s : ↥K, q s = x s.1 := by
    intro s
    rw [← emb_apply_mem K q s.2, hemb_q]
  have hq_ne : q ≠ 0 := by
    intro h0
    have h1 : bilinForm MK q q = 1 := bilinForm_root cs (cs.wordProd L0.reverse) s0
    rw [h0, bilinForm_zero_left] at h1
    norm_num at h1
  have hq_pos : IsPosVec q := ⟨fun s => by rw [hq_val s]; exact hx_nn s.1, hq_ne⟩
  let J' : Finset ↥K := Finset.univ.filter fun s : ↥K => s.1 ∈ J
  have hq_supp : ∀ s ∉ J', q s = 0 := by
    intro s hs
    have hsJ : s.1 ∉ J := by simpa [J'] using hs
    rw [hq_val s]
    exact hsupp s.1 hsJ
  obtain ⟨l, k, hlJ', hkJ', hq_eq⟩ := exists_parabolic_word_of_support cs J' hq_pos hq_supp
  refine ⟨k.1, l.reverse.map Subtype.val, (Finset.mem_filter.mp hkJ').2, ?_, ?_⟩
  · intro j hj
    rcases List.mem_map.mp hj with ⟨s, hs, rfl⟩
    exact (Finset.mem_filter.mp (hlJ' s (List.mem_reverse.mp hs))).2
  · rw [← emb_single K k, foldl_reflect_emb M K l.reverse (Pi.single k 1),
      List.reverse_reverse, ← hq_eq, hemb_q]

/-! ### Part 3. Simple wall involutions -/

section Walls

open scoped Classical

variable {I : Type} {M : CoxeterMatrix I} {i : I} {v u : RootSpace I}
  {a b : ℝ} {X : Set (RootSpace I)} {x y : Biclosed M}

private def Away {I : Type} (M : CoxeterMatrix I) : Prop :=
  ∀ (i : I) (v : RootSpace I), v ∈ positiveRoots M → v ≠ simpleRoot i →
    reflect M v i ∈ positiveRoots M

private lemma flip_simple (M : CoxeterMatrix I) (i : I) :
    reflect M (simpleRoot i) i = -simpleRoot i := by
  rw [reflect, simpleRoot_eq_single, Finsupp.sum_single_index (zero_mul _),
    cartan_diag, one_mul]
  module

private lemma neg_simple_out (M : CoxeterMatrix I) (i : I) :
    -simpleRoot i ∉ positiveRoots M := by
  intro h
  have g := h.1 i
  rw [Finsupp.neg_apply, simpleRoot_eq_single, Finsupp.single_eq_same] at g
  norm_num at g

private lemma never_simple (hv : v ∈ positiveRoots M) (i : I) :
    reflect M v i ≠ simpleRoot i := by
  intro eq
  have t := congrArg (fun u => reflect M u i) eq
  change reflect M (reflect M v i) i = reflect M (simpleRoot i) i at t
  rw [reflect_involutive, flip_simple] at t
  exact neg_simple_out M i (t ▸ hv)

private lemma reflect_pair (M : CoxeterMatrix I) (i : I)
    (u v : RootSpace I) (a b : ℝ) :
    reflect M (a • u + b • v) i = a • reflect M u i + b • reflect M v i := by
  have sm (v : RootSpace I) (a : ℝ) :
      (a • v).sum (fun j z => z * cartan M j i) =
        a • v.sum (fun j z => z * cartan M j i) := by
    rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.smul_sum]
    simp only [smul_eq_mul, mul_assoc]
  unfold reflect
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _), sm, sm]
  simp only [smul_eq_mul]
  module

private lemma neg_ray_out {a : ℝ} (ha : 0 ≤ a) (M : CoxeterMatrix I) (i : I) :
    a • (-simpleRoot i) ∉ positiveRoots M := by
  intro h
  have g := h.1 i
  rw [Finsupp.smul_apply, Finsupp.neg_apply, simpleRoot_eq_single,
    Finsupp.single_eq_same, smul_eq_mul] at g
  have z : a = 0 := by linarith
  exact ne_zero_of_mem_positiveRoots h (by rw [z, zero_smul])

private def toggle (M : CoxeterMatrix I) (i : I) (X : Set (RootSpace I)) : Set (RootSpace I) :=
  {v | v ∈ positiveRoots M ∧ (v = simpleRoot i → simpleRoot i ∉ X) ∧
    (v ≠ simpleRoot i → reflect M v i ∈ X)}

private lemma toggle_on (M : CoxeterMatrix I) (i : I) (X : Set (RootSpace I)) :
    simpleRoot i ∈ toggle M i X ↔ simpleRoot i ∉ X :=
  ⟨fun h => h.2.1 rfl, fun h => ⟨simpleRoot_mem_positiveRoots M i,
    fun _ => h, fun g => (g rfl).elim⟩⟩

private lemma toggle_off (X : Set (RootSpace I)) (hv : v ∈ positiveRoots M)
    (ne : v ≠ simpleRoot i) : v ∈ toggle M i X ↔ reflect M v i ∈ X :=
  ⟨fun h => h.2.2 ne, fun h => ⟨hv, fun e => (ne e).elim, fun _ => h⟩⟩

private lemma toggle_compl (a : Away M) (i : I) (X : Set (RootSpace I)) :
    positiveRoots M \ toggle M i X = toggle M i (positiveRoots M \ X) := by
  ext v
  by_cases hv : v ∈ positiveRoots M
  · by_cases ne : v = simpleRoot i
    · subst v
      simp only [Set.mem_sdiff, toggle_on, hv, true_and]
    · simp only [Set.mem_sdiff, toggle_off _ hv ne, hv, a i v hv ne, true_and]
  · exact iff_of_false (fun h => hv h.1) (fun h => hv h.1)

private lemma toggle_mixed (p : Away M)
    (hc : ClosedInRoots (positiveRoots M) (positiveRoots M \ X))
    (hi : simpleRoot i ∉ X) (hv : v ∈ toggle M i X)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : a • simpleRoot i + b • v ∈ positiveRoots M) :
    a • simpleRoot i + b • v ∈ toggle M i X := by
  by_cases ne : a • simpleRoot i + b • v = simpleRoot i
  · rw [ne, toggle_on]
    exact hi
  rw [toggle_off _ hz ne]
  have hr := p i _ hz ne
  rw [reflect_pair, flip_simple] at hr ⊢
  have nb : b ≠ 0 := by
    intro e
    rw [e, zero_smul, add_zero] at hr
    exact neg_ray_out ha M i hr
  have nv : v ≠ simpleRoot i := by
    intro e
    rw [e, flip_simple, ← add_smul] at hr
    exact neg_ray_out (add_nonneg ha hb) M i hr
  by_contra no
  have e : b⁻¹ • (a • (-simpleRoot i) + b • reflect M v i) +
      (b⁻¹ * a) • simpleRoot i = reflect M v i := by
    rw [smul_add, inv_smul_smul₀ nb]
    module
  have z := hc _ _ ⟨hr, no⟩ ⟨simpleRoot_mem_positiveRoots M i, hi⟩ b⁻¹ (b⁻¹ * a)
    (inv_nonneg.mpr hb) (mul_nonneg (inv_nonneg.mpr hb) ha)
    (by rw [e]; exact p i v hv.1 nv)
  rw [e] at z
  exact z.2 (hv.2.2 nv)

private lemma toggle_closed (p : Away M)
    (sub : X ⊆ positiveRoots M) (h : ClosedInRoots (positiveRoots M) X)
    (hc : ClosedInRoots (positiveRoots M) (positiveRoots M \ X)) (i : I) :
    ClosedInRoots (positiveRoots M) (toggle M i X) := by
  intro u v hu hv a b ha hb hz
  by_cases eu : u = simpleRoot i
  · subst u
    exact toggle_mixed p hc (hu.2.1 rfl) hv ha hb hz
  by_cases ev : v = simpleRoot i
  · subst v
    rw [add_comm] at hz ⊢
    exact toggle_mixed p hc (hv.2.1 rfl) hu hb ha hz
  have ru := hu.2.2 eu
  have rv := hv.2.2 ev
  have ne : a • u + b • v ≠ simpleRoot i := by
    intro e
    have g := reflect_pair M i u v a b
    rw [e, flip_simple] at g
    apply neg_simple_out M i
    refine ⟨?_, ?_⟩
    · intro j
      rw [g, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
      exact add_nonneg (mul_nonneg ha ((sub ru).1 j)) (mul_nonneg hb ((sub rv).1 j))
    · exact ⟨i, [i], flip_simple M i⟩
  rw [toggle_off _ hz ne, reflect_pair]
  exact h _ _ ru rv a b ha hb (by rw [← reflect_pair]; exact p i _ hz ne)

private def turn (p : Away M) (i : I) (x : Biclosed M) : Biclosed M := by
  refine ⟨toggle M i x.val, fun _ h => h.1, toggle_closed p x.2.1 x.2.2.1 x.2.2.2 i, ?_⟩
  rw [toggle_compl p]
  apply toggle_closed p Set.sdiff_subset x.2.2.2
  rw [Set.sdiff_sdiff_cancel_left x.2.1]
  exact x.2.2.1

private lemma turn_turn (p : Away M) (i : I) (x : Biclosed M) :
    turn p i (turn p i x) = x := by
  apply Subtype.ext
  ext v
  change v ∈ toggle M i (toggle M i x.val) ↔ _
  by_cases hv : v ∈ positiveRoots M
  · by_cases ne : v = simpleRoot i
    · subst v
      rw [toggle_on, toggle_on, not_not]
    · rw [toggle_off _ hv ne, toggle_off _ (p i v hv ne) (never_simple hv i),
        reflect_involutive]
  · exact iff_of_false (fun h => hv h.1) (fun h => hv (x.2.1 h))

private lemma turn_mono (p : Away M) (side : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ y.val)
    (sub : x.val ⊆ y.val) : (turn p i x).val ⊆ (turn p i y).val :=
  fun _ h => ⟨h.1, fun e a => h.2.1 e (side.mpr a), fun e => sub (h.2.2 e)⟩

private lemma turn_cross (p : Away M) (hx : simpleRoot i ∉ x.val) (hy : simpleRoot i ∈ y.val)
    (sub : x.val ⊆ y.val) : x.val ⊆ (turn p i y).val := by
  intro v hv
  have ne : v ≠ simpleRoot i := fun e => hx (e ▸ hv)
  have hr := x.2.1 hv
  have hp := p i v hr ne
  apply (toggle_off _ hr ne).mpr
  let c := v.sum fun j z => z * cartan M j i
  rcases le_total c 0 with hc | hc
  · have eq : (1 : ℝ) • v + (-c) • simpleRoot i = reflect M v i := by
      rw [one_smul, neg_smul, ← sub_eq_add_neg]
      rfl
    rw [← eq]
    exact y.2.2.1 _ _ (sub hv) hy _ _ zero_le_one (neg_nonneg.mpr hc) (eq.symm ▸ hp)
  · apply sub
    by_contra no
    have eq : (1 : ℝ) • reflect M v i + c • simpleRoot i = v := by
      rw [one_smul, reflect, sub_add_cancel]
    have h := x.2.2.2 _ _ ⟨hp, no⟩ ⟨simpleRoot_mem_positiveRoots M i, hx⟩ _ _
      zero_le_one hc (by rw [eq]; exact hr)
    rw [eq] at h
    exact h.2 hv

private lemma turn_up (p : Away M) (i : I) (x : Biclosed M) :
    simpleRoot i ∈ x.val ↔ (turn p i (botBiclosed M)).val ⊆ x.val := by
  constructor
  · intro hx v hv
    by_cases ne : v = simpleRoot i
    · exact ne.symm ▸ hx
    · exact False.elim (hv.2.2 ne)
  · intro sub
    exact sub ((toggle_on M i _).mpr (show simpleRoot i ∉ (botBiclosed M).val by simp [botBiclosed]))

private lemma mem_turn (p : Away M) (i : I) (a : Biclosed M)
    (hu : u ∈ positiveRoots M) (ne : u ≠ simpleRoot i) :
    reflect M u i ∈ (turn p i a).val ↔ u ∈ a.val := by
  change _ ∈ toggle M i a.val ↔ _
  rw [toggle_off _ (p i u hu ne) (never_simple hu i), reflect_involutive]

private lemma shift_diff (p : Away M) (i : I) {u : Biclosed M}
    (hu : v ∈ u.val) (hx : v ∉ x.val) (ne : v ≠ simpleRoot i) :
    reflect M v i ∈ (turn p i u).val ∧ reflect M v i ∉ (turn p i x).val := by
  have hv := u.2.1 hu
  exact ⟨(mem_turn p i u hv ne).mpr hu, fun h => hx ((mem_turn p i x hv ne).mp h)⟩

private lemma interval (p : Away M) (i : I) {u : Biclosed M}
    (side : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ u.val)
    {t : Biclosed M} (xt : turn p i x ≤ t) (tu : t ≤ turn p i u) :
    x ≤ turn p i t ∧ turn p i t ≤ u := by
  have eq : simpleRoot i ∈ (turn p i x).val ↔ simpleRoot i ∈ (turn p i u).val :=
    (toggle_on M i _).trans ((not_congr side).trans (toggle_on M i _).symm)
  have ex : simpleRoot i ∈ (turn p i x).val ↔ simpleRoot i ∈ t.val :=
    ⟨fun h => xt h, fun h => eq.mpr (tu h)⟩
  have a : turn p i (turn p i x) ≤ turn p i t :=
    turn_mono p ex (show (turn p i x).val ⊆ t.val from xt)
  have b : turn p i t ≤ turn p i (turn p i u) :=
    turn_mono p (ex.symm.trans eq) (show t.val ⊆ (turn p i u).val from tu)
  rw [turn_turn] at a b
  exact ⟨a, b⟩

private lemma coe_simple (i : I) : ⇑(simpleRoot i) = Pi.single i (1 : ℝ) := by
  ext j
  simp only [simpleRoot_eq_single, Finsupp.single_apply, Pi.single_apply, eq_comm]

private lemma entry (M : CoxeterMatrix I) (i j : I) : cartan M j i = 2 * cEntry M i j := by
  rw [cEntry_symm]
  by_cases e : j = i
  · subst j
    rw [cartan_diag, cEntry_self, mul_one]
  simp only [cartan, cEntry, if_neg e]
  split <;> ring

private lemma coe_reflect [Fintype I] (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    ⇑(reflect M v i) = sRefl M i v := by
  have E : v.sum (fun j z => z * cartan M j i) = 2 * bilin M i v := by
    rw [Finsupp.sum_fintype v (fun j z => z * cartan M j i) (fun _ => zero_mul _), bilin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [entry]
    ring
  rw [reflect, Finsupp.coe_sub, Finsupp.coe_smul, coe_simple, E, sRefl_apply]

private lemma coe_word [Fintype I] (M : CoxeterMatrix I) (w : List I) (v : RootSpace I) :
    ⇑(w.foldl (reflect M) v) =
      titsRep M.toCoxeterSystem (M.toCoxeterSystem.wordProd w.reverse) v := by
  induction w generalizing v with
  | nil => simp
  | cons i w ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, CoxeterSystem.wordProd_append,
      CoxeterSystem.wordProd_singleton, map_mul, Module.End.mul_apply, titsRep_simple, coe_reflect]

private theorem finite_away [Fintype I] (M : CoxeterMatrix I) : Away M := by
  intro i v hv ne
  let cs := M.toCoxeterSystem
  obtain ⟨j, w, eq⟩ := hv.2
  have rep : titsRep cs (cs.wordProd w.reverse) (Pi.single j (1 : ℝ)) = (v : I → ℝ) := by
    rw [← eq, coe_word, coe_simple]
  have sign := titsRep_root_pos_or_neg cs (cs.simple i * cs.wordProd w.reverse) j
  rw [map_mul, Module.End.mul_apply, rep, titsRep_simple] at sign
  rcases sign with pos | neg
  · refine ⟨?_, ?_⟩
    · rw [coe_reflect]
      exact pos.1
    · exact ⟨j, w ++ [i], by rw [List.foldl_append, eq]; rfl⟩
  · have vp : IsPosVec (v : I → ℝ) :=
      ⟨hv.1, fun e => ne_zero_of_mem_positiveRoots hv (Finsupp.ext (fun k => congrFun e k))⟩
    have norm := bilinForm_root cs (cs.wordProd w.reverse) j
    rw [rep] at norm
    obtain ⟨c, hc, he⟩ := eq_smul_single_of_pos_of_sRefl_neg M vp neg
    rw [he] at norm
    simp [bilinForm, Pi.single_apply, bilin_smul, bilin_single, cEntry_self] at norm
    have one : c = 1 := by nlinarith
    rw [one, one_smul, ← coe_simple] at he
    exact (ne (Finsupp.ext (fun k => congrFun he k))).elim

end Walls

/-! ### Part 4. Height Descent and Simple Root in Every Nonempty Biclosed Set -/

section HeightDescent

open scoped Classical

variable {I : Type} [Fintype I] {M : CoxeterMatrix I} {v : RootSpace I}

private def ht (v : RootSpace I) : ℝ := ∑ i : I, v i

private lemma norm_one (hv : v ∈ positiveRoots M) :
    ∑ i : I, v i * bilin M i v = 1 := by
  obtain ⟨i, w, rfl⟩ := hv.2
  change bilinForm M _ _ = _
  rw [coe_word, coe_simple]
  exact bilinForm_root M.toCoxeterSystem _ _

private lemma ht_reflect (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    ht (reflect M v i) = ht v - 2 * bilin M i v := by
  unfold ht
  rw [coe_reflect, sRefl_apply]
  simp [Pi.single_apply, Finset.sum_sub_distrib]

private lemma ht_pos (hv : v ∈ positiveRoots M) : 0 < ht v := by
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr (ne_zero_of_mem_positiveRoots hv)
  exact Finset.sum_pos' (fun i _ => hv.1 i)
    ⟨j, Finset.mem_univ _, lt_of_le_of_ne (hv.1 j) (Ne.symm (Finsupp.mem_support_iff.mp hj))⟩

private lemma ht_simple (i : I) : ht (simpleRoot i) = 1 := by
  simp [ht, simpleRoot_eq_single, Finsupp.single_apply]

private lemma pairing_le (M : CoxeterMatrix I) (hv : ∀ i, 0 ≤ v i) (i : I) :
    bilin M i v ≤ v i := by
  have g : ∀ j ∈ Finset.univ, cEntry M i j * v j ≤ if j = i then v i else 0 := by
    intro j _
    by_cases h : j = i
    · simp [h, cEntry_self]
    · rw [if_neg h]
      exact mul_nonpos_of_nonpos_of_nonneg (cEntry_nonpos_of_ne M (Ne.symm h)) (hv _)
  simpa only [bilin, Finset.sum_ite_eq', Finset.mem_univ, if_true] using Finset.sum_le_sum g

private lemma ht_lower (hv : v ∈ positiveRoots M) : 1 ≤ ht v := by
  have g : 1 ≤ ht v * ht v := by
    calc 1 = ∑ i, v i * bilin M i v := (norm_one hv).symm
      _ ≤ ∑ i, v i * ht v := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hv.1 i)
        exact (pairing_le M hv.1 i).trans (Finset.single_le_sum (fun j _ => hv.1 j) hi)
      _ = ht v * ht v := by rw [← Finset.sum_mul]; rfl
  nlinarith [ht_pos hv]

private lemma large_pair (hv : v ∈ positiveRoots M) :
    ∃ i, 1 ≤ ht v * bilin M i v := by
  by_contra! h
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr (ne_zero_of_mem_positiveRoots hv)
  have kp := lt_of_le_of_ne (hv.1 k) (Ne.symm (Finsupp.mem_support_iff.mp hk))
  have g : ∑ i, (ht v * bilin M i v) * v i < ht v := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_of_le_one_left (hv.1 _) (h _).le
    · exact ⟨k, Finset.mem_univ _, mul_lt_of_lt_one_left kp (h _)⟩
  have eq : ∑ i, (ht v * bilin M i v) * v i = ht v := by
    conv_lhs => arg 2; ext i; rw [mul_assoc, mul_comm (bilin M i v)]
    rw [← Finset.mul_sum, norm_one hv, mul_one]
  exact g.ne eq

private def act (M : CoxeterMatrix I) (v : RootSpace I) (w : List I) : RootSpace I :=
  w.foldl (reflect M) v

omit [Fintype I] in
private lemma act_cons (M : CoxeterMatrix I) (v : RootSpace I) (i : I) (w : List I) :
    act M v (i :: w) = act M (reflect M v i) w := rfl

private lemma ht_drop (hv : v ∈ positiveRoots M) {i : I} (ne : v ≠ simpleRoot i)
    (b : 1 ≤ ht v * bilin M i v) :
    ht (reflect M v i) ^ 2 + 3 ≤ ht v ^ 2 := by
  have g := ht_lower (finite_away M _ v hv ne)
  have e := ht_reflect M v i
  have pos : 0 < bilin M i v := pos_of_mul_pos_right (by linarith : 0 < ht v * bilin M i v)
    (ht_pos hv).le
  by_cases sm : 2 * bilin M i v ≤ 1
  · rw [e]
    nlinarith [mul_self_le_mul_self (show 0 ≤ 2 * bilin M i v by positivity) sm]
  · have d : ht (reflect M v i) + 1 ≤ ht v := by linarith
    have := mul_self_le_mul_self (by linarith : 0 ≤ ht (reflect M v i) + 1) d
    nlinarith

private lemma ht_descent (hv : v ∈ positiveRoots M) :
    ∃ (i : I) (w : List I), act M v w = simpleRoot i ∧
      3 * (w.length : ℝ) + 1 ≤ ht v ^ 2 := by
  suffices ∀ n : ℕ, ∀ u ∈ positiveRoots M, ht u ^ 2 ≤ n →
      ∃ (i : I) (w : List I), act M u w = simpleRoot i ∧
        3 * (w.length : ℝ) + 1 ≤ ht u ^ 2 by
    obtain ⟨n, hn⟩ := exists_nat_ge (ht v ^ 2)
    exact this n v hv hn
  intro n
  induction n with
  | zero =>
    intro u hu le
    have := ht_lower hu
    norm_num at le
    nlinarith
  | succ n ih =>
    intro u hu le
    obtain ⟨i, b⟩ := large_pair hu
    by_cases ne : u = simpleRoot i
    · refine ⟨i, [], ne, ?_⟩
      simp [ne, ht_simple]
    have g := ht_drop hu ne b
    push_cast at le
    obtain ⟨j, w, e, f⟩ := ih _ (finite_away M i _ hu ne) (by linarith)
    refine ⟨j, i :: w, by rw [act_cons, e], ?_⟩
    rw [List.length_cons]
    push_cast
    linarith

private theorem ht_bounded_finite (M : CoxeterMatrix I) (H : ℝ) :
    {v ∈ positiveRoots M | ht v ≤ H}.Finite := by
  obtain ⟨n, hn⟩ := exists_nat_ge (H ^ 2)
  have ball (k : ℕ) : {v | ∃ (j : I) (w : List I), w.length ≤ k ∧ act M v w = simpleRoot j}.Finite := by
    induction k with
    | zero =>
      apply (Set.finite_range (simpleRoot : I → RootSpace I)).subset
      rintro u ⟨i, w, b, e⟩
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero b)] at e
      exact ⟨i, e.symm⟩
    | succ k ih =>
      apply ((Set.finite_range (simpleRoot : I → RootSpace I)).union
        (Set.finite_iUnion (fun i : I => ih.image (fun z => reflect M z i)))).subset
      rintro u ⟨i, (_ | ⟨j, w⟩), b, e⟩
      · exact .inl ⟨i, e.symm⟩
      · rw [List.length_cons] at b
        rw [act_cons] at e
        exact .inr (Set.mem_iUnion.mpr ⟨j, reflect M u j, ⟨i, w, Nat.le_of_succ_le_succ b, e⟩,
          reflect_involutive M u j⟩)
  apply (ball n).subset
  rintro u ⟨hu, le⟩
  obtain ⟨i, w, e, h⟩ := ht_descent hu
  have g := mul_self_le_mul_self (ht_pos hu).le le
  have a : (w.length : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) w.length]
  exact ⟨i, w, by exact_mod_cast a, e⟩

private theorem finite_rank_simple {x : Biclosed M} (h : x.val.Nonempty) :
    ∃ i : I, simpleRoot i ∈ x.val := by
  obtain ⟨v, hv⟩ := h
  let R := {w ∈ x.val | ht w ≤ ht v}
  have fin : R.Finite :=
    (ht_bounded_finite M (ht v)).subset (fun _ hz => ⟨x.2.1 hz.1, hz.2⟩)
  have non : fin.toFinset.Nonempty := ⟨v, fin.mem_toFinset.mpr ⟨hv, le_rfl⟩⟩
  obtain ⟨w, hw, mn⟩ := Finset.exists_min_image fin.toFinset ht non
  have hw' := fin.mem_toFinset.mp hw
  have pos := x.2.1 hw'.1
  obtain ⟨i, b⟩ := large_pair pos
  have p := pos_of_mul_pos_right (show 0 < ht w * bilin M i w by linarith) (ht_pos pos).le
  refine ⟨i, ?_⟩
  by_contra no
  have ne : w ≠ simpleRoot i := fun e => no (e ▸ hw'.1)
  have r := finite_away M i w pos ne
  have lt : ht (reflect M w i) < ht w := by rw [ht_reflect]; linarith
  have out : reflect M w i ∉ x.val := fun a =>
    lt.not_ge (mn _ (fin.mem_toFinset.mpr ⟨a, lt.le.trans hw'.2⟩))
  have E : w.sum (fun j z => z * cartan M j i) = 2 * bilin M i w := by
    rw [Finsupp.sum_fintype w (fun j z => z * cartan M j i) (fun _ => zero_mul _),
      bilin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [entry]
    ring
  have eq : (1 : ℝ) • reflect M w i + (2 * bilin M i w) • simpleRoot i = w := by
    rw [one_smul, reflect, E, sub_add_cancel]
  exact (x.2.2.2 _ _ ⟨r, out⟩ ⟨simpleRoot_mem_positiveRoots M i, no⟩ _ _
    zero_le_one (by positivity) (eq.symm ▸ pos)).2 (eq.symm ▸ hw'.1)

end HeightDescent

/-! ### Part 5. Face Cuts, Shared Walls, and `finite_grow` -/

section FiniteGrow

open scoped Classical

variable {I : Type} [Fintype I] {M : CoxeterMatrix I} {x u v : Biclosed M} {s : RootSpace I}
  {i : I} {J : Set I}

omit [Fintype I] in
private lemma first_support {u v : RootSpace I} {a b : ℝ} (hu : u ∈ positiveRoots M)
    (hv : v ∈ positiveRoots M) (ha : 0 < a) (hb : 0 ≤ b) :
    u.support ⊆ (a • u + b • v).support := by
  intro i hi
  have pos := mul_pos ha (lt_of_le_of_ne (hu.1 i) (Ne.symm (Finsupp.mem_support_iff.mp hi)))
  apply Finsupp.mem_support_iff.mpr
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact (add_pos_of_pos_of_nonneg pos (mul_nonneg hb (hv.1 i))).ne'

private def cut (J : Set I) (x : Biclosed M) : Biclosed M := by
  refine ⟨{v | v ∈ x.val ∧ ∀ i ∈ v.support, i ∈ J}, fun _ h => x.2.1 h.1, ?_, ?_⟩
  · intro u v hu hv a b ha hb hr
    refine ⟨x.2.2.1 u v hu.1 hv.1 a b ha hb hr, ?_⟩
    intro i hi
    by_contra no
    apply Finsupp.mem_support_iff.mp hi
    have e : u i = 0 := Finsupp.notMem_support_iff.mp (fun h => no (hu.2 i h))
    have f : v i = 0 := Finsupp.notMem_support_iff.mp (fun h => no (hv.2 i h))
    simp [Finsupp.add_apply, Finsupp.smul_apply, e, f]
  · rintro u v ⟨hu, nu⟩ ⟨hv, nv⟩ a b ha hb hr
    refine ⟨hr, ?_⟩
    rintro ⟨xr, s⟩
    have lu : u ∈ x.val → a = 0 := by
      intro hx
      by_contra na
      exact nu ⟨hx, fun i hi => s i
        (first_support hu hv (lt_of_le_of_ne ha (Ne.symm na)) hb hi)⟩
    have lv : v ∈ x.val → b = 0 := by
      intro hx
      by_contra nb
      exact nv ⟨hx, fun i hi => s i (by
        rw [add_comm]
        exact first_support hv hu (lt_of_le_of_ne hb (Ne.symm nb)) ha hi)⟩
    by_cases U : u ∈ x.val
    · by_cases V : v ∈ x.val
      · exact ne_zero_of_mem_positiveRoots hr (by rw [lu U, lv V, zero_smul, zero_smul, add_zero])
      · rw [lu U, zero_smul, zero_add] at hr xr
        exact (x.2.2.2 v v ⟨hv, V⟩ ⟨hv, V⟩ 0 b le_rfl hb
          (by rwa [zero_smul, zero_add])).2 (by rwa [zero_smul, zero_add])
    · by_cases V : v ∈ x.val
      · rw [lv V, zero_smul, add_zero] at hr xr
        exact (x.2.2.2 u u ⟨hu, U⟩ ⟨hu, U⟩ a 0 ha le_rfl
          (by rwa [zero_smul, add_zero])).2 (by rwa [zero_smul, add_zero])
      · exact (x.2.2.2 u v ⟨hu, U⟩ ⟨hv, V⟩ a b ha hb hr).2 xr

private def inside (J : Set I) (s : RootSpace I) : Prop := ∀ j ∈ s.support, j ∈ J

omit [Fintype I] in
private lemma simple_inside : inside J (simpleRoot i) ↔ i ∈ J := by
  simp [inside, simpleRoot_eq_single]

omit [Fintype I] in
private lemma refl_inside (j : I) (hj : j ∈ J) (h : inside J s) :
    inside J (reflect M s j) := by
  intro k hk
  by_cases e : k = j
  · exact e.symm ▸ hj
  exact h k (Finsupp.mem_support_iff.mpr ((untouched M s e).symm.trans_ne
    (Finsupp.mem_support_iff.mp hk)))

private lemma inside_simple (h : s ∈ x.val) (hs : inside J s) :
    ∃ i ∈ J, simpleRoot i ∈ x.val := by
  have n : (cut J x).val.Nonempty := ⟨s, h, hs⟩
  obtain ⟨i, hi⟩ := finite_rank_simple n
  exact ⟨i, simple_inside.mp hi.2, hi.1⟩

private lemma inside_full (all : ∀ i ∈ J, simpleRoot i ∈ x.val)
    (hs : inside J s) (h : s ∈ positiveRoots M) : s ∈ x.val := by
  by_contra no
  obtain ⟨k, hk, hf⟩ := inside_simple (x := opp x) (s := s) ⟨h, no⟩ hs
  exact hf.2 (all k hk)

private structure Shared (x u v : Biclosed M) (J : Set I) : Prop where
  xu : x ≤ u
  xv : x ≤ v
  eq : ∀ w, inside J w → (w ∈ u.val ↔ w ∈ v.val)
  gap : ∃ w ∈ u.val, w ∉ x.val ∧ inside J w

private lemma pair_shared (xu : x ≤ u) (xv : x ≤ v) (hx : simpleRoot i ∉ x.val)
    (hu : simpleRoot i ∈ u.val) (hv : simpleRoot i ∈ v.val)
    {j : I} (hj : simpleRoot j ∈ x.val) :
    Shared x u v {i, j} := by
  have all (w : Biclosed M) (xw : x ≤ w) (iw : simpleRoot i ∈ w.val) :
      ∀ k ∈ ({i, j} : Set I), simpleRoot k ∈ w.val := by
    rintro k (rfl | h)
    · exact iw
    · rw [Set.mem_singleton_iff.mp h]
      exact xw hj
  refine ⟨xu, xv, fun w t => ?_, simpleRoot i, hu, hx, simple_inside.mpr (by simp)⟩
  exact ⟨fun h => inside_full (all v xv hv) t (u.2.1 h),
    fun h => inside_full (all u xu hu) t (v.2.1 h)⟩

omit [Fintype I] in
private lemma Shared.move (h : Shared x u v J) (p : Away M) (hi : i ∈ J)
    (hx : simpleRoot i ∈ x.val) :
    Shared (turn p i x) (turn p i u) (turn p i v) J := by
  have hu := h.xu hx
  have hv := h.xv hx
  refine ⟨turn_mono p (iff_of_true hx hu) h.xu, turn_mono p (iff_of_true hx hv) h.xv, ?_, ?_⟩
  · intro w hw
    by_cases dif : w = simpleRoot i
    · subst w
      exact iff_of_false (fun a => (toggle_on M _ _).mp a hu)
        (fun a => (toggle_on M _ _).mp a hv)
    constructor
    · intro a
      exact (toggle_off _ a.1 dif).mpr ((h.eq _ (refl_inside i hi hw)).mp (a.2.2 dif))
    · intro b
      exact (toggle_off _ b.1 dif).mpr ((h.eq _ (refl_inside i hi hw)).mpr (b.2.2 dif))
  · obtain ⟨w, wu, wx, t⟩ := h.gap
    have ne : w ≠ simpleRoot i := fun e => wx (e.symm ▸ hx)
    obtain ⟨a, b⟩ := shift_diff p i wu wx ne
    exact ⟨_, a, b, refl_inside i hi t⟩

private def Progress (x u v : Biclosed M) : Prop :=
  ∃ z, x < z ∧ z ≤ u ∧ z ≤ v

omit [Fintype I] in
private lemma progress_back (p : Away M) (hu : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ u.val)
    (hv : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ v.val)
    (g : Progress (turn p i x) (turn p i u) (turn p i v)) :
    Progress x u v := by
  obtain ⟨z, xz, zu, zv⟩ := g
  obtain ⟨xz', zu'⟩ := interval p i hu xz.le zu
  refine ⟨turn p i z, lt_of_le_of_ne xz' ?_, zu', (interval p i hv xz.le zv).2⟩
  intro eq
  have t := congrArg (turn p i) eq
  rw [turn_turn] at t
  exact xz.ne t

omit [Fintype I] in
private lemma turn_size (p : Away M) (fin : x.val.Finite) (hi : simpleRoot i ∈ x.val) :
    (turn p i x).val.Finite ∧ (turn p i x).val.ncard < x.val.ncard := by
  let R := x.val \ {simpleRoot i}
  have sub : (turn p i x).val ⊆ (fun w => reflect M w i) '' R := by
    intro w hw
    have ne : w ≠ simpleRoot i := by
      intro e
      subst w
      exact ((toggle_on M _ _).mp hw) hi
    exact ⟨reflect M w i, ⟨hw.2.2 ne, never_simple hw.1 i⟩, reflect_involutive M w i⟩
  have sm : R ⊂ x.val :=
    ⟨Set.sdiff_subset, fun t => (t hi).2 (Set.mem_singleton _)⟩
  have f := fin.subset sm.1
  have b := f.image (fun w => reflect M w i)
  exact ⟨b.subset sub, lt_of_le_of_lt ((Set.ncard_le_ncard sub b).trans
    (Set.ncard_image_le (s := R) (f := fun w => reflect M w i) f)) (Set.ncard_lt_ncard sm fin)⟩

private lemma Shared.new_simple (h : Shared x u v J)
    (empty : ¬ ∃ j ∈ J, simpleRoot j ∈ x.val) :
    ∃ i : I, simpleRoot i ∉ x.val ∧ simpleRoot i ∈ u.val ∧ simpleRoot i ∈ v.val := by
  obtain ⟨w, wu, _, hw⟩ := h.gap
  obtain ⟨j, hj, ju⟩ := inside_simple wu hw
  exact ⟨j, fun a => empty ⟨j, hj, a⟩, ju, (h.eq _ (simple_inside.mpr hj)).mp ju⟩

private lemma empty_progress (none : ¬ x.val.Nonempty) (hu : simpleRoot i ∈ u.val)
    (hv : simpleRoot i ∈ v.val) : Progress x u v := by
  let a := turn (finite_away M) i (botBiclosed M)
  have ha : simpleRoot i ∈ a.val := (toggle_on M _ _).mpr (by simp [botBiclosed])
  have le : x ≤ a := fun _ h => (none ⟨_, h⟩).elim
  exact ⟨a, lt_of_le_not_ge le (fun ax => none ⟨_, ax ha⟩),
    (turn_up (finite_away M) i u).mp hu, (turn_up (finite_away M) i v).mp hv⟩

private lemma Shared.progress (h : Shared x u v J) (fin : x.val.Finite) :
    Progress x u v := by
  let p := finite_away M
  suffices ∀ n : ℕ, ∀ {x u v : Biclosed M} {J : Set I}, x.val.ncard ≤ n →
      x.val.Finite → Shared x u v J → Progress x u v from this _ le_rfl fin h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x u v J b f sh
    have reduce (K : Set I) (a : Shared x u v K)
        (k : I) (hk : k ∈ K) (kx : simpleRoot k ∈ x.val) : Progress x u v := by
      obtain ⟨fy, lt⟩ := turn_size p f kx
      exact progress_back p (iff_of_true kx (a.xu kx)) (iff_of_true kx (a.xv kx))
        (ih _ (lt.trans_le b) le_rfl fy (a.move p hk kx))
    by_cases ex : ∃ j ∈ J, simpleRoot j ∈ x.val
    · obtain ⟨j, hj, hx⟩ := ex
      exact reduce J sh j hj hx
    obtain ⟨a, ax, au, av⟩ := sh.new_simple ex
    by_cases non : x.val.Nonempty
    · obtain ⟨j, hj⟩ := finite_rank_simple non
      exact reduce {a, j} (pair_shared sh.xu sh.xv ax au av hj) j (by simp) hj
    exact empty_progress non au av

private theorem finite_grow (fin : x.val.Finite) (xu : x ≤ u) (xv : x ≤ v)
    (hx : simpleRoot i ∉ x.val) (hu : simpleRoot i ∈ u.val)
    (hv : simpleRoot i ∈ v.val) : ∃ z, x < z ∧ z ≤ u ∧ z ≤ v := by
  by_cases non : x.val.Nonempty
  · obtain ⟨j, hj⟩ := finite_rank_simple non
    exact (pair_shared xu xv hx hu hv hj).progress fin
  exact empty_progress non hu hv

end FiniteGrow

/-! ### Part 6. Zorn maximization and the finite maximum lemma -/

section PeakGreatest

open scoped Classical

variable {I : Type} [Fintype I] {M : CoxeterMatrix I} {x y u v : Biclosed M} {i : I}

omit [Fintype I] in
private lemma chain_up (c : Set (Biclosed M)) (h : IsChain (· ≤ ·) c) :
    ∃ z, IsLUB c z ∧ ∀ x, x ∈ z.val ↔ ∃ w ∈ c, x ∈ w.val := by
  let D := {x | ∃ w ∈ c, x ∈ w.val}
  have sub : D ⊆ positiveRoots M := by
    rintro x ⟨w, _, hx⟩
    exact w.property.1 hx
  have cl : ClosedInRoots (positiveRoots M) D := by
    rintro x y ⟨i, hi, hx⟩ ⟨j, hj, hy⟩ a b ha hb hr
    rcases h.total hi hj with le | le
    · exact ⟨j, hj, j.property.2.1 _ _ ((show i.val ⊆ j.val from le) hx) hy a b ha hb hr⟩
    · exact ⟨i, hi, i.property.2.1 _ _ hx ((show j.val ⊆ i.val from le) hy) a b ha hb hr⟩
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ D) := by
    rintro x y ⟨ux, hx⟩ ⟨uy, hy⟩ a b ha hb hr
    refine ⟨hr, ?_⟩
    rintro ⟨j, hj, t⟩
    exact (j.property.2.2 x y ⟨ux, fun h => hx ⟨j, hj, h⟩⟩
      ⟨uy, fun h => hy ⟨j, hj, h⟩⟩ a b ha hb hr).2 t
  refine ⟨⟨D, sub, cl, co⟩, ⟨?_, ?_⟩, fun _ => Iff.rfl⟩
  · intro j hj x hx
    exact ⟨j, hj, hx⟩
  · intro y hy
    rintro x ⟨j, hj, hx⟩
    exact (show j.val ⊆ y.val from hy hj) hx

omit [Fintype I] in
private lemma maximize (xu : x ≤ u) (xv : x ≤ v) :
    ∃ a : Biclosed M, x ≤ a ∧ a ≤ u ∧ a ≤ v ∧
      ∀ t, a ≤ t → t ≤ u → t ≤ v → t ≤ a := by
  let S : Set (Biclosed M) := {w | w ≤ u ∧ w ≤ v}
  have step (c : Set (Biclosed M)) (hc : c ⊆ S) (ht : IsChain (· ≤ ·) c)
      (z : Biclosed M) (_hz : z ∈ c) : ∃ t ∈ S, ∀ w ∈ c, w ≤ t := by
    obtain ⟨t, h, _⟩ := chain_up c ht
    exact ⟨t, ⟨h.2 (fun _ hw => (hc hw).1), h.2 (fun _ hw => (hc hw).2)⟩, h.1⟩
  obtain ⟨a, xa, ha⟩ := zorn_le_nonempty₀ S step x ⟨xu, xv⟩
  exact ⟨a, xa, ha.1.1, ha.1.2, fun _ ar ru rv => ha.2 ⟨ru, rv⟩ ar⟩

private structure Peak (x u v : Biclosed M) : Prop where
  xu : x ≤ u
  xv : x ≤ v
  maximal : ∀ t, x ≤ t → t ≤ u → t ≤ v → t ≤ x

private lemma Peak.bit (a : Peak x u v) (fin : x.val.Finite)
    (hu : simpleRoot i ∈ u.val) (hv : simpleRoot i ∈ v.val) :
    simpleRoot i ∈ x.val := by
  by_contra no
  obtain ⟨z, xz, zu, zv⟩ := finite_grow fin a.xu a.xv no hu hv
  exact xz.not_ge (a.maximal z xz.le zu zv)

omit [Fintype I] in
private lemma Peak.move (a : Peak x u v) (p : Away M) (hx : simpleRoot i ∈ x.val) :
    Peak (turn p i x) (turn p i u) (turn p i v) := by
  have b := iff_of_true hx (a.xu hx)
  have c := iff_of_true hx (a.xv hx)
  refine ⟨turn_mono p b a.xu, turn_mono p c a.xv, ?_⟩
  intro t xt tu tv
  obtain ⟨xt', tu'⟩ := interval p i b xt tu
  have eq := le_antisymm xt' (a.maximal _ xt' tu' (interval p i c xt tv).2)
  rw [eq, turn_turn]

omit [Fintype I] in
private lemma unturn_finite (p : Away M) (i : I) (y : Biclosed M)
    (fin : (turn p i y).val.Finite) : y.val.Finite := by
  have sub : y.val ⊆ insert (simpleRoot i)
      ((fun w => reflect M w i) '' (turn p i y).val) := by
    intro w hw
    by_cases ne : w = simpleRoot i
    · exact .inl ne
    · exact .inr ⟨_, (mem_turn p i y (y.2.1 hw) ne).mpr hw, reflect_involutive M w i⟩
  exact ((fin.image _).insert _).subset sub

private lemma Peak.all_finite (a : Peak x u v) (fin : x.val.Finite)
    (yu : y ≤ u) (yv : y ≤ v) : y.val.Finite := by
  suffices ∀ n : ℕ, ∀ {x y u v : Biclosed M}, x.val.ncard ≤ n → Peak x u v →
      x.val.Finite → y ≤ u → y ≤ v → y.val.Finite from this _ le_rfl a fin yu yv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y u v b h f yu yv
    by_cases non : x.val.Nonempty
    · obtain ⟨i, hx⟩ := finite_rank_simple non
      let p := finite_away M
      obtain ⟨fx, lt⟩ := turn_size p f hx
      have g := h.move p hx
      by_cases hy : simpleRoot i ∈ y.val
      · exact unturn_finite p i y (ih _ (lt.trans_le b) le_rfl g fx
          (turn_mono p (iff_of_true hy (yu hy)) yu)
          (turn_mono p (iff_of_true hy (yv hy)) yv))
      · exact ih _ (lt.trans_le b) le_rfl g fx
          (turn_cross p hy (h.xu hx) yu) (turn_cross p hy (h.xv hx) yv)
    · apply f.subset
      intro w hw
      obtain ⟨i, hy⟩ := finite_rank_simple (x := y) ⟨w, hw⟩
      exact (non ⟨_, h.bit f (yu hy) (yv hy)⟩).elim

private lemma Peak.unique (a : Peak x u v) (f : x.val.Finite) (b : Peak y u v) :
    x = y := by
  suffices ∀ n : ℕ, ∀ {x y u v : Biclosed M}, x.val.ncard ≤ n → Peak x u v →
      x.val.Finite → Peak y u v → x = y from this _ le_rfl a f b
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y u v c a f b
    have fy := a.all_finite f b.xu b.xv
    by_cases non : x.val.Nonempty
    · obtain ⟨j, hx⟩ := finite_rank_simple non
      have hy := b.bit fy (a.xu hx) (a.xv hx)
      let p := finite_away M
      obtain ⟨fx, lt⟩ := turn_size p f hx
      have z := ih _ (lt.trans_le c) le_rfl (a.move p hx) fx (b.move p hy)
      exact (show Function.Involutive (turn p j) from turn_turn p j).injective z
    · have le : x ≤ y := fun _ h => (non ⟨_, h⟩).elim
      exact le_antisymm le (a.maximal y le b.xu b.xv)

private lemma Peak.greatest (a : Peak x u v) (fin : x.val.Finite)
    (yu : y ≤ u) (yv : y ≤ v) : y ≤ x := by
  obtain ⟨w, yw, wu, wv, mx⟩ := maximize yu yv
  exact yw.trans (a.unique fin ⟨wu, wv, mx⟩).ge

end PeakGreatest

/-! ### Part 7. The lattice and its separating quotients in finite type -/

private def topBiclosed {I : Type*} (M : CoxeterMatrix I) : Biclosed M :=
  ⟨positiveRoots M, Set.Subset.rfl, by
    intro _ _ _ _ _ _ _ _ hr; exact hr,
    by
      intro u _ hu; exact False.elim (hu.2 hu.1)⟩

section
open Refinement222
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M} {i : I}

def SimpleSteps (M : CoxeterMatrix I) : Prop :=
  ∀ (i : I) (x y : Biclosed M), simpleRoot i ∉ x.val → simpleRoot i ∈ y.val →
    x ⋖ y → ∀ v ∈ y.val, v ≠ simpleRoot i → v ∈ x.val

theorem turn_step (p : Away M) (c : SimpleSteps M)
    (hx : simpleRoot i ∉ x.val) (hy : simpleRoot i ∈ y.val)
    (h : x ⋖ y) : turn p i x = y := by
  have cr := turn_cross p hx hy (show x.val ⊆ y.val from h.1.le)
  have flip : simpleRoot i ∈ (turn p i y).val ↔ simpleRoot i ∉ y.val := toggle_on M i _
  have g : (turn p i x).val ⊆ y.val := by
    have h' := turn_mono p (show simpleRoot i ∈ x.val ↔ simpleRoot i ∈ (turn p i y).val
      by rw [flip]; simp [hx,hy]) cr
    rwa [turn_turn] at h'
  apply Subtype.ext
  apply Set.Subset.antisymm g
  intro v hv
  by_cases ne : v = simpleRoot i
  · subst v
    exact (toggle_on M i _).mpr hx
  have t := c i x y hx hy h
  have rv := (cr (t v hv ne)).2.2 ne
  exact (toggle_off _ (y.2.1 hv) ne).mpr (t _ rv (never_simple (y.2.1 hv) i))

theorem turn_down (p : Away M) (i : I) (x : Biclosed M) :
    simpleRoot i ∉ x.val ↔ x.val ⊆ (turn p i (topBiclosed M)).val := by
  constructor
  · intro hx v hv
    have ne : v ≠ simpleRoot i := fun e => hx (e ▸ hv)
    exact (toggle_off _ (x.2.1 hv) ne).mpr (p i v (x.2.1 hv) ne)
  · intro sub hx
    exact ((toggle_on M i _).mp (sub hx)) (simpleRoot_mem_positiveRoots M i)

theorem root_wall (p : Away M) (c : SimpleSteps M) (L : Lattice (Biclosed M))
    (ord : ∀ a b, L.le a b ↔ a.val ⊆ b.val) (i : I) :
    @Wall (Biclosed M) L (fun x => simpleRoot i ∈ x.val) (turn p i)
      (turn p i (botBiclosed M)) (turn p i (topBiclosed M)) := by
  refine ⟨fun x => (turn_up p i x).trans (ord _ _).symm,
    fun x => (turn_down p i x).trans (ord _ _).symm,
    turn_turn p i,fun x => toggle_on M i _,
    fun {_ _} side sub => (ord _ _).mpr (turn_mono p side ((ord _ _).mp sub)),
    fun {_ _} hx hy sub => (ord _ _).mpr (turn_cross p hx hy ((ord _ _).mp sub)),?_⟩
  intro x y hx hy h
  have lt (x y : Biclosed M) : L.lt x y ↔ x < y := by
    rw [L.lt_iff_le_not_ge,ord,ord,lt_iff_le_not_ge]
    rfl
  exact turn_step p c hx hy
    ⟨(lt _ _).mp h.1, fun {_} t g => h.2 ((lt _ _).mpr t) ((lt _ _).mpr g)⟩

theorem follow (p : Away M) (i : I) (w : List I) (x y : Biclosed M)
    (test : ∀ (j : I) (t : List I),
      simpleRoot j ∈ (t.foldl (fun u k => turn p k u) x).val ↔
      simpleRoot j ∈ (t.foldl (fun u k => turn p k u) y).val)
    (pos : w.foldl (reflect M) (simpleRoot i) ∈ positiveRoots M) :
    w.foldl (reflect M) (simpleRoot i) ∈ x.val ↔
      w.foldl (reflect M) (simpleRoot i) ∈ y.val := by
  induction w using List.reverseRecOn generalizing x y with
  | nil => exact test i []
  | append_singleton w k ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at pos ⊢
    let u := w.foldl (reflect M) (simpleRoot i)
    by_cases ne : reflect M u k = simpleRoot k
    · change reflect M u k ∈ x.val ↔ reflect M u k ∈ y.val
      rw [ne]
      exact test k []
    have hu := p k _ pos ne
    rw [reflect_involutive] at hu
    have nu := never_simple pos k
    rw [reflect_involutive] at nu
    have t := ih (turn p k x) (turn p k y) (fun j t => test j (k :: t)) hu
    exact (toggle_off x.val hu nu).symm.trans (t.trans (toggle_off y.val hu nu))

theorem reach (p : Away M) (h : x.val ⊂ y.val) :
    ∃ (j : I) (t : List I),
      ¬ (simpleRoot j ∈ (t.foldl (fun u k => turn p k u) x).val ↔
         simpleRoot j ∈ (t.foldl (fun u k => turn p k u) y).val) := by
  obtain ⟨_,v,hy,hx⟩ := Set.ssubset_iff_exists.mp h
  have pos := y.2.1 hy
  obtain ⟨i,w,e⟩ := pos.2
  by_contra! no
  subst v
  exact hx ((follow p i w x y no pos).mpr hy)

/-- A lattice with the elementary simple-crossing condition has the
two semidistributive laws and separating finite complete quotients. -/
theorem consequences (p : Away M) (c : SimpleSteps M) (L : CompleteLattice (Biclosed M))
    (ord : ∀ a b, L.le a b ↔ a.val ⊆ b.val) :
    @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  apply @wall_criterion (Biclosed M) I L (fun i x => simpleRoot i ∈ x.val)
    (turn p) (fun i => turn p i (botBiclosed M)) (fun i => turn p i (topBiclosed M))
    (root_wall p c L.toLattice ord)
  intro x y le
  apply reach p
  rwa [L.lt_iff_le_not_ge,ord,ord] at le

theorem turn_cover (p : Away M) (i : I) (cov : x ⋖ y)
    (side : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ y.val) :
    turn p i x ⋖ turn p i y := by
  have inv : Function.Injective (turn p i) := (show Function.Involutive (turn p i)
    from turn_turn p i).injective
  have le : turn p i x ≤ turn p i y :=
    turn_mono p side (show x.val ⊆ y.val from cov.1.le)
  refine ⟨lt_of_le_of_ne le (fun e => cov.1.ne (inv e)),?_⟩
  intro u xu uy
  have eq : simpleRoot i ∈ (turn p i y).val ↔ simpleRoot i ∈ (turn p i x).val :=
    (toggle_on M i _).trans ((not_congr side.symm).trans (toggle_on M i _).symm)
  have ex : simpleRoot i ∈ (turn p i x).val ↔ simpleRoot i ∈ u.val :=
    ⟨fun h => (show (turn p i x).val ⊆ u.val from xu.le) h, fun h => eq.mp
      ((show u.val ⊆ (turn p i y).val from uy.le) h)⟩
  have ey := ex.symm.trans eq.symm
  have one : turn p i (turn p i x) < turn p i u :=
    lt_of_le_of_ne (show _ ≤ _ from turn_mono p ex
      (show (turn p i x).val ⊆ u.val from xu.le)) (fun e => xu.ne (inv e))
  have two : turn p i u < turn p i (turn p i y) :=
    lt_of_le_of_ne (show _ ≤ _ from turn_mono p ey
      (show u.val ⊆ (turn p i y).val from uy.le)) (fun e => uy.ne (inv e))
  rw [turn_turn] at one two
  exact cov.2 one two

end

section
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M}

private theorem chain_down (c : Set (Biclosed M)) (h : IsChain (· ≥ ·) c) :
    ∃ z, IsGLB c z ∧ ∀ x, x ∈ z.val ↔ x ∈ positiveRoots M ∧ ∀ w ∈ c, x ∈ w.val := by
  classical
  let D := {x | x ∈ positiveRoots M ∧ ∀ w ∈ c, x ∈ w.val}
  have cl : ClosedInRoots (positiveRoots M) D := by
    rintro x y ⟨_,hx⟩ ⟨_,hy⟩ a b ha hb hr
    exact ⟨hr,fun j hj => j.property.2.1 x y (hx j hj) (hy j hj) a b ha hb hr⟩
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ D) := by
    rintro x y ⟨ux,hx⟩ ⟨uy,hy⟩ a b ha hb hr
    have nx : ¬ ∀ w ∈ c, x ∈ w.val := fun H => hx ⟨ux,H⟩
    have ny : ¬ ∀ w ∈ c, y ∈ w.val := fun H => hy ⟨uy,H⟩
    push Not at nx ny
    obtain ⟨i,hi,tx⟩ := nx
    obtain ⟨j,hj,ty⟩ := ny
    refine ⟨hr,fun t => ?_⟩
    rcases h.total hi hj with le | le
    · exact (j.property.2.2 x y ⟨ux,fun q => tx ((show j.val ⊆ i.val from le) q)⟩
        ⟨uy,ty⟩ a b ha hb hr).2 (t.2 _ hj)
    · exact (i.property.2.2 x y ⟨ux,tx⟩
        ⟨uy,fun q => ty ((show i.val ⊆ j.val from le) q)⟩ a b ha hb hr).2 (t.2 _ hi)
  refine ⟨⟨D,fun _ hx => hx.1,cl,co⟩,⟨?_,?_⟩,fun _ => Iff.rfl⟩
  · intro j hj x hx
    exact hx.2 _ hj
  · intro y hy x hx
    exact ⟨y.property.1 hx,fun j hj => (show y.val ⊆ j.val from hy hj) hx⟩

section
variable {A : Type*} [PartialOrder A]


/-- Binary interpolation makes a minimal common upper bound least.
In a chain-complete order we can then take arbitrary suprema by a second
application of Zorn to the lower bounds of the set of upper bounds. -/
theorem complete_of_interpolation
    (up : ∀ c : Set A, IsChain (· ≤ ·) c → ∃ z, IsLUB c z)
    (down : ∀ c : Set A, IsChain (· ≥ ·) c → ∃ z, IsGLB c z)
    (ip : ∀ x y u v : A, x ≤ u → y ≤ u → x ≤ v → y ≤ v →
      ∃ z, x ≤ z ∧ y ≤ z ∧ z ≤ u ∧ z ≤ v) :
    ∃ L : CompleteLattice A, ∀ x y : A, L.le x y ↔ x ≤ y := by
  have two (x y : A) : ∃ z, x ≤ z ∧ y ≤ z ∧ ∀ u, x ≤ u → y ≤ u → z ≤ u := by
    let T : Set A := {z | x ≤ z ∧ y ≤ z}
    have chain (c : Set A) (hc : c ⊆ T) (ht : IsChain (· ≥ ·) c) :
        ∃ z ∈ T, ∀ w ∈ c, z ≤ w := by
      obtain ⟨z, hz⟩ := down c ht
      exact ⟨z, ⟨hz.2 (fun _ hw => (hc hw).1), hz.2 (fun _ hw => (hc hw).2)⟩, hz.1⟩
    obtain ⟨z, hz⟩ := zorn_le₀ (α := Aᵒᵈ) T chain
    have hz' : z ∈ T := hz.1
    refine ⟨z, hz'.1, hz'.2, ?_⟩
    intro u xu yu
    obtain ⟨w, xw, yw, wz, wu⟩ := ip x y z u hz'.1 hz'.2 xu yu
    exact le_trans (hz.2 (show w ∈ T from ⟨xw,yw⟩) wz) wu
  have lub (s : Set A) : ∃ z, IsLUB s z := by
    let T := lowerBounds (upperBounds s)
    have chain (c : Set A) (hc : c ⊆ T) (ht : IsChain (· ≤ ·) c) :
        ∃ z ∈ T, ∀ w ∈ c, w ≤ z := by
      obtain ⟨z, hz⟩ := up c ht
      exact ⟨z, fun _ hu => hz.2 (fun _ hw => hc hw hu), hz.1⟩
    obtain ⟨z, hz⟩ := zorn_le₀ T chain
    refine ⟨z, ?_, hz.1⟩
    intro x hx
    obtain ⟨w, zw, xw, h⟩ := two z x
    have hw : w ∈ T := fun u hu => h u (hz.1 hu) (hu hx)
    exact xw.trans (hz.2 hw zw)
  choose top good using lub
  let : SupSet A := ⟨top⟩
  exact ⟨completeLatticeOfSup A good, fun _ _ => Iff.rfl⟩

end

theorem complete
    (ip : ∀ x y u v : Biclosed M, x ≤ u → y ≤ u → x ≤ v → y ≤ v →
      ∃ z, x ≤ z ∧ y ≤ z ∧ z ≤ u ∧ z ≤ v) :
    ∃ L : CompleteLattice (Biclosed M), ∀ x y, L.le x y ↔ x ≤ y := by
  have up (c : Set (Biclosed M)) (h : IsChain (· ≤ ·) c) : ∃ z, IsLUB c z := by
    obtain ⟨z,g,_⟩ := chain_up c h
    exact ⟨z,g⟩
  have down (c : Set (Biclosed M)) (h : IsChain (· ≥ ·) c) : ∃ z, IsGLB c z := by
    obtain ⟨z,g,_⟩ := chain_down c h
    exact ⟨z,g⟩
  exact complete_of_interpolation up down ip

variable [Fintype I]

theorem finite_cover (h : x ⋖ y) (f : x.val.Finite) :
    ∀ a ∈ y.val, a ∉ x.val → ∀ b ∈ y.val, b ∉ x.val → a = b := by
  let p := finite_away M
  suffices ∀ n : ℕ, ∀ {x y : Biclosed M}, x.val.ncard ≤ n → x ⋖ y →
      x.val.Finite → ∀ a ∈ y.val, a ∉ x.val → ∀ b ∈ y.val, b ∉ x.val → a = b from
    this _ le_rfl h f
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y le h f a ay ax b by' bx
    by_cases non : x.val.Nonempty
    · obtain ⟨i,hx⟩ := finite_rank_simple non
      obtain ⟨fx,lt⟩ := turn_size p f hx
      have c := turn_cover p i h (iff_of_true hx (h.1.le hx))
      obtain ⟨a1,a2⟩ := shift_diff p i ay ax (fun e => ax (e.symm ▸ hx))
      obtain ⟨b1,b2⟩ := shift_diff p i by' bx (fun e => bx (e.symm ▸ hx))
      have e := ih _ (lt.trans_le le) le_rfl c fx _ a1 a2 _ b1 b2
      simpa only [reflect_involutive] using congrArg (fun w => reflect M w i) e
    · obtain ⟨i,hy⟩ := finite_rank_simple (x := y) ⟨a,ay⟩
      let z := turn p i (botBiclosed M)
      have hz : simpleRoot i ∈ z.val := (toggle_on M _ _).mpr (by simp [botBiclosed])
      have xz : x < z := lt_of_le_not_ge (fun _ g => (non ⟨_,g⟩).elim)
        (fun g => non ⟨_,g hz⟩)
      have zy : z ≤ y := (turn_up p i y).mp hy
      have yz : y ≤ z := by
        by_contra no
        exact h.2 xz (lt_of_le_not_ge zy no)
      have only (w : RootSpace I) (hw : w ∈ y.val) : w = simpleRoot i := by
        by_contra e
        exact ((show w ∈ z.val from yz hw).2.2 e).elim
      exact (only a ay).trans (only b by').symm

private theorem finite_positive (f : (positiveRoots M).Finite) :
    ∃ L : CompleteLattice (Biclosed M), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  have ip (a b u v : Biclosed M) (au : a ≤ u) (bu : b ≤ u) (av : a ≤ v) (bv : b ≤ v) :
      ∃ z, a ≤ z ∧ b ≤ z ∧ z ≤ u ∧ z ≤ v := by
    obtain ⟨z,az,zu,zv,g⟩ := maximize au av
    have e : Peak z u v := ⟨zu,zv,g⟩
    exact ⟨z,az,e.greatest (f.subset z.2.1) bu bv,zu,zv⟩
  obtain ⟨L,ord⟩ := complete ip
  have one : SimpleSteps M := by
    intro i a b na mb h w mw ne
    by_contra no
    exact ne (finite_cover h (f.subset a.2.1) w mw no _ mb na)
  exact ⟨L,ord,consequences (finite_away M) one L ord⟩

end

section
open scoped Classical
variable {I : Type} {M : CoxeterMatrix I} {z : RootSpace I}
variable [Fintype I]

/-! ### Part 8. Positive forms bound the height of every root -/

def Positive (M : CoxeterMatrix I) : Prop :=
  ∀ t : I → ℝ, (∀ j, 0 ≤ t j) → (∑ j, t j) = 1 → 0 < bilinForm M t t

lemma normalized_root (m : z ∈ positiveRoots M) :
    (ht z)⁻¹ • ⇑z ∈ Set.Icc (0 : I → ℝ) 1 ∩ {t | ∑ j, t j = 1} := by
  let t := (ht z)⁻¹ • ⇑z
  have pos := ht_pos m
  have n (j : I) : 0 ≤ t j := mul_nonneg (inv_nonneg.mpr pos.le) (m.1 _)
  have e : ∑ j, t j = 1 := by
    simp only [t,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    exact inv_mul_cancel₀ pos.ne'
  exact ⟨⟨n,fun j => (Finset.single_le_sum (f := t) (fun k _ => n k)
    (Finset.mem_univ j)).trans e.le⟩,e⟩

lemma normalized_square (m : z ∈ positiveRoots M) :
    bilinForm M ((ht z)⁻¹ • ⇑z) ((ht z)⁻¹ • ⇑z) = (ht z)⁻¹ ^ 2 := by
  have eq (s : ℝ) : bilinForm M (s • ⇑z) (s • ⇑z) = s^2 * bilinForm M z z := by
    simp only [bilinForm,Pi.smul_apply,smul_eq_mul,bilin_smul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [eq,show bilinForm M z z = 1 from norm_one m,mul_one]

theorem Positive.finite (h : Positive M) : (positiveRoots M).Finite := by
  rcases (positiveRoots M).eq_empty_or_nonempty with emp|⟨a,ma⟩
  · rw [emp]; exact Set.finite_empty
  let K := Set.Icc (0 : I → ℝ) 1 ∩ {t | ∑ j, t j = 1}
  have c : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have con : Continuous (fun t => bilinForm M t t) := by
    unfold bilinForm bilin
    fun_prop
  obtain ⟨p,hp,best⟩ := c.exists_isMinOn ⟨_,normalized_root ma⟩ con.continuousOn
  have low := h p (fun j => hp.1.1 j) hp.2
  apply (ht_bounded_finite M (bilinForm M p p)⁻¹).subset
  intro z hz
  have b : bilinForm M p p ≤ (ht z)⁻¹ ^ 2 :=
    (best (normalized_root hz)).trans_eq (normalized_square hz)
  have s := ht_lower hz
  have pos := ht_pos hz
  have n : (ht z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ s
  exact ⟨hz,(le_inv_comm₀ pos low).mpr
    (b.trans (by nlinarith [inv_pos.mpr pos]))⟩

end

section
section
open OMA.R_arxiv_2502_05875_R1

variable {I : Type} {M : CoxeterMatrix I} {J : Finset I}
    {N : CoxeterMatrix (↥J)}

/-! ### Part 9. Restriction, its two adjoints, and directed unions -/

private theorem supported_list (w : List I) (hw : ∀ i ∈ w, i ∈ J) :
    ∃ ys : List (↥J), ys.map Subtype.val = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons i w ih =>
    obtain ⟨ys,hy⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    exact ⟨⟨i,hw i (List.mem_cons_self ..)⟩ :: ys,by simp [hy]⟩

private theorem root_face (hMN : ∀ i j : ↥J, N i j = M i.val j.val)
    (support : ∀ x : RootSpace I, x ∈ positiveRoots M → (∀ i ∉ J, x i=0) →
      ∃ (i : I) (w : List I), i∈J ∧ (∀ j ∈ w, j∈J) ∧ w.foldl (reflect M) (simpleRoot i)=x)
    (x : RootSpace I) (hx : x ∈ positiveRoots M) :
    (∀ i ∉ J, x i=0) ↔ ∃ y ∈ positiveRoots N, Finsupp.mapDomain Subtype.val y=x := by
  constructor
  · intro hm
    obtain ⟨i,w,hi,hw,he⟩ := support x hx hm
    obtain ⟨ys,rfl⟩ := supported_list w hw
    let j : ↥J := ⟨i,hi⟩
    let u := ys.foldl (reflect N) (simpleRoot j)
    have hu : Finsupp.mapDomain Subtype.val u=x := by
      dsimp only [u]
      rw [← foldl_reflect_map_val M N hMN,mapDomain_simpleRoot]
      exact he
    refine ⟨u,⟨(mapDomain_nonneg_iff u).mp ?_,j,ys,rfl⟩,hu⟩
    rw [hu]
    exact hx.1
  · rintro ⟨y,_,rfl⟩ i hi
    rw [Finsupp.mapDomain_of_notMem_range]
    exact fun ⟨j,hj⟩ => hi (hj ▸ j.property)

private theorem face_nonneg {u v : RootSpace I} {a b : ℝ} (hu : u ∈ positiveRoots M)
    (hv : v ∈ positiveRoots M) (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ i ∉ J, (a • u + b • v) i=0) : ∀ i ∉ J, u i=0 := by
  intro i hi
  have he := h i hi
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at he
  exact le_antisymm (le_of_mul_le_mul_left (by
    linarith only [he,mul_nonneg hb (hv.1 i)] : a*u i ≤ a*0) ha) (hu.1 i)

private theorem low_extension (hMN : ∀ i j : ↥J, N i j = M i.val j.val)
    (face : ∀ x ∈ positiveRoots M, (∀ i ∉ J, x i=0) ↔
      ∃ y ∈ positiveRoots N, Finsupp.mapDomain Subtype.val y=x)
    (B : Biclosed N) :
    ∃ C : Biclosed M, C.val = Finsupp.mapDomain Subtype.val '' B.val := by
  let F : RootSpace (↥J) → RootSpace I := Finsupp.mapDomain Subtype.val
  have inj : Function.Injective F := Finsupp.mapDomain_injective Subtype.val_injective
  have maps : ∀ {y}, y ∈ positiveRoots N → F y ∈ positiveRoots M :=
    fun hy => mapDomain_mem_positiveRoots_of_mem M N hMN hy
  have full : ∀ {y}, F y ∈ positiveRoots M → y ∈ positiveRoots N := by
    intro y hy
    obtain ⟨z,hz,eq⟩ := (face _ hy).mp (by
      intro i hi
      dsimp only [F]
      rw [Finsupp.mapDomain_of_notMem_range]
      exact fun ⟨j,hj⟩ => hi (hj ▸ j.property))
    rwa [← inj eq]
  have sub : F '' B.val ⊆ positiveRoots M := by
    rintro _ ⟨y,hy,rfl⟩
    exact maps (B.property.1 hy)
  have cl : ClosedInRoots (positiveRoots M) (F '' B.val) := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ a b ha hb hr
    have eq : F (a • u + b • v)=a • F u+b • F v := mapDomain_linear_comb _ _ _ _
    exact ⟨_,B.property.2.1 u v hu hv a b ha hb (full (eq.symm ▸ hr)),eq⟩
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ F '' B.val) := by
    rintro u v ⟨ux,hu⟩ ⟨vx,hv⟩ a b ha hb hr
    refine ⟨hr,?_⟩
    rintro ⟨y,hy,eq⟩
    have supp := (face _ hr).mpr ⟨y,B.property.1 hy,eq⟩
    have hx : ∃ t, t ∈ positiveRoots N \ B.val ∧ a • F t=a • u ∨ a=0 := by
      by_cases h : a=0
      · exact ⟨0,Or.inr h⟩
      obtain ⟨x,xt,ex⟩ := (face _ ux).mp (face_nonneg ux vx (lt_of_le_of_ne ha (Ne.symm h)) hb supp)
      exact ⟨x,Or.inl ⟨⟨xt,fun hx => hu ⟨x,hx,ex⟩⟩,congrArg (a • ·) ex⟩⟩
    have hv' : ∃ t, t ∈ positiveRoots N \ B.val ∧ b • F t=b • v ∨ b=0 := by
      by_cases h : b=0
      · exact ⟨0,Or.inr h⟩
      have sv : ∀ i ∉ J, (b • v+a • u) i=0 := by rw [add_comm];exact supp
      obtain ⟨x,xt,ex⟩ := (face _ vx).mp (face_nonneg vx ux (lt_of_le_of_ne hb (Ne.symm h)) ha sv)
      exact ⟨x,Or.inl ⟨⟨xt,fun hx => hv ⟨x,hx,ex⟩⟩,congrArg (b • ·) ex⟩⟩
    have both (X Y : RootSpace (↥J)) (hX : X ∈ positiveRoots N \ B.val)
        (hY : Y ∈ positiveRoots N \ B.val) (eqX : a • F X=a • u)
        (eqY : b • F Y=b • v) : False := by
      have he : a • X + b • Y=y := by
        apply inj
        rw [show F (a • X + b • Y)=a • F X + b • F Y from mapDomain_linear_comb _ _ _ _,
          eqX,eqY,eq]
      have h := B.property.2.2 X Y hX hY a b ha hb (he.symm ▸ B.property.1 hy)
      exact h.2 (he.symm ▸ hy)
    rcases hx with ⟨X,⟨hX,eX⟩|rfl⟩ <;> rcases hv' with ⟨Y,⟨hY,eY⟩|rfl⟩
    · exact both X Y hX hY eX eY
    · exact both X X hX hX eX (by simp)
    · exact both Y Y hY hY (by simp) eY
    · exact OMA.R_arxiv_2502_05875_R1.ne_zero_of_mem_positiveRoots hr (by simp)
  exact ⟨⟨_,sub,cl,co⟩,rfl⟩

private theorem complement (x : Biclosed M) :
    ∃ y : Biclosed M, y.val=positiveRoots M \ x.val := by
  have inv : positiveRoots M \ (positiveRoots M \ x.val)=x.val :=
    Set.sdiff_sdiff_cancel_left x.property.1
  exact ⟨⟨_,Set.sdiff_subset,x.property.2.2,by rw [inv];exact x.property.2.1⟩,rfl⟩

private theorem face_maps (hMN : ∀ i j : ↥J, N i j = M i.val j.val)
    (face : ∀ x ∈ positiveRoots M, (∀ i ∉ J, x i=0) ↔
      ∃ y ∈ positiveRoots N, Finsupp.mapDomain Subtype.val y=x) :
    ∃ (r : Biclosed M → Biclosed N) (e g : Biclosed N → Biclosed M),
      (∀ B C, (e B).val ⊆ C.val ↔ B.val ⊆ (r C).val) ∧
      (∀ C B, (r C).val ⊆ B.val ↔ C.val ⊆ (g B).val) ∧
      Function.Surjective r ∧
      (∀ C x, x ∈ (r C).val ↔ x ∈ positiveRoots N ∧ Finsupp.mapDomain Subtype.val x ∈ C.val) ∧
      ∀ C x, x ∈ (e (r C)).val ↔ x ∈ C.val ∧ ∀ i ∉ J, x i=0 := by
  let F : RootSpace (↥J) → RootSpace I := Finsupp.mapDomain Subtype.val
  have inj : Function.Injective F := Finsupp.mapDomain_injective Subtype.val_injective
  have maps : ∀ {y}, y ∈ positiveRoots N → F y ∈ positiveRoots M :=
    fun hy => mapDomain_mem_positiveRoots_of_mem M N hMN hy
  let r : Biclosed M → Biclosed N := fun C =>
    ⟨{x | x ∈ positiveRoots N ∧ F x ∈ C.val}, fun _ hx => hx.1, by
      intro u v hu hv a b ha hb hr
      have eq : F (a • u+b • v)=a • F u+b • F v := mapDomain_linear_comb _ _ _ _
      exact ⟨hr,eq.symm ▸ C.property.2.1 _ _ hu.2 hv.2 a b ha hb (eq ▸ maps hr)⟩, by
      intro u v hu hv a b ha hb hr
      refine ⟨hr,?_⟩
      have eq : F (a • u+b • v)=a • F u+b • F v := mapDomain_linear_comb _ _ _ _
      have h := C.property.2.2 (F u) (F v)
        ⟨maps hu.1,fun t => hu.2 ⟨hu.1,t⟩⟩
        ⟨maps hv.1,fun t => hv.2 ⟨hv.1,t⟩⟩ a b ha hb (eq ▸ maps hr)
      exact fun t => h.2 (eq ▸ t.2)⟩
  have rr (x) (C : Biclosed M) : x ∈ (r C).val ↔ x ∈ positiveRoots N ∧ F x ∈ C.val := Iff.rfl
  choose e he using low_extension hMN face
  choose cm hm using (complement (M:=M))
  choose cn hn using (complement (M:=N))
  refine ⟨r,e,fun B => cm (e (cn B)),?_,?_,?_,fun C x => rr x C,?_⟩
  · intro B C
    rw [he]
    constructor
    · exact fun sub x hx => (rr x C).mpr ⟨B.property.1 hx,sub ⟨x,hx,rfl⟩⟩
    · rintro sub _ ⟨x,hx,rfl⟩
      exact ((rr x C).mp (sub hx)).2
  · intro C B
    rw [hm,he,hn]
    constructor
    · intro sub x hx
      refine ⟨C.property.1 hx,?_⟩
      rintro ⟨z,⟨hz,hno⟩,rfl⟩
      exact hno (sub ((rr _ _).mpr ⟨hz,hx⟩))
    · intro sub x hx
      obtain ⟨xt,fx⟩ := (rr _ _).mp hx
      by_contra h
      exact (sub fx).2 ⟨x,⟨xt,h⟩,rfl⟩
  · intro B
    refine ⟨e B,Subtype.ext ?_⟩
    ext x
    rw [rr,he]
    constructor
    · rintro ⟨_,y,hy,eq⟩
      rwa [← inj eq]
    · exact fun hx => ⟨B.property.1 hx,x,hx,rfl⟩
  · intro C x
    rw [he]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨ht,hc⟩ := (rr _ _).mp hy
      exact ⟨hc,(face _ (maps ht)).mpr ⟨y,ht,rfl⟩⟩
    · rintro ⟨hx,hs⟩
      obtain ⟨y,ht,rfl⟩ := (face _ (C.property.1 hx)).mp hs
      exact ⟨y,(rr _ _).mpr ⟨ht,hx⟩,rfl⟩

end

end

section

variable {A J : Type} [PartialOrder A] [Preorder J]
  {B : J → Type} [∀ j, CompleteLattice (B j)]

private theorem localSup (r : ∀ j, A → B j) (e : ∀ j, B j → A)
    (lo : ∀ j, GaloisConnection (e j) (r j))
    (inc : ∀ x : A, Monotone fun j => e j (r j x))
    (sep : ∀ x y : A, (∀ j, r j x ≤ r j y) → x ≤ y)
    (dc : ∀ f : J → A, Monotone f → ∃ z, IsLUB (Set.range f) z)
    (s : Set A) : ∃ z, IsLUB s z := by
  let F : J → A := fun j => e j (⨆ x : s, r j x.val)
  have ex (j : J) (y : A) : F j ≤ y ↔ ∀ x : s, e j (r j x.val) ≤ y := by
    change e j (⨆ x : s, r j x.val) ≤ y ↔ _
    rw [lo j, iSup_le_iff]
    exact forall_congr' fun x => (lo j _ _).symm
  have fm : Monotone F := by
    intro i j ij
    apply (ex i _).mpr
    intro x
    exact (inc x.val ij).trans ((ex j (F j)).mp le_rfl x)
  obtain ⟨z,u,h⟩ := dc F fm
  refine ⟨z, ?_, ?_⟩
  · intro x hx
    apply sep
    intro j
    apply (lo j _ _).mp
    exact (ex j z).mp (u (Set.mem_range_self j)) ⟨x,hx⟩
  · intro y hy
    apply h
    rintro _ ⟨j,rfl⟩
    exact (ex j y).mpr fun x => (lo j _ _).mpr ((lo j).monotone_u (hy x.property))

private theorem transfer (r : ∀ j, A → B j) (e g : ∀ j, B j → A)
    (lo : ∀ j, GaloisConnection (e j) (r j))
    (hi : ∀ j, GaloisConnection (r j) (g j))
    (sur : ∀ j, Function.Surjective (r j))
    (inc : ∀ x : A, Monotone fun j => e j (r j x))
    (sep : ∀ x y : A, (∀ j, r j x ≤ r j y) → x ≤ y)
    (dc : ∀ f : J → A, Monotone f → ∃ z, IsLUB (Set.range f) z)
    (sd : ∀ j, IsSemidistributive (B j))
    (fin : ∀ j, HasSeparatingFiniteQuotients (B j)) :
    ∃ L : CompleteLattice A, (∀ x y, L.le x y ↔ x ≤ y) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  choose z hz using localSup r e lo inc sep dc
  let : SupSet A := ⟨z⟩
  let L : CompleteLattice A := completeLatticeOfSup A hz
  let R (j : J) : CompleteLatticeHom A (B j) :=
    { toFun := r j
      map_sInf' := by
        intro s
        change r j (sInf s) = sInf (r j '' s)
        rw [(lo j).u_sInf,sInf_image]
      map_sSup' := by
        intro s
        change r j (sSup s) = sSup (r j '' s)
        rw [(hi j).l_sSup,sSup_image] }
  have eq (x y : A) (h : ∀ j, R j x = R j y) : x=y :=
    le_antisymm (sep x y fun j => (h j).le) (sep y x fun j => (h j).ge)
  refine ⟨L,fun _ _ => Iff.rfl,⟨?_,?_⟩,?_⟩
  · intro a b c h
    apply eq
    intro j
    have hh := congrArg (R j) h
    rw [map_sup,map_sup] at hh
    rw [map_sup,map_inf,map_sup]
    exact (sd j).1 _ _ _ hh
  · intro a b c h
    apply eq
    intro j
    have hh := congrArg (R j) h
    rw [map_inf,map_inf] at hh
    rw [map_inf,map_sup,map_inf]
    exact (sd j).2 _ _ _ hh
  · intro a b h
    obtain ⟨j,ne⟩ : ∃ j, R j a ≠ R j b := by
      by_contra! h'
      exact h (eq a b h')
    obtain ⟨k,F,f,hf,hs⟩ := fin j _ _ ne
    let := F
    exact ⟨k,F,f.comp (R j),hf.comp (sur j),hs⟩

end

section

variable {I : Type} {M : CoxeterMatrix I}

private theorem union_dc (f : Finset I → Biclosed M) (h : Monotone f) :
    ∃ z, IsLUB (Set.range f) z := by
  classical
  let D := {x | ∃ j, x ∈ (f j).val}
  have sub : D ⊆ positiveRoots M := by
    rintro x ⟨j,hx⟩
    exact (f j).property.1 hx
  have cl : ClosedInRoots (positiveRoots M) D := by
    rintro x y ⟨i,hx⟩ ⟨j,hy⟩ a b ha hb hr
    refine ⟨i ∪ j,(f (i ∪ j)).property.2.1 _ _ ?_ ?_ a b ha hb hr⟩
    · exact (show (f i).val ⊆ (f (i ∪ j)).val from h Finset.subset_union_left) hx
    · exact (show (f j).val ⊆ (f (i ∪ j)).val from h Finset.subset_union_right) hy
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ D) := by
    rintro x y ⟨ux,hx⟩ ⟨uy,hy⟩ a b ha hb hr
    refine ⟨hr,?_⟩
    rintro ⟨j,hj⟩
    exact ((f j).property.2.2 x y ⟨ux,fun h => hx ⟨j,h⟩⟩
      ⟨uy,fun h => hy ⟨j,h⟩⟩ a b ha hb hr).2 hj
  refine ⟨⟨D,sub,cl,co⟩,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ x hx
    exact ⟨i,hx⟩
  · intro y hy
    rintro x ⟨i,hi⟩
    exact (show (f i).val ⊆ y.val from hy (Set.mem_range_self i)) hi

end

/-- It suffices to solve all the finite principal submatrices of this one diagram. -/
theorem arbitrary_local (I : Type) (M : CoxeterMatrix I)
    (small : ∀ (J : Finset I) (N : CoxeterMatrix (↥J)),
      (∀ i j : ↥J, N i j = M i.val j.val) →
        ∃ L : CompleteLattice (Biclosed N), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
          @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L) :
    ∃ L : CompleteLattice (Biclosed M), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  have par := parabolic_support_h2
  let N : ∀ J : Finset I, CoxeterMatrix (↥J) := fun J =>
    { M := Matrix.of fun x y => M x.val y.val
      isSymm := Matrix.IsSymm.ext fun x y => M.symmetric y.val x.val
      diagonal := fun x => M.diagonal x.val
      off_diagonal := fun x y hxy =>
        M.off_diagonal x.val y.val (Subtype.coe_ne_coe.mpr hxy) }
  have hn (J : Finset I) : ∀ x y : ↥J, N J x y = M x.val y.val :=
    fun _ _ => rfl
  choose r e g hr hg hs _mem he using fun J : Finset I =>
    face_maps (hn J) (root_face (hn J) (par I M J))
  choose L ord sd quo using fun J : Finset I => small J (N J) (hn J)

  have lo : ∀ J, @GaloisConnection _ _ (L J).toPreorder _ (e J) (r J) := by
    intro J B C
    exact (hr J B C).trans (ord J B (r J C)).symm
  have hi : ∀ J, @GaloisConnection _ _ _ (L J).toPreorder (r J) (g J) := by
    intro J C B
    exact (ord J (r J C) B).trans (hg J C B)
  have inc : ∀ x, Monotone fun J => e J (r J x) := by
    intro x J K hj y hy
    obtain ⟨hx,hw⟩ := (he J x y).mp hy
    exact (he K x y).mpr ⟨hx,fun i hi => hw i (fun h => hi (hj h))⟩
  have sep : ∀ x y, (∀ J, (L J).le (r J x) (r J y)) → x ≤ y := by
    intro x y le v hv
    let J := v.support
    have hu : v ∈ (e J (r J x)).val := by
      exact (he _ _ _).mpr ⟨hv,fun i hi => Finsupp.notMem_support_iff.mp hi⟩
    exact (show (e J (r J x)).val ⊆ y.val from (lo J _ _).mpr (le J)) hu
  exact @transfer _ _ _ _ (fun J => Biclosed (N J)) L r e g lo hi hs inc sep union_dc sd quo

section
open scoped Classical
variable {I : Type} {M : CoxeterMatrix I}

/-! ### Part 10. Passage to arbitrary rank -/

def Spherical (M : CoxeterMatrix I) : Prop :=
  ∀ (J : Finset I) (N : CoxeterMatrix (↥J)),
    (∀ i j : ↥J, N i j = M i.val j.val) → Positive N

/-- The locally spherical case, including infinite diagrams
and with no restriction on finite edge labels. -/
theorem Spherical.complete (h : Spherical M) :
    ∃ L : CompleteLattice (Biclosed M), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  exact arbitrary_local I M fun J N eq => finite_positive (h J N eq).finite

theorem Spherical.of_forms (h : ∀ (J : Finset I) (t : ↥J → ℝ), t ≠ 0 →
    0 < ∑ i : ↥J, t i * ∑ j : ↥J, cartan M i.val j.val * t j) :
    Spherical M := by
  intro J N e t _ ht
  let _ : DecidableEq (↥J) := fun _ _ => Classical.propDecidable _
  have tn : t ≠ 0 := by rintro rfl; simp at ht
  have eq (i j : ↥J) : cartan M i.val j.val = 2 * cEntry N i j := by
    have d := entry N i j
    rw [← d]
    unfold cartan
    rw [e,M.symmetric j.val i.val]
  have sq : (∑ i : ↥J, t i * ∑ j : ↥J, cartan M i.val j.val * t j) =
      2 * bilinForm N t t := by
    unfold bilinForm bilin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm]
    apply congrArg (t i * ·)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [eq,mul_assoc]
  exact pos_of_mul_pos_right (sq ▸ h J t tn : 0 < 2 * bilinForm N t t) (by norm_num)

theorem positive_definite (h : ∀ (J : Finset I) (t : ↥J → ℝ), t ≠ 0 →
    0 < ∑ i : ↥J, t i * ∑ j : ↥J, cartan M i.val j.val * t j) :
    ∃ L : CompleteLattice (Biclosed M), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L :=
  (Spherical.of_forms h).complete

end
end Positive227
end

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1.H2 := by
  intro I M h
  exact Positive227.positive_definite h
