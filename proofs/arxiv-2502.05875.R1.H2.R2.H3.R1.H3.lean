import OMAReductions.R_arxiv_2502_05875_R1_H2_R2_H3_R1

/-!
# A finite obstruction to covers changing more than one root

Compactness of the space of binary labels first forces agreement at
the two marked roots in some finite window. Cutting by a functional
and breaking ties using one endpoint forces its two signs to agree,
including zeros. The independent researcher's separation argument
then gives a finite conic alternative, and two-root closure rules out
one or two summands. The window and the entire argument are valid
for index sets of arbitrary cardinality.
-/

section
/-! A weak linear cut can be resolved on its zero set by any fixed biclosed
label. Neither a limiting functional nor a metric on functionals is needed. -/
open OMA.S_arxiv_2502_05875
open scoped Classical
namespace Threshold229

variable {I : Type} {G R P X : Set (RootSpace I)}

theorem resolve_half (sub : G ⊆ R) (nz : 0 ∉ G) (cl : ClosedInRoots R X)
    (g : RootSpace I →ₗ[ℝ] ℝ)
    (pos : ∀ u ∈ P, 0 ≤ g u)
    (inside : ∀ u ∈ P, g u = 0 → u ∈ X)
    (side : ∀ u ∈ G, 0 < g u → u ∈ P)
    (tie : ∀ u ∈ G, g u = 0 → u ∈ X → u ∈ P) : ClosedInRoots G P := by
  intro u v i j s t l r m
  have eq : g (s • u + t • v) = s * g u + t * g v := by
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have p := mul_nonneg l (pos _ i)
  have q := mul_nonneg r (pos _ j)
  rcases (add_nonneg p q).eq_or_lt with h|h
  · have z := (add_eq_zero_iff_of_nonneg p q).mp h.symm
    apply tie _ m (eq.trans h.symm)
    rcases (mul_eq_zero.mp z.1) with a|a
    · subst s
      rcases (mul_eq_zero.mp z.2) with b|b
      · subst t
        simp only [zero_smul,add_zero] at m
        exact (nz m).elim
      have k := inside v j b
      simpa only [zero_smul] using cl v v k k 0 t l r (by simpa only [zero_smul] using sub m)
    have k := inside u i a
    rcases (mul_eq_zero.mp z.2) with b|b
    · subst t
      simpa only [zero_smul] using cl u u k k s 0 l r (by simpa only [zero_smul] using sub m)
    exact cl u v k (inside _ j b) s t l r (sub m)
  exact side _ m (eq.symm ▸ h)

theorem local_cross (sub : G ⊆ R) (nz : 0 ∉ G)
    {X Y : Set (RootSpace I)} (xy : X ⊆ Y)
    (xc : ClosedInRoots R X) (xn : ClosedInRoots R (R \ X))
    (g : RootSpace I →ₗ[ℝ] ℝ)
    (pos : ∀ u ∈ X ∩ G, 0 ≤ g u)
    (neg : ∀ u ∈ G \ Y, g u ≤ 0)
    {a b : RootSpace I} (ma : a ∈ G) (nb : b ∉ X)
    (la : 0 < g a) (lb : g b ≤ 0) :
    ∃ Z : Set (RootSpace I), Z ⊆ G ∧ ClosedInRoots G Z ∧ ClosedInRoots G (G \ Z) ∧
        X ∩ G ⊆ Z ∧ Z ⊆ Y ∧ a ∈ Z ∧ b ∉ Z := by
  let Z := {v ∈ G | 0 < g v ∨ g v = 0 ∧ v ∈ X}
  have z : ClosedInRoots G Z := by
    refine resolve_half sub nz xc g ?_ ?_ (fun _ m e => ⟨m,.inl e⟩)
      (fun _ m e n => ⟨m,.inr ⟨e,n⟩⟩)
    · exact fun _ m => m.2.elim (fun h => h.le) (fun h => h.1.ge)
    · exact fun _ m e => (m.2.resolve_left (not_lt.mpr e.le)).2
  have c : ClosedInRoots G (G \ Z) := by
    refine resolve_half sub nz xn (-g) ?_ ?_ ?_ ?_
    · rintro u ⟨m,n⟩
      exact neg_nonneg.mpr (le_of_not_gt (fun h => n ⟨m,.inl h⟩))
    · rintro u ⟨m,n⟩ e
      exact ⟨sub m,fun t => n ⟨m,.inr ⟨neg_eq_zero.mp e,t⟩⟩⟩
    · intro u m h
      have p := neg_pos.mp h
      exact ⟨m,fun i => i.2.elim (not_lt.mpr p.le) (fun j => p.ne j.1)⟩
    · intro u m e n
      exact ⟨m,fun i => n.2 (i.2.resolve_left (not_lt.mpr (neg_eq_zero.mp e).le)).2⟩
  refine ⟨Z,fun _ m => m.1,z,c,?_,?_,⟨ma,.inl la⟩,fun i =>
    nb (i.2.resolve_left (not_lt.mpr lb)).2⟩
  · intro u m
    exact ⟨m.2,(pos _ m).eq_or_lt.elim (fun h => .inr ⟨h.symm,m.1⟩) Or.inl⟩
  intro u m
  exact m.2.elim (fun h => by_contra (fun e => (neg u ⟨m.1,e⟩).not_gt h))
    (fun h => xy h.2)

end Threshold229
end

section
/-! Compactness applies to traces, so the resulting finite obstruction works
for every functional, without any bound on its norm or its nonzero values. -/
open OMA.S_arxiv_2502_05875 Filter
open scoped Classical
namespace Threshold229

variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M} {a b : RootSpace I}

theorem finite_lock (cov : x ⋖ y) (i : a ∈ y.val) (j : b ∈ y.val)
    (u : a ∉ x.val) (v : b ∉ x.val) :
    ∃ G : Set (RootSpace I), G.Finite ∧ G ⊆ positiveRoots M ∧ a ∈ G ∧ b ∈ G ∧
      ∀ Z : Set (RootSpace I), Z ⊆ G → ClosedInRoots G Z → ClosedInRoots G (G \ Z) →
        x.val ∩ G ⊆ Z → Z ⊆ y.val → (a ∈ Z ↔ b ∈ Z) := by
  by_contra no
  let J := Finset (RootSpace I)
  let A (t : J) := insert a (insert b ((t : Set _) ∩ positiveRoots M))
  have sub (t) : A t ⊆ positiveRoots M :=
    Set.insert_subset (y.2.1 i) (Set.insert_subset (y.2.1 j) Set.inter_subset_right)
  have one (t) : ∃ Z : Set (RootSpace I), Z ⊆ A t ∧ ClosedInRoots (A t) Z ∧
      ClosedInRoots (A t) (A t \ Z) ∧ x.val ∩ A t ⊆ Z ∧ Z ⊆ y.val ∧ ¬(a ∈ Z ↔ b ∈ Z) := by
    by_contra fail
    apply no
    have f : (A t).Finite :=
      ((t.finite_toSet.inter_of_left (positiveRoots M)).insert b).insert a
    refine ⟨A t,f,sub t,by simp [A],by simp [A],?_⟩
    exact fun Z s p q l r => by_contra (fun n => fail ⟨Z,s,p,q,l,r,n⟩)
  choose Z s h g l r d using one
  let p : Ultrafilter J := Ultrafilter.of atTop
  have large (w) (m : w ∈ positiveRoots M) : ∀ᶠ t in p.toFilter, w ∈ A t := by
    have high : ∀ᶠ t in p.toFilter, ({w} : Finset _) ⊆ t :=
      (eventually_ge_atTop ({w} : Finset _)).filter_mono (Ultrafilter.of_le _)
    exact high.mono (fun t m' => .inr (.inr ⟨m' (Finset.mem_singleton_self _),m⟩))
  let B := {w | ∀ᶠ t in p.toFilter, w ∈ Z t}
  have xB : x.val ⊆ B := fun w m => (large _ (x.2.1 m)).mono (fun t n => l t ⟨m,n⟩)
  have By : B ⊆ y.val := by
    intro w m
    obtain ⟨t,n⟩ := (show ∀ᶠ t in p.toFilter, w ∈ Z t from m).exists
    exact r t n
  have c : ClosedInRoots (positiveRoots M) B := by
    intro z w e f α β α0 β0 m
    change ∀ᶠ t in p.toFilter, _ at e f ⊢
    filter_upwards [e,f,large _ m] with t zt wt mt
    exact h t z w zt wt α β α0 β0 mt
  have e : ClosedInRoots (positiveRoots M) (positiveRoots M \ B) := by
    have out (z) (n : z ∈ positiveRoots M \ B) :
        ∀ᶠ t in p.toFilter, z ∈ A t \ Z t :=
      (large z n.1).and (Ultrafilter.eventually_not.mpr n.2)
    intro z w e f α β α0 β0 m
    refine ⟨m,Ultrafilter.eventually_not.mp ?_⟩
    filter_upwards [out z e,out w f,large _ m] with t zt wt mt
    exact (g t z w zt wt α β α0 β0 mt).2
  let T : Biclosed M := ⟨B,By.trans y.2.1,c,e⟩
  have ag (w) : ∀ᶠ t in p.toFilter, (w ∈ B ↔ w ∈ Z t) := by
    by_cases q : w ∈ B
    · exact (show ∀ᶠ t in p.toFilter, w ∈ Z t from q).mono fun _ m => iff_of_true q m
    have n : ∀ᶠ t in p.toFilter, w ∉ Z t := Ultrafilter.eventually_not.mpr q
    exact n.mono fun _ m => iff_of_false q m
  obtain ⟨t,ta,tb⟩ := ((ag a).and (ag b)).exists
  have n : ¬(a ∈ B ↔ b ∈ B) := fun w => d t (ta.symm.trans (w.trans tb))
  exact cov.2 (c := T) (lt_of_le_not_ge xB fun m =>
      n (iff_of_false (fun k => u (m k)) (fun k => v (m k))))
    (lt_of_le_not_ge By fun m => n (iff_of_true (m i) (m j)))

end Threshold229
end

section
/-! No real linear functional respecting a finite set of signed boundary
labels can even vanish on just one of the two indicated roots. -/
open OMA.S_arxiv_2502_05875
open scoped Classical
namespace Threshold229

variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M} {a b : RootSpace I}

theorem finite_sign (cov : x ⋖ y) (i : a ∈ y.val) (j : b ∈ y.val)
    (u : a ∉ x.val) (v : b ∉ x.val)
    (nx : x.val.Nonempty) (ny : (positiveRoots M \ y.val).Nonempty) :
    ∃ U : Set (RootSpace I), U.Finite ∧
      U ⊆ x.val ∪ (fun z => -z) '' (positiveRoots M \ y.val) ∧
      ∀ g : RootSpace I →ₗ[ℝ] ℝ, (∀ w ∈ U, 0 ≤ g w) →
        (0 < g a ↔ 0 < g b) ∧ (g a < 0 ↔ g b < 0) := by
  obtain ⟨G,f,s,A,B,h⟩ := finite_lock cov i j u v
  have nz : 0 ∉ G := by
    intro q
    obtain ⟨z,m⟩ := nx
    obtain ⟨w,n⟩ := ny
    have d : 0 ∈ x.val := by
      simpa using x.2.2.1 z z m m 0 0 le_rfl le_rfl (by simpa using s q)
    have e : 0 ∈ positiveRoots M \ y.val := by
      simpa using y.2.2.2 w w n n 0 0 le_rfl le_rfl (by simpa using s q)
    exact e.2 (cov.1.le d)
  let U := (x.val ∩ G) ∪ (fun z => -z) '' (G \ y.val)
  refine ⟨U,(f.inter_of_right _).union (f.sdiff.image _),?_,?_⟩
  · rintro w (m|⟨z,p,rfl⟩)
    · exact .inl m.1
    exact .inr ⟨z,⟨s p.1,p.2⟩,rfl⟩
  intro g sg
  have pos : ∀ w ∈ x.val ∩ G, 0 ≤ g w := fun w m => sg w (.inl m)
  have neg : ∀ w ∈ G \ y.val, g w ≤ 0 := by
    intro w m
    have t := sg _ (.inr ⟨w,m,rfl⟩)
    rwa [map_neg,neg_nonneg] at t
  have first {c d : RootSpace I} (mc : c ∈ G) (nd : d ∉ x.val)
      (e : ∀ z : Set (RootSpace I), (a ∈ z ↔ b ∈ z) → (c ∈ z ↔ d ∈ z))
      (l : 0 < g c) : 0 < g d := by
    by_contra! r
    obtain ⟨Z,t,p,q,k,w,j,n⟩ := local_cross s nz cov.1.le x.2.2.1 x.2.2.2 g pos neg mc nd l r
    exact n ((e _ (h Z t p q k w)).mp j)
  have second {c d : RootSpace I} (mc : c ∈ G) (md : d ∈ G) (yd : d ∈ y.val)
      (e : ∀ z : Set (RootSpace I), (a ∈ z ↔ b ∈ z) → (d ∈ z ↔ c ∈ z))
      (l : g c < 0) : g d < 0 := by
    by_contra! r
    have k : positiveRoots M \ y.val ⊆ positiveRoots M \ x.val :=
      fun _ p => ⟨p.1,fun t => p.2 (cov.1.le t)⟩
    have cc : ClosedInRoots (positiveRoots M) (positiveRoots M \ (positiveRoots M \ y.val)) := by
      rw [Set.sdiff_sdiff_cancel_left y.2.1]
      exact y.2.2.1
    have pp : ∀ w ∈ (positiveRoots M \ y.val) ∩ G, 0 ≤ (-g) w :=
      fun w m => neg_nonneg.mpr (neg w ⟨m.2,m.1.2⟩)
    have qq : ∀ w ∈ G \ (positiveRoots M \ x.val), (-g) w ≤ 0 := by
      intro w m
      exact neg_nonpos.mpr (pos w ⟨by_contra (fun t => m.2 ⟨s m.1,t⟩),m.1⟩)
    obtain ⟨Z,t,p,q,o,b',j,n⟩ := local_cross s nz k y.2.2.2 cc (-g) pp qq mc
      (show d ∉ positiveRoots M \ y.val from fun w => w.2 yd) (neg_pos.mpr l) (neg_nonpos.mpr r)
    have low : x.val ∩ G ⊆ G \ Z := fun _ m => ⟨m.2,fun w => (b' w).2 m.1⟩
    have high : G \ Z ⊆ y.val :=
      fun _ m => by_contra (fun w => m.2 (o ⟨⟨s m.1,w⟩,m.1⟩))
    have co : ClosedInRoots G (G \ (G \ Z)) := by rw [Set.sdiff_sdiff_cancel_left t]; exact p
    exact ((e _ (h _ Set.sdiff_subset q co low high)).mp ⟨md,n⟩).2 j
  exact ⟨⟨first A v (fun _ z => z),first B u (fun _ z => z.symm)⟩,
    ⟨second A B j (fun _ z => z.symm),second B A i (fun _ z => z)⟩⟩

end Threshold229
end

section
/-! Any nontrivial conic relation from the finite obstruction must
use at least three different signed roots. The proof uses the common
Cartan norm and closure on the two sides. The separation, finite
alternative and small-support exclusion are by the independent
researcher. -/
open OMA.S_arxiv_2502_05875
open scoped Classical
noncomputable section
namespace Ind229
variable {I : Type} {M : CoxeterMatrix I}

lemma simpleRoot_eq_single {I : Type*} [DecidableEq I] (i : I) :
    simpleRoot i = Finsupp.single i (1 : ℝ) := by
  classical
  unfold simpleRoot
  congr

lemma cartan_diag {I : Type*} (M : CoxeterMatrix I) (i : I) :
    cartan M i i = 2 := by
  unfold cartan
  rw [M.diagonal i]
  simp [Real.cos_pi]

lemma cartan_symm (M : CoxeterMatrix I) (i j : I) :
    cartan M i j = cartan M j i := by
  unfold cartan
  rw [M.symmetric i j]

def cartanForm (M : CoxeterMatrix I) (u v : RootSpace I) : ℝ :=
  u.sum fun i a => v.sum fun j b => a * b * cartan M i j

lemma cartanForm_symm (M : CoxeterMatrix I) (u v : RootSpace I) :
    cartanForm M u v = cartanForm M v u := by
  unfold cartanForm
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun j _ => Finsupp.sum_congr fun i _ => ?_
  rw [cartan_symm]
  ring

lemma cartanForm_zero_left (M : CoxeterMatrix I) (v : RootSpace I) :
    cartanForm M 0 v = 0 := by
  simp [cartanForm]

lemma cartanForm_zero_right (M : CoxeterMatrix I) (u : RootSpace I) :
    cartanForm M u 0 = 0 := by
  rw [cartanForm_symm, cartanForm_zero_left]

lemma cartanForm_add_left (M : CoxeterMatrix I) (u₁ u₂ v : RootSpace I) :
    cartanForm M (u₁ + u₂) v = cartanForm M u₁ v + cartanForm M u₂ v := by
  unfold cartanForm
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun i a₁ a₂ => ?_)
  simp only [Finsupp.sum, add_mul, Finset.sum_add_distrib]

lemma cartanForm_add_right (M : CoxeterMatrix I) (u v₁ v₂ : RootSpace I) :
    cartanForm M u (v₁ + v₂) = cartanForm M u v₁ + cartanForm M u v₂ := by
  rw [cartanForm_symm, cartanForm_add_left, cartanForm_symm M v₁ u, cartanForm_symm M v₂ u]

lemma cartanForm_smul_left (M : CoxeterMatrix I) (c : ℝ) (u v : RootSpace I) :
    cartanForm M (c • u) v = c * cartanForm M u v := by
  unfold cartanForm
  rw [Finsupp.sum_smul_index (fun _ => by simp)]
  simp only [Finsupp.sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

lemma cartanForm_smul_right (M : CoxeterMatrix I) (c : ℝ) (u v : RootSpace I) :
    cartanForm M u (c • v) = c * cartanForm M u v := by
  rw [cartanForm_symm, cartanForm_smul_left, cartanForm_symm]

lemma cartanForm_neg_left (M : CoxeterMatrix I) (u v : RootSpace I) :
    cartanForm M (-u) v = -cartanForm M u v := by
  have h : -u = (-1 : ℝ) • u := by simp
  rw [h, cartanForm_smul_left]
  ring

lemma cartanForm_neg_right (M : CoxeterMatrix I) (u v : RootSpace I) :
    cartanForm M u (-v) = -cartanForm M u v := by
  rw [cartanForm_symm, cartanForm_neg_left, cartanForm_symm]

lemma cartanForm_sub_left (M : CoxeterMatrix I) (u₁ u₂ v : RootSpace I) :
    cartanForm M (u₁ - u₂) v = cartanForm M u₁ v - cartanForm M u₂ v := by
  rw [sub_eq_add_neg, cartanForm_add_left, cartanForm_neg_left, sub_eq_add_neg]

lemma cartanForm_sub_right (M : CoxeterMatrix I) (u v₁ v₂ : RootSpace I) :
    cartanForm M u (v₁ - v₂) = cartanForm M u v₁ - cartanForm M u v₂ := by
  rw [sub_eq_add_neg, cartanForm_add_right, cartanForm_neg_right, sub_eq_add_neg]

lemma cartanForm_simpleRoot_left (M : CoxeterMatrix I) (i : I) (v : RootSpace I) :
    cartanForm M (simpleRoot i) v = v.sum fun j z => z * cartan M j i := by
  unfold cartanForm
  rw [simpleRoot_eq_single, Finsupp.sum_single_index (by simp)]
  refine Finsupp.sum_congr fun j _ => ?_
  rw [cartan_symm]
  ring

lemma cartanForm_simpleRoot_self (M : CoxeterMatrix I) (i : I) :
    cartanForm M (simpleRoot i) (simpleRoot i) = 2 := by
  rw [cartanForm_simpleRoot_left, simpleRoot_eq_single, Finsupp.sum_single_index (by simp),
    one_mul, cartan_diag]

lemma reflect_eq_sub_cartanForm (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    reflect M v i = v - cartanForm M (simpleRoot i) v • simpleRoot i := by
  rw [reflect, cartanForm_simpleRoot_left]

theorem cartanForm_reflect (M : CoxeterMatrix I) (i : I) (u v : RootSpace I) :
    cartanForm M (reflect M u i) (reflect M v i) = cartanForm M u v := by
  rw [reflect_eq_sub_cartanForm, reflect_eq_sub_cartanForm,
    cartanForm_sub_left, cartanForm_sub_right, cartanForm_sub_right,
    cartanForm_smul_left, cartanForm_smul_right, cartanForm_smul_right, cartanForm_smul_left,
    cartanForm_simpleRoot_self, cartanForm_symm M u (simpleRoot i)]
  ring

theorem cartanForm_foldl_reflect (M : CoxeterMatrix I) (w : List I) (u v : RootSpace I) :
    cartanForm M (w.foldl (reflect M) u) (w.foldl (reflect M) v) = cartanForm M u v := by
  induction w generalizing u v with
  | nil => rfl
  | cons i w ih =>
      simp only [List.foldl_cons]
      rw [ih, cartanForm_reflect]

theorem cartanForm_self_of_mem_positiveRoots {v : RootSpace I} (hv : v ∈ positiveRoots M) :
    cartanForm M v v = 2 := by
  obtain ⟨i, w, rfl⟩ := hv.2
  rw [cartanForm_foldl_reflect, cartanForm_simpleRoot_self]

lemma ne_zero_of_mem_positiveRoots {v : RootSpace I} (hv : v ∈ positiveRoots M) : v ≠ 0 := by
  intro h
  have hh := cartanForm_self_of_mem_positiveRoots hv
  rw [h,cartanForm_zero_left] at hh
  norm_num at hh

lemma positiveRoots_smul_eq {u v : RootSpace I}
    (hu : u ∈ positiveRoots M) (hv : v ∈ positiveRoots M)
    {c : ℝ} (hc : 0 < c) (h : c • u = v) : c = 1 ∧ u = v := by
  have hnorm : cartanForm M (c • u) (c • u) = cartanForm M v v := by rw [h]
  rw [cartanForm_smul_left, cartanForm_smul_right,
    cartanForm_self_of_mem_positiveRoots hu, cartanForm_self_of_mem_positiveRoots hv] at hnorm
  have hc1 : c = 1 := by nlinarith
  refine ⟨hc1, ?_⟩
  rw [hc1, one_smul] at h
  exact h

theorem two_sided_proportional {U : Set (RootSpace I)} {a b : RootSpace I}
    (hsame : ∀ g : RootSpace I →ₗ[ℝ] ℝ, (∀ u ∈ U, 0 ≤ g u) →
      (0 < g a ↔ 0 < g b) ∧ (g a < 0 ↔ g b < 0))
    {g_pos g_neg : RootSpace I →ₗ[ℝ] ℝ}
    (hposU : ∀ u ∈ U, 0 ≤ g_pos u) (hposA : 0 < g_pos a)
    (hnegU : ∀ u ∈ U, 0 ≤ g_neg u) (hnegA : g_neg a < 0) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ g : RootSpace I →ₗ[ℝ] ℝ, (∀ u ∈ U, 0 ≤ g u) → g b = lam * g a := by
  have hzero : ∀ g : RootSpace I →ₗ[ℝ] ℝ, (∀ u ∈ U, 0 ≤ g u) → g a = 0 → g b = 0 := by
    intro g hg ha0
    have hs := hsame g hg
    by_contra hnb
    rcases lt_or_gt_of_ne hnb with hlt | hgt
    · linarith [hs.2.mpr hlt]
    · linarith [hs.1.mpr hgt]
  have hposB : 0 < g_pos b := (hsame g_pos hposU).1.mp hposA
  have hnegB : g_neg b < 0 := (hsame g_neg hnegU).2.mp hnegA
  let lam : ℝ := g_pos b / g_pos a
  have hlam_pos : 0 < lam := div_pos hposB hposA
  have hratio_neg : g_neg b = lam * g_neg a := by
    let f : RootSpace I →ₗ[ℝ] ℝ := (-g_neg a) • g_pos + (g_pos a) • g_neg
    have hfU : ∀ u ∈ U, 0 ≤ f u := by
      intro u hu
      simp only [f, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) (hposU u hu))
        (mul_nonneg hposA.le (hnegU u hu))
    have hfA : f a = 0 := by
      simp only [f, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hfB : f b = 0 := hzero f hfU hfA
    simp only [f, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hfB
    dsimp only [lam]
    field_simp [hposA.ne']
    linarith
  refine ⟨lam, hlam_pos, fun g hg => ?_⟩
  rcases lt_trichotomy (g a) 0 with hlt | heq | hgt
  · let f : RootSpace I →ₗ[ℝ] ℝ := (g_pos a) • g + (-g a) • g_pos
    have hfU : ∀ u ∈ U, 0 ≤ f u := by
      intro u hu
      simp only [f, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hposA.le (hg u hu))
        (mul_nonneg (by linarith) (hposU u hu))
    have hfA : f a = 0 := by
      simp only [f, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hfB : f b = 0 := hzero f hfU hfA
    simp only [f, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hfB
    dsimp only [lam]
    field_simp [hposA.ne']
    linarith
  · rw [heq, mul_zero]
    exact hzero g hg heq
  · let f : RootSpace I →ₗ[ℝ] ℝ := (-g_neg a) • g + (g a) • g_neg
    have hfU : ∀ u ∈ U, 0 ≤ f u := by
      intro u hu
      simp only [f, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (by linarith) (hg u hu))
        (mul_nonneg hgt.le (hnegU u hu))
    have hfA : f a = 0 := by
      simp only [f, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hfB : f b = 0 := hzero f hfU hfA
    simp only [f, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hfB
    have hne : g_neg a ≠ 0 := hnegA.ne
    have hstep : (-g_neg a) * g b + g a * (lam * g_neg a) = 0 := by
      rw [← hratio_neg]; exact hfB
    have hfac : (-g_neg a) * (g b - lam * g a) = 0 := by linarith
    have hne' : -g_neg a ≠ 0 := by linarith
    have hsub := (mul_eq_zero.mp hfac).resolve_left hne'
    linarith

theorem two_sided_no_strict_finite {U : Set (RootSpace I)} (hfin : U.Finite)
    {a b : RootSpace I}
    (ma : a ∈ positiveRoots M) (mb : b ∈ positiveRoots M) (hne : a ≠ b)
    (hsame : ∀ g : RootSpace I →ₗ[ℝ] ℝ, (∀ u ∈ U, 0 ≤ g u) →
      (0 < g a ↔ 0 < g b) ∧ (g a < 0 ↔ g b < 0))
    {g_pos g_neg : RootSpace I →ₗ[ℝ] ℝ}
    (hposU : ∀ u ∈ U, 0 ≤ g_pos u) (hposA : 0 < g_pos a)
    (hnegU : ∀ u ∈ U, 0 ≤ g_neg u) (hnegA : g_neg a < 0) :
    ¬ ∃ g₀ : RootSpace I →ₗ[ℝ] ℝ, ∀ u ∈ U, 0 < g₀ u := by
  rintro ⟨g₀, hg₀⟩
  obtain ⟨lam, hlam, hprop⟩ := two_sided_proportional hsame hposU hposA hnegU hnegA
  have hba : b = lam • a := by
    ext i
    let h : RootSpace I →ₗ[ℝ] ℝ := Finsupp.lapply i
    have hg₀U : ∀ u ∈ U, 0 ≤ g₀ u := fun u hu => (hg₀ u hu).le
    have hzero₀ : g₀ b = lam * g₀ a := hprop g₀ hg₀U
    have hex : ∃ ε : ℝ, 0 < ε ∧ ∀ u ∈ U, 0 ≤ (g₀ + ε • h) u := by
      let s := hfin.toFinset
      by_cases hs : s.Nonempty
      · let f : RootSpace I → ℝ := fun u => g₀ u / (|h u| + 1)
        let m : ℝ := s.inf' hs f
        have hm_pos : 0 < m := by
          rw [Finset.lt_inf'_iff]
          intro u hu
          have huU : u ∈ U := hfin.mem_toFinset.mp hu
          exact div_pos (hg₀ u huU) (by positivity)
        refine ⟨m, hm_pos, fun u hu => ?_⟩
        have huS : u ∈ s := hfin.mem_toFinset.mpr hu
        have hm_le : m ≤ f u := Finset.inf'_le f huS
        have hden : 0 < |h u| + 1 := by positivity
        have hmul : m * (|h u| + 1) ≤ g₀ u := (le_div_iff₀ hden).mp hm_le
        have hneg_le : -(m * |h u|) ≤ m * h u := by
          have := neg_abs_le (h u)
          nlinarith [hm_pos]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        nlinarith [hm_pos, abs_nonneg (h u)]
      · refine ⟨1, zero_lt_one, fun u hu => ?_⟩
        exact False.elim (hs ⟨u, hfin.mem_toFinset.mpr hu⟩)
    obtain ⟨ε, hε, hpert⟩ := hex
    have hp := hprop (g₀ + ε • h) hpert
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hp
    have hhb : h b = lam * h a := by nlinarith [hp, hzero₀, hε]
    simpa [h, Finsupp.smul_apply, smul_eq_mul] using hhb
  exact hne (positiveRoots_smul_eq ma mb hlam hba.symm).2

theorem exists_pos_zero_sum_of_no_strict_finite {U : Set (RootSpace I)} (hfin : U.Finite)
    (hno : ¬ ∃ g₀ : RootSpace I →ₗ[ℝ] ℝ, ∀ u ∈ U, 0 < g₀ u) :
    ∃ (s : Finset (RootSpace I)) (w : RootSpace I → ℝ),
      s.Nonempty ∧ (↑s : Set (RootSpace I)) ⊆ U ∧ (∀ u ∈ s, 0 < w u) ∧
      ∑ u ∈ s, w u • u = 0 := by
  let s₀ : Finset (RootSpace I) := hfin.toFinset
  let J : Finset I := s₀.biUnion (fun u => u.support)
  let restrict : RootSpace I →ₗ[ℝ] (↥J → ℝ) :=
    { toFun := fun v j => v j.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmem0 : (0 : ↥J → ℝ) ∈ convexHull ℝ (restrict '' U) := by
    by_contra hnot
    have hcomp : IsCompact (convexHull ℝ (restrict '' U)) :=
      (hfin.image restrict).isCompact_convexHull ℝ
    obtain ⟨f, c, hc0, hcb⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ (restrict '' U)) hcomp.isClosed hnot
    rw [map_zero] at hc0
    refine hno ⟨f.toLinearMap.comp restrict, fun u hu => ?_⟩
    have hru : restrict u ∈ convexHull ℝ (restrict '' U) :=
      subset_convexHull ℝ (restrict '' U) ⟨u, hu, rfl⟩
    exact hc0.trans (hcb _ hru)
  rw [← LinearMap.image_convexHull] at hmem0
  obtain ⟨v, hv, hrv0⟩ := hmem0
  have hs₀_eq : (↑s₀ : Set (RootSpace I)) = U := hfin.coe_toFinset
  rw [← hs₀_eq, Finset.mem_convexHull'] at hv
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hv
  have hv0 : v = 0 := by
    ext i
    by_cases hi : i ∈ J
    · exact congrFun hrv0 ⟨i, hi⟩
    · rw [← hw_eq, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hnot_supp : i ∉ u.support := fun hm =>
        hi (Finset.mem_biUnion.mpr ⟨u, hu, hm⟩)
      rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.notMem_support_iff.mp hnot_supp, mul_zero]
  rw [hv0] at hw_eq
  let s : Finset (RootSpace I) := s₀.filter (fun u => 0 < w u)
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ u ∈ s₀, w u = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have hnot_pos : ¬ 0 < w u := by
        intro hp
        have hm : u ∈ s := Finset.mem_filter.mpr ⟨hu, hp⟩
        rw [hemp] at hm
        exact Finset.notMem_empty u hm
      exact le_antisymm (not_lt.mp hnot_pos) (hw_nn u hu)
    linarith
  have hs_sub : (↑s : Set (RootSpace I)) ⊆ U := by
    intro u hu
    exact hfin.mem_toFinset.mp (Finset.mem_filter.mp hu).1
  have hs_pos : ∀ u ∈ s, 0 < w u := fun u hu => (Finset.mem_filter.mp hu).2
  have hs_sum : ∑ u ∈ s, w u • u = 0 := by
    rw [← hw_eq]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun u hu hnot => ?_
    have hnot_pos : ¬ 0 < w u := fun hp => hnot (Finset.mem_filter.mpr ⟨hu, hp⟩)
    have hwu : w u = 0 := le_antisymm (not_lt.mp hnot_pos) (hw_nn u hu)
    rw [hwu, zero_smul]
  exact ⟨s, w, hs_ne, hs_sub, hs_pos, hs_sum⟩

theorem two_sided_finite_zero_sum {U : Set (RootSpace I)} (hfin : U.Finite)
    {a b : RootSpace I}
    (ma : a ∈ positiveRoots M) (mb : b ∈ positiveRoots M) (hne : a ≠ b)
    (hsame : ∀ g : RootSpace I →ₗ[ℝ] ℝ, (∀ u ∈ U, 0 ≤ g u) →
      (0 < g a ↔ 0 < g b) ∧ (g a < 0 ↔ g b < 0))
    {g_pos g_neg : RootSpace I →ₗ[ℝ] ℝ}
    (hposU : ∀ u ∈ U, 0 ≤ g_pos u) (hposA : 0 < g_pos a)
    (hnegU : ∀ u ∈ U, 0 ≤ g_neg u) (hnegA : g_neg a < 0) :
    ∃ (s : Finset (RootSpace I)) (w : RootSpace I → ℝ),
      s.Nonempty ∧ (↑s : Set (RootSpace I)) ⊆ U ∧ (∀ u ∈ s, 0 < w u) ∧
      ∑ u ∈ s, w u • u = 0 :=
  exists_pos_zero_sum_of_no_strict_finite hfin
    (two_sided_no_strict_finite hfin ma mb hne hsame hposU hposA hnegU hnegA)

private lemma exists_zero_or_cone_of_nonneg_finite {U : Set (RootSpace I)} (hfin : U.Finite)
    {v : RootSpace I} (hv0 : v ≠ 0)
    (hnn : ∀ g : RootSpace I →ₗ[ℝ] ℝ, (∀ u ∈ U, 0 ≤ g u) → 0 ≤ g v) :
    (∃ (s : Finset (RootSpace I)) (w : RootSpace I → ℝ),
        s.Nonempty ∧ (↑s : Set (RootSpace I)) ⊆ U ∧ (∀ u ∈ s, 0 < w u) ∧
        ∑ u ∈ s, w u • u = 0) ∨
    (∃ (s : Finset (RootSpace I)) (w : RootSpace I → ℝ),
        s.Nonempty ∧ (↑s : Set (RootSpace I)) ⊆ U ∧ (∀ u ∈ s, 0 < w u) ∧
        ∑ u ∈ s, w u • u = v) := by
  have hno : ¬ ∃ g₀ : RootSpace I →ₗ[ℝ] ℝ, ∀ u ∈ insert (-v) U, 0 < g₀ u := by
    rintro ⟨g₀, hg₀⟩
    have hv_ge : 0 ≤ g₀ v := hnn g₀ fun u hu => (hg₀ u (Set.mem_insert_of_mem _ hu)).le
    have hnv : 0 < g₀ (-v) := hg₀ (-v) (Set.mem_insert _ _)
    rw [map_neg] at hnv
    linarith
  obtain ⟨s, w, hs_ne, hs_sub, hs_pos, hs_sum⟩ :=
    exists_pos_zero_sum_of_no_strict_finite (hfin.insert (-v)) hno
  by_cases hmv : -v ∈ s
  · let t := s.erase (-v)
    have hc_pos : 0 < w (-v) := hs_pos (-v) hmv
    have hsplit : w (-v) • (-v) + ∑ u ∈ t, w u • u = 0 := by
      simpa [t] using (Finset.add_sum_erase s (fun u => w u • u) hmv).trans hs_sum
    have ht_sub : (↑t : Set (RootSpace I)) ⊆ U := by
      intro u hu
      rcases Finset.mem_erase.mp hu with ⟨hne, hms⟩
      exact (Set.mem_insert_iff.mp (hs_sub hms)).resolve_left hne
    have hsum_v : ∑ u ∈ t, ((w (-v))⁻¹ * w u) • u = v := by
      have h1 : ∑ u ∈ t, w u • u = w (-v) • v := by
        have : -(w (-v) • v) + ∑ u ∈ t, w u • u = 0 := by simpa [smul_neg] using hsplit
        exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact this)
      calc
        ∑ u ∈ t, ((w (-v))⁻¹ * w u) • u
            = (w (-v))⁻¹ • ∑ u ∈ t, w u • u := by
                rw [Finset.smul_sum]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [mul_smul]
        _ = (w (-v))⁻¹ • (w (-v) • v) := by rw [h1]
        _ = v := inv_smul_smul₀ hc_pos.ne' v
    by_cases ht_ne : t.Nonempty
    · right
      exact ⟨t, fun u => (w (-v))⁻¹ * w u, ht_ne, ht_sub,
        fun u hu => mul_pos (inv_pos.mpr hc_pos) (hs_pos u (Finset.mem_of_mem_erase hu)), hsum_v⟩
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at ht_ne
      rw [ht_ne, Finset.sum_empty] at hsum_v
      exact hv0 hsum_v.symm
  · left
    refine ⟨s, w, hs_ne, fun u hu => ?_, hs_pos, hs_sum⟩
    exact (Set.mem_insert_iff.mp (hs_sub hu)).resolve_left (fun h => hmv (h ▸ hu))

theorem finite_cover_obstruction {U : Set (RootSpace I)} (hfin : U.Finite)
    {a b : RootSpace I}
    (ma : a ∈ positiveRoots M) (mb : b ∈ positiveRoots M) (hne : a ≠ b)
    (hsame : ∀ g : RootSpace I →ₗ[ℝ] ℝ, (∀ u ∈ U, 0 ≤ g u) →
      (0 < g a ↔ 0 < g b) ∧ (g a < 0 ↔ g b < 0)) :
    (∃ (s : Finset (RootSpace I)) (w : RootSpace I → ℝ),
        s.Nonempty ∧ (↑s : Set (RootSpace I)) ⊆ U ∧ (∀ u ∈ s, 0 < w u) ∧
        ∑ u ∈ s, w u • u = 0) ∨
    (∃ (s : Finset (RootSpace I)) (w : RootSpace I → ℝ),
        s.Nonempty ∧ (↑s : Set (RootSpace I)) ⊆ U ∧ (∀ u ∈ s, 0 < w u) ∧
        ∑ u ∈ s, w u • u = a) ∨
    (∃ (s : Finset (RootSpace I)) (w : RootSpace I → ℝ),
        s.Nonempty ∧ (↑s : Set (RootSpace I)) ⊆ U ∧ (∀ u ∈ s, 0 < w u) ∧
        ∑ u ∈ s, w u • u = -a) := by
  by_cases hpos : ∃ g_pos : RootSpace I →ₗ[ℝ] ℝ, (∀ u ∈ U, 0 ≤ g_pos u) ∧ 0 < g_pos a
  · by_cases hneg : ∃ g_neg : RootSpace I →ₗ[ℝ] ℝ, (∀ u ∈ U, 0 ≤ g_neg u) ∧ g_neg a < 0
    · obtain ⟨g_pos, hposU, hposA⟩ := hpos
      obtain ⟨g_neg, hnegU, hnegA⟩ := hneg
      exact Or.inl (two_sided_finite_zero_sum hfin ma mb hne hsame hposU hposA hnegU hnegA)
    · have hnn : ∀ g : RootSpace I →ₗ[ℝ] ℝ, (∀ u ∈ U, 0 ≤ g u) → 0 ≤ g a := by
        intro g hg
        by_contra hlt
        exact hneg ⟨g, hg, not_le.mp hlt⟩
      rcases exists_zero_or_cone_of_nonneg_finite hfin (ne_zero_of_mem_positiveRoots ma) hnn with
        h0 | ha
      · exact Or.inl h0
      · exact Or.inr (Or.inl ha)
  · have hnn : ∀ g : RootSpace I →ₗ[ℝ] ℝ, (∀ u ∈ U, 0 ≤ g u) → 0 ≤ g (-a) := by
      intro g hg
      rw [map_neg]
      by_contra hlt
      exact hpos ⟨g, hg, by linarith⟩
    rcases exists_zero_or_cone_of_nonneg_finite hfin (neg_ne_zero.mpr (ne_zero_of_mem_positiveRoots ma)) hnn with
      h0 | hna
    · exact Or.inl h0
    · exact Or.inr (Or.inr hna)

theorem cover_no_one_or_two_term_cone {x y : Biclosed M} (hxy : x.val ⊆ y.val)
    {a : RootSpace I} (ha : a ∈ y.val \ x.val) :
    (∀ u ∈ x.val ∪ (fun z => -z) '' (positiveRoots M \ y.val), ∀ c : ℝ, 0 < c →
      c • u ≠ a ∧ c • u ≠ -a) ∧
    (∀ u₁ ∈ x.val ∪ (fun z => -z) '' (positiveRoots M \ y.val),
     ∀ u₂ ∈ x.val ∪ (fun z => -z) '' (positiveRoots M \ y.val),
     ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
      c₁ • u₁ + c₂ • u₂ ≠ a ∧ c₁ • u₁ + c₂ • u₂ ≠ -a) := by
  have ma : a ∈ positiveRoots M := y.2.1 ha.1
  have hno_pos_sum : ∀ {p q : RootSpace I}, p ∈ positiveRoots M → q ∈ positiveRoots M →
      ∀ s t : ℝ, 0 < s → 0 < t → s • p + t • q ≠ 0 := by
    intro p q hp hq s t hs ht h0
    apply ne_zero_of_mem_positiveRoots hp
    ext i
    have h1 := congrArg (fun v : RootSpace I => v i) h0
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply] at h1
    have hp_nn : 0 ≤ p i := hp.1 i
    have hq_nn : 0 ≤ q i := hq.1 i
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    nlinarith [mul_nonneg hs.le hp_nn, mul_nonneg ht.le hq_nn]
  have hno_pos_sum3 : ∀ {p q r : RootSpace I}, p ∈ positiveRoots M → q ∈ positiveRoots M →
      r ∈ positiveRoots M → ∀ s t u : ℝ, 0 < s → 0 < t → 0 < u →
      s • p + t • q + u • r ≠ 0 := by
    intro p q r hp hq hr s t u hs ht hu h0
    apply ne_zero_of_mem_positiveRoots hp
    ext i
    have h1 := congrArg (fun v : RootSpace I => v i) h0
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply] at h1 ⊢
    nlinarith [mul_nonneg hs.le (hp.1 i), mul_nonneg ht.le (hq.1 i), mul_nonneg hu.le (hr.1 i)]
  constructor
  · intro u hu c hc
    rcases hu with hux | ⟨r, hr, rfl⟩
    · refine ⟨fun heq => ha.2 ?_, fun heq => ?_⟩
      · have h := (positiveRoots_smul_eq (x.2.1 hux) ma hc heq).2
        exact h ▸ hux
      · exact hno_pos_sum ma (x.2.1 hux) 1 c zero_lt_one hc (by rw [one_smul, heq]; abel)
    · refine ⟨fun heq => ?_, fun heq => hr.2 ?_⟩
      · exact hno_pos_sum ma hr.1 1 c zero_lt_one hc
          (by rw [one_smul, ← heq, smul_neg]; abel)
      · have heq' : c • r = a := by
          have : -(c • r) = -a := by simpa [smul_neg] using heq
          exact neg_injective this
        have h := (positiveRoots_smul_eq hr.1 ma hc heq').2
        exact h.symm ▸ ha.1
  · intro u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁ hc₂
    have hmix_pos : ∀ {r₁ r₂ : RootSpace I}, r₁ ∈ x.val → r₂ ∈ positiveRoots M \ y.val →
        ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ → s₁ • r₁ + s₂ • (-r₂) ≠ a := by
      intro r₁ r₂ hr₁ hr₂ s₁ s₂ hs₁ hs₂ heq
      have hcomb : s₁⁻¹ • a + (s₁⁻¹ * s₂) • r₂ = r₁ := by
        have h1 : a + s₂ • r₂ = s₁ • r₁ := by
          rw [← heq, smul_neg]; abel
        calc
          s₁⁻¹ • a + (s₁⁻¹ * s₂) • r₂ = s₁⁻¹ • (a + s₂ • r₂) := by
            rw [smul_add, mul_smul]
          _ = s₁⁻¹ • (s₁ • r₁) := by rw [h1]
          _ = r₁ := inv_smul_smul₀ hs₁.ne' r₁
      have hr₂_nx : r₂ ∉ x.val := fun h => hr₂.2 (hxy h)
      have hres := x.2.2.2 a r₂ ⟨ma, ha.2⟩ ⟨hr₂.1, hr₂_nx⟩ s₁⁻¹ (s₁⁻¹ * s₂)
        (inv_nonneg.mpr hs₁.le) (mul_nonneg (inv_nonneg.mpr hs₁.le) hs₂.le)
        (hcomb.symm ▸ x.2.1 hr₁)
      rw [hcomb] at hres
      exact hres.2 hr₁
    have hmix_neg : ∀ {r₁ r₂ : RootSpace I}, r₁ ∈ x.val → r₂ ∈ positiveRoots M \ y.val →
        ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ → s₁ • r₁ + s₂ • (-r₂) ≠ -a := by
      intro r₁ r₂ hr₁ hr₂ s₁ s₂ hs₁ hs₂ heq
      have hcomb : s₂⁻¹ • a + (s₂⁻¹ * s₁) • r₁ = r₂ := by
        have h1 : a + s₁ • r₁ = s₂ • r₂ := by
          have : -(s₁ • r₁ + s₂ • (-r₂)) = a := by rw [heq, neg_neg]
          rw [← this, smul_neg]; abel
        calc
          s₂⁻¹ • a + (s₂⁻¹ * s₁) • r₁ = s₂⁻¹ • (a + s₁ • r₁) := by
            rw [smul_add, mul_smul]
          _ = s₂⁻¹ • (s₂ • r₂) := by rw [h1]
          _ = r₂ := inv_smul_smul₀ hs₂.ne' r₂
      have hres := y.2.2.1 a r₁ ha.1 (hxy hr₁) s₂⁻¹ (s₂⁻¹ * s₁)
        (inv_nonneg.mpr hs₂.le) (mul_nonneg (inv_nonneg.mpr hs₂.le) hs₁.le)
        (hcomb.symm ▸ hr₂.1)
      rw [hcomb] at hres
      exact hr₂.2 hres
    rcases hu₁ with h1x | ⟨r₁, hr₁, rfl⟩
    · rcases hu₂ with h2x | ⟨r₂, hr₂, rfl⟩
      · refine ⟨fun heq => ha.2 ?_, fun heq => ?_⟩
        · exact heq ▸ x.2.2.1 u₁ u₂ h1x h2x c₁ c₂ hc₁.le hc₂.le (heq.symm ▸ ma)
        · exact hno_pos_sum3 ma (x.2.1 h1x) (x.2.1 h2x) 1 c₁ c₂ zero_lt_one hc₁ hc₂
            (by rw [one_smul, add_assoc, heq]; abel)
      · exact ⟨hmix_pos h1x hr₂ c₁ c₂ hc₁ hc₂, hmix_neg h1x hr₂ c₁ c₂ hc₁ hc₂⟩
    · rcases hu₂ with h2x | ⟨r₂, hr₂, rfl⟩
      · refine ⟨fun heq => hmix_pos h2x hr₁ c₂ c₁ hc₂ hc₁ (by rw [add_comm]; exact heq),
          fun heq => hmix_neg h2x hr₁ c₂ c₁ hc₂ hc₁ (by rw [add_comm]; exact heq)⟩
      · refine ⟨fun heq => ?_, fun heq => ?_⟩
        · exact hno_pos_sum3 ma hr₁.1 hr₂.1 1 c₁ c₂ zero_lt_one hc₁ hc₂
            (by rw [one_smul, add_assoc, ← heq, smul_neg, smul_neg]; abel)
        · have heq' : c₁ • r₁ + c₂ • r₂ = a := by
            have : -(c₁ • r₁ + c₂ • r₂) = -a := by
              rw [← heq, smul_neg, smul_neg]; abel
            exact neg_injective this
          have hres := y.2.2.2 r₁ r₂ hr₁ hr₂ c₁ c₂ hc₁.le hc₂.le (heq'.symm ▸ ma)
          rw [heq'] at hres
          exact hres.2 ha.1

private lemma no_pos_sum_zero {p q : RootSpace I}
    (hp : p ∈ positiveRoots M) (hq : q ∈ positiveRoots M)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s • p + t • q ≠ 0 := by
  intro h0
  apply ne_zero_of_mem_positiveRoots hp
  ext i
  have h1 := congrArg (fun v : RootSpace I => v i) h0
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
    Pi.zero_apply] at h1 ⊢
  nlinarith [mul_nonneg hs.le (hp.1 i), mul_nonneg ht.le (hq.1 i), hp.1 i, hq.1 i]

private lemma no_two_term_zero {x y : Biclosed M} (h : x.val ⊆ y.val)
    {u₁ u₂ : RootSpace I}
    (hu₁ : u₁ ∈ x.val ∪ (fun z => -z) '' (positiveRoots M \ y.val))
    (hu₂ : u₂ ∈ x.val ∪ (fun z => -z) '' (positiveRoots M \ y.val))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    c₁ • u₁ + c₂ • u₂ ≠ 0 := by
  have hmix : ∀ {p q : RootSpace I}, p ∈ x.val → q ∈ positiveRoots M \ y.val →
      ∀ s t : ℝ, 0 < s → 0 < t → s • p + t • (-q) ≠ 0 := by
    intro p q hp hq s t hs ht h0
    have heq : (s / t) • p = q := by
      have h1 : s • p = t • q := by
        have : s • p - t • q = 0 := by simpa [smul_neg, sub_eq_add_neg] using h0
        exact sub_eq_zero.mp this
      rw [div_eq_mul_inv, mul_comm, mul_smul, h1, inv_smul_smul₀ ht.ne']
    have hpeq := (positiveRoots_smul_eq (x.2.1 hp) hq.1 (div_pos hs ht) heq).2
    exact hq.2 (h (hpeq ▸ hp))
  rcases hu₁ with h1x | ⟨r₁, hr₁, rfl⟩
  · rcases hu₂ with h2x | ⟨r₂, hr₂, rfl⟩
    · exact no_pos_sum_zero (x.2.1 h1x) (x.2.1 h2x) hc₁ hc₂
    · exact hmix h1x hr₂ c₁ c₂ hc₁ hc₂
  · rcases hu₂ with h2x | ⟨r₂, hr₂, rfl⟩
    · intro h0; exact hmix h2x hr₁ c₂ c₁ hc₂ hc₁ (by rw [add_comm]; exact h0)
    · intro h0
      apply no_pos_sum_zero hr₁.1 hr₂.1 hc₁ hc₂
      have : -(c₁ • r₁ + c₂ • r₂) = 0 := by
        rw [← h0, smul_neg, smul_neg]; abel
      exact neg_eq_zero.mp this

theorem three_term_min {x y : Biclosed M} (h : x.val ⊆ y.val)
    {a : RootSpace I} (ha : a ∈ y.val \ x.val)
    {s : Finset (RootSpace I)} {w : RootSpace I → ℝ}
    (n : s.Nonempty)
    (sm : (↑s : Set (RootSpace I)) ⊆ x.val ∪ (fun z => -z) '' (positiveRoots M \ y.val))
    (pw : ∀ r ∈ s, 0 < w r)
    (eq : ∑ r ∈ s, w r • r ∈ ({0, a, -a} : Set (RootSpace I))) :
    3 ≤ s.card := by
  by_contra hlt
  have hle2 : s.card ≤ 2 := by omega
  have hpos : 0 < s.card := Finset.Nonempty.card_pos n
  have hcases : s.card = 1 ∨ s.card = 2 := by omega
  have hno := cover_no_one_or_two_term_cone h ha
  rcases hcases with hc1 | hc2
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc1
    rw [Finset.sum_singleton] at eq
    have hu : u ∈ x.val ∪ (fun z => -z) '' (positiveRoots M \ y.val) :=
      sm (Finset.mem_coe.mpr (Finset.mem_singleton_self u))
    have hwu : 0 < w u := pw u (Finset.mem_singleton_self u)
    rcases eq with h0 | ha_eq | hna_eq
    · have hu0 : u = 0 := (smul_eq_zero.mp h0).resolve_left hwu.ne'
      rcases hu with hux | ⟨r, hr, hru⟩
      · exact ne_zero_of_mem_positiveRoots (x.2.1 hux) hu0
      · exact ne_zero_of_mem_positiveRoots hr.1 (neg_eq_zero.mp (hru.trans hu0))
    · exact (hno.1 u hu (w u) hwu).1 ha_eq
    · exact (hno.1 u hu (w u) hwu).2 hna_eq
  · obtain ⟨u₁, u₂, hne, rfl⟩ := Finset.card_eq_two.mp hc2
    rw [Finset.sum_pair hne] at eq
    have hu₁ : u₁ ∈ x.val ∪ (fun z => -z) '' (positiveRoots M \ y.val) :=
      sm (Finset.mem_coe.mpr (Finset.mem_insert_self u₁ {u₂}))
    have hu₂ : u₂ ∈ x.val ∪ (fun z => -z) '' (positiveRoots M \ y.val) :=
      sm (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)))
    have hwu₁ : 0 < w u₁ := pw u₁ (Finset.mem_insert_self u₁ {u₂})
    have hwu₂ : 0 < w u₂ := pw u₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))
    rcases eq with h0 | ha_eq | hna_eq
    · exact no_two_term_zero h hu₁ hu₂ hwu₁ hwu₂ h0
    · exact (hno.2 u₁ hu₁ u₂ hu₂ (w u₁) (w u₂) hwu₁ hwu₂).1 ha_eq
    · exact (hno.2 u₁ hu₁ u₂ hu₂ (w u₁) (w u₂) hwu₁ hwu₂).2 hna_eq

end Ind229
end
end

/-! ### The finite sign and cone conditions hold on the same set. -/

open OMA.S_arxiv_2502_05875

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1_H2_R2_H3_R1.H3 := by
  intro T D x y cov nx ny a i u b j v ne
  obtain ⟨U,fin,sub,same⟩ := Threshold229.finite_sign cov i j u v nx ny
  refine ⟨U,fin,sub,same,?_⟩
  have use_sum {s : Finset (RootSpace T)} {w : RootSpace T → ℝ}
      (n : s.Nonempty) (sm : (↑s : Set (RootSpace T)) ⊆ U)
      (pw : ∀ r ∈ s, 0 < w r) (eq : ∑ r ∈ s, w r • r ∈ ({0, a, -a} : Set (RootSpace T))) :
      ∃ (t : Finset (RootSpace T)) (d : RootSpace T → ℝ),
        3 ≤ t.card ∧ (↑t : Set (RootSpace T)) ⊆ U ∧ (∀ r ∈ t, 0 < d r) ∧
        ∑ r ∈ t, d r • r ∈ ({0, a, -a} : Set (RootSpace T)) :=
    ⟨s,w,Ind229.three_term_min cov.1.le ⟨i,u⟩ n (sm.trans sub) pw eq,sm,pw,eq⟩
  rcases Ind229.finite_cover_obstruction fin (y.2.1 i) (y.2.1 j) ne same with
    ⟨s,w,n,sm,pw,eq⟩ | ⟨s,w,n,sm,pw,eq⟩ | ⟨s,w,n,sm,pw,eq⟩
  all_goals exact use_sum n sm pw (by rw [eq]; simp)
