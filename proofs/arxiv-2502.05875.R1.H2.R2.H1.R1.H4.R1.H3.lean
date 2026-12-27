import OMAReductions.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1

/-!
# Critical pairs of minimal upper bounds

Assume interpolation fails. Maximization, minimization and simple-root
transport give a maximal common lower bound and two minimal extensions
of it by a simple root. They are distinct. A finite maximal lower bound
would have to be greatest. Complementation gives the dual restrictions.

On each of the two differences it suffices to study the spans of pairs.
A total cone agreeing on the required labels can be read with ties broken
by the original label. This would give an improvement unless the signed
roots on the secants generate the entire difference space as a cone.
Positive dependences of fewer than four terms are impossible here, so
the dimension is at least three. A finite positive spanning subset then
gives the claimed simultaneous linear tests.

Joint work of the theoretical and independent researchers with the
computational researcher on earlier supporting lemmas. We use the
standard geometric representation and reproduce the word definitions
of the public statement.
-/

-- RankTwoSetup222
section
noncomputable section
namespace Ind222.RankTwo
abbrev RootSpace (I : Type*) := I →₀ ℝ
def simpleRoot {I : Type*} (i : I) : RootSpace I := by
  classical
  exact Finsupp.single i 1
def cartan {I : Type*} (M : CoxeterMatrix I) (i j : I) : ℝ :=
  if M i j = 0 then -2 else -2 * Real.cos (Real.pi / (M i j : ℝ))
def reflect {I : Type*} (M : CoxeterMatrix I) (v : RootSpace I) (i : I) : RootSpace I :=
  v - (v.sum fun j z => z * cartan M j i) • simpleRoot i
def positiveRoots {I : Type*} (M : CoxeterMatrix I) : Set (RootSpace I) :=
  {v | (∀ i : I, 0 ≤ v i) ∧
    ∃ (i : I) (w : List I), w.foldl (reflect M) (simpleRoot i) = v}
def ClosedInRoots {I : Type*} (R B : Set (RootSpace I)) : Prop :=
  ∀ (u v : RootSpace I), u ∈ B → v ∈ B → ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
    a • u + b • v ∈ R → a • u + b • v ∈ B
abbrev Biclosed {I : Type*} (M : CoxeterMatrix I) :=
  {B : Set (RootSpace I) // B ⊆ positiveRoots M ∧
    ClosedInRoots (positiveRoots M) B ∧
    ClosedInRoots (positiveRoots M) (positiveRoots M \ B)}
def IsSemidistributive (L : Type*) [Lattice L] : Prop :=
  (∀ x y z : L, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
  (∀ x y z : L, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)
def HasSeparatingFiniteQuotients (L : Type*) [CompleteLattice L] : Prop :=
  ∀ x y : L, x ≠ y →
    ∃ (k : ℕ) (F : CompleteLattice (Fin k)),
      letI := F
      ∃ f : CompleteLatticeHom L (Fin k), Function.Surjective f ∧ f x ≠ f y
lemma simpleRoot_eq_single {I : Type*} [DecidableEq I] (i : I) :
    simpleRoot i = Finsupp.single i (1 : ℝ) := by
  classical
  unfold simpleRoot
  congr
lemma simpleRoot_mem_positiveRoots {I : Type*} (M : CoxeterMatrix I) (i : I) :
    simpleRoot i ∈ positiveRoots M := by
  classical
  refine ⟨fun j => ?_, i, [], rfl⟩
  rw [simpleRoot_eq_single, Finsupp.single_apply]
  split_ifs <;> norm_num
lemma cartan_diag {I : Type*} (M : CoxeterMatrix I) (i : I) :
    cartan M i i = 2 := by
  unfold cartan
  rw [M.diagonal i]
  simp [Real.cos_pi]
lemma cartan_eq_zero_of_eq_two {I : Type*} (M : CoxeterMatrix I) {i j : I}
    (h : M i j = 2) : cartan M i j = 0 := by
  unfold cartan
  rw [if_neg (by omega), h]
  simp [Real.cos_pi_div_two]
lemma reflect_involutive {I : Type*} (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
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
lemma reflect_zero {I : Type*} (M : CoxeterMatrix I) (i : I) :
    reflect M 0 i = 0 := by
  simp [reflect]
lemma foldl_reflect_ne_zero {I : Type*} (M : CoxeterMatrix I) :
    ∀ (w : List I) (v : RootSpace I), v ≠ 0 → w.foldl (reflect M) v ≠ 0
  | [], v, hv => hv
  | i :: w, v, hv => by
      refine foldl_reflect_ne_zero M w _ ?_
      intro h0
      apply hv
      have := congrArg (fun u => reflect M u i) h0
      simpa [reflect_involutive, reflect_zero] using this
lemma ne_zero_of_mem_positiveRoots {I : Type*} {M : CoxeterMatrix I}
    {v : RootSpace I} (hv : v ∈ positiveRoots M) : v ≠ 0 := by
  classical
  rcases hv.2 with ⟨i, w, rfl⟩
  refine foldl_reflect_ne_zero M w _ ?_
  intro h0
  have h1 := congrArg (fun u : RootSpace I => u i) h0
  rw [simpleRoot_eq_single, Finsupp.single_eq_same] at h1
  norm_num at h1
private lemma reflTransGen_symm_of_symm {α : Type*} {s : α → α → Prop}
    (hs : ∀ a b, s a b → s b a) {x y : α} (h : Relation.ReflTransGen s x y) :
    Relation.ReflTransGen s y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hs _ _ hbc)).trans ih
private lemma support_reflTransGen_foldl {I : Type*} (M : CoxeterMatrix I) (i₀ : I) :
    ∀ (w : List I) (v : RootSpace I),
      (∀ j, v j ≠ 0 → Relation.ReflTransGen (fun x y : I => M x y ≠ 2) i₀ j) →
      ∀ j, (w.foldl (reflect M) v) j ≠ 0 →
        Relation.ReflTransGen (fun x y : I => M x y ≠ 2) i₀ j
  | [], v, hv, j, hj => hv j hj
  | k :: w, v, hv, j, hj => by
      refine support_reflTransGen_foldl M i₀ w (reflect M v k) ?_ j hj
      intro a ha
      by_cases hva : v a ≠ 0
      · exact hv a hva
      · push Not at hva
        have hak : a = k := by
          by_contra hne
          apply ha
          classical
          simp [reflect, simpleRoot_eq_single, hva, Ne.symm hne]
        subst hak
        have hs0 : (v.sum fun x z => z * cartan M x a) ≠ 0 := by
          intro h0
          apply ha
          simp [reflect, h0, hva]
        have hex : ∃ x ∈ v.support, v x * cartan M x a ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hs0
          exact Finset.sum_eq_zero hall
        rcases hex with ⟨x, hx, hxc⟩
        have hvx : v x ≠ 0 := Finsupp.mem_support_iff.mp hx
        have hc : cartan M x a ≠ 0 := right_ne_zero_of_mul hxc
        have hadj : M x a ≠ 2 := fun h2 => hc (cartan_eq_zero_of_eq_two M h2)
        exact (hv x hvx).tail hadj
theorem support_reflTransGen {I : Type*} (M : CoxeterMatrix I) {v : RootSpace I}
    (hv : v ∈ positiveRoots M) {a b : I} (ha : v a ≠ 0) (hb : v b ≠ 0) :
    Relation.ReflTransGen (fun x y : I => M x y ≠ 2) a b := by
  classical
  rcases hv.2 with ⟨i₀, w, rfl⟩
  have hbase : ∀ j, (simpleRoot i₀) j ≠ 0 →
      Relation.ReflTransGen (fun x y : I => M x y ≠ 2) i₀ j := by
    intro j hj
    have hji : i₀ = j := by
      by_contra hne
      apply hj
      rw [simpleRoot_eq_single, Finsupp.single_apply, if_neg hne]
    subst hji
    exact .refl
  have ha' := support_reflTransGen_foldl M i₀ w (simpleRoot i₀) hbase a ha
  have hb' := support_reflTransGen_foldl M i₀ w (simpleRoot i₀) hbase b hb
  have ha_symm : Relation.ReflTransGen (fun x y : I => M x y ≠ 2) a i₀ :=
    reflTransGen_symm_of_symm (fun x y hxy => by rwa [M.symmetric y x]) ha'
  exact ha_symm.trans hb'
theorem connected_of_full_support {I : Type*} (M : CoxeterMatrix I) {v : RootSpace I}
    (hv : v ∈ positiveRoots M) (hfull : ∀ i : I, v i ≠ 0) :
    ∀ a b : I, Relation.ReflTransGen (fun x y : I => M x y ≠ 2) a b :=
  fun a b => support_reflTransGen M hv (hfull a) (hfull b)
theorem exists_edge_of_full_support_ne {I : Type*} (M : CoxeterMatrix I) {v : RootSpace I}
    (hv : v ∈ positiveRoots M) (hfull : ∀ i : I, v i ≠ 0) {a b : I} (hab : a ≠ b) :
    ∃ i j : I, i ≠ j ∧ M i j ≠ 2 := by
  have hpath := connected_of_full_support M hv hfull a b
  induction hpath with
  | refl => exact False.elim (hab rfl)
  | @tail c d _ hcd ih =>
      by_cases hac : a = c
      · exact ⟨c, d, hac ▸ hab, hcd⟩
      · exact ih hac
def m2Le (a b : Fin 4) : Prop :=
  a = 0 ∨ b = 3 ∨ a = b
def m2Join (a b : Fin 4) : Fin 4 :=
  if a = 0 then b else if b = 0 then a else if a = b then a else 3
def m2Meet (a b : Fin 4) : Fin 4 :=
  if a = 3 then b else if b = 3 then a else if a = b then a else 0
def m2Sup (S : Set (Fin 4)) : Fin 4 := by
  classical
  exact if (3 : Fin 4) ∈ S ∨ ((1 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S) then 3
    else if (1 : Fin 4) ∈ S then 1
    else if (2 : Fin 4) ∈ S then 2
    else 0
def m2Inf (S : Set (Fin 4)) : Fin 4 := by
  classical
  exact if (0 : Fin 4) ∈ S ∨ ((1 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S) then 0
    else if (1 : Fin 4) ∈ S then 1
    else if (2 : Fin 4) ∈ S then 2
    else 3
theorem exists_m2CompleteLattice :
    ∃ F : CompleteLattice (Fin 4),
      (∀ S, @sSup (Fin 4) F.toSupSet S = m2Sup S) ∧
      (∀ S, @sInf (Fin 4) F.toInfSet S = m2Inf S) := by
  classical
  let F : CompleteLattice (Fin 4) :=
    { le := m2Le
      lt := fun a b => m2Le a b ∧ ¬ m2Le b a
      le_refl := fun _ => Or.inr (Or.inr rfl)
      le_trans := fun a b c hab hbc => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [m2Le]
      le_antisymm := fun a b hab hba => by
        fin_cases a <;> fin_cases b <;> simp_all [m2Le]
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      sup := m2Join
      le_sup_left := fun a b => by fin_cases a <;> fin_cases b <;> simp [m2Le, m2Join]
      le_sup_right := fun a b => by fin_cases a <;> fin_cases b <;> simp [m2Le, m2Join]
      sup_le := fun a b c hac hbc => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [m2Le, m2Join]
      inf := m2Meet
      inf_le_left := fun a b => by fin_cases a <;> fin_cases b <;> simp [m2Le, m2Meet]
      inf_le_right := fun a b => by fin_cases a <;> fin_cases b <;> simp [m2Le, m2Meet]
      le_inf := fun a b c hab hac => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [m2Le, m2Meet]
      top := 3
      le_top := fun _ => Or.inr (Or.inl rfl)
      bot := 0
      bot_le := fun _ => Or.inl rfl
      sSup := m2Sup
      isLUB_sSup := fun S => ⟨fun a ha => by
        change m2Le a (m2Sup S)
        unfold m2Sup
        split_ifs with h1 h2 h3
        · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exfalso; exact h1 (Or.inr ⟨h2, ha⟩)
          · exfalso; exact h1 (Or.inl ha)
        · fin_cases a
          · exact Or.inl rfl
          · exfalso; exact h2 ha
          · exact Or.inr (Or.inr rfl)
          · exfalso; exact h1 (Or.inl ha)
        · fin_cases a
          · exact Or.inl rfl
          · exfalso; exact h2 ha
          · exfalso; exact h3 ha
          · exfalso; exact h1 (Or.inl ha),
        fun b hb => by
        change m2Le (m2Sup S) b
        unfold m2Sup
        split_ifs with h1 h2 h3
        · rcases h1 with h3m | ⟨h1m, h2m⟩
          · have h3b : m2Le 3 b := hb h3m
            fin_cases b <;> simp [m2Le] at h3b ⊢
          · have h1b : m2Le 1 b := hb h1m
            have h2b : m2Le 2 b := hb h2m
            fin_cases b <;> simp [m2Le] at h1b h2b ⊢
        · exact hb h2
        · exact hb h3
        · exact Or.inl rfl⟩
      sInf := m2Inf
      isGLB_sInf := fun S => ⟨fun a ha => by
        change m2Le (m2Inf S) a
        unfold m2Inf
        split_ifs with h1 h2 h3
        · exact Or.inl rfl
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exact Or.inr (Or.inr rfl)
          · exfalso; exact h1 (Or.inr ⟨h2, ha⟩)
          · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exfalso; exact h2 ha
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exfalso; exact h2 ha
          · exfalso; exact h3 ha
          · exact Or.inr (Or.inl rfl),
        fun b hb => by
        change m2Le b (m2Inf S)
        unfold m2Inf
        split_ifs with h1 h2 h3
        · rcases h1 with h0m | ⟨h1m, h2m⟩
          · have h0b : m2Le b 0 := hb h0m
            fin_cases b <;> simp [m2Le] at h0b ⊢
          · have h1b : m2Le b 1 := hb h1m
            have h2b : m2Le b 2 := hb h2m
            fin_cases b <;> simp [m2Le] at h1b h2b ⊢
        · exact hb h2
        · exact hb h3
        · exact Or.inr (Or.inl rfl)⟩ }
  exact ⟨F, fun _ => rfl, fun _ => rfl⟩
def n5Le (a b : Fin 5) : Prop :=
  a = 0 ∨ b = 4 ∨ a = b ∨ (a = 1 ∧ b = 2)
def n5Join (a b : Fin 5) : Fin 5 :=
  if a = 0 then b
  else if b = 0 then a
  else if a = b then a
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 2
  else 4
def n5Meet (a b : Fin 5) : Fin 5 :=
  if a = 4 then b
  else if b = 4 then a
  else if a = b then a
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1
  else 0
def n5Sup (S : Set (Fin 5)) : Fin 5 := by
  classical
  exact if (4 : Fin 5) ∈ S ∨ (((1 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S) ∧ (3 : Fin 5) ∈ S) then 4
    else if (3 : Fin 5) ∈ S then 3
    else if (2 : Fin 5) ∈ S then 2
    else if (1 : Fin 5) ∈ S then 1
    else 0
def n5Inf (S : Set (Fin 5)) : Fin 5 := by
  classical
  exact if (0 : Fin 5) ∈ S ∨ (((1 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S) ∧ (3 : Fin 5) ∈ S) then 0
    else if (3 : Fin 5) ∈ S then 3
    else if (1 : Fin 5) ∈ S then 1
    else if (2 : Fin 5) ∈ S then 2
    else 4
theorem exists_n5CompleteLattice :
    ∃ F : CompleteLattice (Fin 5),
      (∀ S, @sSup (Fin 5) F.toSupSet S = n5Sup S) ∧
      (∀ S, @sInf (Fin 5) F.toInfSet S = n5Inf S) := by
  classical
  let F : CompleteLattice (Fin 5) :=
    { le := n5Le
      lt := fun a b => n5Le a b ∧ ¬ n5Le b a
      le_refl := fun _ => Or.inr (Or.inr (Or.inl rfl))
      le_trans := fun a b c hab hbc => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [n5Le]
      le_antisymm := fun a b hab hba => by
        fin_cases a <;> fin_cases b <;> simp_all [n5Le]
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      sup := n5Join
      le_sup_left := fun a b => by fin_cases a <;> fin_cases b <;> simp [n5Le, n5Join]
      le_sup_right := fun a b => by fin_cases a <;> fin_cases b <;> simp [n5Le, n5Join]
      sup_le := fun a b c hac hbc => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [n5Le, n5Join]
      inf := n5Meet
      inf_le_left := fun a b => by fin_cases a <;> fin_cases b <;> simp [n5Le, n5Meet]
      inf_le_right := fun a b => by fin_cases a <;> fin_cases b <;> simp [n5Le, n5Meet]
      le_inf := fun a b c hab hac => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [n5Le, n5Meet]
      top := 4
      le_top := fun _ => Or.inr (Or.inl rfl)
      bot := 0
      bot_le := fun _ => Or.inl rfl
      sSup := n5Sup
      isLUB_sSup := fun S => ⟨fun a ha => by
        change n5Le a (n5Sup S)
        unfold n5Sup
        split_ifs with h1 h2 h3 h4
        · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exact Or.inl rfl
          · exfalso; exact h1 (Or.inr ⟨Or.inl ha, h2⟩)
          · exfalso; exact h1 (Or.inr ⟨Or.inr ha, h2⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exfalso; exact h1 (Or.inl ha)
        · fin_cases a
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exfalso; exact h2 ha
          · exfalso; exact h1 (Or.inl ha)
        · fin_cases a
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exfalso; exact h3 ha
          · exfalso; exact h2 ha
          · exfalso; exact h1 (Or.inl ha)
        · fin_cases a
          · exact Or.inl rfl
          · exfalso; exact h4 ha
          · exfalso; exact h3 ha
          · exfalso; exact h2 ha
          · exfalso; exact h1 (Or.inl ha),
        fun b hb => by
        change n5Le (n5Sup S) b
        unfold n5Sup
        split_ifs with h1 h2 h3 h4
        · rcases h1 with h4m | ⟨h12, h3m⟩
          · have h4b : n5Le 4 b := hb h4m
            fin_cases b <;> simp [n5Le] at h4b ⊢
          · rcases h12 with h1m | h2m
            · have h1b : n5Le 1 b := hb h1m
              have h3b : n5Le 3 b := hb h3m
              fin_cases b <;> simp [n5Le] at h1b h3b ⊢
            · have h2b : n5Le 2 b := hb h2m
              have h3b : n5Le 3 b := hb h3m
              fin_cases b <;> simp [n5Le] at h2b h3b ⊢
        · exact hb h2
        · exact hb h3
        · exact hb h4
        · exact Or.inl rfl⟩
      sInf := n5Inf
      isGLB_sInf := fun S => ⟨fun a ha => by
        change n5Le (n5Inf S) a
        unfold n5Inf
        split_ifs with h1 h2 h3 h4
        · exact Or.inl rfl
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exfalso; exact h1 (Or.inr ⟨Or.inl ha, h2⟩)
          · exfalso; exact h1 (Or.inr ⟨Or.inr ha, h2⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exfalso; exact h2 ha
          · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exfalso; exact h3 ha
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exfalso; exact h2 ha
          · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exfalso; exact h3 ha
          · exfalso; exact h4 ha
          · exfalso; exact h2 ha
          · exact Or.inr (Or.inl rfl),
        fun b hb => by
        change n5Le b (n5Inf S)
        unfold n5Inf
        split_ifs with h1 h2 h3 h4
        · rcases h1 with h0m | ⟨h12, h3m⟩
          · have h0b : n5Le b 0 := hb h0m
            fin_cases b <;> simp [n5Le] at h0b ⊢
          · rcases h12 with h1m | h2m
            · have h1b : n5Le b 1 := hb h1m
              have h3b : n5Le b 3 := hb h3m
              fin_cases b <;> simp [n5Le] at h1b h3b ⊢
            · have h2b : n5Le b 2 := hb h2m
              have h3b : n5Le b 3 := hb h3m
              fin_cases b <;> simp [n5Le] at h2b h3b ⊢
        · exact hb h2
        · exact hb h3
        · exact hb h4
        · exact Or.inr (Or.inl rfl)⟩ }
  exact ⟨F, fun _ => rfl, fun _ => rfl⟩
def botBiclosed {I : Type*} (M : CoxeterMatrix I) : Biclosed M :=
  ⟨∅, Set.empty_subset _, by
    intro u _ hu; exact False.elim hu,
    by
      intro u v _ _ a b _ _ hr
      exact ⟨hr, fun h => h⟩⟩
def topBiclosed {I : Type*} (M : CoxeterMatrix I) : Biclosed M :=
  ⟨positiveRoots M, Set.Subset.rfl, by
    intro _ _ _ _ _ _ _ _ hr; exact hr,
    by
      intro u _ hu; exact False.elim (hu.2 hu.1)⟩
def axisBiclosed {I : Type*} (M : CoxeterMatrix I) (j₀ j₁ : I) (_hjne : j₀ ≠ j₁) : Biclosed M :=
  ⟨{v ∈ positiveRoots M | v j₁ = 0}, fun _ hv => hv.1, by
    intro u v hu hv a b _ _ hr
    refine ⟨hr, ?_⟩
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hu.2, hv.2, mul_zero, add_zero],
    by
      intro u v hu hv a b ha hb hr
      refine ⟨hr, ?_⟩
      intro h0
      have hu1 : 0 < u j₁ := lt_of_le_of_ne (hu.1.1 j₁) (Ne.symm fun h => hu.2 ⟨hu.1, h⟩)
      have hv1 : 0 < v j₁ := lt_of_le_of_ne (hv.1.1 j₁) (Ne.symm fun h => hv.2 ⟨hv.1, h⟩)
      have hsum0 : a * u j₁ + b * v j₁ = 0 := by
        simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h0.2
      have ha0 : a = 0 := by nlinarith
      have hb0 : b = 0 := by nlinarith
      exact ne_zero_of_mem_positiveRoots hr (by simp [ha0, hb0])⟩
lemma axisBiclosed_mem_self {I : Type*} (M : CoxeterMatrix I) (j₀ j₁ : I) (hjne : j₀ ≠ j₁) :
    simpleRoot j₀ ∈ (axisBiclosed M j₀ j₁ hjne).val := by
  classical
  refine ⟨simpleRoot_mem_positiveRoots M j₀, ?_⟩
  rw [simpleRoot_eq_single, Finsupp.single_apply, if_neg hjne]
lemma axisBiclosed_notMem_other {I : Type*} (M : CoxeterMatrix I) (j₀ j₁ : I) (hjne : j₀ ≠ j₁) :
    simpleRoot j₁ ∉ (axisBiclosed M j₀ j₁ hjne).val := by
  classical
  intro h
  have h1 := h.2
  rw [simpleRoot_eq_single, Finsupp.single_eq_same] at h1
  norm_num at h1
end Ind222.RankTwo
end
end

-- LinearRoot222
section
open Ind222.RankTwo
namespace RootWall222
variable {I : Type} {M : CoxeterMatrix I} {i : I} {v u : RootSpace I}
def Away {I : Type} (M : CoxeterMatrix I) : Prop :=
  ∀ (i : I) (v : RootSpace I), v ∈ positiveRoots M → v ≠ simpleRoot i →
    reflect M v i ∈ positiveRoots M
theorem flip_simple (M : CoxeterMatrix I) (i : I) :
    reflect M (simpleRoot i) i = -simpleRoot i := by
  classical
  rw [reflect, simpleRoot_eq_single, Finsupp.sum_single_index (zero_mul _),
    cartan_diag,one_mul]
  module
theorem neg_simple_out (M : CoxeterMatrix I) (i : I) :
    -simpleRoot i ∉ positiveRoots M := by
  classical
  intro h
  have g := h.1 i
  rw [Finsupp.neg_apply,simpleRoot_eq_single,Finsupp.single_eq_same] at g
  norm_num at g
theorem never_simple (hv : v ∈ positiveRoots M) (i : I) :
    reflect M v i ≠ simpleRoot i := by
  intro eq
  have t := congrArg (fun u => reflect M u i) eq
  change reflect M (reflect M v i) i = reflect M (simpleRoot i) i at t
  rw [reflect_involutive,flip_simple] at t
  exact neg_simple_out M i (t ▸ hv)
theorem reflect_pair (M : CoxeterMatrix I) (i : I)
    (u v : RootSpace I) (a b : ℝ) :
    reflect M (a • u + b • v) i = a • reflect M u i + b • reflect M v i := by
  have sm (v : RootSpace I) (a : ℝ) :
      (a • v).sum (fun j z => z * cartan M j i) =
        a • v.sum (fun j z => z * cartan M j i) := by
    rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.smul_sum]
    simp only [smul_eq_mul, mul_assoc]
  unfold reflect
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    sm,sm]
  simp only [smul_eq_mul]
  module
theorem neg_ray_out {a : ℝ} (ha : 0 ≤ a) (M : CoxeterMatrix I) (i : I) :
    a • (-simpleRoot i) ∉ positiveRoots M := by
  classical
  intro h
  have g := h.1 i
  rw [Finsupp.smul_apply,Finsupp.neg_apply,simpleRoot_eq_single,
    Finsupp.single_eq_same,smul_eq_mul] at g
  have z : a = 0 := by linarith
  exact ne_zero_of_mem_positiveRoots h (by rw [z,zero_smul])
def toggle (M : CoxeterMatrix I) (i : I) (X : Set (RootSpace I)) :=
  {v | v ∈ positiveRoots M ∧ (v = simpleRoot i → simpleRoot i ∉ X) ∧
    (v ≠ simpleRoot i → reflect M v i ∈ X)}
theorem toggle_on (M : CoxeterMatrix I) (i : I) (X : Set (RootSpace I)) :
    simpleRoot i ∈ toggle M i X ↔ simpleRoot i ∉ X :=
  ⟨fun h => h.2.1 rfl,fun h => ⟨simpleRoot_mem_positiveRoots M i,
    fun _ => h, fun g => (g rfl).elim⟩⟩
theorem toggle_off (X : Set (RootSpace I)) (hv : v ∈ positiveRoots M)
    (ne : v ≠ simpleRoot i) : v ∈ toggle M i X ↔ reflect M v i ∈ X :=
  ⟨fun h => h.2.2 ne,fun h => ⟨hv,fun e => (ne e).elim, fun _ => h⟩⟩
theorem toggle_compl (a : Away M) (i : I) (X : Set (RootSpace I)) :
    positiveRoots M \ toggle M i X = toggle M i (positiveRoots M \ X) := by
  ext v
  by_cases hv : v ∈ positiveRoots M
  · by_cases ne : v = simpleRoot i
    · subst v
      simp only [Set.mem_sdiff,toggle_on,hv,true_and]
    · simp only [Set.mem_sdiff, toggle_off _ hv ne, hv, a i v hv ne, true_and]
  · exact iff_of_false (fun h => hv h.1) (fun h => hv h.1)
end RootWall222
end

-- Slice159
section
noncomputable section
namespace Hidden159
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def Closed (R A : Set V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a • x + b • y ∈ R → a • x + b • y ∈ A
def Bi (R A : Set V) : Prop :=
  A ⊆ R ∧ Closed R A ∧ Closed R (R \ A)
def ties (R : Set V) (f : V →ₗ[ℝ] ℝ) : Set V := {x | x ∈ R ∧ f x = 0}
def addSide (R : Set V) (f : V →ₗ[ℝ] ℝ) (A : Set V) : Set V :=
  {x | x ∈ R ∧ (0 < f x ∨ x ∈ A)}
variable {R A : Set V} {f : V →ₗ[ℝ] ℝ}
theorem close_side (nz : (0 : V) ∉ R) (sub : A ⊆ ties R f)
    (cl : Closed (ties R f) A) : Closed R (addSide R f A) := by
  intro x hx y hy a b ha hb hr
  have nonneg {z} (hz : z ∈ addSide R f A) : 0 ≤ f z :=
    hz.2.elim le_of_lt (fun h => (sub h).2.ge)
  have nx := nonneg hx
  have ny := nonneg hy
  have lin : f (a • x + b • y) = a * f x + b * f y := by simp
  by_cases pos : 0 < f (a • x + b • y)
  · exact ⟨hr,Or.inl pos⟩
  have z : a * f x + b * f y = 0 :=
    le_antisymm (lin ▸ not_lt.mp pos) (add_nonneg (mul_nonneg ha nx) (mul_nonneg hb ny))
  have ht : a • x + b • y ∈ ties R f := ⟨hr,lin.trans z⟩
  refine ⟨hr,Or.inr ?_⟩
  have X (hp : 0 < a) : x ∈ A :=
    hx.2.resolve_left (fun h => (add_pos_of_pos_of_nonneg (mul_pos hp h) (mul_nonneg hb ny)).ne' z)
  have Y (hp : 0 < b) : y ∈ A :=
    hy.2.resolve_left (fun h => (add_pos_of_nonneg_of_pos (mul_nonneg ha nx) (mul_pos hp h)).ne' z)
  rcases ha.eq_or_lt with rfl|pa
  · rcases hb.eq_or_lt with rfl|pb
    · exact (nz (by simpa using hr)).elim
    · simpa only [zero_smul,zero_add] using
        cl y (Y pb) y (Y pb) 0 b le_rfl hb (by simpa only [zero_smul,zero_add] using ht)
  · rcases hb.eq_or_lt with rfl|pb
    · simpa only [zero_smul,add_zero] using
        cl x (X pa) x (X pa) a 0 ha le_rfl (by simpa only [zero_smul,add_zero] using ht)
    exact cl x (X pa) y (Y pb) a b ha hb ht
theorem bi_side (nz : (0 : V) ∉ R) (h : Bi (ties R f) A) : Bi R (addSide R f A) := by
  refine ⟨fun _ hx => hx.1,close_side nz h.1 h.2.1,?_⟩
  have e : R \ addSide R f A = addSide R (-f) (ties R f \ A) := by
    ext x
    simp only [addSide,ties,Set.mem_sdiff,Set.mem_ofPred_eq,LinearMap.neg_apply,neg_pos]
    have k (ha : x ∈ A) := (h.1 ha).2
    constructor
    · rintro ⟨hr,hn⟩
      rcases lt_or_eq_of_le (not_lt.mp (fun hp => hn ⟨hr,Or.inl hp⟩)) with hn'|hz
      · exact ⟨hr,Or.inl hn'⟩
      exact ⟨hr,Or.inr ⟨⟨hr,hz⟩,fun ha => hn ⟨hr,Or.inr ha⟩⟩⟩
    · rintro ⟨hr,hx⟩
      refine ⟨hr,fun hh => ?_⟩
      rcases hx with hn|⟨⟨-,hz⟩,hna⟩
      · exact hh.2.elim (not_lt.mpr hn.le) (fun ha => hn.ne (k ha))
      exact hh.2.elim (not_lt.mpr hz.le) hna
  rw [e]
  apply close_side nz
  · intro x hx
    exact ⟨hx.1.1,by simp [hx.1.2]⟩
  · have et : ties R (-f) = ties R f := by ext; simp [ties]
    rw [et]
    exact h.2.2
theorem restrict_bi {T : Set V} (ts : T ⊆ R) (h : Bi R A) : Bi T (T ∩ A) := by
  refine ⟨Set.inter_subset_left,?_,?_⟩
  · exact fun x hx y hy a b ha hb ht => ⟨ht,h.2.1 x hx.2 y hy.2 a b ha hb (ts ht)⟩
  intro x hx y hy a b ha hb ht
  have cx : x ∈ R \ A := ⟨ts hx.1,fun H => hx.2 ⟨hx.1,H⟩⟩
  have cy : y ∈ R \ A := ⟨ts hy.1,fun H => hy.2 ⟨hy.1,H⟩⟩
  exact ⟨ht,fun m => (h.2.2 x cx y cy a b ha hb (ts ht)).2 m.2⟩
end Hidden159
end
end

-- Window159
section
noncomputable section
namespace Hidden159
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def core (R : Set V) (f g : V →ₗ[ℝ] ℝ) : Set V := ties (ties R f) g
def front (R : Set V) (f g : V →ₗ[ℝ] ℝ) : Set V :=
  addSide R f (addSide (ties R f) g ∅)
variable {R A T H : Set V} {f g : V →ₗ[ℝ] ℝ}
theorem mem_front {p : V} :
    p ∈ front R f g ↔ p ∈ R ∧ (0 < f p ∨ (f p = 0 ∧ 0 < g p)) := by
  simp only [front,addSide,ties,Set.mem_ofPred_eq,Set.notMem_empty,or_false]
  constructor
  · rintro ⟨h,hp|⟨⟨-,hf⟩,hg⟩⟩
    · exact ⟨h,Or.inl hp⟩
    exact ⟨h,Or.inr ⟨hf,hg⟩⟩
  rintro ⟨h,hp|⟨hf,hg⟩⟩
  · exact ⟨h,Or.inl hp⟩
  exact ⟨h,Or.inr ⟨⟨h,hf⟩,hg⟩⟩
theorem not_front {p : V} (hp : p ∈ core R f g) : p ∉ front R f g := by
  rw [mem_front]
  exact fun h => h.2.elim (not_lt.mpr hp.1.2.le) (fun k => (not_lt.mpr hp.2.le) k.2)
theorem refine_core (nz : (0 : V) ∉ R) (h : Bi (core R f g) A) :
    Bi R (front R f g ∪ A) := by
  have nzt : (0 : V) ∉ ties R f := fun hh => nz hh.1
  have e : front R f g ∪ A = addSide R f (addSide (ties R f) g A) := by
    ext x
    constructor
    · rintro (hp|ha)
      · exact ⟨hp.1,hp.2.imp_right fun h' => ⟨h'.1,h'.2.imp_right (fun k => k.elim)⟩⟩
      exact ⟨(h.1 ha).1.1,Or.inr ⟨(h.1 ha).1,Or.inr ha⟩⟩
    rintro ⟨hr,hp|⟨ht,hg|ha⟩⟩
    · exact Or.inl ⟨hr,Or.inl hp⟩
    · exact Or.inl ⟨hr,Or.inr ⟨ht,Or.inl hg⟩⟩
    exact Or.inr ha
  rw [e]
  exact bi_side nz (bi_side nzt h)
variable {U : V ≃ₗ[ℝ] V}
theorem image_mem (U : V ≃ₗ[ℝ] V) {z : V} {D : Set V} :
    U z ∈ U '' D ↔ z ∈ D := by
  constructor
  · rintro ⟨x,hx,e⟩
    rwa [← U.injective e]
  exact fun hz => ⟨z,hz,rfl⟩
theorem transfer_closed (e : ∀ x, x ∈ H ↔ U x ∈ T) (cl : Closed H A) :
    Closed T (U '' A) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb h
  have eq : U (a • x + b • y) = a • U x + b • U y := by simp
  exact ⟨_,cl x hx y hy a b ha hb ((e _).mpr (eq ▸ h : U (a • x + b • y) ∈ T)),eq⟩
theorem transfer (e : ∀ x, x ∈ H ↔ U x ∈ T) (h : Bi H A) : Bi T (U '' A) := by
  have eq : T \ U '' A = U '' (H \ A) := by
    ext y
    obtain ⟨x,rfl⟩ := U.surjective y
    simp only [Set.mem_sdiff,image_mem U,e x]
  refine ⟨?_,transfer_closed e h.2.1,eq.symm ▸ transfer_closed e h.2.2⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (e x).mp (h.1 hx)
abbrev allBi (H : Set V) := {A : Set V // Bi H A}
abbrev window (R : Set V) (f g : V →ₗ[ℝ] ℝ) :=
  {A : Set V // Bi R A ∧ front R f g ⊆ A ∧ A ⊆ front R f g ∪ core R f g}
theorem mem_pull (e : ∀ x, x ∈ H ↔ U x ∈ core R f g)
    (h : Bi R A) : Bi H (H ∩ U ⁻¹' A) := by
  have e' : ∀ y, y ∈ core R f g ↔ U.symm y ∈ H := by
    intro y
    rw [e,U.apply_symm_apply]
  have s : core R f g ⊆ R := fun _ h => h.1.1
  have q := transfer e' (restrict_bi s h)
  have he : U.symm '' (core R f g ∩ A) = H ∩ U ⁻¹' A := by
    ext x
    rw [← U.symm_apply_apply x, image_mem U.symm,
      U.symm_apply_apply]
    exact and_congr (e x).symm Iff.rfl
  rwa [he] at q
end Hidden159
end
end

-- Iso159
section
noncomputable section
namespace Hidden159
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {H R : Set V} {U : V ≃ₗ[ℝ] V} {f g : V →ₗ[ℝ] ℝ}
theorem mem_lift (e : ∀ x, x ∈ H ↔ U x ∈ core R f g)
    {A : Set V} {x : V} (hx : x ∈ H) :
    U x ∈ front R f g ∪ U '' A ↔ x ∈ A :=
  (or_iff_right (not_front ((e _).mp hx))).trans (image_mem U)
def realize (nz : (0 : V) ∉ R) (e : ∀ x, x ∈ H ↔ U x ∈ core R f g)
    (A : allBi H) : window R f g :=
  ⟨front R f g ∪ U '' A.val,refine_core nz (transfer e A.property),Set.subset_union_left,
    Set.union_subset_union (Set.Subset.refl _) (transfer e A.property).1⟩
def intervalIso (nz : (0 : V) ∉ R) (e : ∀ x, x ∈ H ↔ U x ∈ core R f g) :
    allBi H ≃o window R f g where
  toFun := realize nz e
  invFun A := ⟨_,mem_pull e A.property.1⟩
  left_inv := by
    intro A
    apply Subtype.ext
    ext x
    change x ∈ H ∩ U ⁻¹' (front R f g ∪ U '' A.val) ↔ x ∈ A.val
    exact ⟨fun h => (mem_lift e h.1).mp h.2,fun ha =>
      ⟨A.property.1 ha,(mem_lift e (A.property.1 ha)).mpr ha⟩⟩
  right_inv := by
    intro A
    apply Subtype.ext
    ext y
    change y ∈ front R f g ∪ U '' (H ∩ U ⁻¹' A.val) ↔ y ∈ A.val
    constructor
    · rintro (hp|⟨x,hx,rfl⟩)
      · exact A.property.2.1 hp
      exact hx.2
    intro hy
    rcases A.property.2.2 hy with hp|ht
    · exact Or.inl hp
    obtain ⟨x,rfl⟩ := U.surjective y
    exact Or.inr ⟨x,⟨(e x).mpr ht,hy⟩,rfl⟩
  map_rel_iff' := by
    intro A B
    change (front R f g ∪ U '' A.val ⊆ front R f g ∪ U '' B.val) ↔ A.val ⊆ B.val
    constructor
    · intro hab x hx
      exact (mem_lift e (A.property.1 hx)).mp (hab (Or.inr ⟨x,hx,rfl⟩))
    exact fun h => Set.union_subset_union (Set.Subset.refl _) (Set.image_mono h)
theorem hidden {I : Set V}
    (protect : ∀ p ∈ I, p ∈ core R f g →
      (∃ x ∈ I, x ∈ front R f g) ∧ (∃ y ∈ I, y ∉ front R f g ∪ core R f g))
    (A B : window R f g) :
    (I ⊆ A.val ↔ I ⊆ B.val) ∧ (I ⊆ R \ A.val ↔ I ⊆ R \ B.val) := by
  have pos (X Y : window R f g) (h : I ⊆ X.val) : I ⊆ Y.val := by
    intro p hp
    rcases X.property.2.2 (h hp) with hf|ht
    · exact Y.property.2.1 hf
    obtain ⟨y,hy,hn⟩ := (protect p hp ht).2
    exact (hn (X.property.2.2 (h hy))).elim
  have neg (X Y : window R f g) (h : I ⊆ R \ X.val) : I ⊆ R \ Y.val := by
    intro p hp
    refine ⟨(h hp).1,fun hy => ?_⟩
    rcases Y.property.2.2 hy with hf|ht
    · exact (h hp).2 (X.property.2.1 hf)
    obtain ⟨x,hx,he⟩ := (protect p hp ht).1
    exact (h hx).2 (X.property.2.1 he)
  exact ⟨⟨pos A B,pos B A⟩,⟨neg A B,neg B A⟩⟩
end Hidden159
end
end

-- TitsExchange159
section
noncomputable section
namespace TitsExchange159
open CoxeterSystem Finset
open scoped Classical
section TitsRep
variable {B : Type*} [Fintype B]
def cEntry (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if i = j then 1
  else if M i j = 0 then -1
  else -Real.cos (Real.pi / (M i j : ℝ))
omit [Fintype B] in
lemma cEntry_self (M : CoxeterMatrix B) (i : B) : cEntry M i i = 1 := by
  simp [cEntry]
omit [Fintype B] in
lemma cEntry_symm (M : CoxeterMatrix B) (i j : B) : cEntry M i j = cEntry M j i := by
  unfold cEntry
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', M.symmetric i j]
def bilin (M : CoxeterMatrix B) (i : B) (v : B → ℝ) : ℝ :=
  ∑ j : B, cEntry M i j * v j
lemma bilin_add (M : CoxeterMatrix B) (i : B) (v w : B → ℝ) :
    bilin M i (v + w) = bilin M i v + bilin M i w := by
  simp [bilin, mul_add, Finset.sum_add_distrib]
lemma bilin_smul (M : CoxeterMatrix B) (i : B) (a : ℝ) (v : B → ℝ) :
    bilin M i (a • v) = a * bilin M i v := by
  simp only [bilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
lemma bilin_single (M : CoxeterMatrix B) (i j : B) :
    bilin M i (Pi.single j (1 : ℝ)) = cEntry M i j := by
  simp [bilin, Pi.single_apply]
def sRefl (M : CoxeterMatrix B) (i : B) : Module.End ℝ (B → ℝ) where
  toFun v := v - (2 * bilin M i v) • Pi.single i (1 : ℝ)
  map_add' v w := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bilin_add]
    ring
  map_smul' a v := by
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, bilin_smul]
    ring
lemma sRefl_apply (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    sRefl M i v = v - (2 * bilin M i v) • Pi.single i (1 : ℝ) := rfl
lemma bilin_sRefl (M : CoxeterMatrix B) (i j : B) (v : B → ℝ) :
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
lemma bilin_sRefl_self (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    bilin M i (sRefl M i v) = -bilin M i v := by
  rw [bilin_sRefl, cEntry_self]
  ring
lemma sRefl_mul_self (M : CoxeterMatrix B) (i : B) :
    sRefl M i * sRefl M i = 1 := by
  apply LinearMap.ext; intro v; ext k
  change sRefl M i (sRefl M i v) k = v k
  rw [sRefl_apply, bilin_sRefl_self, sRefl_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring
def chebS (θ : ℝ) (r : ℤ) : ℝ :=
  Real.sin ((r : ℝ) * θ) / Real.sin θ
lemma chebS_rec (θ : ℝ) (hsin : Real.sin θ ≠ 0) (r : ℤ) :
    chebS θ (r + 1) + chebS θ (r - 1) = 2 * Real.cos θ * chebS θ r := by
  unfold chebS
  field_simp [hsin]
  have h1 : ((r + 1 : ℤ) : ℝ) * θ = (r : ℝ) * θ + θ := by push_cast; ring
  have h2 : θ * ((r - 1 : ℤ) : ℝ) = (r : ℝ) * θ - θ := by push_cast; ring
  have h3 : θ * (r : ℝ) = (r : ℝ) * θ := by ring
  rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
  ring
lemma chebS_zero (θ : ℝ) : chebS θ 0 = 0 := by simp [chebS]
lemma chebS_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ 1 = 1 := by
  simp [chebS, hsin]
lemma chebS_neg_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ (-1) = -1 := by
  simp [chebS, hsin]
omit [Fintype B] in
lemma coxeter_two_le (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) :
    2 ≤ M i j := by
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  omega
lemma bilin_pow_sRefl_mul (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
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
lemma sRefl_mul_pow_eq_one (M : CoxeterMatrix B) (i j : B) :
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
def titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : W →* Module.End ℝ (B → ℝ) :=
  cs.lift ⟨sRefl M, fun i j => sRefl_mul_pow_eq_one M i j⟩
lemma titsRep_simple {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    titsRep cs (cs.simple i) = sRefl M i :=
  cs.lift_apply_simple _ i
def IsPosVec (v : B → ℝ) : Prop :=
  (∀ k : B, 0 ≤ v k) ∧ v ≠ 0
omit [Fintype B] in
lemma isPosVec_single (i : B) : IsPosVec (Pi.single i (1 : ℝ)) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h : k = i <;> simp [h]
  · intro h0
    have := congrFun h0 i
    simp at this
omit [Fintype B] in
lemma isPosVec_add_smul {u v : B → ℝ} (hu : IsPosVec u) (hv : IsPosVec v)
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
lemma titsRep_alternatingWord_pos {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) {k : ℕ}
    (hk : M i j = 0 ∨ k < M i j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b) ∧
      titsRep cs (cs.wordProd (alternatingWord i j k)) (Pi.single i 1) =
        a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) := by
  by_cases hm : M i j = 0
  ·
    have hcij : cEntry M i j = -1 := by simp [cEntry, hij, hm]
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
  ·
    have hkm : k < M i j := hk.resolve_left hm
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
omit [Fintype B] in
lemma peel_dihedral {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (w : W)
    (hni : ¬ cs.IsRightDescent w i) :
    ∃ (u : W) (k : ℕ),
      w = u * cs.wordProd (alternatingWord i j k) ∧
      cs.length w = cs.length u + k ∧
      ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
      (M i j = 0 ∨ k < M i j) := by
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
theorem titsRep_pos_of_not_isRightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) (hni : ¬ cs.IsRightDescent w i) :
    IsPosVec (titsRep cs w (Pi.single i 1)) := by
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
theorem titsRep_injective {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : Function.Injective (titsRep cs) := by
  intro w₁ w₂ h
  suffices hker : ∀ w : W, titsRep cs w = 1 → w = 1 by
    have h1 : titsRep cs (w₁ * w₂⁻¹) = 1 := by
      rw [map_mul, h]
      have : titsRep cs w₂ * titsRep cs w₂⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      exact this
    exact eq_of_mul_inv_eq_one (hker _ h1)
  intro w hw
  by_contra hw1
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
  set w' := w * cs.simple i
  have hni' : ¬ cs.IsRightDescent w' i :=
    (cs.isRightDescent_iff_not_isRightDescent_mul).mp hi
  have hpos := titsRep_pos_of_not_isRightDescent cs w' i hni'
  have hneg : titsRep cs w' (Pi.single i 1) = -(Pi.single i (1 : ℝ)) := by
    have h1 : titsRep cs w' = titsRep cs w * sRefl M i := by
      rw [show w' = w * cs.simple i from rfl, map_mul, titsRep_simple]
    rw [h1, hw, one_mul, sRefl_apply, bilin_single, cEntry_self]
    ext k; simp [Pi.single_apply]; split_ifs <;> ring
  rw [hneg] at hpos
  have hi_nonneg := hpos.1 i
  simp at hi_nonneg
  linarith
def IsNegVec (v : B → ℝ) : Prop :=
  IsPosVec (-v)
lemma eq_smul_single_of_pos_of_sRefl_neg (M : CoxeterMatrix B) {a : B} {v : B → ℝ}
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
lemma sRefl_single_self (M : CoxeterMatrix B) (b : B) :
    sRefl M b (Pi.single b (1 : ℝ)) = -(Pi.single b (1 : ℝ)) := by
  rw [sRefl_apply, bilin_single, cEntry_self]
  ext k; simp [Pi.single_apply]; split_ifs <;> ring
lemma titsRep_root_pos_or_neg {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (u : W) (b : B) :
    IsPosVec (titsRep cs u (Pi.single b 1)) ∨ IsNegVec (titsRep cs u (Pi.single b 1)) := by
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
lemma eq_conj_of_titsRep_smul {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {u w : W} {b a : B} {c : ℝ} (_hc : c ≠ 0)
    (heq : titsRep cs w (Pi.single a 1) = c • titsRep cs u (Pi.single b 1)) :
    w * cs.simple a * w⁻¹ = u * cs.simple b * u⁻¹ := by
  set z := u⁻¹ * w
  have hz : titsRep cs z (Pi.single a 1) = c • Pi.single b (1 : ℝ) := by
    have hmul : titsRep cs u (titsRep cs z (Pi.single a 1)) =
        titsRep cs u (c • Pi.single b (1 : ℝ)) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_smul, heq]
    have h1 := congrArg (titsRep cs u⁻¹) hmul
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
    exact h1
  have hB_sRefl : ∀ (k : B) (v y : B → ℝ),
      (∑ i : B, sRefl M k v i * bilin M i (sRefl M k y)) =
      ∑ i : B, v i * bilin M i y := by
    intro k v y
    have h1 : ∀ i, sRefl M k v i * bilin M i (sRefl M k y) =
        v i * bilin M i y - 2 * cEntry M i k * v i * bilin M k y -
        (if i = k then 2 * bilin M k v * bilin M k y - 4 * cEntry M k k * bilin M k v * bilin M k y else 0) := by
      intro i
      rw [sRefl_apply, bilin_sRefl]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl, if_pos rfl, cEntry_self]; ring
      · rw [if_neg hik, if_neg hik]; ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, cEntry_self]
    have hsum : ∑ i : B, 2 * cEntry M i k * v i * bilin M k y = 2 * bilin M k v * bilin M k y := by
      calc ∑ i : B, 2 * cEntry M i k * v i * bilin M k y
        _ = (∑ i : B, cEntry M k i * v i) * (2 * bilin M k y) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [cEntry_symm]; ring
        _ = 2 * bilin M k v * bilin M k y := by unfold bilin; ring
    rw [hsum]; ring
  have hB_tits : ∀ (x : W) (v y : B → ℝ),
      (∑ i : B, titsRep cs x v i * bilin M i (titsRep cs x y)) =
      ∑ i : B, v i * bilin M i y := by
    intro x
    obtain ⟨ω, rfl⟩ := cs.wordProd_surjective x
    induction ω with
    | nil => simp
    | cons k ω ih =>
      intro v y
      rw [wordProd_cons, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple]
      rw [hB_sRefl, ih]
  have hc2 : c * c = 1 := by
    have h := hB_tits z (Pi.single a 1) (Pi.single a 1)
    rw [hz] at h
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bilin_smul,
      bilin_single, cEntry_self] at h
    linarith
  have hBz : ∀ y : B → ℝ, c * bilin M b (titsRep cs z y) = bilin M a y := by
    intro y
    have h := hB_tits z (Pi.single a 1) y
    rw [hz] at h
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    simpa [one_mul] using h
  have hcomm : titsRep cs (z * cs.simple a) = titsRep cs (cs.simple b * z) := by
    rw [map_mul (titsRep cs) z, map_mul (titsRep cs) (cs.simple b), titsRep_simple, titsRep_simple]
    apply LinearMap.ext; intro y; ext k
    change (titsRep cs z) (sRefl M a y) k = (sRefl M b) ((titsRep cs z) y) k
    rw [sRefl_apply, map_sub, map_smul, hz, sRefl_apply]
    have hb := hBz y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 2 * bilin M a y * (c * (Pi.single b (1 : ℝ) : B → ℝ) k) =
        2 * bilin M b (titsRep cs z y) * (Pi.single b (1 : ℝ) : B → ℝ) k := by
      rw [← hb]; linear_combination 2 * bilin M b (titsRep cs z y) * (Pi.single b (1 : ℝ) : B → ℝ) k * hc2
    linarith
  have hz_eq := titsRep_injective cs hcomm
  have hmul : w * cs.simple a = u * cs.simple b * u⁻¹ * w := by
    have h1 := congrArg (u * ·) hz_eq
    simpa [z, mul_assoc] using h1
  calc w * cs.simple a * w⁻¹ = u * cs.simple b * u⁻¹ * w * w⁻¹ := by rw [hmul]
    _ = u * cs.simple b * u⁻¹ := by group
theorem strong_exchange_left {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (ω : List B) {t : W} (ht : cs.IsLeftInversion (cs.wordProd ω) t) :
    ∃ k : ℕ, ∃ hk : k < ω.length,
      (cs.leftInvSeq ω)[k]'(by simp [hk]) = t ∧
      t * cs.wordProd ω = cs.wordProd (ω.eraseIdx k) := by
  rcases ht with ⟨⟨u, b, rfl⟩, hlt⟩
  have hpos_rep : ∃ u' : W, u' * cs.simple b * u'⁻¹ = u * cs.simple b * u⁻¹ ∧
      IsPosVec (titsRep cs u' (Pi.single b 1)) := by
    by_cases hd : cs.IsRightDescent u b
    · refine ⟨u * cs.simple b, by simp [mul_assoc], ?_⟩
      have hnd : ¬ cs.IsRightDescent (u * cs.simple b) b :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp hd
      exact titsRep_pos_of_not_isRightDescent cs _ b hnd
    · exact ⟨u, rfl, titsRep_pos_of_not_isRightDescent cs u b hd⟩
  obtain ⟨u', hu'eq, hβ_pos⟩ := hpos_rep
  rw [← hu'eq] at hlt ⊢
  set w := cs.wordProd ω
  have hneg_end : IsNegVec (titsRep cs (w⁻¹ * u') (Pi.single b 1)) := by
    suffices hdir : ∀ (x : W) (v : W), IsPosVec (titsRep cs v (Pi.single b 1)) →
        IsNegVec (titsRep cs (x⁻¹ * v) (Pi.single b 1)) →
        cs.length ((v * cs.simple b * v⁻¹) * x) < cs.length x by
      have hnotpos : ¬ IsPosVec (titsRep cs (w⁻¹ * u') (Pi.single b 1)) := by
        intro hpos_w
        set t' := u' * cs.simple b * u'⁻¹
        have hneg_tw : IsNegVec (titsRep cs ((t' * w)⁻¹ * u') (Pi.single b 1)) := by
          have heq : (t' * w)⁻¹ * u' = w⁻¹ * u' * cs.simple b := by
            simp only [t', mul_inv_rev, inv_simple, mul_assoc]; group
          rw [heq, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
          unfold IsNegVec
          simpa using hpos_w
        have hlt2 := hdir (t' * w) u' hβ_pos hneg_tw
        have htt : t' * (t' * w) = w := by
          simp only [t', mul_assoc, inv_mul_cancel_left, cs.simple_mul_simple_cancel_left,
            mul_inv_cancel_left]
        rw [htt] at hlt2
        omega
      exact (titsRep_root_pos_or_neg cs (w⁻¹ * u') b).resolve_left hnotpos
    intro x v hv_pos hxv_neg
    obtain ⟨η, hη_red, rfl⟩ := cs.exists_isReduced x
    have hex : ∃ k : ℕ, ∃ hk : k < η.length,
        IsPosVec (titsRep cs ((cs.wordProd (η.take k))⁻¹ * v) (Pi.single b 1)) ∧
        IsNegVec (titsRep cs ((cs.wordProd (η.take (k + 1)))⁻¹ * v) (Pi.single b 1)) := by
      have hfind : ∀ m : ℕ, m ≤ η.length →
          IsNegVec (titsRep cs ((cs.wordProd (η.take m))⁻¹ * v) (Pi.single b 1)) →
          ∃ k < m,
            IsPosVec (titsRep cs ((cs.wordProd (η.take k))⁻¹ * v) (Pi.single b 1)) ∧
            IsNegVec (titsRep cs ((cs.wordProd (η.take (k + 1)))⁻¹ * v) (Pi.single b 1)) := by
        intro m
        induction m with
        | zero =>
          intro _ h0
          simp only [List.take_zero, wordProd_nil, inv_one, one_mul] at h0
          exfalso; apply hv_pos.2; ext t_i
          have a1 : 0 ≤ titsRep cs v (Pi.single b 1) t_i := hv_pos.1 t_i
          have a2 : 0 ≤ -(titsRep cs v (Pi.single b 1) t_i) := h0.1 t_i
          change titsRep cs v (Pi.single b 1) t_i = 0
          linarith
        | succ m ihm =>
          intro hm hneg_m
          rcases titsRep_root_pos_or_neg cs ((cs.wordProd (η.take m))⁻¹ * v) b with hp | hn
          · exact ⟨m, Nat.lt_succ_self m, hp, hneg_m⟩
          · obtain ⟨k, hkm, h1, h2⟩ := ihm (by omega) hn
            exact ⟨k, by omega, h1, h2⟩
      obtain ⟨k, hkl, h1, h2⟩ := hfind η.length le_rfl (by simpa using hxv_neg)
      exact ⟨k, hkl, h1, h2⟩
    obtain ⟨k, hk, hpos_k, hneg_k1⟩ := hex
    have hstep : titsRep cs ((cs.wordProd (η.take (k + 1)))⁻¹ * v) (Pi.single b 1) =
        sRefl M η[k] (titsRep cs ((cs.wordProd (η.take k))⁻¹ * v) (Pi.single b 1)) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, wordProd_append,
        wordProd_singleton, mul_inv_rev, inv_simple, mul_assoc, map_mul, Module.End.mul_apply,
        titsRep_simple]
    rw [hstep] at hneg_k1
    obtain ⟨c, hc_pos, hc_eq⟩ := eq_smul_single_of_pos_of_sRefl_neg M hpos_k hneg_k1
    have hconj_vec : titsRep cs (cs.wordProd (η.take k)) (Pi.single η[k] 1) =
        c⁻¹ • titsRep cs v (Pi.single b 1) := by
      have h1 := congrArg (titsRep cs (cs.wordProd (η.take k))) hc_eq
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_smul] at h1
      have h2 := congrArg (c⁻¹ • ·) h1
      simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos)] using h2.symm
    have hteq : cs.wordProd (η.take k) * cs.simple η[k] * (cs.wordProd (η.take k))⁻¹ =
        v * cs.simple b * v⁻¹ :=
      eq_conj_of_titsRep_smul cs (inv_ne_zero (ne_of_gt hc_pos)) hconj_vec
    have hlis : (cs.leftInvSeq η).getD k 1 = v * cs.simple b * v⁻¹ := by
      rw [List.getD_eq_getElem _ 1 (by simp [hk]), cs.getElem_leftInvSeq η k hk, hteq]
    have herase : (v * cs.simple b * v⁻¹) * cs.wordProd η = cs.wordProd (η.eraseIdx k) := by
      rw [← hlis, cs.getD_leftInvSeq_mul_wordProd η k]
    rw [herase]
    calc cs.length (cs.wordProd (η.eraseIdx k))
      _ ≤ (η.eraseIdx k).length := cs.length_wordProd_le _
      _ < η.length := by rw [← List.length_eraseIdx_add_one hk]; exact lt_add_one _
      _ = cs.length (cs.wordProd η) := hη_red.symm
  have hfind : ∀ m : ℕ, m ≤ ω.length →
      IsNegVec (titsRep cs ((cs.wordProd (ω.take m))⁻¹ * u') (Pi.single b 1)) →
      ∃ k < m,
        IsPosVec (titsRep cs ((cs.wordProd (ω.take k))⁻¹ * u') (Pi.single b 1)) ∧
        IsNegVec (titsRep cs ((cs.wordProd (ω.take (k + 1)))⁻¹ * u') (Pi.single b 1)) := by
    intro m
    induction m with
    | zero =>
      intro _ h0
      simp only [List.take_zero, wordProd_nil, inv_one, one_mul] at h0
      exfalso; apply hβ_pos.2; ext t_i
      have a1 : 0 ≤ titsRep cs u' (Pi.single b 1) t_i := hβ_pos.1 t_i
      have a2 : 0 ≤ -(titsRep cs u' (Pi.single b 1) t_i) := h0.1 t_i
      change titsRep cs u' (Pi.single b 1) t_i = 0
      linarith
    | succ m ihm =>
      intro hm hneg_m
      rcases titsRep_root_pos_or_neg cs ((cs.wordProd (ω.take m))⁻¹ * u') b with hp | hn
      · exact ⟨m, Nat.lt_succ_self m, hp, hneg_m⟩
      · obtain ⟨k, hkm, h1, h2⟩ := ihm (by omega) hn
        exact ⟨k, by omega, h1, h2⟩
  obtain ⟨k, hk, hpos_k, hneg_k1⟩ := hfind ω.length le_rfl (by simpa [w] using hneg_end)
  have hstep : titsRep cs ((cs.wordProd (ω.take (k + 1)))⁻¹ * u') (Pi.single b 1) =
      sRefl M ω[k] (titsRep cs ((cs.wordProd (ω.take k))⁻¹ * u') (Pi.single b 1)) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, wordProd_append,
      wordProd_singleton, mul_inv_rev, inv_simple, mul_assoc, map_mul, Module.End.mul_apply,
      titsRep_simple]
  rw [hstep] at hneg_k1
  obtain ⟨c, hc_pos, hc_eq⟩ := eq_smul_single_of_pos_of_sRefl_neg M hpos_k hneg_k1
  have hconj_vec : titsRep cs (cs.wordProd (ω.take k)) (Pi.single ω[k] 1) =
      c⁻¹ • titsRep cs u' (Pi.single b 1) := by
    have h1 := congrArg (titsRep cs (cs.wordProd (ω.take k))) hc_eq
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_smul] at h1
    have h2 := congrArg (c⁻¹ • ·) h1
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos)] using h2.symm
  have hteq : cs.wordProd (ω.take k) * cs.simple ω[k] * (cs.wordProd (ω.take k))⁻¹ =
      u' * cs.simple b * u'⁻¹ :=
    eq_conj_of_titsRep_smul cs (inv_ne_zero (ne_of_gt hc_pos)) hconj_vec
  refine ⟨k, hk, ?_, ?_⟩
  · rw [cs.getElem_leftInvSeq ω k hk, hteq]
  · have hlis : (cs.leftInvSeq ω).getD k 1 = u' * cs.simple b * u'⁻¹ := by
      rw [List.getD_eq_getElem _ 1 (by simp [hk]), cs.getElem_leftInvSeq ω k hk, hteq]
    rw [← hlis, cs.getD_leftInvSeq_mul_wordProd ω k]
theorem exists_reduced_sublist {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (ω : List B) :
    ∃ ω' : List B, ω'.Sublist ω ∧ cs.IsReduced ω' ∧ cs.wordProd ω' = cs.wordProd ω := by
  suffices hgen : ∀ n : ℕ, ∀ ω : List B, ω.length = n →
      ∃ ω' : List B, ω'.Sublist ω ∧ cs.IsReduced ω' ∧ cs.wordProd ω' = cs.wordProd ω from
    hgen ω.length ω rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ω hlen
    by_cases hred : cs.IsReduced ω
    · exact ⟨ω, List.Sublist.refl ω, hred, rfl⟩
    ·
      have hlt : cs.length (cs.wordProd ω) < ω.length :=
        lt_of_le_of_ne (cs.length_wordProd_le ω) hred
      have hex : ∃ j : ℕ, ∃ hj : j < ω.length,
          cs.length (cs.simple ω[j] * cs.wordProd (ω.drop (j + 1))) <
          cs.length (cs.wordProd (ω.drop (j + 1))) := by
        by_contra hno
        push Not at hno
        have hstep : ∀ m : ℕ, m ≤ ω.length →
            cs.length (cs.wordProd (ω.drop (ω.length - m))) = m := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            have hidx : ω.length - (m + 1) < ω.length := by omega
            have hdrop : ω.drop (ω.length - (m + 1)) =
                ω[ω.length - (m + 1)] :: ω.drop (ω.length - m) := by
              rw [List.drop_eq_getElem_cons hidx]
              congr 2; omega
            rw [hdrop, wordProd_cons]
            have hge := hno (ω.length - (m + 1)) hidx
            have hsub : ω.length - (m + 1) + 1 = ω.length - m := by omega
            rw [hsub] at hge
            have hchoice := cs.length_simple_mul (cs.wordProd (ω.drop (ω.length - m))) ω[ω.length - (m + 1)]
            have ihm' := ihm (by omega)
            omega
        have := hstep ω.length le_rfl
        simp at this
        omega
      obtain ⟨j, hj, hdrop_lt⟩ := hex
      have hinv : cs.IsLeftInversion (cs.wordProd (ω.drop (j + 1))) (cs.simple ω[j]) :=
        ⟨cs.isReflection_simple ω[j], hdrop_lt⟩
      obtain ⟨k, hk, _, herase⟩ := strong_exchange_left cs (ω.drop (j + 1)) hinv
      set ω₁ := ω.take j ++ (ω.drop (j + 1)).eraseIdx k
      have hsub1 : ω₁.Sublist ω := by
        have hsplit : ω = ω.take j ++ ω[j] :: ω.drop (j + 1) := by
          have := (List.take_append_drop j ω).symm
          rwa [List.drop_eq_getElem_cons hj] at this
        rw [hsplit]
        refine List.Sublist.append (List.Sublist.refl _) ?_
        exact List.Sublist.trans (List.eraseIdx_sublist _ _) (List.sublist_cons_self _ _)
      have hprod1 : cs.wordProd ω₁ = cs.wordProd ω := by
        have hsplit : ω = ω.take j ++ ω[j] :: ω.drop (j + 1) := by
          have := (List.take_append_drop j ω).symm
          rwa [List.drop_eq_getElem_cons hj] at this
        conv_rhs => rw [hsplit]
        rw [wordProd_append, wordProd_append, wordProd_cons, ← herase]
      have hlen1 : ω₁.length < n := by
        have h1 : (ω.drop (j + 1)).length = ω.length - (j + 1) := List.length_drop
        have h2 : ((ω.drop (j + 1)).eraseIdx k).length = (ω.drop (j + 1)).length - 1 :=
          List.length_eraseIdx_of_lt hk
        have h3 : (ω.take j).length = j := List.length_take_of_le (by omega)
        simp only [ω₁, List.length_append, h3, h2, h1]
        omega
      obtain ⟨ω', hsub', hred', hprod'⟩ := ih ω₁.length hlen1 ω₁ rfl
      exact ⟨ω', hsub'.trans hsub1, hred', hprod'.trans hprod1⟩
def parSub {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) : Subgroup W :=
  Subgroup.closure (cs.simple '' (K : Set B))
lemma exists_isReduced_in_K {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {v : W} (hv : v ∈ parSub cs K) :
    ∃ ω : List B, (∀ b ∈ ω, b ∈ K) ∧ cs.IsReduced ω ∧ cs.wordProd ω = v := by
  have hword : ∃ η : List B, (∀ b ∈ η, b ∈ K) ∧ cs.wordProd η = v := by
    refine Subgroup.closure_induction (p := fun u _ => ∃ η : List B, (∀ b ∈ η, b ∈ K) ∧ cs.wordProd η = u)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨[b], by simpa using hb, by simp⟩
    · exact ⟨[], by simp, by simp⟩
    · rintro x y _ _ ⟨η₁, h1, rfl⟩ ⟨η₂, h2, rfl⟩
      exact ⟨η₁ ++ η₂, fun b hb => (List.mem_append.mp hb).elim (h1 b) (h2 b), cs.wordProd_append η₁ η₂⟩
    · rintro x _ ⟨η, h1, rfl⟩
      exact ⟨η.reverse, fun b hb => h1 b (List.mem_reverse.mp hb), cs.wordProd_reverse η⟩
  obtain ⟨η, hηK, rfl⟩ := hword
  obtain ⟨ω, hsub, hred, hprod⟩ := exists_reduced_sublist cs η
  exact ⟨ω, fun b hb => hηK b (hsub.subset hb), hred, hprod⟩
lemma strong_exchange_right {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (ω : List B) {t : W} (ht : cs.IsRightInversion (cs.wordProd ω) t) :
    ∃ k : ℕ, k < ω.length ∧ cs.wordProd ω * t = cs.wordProd (ω.eraseIdx k) := by
  have hli : cs.IsLeftInversion (cs.wordProd ω.reverse) t := by
    rw [cs.wordProd_reverse]
    exact cs.isLeftInversion_inv_iff.mpr ht
  obtain ⟨j, hj, _, herase⟩ := strong_exchange_left cs ω.reverse hli
  have hj' : j < ω.length := by simpa using hj
  refine ⟨ω.length - 1 - j, by omega, ?_⟩
  have hrev_eq : (ω.reverse.eraseIdx j).reverse = ω.eraseIdx (ω.length - 1 - j) := by
    rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, List.reverse_append,
      List.take_reverse, List.drop_reverse, List.reverse_reverse, List.reverse_reverse]
    congr 1
    · congr 1; omega
    · congr 1; omega
  have h1 := congrArg Inv.inv herase
  rw [mul_inv_rev, ht.1.inv, cs.wordProd_reverse, inv_inv, ← cs.wordProd_reverse, hrev_eq] at h1
  exact h1
lemma length_mul_of_coset_min {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {x : W}
    (hmin : ∀ v ∈ parSub cs K, cs.length x ≤ cs.length (x * v))
    {v : W} (hv : v ∈ parSub cs K) :
    cs.length (x * v) = cs.length x + cs.length v := by
  obtain ⟨ω, hωK, hωred, rfl⟩ := exists_isReduced_in_K cs K hv
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω b ih =>
    have hωred' : cs.IsReduced ω := by
      simpa [List.take_left] using hωred.take ω.length
    have hωK' : ∀ a ∈ ω, a ∈ K := fun a ha => hωK a (List.mem_append_left _ ha)
    have hbK : b ∈ K := hωK b (List.mem_append_right _ (List.mem_singleton_self b))
    have hω_mem : cs.wordProd ω ∈ parSub cs K := by
      have h1 : ∀ l : List B, (∀ a ∈ l, a ∈ K) → cs.wordProd l ∈ parSub cs K := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t iht =>
          rw [wordProd_cons]
          exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, hl a (by simp), rfl⟩)
            (iht fun c hc => hl c (by simp [hc]))
      exact h1 ω hωK'
    have hih := ih hωK' hωred' hω_mem
    have hlen_wb : cs.length (cs.wordProd (ω ++ [b])) = cs.length (cs.wordProd ω) + 1 := by
      rw [hωred, hωred', List.length_append, List.length_singleton]
    rw [wordProd_append, wordProd_singleton, ← mul_assoc]
    have hchoice := cs.length_mul_simple (x * cs.wordProd ω) b
    rcases hchoice with hinc | hdec
    · rw [hinc, hih, ← wordProd_singleton (cs := cs) b, ← wordProd_append, hlen_wb]; omega
    ·
      exfalso
      obtain ⟨η, hηred, rfl⟩ := cs.exists_isReduced x
      have hri : cs.IsRightInversion (cs.wordProd (η ++ ω)) (cs.simple b) := by
        rw [wordProd_append]
        exact ⟨cs.isReflection_simple b, by omega⟩
      obtain ⟨k, hk, herase⟩ := strong_exchange_right cs (η ++ ω) hri
      rw [List.length_append] at hk
      by_cases hkη : k < η.length
      ·
        rw [List.eraseIdx_append_of_lt_length hkη, wordProd_append, wordProd_append] at herase
        have hrel : cs.wordProd (η.eraseIdx k) =
            cs.wordProd η * (cs.wordProd ω * cs.simple b * (cs.wordProd ω)⁻¹) := by
          have := congrArg (· * (cs.wordProd ω)⁻¹) herase
          simpa [mul_assoc] using this.symm
        have hconj_mem : cs.wordProd ω * cs.simple b * (cs.wordProd ω)⁻¹ ∈ parSub cs K :=
          Subgroup.mul_mem _ (Subgroup.mul_mem _ hω_mem
            (Subgroup.subset_closure ⟨b, hbK, rfl⟩)) (Subgroup.inv_mem _ hω_mem)
        have hle := hmin _ hconj_mem
        rw [← hrel] at hle
        have hlt : cs.length (cs.wordProd (η.eraseIdx k)) < cs.length (cs.wordProd η) := by
          calc cs.length (cs.wordProd (η.eraseIdx k))
            _ ≤ (η.eraseIdx k).length := cs.length_wordProd_le _
            _ < η.length := by rw [← List.length_eraseIdx_add_one hkη]; exact lt_add_one _
            _ = cs.length (cs.wordProd η) := hηred.symm
        omega
      ·
        push Not at hkη
        rw [List.eraseIdx_append_of_length_le hkη, wordProd_append, wordProd_append, mul_assoc] at herase
        have hcancel := mul_left_cancel herase
        have hlt : cs.length (cs.wordProd (ω ++ [b])) < (ω ++ [b]).length := by
          rw [wordProd_append, wordProd_singleton, hcancel]
          calc cs.length (cs.wordProd (ω.eraseIdx (k - η.length)))
            _ ≤ (ω.eraseIdx (k - η.length)).length := cs.length_wordProd_le _
            _ < ω.length := by
                rw [← List.length_eraseIdx_add_one (by omega : k - η.length < ω.length)]
                exact lt_add_one _
            _ < (ω ++ [b]).length := by simp
        rw [hωred] at hlt
        exact lt_irrefl _ hlt
theorem existsUnique_minimal_coset_rep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) (w : W) :
    ∃! x : W, x⁻¹ * w ∈ parSub cs K ∧ (∀ b ∈ K, ¬ cs.IsRightDescent x b) := by
  have hne : {n : ℕ | ∃ y : W, y⁻¹ * w ∈ parSub cs K ∧ cs.length y = n}.Nonempty :=
    ⟨cs.length w, w, by simp, rfl⟩
  obtain ⟨x, hxmem, hxlen⟩ := Nat.sInf_mem hne
  have hmin : ∀ v ∈ parSub cs K, cs.length x ≤ cs.length (x * v) := by
    intro v hv
    rw [hxlen]
    apply Nat.sInf_le
    refine ⟨x * v, ?_, rfl⟩
    have h1 : (x * v)⁻¹ * w = v⁻¹ * (x⁻¹ * w) := by group
    rw [h1]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hv) hxmem
  have hnd : ∀ b ∈ K, ¬ cs.IsRightDescent x b := by
    intro b hb hdesc
    have hle := hmin (cs.simple b) (Subgroup.subset_closure ⟨b, hb, rfl⟩)
    unfold IsRightDescent at hdesc
    omega
  refine ⟨x, ⟨hxmem, hnd⟩, ?_⟩
  rintro y ⟨hymem, hynd⟩
  set v := x⁻¹ * y
  have hvmem : v ∈ parSub cs K := by
    have h1 : v = (x⁻¹ * w) * (y⁻¹ * w)⁻¹ := by simp only [v]; group
    rw [h1]
    exact Subgroup.mul_mem _ hxmem (Subgroup.inv_mem _ hymem)
  by_contra hne_xy
  have hv1 : v ≠ 1 := by
    intro hv1
    apply hne_xy
    have := congrArg (x * ·) hv1
    simpa [v] using this
  obtain ⟨ω, hωK, hωred, hωprod⟩ := exists_isReduced_in_K cs K hvmem
  have hωne : ω ≠ [] := by
    intro h0; subst h0; simp at hωprod; exact hv1 hωprod.symm
  have hex_last : ∃ ω' b, ω = ω' ++ [b] := by
    cases hrev : ω.reverse with
    | nil => exact (hωne (List.reverse_eq_nil_iff.mp hrev)).elim
    | cons b t =>
      refine ⟨t.reverse, b, ?_⟩
      have := congrArg List.reverse hrev
      simpa using this
  obtain ⟨ω', b, rfl⟩ := hex_last
  have hbK : b ∈ K := hωK b (by simp)
  have hvs_mem : v * cs.simple b ∈ parSub cs K :=
    Subgroup.mul_mem _ hvmem (Subgroup.subset_closure ⟨b, hbK, rfl⟩)
  have hvs_len : cs.length (v * cs.simple b) < cs.length v := by
    have hmul_b : v * cs.simple b = cs.wordProd ω' := by
      rw [← hωprod, wordProd_append, wordProd_singleton, mul_assoc,
        cs.simple_mul_simple_self, mul_one]
    calc cs.length (v * cs.simple b)
      _ = cs.length (cs.wordProd ω') := by rw [hmul_b]
      _ ≤ ω'.length := cs.length_wordProd_le _
      _ < (ω' ++ [b]).length := by simp
      _ = cs.length (cs.wordProd (ω' ++ [b])) := hωred.symm
      _ = cs.length v := by rw [hωprod]
  have hy_eq : y = x * v := by simp [v]
  have hdesc : cs.IsRightDescent y b := by
    unfold IsRightDescent
    rw [hy_eq, mul_assoc, length_mul_of_coset_min cs K hmin hvs_mem,
      length_mul_of_coset_min cs K hmin hvmem]
    omega
  exact hynd b hbK hdesc
lemma length_mul_of_not_rightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {x : W}
    (hnd : ∀ b ∈ K, ¬ cs.IsRightDescent x b) {v : W} (hv : v ∈ parSub cs K) :
    cs.length (x * v) = cs.length x + cs.length v := by
  have hne : {n : ℕ | ∃ y : W, y⁻¹ * x ∈ parSub cs K ∧ cs.length y = n}.Nonempty :=
    ⟨cs.length x, x, by simp, rfl⟩
  obtain ⟨x₀, hx₀mem, hx₀len⟩ := Nat.sInf_mem hne
  have hmin : ∀ u ∈ parSub cs K, cs.length x₀ ≤ cs.length (x₀ * u) := by
    intro u hu
    rw [hx₀len]
    apply Nat.sInf_le
    refine ⟨x₀ * u, ?_, rfl⟩
    have h1 : (x₀ * u)⁻¹ * x = u⁻¹ * (x₀⁻¹ * x) := by group
    rw [h1]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hx₀mem
  have hx₀nd : ∀ b ∈ K, ¬ cs.IsRightDescent x₀ b := by
    intro b hb hdesc
    have hle := hmin (cs.simple b) (Subgroup.subset_closure ⟨b, hb, rfl⟩)
    unfold IsRightDescent at hdesc
    omega
  have hx_eq : x = x₀ := by
    obtain ⟨u, _, huniq⟩ := existsUnique_minimal_coset_rep cs K x
    have h1 : x = u := huniq x ⟨by simp, hnd⟩
    have h2 : x₀ = u := huniq x₀ ⟨hx₀mem, hx₀nd⟩
    exact h1.trans h2.symm
  rw [hx_eq]
  exact length_mul_of_coset_min cs K hmin hv
theorem length_mul_sub_of_all_rightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {u : W}
    (hdesc : ∀ k ∈ K, cs.IsRightDescent u k) {v : W} (hv : v ∈ parSub cs K) :
    cs.length (u * v) + cs.length v = cs.length u := by
  obtain ⟨ω, hωK, hωred, rfl⟩ := exists_isReduced_in_K cs K hv
  have hsupp : ∀ (l : List B), (∀ a ∈ l, a ∈ K) → ∀ (v₀ : B → ℝ),
      (∀ r ∉ K, v₀ r = 0) → ∀ r ∉ K, titsRep cs (cs.wordProd l) v₀ r = 0 := by
    intro l
    induction l with
    | nil => intro _ v₀ hv₀ r hr; simpa using hv₀ r hr
    | cons a t iht =>
      intro hl v₀ hv₀ r hr
      rw [wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_apply]
      have haK : a ∈ K := hl a (by simp)
      have hra : r ≠ a := fun h => hr (h ▸ haK)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, if_neg hra, mul_zero,
        sub_zero]
      exact iht (fun c hc => hl c (by simp [hc])) v₀ hv₀ r hr
  have hu_neg : ∀ k ∈ K, IsNegVec (titsRep cs u (Pi.single k 1)) := by
    intro k hk
    rcases titsRep_root_pos_or_neg cs u k with hp | hn
    · exfalso
      have hni : ¬ cs.IsRightDescent (u * cs.simple k) k :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp (hdesc k hk)
      have hpos2 := titsRep_pos_of_not_isRightDescent cs (u * cs.simple k) k hni
      have heq : titsRep cs (u * cs.simple k) (Pi.single k 1) = -(titsRep cs u (Pi.single k 1)) := by
        rw [map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
      rw [heq] at hpos2
      apply hp.2; ext r
      have a1 : 0 ≤ titsRep cs u (Pi.single k 1) r := hp.1 r
      have a2 : 0 ≤ -(titsRep cs u (Pi.single k 1) r) := hpos2.1 r
      change titsRep cs u (Pi.single k 1) r = 0
      linarith
    · exact hn
  suffices htake : ∀ m : ℕ, m ≤ ω.length →
      cs.length (u * cs.wordProd (ω.take m)) + m = cs.length u by
    have := htake ω.length le_rfl
    rw [hωred.eq]
    simpa using this
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ihm =>
    intro hm
    have hmlt : m < ω.length := by omega
    have htake_succ : ω.take (m + 1) = ω.take m ++ [ω[m]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hmlt, Option.toList_some]
    set b := ω[m]
    have hbK : b ∈ K := hωK b (List.getElem_mem hmlt)
    have hred_m1 : cs.IsReduced (ω.take (m + 1)) := hωred.take (m + 1)
    have hred_m : cs.IsReduced (ω.take m) := hωred.take m
    have hnotdesc_m : ¬ cs.IsRightDescent (cs.wordProd (ω.take m)) b := by
      intro hd
      unfold IsRightDescent at hd
      have h1 : cs.length (cs.wordProd (ω.take (m + 1))) = m + 1 := by
        rw [hred_m1, List.length_take_of_le hm]
      have h2 : cs.length (cs.wordProd (ω.take m)) = m := by
        rw [hred_m, List.length_take_of_le (by omega)]
      rw [htake_succ, wordProd_append, wordProd_singleton] at h1
      omega
    set y := titsRep cs (cs.wordProd (ω.take m)) (Pi.single b 1)
    have hy_pos : IsPosVec y := titsRep_pos_of_not_isRightDescent cs _ b hnotdesc_m
    have hy_supp : ∀ r ∉ K, y r = 0 := by
      apply hsupp (ω.take m) (fun a ha => hωK a (List.mem_of_mem_take ha))
      intro r hr
      have hrb : r ≠ b := fun h => hr (h ▸ hbK)
      simp [hrb]
    have hy_exp : y = ∑ k ∈ K, y k • Pi.single k (1 : ℝ) := by
      ext r
      rw [Finset.sum_apply]
      by_cases hrK : r ∈ K
      · rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hkr; simp [Ne.symm hkr]
        · intro hr'; exact (hr' hrK).elim
      · rw [hy_supp r hrK]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        have hrk : r ≠ k := fun h => hrK (h ▸ hk)
        simp [hrk]
    have huy_neg : IsNegVec (titsRep cs (u * cs.wordProd (ω.take m)) (Pi.single b 1)) := by
      rw [map_mul, Module.End.mul_apply]
      change IsNegVec (titsRep cs u y)
      rw [hy_exp, map_sum]
      refine ⟨fun r => ?_, ?_⟩
      · simp only [Pi.neg_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_nonneg fun k hk => ?_
        have h1 : 0 ≤ y k := hy_pos.1 k
        have h2 : 0 ≤ -(titsRep cs u (Pi.single k 1) r) := (hu_neg k hk).1 r
        nlinarith
      · intro h0
        have hneg0 : titsRep cs u y = 0 := by
          rw [hy_exp, map_sum]
          simpa using neg_eq_zero.mp h0
        have hy0 : y = 0 := by
          have := congrArg (titsRep cs u⁻¹) hneg0
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
            map_zero] at this
          exact this
        exact hy_pos.2 hy0
    have hdesc_step : cs.IsRightDescent (u * cs.wordProd (ω.take m)) b := by
      by_contra hnd
      have hp := titsRep_pos_of_not_isRightDescent cs (u * cs.wordProd (ω.take m)) b hnd
      apply hp.2; ext r
      have a1 : 0 ≤ titsRep cs (u * cs.wordProd (ω.take m)) (Pi.single b 1) r := hp.1 r
      have a2 : 0 ≤ -(titsRep cs (u * cs.wordProd (ω.take m)) (Pi.single b 1) r) := huy_neg.1 r
      change titsRep cs (u * cs.wordProd (ω.take m)) (Pi.single b 1) r = 0
      linarith
    have hstep_len := cs.isRightDescent_iff.mp hdesc_step
    have hih := ihm (by omega)
    rw [htake_succ, wordProd_append, wordProd_singleton, ← mul_assoc]
    omega
theorem parSub_finite_of_rightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {u : W}
    (hdesc : ∀ k ∈ K, cs.IsRightDescent u k) :
    (parSub cs K : Set W).Finite := by
  have hle : ∀ v ∈ parSub cs K, cs.length v ≤ cs.length u := fun v hv => by
    have := length_mul_sub_of_all_rightDescent cs K hdesc hv
    omega
  suffices hball : ∀ L : ℕ, {v : W | cs.length v ≤ L}.Finite from
    (hball (cs.length u)).subset hle
  intro L
  induction L with
  | zero =>
    apply (Set.finite_singleton (1 : W)).subset
    intro v hv
    exact cs.length_eq_zero_iff.mp (Nat.le_zero.mp hv)
  | succ L ih =>
    have hsub : {v : W | cs.length v ≤ L + 1} ⊆
        {v : W | cs.length v ≤ L} ∪
        (fun p : W × B => p.1 * cs.simple p.2) '' ({v : W | cs.length v ≤ L} ×ˢ Set.univ) := by
      intro v hv
      change cs.length v ≤ L + 1 at hv
      by_cases hL : cs.length v ≤ L
      · exact Or.inl hL
      · right
        have hv1 : v ≠ 1 := by intro h; subst h; simp at hL
        obtain ⟨b, hb⟩ := cs.exists_rightDescent_of_ne_one hv1
        have hlen := cs.isRightDescent_iff.mp hb
        refine ⟨(v * cs.simple b, b), ⟨by change cs.length (v * cs.simple b) ≤ L; omega, trivial⟩, ?_⟩
        simp [mul_assoc]
    exact (ih.union ((ih.prod Set.finite_univ).image _)).subset hsub
theorem existsUnique_parabolic_longest {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) (hfin : (parSub cs K : Set W).Finite) :
    ∃! u : W, u ∈ parSub cs K ∧ ∀ k ∈ K, cs.IsRightDescent u k := by
  classical
  let S := hfin.toFinset
  have hne : S.Nonempty := ⟨1, hfin.mem_toFinset.mpr (Subgroup.one_mem _)⟩
  obtain ⟨u, huS, humax⟩ := S.exists_max_image cs.length hne
  have humem : u ∈ parSub cs K := hfin.mem_toFinset.mp huS
  have hudesc : ∀ k ∈ K, cs.IsRightDescent u k := by
    intro k hk
    have huk : u * cs.simple k ∈ parSub cs K :=
      Subgroup.mul_mem _ humem (Subgroup.subset_closure ⟨k, hk, rfl⟩)
    have hle := humax (u * cs.simple k) (hfin.mem_toFinset.mpr huk)
    have hne_len := cs.length_mul_simple_ne u k
    exact lt_of_le_of_ne hle hne_len
  refine ⟨u, ⟨humem, hudesc⟩, ?_⟩
  rintro v ⟨hvmem, hvdesc⟩
  have h1 := length_mul_sub_of_all_rightDescent cs K hudesc (Subgroup.inv_mem _ hvmem)
  have h2 := length_mul_sub_of_all_rightDescent cs K hvdesc (Subgroup.inv_mem _ humem)
  have hinv_len : cs.length (u * v⁻¹) = cs.length (v * u⁻¹) := by
    rw [← cs.length_inv (u * v⁻¹), mul_inv_rev, inv_inv]
  rw [cs.length_inv] at h1 h2
  have h0 : cs.length (u * v⁻¹) = 0 := by omega
  exact (eq_of_mul_inv_eq_one (cs.length_eq_zero_iff.mp h0)).symm
end TitsRep
end TitsExchange159
end
end

-- Descent158
section
noncomputable section
namespace Descent158
open Finset
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W]
  {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
def up (w : W) : Finset S :=
  univ.filter (fun i => ¬ cs.IsRightDescent w i)
def down (w : W) : Finset S :=
  univ.filter (cs.IsRightDescent w)
theorem mem_up {w : W} {i : S} :
    i ∈ up cs w ↔ cs.length (w * cs.simple i) = cs.length w + 1 := by
  simp only [up, mem_filter, mem_univ, true_and, cs.not_isRightDescent_iff]
theorem mem_down {w : W} {i : S} :
    i ∈ down cs w ↔ cs.length (w * cs.simple i) + 1 = cs.length w := by
  simp only [down, mem_filter, mem_univ, true_and, cs.isRightDescent_iff]
theorem exists_down {w : W} (hw : w ≠ 1) : (down cs w).Nonempty := by
  obtain ⟨i,hi⟩ := cs.exists_rightDescent_of_ne_one hw
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
def sphere : ℕ → Finset W
  | 0 => {1}
  | n+1 => (sphere n).biUnion fun w => (up cs w).image (fun i => w * cs.simple i)
@[simp] theorem mem_sphere (n : ℕ) {w : W} : w ∈ sphere cs n ↔ cs.length w = n := by
  induction n generalizing w with
  | zero => simp [sphere, cs.length_eq_zero_iff]
  | succ n ih =>
    rw [sphere]
    constructor
    · intro h
      obtain ⟨u,hu,hw⟩ := mem_biUnion.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      rw [(mem_up cs).mp hi, ih.mp hu]
    · intro hw
      have ne : w ≠ 1 := by
        intro e
        simp [e] at hw
      obtain ⟨i,hi⟩ := exists_down cs ne
      have step := (mem_down cs).mp hi
      have e : cs.length (w * cs.simple i) = n := Nat.succ.inj (step.trans hw)
      refine mem_biUnion.mpr ⟨_, ih.mpr e, mem_image.mpr ⟨i, (mem_up cs).mpr ?_, ?_⟩⟩
      · rw [cs.simple_mul_simple_cancel_right, step]
      · exact cs.simple_mul_simple_cancel_right i
variable {K : Type*} [Field K]
theorem sum_arcs (n : ℕ) (H : W → S → K) :
    (∑ w ∈ sphere cs n, ∑ i ∈ up cs w, H (w * cs.simple i) i) =
    ∑ w ∈ sphere cs (n+1), ∑ i ∈ down cs w, H w i := by
  simp only [up, down, sum_filter]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun w _ => w * cs.simple i) (fun w _ => w * cs.simple i)
    ?_ ?_ (fun _ _ => cs.simple_mul_simple_cancel_right i)
    (fun _ _ => cs.simple_mul_simple_cancel_right i) (fun _ _ => rfl)
  · intro w hw
    obtain ⟨h,h'⟩ := mem_filter.mp hw
    have e := cs.not_isRightDescent_iff.mp h'
    refine mem_filter.mpr ⟨(mem_sphere cs _).mpr ?_, cs.isRightDescent_iff.mpr ?_⟩
    · rw [e, (mem_sphere cs n).mp h]
    · rw [cs.simple_mul_simple_cancel_right, e]
  · intro w hw
    obtain ⟨h,h'⟩ := mem_filter.mp hw
    have e := cs.isRightDescent_iff.mp h'
    refine mem_filter.mpr ⟨(mem_sphere cs _).mpr ?_, cs.not_isRightDescent_iff.mpr ?_⟩
    · exact Nat.succ.inj (e.trans ((mem_sphere cs (n+1)).mp h))
    · rw [cs.simple_mul_simple_cancel_right, e]
def normal (b : S → K) (w : W) : K := ∑ i ∈ down cs w, b i
theorem normal_one (w : W) :
    normal cs (fun _ => (1 : K)) w = ((down cs w).card : K) := by
  simp [normal]
variable [LinearOrder K] [IsStrictOrderedRing K]
theorem normal_pos (b : S → K) (hb : ∀ i, 0 < b i) {w : W} (h : w ≠ 1) :
    0 < normal cs b w := sum_pos (fun i _ => hb i) (exists_down cs h)
def run (b : S → K) (f : W → K) : ℕ → W → K
  | 0, w => f w
  | n+1, w => ∑ i ∈ up cs w,
      b i / normal cs b (w * cs.simple i) * run b f n (w * cs.simple i)
theorem layer (b : S → K) (hb : ∀ i, 0 < b i) (n : ℕ) (f : W → K) :
    (∑ w ∈ sphere cs n, ∑ i ∈ up cs w,
        b i / normal cs b (w * cs.simple i) * f (w * cs.simple i)) =
    ∑ w ∈ sphere cs (n+1), f w := by
  rw [sum_arcs cs n (fun v i => b i / normal cs b v * f v)]
  refine sum_congr rfl fun v hv => ?_
  have h : v ≠ 1 := by
    intro e
    simp [e] at hv
  have ne := (normal_pos cs b hb h).ne'
  rw [← sum_mul, ← Finset.sum_div]
  change normal cs b v / normal cs b v * f v = _
  rw [div_self ne, one_mul]
theorem run_sum (b : S → K) (hb : ∀ i, 0 < b i) (f : W → K) (k n : ℕ) :
    ∑ w ∈ sphere cs n, run cs b f k w = ∑ w ∈ sphere cs (n+k), f w := by
  induction k generalizing n with
  | zero => simp [run]
  | succ k ih =>
    simp only [run]
    rw [layer cs b hb n (run cs b f k), ih, show n+1+k = n+(k+1) by omega]
theorem run_one (b : S → K) (hb : ∀ i, 0 < b i) (f : W → K) (n : ℕ) :
    run cs b f n 1 = ∑ w ∈ sphere cs n, f w := by
  simpa only [sphere, sum_singleton, Nat.zero_add] using run_sum cs b hb f n 0
theorem single_mass (b : S → K) (hb : ∀ i, 0 < b i) (v : W) :
    run cs b (fun w => if w = v then 1 else 0) (cs.length v) 1 = 1 := by
  rw [run_one cs b hb]
  simp
end Descent158
end
end

-- SingleDescent159
section
noncomputable section
namespace SingleDescent159
open CoxeterSystem Finset TitsExchange159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
theorem titsRep_apply_eq_of_mem_parSub_erase (i : S) {v : W}
    (hv : v ∈ parSub cs (univ.erase i)) (x : S → ℝ) :
    titsRep cs v x i = x i := by
  refine Subgroup.closure_induction
    (p := fun u _ => ∀ y : S → ℝ, titsRep cs u y i = y i) ?_ ?_ ?_ ?_ hv x
  · rintro _ ⟨j, hj, rfl⟩ y
    have hji : i ≠ j := (mem_erase.mp hj).1.symm
    rw [titsRep_simple, sRefl_apply]
    simp [hji]
  · intro y; simp
  · intro u₁ u₂ _ _ ih₁ ih₂ y
    rw [map_mul, Module.End.mul_apply, ih₁, ih₂]
  · intro u _ ih y
    have h1 := ih (titsRep cs u⁻¹ y)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h1
    exact h1.symm
theorem not_isRightDescent_of_mem_parSub_erase (i : S) {v : W}
    (hv : v ∈ parSub cs (univ.erase i)) : ¬ cs.IsRightDescent v i := by
  intro hd
  have hni : ¬ cs.IsRightDescent (v * cs.simple i) i :=
    (cs.isRightDescent_iff_not_isRightDescent_mul).mp hd
  have hpos := titsRep_pos_of_not_isRightDescent cs (v * cs.simple i) i hni
  have heq : titsRep cs (v * cs.simple i) (Pi.single i 1) =
      -(titsRep cs v (Pi.single i 1)) := by
    rw [map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
  have h0 := hpos.1 i
  rw [heq, Pi.neg_apply] at h0
  have h1 : titsRep cs v (Pi.single i 1) i = 1 := by
    simpa using titsRep_apply_eq_of_mem_parSub_erase cs i hv (Pi.single i 1)
  linarith
theorem eq_one_of_forall_mem_parSub_erase {v : W}
    (hv : ∀ i : S, v ∈ parSub cs (univ.erase i)) : v = 1 := by
  by_contra hv1
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hv1
  exact not_isRightDescent_of_mem_parSub_erase cs i (hv i) hi
lemma exists_factor_parSub_erase {K : ℕ}
    (htwo : ∀ w : W, K ≤ cs.length w → 2 ≤ (Descent158.down cs w).card)
    (i : S) (w : W) :
    ∃ u : W, cs.length u < K ∧ u⁻¹ * w ∈ parSub cs (univ.erase i) := by
  suffices hgen : ∀ n : ℕ, ∀ w : W, cs.length w = n →
      ∃ u : W, cs.length u < K ∧ u⁻¹ * w ∈ parSub cs (univ.erase i) from
    hgen (cs.length w) w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen
    by_cases hlt : cs.length w < K
    · exact ⟨w, hlt, by simp⟩
    · have hge : K ≤ cs.length w := Nat.le_of_not_lt hlt
      have hcard : 2 ≤ (Descent158.down cs w).card := htwo w hge
      have hne : ((Descent158.down cs w).erase i).Nonempty := by
        rw [← Finset.card_pos]
        have h1 := Finset.card_erase_le (s := Descent158.down cs w) (a := i)
        by_cases hi : i ∈ Descent158.down cs w
        · rw [Finset.card_erase_of_mem hi]; omega
        · rw [Finset.erase_eq_of_notMem hi]; omega
      obtain ⟨j, hj⟩ := hne
      have hji : j ≠ i := (mem_erase.mp hj).1
      have hjd : j ∈ Descent158.down cs w := (mem_erase.mp hj).2
      have hstep : cs.length (w * cs.simple j) + 1 = cs.length w :=
        (Descent158.mem_down cs).mp hjd
      obtain ⟨u, huK, humem⟩ := ih (cs.length (w * cs.simple j)) (by omega) (w * cs.simple j) rfl
      refine ⟨u, huK, ?_⟩
      have hrew : u⁻¹ * w = (u⁻¹ * (w * cs.simple j)) * cs.simple j := by
        rw [mul_assoc, mul_assoc, cs.simple_mul_simple_self, mul_one]
      rw [hrew]
      exact Subgroup.mul_mem _ humem
        (Subgroup.subset_closure ⟨j, mem_erase.mpr ⟨hji, mem_univ j⟩, rfl⟩)
theorem exists_length_ge_card_down_eq_one [Infinite W] (K : ℕ) :
    ∃ w : W, K ≤ cs.length w ∧ (Descent158.down cs w).card = 1 := by
  by_contra hno
  push Not at hno
  set K' := max K 1
  have htwo : ∀ w : W, K' ≤ cs.length w → 2 ≤ (Descent158.down cs w).card := by
    intro w hw
    have hw1 : w ≠ 1 := by
      intro h; subst h; simp only [cs.length_one] at hw; omega
    have hpos : 1 ≤ (Descent158.down cs w).card :=
      Finset.card_pos.mpr (Descent158.exists_down cs hw1)
    have hne1 : (Descent158.down cs w).card ≠ 1 := hno w (le_trans (le_max_left K 1) hw)
    omega
  let ball : Finset W := (Finset.range K').biUnion (Descent158.sphere cs)
  have hball : ∀ u : W, cs.length u < K' → u ∈ ball := by
    intro u hu
    exact mem_biUnion.mpr ⟨cs.length u, mem_range.mpr hu, (Descent158.mem_sphere cs _).mpr rfl⟩
  let f : W → (S → {u : W // u ∈ ball}) := fun w i =>
    let h := exists_factor_parSub_erase cs htwo i w
    ⟨Classical.choose h, hball _ (Classical.choose_spec h).1⟩
  obtain ⟨w₁, w₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hmem_all : ∀ i : S, w₁⁻¹ * w₂ ∈ parSub cs (univ.erase i) := by
    intro i
    have h1 := Classical.choose_spec (exists_factor_parSub_erase cs htwo i w₁)
    have h2 := Classical.choose_spec (exists_factor_parSub_erase cs htwo i w₂)
    have hu : Classical.choose (exists_factor_parSub_erase cs htwo i w₁) =
        Classical.choose (exists_factor_parSub_erase cs htwo i w₂) := by
      have hi := congrFun hfeq i
      exact congrArg Subtype.val hi
    have hrew : w₁⁻¹ * w₂ =
        ((Classical.choose (exists_factor_parSub_erase cs htwo i w₁))⁻¹ * w₁)⁻¹ *
        ((Classical.choose (exists_factor_parSub_erase cs htwo i w₂))⁻¹ * w₂) := by
      rw [← hu]; group
    rw [hrew]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ h1.2) h2.2
  have h1 : w₁⁻¹ * w₂ = 1 := eq_one_of_forall_mem_parSub_erase cs hmem_all
  exact hne (eq_of_inv_mul_eq_one h1)
theorem single_descent_of_unbounded
    (hunb : ∀ N : ℕ, ∃ w : W, N ≤ cs.length w) (K : ℕ) :
    ∃ w : W, K ≤ cs.length w ∧ (Descent158.down cs w).card = 1 := by
  have : Infinite W := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have : Fintype W := Fintype.ofFinite W
    have hne : (univ : Finset W).Nonempty := ⟨1, mem_univ 1⟩
    obtain ⟨m, _, hm⟩ := (univ : Finset W).exists_max_image cs.length hne
    obtain ⟨w, hw⟩ := hunb (cs.length m + 1)
    have hle := hm w (mem_univ w)
    omega
  exact exists_length_ge_card_down_eq_one cs K
end SingleDescent159
end
end

-- Transfer158
section
noncomputable section
namespace Descent158
open Finset Matrix
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
structure Machine (Q : Type*) where
  state : W → Q
  avail : Q → Finset S
  step : Q → S → Q
  letters : ∀ w, avail (state w) = up cs w
  advance : ∀ w i, i ∈ up cs w → step (state w) i = state (w * cs.simple i)
namespace Machine
variable {cs} {Q K : Type*} (A : Machine cs Q) [Field K]
def missing (q : Q) : Finset S := univ.filter (fun i => i ∉ A.avail q)
theorem missing_eq (v : W) : A.missing (A.state v) = down cs v := by
  ext i
  simp [missing, A.letters, up, down]
def mass (b : S → K) (q : Q) : K := ∑ i ∈ A.missing q, b i
theorem mass_state (b : S → K) (v : W) :
    A.mass b (A.state v) = normal cs b v := by rw [mass, missing_eq, normal]
def transfer (k : Q → S → K) : Matrix Q Q K :=
  Matrix.of fun q r => ∑ i ∈ A.avail q, if A.step q i = r then k q i else 0
def biased (b : S → K) : Matrix Q Q K :=
  A.transfer fun q i => b i / A.mass b (A.step q i)
variable [Fintype Q] [DecidableEq Q]
theorem transfer_apply (k : Q → S → K) (x : Q → K) (q : Q) :
    (A.transfer k *ᵥ x) q = ∑ i ∈ A.avail q, k q i * x (A.step q i) := by
  simp only [transfer, mulVec, dotProduct, of_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul]
theorem weighted (b : S → K) (f : Q → K) (n : ℕ) (w : W) :
    (A.biased b ^ n *ᵥ f) (A.state w) =
    run cs b (fun v => f (A.state v)) n w := by
  induction n generalizing w with
  | zero => simp [run]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, biased, transfer_apply, A.letters, run]
    refine sum_congr rfl fun i hi => ?_
    rw [A.advance _ _ hi, A.mass_state]
    exact congrArg (fun x => b i / normal cs b (w * cs.simple i) * x) (ih _)
variable [LinearOrder K] [IsStrictOrderedRing K]
theorem at_start (b : S → K) (hb : ∀ i, 0 < b i) (f : Q → K) (n : ℕ) :
    (A.biased b ^ n *ᵥ f) (A.state 1) = ∑ w ∈ sphere cs n, f (A.state w) := by
  rw [weighted, run_one cs b hb]
theorem count_elements (b : S → K) (hb : ∀ i, 0 < b i) (n : ℕ) :
    (A.biased b ^ n *ᵥ (fun _ => 1)) (A.state 1) = ((sphere cs n).card : K) := by
  rw [at_start A b hb]
  simp
theorem reciprocal (n : ℕ) :
    ((A.transfer fun q i => (((A.missing (A.step q i)).card : K))⁻¹) ^ n *ᵥ
      (fun _ => 1)) (A.state 1) = ((sphere cs n).card : K) := by
  simpa [biased, mass] using
    A.count_elements (fun _ => (1 : K)) (fun _ => one_pos) n
end Machine
end Descent158
end
end

-- Words158
section
noncomputable section
namespace Descent158
open Finset
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W) {K : Type*} [Field K]
def words (S : Type*) [Fintype S] : ℕ → Finset (List S)
  | 0 => {[]}
  | n+1 => ((univ : Finset S) ×ˢ words S n).image (fun p => p.1 :: p.2)
@[simp] theorem mem_words (n : ℕ) {a : List S} : a ∈ words S n ↔ a.length = n := by
  induction n generalizing a with
  | zero => simp [words]
  | succ n ih =>
    cases a with
    | nil => simp [words]
    | cons i l => simp [words, ih]
theorem sum_cons (f : List S → K) (n : ℕ) :
    ∑ a ∈ words S (n+1), f a = ∑ i : S, ∑ a ∈ words S n, f (i :: a) := by
  rw [words, sum_image, sum_product]
  intro a _ b _ h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
def legal (w : W) (a : List S) : Prop :=
  cs.length (w * cs.wordProd a) = cs.length w + a.length
theorem legal_cons (w : W) (i : S) (a : List S) :
    legal cs w (i :: a) ↔ i ∈ up cs w ∧ legal cs (w * cs.simple i) a := by
  rw [mem_up]
  simp only [legal, cs.wordProd_cons, ← mul_assoc, List.length_cons]
  have h := cs.length_mul_le (w * cs.simple i) (cs.wordProd a)
  have k := cs.length_wordProd_le a
  have l := cs.length_mul_simple w i
  omega
omit [Fintype S] in
@[simp] theorem legal_one (a : List S) : legal cs 1 a ↔ cs.IsReduced a := by
  simp [legal, CoxeterSystem.IsReduced]
def price (b : S → K) : W → List S → K
  | _, [] => 1
  | w, i :: a => b i / normal cs b (w * cs.simple i) * price b (w * cs.simple i) a
theorem run_words (b : S → K) (f : W → K) (n : ℕ) (w : W) :
    run cs b f n w = ∑ a ∈ words S n,
      if legal cs w a then price cs b w a * f (w * cs.wordProd a) else 0 := by
  induction n generalizing w with
  | zero => simp [run, words, legal, price]
  | succ n ih =>
    rw [run, sum_cons]
    rw [show up cs w = univ.filter (fun i => i ∈ up cs w) by ext; simp, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ up cs w
    · rw [if_pos h, ih, mul_sum]
      apply sum_congr rfl
      intro a _
      simp [legal_cons, h, price, cs.wordProd_cons, ← mul_assoc]
    · simp [legal_cons, h]
variable [LinearOrder K] [IsStrictOrderedRing K]
theorem sum_reduced (b : S → K) (hb : ∀ i, 0 < b i) (f : W → K) (n : ℕ) :
    (∑ a ∈ (words S n).filter cs.IsReduced,
      price cs b 1 a * f (cs.wordProd a)) = ∑ w ∈ sphere cs n, f w := by
  simpa only [sum_filter, legal_one, one_mul] using
    (run_words cs b f n 1).symm.trans (run_one cs b hb f n)
theorem expression_mass (b : S → K) (hb : ∀ i, 0 < b i) (v : W) :
    (∑ a ∈ (words S (cs.length v)).filter (fun a => cs.wordProd a = v),
      price cs b 1 a) = 1 := by
  have H := sum_reduced cs b hb (fun w => if w = v then 1 else 0) (cs.length v)
  simp only [sum_filter] at H ⊢
  rw [← single_mass cs b hb v, run_one cs b hb, ← H]
  apply sum_congr rfl
  intro a ha
  by_cases e : cs.wordProd a = v
  · have h : cs.IsReduced a := by
      rw [CoxeterSystem.IsReduced, e, (mem_words _).mp ha]
    simp [e, h]
  · simp [e]
end Descent158
end
end

-- Counts158
section
noncomputable section
namespace Descent158.Machine
open Finset Matrix
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  {cs : CoxeterSystem M W} {Q K : Type*} (A : Machine cs Q) [Field K]
  [Fintype Q] [DecidableEq Q]
theorem plain (f : Q → K) (n : ℕ) (w : W) :
    (A.transfer (fun _ _ => (1 : K)) ^ n *ᵥ f) (A.state w) =
    ∑ a ∈ words S n, if legal cs w a then f (A.state (w * cs.wordProd a)) else 0 := by
  induction n generalizing w with
  | zero => simp [words, legal]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, transfer_apply, A.letters, sum_cons]
    rw [show up cs w = univ.filter (fun i => i ∈ up cs w) by ext; simp, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ up cs w
    · rw [if_pos h, A.advance w i h, one_mul, ih]
      simp only [legal_cons, h, true_and, cs.wordProd_cons, ← mul_assoc]
    · simp [legal_cons, h]
theorem count_expressions (n : ℕ) :
    (A.transfer (fun _ _ => (1 : K)) ^ n *ᵥ (fun _ => 1)) (A.state 1) =
    (((words S n).filter cs.IsReduced).card : K) := by
  rw [plain]
  simp
omit [Fintype Q] in
theorem support_eq [LinearOrder K] [IsStrictOrderedRing K]
    (b : S → K) (hb : ∀ i, 0 < b i) (w : W) (q : Q) :
    0 < A.biased b (A.state w) q ↔
      0 < A.transfer (fun _ _ => (1 : K)) (A.state w) q := by
  have P (i) (hi : i ∈ A.avail (A.state w)) :
      0 < b i / A.mass b (A.step (A.state w) i) := by
    rw [A.letters] at hi
    rw [A.advance _ _ hi, mass_state]
    refine div_pos (hb i) (normal_pos cs b hb ?_)
    intro hz
    have := (mem_up cs).mp hi
    rw [hz, cs.length_one] at this
    omega
  simp only [biased, transfer, of_apply, ← sum_filter]
  by_cases h : ((A.avail (A.state w)).filter (fun i => A.step (A.state w) i = q)).Nonempty
  · exact iff_of_true (sum_pos (fun j hj => P j (mem_filter.mp hj).1) h)
      (sum_pos (fun _ _ => one_pos) h)
  · rw [not_nonempty_iff_eq_empty] at h
    simp [h]
end Descent158.Machine
end
end

-- Paths158
section
noncomputable section
namespace Descent158.Machine
open Finset Matrix
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  {cs : CoxeterSystem M W} {Q : Type*} (A : Machine cs Q)
def path : ℕ → Q → Q → Prop
  | 0, q, j => q = j
  | n+1, q, j => ∃ s ∈ A.avail q, path n (A.step q s) j
def common (k : ℕ) : Prop := ∀ i j z, A.path k i z → A.path k j z
variable [Fintype Q] [DecidableEq Q] {w : Q → S → ℝ}
  (hw : ∀ q, ∀ i ∈ A.avail q, 0 < w q i)
include hw
theorem positive_mono : Monotone (A.transfer w).mulVecLin := by
  intro x y le q
  rw [mulVecLin_apply, mulVecLin_apply, A.transfer_apply, A.transfer_apply]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le _) (hw q i hi).le
theorem positive_rows (live : ∀ q, (A.avail q).Nonempty) (q : Q) :
    0 < (A.transfer w).mulVecLin 1 q := by
  rw [mulVecLin_apply, A.transfer_apply]
  exact sum_pos (fun i hi => mul_pos (hw q i hi) one_pos) (live q)
theorem path_test (x : Q → ℝ) (hx : 0 ≤ x) (k : ℕ) (q : Q) :
    0 ≤ ((A.transfer w).mulVecLin ^ k) x q ∧
    (0 < ((A.transfer w).mulVecLin ^ k) x q ↔ ∃ z, A.path k q z ∧ 0 < x z) := by
  induction k generalizing q with
  | zero => simpa [path] using hx q
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, mulVecLin_apply, transfer_apply]
    have hn (s : S) (hs : s ∈ A.avail q) :
        0 ≤ w q s * ((A.transfer w).mulVecLin ^ k) x (A.step q s) :=
      mul_nonneg (hw q s hs).le (ih _).1
    refine ⟨sum_nonneg hn,?_⟩
    rw [Finset.sum_pos_iff_of_nonneg hn]
    constructor
    · rintro ⟨s,hs,h⟩
      obtain ⟨z,hz,hp⟩ := (ih _).2.mp (pos_of_mul_pos_right h (hw q s hs).le)
      exact ⟨z,⟨s,hs,hz⟩,hp⟩
    · rintro ⟨z,⟨s,hs,hz⟩,hp⟩
      exact ⟨s,hs,mul_pos (hw q s hs) ((ih _).2.mpr ⟨z,hz,hp⟩)⟩
theorem mix_of_common {k : ℕ} (h : A.common k) (x : Q → ℝ) (hx : 0 ≤ x) :
    ((A.transfer w).mulVecLin ^ k) x = 0 ∨
      ∀ i, 0 < ((A.transfer w).mulVecLin ^ k) x i := by
  by_cases e : ∃ q z, A.path k q z ∧ 0 < x z
  · obtain ⟨q,z,hz,p⟩ := e
    exact Or.inr fun i => (A.path_test hw x hx k i).2.mpr ⟨z,h q i z hz,p⟩
  refine Or.inl (funext fun q => ?_)
  have p := A.path_test hw x hx k q
  exact le_antisymm (le_of_not_gt fun hq => e ⟨q,p.2.mp hq⟩) p.1
end Descent158.Machine
end
end

-- Grid158
section
noncomputable section
namespace Descent158
open Finset
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
def Straight (h : W) : Prop := ∀ n : ℕ, cs.length (h ^ n) = n * cs.length h
theorem grid {h : W} (st : Straight cs h) (t : W)
    {B : ℕ} (bd : ∀ n, (sphere cs n).card ≤ B) :
    ∃ i j p q : ℕ, p < i ∧ h ^ i * t * h ^ j = h ^ p * t * h ^ q
      ∨ j ≠ q ∧ i = p ∧ h ^ i * t * h ^ j = h ^ p * t * h ^ q := by
  let L := 2 * cs.length h + cs.length t + 1
  let N := L * B + 1
  let A := (range N) ×ˢ (range N)
  let F : ℕ × ℕ → W := fun a => h ^ a.1 * t * h ^ a.2
  have P : (A.image F).card < A.card := by
    let ball := (range (N * L)).biUnion (sphere cs)
    have sub : A.image F ⊆ ball := by
      intro w hw
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hw
      simp only [A,mem_product,mem_range] at hij
      refine mem_biUnion.mpr ⟨_,mem_range.mpr ?_, (mem_sphere cs _).mpr rfl⟩
      change cs.length (h ^ i * t * h ^ j) < N * L
      have u := cs.length_mul_le (h ^ i * t) (h ^ j)
      have v := cs.length_mul_le (h ^ i) t
      rw [st j] at u
      rw [st i] at v
      have hN : 1 ≤ N := by unfold N; omega
      unfold L
      nlinarith [Nat.mul_le_mul_right (cs.length h) (Nat.le_of_lt hij.1),
        Nat.mul_le_mul_right (cs.length h) (Nat.le_of_lt hij.2),
        Nat.mul_le_mul_right (cs.length t) hN]
    have hball : ball.card ≤ ∑ _ ∈ range (N*L), B :=
      (card_biUnion_le).trans (sum_le_sum fun i _ => bd i)
    refine lt_of_le_of_lt ((card_le_card sub).trans hball) ?_
    simp only [sum_const,card_range, smul_eq_mul, A, card_product]
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (show L*B < N by unfold N;omega) (by unfold N;omega)
  obtain ⟨⟨i,j⟩,_,⟨p,q⟩,_,ne,eq⟩ := exists_ne_map_eq_of_card_image_lt P
  change h ^ i * t * h ^ j = h ^ p * t * h ^ q at eq
  rcases lt_trichotomy p i with lt|rfl|gt
  · exact ⟨i,j,p,q,Or.inl ⟨lt,eq⟩⟩
  · exact ⟨p,j,p,q,Or.inr ⟨fun h => ne (Prod.ext rfl h), rfl,eq⟩⟩
  · exact ⟨p,q,i,j,Or.inl ⟨gt,eq.symm⟩⟩
end Descent158
end
end

-- Loops158
section
noncomputable section
namespace Descent158.Machine
open Finset
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  {cs : CoxeterSystem M W} {Q : Type*} (A : Machine cs Q)
theorem read_path {k : ℕ} {q j : Q} (p : A.path k q j) :
    ∃ h : W, cs.length h ≤ k ∧ ∀ w : W, A.state w = q →
      cs.length (w*h) = cs.length w + k ∧ A.state (w*h) = j := by
  induction k generalizing q with
  | zero =>
    change q = j at p
    subst q
    exact ⟨1,by simp,fun w hw => by simp [hw]⟩
  | succ k ih =>
    obtain ⟨s,hs,r⟩ := p
    obtain ⟨b,lb,hb⟩ := ih r
    refine ⟨cs.simple s * b,?_,?_⟩
    · have h := cs.length_mul_le (cs.simple s) b
      rw [cs.length_simple] at h
      omega
    intro w hw
    subst q
    rw [A.letters] at hs
    obtain ⟨l,e⟩ := hb _ (A.advance _ _ hs).symm
    rw [← mul_assoc]
    exact ⟨by rw [l, (mem_up cs).mp hs];omega, e⟩
theorem straight_of_loop {k : ℕ} {w : W} (p : A.path k (A.state w) (A.state w)) :
    ∃ h : W, Straight cs h ∧ cs.length h = k := by
  obtain ⟨h,hi,hh⟩ := A.read_path p
  have E (m : ℕ) : cs.length (w * h ^ m) = cs.length w + m*k ∧
      A.state (w * h ^ m) = A.state w := by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨l,t⟩ := hh _ ih.2
      rw [pow_succ,← mul_assoc]
      exact ⟨by rw [l,ih.1,Nat.succ_mul,add_assoc],t⟩
  have lo (m : ℕ) : m*k ≤ cs.length (h ^ m) := by
    have := cs.length_mul_le w (h ^ m)
    rw [(E m).1] at this
    omega
  have he : cs.length h = k := le_antisymm hi (by simpa using lo 1)
  refine ⟨h,?_,he⟩
  intro n
  rw [he]
  refine le_antisymm ?_ (lo n)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (cs.length_mul_le _ _).trans (Nat.add_le_add ih hi)
theorem odd_straight (live : ∀ q, (A.avail q).Nonempty)
    {k : ℕ} (same : A.common k) :
    ∃ h : W, Straight cs h ∧ cs.length h % 2 = 1 := by
  have reach (n : ℕ) (q : Q) : ∃ j, A.path n q j := by
    induction n generalizing q with
    | zero => exact ⟨q,rfl⟩
    | succ n ih =>
      obtain ⟨s,hs⟩ := live q
      obtain ⟨j,hj⟩ := ih (A.step q s)
      exact ⟨j,s,hs,hj⟩
  obtain ⟨q,p⟩ := reach k (A.state 1)
  obtain ⟨w,_,hw⟩ := A.read_path p
  obtain ⟨_,rfl⟩ := hw 1 rfl
  by_cases odd : k%2=1
  · obtain ⟨h,st,l⟩ := A.straight_of_loop (same _ (A.state (1*w)) _ p)
    exact ⟨h,st,by omega⟩
  · obtain ⟨s,hs⟩ := live (A.state (1*w))
    have r : A.path (k+1) (A.state (1*w)) (A.state (1*w)) :=
      ⟨s,hs,same _ _ _ p⟩
    obtain ⟨h,st,l⟩ := A.straight_of_loop r
    exact ⟨h,st,by omega⟩
end Descent158.Machine
end
end

-- DescentPersist159
section
noncomputable section
namespace DescentPersist159
open CoxeterSystem Finset TitsExchange159 SingleDescent159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
omit [Fintype S] in
lemma cEntry_nonpos_of_ne (M : CoxeterMatrix S) {s i : S} (hsi : s ≠ i) :
    cEntry M s i ≤ 0 := by
  unfold cEntry
  rw [if_neg hsi]
  by_cases hm : M s i = 0
  · simp [hm]
  · rw [if_neg hm]
    have hm2 : 2 ≤ M s i := coxeter_two_le M hsi hm
    have hcos : 0 ≤ Real.cos (Real.pi / (M s i : ℝ)) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have hpos : 0 < Real.pi / (M s i : ℝ) := div_pos Real.pi_pos (by positivity)
        linarith [Real.pi_pos]
      · have hm2r : (2 : ℝ) ≤ (M s i : ℝ) := by exact_mod_cast hm2
        exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) hm2r
    linarith
omit [Fintype S] in
lemma cEntry_eq_zero_of_two (M : CoxeterMatrix S) {a b : S} (hab : a ≠ b) (h2 : M a b = 2) :
    cEntry M a b = 0 := by
  unfold cEntry
  rw [if_neg hab, if_neg (by omega), h2]
  simp [Real.cos_pi_div_two]
lemma isNegVec_titsRep_of_isRightDescent {x : W} {i : S} (hi : cs.IsRightDescent x i) :
    IsNegVec (titsRep cs x (Pi.single i 1)) := by
  have hni : ¬ cs.IsRightDescent (x * cs.simple i) i :=
    (cs.isRightDescent_iff_not_isRightDescent_mul).mp hi
  have hpos := titsRep_pos_of_not_isRightDescent cs (x * cs.simple i) i hni
  have heq : -(titsRep cs x (Pi.single i 1)) = titsRep cs (x * cs.simple i) (Pi.single i 1) := by
    rw [map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
  unfold IsNegVec
  rw [heq]
  exact hpos
lemma isRightDescent_of_isNegVec_titsRep {x : W} {i : S}
    (hn : IsNegVec (titsRep cs x (Pi.single i 1))) :
    cs.IsRightDescent x i := by
  by_contra hni
  have hp := titsRep_pos_of_not_isRightDescent cs x i hni
  apply hp.2; ext r
  have h1 : 0 ≤ titsRep cs x (Pi.single i 1) r := hp.1 r
  have h2 : 0 ≤ -(titsRep cs x (Pi.single i 1) r) := hn.1 r
  change titsRep cs x (Pi.single i 1) r = 0
  linarith
theorem isRightDescent_mul_of_ne {x : W} {i s : S} (his : i ≠ s)
    (hi : cs.IsRightDescent x i) (hs : cs.IsRightDescent x s) :
    cs.IsRightDescent (x * cs.simple s) i := by
  apply isRightDescent_of_isNegVec_titsRep cs
  have hni : IsNegVec (titsRep cs x (Pi.single i 1)) := isNegVec_titsRep_of_isRightDescent cs hi
  have hns : IsNegVec (titsRep cs x (Pi.single s 1)) := isNegVec_titsRep_of_isRightDescent cs hs
  have hs_act : sRefl M s (Pi.single i (1 : ℝ)) =
      (1 : ℝ) • Pi.single i (1 : ℝ) + (-2 * cEntry M s i) • Pi.single s (1 : ℝ) := by
    rw [sRefl_apply, bilin_single]
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hneg : -(titsRep cs (x * cs.simple s) (Pi.single i 1)) =
      (1 : ℝ) • (-(titsRep cs x (Pi.single i 1))) +
      (-2 * cEntry M s i) • (-(titsRep cs x (Pi.single s 1))) := by
    rw [map_mul, Module.End.mul_apply, titsRep_simple, hs_act, map_add, map_smul, map_smul]
    ext k
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc : 0 ≤ -2 * cEntry M s i := by
    have := cEntry_nonpos_of_ne M his.symm
    linarith
  unfold IsNegVec
  rw [hneg]
  exact isPosVec_add_smul hni hns zero_le_one hc (Or.inl zero_lt_one)
theorem down_erase_subset_down_mul {x : W} {s : S} (hs : s ∈ Descent158.down cs x) :
    (Descent158.down cs x).erase s ⊆ Descent158.down cs (x * cs.simple s) := by
  intro i hi
  have his : i ≠ s := (mem_erase.mp hi).1
  have hix : cs.IsRightDescent x i := (mem_filter.mp (mem_erase.mp hi).2).2
  have hsx : cs.IsRightDescent x s := (mem_filter.mp hs).2
  exact mem_filter.mpr ⟨mem_univ i, isRightDescent_mul_of_ne cs his hix hsx⟩
omit [Fintype S] in
lemma simple_comm_of_bond_two {a b : S} (h2 : M a b = 2) :
    cs.simple a * cs.simple b = cs.simple b * cs.simple a := by
  have h1 : (cs.simple a * cs.simple b) * (cs.simple a * cs.simple b) = 1 := by
    simpa [pow_two, h2] using cs.simple_mul_simple_pow a b
  have h2' := congrArg (cs.simple a * ·) h1
  simp only [← mul_assoc, cs.simple_mul_simple_self, one_mul, mul_one] at h2'
  have h3 := congrArg (cs.simple b * ·) h2'
  simp only [← mul_assoc, cs.simple_mul_simple_self, one_mul] at h3
  exact h3
theorem simple_mul_comm_of_isRightDescent {x : W} {i s : S} (his : i ≠ s)
    (hbond : M i s = 2 ∨ M i s = 0)
    (hi : cs.IsRightDescent x i) (hs : cs.IsRightDescent x s) :
    cs.simple i * cs.simple s = cs.simple s * cs.simple i := by
  have hm2 : M i s = 2 := by
    rcases hbond with h2 | h0
    · exact h2
    · exfalso
      have hfin : (parSub cs ({i, s} : Finset S) : Set W).Finite := by
        apply parSub_finite_of_rightDescent cs ({i, s} : Finset S) (u := x)
        intro k hk
        rcases mem_insert.mp hk with rfl | hks
        · exact hi
        · rw [mem_singleton.mp hks]; exact hs
      let seq : ℕ → W := fun n => cs.wordProd (alternatingWord i s (2 * n))
      have hmem : ∀ n : ℕ, seq n ∈ parSub cs ({i, s} : Finset S) := by
        intro n
        have hall : ∀ l : List S, (∀ a ∈ l, a ∈ ({i, s} : Finset S)) →
            cs.wordProd l ∈ parSub cs ({i, s} : Finset S) := by
          intro l hl
          induction l with
          | nil => simp
          | cons a t iht =>
            rw [wordProd_cons]
            exact Subgroup.mul_mem _
              (Subgroup.subset_closure ⟨a, hl a (by simp), rfl⟩)
              (iht fun c hc => hl c (by simp [hc]))
        apply hall
        intro a ha
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        have hk' : k < 2 * n := by simpa [length_alternatingWord] using hk
        rw [getElem_alternatingWord i s (2 * n) k hk']
        split_ifs <;> simp
      have hcoord : ∀ n : ℕ, titsRep cs (seq n) (Pi.single i 1) i = ((2 * n + 1 : ℕ) : ℝ) := by
        intro n
        have hcij : cEntry M i s = -1 := by simp [cEntry, his, h0]
        have hcji : cEntry M s i = -1 := by rw [cEntry_symm, hcij]
        have hrec : ∀ r : ℕ,
            titsRep cs (cs.wordProd (alternatingWord i s r)) (Pi.single i 1) =
              (if Even r then ((r + 1 : ℕ) : ℝ) • Pi.single i 1 + (r : ℝ) • Pi.single s 1
               else (r : ℝ) • Pi.single i 1 + ((r + 1 : ℕ) : ℝ) • Pi.single s 1) := by
          intro r
          induction r with
          | zero => simp [alternatingWord]
          | succ r ih =>
            rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply,
              titsRep_simple, ih]
            by_cases he : Even r
            · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
              simp only [he, he', ↓reduceIte]
              rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
                bilin_single, bilin_single, hcji, cEntry_self]
              ext t
              by_cases hti : t = i <;> by_cases hts : t = s
              · exfalso; exact his (hti.symm.trans hts)
              · simp [hti, his]
              · simp [hts, his.symm]; ring
              · simp [hti, hts]
            · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
              simp only [he, he', ↓reduceIte]
              rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
                bilin_single, bilin_single, hcij, cEntry_self]
              ext t
              by_cases hti : t = i <;> by_cases hts : t = s
              · exfalso; exact his (hti.symm.trans hts)
              · simp [hti, his]; ring
              · simp [hts, his.symm]
              · simp [hti, hts]
        have he : Even (2 * n) := even_two_mul n
        have h := congrFun (hrec (2 * n)) i
        simp [he, his] at h
        simpa [seq] using h
      have hinj : Function.Injective seq := by
        intro n₁ n₂ h
        have hc1 := hcoord n₁
        have hc2 := hcoord n₂
        rw [h] at hc1
        have hnat : 2 * n₁ + 1 = 2 * n₂ + 1 := by exact_mod_cast (hc1.symm.trans hc2)
        omega
      have hinf : (Set.range seq).Infinite := Set.infinite_range_of_injective hinj
      exact hinf (hfin.subset (by rintro _ ⟨n, rfl⟩; exact hmem n))
  exact simple_comm_of_bond_two cs hm2
lemma titsRep_eq_single_of_comm_parSub {J : Finset S} {a : S}
    (haJ : a ∉ J) (hcomm : ∀ b ∈ J, M a b = 2) {v : W} (hv : v ∈ parSub cs J) :
    titsRep cs v (Pi.single a 1) = Pi.single a 1 := by
  refine Subgroup.closure_induction
    (p := fun u _ => titsRep cs u (Pi.single a 1) = Pi.single a 1) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨b, hbJ, rfl⟩
    have hba : b ≠ a := fun h => haJ (h ▸ hbJ)
    have h0 : cEntry M b a = 0 := cEntry_eq_zero_of_two M hba (by rw [M.symmetric]; exact hcomm b hbJ)
    rw [titsRep_simple, sRefl_apply, bilin_single, h0]
    simp
  · simp
  · intro u₁ u₂ _ _ ih₁ ih₂
    rw [map_mul, Module.End.mul_apply, ih₂, ih₁]
  · intro u _ ih
    have h1 := congrArg (titsRep cs u⁻¹) ih
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
    exact h1.symm
lemma factor_disconnected {I J : Finset S} (hcov : I ∪ J = univ)
    (hcomm : ∀ a ∈ I, ∀ b ∈ J, M a b = 2) (w : W) :
    ∃ u ∈ parSub cs I, ∃ v ∈ parSub cs J, w = u * v := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  induction ω with
  | nil => exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
  | cons s t ih =>
    obtain ⟨u, huI, v, hvJ, hprod⟩ := ih
    rw [wordProd_cons, hprod]
    have hmem : s ∈ I ∪ J := by rw [hcov]; exact mem_univ s
    rcases mem_union.mp hmem with hsI | hsJ
    · refine ⟨cs.simple s * u, Subgroup.mul_mem _
        (Subgroup.subset_closure ⟨s, hsI, rfl⟩) huI, v, hvJ, by group⟩
    · have hsu : cs.simple s * u = u * cs.simple s := by
        refine Subgroup.closure_induction
          (p := fun x _ => cs.simple s * x = x * cs.simple s) ?_ ?_ ?_ ?_ huI
        · rintro _ ⟨a, haI, rfl⟩
          exact (simple_comm_of_bond_two cs (hcomm a haI s hsJ)).symm
        · simp
        · intro x y _ _ ihx ihy
          calc cs.simple s * (x * y) = (cs.simple s * x) * y := by group
            _ = x * (cs.simple s * y) := by rw [ihx]; group
            _ = (x * y) * cs.simple s := by rw [ihy]; group
        · intro x _ ihx
          have h1 := congrArg (fun z => x⁻¹ * z * x⁻¹) ihx
          simpa [mul_assoc] using h1.symm
      refine ⟨u, huI, cs.simple s * v,
        Subgroup.mul_mem _ (Subgroup.subset_closure ⟨s, hsJ, rfl⟩) hvJ, ?_⟩
      calc cs.simple s * (u * v) = (cs.simple s * u) * v := by group
        _ = u * (cs.simple s * v) := by rw [hsu]; group
lemma path_of_isReduced {Q : Type*} (A : Descent158.Machine cs Q)
    (ω : List S) (hred : cs.IsReduced ω) :
    A.path ω.length (A.state 1) (A.state (cs.wordProd ω)) := by
  suffices hgen : ∀ (l : List S) (x : W),
      cs.length (x * cs.wordProd l) = cs.length x + l.length →
      A.path l.length (A.state x) (A.state (x * cs.wordProd l)) by
    have h1 := hgen ω 1 (by simpa using hred.eq)
    simpa using h1
  intro l
  induction l with
  | nil =>
    intro x _
    simp [Descent158.Machine.path]
  | cons s t ih =>
    intro x hlen
    rw [List.length_cons, wordProd_cons, ← mul_assoc] at hlen ⊢
    have hle1 : cs.length (x * cs.simple s) ≤ cs.length x + 1 := by
      have := cs.length_mul_le x (cs.simple s)
      rwa [cs.length_simple] at this
    have hle2 : cs.length (x * cs.simple s * cs.wordProd t) ≤
        cs.length (x * cs.simple s) + t.length :=
      (cs.length_mul_le _ _).trans (Nat.add_le_add_left (cs.length_wordProd_le t) _)
    have hstep : cs.length (x * cs.simple s) = cs.length x + 1 := by omega
    have htail : cs.length (x * cs.simple s * cs.wordProd t) =
        cs.length (x * cs.simple s) + t.length := by omega
    have hs_up : s ∈ Descent158.up cs x := (Descent158.mem_up cs).mpr hstep
    have hs_av : s ∈ A.avail (A.state x) := by rwa [A.letters]
    refine ⟨s, hs_av, ?_⟩
    rw [A.advance x s hs_up]
    exact ih (x * cs.simple s) htail
theorem not_common_of_disconnected_infinite
    {Q : Type*} (A : Descent158.Machine cs Q)
    (I J : Finset S) (hI : I.Nonempty) (hIJ : Disjoint I J) (hcov : I ∪ J = univ)
    (hcomm : ∀ a ∈ I, ∀ b ∈ J, M a b = 2)
    (hJinf : (parSub cs J : Set W).Infinite)
    {k : ℕ} : ¬ A.common k := by
  intro same
  have hex_long : ∃ x ∈ parSub cs J, k ≤ cs.length x := by
    by_contra hbd
    push Not at hbd
    let ball : Finset W := (Finset.range k).biUnion (Descent158.sphere cs)
    have hsub : (parSub cs J : Set W) ⊆ (ball : Set W) := by
      intro x hx
      have hlt : cs.length x < k := hbd x hx
      exact mem_coe.mpr (mem_biUnion.mpr ⟨cs.length x, mem_range.mpr hlt,
        (Descent158.mem_sphere cs _).mpr rfl⟩)
    exact hJinf (ball.finite_toSet.subset hsub)
  obtain ⟨x, hxJ, hxk⟩ := hex_long
  obtain ⟨ω, hωJ, hωred, rfl⟩ := exists_isReduced_in_K cs J hxJ
  have hklen : k ≤ ω.length := by rwa [← hωred.eq]
  set ω' := ω.take k
  have hω'red : cs.IsReduced ω' := hωred.take k
  have hω'len : ω'.length = k := List.length_take_of_le hklen
  have hω'J : ∀ s ∈ ω', s ∈ J := fun s hs => hωJ s (List.mem_of_mem_take hs)
  set b := cs.wordProd ω'
  have hbJ : b ∈ parSub cs J := by
    have hall : ∀ l : List S, (∀ s ∈ l, s ∈ J) → cs.wordProd l ∈ parSub cs J := by
      intro l hl
      induction l with
      | nil => simp
      | cons s t iht =>
        rw [wordProd_cons]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨s, hl s (by simp), rfl⟩)
          (iht fun c hc => hl c (by simp [hc]))
    exact hall ω' hω'J
  have hpath1 : A.path k (A.state 1) (A.state b) := by
    have hp := path_of_isReduced cs A ω' hω'red
    rwa [hω'len] at hp
  have hI_avail : ∀ a ∈ I, a ∈ A.avail (A.state b) := by
    intro a haI
    have hJsub : J ⊆ univ.erase a := by
      intro s hsJ
      exact mem_erase.mpr ⟨fun h => (Finset.disjoint_left.mp hIJ haI) (h ▸ hsJ), mem_univ s⟩
    have hb_er : b ∈ parSub cs (univ.erase a) :=
      Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr hJsub)) hbJ
    have hnd : ¬ cs.IsRightDescent b a := not_isRightDescent_of_mem_parSub_erase cs a hb_er
    rw [A.letters]
    exact mem_filter.mpr ⟨mem_univ a, hnd⟩
  obtain ⟨a₀, ha₀I⟩ := hI
  have hpath2 : A.path k (A.state (cs.simple a₀)) (A.state b) := same _ _ _ hpath1
  obtain ⟨v, hvle, hvspec⟩ := A.read_path hpath2
  obtain ⟨hlen_av, hstate_av⟩ := hvspec (cs.simple a₀) rfl
  rw [cs.length_simple] at hlen_av
  obtain ⟨vI, hvI, vJ, hvJ, rfl⟩ := factor_disconnected cs hcov hcomm v
  set u := cs.simple a₀ * vI
  have huI : u ∈ parSub cs I :=
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a₀, ha₀I, rfl⟩) hvI
  have hu_ne : u ≠ 1 := by
    intro hu1
    have hvI_eq : vI = cs.simple a₀ := by
      have h1 := congrArg (cs.simple a₀ * ·) hu1
      simpa [u, ← mul_assoc, cs.simple_mul_simple_self] using h1
    have hprod_eq : cs.simple a₀ * (vI * vJ) = vJ := by
      rw [← mul_assoc]; exact by rw [show cs.simple a₀ * vI = 1 from hu1, one_mul]
    have hJsub : J ⊆ univ.erase a₀ := by
      intro s hsJ
      exact mem_erase.mpr ⟨fun h => (Finset.disjoint_left.mp hIJ ha₀I) (h ▸ hsJ), mem_univ s⟩
    have hvJ_inv : vJ⁻¹ ∈ parSub cs (univ.erase a₀) :=
      Subgroup.inv_mem _ (Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr hJsub)) hvJ)
    have hnd_inv : ¬ cs.IsRightDescent vJ⁻¹ a₀ :=
      not_isRightDescent_of_mem_parSub_erase cs a₀ hvJ_inv
    have hnd_left : ¬ cs.IsLeftDescent vJ a₀ := by
      rwa [cs.isRightDescent_inv_iff] at hnd_inv
    have hlen_v : cs.length (vI * vJ) = cs.length vJ + 1 := by
      rw [hvI_eq]
      exact cs.not_isLeftDescent_iff.mp hnd_left
    rw [hprod_eq] at hlen_av
    omega
  obtain ⟨a₁, ha₁_desc⟩ := cs.exists_rightDescent_of_ne_one hu_ne
  have ha₁I : a₁ ∈ I := by
    have hmem : a₁ ∈ I ∪ J := by rw [hcov]; exact mem_univ a₁
    rcases mem_union.mp hmem with h | ha₁J
    · exact h
    · exfalso
      have hIsub : I ⊆ univ.erase a₁ := by
        intro s hsI
        exact mem_erase.mpr ⟨fun h => (Finset.disjoint_left.mp hIJ hsI) (h ▸ ha₁J), mem_univ s⟩
      have hu_er : u ∈ parSub cs (univ.erase a₁) :=
        Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr hIsub)) huI
      exact not_isRightDescent_of_mem_parSub_erase cs a₁ hu_er ha₁_desc
  have ha₁_notJ : a₁ ∉ J := Finset.disjoint_left.mp hIJ ha₁I
  have htits_vJ : titsRep cs vJ (Pi.single a₁ 1) = Pi.single a₁ 1 :=
    titsRep_eq_single_of_comm_parSub cs ha₁_notJ (fun b hbJ => hcomm a₁ ha₁I b hbJ) hvJ
  have hdesc_uv : cs.IsRightDescent (cs.simple a₀ * (vI * vJ)) a₁ := by
    rw [← mul_assoc]
    apply isRightDescent_of_isNegVec_titsRep cs
    rw [map_mul, Module.End.mul_apply, htits_vJ]
    exact isNegVec_titsRep_of_isRightDescent cs ha₁_desc
  have hav : a₁ ∈ A.avail (A.state (cs.simple a₀ * (vI * vJ))) := by
    rw [hstate_av]; exact hI_avail a₁ ha₁I
  rw [A.letters] at hav
  exact (mem_filter.mp hav).2 hdesc_uv
theorem not_common_of_disconnected [Infinite W]
    {Q : Type*} (A : Descent158.Machine cs Q)
    (I J : Finset S) (hI : I.Nonempty) (hJ : J.Nonempty)
    (hIJ : Disjoint I J) (hcov : I ∪ J = univ)
    (hcomm : ∀ a ∈ I, ∀ b ∈ J, M a b = 2)
    {k : ℕ} : ¬ A.common k := by
  by_cases hJinf : (parSub cs J : Set W).Infinite
  · exact not_common_of_disconnected_infinite cs A I J hI hIJ hcov hcomm hJinf
  · rw [Set.not_infinite] at hJinf
    have hIinf : (parSub cs I : Set W).Infinite := by
      intro hIfin
      have hWfin : (Set.univ : Set W).Finite := by
        have hsub : (Set.univ : Set W) ⊆
            (fun p : W × W => p.1 * p.2) '' ((parSub cs I : Set W) ×ˢ (parSub cs J : Set W)) := by
          intro w _
          obtain ⟨u, hu, v, hv, rfl⟩ := factor_disconnected cs hcov hcomm w
          exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
        exact ((hIfin.prod hJinf).image _).subset hsub
      exact Set.infinite_univ hWfin
    exact not_common_of_disconnected_infinite cs A J I hJ hIJ.symm
      (by rw [Finset.union_comm]; exact hcov)
      (fun b hb a ha => by rw [M.symmetric]; exact hcomm a ha b hb) hIinf
theorem not_common_of_live_disconnected
    {Q : Type*} (A : Descent158.Machine cs Q)
    (I J : Finset S) (hI : I.Nonempty) (hJ : J.Nonempty)
    (hIJ : Disjoint I J) (hcov : I ∪ J = univ)
    (hcomm : ∀ a ∈ I, ∀ b ∈ J, M a b = 2)
    (live : ∀ q, (A.avail q).Nonempty)
    {k : ℕ} : ¬ A.common k := by
  have hunb : ∀ n : ℕ, ∃ w : W, cs.length w = n := by
    intro n
    induction n with
    | zero => exact ⟨1, cs.length_one⟩
    | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨s, hs⟩ := live (A.state w)
      rw [A.letters] at hs
      exact ⟨w * cs.simple s, by rw [(Descent158.mem_up cs).mp hs, hw]⟩
  have : Infinite W := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have : Fintype W := Fintype.ofFinite W
    obtain ⟨m, _, hm⟩ := (univ : Finset W).exists_max_image cs.length ⟨1, mem_univ 1⟩
    obtain ⟨w, hw⟩ := hunb (cs.length m + 1)
    have hle := hm w (mem_univ w)
    omega
  exact not_common_of_disconnected cs A I J hI hJ hIJ hcov hcomm
end DescentPersist159
end
end

-- Roots159
section
noncomputable section
namespace Hidden159
open TitsExchange159 DescentPersist159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
def roots : Set (S → ℝ) :=
  {v | IsPosVec v ∧ ∃ (w : W) (i : S), titsRep cs w (Pi.single i 1) = v}
def inv (w : W) : Set (S → ℝ) :=
  {v | v ∈ roots cs ∧ IsNegVec (titsRep cs w v)}
def small (a b : S) : Set (S → ℝ) :=
  {q | q ∈ roots cs ∧ q a = 0 ∧ q b = 0}
theorem roots_nz : (0 : S → ℝ) ∉ roots cs := fun h => h.1.2 rfl
theorem single_pos (i : S) : Pi.single i (1 : ℝ) ∈ roots cs :=
  ⟨isPosVec_single i,1,i,by rw [map_one]; rfl⟩
def act (w : W) : (S → ℝ) ≃ₗ[ℝ] (S → ℝ) where
  toLinearMap := titsRep cs w
  invFun := titsRep cs w⁻¹
  left_inv v := by
    change titsRep cs w⁻¹ (titsRep cs w v) = v
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl
  right_inv v := by
    change titsRep cs w (titsRep cs w⁻¹ v) = v
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl
theorem act_root (w : W) {v : S → ℝ} (h : v ∈ roots cs) (hp : IsPosVec (act cs w v)) :
    act cs w v ∈ roots cs := by
  obtain ⟨x,i,rfl⟩ := h.2
  exact ⟨hp,w*x,i,by rw [map_mul,Module.End.mul_apply]; rfl⟩
def turn (a b : S) := act cs (cs.simple a * cs.simple b)
def firstCut (a b : S) : (S → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj b - (3 : ℝ) • LinearMap.proj a : (S → ℝ) →ₗ[ℝ] ℝ).comp (turn cs a b).symm.toLinearMap
def nextCut (a b : S) : (S → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj a).comp (turn cs a b).symm.toLinearMap
theorem first_turn (a b : S) (q : S → ℝ) :
    firstCut cs a b (turn cs a b q) = q b - 3 * q a := by
  change (turn cs a b).symm (turn cs a b q) b -
    3 * (turn cs a b).symm (turn cs a b q) a = _
  rw [LinearEquiv.symm_apply_apply]
theorem next_turn (a b : S) (q : S → ℝ) :
    nextCut cs a b (turn cs a b q) = q a := by
  change (turn cs a b).symm (turn cs a b q) a = _
  rw [LinearEquiv.symm_apply_apply]
theorem turn_eq (a b : S) (q : S → ℝ) :
    turn cs a b q = sRefl M a (sRefl M b q) := by
  change titsRep cs _ _ = _
  rw [map_mul,Module.End.mul_apply,titsRep_simple,titsRep_simple]
omit [Fintype S] in
theorem pos_of_fixed {a b : S} {q v : S → ℝ} (h : IsPosVec v)
    (nq : q ≠ 0) (qa : q a = 0) (qb : q b = 0)
    (fix : ∀ i, i ≠ a → i ≠ b → v i = q i) : IsPosVec q := by
  refine ⟨fun i => ?_,nq⟩
  by_cases ha : i = a
  · exact (ha ▸ qa : q i = 0).ge
  by_cases hb : i = b
  · exact (hb ▸ qb : q i = 0).ge
  exact (fix i ha hb) ▸ h.1 i
theorem turn_fixed (a b : S) (q : S → ℝ) (i : S) (ha : i ≠ a) (hb : i ≠ b) :
    turn cs a b q i = q i := by
  simp [turn_eq,sRefl_apply,ha,hb]
theorem small_core (a b : S) (q : S → ℝ) :
    q ∈ small cs a b ↔
      turn cs a b q ∈ core (roots cs) (firstCut cs a b) (nextCut cs a b) := by
  constructor
  · rintro ⟨hr,qa,qb⟩
    refine ⟨⟨?_,by rw [first_turn,qa,qb]; simp⟩,by rw [next_turn,qa]⟩
    apply act_root cs _ hr
    change IsPosVec (turn cs a b q)
    obtain ⟨v,i,hvi⟩ := hr.2
    have sc := titsRep_root_pos_or_neg cs (cs.simple a * cs.simple b * v) i
    rw [map_mul,Module.End.mul_apply,hvi] at sc
    change IsPosVec (turn cs a b q) ∨ IsNegVec (turn cs a b q) at sc
    refine sc.resolve_right (fun hn => hr.1.2 ?_)
    ext k
    by_cases hka : k = a
    · exact hka ▸ qa
    by_cases hkb : k = b
    · exact hkb ▸ qb
    have hk : 0 ≤ -turn cs a b q k := hn.1 k
    rw [turn_fixed cs a b q k hka hkb] at hk
    exact le_antisymm (neg_nonneg.mp hk) (hr.1.1 k)
  rintro ⟨⟨hr,hf⟩,hg⟩
  rw [next_turn] at hg
  rw [first_turn,hg,mul_zero,sub_zero] at hf
  have hn : q ≠ 0 := by
    intro he
    exact hr.1.2 (by rw [he,map_zero])
  have hp := pos_of_fixed hr.1 hn hg hf (turn_fixed cs a b q)
  refine ⟨?_,hg,hf⟩
  let w := cs.simple a * cs.simple b
  have e : act cs w⁻¹ (turn cs a b q) = q := (turn cs a b).symm_apply_apply q
  exact e ▸ act_root cs w⁻¹ hr (e.symm ▸ hp)
end Hidden159
end
end

-- Guards159
section
noncomputable section
namespace Hidden159
open TitsExchange159 DescentPersist159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
open SingleDescent159
variable {a b : S}
theorem left_guard (hab : a ≠ b) (h0 : M a b = 0) :
    Pi.single a (1 : ℝ) ∈ front (roots cs) (firstCut cs a b) (nextCut cs a b) := by
  refine mem_front.mpr ⟨single_pos cs a,Or.inl ?_⟩
  have hc : cEntry M b a = -1 := by rw [cEntry_symm]; simp [cEntry,hab,h0]
  have invq : (turn cs a b).symm (Pi.single a (1 : ℝ)) = - sRefl M b (Pi.single a 1) := by
    change titsRep cs (cs.simple a * cs.simple b)⁻¹ (Pi.single a 1) = _
    rw [mul_inv_rev,cs.inv_simple,cs.inv_simple,map_mul,Module.End.mul_apply,
      titsRep_simple,titsRep_simple,sRefl_single_self,map_neg]
  change 0 < (turn cs a b).symm (Pi.single a 1) b - 3 * (turn cs a b).symm (Pi.single a 1) a
  rw [invq,sRefl_apply,bilin_single,hc]
  norm_num [hab,hab.symm]
def rightGuard (a b : S) := titsRep cs (cs.simple a) (Pi.single b 1)
theorem right_pos (hab : a ≠ b) : rightGuard cs a b ∈ roots cs := by
  have h : cs.simple a ∈ parSub cs (Finset.univ.erase b) :=
    Subgroup.subset_closure ⟨a,Finset.mem_erase.mpr ⟨hab,Finset.mem_univ _⟩,rfl⟩
  exact ⟨titsRep_pos_of_not_isRightDescent cs _ _
    (not_isRightDescent_of_mem_parSub_erase cs b h),cs.simple a,b,rfl⟩
theorem right_guard (hab : a ≠ b) :
    rightGuard cs a b ∉ front (roots cs) (firstCut cs a b) (nextCut cs a b) ∪
      core (roots cs) (firstCut cs a b) (nextCut cs a b) := by
  have e : turn cs a b (-Pi.single b (1 : ℝ)) = rightGuard cs a b := by
    rw [turn_eq,map_neg,sRefl_single_self,neg_neg,rightGuard,titsRep_simple]
  have neg : firstCut cs a b (rightGuard cs a b) < 0 := by
    rw [← e,first_turn]
    norm_num [hab]
  rintro (hp|ht)
  · exact hp.2.elim (not_lt.mpr neg.le) (fun h => neg.ne h.1.2)
  exact neg.ne ht.1.2
theorem find_descent (w : W) {q : S → ℝ} (pos : IsPosVec q)
    (neg : IsNegVec (titsRep cs w q)) :
    ∃ i, 0 < q i ∧ cs.IsRightDescent w i := by
  by_contra! h
  have exp : q = ∑ i : S, q i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  apply neg.2
  ext k
  change -(titsRep cs w q k) = 0
  refine le_antisymm (neg_nonpos.mpr ?_) (neg.1 k)
  rw [exp,map_sum,Finset.sum_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  rcases (pos.1 i).eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
  exact mul_nonneg hp.le ((titsRep_pos_of_not_isRightDescent cs w i (h i hp)).1 k)
end Hidden159
end
end

-- SupportRestriction159
section
noncomputable section
namespace SupportRestriction159
open CoxeterSystem Finset TitsExchange159 DescentPersist159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
theorem not_joint_descent_of_zero {x : W} {a b : S} (hab : a ≠ b) (h0 : M a b = 0)
    (ha : cs.IsRightDescent x a) (hb : cs.IsRightDescent x b) : False := by
  have hcomm : cs.simple a * cs.simple b = cs.simple b * cs.simple a :=
    simple_mul_comm_of_isRightDescent cs hab (Or.inr h0) ha hb
  have hrep := congrArg (fun u => titsRep cs u (Pi.single a (1 : ℝ)) b) hcomm
  have hcab : cEntry M a b = -1 := by simp [cEntry, hab, h0]
  have hcba : cEntry M b a = -1 := by rw [cEntry_symm, hcab]
  simp only [map_mul, Module.End.mul_apply, titsRep_simple] at hrep
  have hlhs : sRefl M a (sRefl M b (Pi.single a (1 : ℝ))) b = 2 := by
    rw [sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hab.symm, mul_zero, sub_zero,
      sRefl_apply, bilin_single, hcba, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hab.symm, Pi.single_eq_same]
    ring
  have hrhs : sRefl M b (sRefl M a (Pi.single a (1 : ℝ))) b = -2 := by
    rw [sRefl_single_self, map_neg, Pi.neg_apply, sRefl_apply, bilin_single, hcba,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hab.symm, Pi.single_eq_same]
    ring
  linarith
def bilinForm (M : CoxeterMatrix S) (v y : S → ℝ) : ℝ :=
  ∑ i : S, v i * bilin M i y
lemma bilinForm_sRefl (M : CoxeterMatrix S) (k : S) (v y : S → ℝ) :
    bilinForm M (sRefl M k v) (sRefl M k y) = bilinForm M v y := by
  unfold bilinForm
  have h1 : ∀ i : S, sRefl M k v i * bilin M i (sRefl M k y) =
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
  have hsum : ∑ i : S, 2 * cEntry M i k * v i * bilin M k y = 2 * bilin M k v * bilin M k y := by
    calc ∑ i : S, 2 * cEntry M i k * v i * bilin M k y
      _ = (∑ i : S, cEntry M k i * v i) * (2 * bilin M k y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [cEntry_symm]; ring
      _ = 2 * bilin M k v * bilin M k y := by unfold bilin; ring
  rw [hsum]; ring
theorem bilinForm_titsRep (x : W) (v y : S → ℝ) :
    bilinForm M (titsRep cs x v) (titsRep cs x y) = bilinForm M v y := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective x
  induction ω generalizing v y with
  | nil => simp
  | cons k ω ih =>
    rw [wordProd_cons, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple]
    rw [bilinForm_sRefl, ih]
lemma bilinForm_single_self (M : CoxeterMatrix S) (i : S) :
    bilinForm M (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := by
  unfold bilinForm
  simp [Pi.single_apply, bilin_single, cEntry_self]
lemma bilinForm_root (w : W) (i : S) :
    bilinForm M (titsRep cs w (Pi.single i 1)) (titsRep cs w (Pi.single i 1)) = 1 := by
  rw [bilinForm_titsRep, bilinForm_single_self]
theorem exists_parSub_root_of_support {w : W} {i : S} (J : Finset S)
    (hpos : IsPosVec (titsRep cs w (Pi.single i 1)))
    (hsupp : ∀ j ∉ J, titsRep cs w (Pi.single i 1) j = 0) :
    ∃ h ∈ parSub cs J, ∃ k ∈ J,
      titsRep cs w (Pi.single i 1) = titsRep cs h (Pi.single k 1) := by
  suffices hgen : ∀ n : ℕ, ∀ (w : W) (i : S),
      IsPosVec (titsRep cs w (Pi.single i 1)) →
      (∀ j ∉ J, titsRep cs w (Pi.single i 1) j = 0) →
      (∃ v : W, cs.length v = n ∧ IsNegVec (titsRep cs v (titsRep cs w (Pi.single i 1)))) →
      ∃ h ∈ parSub cs J, ∃ k ∈ J,
        titsRep cs w (Pi.single i 1) = titsRep cs h (Pi.single k 1) by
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
    ·
      have hq'eq : sRefl M t q = titsRep cs (cs.simple t * w) (Pi.single i 1) := by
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
        obtain ⟨h', hh'J, k, hkJ, hrep'⟩ :=
          ih (cs.length z) (by omega) (cs.simple t * w) i hq'_pos hq'_supp ⟨z, rfl, hvneg'⟩
        refine ⟨cs.simple t * h',
          Subgroup.mul_mem _ (Subgroup.subset_closure ⟨t, htJ, rfl⟩) hh'J, k, hkJ, ?_⟩
        calc q = sRefl M t (sRefl M t q) := by
                rw [← Module.End.mul_apply, sRefl_mul_self, Module.End.one_apply]
          _ = titsRep cs (cs.simple t) (titsRep cs h' (Pi.single k 1)) := by
                rw [titsRep_simple, hq'eq, hrep']
          _ = titsRep cs (cs.simple t * h') (Pi.single k 1) := by
                rw [map_mul, Module.End.mul_apply]
      ·
        rw [← hq'eq] at hq'_neg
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
        refine ⟨1, Subgroup.one_mem _, t, htJ, ?_⟩
        rw [hqc, hc1, one_smul, map_one, Module.End.one_apply]
    ·
      have hbilin_le : bilin M t q ≤ 0 := by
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
end SupportRestriction159
end
end

-- Hidden159
section
noncomputable section
namespace Hidden159
open TitsExchange159 DescentPersist159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
open SupportRestriction159 SingleDescent159
variable {a b : S}
def remaining (a b : S) : Finset S := Finset.univ.filter fun i => i ≠ a ∧ i ≠ b
def parRoots (J : Finset S) : Set (S → ℝ) :=
  {v | IsPosVec v ∧ ∃ x ∈ parSub cs J, ∃ i ∈ J, v = titsRep cs x (Pi.single i 1)}
theorem small_eq (a b : S) :
    small cs a b = parRoots cs (remaining a b) := by
  ext q
  constructor
  · rintro ⟨⟨hp,w,i,rfl⟩,ha,hb⟩
    refine ⟨hp,exists_parSub_root_of_support cs (remaining a b) hp ?_⟩
    intro k hk
    by_cases h : k = a
    · exact h ▸ ha
    by_cases g : k = b
    · exact g ▸ hb
    exact (hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,g⟩)).elim
  rintro ⟨hp,x,hx,i,hi,rfl⟩
  have coord (j : S) (hj : j = a ∨ j = b) : titsRep cs x (Pi.single i 1) j = 0 := by
    have exc (k : S) (hk : k ∈ remaining a b) : k ≠ j := by
      obtain ⟨_,h,g⟩ := Finset.mem_filter.mp hk
      rcases hj with rfl|rfl
      · exact h
      · exact g
    have mem : x ∈ parSub cs (Finset.univ.erase j) := by
      refine Subgroup.closure_mono (Set.image_mono ?_) hx
      exact fun k hk => Finset.mem_erase.mpr ⟨exc k hk,Finset.mem_univ _⟩
    rw [titsRep_apply_eq_of_mem_parSub_erase cs j mem]
    simp [(exc i hi).symm]
  exact ⟨⟨hp,x,i,rfl⟩,coord a (Or.inl rfl),coord b (Or.inr rfl)⟩
abbrev slice (a b : S) := window (roots cs) (firstCut cs a b) (nextCut cs a b)
def parabolicIso (a b : S) :
    allBi (parRoots cs (remaining a b)) ≃o slice cs a b :=
  intervalIso (U := turn cs a b) (roots_nz cs) (by rw [← small_eq]; exact small_core cs a b)
theorem forced (hab : a ≠ b) (star : ∀ i, i ≠ b → M b i = 0) (w : W)
    (p : S → ℝ) (hp : p ∈ inv cs w)
    (ht : p ∈ core (roots cs) (firstCut cs a b) (nextCut cs a b)) :
    Pi.single a (1 : ℝ) ∈ inv cs w ∧ rightGuard cs a b ∈ inv cs w := by
  obtain ⟨q,rfl⟩ := (turn cs a b).surjective p
  have hs := (small_core cs a b q).mpr ht
  have hn : IsNegVec (titsRep cs (w * cs.simple a * cs.simple b) q) := by
    rw [mul_assoc,map_mul,Module.End.mul_apply]
    exact hp.2
  obtain ⟨i,hi,di⟩ := find_descent cs _ hs.1.1 hn
  have ib : i ≠ b := by rintro rfl; exact hi.ne' hs.2.2
  have db : cs.IsRightDescent (w * cs.simple a) b :=
    cs.isRightDescent_iff_not_isRightDescent_mul.mpr
      (fun h => not_joint_descent_of_zero cs ib.symm (star i ib) h di)
  have da : cs.IsRightDescent w a :=
    cs.isRightDescent_iff_not_isRightDescent_mul.mpr
      (fun h => not_joint_descent_of_zero cs hab.symm (star a hab) db h)
  have neg := isNegVec_titsRep_of_isRightDescent cs db
  rw [map_mul,Module.End.mul_apply] at neg
  exact ⟨⟨single_pos cs a,isNegVec_titsRep_of_isRightDescent cs da⟩,right_pos cs hab,neg⟩
theorem invisible (hab : a ≠ b) (star : ∀ i, i ≠ b → M b i = 0) (w : W)
    (A B : slice cs a b) :
    (inv cs w ⊆ A.val ↔ inv cs w ⊆ B.val) ∧
    (inv cs w ⊆ roots cs \ A.val ↔ inv cs w ⊆ roots cs \ B.val) := by
  refine hidden ?_ A B
  intro p hp ht
  obtain ⟨l,r⟩ := forced cs hab star w p hp ht
  exact ⟨⟨_,l,left_guard cs hab (by rw [M.symmetric]; exact star a hab)⟩,
    ⟨_,r,right_guard cs hab⟩⟩
end Hidden159
end
end

-- Inversions159
section
noncomputable section
namespace Double159
open Hidden159 TitsExchange159 DescentPersist159 SupportRestriction159 Finset
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
theorem norm {q : S → ℝ} (h : q ∈ roots cs) : bilinForm M q q = 1 := by
  obtain ⟨w,i,rfl⟩ := h.2
  exact bilinForm_root cs w i
theorem signs {q : S → ℝ} (h : q ∈ roots cs) (x : W) :
    IsPosVec (titsRep cs x q) ∨ IsNegVec (titsRep cs x q) := by
  obtain ⟨w,i,rfl⟩ := h.2
  rw [← Module.End.mul_apply,← map_mul]
  exact titsRep_root_pos_or_neg cs _ i
theorem flips {q : S → ℝ} (h : q ∈ roots cs) {a : S} (e : IsNegVec (sRefl M a q)) :
    q = Pi.single a 1 := by
  obtain ⟨c,hc,rfl⟩ := eq_smul_single_of_pos_of_sRefl_neg M h.1 e
  have E := norm cs h
  simp [bilinForm,Pi.single_apply,bilin_smul,bilin_single,cEntry_self] at E
  have eq : c = 1 := by nlinarith
  rw [eq,one_smul]
theorem finite_inv (w : W) : (Hidden159.inv cs w).Finite := by
  obtain ⟨l,rfl⟩ := cs.wordProd_surjective w
  induction l with
  | nil =>
    apply Set.finite_empty.subset
    intro q h
    obtain ⟨hq,hn⟩ := h
    simp only [cs.wordProd_nil,map_one,Module.End.one_apply] at hn
    exact (hq.1.2 (by
      ext k
      exact le_antisymm (neg_nonneg.mp (hn.1 k)) (hq.1.1 k))).elim
  | cons a l ih =>
    let x := cs.wordProd l
    apply (ih.insert ((act cs x).symm (Pi.single a 1))).subset
    intro q hq
    obtain ⟨hr,hn⟩ := hq
    rcases signs cs hr x with hp|hm
    · left
      apply (act cs x).injective
      rw [LinearEquiv.apply_symm_apply]
      apply flips cs (act_root cs x hr hp)
      rw [cs.wordProd_cons,map_mul,Module.End.mul_apply,titsRep_simple] at hn
      exact hn
    · exact Or.inr ⟨hr,hm⟩
end Double159
end
end

-- FiniteSign222
section
open Ind222.RankTwo TitsExchange159
open scoped Classical
namespace RootWall222
variable {I : Type} (M : CoxeterMatrix I)
theorem coe_simple (i : I) : ⇑(simpleRoot i) = Pi.single i (1 : ℝ) := by
  ext j
  simp only [simpleRoot_eq_single,Finsupp.single_apply,Pi.single_apply,eq_comm]
theorem entry (i j : I) : cartan M j i = 2 * cEntry M i j := by
  rw [cEntry_symm]
  by_cases e : j = i
  · subst j
    rw [cartan_diag,cEntry_self,mul_one]
  simp only [cartan,cEntry,if_neg e]
  split <;> ring
variable [Fintype I]
theorem coe_reflect (v : RootSpace I) (i : I) :
    ⇑(reflect M v i) = sRefl M i v := by
  have E : v.sum (fun j z => z * cartan M j i) = 2 * bilin M i v := by
    rw [Finsupp.sum_fintype v (fun j z => z * cartan M j i) (fun _ => zero_mul _),bilin,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [entry]
    ring
  rw [reflect,Finsupp.coe_sub,Finsupp.coe_smul,coe_simple,E,sRefl_apply]
theorem coe_word (w : List I) (v : RootSpace I) :
    ⇑(w.foldl (reflect M) v) =
      titsRep M.toCoxeterSystem (M.toCoxeterSystem.wordProd w.reverse) v := by
  induction w generalizing v with
  | nil => simp
  | cons i w ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,CoxeterSystem.wordProd_append,
      CoxeterSystem.wordProd_singleton,map_mul,Module.End.mul_apply,titsRep_simple,coe_reflect]
theorem finite_away : Away M := by
  intro i v hv ne
  let cs := M.toCoxeterSystem
  have hr : (v : I → ℝ) ∈ Hidden159.roots cs := by
    refine ⟨⟨hv.1,fun e => ne_zero_of_mem_positiveRoots hv ?_⟩,?_⟩
    · ext j
      exact congrFun e j
    · obtain ⟨j,w,eq⟩ := hv.2
      refine ⟨cs.wordProd w.reverse,j,?_⟩
      rw [← eq,coe_word,coe_simple]
  have sign := Double159.signs cs hr (cs.simple i)
  rw [titsRep_simple] at sign
  rcases sign with pos | neg
  · refine ⟨?_,?_⟩
    · rw [coe_reflect]
      exact pos.1
    · obtain ⟨j,w,eq⟩ := hv.2
      exact ⟨j,w ++ [i],by rw [List.foldl_append,eq]; rfl⟩
  · have eq := Double159.flips cs hr neg
    rw [← coe_simple] at eq
    exact (ne (Finsupp.ext (fun j => congrFun eq j))).elim
end RootWall222
end

-- Toggle222
section
open Ind222.RankTwo
namespace RootWall222
variable {I : Type} {M : CoxeterMatrix I} {i : I} {v u : RootSpace I}
  {a b : ℝ} {X : Set (RootSpace I)}
theorem toggle_mixed (p : Away M)
    (hc : ClosedInRoots (positiveRoots M) (positiveRoots M \ X))
    (hi : simpleRoot i ∉ X) (hv : v ∈ toggle M i X)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : a • simpleRoot i + b • v ∈ positiveRoots M) :
    a • simpleRoot i + b • v ∈ toggle M i X := by
  by_cases ne : a • simpleRoot i + b • v = simpleRoot i
  · rw [ne,toggle_on]
    exact hi
  rw [toggle_off _ hz ne]
  have hr := p i _ hz ne
  rw [reflect_pair,flip_simple] at hr ⊢
  have nb : b ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at hr
    exact neg_ray_out ha M i hr
  have nv : v ≠ simpleRoot i := by
    intro e
    rw [e,flip_simple,← add_smul] at hr
    exact neg_ray_out (add_nonneg ha hb) M i hr
  by_contra no
  have e : b⁻¹ • (a • (-simpleRoot i) + b • reflect M v i) +
      (b⁻¹ * a) • simpleRoot i = reflect M v i := by
    rw [smul_add, inv_smul_smul₀ nb]
    module
  have z := hc _ _ ⟨hr,no⟩ ⟨simpleRoot_mem_positiveRoots M i,hi⟩ b⁻¹ (b⁻¹ * a)
    (inv_nonneg.mpr hb) (mul_nonneg (inv_nonneg.mpr hb) ha)
    (by rw [e]; exact p i v hv.1 nv)
  rw [e] at z
  exact z.2 (hv.2.2 nv)
theorem toggle_closed (p : Away M)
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
    rw [e,flip_simple] at g
    apply neg_simple_out M i
    refine ⟨?_,?_⟩
    · intro j
      rw [g, Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply]
      exact add_nonneg (mul_nonneg ha ((sub ru).1 j)) (mul_nonneg hb ((sub rv).1 j))
    · exact ⟨i,[i],flip_simple M i⟩
  rw [toggle_off _ hz ne,reflect_pair]
  exact h _ _ ru rv a b ha hb (by rw [← reflect_pair]; exact p i _ hz ne)
def turn (p : Away M) (i : I) (x : Biclosed M) : Biclosed M := by
  refine ⟨toggle M i x.val,fun _ h => h.1,toggle_closed p x.2.1 x.2.2.1 x.2.2.2 i,?_⟩
  rw [toggle_compl p]
  apply toggle_closed p Set.sdiff_subset x.2.2.2
  rw [Set.sdiff_sdiff_cancel_left x.2.1]
  exact x.2.2.1
theorem turn_turn (p : Away M) (i : I) (x : Biclosed M) :
    turn p i (turn p i x) = x := by
  apply Subtype.ext
  ext v
  change v ∈ toggle M i (toggle M i x.val) ↔ _
  by_cases hv : v ∈ positiveRoots M
  · by_cases ne : v = simpleRoot i
    · subst v
      rw [toggle_on,toggle_on,not_not]
    · rw [toggle_off _ hv ne,toggle_off _ (p i v hv ne) (never_simple hv i),
        reflect_involutive]
  · exact iff_of_false (fun h => hv h.1) (fun h => hv (x.2.1 h))
end RootWall222
end

-- CrossingWall222
section
namespace Refinement222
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
end

-- RootWall222
section
open Ind222.RankTwo Refinement222
namespace RootWall222
variable {I : Type} {M : CoxeterMatrix I} {i : I} {x y : Biclosed M}
def SimpleSteps (M : CoxeterMatrix I) : Prop :=
  ∀ (i : I) (x y : Biclosed M), simpleRoot i ∉ x.val → simpleRoot i ∈ y.val →
    x ⋖ y → ∀ v ∈ y.val, v ≠ simpleRoot i → v ∈ x.val
theorem turn_mono (p : Away M) (side : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ y.val)
    (sub : x.val ⊆ y.val) : (turn p i x).val ⊆ (turn p i y).val :=
  fun _ h => ⟨h.1,fun e a => h.2.1 e (side.mpr a),fun e => sub (h.2.2 e)⟩
theorem turn_cross (p : Away M) (hx : simpleRoot i ∉ x.val) (hy : simpleRoot i ∈ y.val)
    (sub : x.val ⊆ y.val) : x.val ⊆ (turn p i y).val := by
  intro v hv
  have ne : v ≠ simpleRoot i := fun e => hx (e ▸ hv)
  have hr := x.2.1 hv
  have hp := p i v hr ne
  apply (toggle_off _ hr ne).mpr
  let c := v.sum fun j z => z * cartan M j i
  rcases le_total c 0 with hc|hc
  · have eq : (1:ℝ) • v + (-c) • simpleRoot i = reflect M v i := by
      rw [one_smul,neg_smul,← sub_eq_add_neg]
      rfl
    rw [← eq]
    exact y.2.2.1 _ _ (sub hv) hy _ _ zero_le_one (neg_nonneg.mpr hc) (eq.symm ▸ hp)
  · apply sub
    by_contra no
    have eq : (1:ℝ) • reflect M v i + c • simpleRoot i = v := by
      rw [one_smul,reflect, sub_add_cancel]
    have h := x.2.2.2 _ _ ⟨hp,no⟩ ⟨simpleRoot_mem_positiveRoots M i,hx⟩ _ _
      zero_le_one hc (by rw [eq]; exact hr)
    rw [eq] at h
    exact h.2 hv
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
theorem turn_up (p : Away M) (i : I) (x : Biclosed M) :
    simpleRoot i ∈ x.val ↔ (turn p i (botBiclosed M)).val ⊆ x.val := by
  constructor
  · intro hx v hv
    by_cases ne : v = simpleRoot i
    · exact ne.symm ▸ hx
    · exact False.elim (hv.2.2 ne)
  · intro sub
    exact sub ((toggle_on M i _).mpr (show simpleRoot i ∉ (botBiclosed M).val by simp [botBiclosed]))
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
end RootWall222
end

-- ExactObservation222
section
namespace Refinement222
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
end

-- ReflectedLaws222
section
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
end

-- RefineExact222
section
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
end

-- StrictMaps222
section
namespace Projection222
variable {A : Type*} [CompleteLattice A]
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
end

-- WallCriterion222
section
namespace Refinement222
variable {A B I : Type} [CompleteLattice A] {f : A → B}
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
end

-- SimpleCriterion222
section
open Ind222.RankTwo Refinement222
namespace RootWall222
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M}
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
theorem consequences (p : Away M) (c : SimpleSteps M) (L : CompleteLattice (Biclosed M))
    (ord : ∀ a b, L.le a b ↔ a.val ⊆ b.val) :
    @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  apply @wall_criterion (Biclosed M) I L (fun i x => simpleRoot i ∈ x.val)
    (turn p) (fun i => turn p i (botBiclosed M)) (fun i => turn p i (topBiclosed M))
    (root_wall p c L.toLattice ord)
  intro x y le
  apply reach p
  rwa [L.lt_iff_le_not_ge,ord,ord] at le
end RootWall222
end

-- Components222
section
namespace Components222
lemma simpleRoot_eq_single {I : Type*} (i : I) :
    Ind222.RankTwo.simpleRoot i = Finsupp.single i (1 : ℝ) := by
  unfold Ind222.RankTwo.simpleRoot
  congr
lemma cartan_diag {I : Type*} (M : CoxeterMatrix I) (i : I) :
    Ind222.RankTwo.cartan M i i = 2 := by
  simp [Ind222.RankTwo.cartan]
lemma cartan_eq_zero_of_eq_two {I : Type*} (M : CoxeterMatrix I) {i j : I} (h : M i j = 2) :
    Ind222.RankTwo.cartan M i j = 0 := by
  simp [Ind222.RankTwo.cartan, h, Real.cos_pi_div_two]
lemma reflect_involutive {I : Type*} (M : CoxeterMatrix I)
    (v : Ind222.RankTwo.RootSpace I) (i : I) :
    Ind222.RankTwo.reflect M (Ind222.RankTwo.reflect M v i) i = v := by
  set s : ℝ := v.sum fun j z => z * Ind222.RankTwo.cartan M j i
  have hsingle : s • Ind222.RankTwo.simpleRoot i = Finsupp.single i s := by
    rw [simpleRoot_eq_single, Finsupp.smul_single', mul_one]
  have hsum :
      (Ind222.RankTwo.reflect M v i).sum
        (fun j z => z * Ind222.RankTwo.cartan M j i) = -s := by
    change (v - s • Ind222.RankTwo.simpleRoot i).sum
      (fun j z => z * Ind222.RankTwo.cartan M j i) = -s
    rw [hsingle, Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _),
      Finsupp.sum_single_index (by simp), cartan_diag]
    ring
  change Ind222.RankTwo.reflect M v i -
    ((Ind222.RankTwo.reflect M v i).sum
      fun j z => z * Ind222.RankTwo.cartan M j i) •
      Ind222.RankTwo.simpleRoot i = v
  rw [hsum]
  change (v - s • Ind222.RankTwo.simpleRoot i) -
    (-s) • Ind222.RankTwo.simpleRoot i = v
  simp [neg_smul, sub_eq_add_neg, add_assoc]
lemma reflect_zero {I : Type*} (M : CoxeterMatrix I) (i : I) :
    Ind222.RankTwo.reflect M 0 i = 0 := by
  simp [Ind222.RankTwo.reflect]
lemma foldl_reflect_ne_zero {I : Type*} (M : CoxeterMatrix I) :
    ∀ (w : List I) (v : Ind222.RankTwo.RootSpace I),
      v ≠ 0 → w.foldl (Ind222.RankTwo.reflect M) v ≠ 0
  | [], v, hv => hv
  | i :: w, v, hv => by
      refine foldl_reflect_ne_zero M w _ ?_
      intro h0
      apply hv
      have := congr_arg (fun u => Ind222.RankTwo.reflect M u i) h0
      simpa [reflect_involutive, reflect_zero] using this
lemma ne_zero_of_mem_positiveRoots {I : Type*} {M : CoxeterMatrix I}
    {v : Ind222.RankTwo.RootSpace I}
    (hv : v ∈ Ind222.RankTwo.positiveRoots M) : v ≠ 0 := by
  rcases hv.2 with ⟨i, w, rfl⟩
  refine foldl_reflect_ne_zero M w _ ?_
  intro h0
  have h1 : (Ind222.RankTwo.simpleRoot i) i = 0 := by rw [h0]; rfl
  rw [simpleRoot_eq_single, Finsupp.single_eq_same] at h1
  exact one_ne_zero h1
lemma mapDomain_simpleRoot {I : Type*} {P : I → Prop} (x : Subtype P) :
    Finsupp.mapDomain Subtype.val (Ind222.RankTwo.simpleRoot x) =
      Ind222.RankTwo.simpleRoot x.1 := by
  rw [simpleRoot_eq_single, simpleRoot_eq_single, Finsupp.mapDomain_single]
lemma mapDomain_linear_comb {I : Type*} {P : I → Prop} (a b : ℝ)
    (u v : Ind222.RankTwo.RootSpace (Subtype P)) :
    Finsupp.mapDomain Subtype.val (a • u + b • v) =
      a • Finsupp.mapDomain Subtype.val u + b • Finsupp.mapDomain Subtype.val v := by
  simpa using (Finsupp.lmapDomain ℝ ℝ (Subtype.val : Subtype P → I)).map_add (a • u) (b • v) |>.trans
    (by simp [Finsupp.lmapDomain_apply])
lemma reflect_mapDomain_mem {I : Type*} (M : CoxeterMatrix I) {P : I → Prop}
    (N : CoxeterMatrix (Subtype P)) (hMN : ∀ x y : Subtype P, N x y = M x.1 y.1)
    (u : Ind222.RankTwo.RootSpace (Subtype P)) (y : Subtype P) :
    Ind222.RankTwo.reflect M (Finsupp.mapDomain Subtype.val u) y.1 =
      Finsupp.mapDomain Subtype.val (Ind222.RankTwo.reflect N u y) := by
  have hcart : ∀ x : Subtype P,
      Ind222.RankTwo.cartan M x.1 y.1 = Ind222.RankTwo.cartan N x y := by
    intro x
    simp [Ind222.RankTwo.cartan, hMN x y]
  have hsum :
      (Finsupp.mapDomain Subtype.val u).sum
        (fun k z => z * Ind222.RankTwo.cartan M k y.1) =
      u.sum (fun x z => z * Ind222.RankTwo.cartan N x y) := by
    rw [Finsupp.sum_mapDomain_index_inj Subtype.val_injective]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [hcart x]
  unfold Ind222.RankTwo.reflect
  rw [hsum]
  have hlin := (Finsupp.lmapDomain ℝ ℝ (Subtype.val : Subtype P → I)).map_sub u
    ((u.sum fun x z => z * Ind222.RankTwo.cartan N x y) •
      Ind222.RankTwo.simpleRoot y)
  have hsmul := (Finsupp.lmapDomain ℝ ℝ (Subtype.val : Subtype P → I)).map_smul
    (u.sum fun x z => z * Ind222.RankTwo.cartan N x y)
    (Ind222.RankTwo.simpleRoot y)
  simp only [Finsupp.lmapDomain_apply] at hlin hsmul
  rw [hlin, hsmul, mapDomain_simpleRoot]
lemma reflect_mapDomain_not_mem {I : Type*} (M : CoxeterMatrix I) {P : I → Prop}
    (hP : ∀ i j : I, P i → M i j ≠ 2 → P j)
    (u : Ind222.RankTwo.RootSpace (Subtype P)) {j : I} (hj : ¬ P j) :
    Ind222.RankTwo.reflect M (Finsupp.mapDomain Subtype.val u) j =
      Finsupp.mapDomain Subtype.val u := by
  have hsum :
      (Finsupp.mapDomain Subtype.val u).sum
        (fun k z => z * Ind222.RankTwo.cartan M k j) = 0 := by
    rw [Finsupp.sum_mapDomain_index_inj Subtype.val_injective, Finsupp.sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hM2 : M x.1 j = 2 := by
      by_contra hne
      exact hj (hP x.1 j x.2 hne)
    rw [cartan_eq_zero_of_eq_two M hM2, mul_zero]
  unfold Ind222.RankTwo.reflect
  rw [hsum, zero_smul, sub_zero]
lemma foldl_reflect_mapDomain_exists {I : Type*} (M : CoxeterMatrix I) {P : I → Prop}
    (hP : ∀ i j : I, P i → M i j ≠ 2 → P j)
    (N : CoxeterMatrix (Subtype P)) (hMN : ∀ x y : Subtype P, N x y = M x.1 y.1) :
    ∀ (w : List I) (u : Ind222.RankTwo.RootSpace (Subtype P)),
      ∃ w' : List (Subtype P),
        w.foldl (Ind222.RankTwo.reflect M) (Finsupp.mapDomain Subtype.val u) =
          Finsupp.mapDomain Subtype.val (w'.foldl (Ind222.RankTwo.reflect N) u)
  | [], u => ⟨[], rfl⟩
  | j :: w, u => by
      by_cases hj : P j
      · rw [List.foldl_cons, reflect_mapDomain_mem M N hMN u ⟨j, hj⟩]
        rcases foldl_reflect_mapDomain_exists M hP N hMN w
          (Ind222.RankTwo.reflect N u ⟨j, hj⟩) with ⟨w', hw'⟩
        exact ⟨⟨j, hj⟩ :: w', hw'⟩
      · rw [List.foldl_cons, reflect_mapDomain_not_mem M hP u hj]
        exact foldl_reflect_mapDomain_exists M hP N hMN w u
lemma foldl_reflect_map_val {I : Type*} (M : CoxeterMatrix I) {P : I → Prop}
    (N : CoxeterMatrix (Subtype P)) (hMN : ∀ x y : Subtype P, N x y = M x.1 y.1) :
    ∀ (w' : List (Subtype P)) (u : Ind222.RankTwo.RootSpace (Subtype P)),
      (w'.map Subtype.val).foldl (Ind222.RankTwo.reflect M)
        (Finsupp.mapDomain Subtype.val u) =
        Finsupp.mapDomain Subtype.val (w'.foldl (Ind222.RankTwo.reflect N) u)
  | [], _ => rfl
  | y :: w', u => by
      simp only [List.map_cons, List.foldl_cons, reflect_mapDomain_mem M N hMN u y]
      exact foldl_reflect_map_val M N hMN w' _
lemma mapDomain_nonneg_iff {I : Type*} {P : I → Prop}
    (u : Ind222.RankTwo.RootSpace (Subtype P)) :
    (∀ k : I, 0 ≤ (Finsupp.mapDomain Subtype.val u) k) ↔ ∀ x : Subtype P, 0 ≤ u x := by
  constructor
  · intro h x
    simpa [Finsupp.mapDomain_apply Subtype.val_injective] using h x.1
  · intro h k
    by_cases hk : P k
    · change 0 ≤ (Finsupp.mapDomain Subtype.val u) (Subtype.val ⟨k, hk⟩)
      rw [Finsupp.mapDomain_apply Subtype.val_injective]
      exact h ⟨k, hk⟩
    · rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨x, rfl⟩
      exact hk x.2
lemma mapDomain_mem_positiveRoots_of_mem {I : Type*} (M : CoxeterMatrix I) {P : I → Prop}
    (N : CoxeterMatrix (Subtype P)) (hMN : ∀ x y : Subtype P, N x y = M x.1 y.1)
    {u : Ind222.RankTwo.RootSpace (Subtype P)}
    (hu : u ∈ Ind222.RankTwo.positiveRoots N) :
    Finsupp.mapDomain Subtype.val u ∈ Ind222.RankTwo.positiveRoots M := by
  refine ⟨(mapDomain_nonneg_iff u).mpr hu.1, ?_⟩
  rcases hu.2 with ⟨x, w', rfl⟩
  refine ⟨x.1, w'.map Subtype.val, ?_⟩
  rw [← mapDomain_simpleRoot x, foldl_reflect_map_val M N hMN]
lemma exists_comp_of_mem_positiveRoots {I : Type*} (M : CoxeterMatrix I)
    (N : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      CoxeterMatrix {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c})
    (hMN : ∀ c (x y : {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}),
      N c x y = M x.1 y.1)
    {v : Ind222.RankTwo.RootSpace I}
    (hv : v ∈ Ind222.RankTwo.positiveRoots M) :
    ∃ (c : Quot (fun a b : I => M a b ≠ 2))
      (u : Ind222.RankTwo.RootSpace {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}),
      u ∈ Ind222.RankTwo.positiveRoots (N c) ∧
        Finsupp.mapDomain Subtype.val u = v := by
  rcases hv with ⟨hpos, i, w, rfl⟩
  let c : Quot (fun a b : I => M a b ≠ 2) := Quot.mk _ i
  have hP : ∀ a b : I, Quot.mk (fun x y : I => M x y ≠ 2) a = c → M a b ≠ 2 →
      Quot.mk (fun x y : I => M x y ≠ 2) b = c := by
    intro a b ha hab
    exact (@Quot.sound I (fun x y : I => M x y ≠ 2) a b hab).symm.trans ha
  have hi : Quot.mk (fun a b : I => M a b ≠ 2) i = c := rfl
  rw [← mapDomain_simpleRoot (⟨i, hi⟩ : {k : I // Quot.mk _ k = c})] at hpos ⊢
  rcases foldl_reflect_mapDomain_exists M hP (N c) (hMN c) w
    (Ind222.RankTwo.simpleRoot ⟨i, hi⟩) with ⟨w', hw'⟩
  rw [hw'] at hpos ⊢
  refine ⟨c, w'.foldl (Ind222.RankTwo.reflect (N c))
    (Ind222.RankTwo.simpleRoot ⟨i, hi⟩), ?_, rfl⟩
  exact ⟨(mapDomain_nonneg_iff _).mp hpos, ⟨⟨i, hi⟩, w', rfl⟩⟩
lemma comp_eq_of_mapDomain_apply_ne_zero {I : Type*} {r : I → I → Prop}
    {c₁ c₂ : Quot r}
    {u₂ : Ind222.RankTwo.RootSpace {k : I // Quot.mk r k = c₂}}
    (x : {k : I // Quot.mk r k = c₁})
    (hne : (Finsupp.mapDomain Subtype.val u₂) x.1 ≠ 0) : c₁ = c₂ := by
  have hx : x.1 ∈ Set.range (Subtype.val : {k : I // Quot.mk r k = c₂} → I) := by
    by_contra hnot
    exact hne (Finsupp.mapDomain_of_notMem_range u₂ x.1 hnot)
  rcases hx with ⟨y, hy⟩
  calc
    c₁ = Quot.mk r x.1 := x.2.symm
    _ = Quot.mk r y.1 := by rw [hy]
    _ = c₂ := y.2
lemma comp_unique_of_mapDomain_eq {I : Type*} {r : I → I → Prop}
    {c₁ c₂ : Quot r}
    {u₁ : Ind222.RankTwo.RootSpace {k : I // Quot.mk r k = c₁}}
    {u₂ : Ind222.RankTwo.RootSpace {k : I // Quot.mk r k = c₂}}
    (hu₁ : u₁ ≠ 0)
    (heq : Finsupp.mapDomain Subtype.val u₁ = Finsupp.mapDomain Subtype.val u₂) :
    c₁ = c₂ := by
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hu₁
  have hx0 : u₁ x ≠ 0 := Finsupp.mem_support_iff.mp hx
  have hne : (Finsupp.mapDomain Subtype.val u₂) x.1 ≠ 0 := by
    rw [← heq, Finsupp.mapDomain_apply Subtype.val_injective]
    exact hx0
  exact comp_eq_of_mapDomain_apply_ne_zero x hne
lemma mapDomain_mem_positiveRoots_iff {I : Type*} (M : CoxeterMatrix I)
    (N : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      CoxeterMatrix {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c})
    (hMN : ∀ c (x y : {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}),
      N c x y = M x.1 y.1)
    (c : Quot (fun a b : I => M a b ≠ 2))
    (u : Ind222.RankTwo.RootSpace {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}) :
    Finsupp.mapDomain Subtype.val u ∈ Ind222.RankTwo.positiveRoots M ↔
      u ∈ Ind222.RankTwo.positiveRoots (N c) := by
  constructor
  · intro hm
    rcases exists_comp_of_mem_positiveRoots M N hMN hm with ⟨c', u', hu', heq⟩
    have hu'0 : u' ≠ 0 := ne_zero_of_mem_positiveRoots hu'
    have hc : c' = c := comp_unique_of_mapDomain_eq hu'0 heq
    subst hc
    have hu_eq : u' = u := Finsupp.mapDomain_injective Subtype.val_injective heq
    rwa [← hu_eq]
  · exact mapDomain_mem_positiveRoots_of_mem M (N c) (hMN c)
lemma mem_iUnion_image_iff {I : Type*} (M : CoxeterMatrix I)
    (N : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      CoxeterMatrix {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c})
    (T : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      Set (Ind222.RankTwo.RootSpace {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}))
    {c : Quot (fun a b : I => M a b ≠ 2)}
    {u : Ind222.RankTwo.RootSpace {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}}
    (hu : u ∈ Ind222.RankTwo.positiveRoots (N c)) :
    Finsupp.mapDomain Subtype.val u ∈
      (⋃ c', (Finsupp.mapDomain Subtype.val) '' (T c')) ↔ u ∈ T c := by
  constructor
  · intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨c', u', hu', heq⟩
    have hc : c = c' := comp_unique_of_mapDomain_eq (ne_zero_of_mem_positiveRoots hu) heq.symm
    subst hc
    have hu_eq : u' = u := Finsupp.mapDomain_injective Subtype.val_injective heq
    rwa [← hu_eq]
  · intro huT
    exact Set.mem_iUnion.mpr ⟨c, u, huT, rfl⟩
lemma closedInRoots_iUnion_image {I : Type*} (M : CoxeterMatrix I)
    (N : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      CoxeterMatrix {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c})
    (hMN : ∀ c (x y : {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}),
      N c x y = M x.1 y.1)
    (T : ∀ c : Quot (fun a b : I => M a b ≠ 2),
      Set (Ind222.RankTwo.RootSpace {k : I // Quot.mk (fun a b : I => M a b ≠ 2) k = c}))
    (hT_sub : ∀ c, T c ⊆ Ind222.RankTwo.positiveRoots (N c))
    (hT_cl : ∀ c, Ind222.RankTwo.ClosedInRoots
      (Ind222.RankTwo.positiveRoots (N c)) (T c)) :
    Ind222.RankTwo.ClosedInRoots (Ind222.RankTwo.positiveRoots M)
      (⋃ c, (Finsupp.mapDomain Subtype.val) '' (T c)) := by
  intro v₁ v₂ hv₁ hv₂ a b ha hb hw
  rcases Set.mem_iUnion.mp hv₁ with ⟨c₁, u₁, hu₁, rfl⟩
  rcases Set.mem_iUnion.mp hv₂ with ⟨c₂, u₂, hu₂, rfl⟩
  by_cases ha0 : a = 0
  · subst ha0
    have heq : (0 : ℝ) • Finsupp.mapDomain Subtype.val u₁ +
        b • Finsupp.mapDomain Subtype.val u₂ =
        Finsupp.mapDomain Subtype.val ((0 : ℝ) • u₂ + b • u₂) := by
      rw [mapDomain_linear_comb, zero_smul, zero_smul]
    rw [heq] at hw ⊢
    have hw' : (0 : ℝ) • u₂ + b • u₂ ∈ Ind222.RankTwo.positiveRoots (N c₂) :=
      (mapDomain_mem_positiveRoots_iff M N hMN c₂ _).mp hw
    exact Set.mem_iUnion.mpr ⟨c₂, _, hT_cl c₂ u₂ u₂ hu₂ hu₂ 0 b le_rfl hb hw', rfl⟩
  · by_cases hb0 : b = 0
    · subst hb0
      have heq : a • Finsupp.mapDomain Subtype.val u₁ +
          (0 : ℝ) • Finsupp.mapDomain Subtype.val u₂ =
          Finsupp.mapDomain Subtype.val (a • u₁ + (0 : ℝ) • u₁) := by
        rw [mapDomain_linear_comb, zero_smul, zero_smul]
      rw [heq] at hw ⊢
      have hw' : a • u₁ + (0 : ℝ) • u₁ ∈ Ind222.RankTwo.positiveRoots (N c₁) :=
        (mapDomain_mem_positiveRoots_iff M N hMN c₁ _).mp hw
      exact Set.mem_iUnion.mpr ⟨c₁, _, hT_cl c₁ u₁ u₁ hu₁ hu₁ a 0 ha le_rfl hw', rfl⟩
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      rcases exists_comp_of_mem_positiveRoots M N hMN hw with ⟨c, uw, _, huw_eq⟩
      have hu₁R : u₁ ∈ Ind222.RankTwo.positiveRoots (N c₁) := hT_sub c₁ hu₁
      have hu₂R : u₂ ∈ Ind222.RankTwo.positiveRoots (N c₂) := hT_sub c₂ hu₂
      have hv₁R : Finsupp.mapDomain Subtype.val u₁ ∈ Ind222.RankTwo.positiveRoots M :=
        mapDomain_mem_positiveRoots_of_mem M (N c₁) (hMN c₁) hu₁R
      have hv₂R : Finsupp.mapDomain Subtype.val u₂ ∈ Ind222.RankTwo.positiveRoots M :=
        mapDomain_mem_positiveRoots_of_mem M (N c₂) (hMN c₂) hu₂R
      have hc₁ : c₁ = c := by
        obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr (ne_zero_of_mem_positiveRoots hu₁R)
        have hx_pos : 0 < u₁ x :=
          lt_of_le_of_ne (hu₁R.1 x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
        have hwx_pos : 0 < (Finsupp.mapDomain Subtype.val uw) x.1 := by
          rw [huw_eq]
          simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : (Finsupp.mapDomain Subtype.val u₁) x.1 = u₁ x :=
            Finsupp.mapDomain_apply Subtype.val_injective u₁ x
          rw [h1]
          exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx_pos)
            (mul_nonneg hb (hv₂R.1 x.1))
        exact comp_eq_of_mapDomain_apply_ne_zero x (ne_of_gt hwx_pos)
      have hc₂ : c₂ = c := by
        obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.mpr (ne_zero_of_mem_positiveRoots hu₂R)
        have hy_pos : 0 < u₂ y :=
          lt_of_le_of_ne (hu₂R.1 y) (Ne.symm (Finsupp.mem_support_iff.mp hy))
        have hwy_pos : 0 < (Finsupp.mapDomain Subtype.val uw) y.1 := by
          rw [huw_eq]
          simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h2 : (Finsupp.mapDomain Subtype.val u₂) y.1 = u₂ y :=
            Finsupp.mapDomain_apply Subtype.val_injective u₂ y
          rw [h2]
          exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hv₁R.1 y.1))
            (mul_pos hb_pos hy_pos)
        exact comp_eq_of_mapDomain_apply_ne_zero y (ne_of_gt hwy_pos)
      subst c₁
      subst c₂
      rw [← mapDomain_linear_comb] at hw ⊢
      have hw' : a • u₁ + b • u₂ ∈ Ind222.RankTwo.positiveRoots (N c) :=
        (mapDomain_mem_positiveRoots_iff M N hMN c _).mp hw
      exact Set.mem_iUnion.mpr ⟨c, _, hT_cl c u₁ u₂ hu₁ hu₂ a b ha hb hw', rfl⟩
lemma reflTransGen_symm_of_symm {α : Type*} {s : α → α → Prop}
    (hs : ∀ a b, s a b → s b a) {x y : α} (h : Relation.ReflTransGen s x y) :
    Relation.ReflTransGen s y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hs _ _ hbc)).trans ih
lemma eqvGen_to_comp_reflTransGen {I : Type*} (M : CoxeterMatrix I) {a b : I}
    (h : Relation.EqvGen (fun x y : I => M x y ≠ 2) a b) :
    ∀ (c : Quot (fun x y : I => M x y ≠ 2))
      (ha : Quot.mk (fun x y : I => M x y ≠ 2) a = c)
      (hb : Quot.mk (fun x y : I => M x y ≠ 2) b = c),
      Relation.ReflTransGen
        (fun u v : {k : I // Quot.mk (fun x y : I => M x y ≠ 2) k = c} => M u.1 v.1 ≠ 2)
        ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | rel x y hxy =>
      intro c hx hy
      exact Relation.ReflTransGen.single hxy
  | refl x =>
      intro c hx _
      exact .refl
  | symm x y _ ih =>
      intro c hx hy
      refine reflTransGen_symm_of_symm ?_ (ih c hy hx)
      intro u v huv
      rwa [M.symmetric v.1 u.1]
  | trans x y z hxy _ ih1 ih2 =>
      intro c hx hz
      have hy : Quot.mk (fun u v : I => M u v ≠ 2) y = c :=
        (Quot.eqvGen_sound hxy).symm.trans hx
      exact (ih1 c hx hy).trans (ih2 c hy hz)
end Components222
end

-- Interpolation222
section
namespace Projection222
variable {A : Type*} [PartialOrder A]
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
end Projection222
end

-- Coordinate222
section
namespace Projection222
variable {A : Type*} [PartialOrder A]
theorem coordinate_cover (P : A → Prop)
    (up : ∀ c : Set A, IsChain (· ≤ ·) c → c.Nonempty →
      (∀ w ∈ c, ¬ P w) → ∃ z, IsLUB c z ∧ ¬ P z)
    (down : ∀ c : Set A, IsChain (· ≥ ·) c → c.Nonempty →
      (∀ w ∈ c, P w) → ∃ z, IsGLB c z ∧ P z)
    {x y : A} (xy : x ≤ y) (hx : ¬ P x) (hy : P y) :
    ∃ a b, x ≤ a ∧ a ⋖ b ∧ b ≤ y ∧ ¬ P a ∧ P b := by
  let L : Set A := {z | z ≤ y ∧ ¬P z}
  have step (c : Set A) (hc : c ⊆ L) (ht : IsChain (· ≤ ·) c)
      (z : A) (hz : z ∈ c) : ∃ t ∈ L, ∀ w ∈ c, w ≤ t := by
    obtain ⟨t, h, nt⟩ := up c ht ⟨z,hz⟩ fun _ hw => (hc hw).2
    exact ⟨t, ⟨h.2 (fun _ hw => (hc hw).1),nt⟩, h.1⟩
  obtain ⟨a, xa, ha⟩ := zorn_le_nonempty₀ L step x ⟨xy,hx⟩
  let U : Set A := {z | a ≤ z ∧ P z}
  have dual (c : Set A) (hc : c ⊆ U) (ht : IsChain (· ≥ ·) c)
      (z : A) (hz : z ∈ c) : ∃ t ∈ U, ∀ w ∈ c, t ≤ w := by
    obtain ⟨t, h, pt⟩ := down c ht ⟨z,hz⟩ fun _ hw => (hc hw).2
    exact ⟨t, ⟨h.2 (fun _ hw => (hc hw).1),pt⟩, h.1⟩
  obtain ⟨b, by₀, hb⟩ := zorn_le_nonempty₀ (α := Aᵒᵈ) U dual y ⟨ha.1.1,hy⟩
  have ab : a ≤ b := hb.1.1
  have nb : P b := hb.1.2
  have na : ¬ P a := ha.1.2
  refine ⟨a,b,xa,⟨lt_of_le_of_ne ab (fun eq => na (eq.symm ▸ nb)),?_⟩,by₀,na,nb⟩
  intro t at₀ tb
  by_cases pt : P t
  · exact tb.not_ge (hb.2 ⟨at₀.le,pt⟩ tb.le)
  · exact at₀.not_ge (ha.2 ⟨tb.le.trans by₀,pt⟩ at₀.le)
end Projection222
end

-- ImageLaw222
section
namespace Projection222
variable {A B : Type*} [CompleteLattice A] [CompleteLattice B]
theorem lift_sections (f : CompleteLatticeHom A B) (hf : Function.Surjective f) :
    ∃ l u : B → A, GaloisConnection l f ∧ GaloisConnection f u ∧
      (∀ y, f (l y) = y) ∧ (∀ y, f (u y) = y) := by
  have fm : Monotone f := by
    intro x y le
    exact sup_eq_right.mp ((map_sup f x y).symm.trans (congrArg f (sup_eq_right.mpr le)))
  let l (y : B) := sInf {x | y ≤ f x}
  let u (y : B) := sSup {x | f x ≤ y}
  have lo (y : B) : y ≤ f (l y) := by
    dsimp only [l]
    rw [map_sInf]
    exact le_sInf (by rintro _ ⟨x,hx,rfl⟩; exact hx)
  have hi (y : B) : f (u y) ≤ y := by
    dsimp only [u]
    rw [map_sSup]
    exact sSup_le (by rintro _ ⟨x,hx,rfl⟩; exact hx)
  have a : GaloisConnection l f := fun y x =>
    ⟨fun h => (lo y).trans (fm h), fun h => sInf_le (show x ∈ {t | y ≤ f t} from h)⟩
  have b : GaloisConnection f u := fun x y =>
    ⟨fun h => le_sSup (show x ∈ {t | f t ≤ y} from h), fun h => (fm h).trans (hi y)⟩
  refine ⟨l,u,a,b,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := hf y
    exact le_antisymm (fm ((a _ _).mpr le_rfl)) (lo _)
  · intro y
    obtain ⟨x,rfl⟩ := hf y
    exact le_antisymm (hi _) (fm ((b _ _).mp le_rfl))
theorem image_semidistributive (f : CompleteLatticeHom A B) (hf : Function.Surjective f)
    (s : (∀ x y z : A, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
         (∀ x y z : A, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)) :
    (∀ x y z : B, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
    (∀ x y z : B, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y) := by
  obtain ⟨l,u,g,h,fl,fu⟩ := lift_sections f hf
  constructor
  · intro x y z eq
    have e : l x ⊔ l y = l x ⊔ l z := by rw [← g.l_sup, ← g.l_sup, eq]
    simpa only [map_sup,map_inf,fl] using congrArg f (s.1 _ _ _ e)
  · intro x y z eq
    have e : u x ⊓ u y = u x ⊓ u z := by rw [← h.u_inf, ← h.u_inf, eq]
    simpa only [map_sup,map_inf,fu] using congrArg f (s.2 _ _ _ e)
end Projection222
end

-- Chain222
section
namespace Projection222
open Ind222.RankTwo Components222
variable {I : Type} {M : CoxeterMatrix I}
theorem chain_up (c : Set (Biclosed M)) (h : IsChain (· ≤ ·) c) :
    ∃ z, IsLUB c z ∧ ∀ x, x ∈ z.val ↔ ∃ w ∈ c, x ∈ w.val := by
  let D := {x | ∃ w ∈ c, x ∈ w.val}
  have sub : D ⊆ positiveRoots M := by
    rintro x ⟨w,_,hx⟩
    exact w.property.1 hx
  have cl : ClosedInRoots (positiveRoots M) D := by
    rintro x y ⟨i,hi,hx⟩ ⟨j,hj,hy⟩ a b ha hb hr
    rcases h.total hi hj with le | le
    · exact ⟨j,hj,j.property.2.1 _ _ ((show i.val ⊆ j.val from le) hx) hy a b ha hb hr⟩
    · exact ⟨i,hi,i.property.2.1 _ _ hx ((show j.val ⊆ i.val from le) hy) a b ha hb hr⟩
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ D) := by
    rintro x y ⟨ux,hx⟩ ⟨uy,hy⟩ a b ha hb hr
    refine ⟨hr,?_⟩
    rintro ⟨j,hj,t⟩
    exact (j.property.2.2 x y ⟨ux,fun h => hx ⟨j,hj,h⟩⟩
      ⟨uy,fun h => hy ⟨j,hj,h⟩⟩ a b ha hb hr).2 t
  refine ⟨⟨D,sub,cl,co⟩,⟨?_,?_⟩,fun _ => Iff.rfl⟩
  · intro j hj x hx
    exact ⟨j,hj,hx⟩
  · intro y hy
    rintro x ⟨j,hj,hx⟩
    exact (show j.val ⊆ y.val from hy hj) hx
theorem chain_down (c : Set (Biclosed M)) (h : IsChain (· ≥ ·) c) :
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
theorem jump_interval {x y : Biclosed M} (h : x < y) :
    ∃ a b, x ≤ a ∧ a ⋖ b ∧ b ≤ y := by
  classical
  have no : ¬ y.val ⊆ x.val := not_le_of_gt h
  obtain ⟨v,hvy,hvx⟩ := Set.not_subset.mp no
  have up : ∀ c : Set (Biclosed M), IsChain (· ≤ ·) c → c.Nonempty →
      (∀ w ∈ c, v ∉ w.val) → ∃ z, IsLUB c z ∧ v ∉ z.val := by
    intro c hc _ hn
    obtain ⟨z,hz,mem⟩ := chain_up c hc
    exact ⟨z,hz,fun t => by obtain ⟨w,hw,q⟩ := (mem v).mp t; exact hn w hw q⟩
  have down : ∀ c : Set (Biclosed M), IsChain (· ≥ ·) c → c.Nonempty →
      (∀ w ∈ c, v ∈ w.val) → ∃ z, IsGLB c z ∧ v ∈ z.val := by
    intro c hc _ hn
    obtain ⟨z,hz,mem⟩ := chain_down c hc
    exact ⟨z,hz,(mem v).mpr ⟨y.property.1 hvy,hn⟩⟩
  obtain ⟨a,b,ha,hab,hb,_⟩ := coordinate_cover (fun w : Biclosed M => v ∈ w.val)
    up down h.le hvx hvy
  exact ⟨a,b,ha,hab,hb⟩
end Projection222
end

-- Faces222
section
namespace Projection222
open Ind222.RankTwo
section
open Components222
variable {I : Type} {M : CoxeterMatrix I} {J : Finset I}
    {N : CoxeterMatrix (↥J)}
private theorem supported_list (w : List I) (hw : ∀ i ∈ w, i ∈ J) :
    ∃ ys : List (↥J), ys.map Subtype.val = w := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons i w ih =>
    obtain ⟨ys,hy⟩ := ih fun a ha => hw a (List.mem_cons_of_mem _ ha)
    exact ⟨⟨i,hw i (List.mem_cons_self ..)⟩ :: ys,by simp [hy]⟩
theorem root_face (hMN : ∀ i j : ↥J, N i j = M i.val j.val)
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
    · exact Components222.ne_zero_of_mem_positiveRoots hr (by simp)
  exact ⟨⟨_,sub,cl,co⟩,rfl⟩
private theorem complement (x : Biclosed M) :
    ∃ y : Biclosed M, y.val=positiveRoots M \ x.val := by
  have inv : positiveRoots M \ (positiveRoots M \ x.val)=x.val :=
    Set.sdiff_sdiff_cancel_left x.property.1
  exact ⟨⟨_,Set.sdiff_subset,x.property.2.2,by rw [inv];exact x.property.2.1⟩,rfl⟩
theorem face_maps (hMN : ∀ i j : ↥J, N i j = M i.val j.val)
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
end Projection222
end

-- Parabolic222
section
noncomputable section
namespace Parabolic222
open CoxeterSystem Finset Ind222.RankTwo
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
theorem parabolic_support_h2 :
    ∀ (I : Type) (M : CoxeterMatrix I) (J : Finset I) (x : RootSpace I),
    x ∈ positiveRoots M → (∀ i ∉ J, x i=0) →
      ∃ (i : I) (w : List I), i∈J ∧ (∀ j ∈ w, j∈J) ∧
        w.foldl (reflect M) (simpleRoot i)=x := by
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
end Parabolic222
end
end

-- AnySign222
section
open Ind222.RankTwo Projection222
namespace RootWall222
variable {I : Type} (M : CoxeterMatrix I)
theorem away : Away M := by
  classical
  intro i v hv ne
  let J := insert i v.support
  let N : CoxeterMatrix (↥J) :=
    { M := Matrix.of fun x y => M x.val y.val
      isSymm := Matrix.IsSymm.ext fun x y => M.symmetric y.val x.val
      diagonal := fun x => M.diagonal x.val
      off_diagonal := fun x y hxy =>
        M.off_diagonal x.val y.val (Subtype.coe_ne_coe.mpr hxy) }
  have hn : ∀ i j : ↥J, N i j = M i.val j.val := fun _ _ => rfl
  have face := root_face hn (Parabolic222.parabolic_support_h2 I M J)
  obtain ⟨u,hu,eq⟩ := (face v hv).mp fun j no =>
    Finsupp.notMem_support_iff.mp (fun h => no (Finset.mem_insert_of_mem h))
  let j : ↥J := ⟨i,Finset.mem_insert_self ..⟩
  have nj : u ≠ simpleRoot j := by
    intro e
    rw [e,Components222.mapDomain_simpleRoot] at eq
    exact ne eq.symm
  have g := Components222.mapDomain_mem_positiveRoots_of_mem M N hn
    (finite_away N j u hu nj)
  rw [← Components222.reflect_mapDomain_mem M N hn,eq] at g
  exact g
theorem local_to_profinite
    (ip : ∀ x y u v : Biclosed M, x.val ⊆ u.val → y.val ⊆ u.val →
      x.val ⊆ v.val → y.val ⊆ v.val →
        ∃ z : Biclosed M, x.val ⊆ z.val ∧ y.val ⊆ z.val ∧ z.val ⊆ u.val ∧ z.val ⊆ v.val)
    (steps : SimpleSteps M) :
    ∃ L : CompleteLattice (Biclosed M), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  have up (c : Set (Biclosed M)) (h : IsChain (· ≤ ·) c) : ∃ z, IsLUB c z := by
    obtain ⟨z,g,_⟩ := chain_up c h
    exact ⟨z,g⟩
  have down (c : Set (Biclosed M)) (h : IsChain (· ≥ ·) c) : ∃ z, IsGLB c z := by
    obtain ⟨z,g,_⟩ := chain_down c h
    exact ⟨z,g⟩
  obtain ⟨L,ord⟩ := complete_of_interpolation up down ip
  exact ⟨L,ord,consequences (away M) steps L ord⟩
end RootWall222
end

-- SingleSteps222
section
open Ind222.RankTwo
namespace RootWall222
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M}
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
theorem shift_diff (p : Away M) (i : I) {v : RootSpace I}
    (hy : v ∈ y.val) (hx : v ∉ x.val) (ne : v ≠ simpleRoot i) :
    reflect M v i ∈ (turn p i y).val ∧ reflect M v i ∉ (turn p i x).val := by
  have h := y.2.1 hy
  have off (z : Biclosed M) : reflect M v i ∈ (turn p i z).val ↔ v ∈ z.val := by
    change reflect M v i ∈ toggle M i z.val ↔ _
    rw [toggle_off _ (p i v h ne) (never_simple h i),reflect_involutive]
  exact ⟨(off y).mpr hy,fun g => hx ((off x).mp g)⟩
theorem simple_iff_single (M : CoxeterMatrix I) :
    SimpleSteps M ↔
      ∀ (x y : Biclosed M), x ⋖ y → ∀ u ∈ y.val, u ∉ x.val →
        ∀ v ∈ y.val, v ∉ x.val → u = v := by
  classical
  constructor
  · intro step x y cov u yu xu v yv xv
    let p := away M
    obtain ⟨j,w,sep⟩ := reach p (show x.val ⊂ y.val from cov.1)
    induction w generalizing x y u v with
    | nil =>
      have hx : simpleRoot j ∉ x.val := fun h =>
        sep (iff_of_true h ((show x.val ⊆ y.val from cov.1.le) h))
      have hy : simpleRoot j ∈ y.val := by
        by_contra no
        exact sep (iff_of_false hx no)
      have t := step j x y hx hy cov
      exact (Classical.byContradiction fun e => xu (t _ yu e) : u = simpleRoot j).trans
        (Classical.byContradiction fun e => xv (t _ yv e) : v = simpleRoot j).symm
    | cons i w ih =>
      by_cases side : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ y.val
      · have nu : u ≠ simpleRoot i := by
          intro e
          subst u
          exact xu (side.mpr yu)
        have nv : v ≠ simpleRoot i := by
          intro e
          subst v
          exact xv (side.mpr yv)
        obtain ⟨gy,gx⟩ := shift_diff p i yu xu nu
        obtain ⟨fy,fx⟩ := shift_diff p i yv xv nv
        have E := ih _ _ (turn_cover p i cov side) _ gy gx _ fy fx sep
        simpa only [reflect_involutive] using congrArg (fun z => reflect M z i) E
      · have hx : simpleRoot i ∉ x.val := fun h =>
          side (iff_of_true h ((show x.val ⊆ y.val from cov.1.le) h))
        have hy : simpleRoot i ∈ y.val := by
          by_contra no
          exact side (iff_of_false hx no)
        have t := step i x y hx hy cov
        exact (Classical.byContradiction fun e => xu (t _ yu e) : u = simpleRoot i).trans
          (Classical.byContradiction fun e => xv (t _ yv e) : v = simpleRoot i).symm
  · intro all i x y hx hy cov v hv ne
    by_contra no
    exact ne (all x y cov v hv no _ hy hx)
end RootWall222
end

-- Cut223
section
open Ind222.RankTwo
namespace Contact223
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M}
theorem first_support {u v : RootSpace I} {a b : ℝ} (hu : u ∈ positiveRoots M)
    (hv : v ∈ positiveRoots M) (ha : 0 < a) (hb : 0 ≤ b) :
    u.support ⊆ (a • u + b • v).support := by
  intro i hi
  have pos := mul_pos ha (lt_of_le_of_ne (hu.1 i) (Ne.symm (Finsupp.mem_support_iff.mp hi)))
  apply Finsupp.mem_support_iff.mpr
  rw [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul]
  exact (add_pos_of_pos_of_nonneg pos (mul_nonneg hb (hv.1 i))).ne'
def cut (J : Set I) (x : Biclosed M) : Biclosed M := by
  refine ⟨{v | v ∈ x.val ∧ ∀ i ∈ v.support, i ∈ J},fun _ h => x.2.1 h.1,?_,?_⟩
  · intro u v hu hv a b ha hb hr
    refine ⟨x.2.2.1 u v hu.1 hv.1 a b ha hb hr,?_⟩
    intro i hi
    by_contra no
    apply Finsupp.mem_support_iff.mp hi
    have e : u i = 0 := Finsupp.notMem_support_iff.mp (fun h => no (hu.2 i h))
    have f : v i = 0 := Finsupp.notMem_support_iff.mp (fun h => no (hv.2 i h))
    simp [Finsupp.add_apply,Finsupp.smul_apply,e,f]
  · rintro u v ⟨hu,nu⟩ ⟨hv,nv⟩ a b ha hb hr
    refine ⟨hr,?_⟩
    rintro ⟨xr,s⟩
    have lu : u ∈ x.val → a = 0 := by
      intro hx
      by_contra na
      exact nu ⟨hx,fun i hi => s i
        (first_support hu hv (lt_of_le_of_ne ha (Ne.symm na)) hb hi)⟩
    have lv : v ∈ x.val → b = 0 := by
      intro hx
      by_contra nb
      exact nv ⟨hx,fun i hi => s i (by
        rw [add_comm]
        exact first_support hv hu (lt_of_le_of_ne hb (Ne.symm nb)) ha hi)⟩
    by_cases U : u ∈ x.val
    · by_cases V : v ∈ x.val
      · exact ne_zero_of_mem_positiveRoots hr (by rw [lu U,lv V,zero_smul,zero_smul,add_zero])
      · rw [lu U,zero_smul,zero_add] at hr xr
        exact (x.2.2.2 v v ⟨hv,V⟩ ⟨hv,V⟩ 0 b le_rfl hb
          (by rwa [zero_smul,zero_add])).2 (by rwa [zero_smul,zero_add])
    · by_cases V : v ∈ x.val
      · rw [lv V,zero_smul,add_zero] at hr xr
        exact (x.2.2.2 u u ⟨hu,U⟩ ⟨hu,U⟩ a 0 ha le_rfl
          (by rwa [zero_smul,add_zero])).2 (by rwa [zero_smul,add_zero])
      · exact (x.2.2.2 u v ⟨hu,U⟩ ⟨hv,V⟩ a b ha hb hr).2 xr
theorem mem_cut {v : RootSpace I} {J : Set I} :
    v ∈ (cut J x).val ↔ v ∈ x.val ∧ ∀ i ∈ v.support, i ∈ J := Iff.rfl
def opp (x : Biclosed M) : Biclosed M :=
  ⟨_,Set.sdiff_subset,x.property.2.2,by
    rw [Set.sdiff_sdiff_cancel_left x.property.1]
    exact x.property.2.1⟩
def extend (J : Set I) (x : Biclosed M) : Biclosed M := opp (cut J (opp x))
theorem adj (J : Set I) : cut J x ≤ y ↔ x ≤ extend J y := by
  constructor
  · intro sub v hv
    refine ⟨x.2.1 hv,?_⟩
    rintro ⟨⟨_,hn⟩,s⟩
    exact hn (sub ⟨hv,s⟩)
  · intro sub v hv
    by_contra no
    exact (sub hv.1).2 ⟨⟨x.2.1 hv.1,no⟩,hv.2⟩
end Contact223
end

-- MeetSupport223
section
open Ind222.RankTwo
namespace Contact223
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M}
def IP (M : CoxeterMatrix I) : Prop :=
  ∀ x y u v : Biclosed M, x ≤ u → y ≤ u → x ≤ v → y ≤ v →
    ∃ z, x ≤ z ∧ y ≤ z ∧ z ≤ u ∧ z ≤ v
def sees (x y : Biclosed M) (J : Set I) : Prop :=
  ∃ v ∈ y.val, v ∉ x.val ∧ ∀ i ∈ v.support, i ∈ J
theorem sees_iff {J : Set I} : sees x y J ↔ ¬cut J y ≤ x := by
  constructor
  · rintro ⟨v,hv,nv,s⟩ h
    exact nv (h ⟨hv,s⟩)
  · intro no
    obtain ⟨v,hv,nv⟩ := Set.not_subset.mp (show ¬(cut J y).val ⊆ x.val from no)
    exact ⟨v,hv.1,nv,hv.2⟩
theorem meet_sees (ip : IP M) (h : x ⋖ y) {J K : Set I}
    (j : sees x y J) (k : sees x y K) : sees x y (J ∩ K) := by
  by_contra no
  have fit : cut J y ≤ extend K x := by
    apply (adj K).mp
    intro v hv
    by_contra nv
    exact no ⟨v,hv.1.1,nv,fun i hi => ⟨hv.1.2 i hi,hv.2 i hi⟩⟩
  have left : x ≤ extend K x := (adj K).mp (fun _ hx => hx.1)
  obtain ⟨z,xz,yz,zy,zx⟩ := ip x (cut J y) y (extend K x) h.1.le
    (fun _ hv => hv.1) left fit
  exact h.2 (lt_of_le_not_ge xz (fun t => sees_iff.mp j (yz.trans t)))
    (lt_of_le_not_ge zy (fun t => sees_iff.mp k ((adj K).mpr (t.trans zx))))
theorem least_support (ip : IP M) (h : x ⋖ y) :
    ∃ u ∈ y.val, u ∉ x.val ∧ ∀ v ∈ y.val, v ∉ x.val → u.support ⊆ v.support := by
  classical
  have P : ∃ n : ℕ, ∃ v ∈ y.val, v ∉ x.val ∧ v.support.card = n := by
    obtain ⟨v,hvy,hvx⟩ := Set.not_subset.mp (show ¬y.val ⊆ x.val from h.1.not_ge)
    exact ⟨_,v,hvy,hvx,rfl⟩
  obtain ⟨u,uy,ux,hu⟩ := Nat.find_spec P
  refine ⟨u,uy,ux,?_⟩
  intro v vy vx
  have j : sees x y (↑u.support) := ⟨u,uy,ux,fun _ e => e⟩
  have k : sees x y (↑v.support) := ⟨v,vy,vx,fun _ e => e⟩
  obtain ⟨w,wy,wx,s⟩ := meet_sees ip h j k
  have eq : w.support = u.support :=
    Finset.eq_of_subset_of_card_le (fun _ e => (s _ e).1)
      (hu.trans_le (Nat.find_min' P ⟨w,wy,wx,rfl⟩))
  exact eq ▸ (show w.support ⊆ v.support from fun _ e => (s _ e).2)
theorem principal (ip : IP M) (h : x ⋖ y) :
    ∃ u ∈ y.val, u ∉ x.val ∧ ∀ J : Set I, sees x y J ↔ ↑u.support ⊆ J := by
  obtain ⟨u,hu,nu,s⟩ := least_support ip h
  refine ⟨u,hu,nu,fun J => ⟨?_,fun sub => ⟨u,hu,nu,fun _ hi => sub hi⟩⟩⟩
  rintro ⟨v,vy,vx,inc⟩ i hi
  exact inc _ (s v vy vx hi)
end Contact223
end

-- Tight224
section
open Ind222.RankTwo Projection222 RootWall222 Contact223
namespace Atom224
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
structure Tight (x y u v : Biclosed M) : Prop where
  xu : x ≤ u
  yu : y ≤ u
  xv : x ≤ v
  yv : y ≤ v
  mx : ∀ t, x ≤ t → t ≤ u → t ≤ v → t ≤ x
  my : ∀ t, y ≤ t → t ≤ u → t ≤ v → t ≤ y
  mu : ∀ t, t ≤ u → x ≤ t → y ≤ t → u ≤ t
  mv : ∀ t, t ≤ v → x ≤ t → y ≤ t → v ≤ t
lemma maximize (xu : x ≤ u) (xv : x ≤ v) :
    ∃ a : Biclosed M, x ≤ a ∧ a ≤ u ∧ a ≤ v ∧
      ∀ t, a ≤ t → t ≤ u → t ≤ v → t ≤ a := by
  let S : Set (Biclosed M) := {w | w ≤ u ∧ w ≤ v}
  have step (c : Set (Biclosed M)) (hc : c ⊆ S) (ht : IsChain (· ≤ ·) c)
      (z : Biclosed M) (_hz : z ∈ c) : ∃ t ∈ S, ∀ w ∈ c, w ≤ t := by
    obtain ⟨t,h,_⟩ := chain_up c ht
    exact ⟨t, ⟨h.2 (fun _ hw => (hc hw).1),h.2 (fun _ hw => (hc hw).2)⟩, h.1⟩
  obtain ⟨a, xa, ha⟩ := zorn_le_nonempty₀ S step x ⟨xu,xv⟩
  exact ⟨a,xa,ha.1.1,ha.1.2,fun _ ar ru rv => ha.2 ⟨ru,rv⟩ ar⟩
lemma minimize (xu : x ≤ u) (yu : y ≤ u) :
    ∃ b : Biclosed M, b ≤ u ∧ x ≤ b ∧ y ≤ b ∧
      ∀ t, t ≤ b → x ≤ t → y ≤ t → b ≤ t := by
  let S : Set (Biclosed M) := {w | x ≤ w ∧ y ≤ w}
  have step (c : Set (Biclosed M)) (hc : c ⊆ S) (ht : IsChain (· ≥ ·) c)
      (z : Biclosed M) (_hz : z ∈ c) : ∃ t ∈ S, ∀ w ∈ c, t ≤ w := by
    obtain ⟨t,h,_⟩ := chain_down c ht
    exact ⟨t, ⟨h.2 (fun _ hw => (hc hw).1),h.2 (fun _ hw => (hc hw).2)⟩, h.1⟩
  obtain ⟨b, bu, hb⟩ := zorn_le_nonempty₀ (α := (Biclosed M)ᵒᵈ) S step u ⟨xu,yu⟩
  exact ⟨b,bu,hb.1.1,hb.1.2,fun _ rb xr yr => hb.2 ⟨xr,yr⟩ rb⟩
theorem tighten (xu : x ≤ u) (yu : y ≤ u) (xv : x ≤ v) (yv : y ≤ v) :
    ∃ a b c d : Biclosed M, x ≤ a ∧ y ≤ b ∧ c ≤ u ∧ d ≤ v ∧ Tight a b c d := by
  obtain ⟨a,xa,au,av,ma⟩ := maximize xu xv
  obtain ⟨b,yb,bu,bv,mb⟩ := maximize yu yv
  obtain ⟨c,cu,ac,bc,mc⟩ := minimize au bu
  obtain ⟨d,dv,ad,bd,md⟩ := minimize av bv
  exact ⟨a,b,c,d,xa,yb,cu,dv,ac,bc,ad,bd,
    fun t at' tc td => ma t at' (tc.trans cu) (td.trans dv),
    fun t bt tc td => mb t bt (tc.trans cu) (td.trans dv),mc,md⟩
end Atom224
end

-- Grow224
section
open Ind222.RankTwo Projection222 RootWall222 Contact223
namespace Atom224
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
def Grow (M : CoxeterMatrix I) : Prop :=
  ∀ (i : I) (x u v : Biclosed M), x ≤ u → x ≤ v →
    simpleRoot i ∉ x.val → simpleRoot i ∈ u.val → simpleRoot i ∈ v.val →
      ∃ z, x < z ∧ z ≤ u ∧ z ≤ v
lemma contravariant (h : x ≤ y) : opp y ≤ opp x :=
  fun _ hs => ⟨hs.1,fun t => hs.2 (h t)⟩
lemma opp_opp (x : Biclosed M) : opp (opp x) = x :=
  Subtype.ext (Set.sdiff_sdiff_cancel_left x.property.1)
theorem shrink (e : Grow M) (i : I) (xu : x ≤ u) (yu : y ≤ u)
    (hu : simpleRoot i ∈ u.val) (hx : simpleRoot i ∉ x.val)
    (hy : simpleRoot i ∉ y.val) :
    ∃ z, z < u ∧ x ≤ z ∧ y ≤ z := by
  obtain ⟨z,uz,zx,zy⟩ := e i (opp u) (opp x) (opp y) (contravariant xu)
    (contravariant yu) (fun h => h.2 hu)
    ⟨simpleRoot_mem_positiveRoots M i,hx⟩ ⟨simpleRoot_mem_positiveRoots M i,hy⟩
  have zu := contravariant uz.le
  have xz := contravariant zx
  have yz := contravariant zy
  rw [opp_opp] at zu xz yz
  refine ⟨opp z,lt_of_le_not_ge zu ?_,xz,yz⟩
  intro le
  have h := contravariant le
  rw [opp_opp] at h
  exact uz.not_ge h
lemma same_bit (e : Grow M) (i : I)
    (xu : x ≤ u) (yu : y ≤ u) (xv : x ≤ v) (yv : y ≤ v)
    (mx : ∀ t, x ≤ t → t ≤ u → t ≤ v → t ≤ x)
    (mu : ∀ t, t ≤ u → x ≤ t → y ≤ t → u ≤ t) :
    simpleRoot i ∈ x.val ↔ simpleRoot i ∈ u.val := by
  refine ⟨fun h => xu h,?_⟩
  intro hu
  by_contra hx
  by_cases hv : simpleRoot i ∈ v.val
  · obtain ⟨t,xt,tu,tv⟩ := e i x u v xu xv hx hu hv
    exact xt.not_ge (mx t xt.le tu tv)
  · obtain ⟨t,tu,xt,yt⟩ := shrink e i xu yu hu hx (fun h => hv (yv h))
    exact tu.not_ge (mu t tu.le xt yt)
theorem Tight.bits (h : Tight x y u v) (e : Grow M) (i : I) :
    (simpleRoot i ∈ x.val ↔ simpleRoot i ∈ u.val) ∧
    (simpleRoot i ∈ y.val ↔ simpleRoot i ∈ u.val) ∧
    (simpleRoot i ∈ x.val ↔ simpleRoot i ∈ v.val) ∧
    (simpleRoot i ∈ y.val ↔ simpleRoot i ∈ v.val) := by
  have a := same_bit e i h.xu h.yu h.xv h.yv h.mx h.mu
  have b := same_bit e i h.yu h.xu h.yv h.xv h.my (fun t tu yt xt => h.mu t tu xt yt)
  have c := same_bit e i h.xv h.yv h.xu h.yu (fun t xt tv tu => h.mx t xt tu tv) h.mv
  exact ⟨a,b,c,b.trans (a.symm.trans c)⟩
end Atom224
end

-- Preorder133
section
noncomputable section
open Classical
namespace FreeOrbit131
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
structure ConeLaw (P : Set E) : Prop where
  zero : (0 : E) ∈ P
  add : ∀ {a b : E}, a ∈ P → b ∈ P → a + b ∈ P
  mul : ∀ {r : ℝ} {a : E}, 0 ≤ r → a ∈ P → r • a ∈ P
def adjoinRay (P : Set E) (x : E) := {y | ∃ t : ℝ, 0 ≤ t ∧ y - t • x ∈ P}
variable {P : Set E}
theorem ray_base (x : E) : P ⊆ adjoinRay P x := fun a ha =>
  ⟨0,le_rfl,by simpa using ha⟩
theorem ray_self (p : ConeLaw P) (x : E) : x ∈ adjoinRay P x :=
  ⟨1,zero_le_one,by simpa using p.zero⟩
theorem ray_law (p : ConeLaw P) (x : E) : ConeLaw (adjoinRay P x) := by
  refine ⟨ray_base x p.zero,?_,?_⟩
  · rintro a b ⟨s,hs,u⟩ ⟨t,ht,v⟩
    exact ⟨s+t,add_nonneg hs ht,by rw [add_smul,← sub_add_sub_comm]; exact p.add u v⟩
  · rintro r a hr ⟨t,ht,u⟩
    exact ⟨r*t,mul_nonneg hr ht,by rw [mul_smul,← smul_sub]; exact p.mul hr u⟩
theorem divide_mem (p : ConeLaw P) {r : ℝ} (hr : 0 < r) {x : E} (h : r • x ∈ P) :
    x ∈ P := by simpa [inv_smul_smul₀ hr.ne'] using p.mul (inv_pos.mpr hr).le h
theorem total_extension (p : ConeLaw P) {d : E} (out : d ∉ P) :
    ∃ Q : Set E, P ⊆ Q ∧ ConeLaw Q ∧ d ∉ Q ∧ ∀ x : E, x ∈ Q ∨ -x ∈ Q := by
  let F := {Q : Set E | ConeLaw Q ∧ d ∉ Q}
  have bound : ∀ C ⊆ F, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ Q ∈ F, ∀ U ∈ C, U ⊆ Q := by
    rintro C h ch ⟨U,u⟩
    refine ⟨⋃₀ C,⟨⟨⟨U,u,(h u).1.zero⟩,?_,?_⟩,?_⟩,fun W w => Set.subset_sUnion_of_mem w⟩
    · rintro a b ⟨V,v,av⟩ ⟨W,w,bw⟩
      obtain ⟨Z,z,vz,wz⟩ := ch.directedOn V v W w
      exact ⟨Z,z,(h z).1.add (vz av) (wz bw)⟩
    · rintro r a hr ⟨V,v,av⟩
      exact ⟨V,v,(h v).1.mul hr av⟩
    · rintro ⟨V,v,dv⟩
      exact (h v).2 dv
  obtain ⟨Q,pq,maxQ⟩ := zorn_subset_nonempty F bound P ⟨p,out⟩
  obtain ⟨q,dq⟩ := show ConeLaw Q ∧ d ∉ Q from maxQ.1
  refine ⟨Q,pq,q,dq,fun x => ?_⟩
  have force (a : E) (ha : a ∉ Q) : ∃ t : ℝ, 0 < t ∧ d - t • a ∈ Q := by
    have mem : d ∈ adjoinRay Q a := by
      by_contra no
      exact ha (maxQ.2 (show adjoinRay Q a ∈ F from ⟨ray_law q a,no⟩)
        (ray_base a) (ray_self q a))
    obtain ⟨t,ht,v⟩ := mem
    exact ⟨t,ht.lt_of_ne (by rintro rfl; simp [dq] at v),v⟩
  by_contra! h
  obtain ⟨s,hs,a⟩ := force x h.1
  obtain ⟨t,ht,b⟩ := force (-x) h.2
  apply dq
  apply divide_mem q (add_pos hs ht)
  rw [show (s+t) • d = t • (d - s • x) + s • (d - t • (-x)) by module]
  exact q.add (q.mul ht.le a) (q.mul hs.le b)
end FreeOrbit131
end
end

-- Sandwich133
section
noncomputable section
open Classical
open scoped NNReal
namespace FreeOrbit131
section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {P : Set E}
def takes (P : Set E) (x : E) (b : Prop) := x ∈ P ∧ (-x ∈ P → b)
omit [Module ℝ E] in
theorem takes_neg (total : ∀ x : E, x ∈ P ∨ -x ∈ P) (x : E) (b : Prop) :
    ¬ takes P x b ↔ takes P (-x) (¬ b) := by
  have t := total x
  simp only [takes,neg_neg]
  tauto
theorem takes_mid (p : ConeLaw P) {a b r : E} {l m n : ℝ} (hl : 0 < l)
    (hm : 0 < m) (hn : 0 < n) (eq : l • a + m • b = n • r)
    {A B R : Prop} (h : A → B → R) (u : takes P a A) (v : takes P b B) :
    takes P r R := by
  have la := p.mul hl.le u.1
  have mb := p.mul hm.le v.1
  refine ⟨divide_mem p hn (eq ▸ p.add la mb),fun nr => h (u.2 ?_) (v.2 ?_)⟩
  · apply divide_mem p hl
    have t := p.add mb (p.mul hn.le nr)
    rw [smul_neg,← eq,show m • b + -(l • a + m • b) = l • (-a) by module] at t
    exact t
  · apply divide_mem p hm
    have t := p.add la (p.mul hn.le nr)
    rw [smul_neg,← eq,show l • a + -(l • a + m • b) = m • (-b) by module] at t
    exact t
end
end FreeOrbit131
end
end

-- Algebraic133
section
noncomputable section
open Classical
open scoped NNReal
namespace FreeOrbit131
section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
inductive Generated (G : Set E) : E → Prop
  | zero : Generated G 0
  | gen {x : E} : x ∈ G → Generated G x
  | add {x y : E} : Generated G x → Generated G y → Generated G (x + y)
  | scale {t : ℝ} {x : E} : 0 ≤ t → Generated G x → Generated G (t • x)
theorem generated_law (G : Set E) : ConeLaw {x | Generated G x} :=
  ⟨.zero,fun u v => .add u v,fun h u => .scale h u⟩
theorem generated_min {P G : Set E} (p : ConeLaw P) (h : G ⊆ P) {x : E}
    (m : Generated G x) : x ∈ P := by
  induction m with
  | zero => exact p.zero
  | gen g => exact h g
  | add _ _ u v => exact p.add u v
  | scale ht _ u => exact p.mul ht u
end
end FreeOrbit131
end
end

-- ConeRead226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
abbrev ClosedPos (M : CoxeterMatrix I) (A : Set (RootSpace I)) :=
  ∀ a b, a ∈ A → b ∈ A → ∀ p q : ℝ, 0 < p → 0 < q →
    p • a + q • b ∈ positiveRoots M → p • a + q • b ∈ A
lemma restore {A : Set (RootSpace I)} (h : ClosedPos M A) :
    ClosedInRoots (positiveRoots M) A := by
  intro a b ha hb p q hp hq t
  rcases hp.eq_or_lt with rfl|u
  · have hq' : 0 < q := hq.lt_of_ne (by
      intro e
      exact ne_zero_of_mem_positiveRoots t (by simp [← e]))
    have eq : (q/2) • b + (q/2) • b = (0 : ℝ) • a + q • b := by
      rw [← add_smul,add_halves,zero_smul,zero_add]
    rw [← eq] at t ⊢
    exact h _ _ hb hb _ _ (by positivity) (by positivity) t
  rcases hq.eq_or_lt with rfl|v
  · have eq : (p/2) • a + (p/2) • a = p • a + (0 : ℝ) • b := by
      rw [← add_smul,add_halves,zero_smul,add_zero]
    rw [← eq] at t ⊢
    exact h _ _ ha ha _ _ (by positivity) (by positivity) t
  exact h _ _ ha hb p q u v t
variable {P : Set (RootSpace I)}
def readCone (law : ConeLaw P) (full : ∀ a, a ∈ P ∨ -a ∈ P)
    (x : Biclosed M) : Biclosed M := by
  refine ⟨{a ∈ positiveRoots M | takes P a (a ∈ x.val)},fun _ h => h.1,
    restore ?_,restore ?_⟩
  · intro a b ha hb p q hp hq t
    refine ⟨t,takes_mid law hp hq zero_lt_one (one_smul ℝ _).symm
      (fun a' b' => x.property.2.1 a b a' b' p q hp.le hq.le t) ha.2 hb.2⟩
  · intro a b ha hb p q hp hq t
    have u := (takes_neg full a (a ∈ x.val)).mp (fun s => ha.2 ⟨ha.1,s⟩)
    have v := (takes_neg full b (b ∈ x.val)).mp (fun s => hb.2 ⟨hb.1,s⟩)
    refine ⟨t, fun r => (takes_neg full _ _).mpr ?_ r.2⟩
    exact takes_mid law hp hq zero_lt_one (by rw [one_smul,smul_neg,smul_neg,neg_add])
      (fun a' b' => (x.property.2.2 a b ⟨ha.1,a'⟩ ⟨hb.1,b'⟩ p q hp.le hq.le t).2) u v
lemma read_rule {law : ConeLaw P} {full : ∀ a, a ∈ P ∨ -a ∈ P} :
    z ∈ (readCone law full x).val ↔ z ∈ positiveRoots M ∧ takes P z (z ∈ x.val) := Iff.rfl
end Local226
end
end

-- Planes226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
def wing (x u : Biclosed M) : Set (RootSpace I) :=
  {z | ∃ a ∈ u.val \ x.val, ∃ b ∈ u.val \ x.val,
    ∀ W : Submodule ℝ (RootSpace I), a ∈ W → b ∈ W → z ∈ W}
lemma wing_self (h : z ∈ u.val \ x.val) : z ∈ wing x u :=
  ⟨z,h,z,h,fun _ e _ => e⟩
lemma wing_sub {W : Submodule ℝ (RootSpace I)}
    (h : u.val \ x.val ⊆ W) (m : z ∈ wing x u) : z ∈ W := by
  obtain ⟨a,ha,b,hb,t⟩ := m
  exact t W (h ha) (h hb)
def Inside (S : Set (RootSpace I)) (a b c : RootSpace I) :=
  a ∈ S ∧ b ∈ S ∧ c ∈ S
lemma wing_closure {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (e : p • a + q • b = c)
    (h : (a ∈ u.val \ x.val ∧ b ∈ u.val \ x.val) ∨
      (a ∈ u.val \ x.val ∧ c ∈ u.val \ x.val) ∨
      (b ∈ u.val \ x.val ∧ c ∈ u.val \ x.val)) :
    Inside (wing x u) a b c := by
  rcases h with ⟨u₁,u₂⟩|⟨u₁,u₃⟩|⟨u₂,u₃⟩
  · exact ⟨wing_self u₁,wing_self u₂,a,u₁,b,u₂,fun W s t =>
      e ▸ W.add_mem (W.smul_mem p s) (W.smul_mem q t)⟩
  · refine ⟨wing_self u₁,⟨a,u₁,c,u₃,?_⟩,wing_self u₃⟩
    intro W s t
    have d := W.sub_mem t (W.smul_mem p s)
    rw [← e,add_sub_cancel_left] at d
    simpa [inv_smul_smul₀ hq.ne'] using W.smul_mem q⁻¹ d
  · refine ⟨⟨b,u₂,c,u₃,?_⟩,wing_self u₂,wing_self u₃⟩
    intro W s t
    have d := W.sub_mem t (W.smul_mem q s)
    rw [← e,add_sub_cancel_right] at d
    simpa [inv_smul_smul₀ hp.ne'] using W.smul_mem p⁻¹ d
def Realizes (S : Set (RootSpace I)) (a b c : RootSpace I) (y : Biclosed M) :=
  (a ∈ S ↔ a ∈ y.val) ∧ (b ∈ S ↔ b ∈ y.val) ∧ (c ∈ S ↔ c ∈ y.val)
lemma outside_wing {S : Set (RootSpace I)}
    (l : x.val ⊆ S) (r : S ⊆ u.val) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (e : p • a + q • b = c)
    (h : ¬ Inside (wing x u) a b c) :
    Realizes S a b c x ∨ Realizes S a b c u := by
  have ne := mt (wing_closure (x := x) (u := u) hp hq e) h
  have hx {z} (d : ¬(z ∈ S ∧ z ∉ x.val)) : z ∈ S ↔ z ∈ x.val :=
    ⟨fun h => Classical.byContradiction (fun e => d ⟨h,e⟩), fun h => l h⟩
  have hu {z} (d : z ∉ u.val \ x.val) : z ∈ S ↔ z ∈ u.val :=
    ⟨fun h => r h, fun h => l (Classical.byContradiction (fun e => d ⟨h,e⟩))⟩
  by_cases da : a ∈ S ∧ a ∉ x.val
  · have t : a ∈ u.val \ x.val := ⟨r da.1,da.2⟩
    exact .inr ⟨iff_of_true da.1 t.1, hu fun e => ne (.inl ⟨t,e⟩),
      hu fun e => ne (.inr (.inl ⟨t,e⟩))⟩
  by_cases db : b ∈ S ∧ b ∉ x.val
  · have t : b ∈ u.val \ x.val := ⟨r db.1,db.2⟩
    exact .inr ⟨hu fun e => ne (.inl ⟨e,t⟩), iff_of_true db.1 t.1,
      hu fun e => ne (.inr (.inr ⟨t,e⟩))⟩
  by_cases dc : c ∈ S ∧ c ∉ x.val
  · have t : c ∈ u.val \ x.val := ⟨r dc.1,dc.2⟩
    exact .inr ⟨hu fun e => ne (.inr (.inl ⟨e,t⟩)),
      hu fun e => ne (.inr (.inr ⟨e,t⟩)),iff_of_true dc.1 t.1⟩
  exact .inl ⟨hx da,hx db,hx dc⟩
end Local226
end
end

-- Patch226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
def common (x u v : Biclosed M) := wing x u ∩ wing x v
lemma common_self (h : z ∉ x.val) (s : z ∈ u.val) (t : z ∈ v.val) :
    z ∈ common x u v := ⟨wing_self ⟨s,h⟩,wing_self ⟨t,h⟩⟩
lemma from_local {S : Set (RootSpace I)} (pos : S ⊆ positiveRoots M)
    (test : ∀ a b, a ∈ positiveRoots M → b ∈ positiveRoots M →
      ∀ p q : ℝ, 0 < p → 0 < q → p • a + q • b ∈ positiveRoots M →
      ∃ y : Biclosed M, Realizes S a b (p • a + q • b) y) :
    ∃ z : Biclosed M, z.val = S := by
  refine ⟨⟨S,pos,restore ?_,restore ?_⟩,rfl⟩
  · intro a b ha hb p q hp hq t
    obtain ⟨y,d,e,f⟩ := test _ _ (pos ha) (pos hb) _ _ hp hq t
    exact f.mpr (y.property.2.1 _ _ (d.mp ha) (e.mp hb) _ _ hp.le hq.le t)
  intro a b ha hb p q hp hq t
  obtain ⟨y,d,e,f⟩ := test _ _ ha.1 hb.1 _ _ hp hq t
  exact ⟨t, fun h => (y.property.2.2 _ _ ⟨ha.1,fun j => ha.2 (d.mpr j)⟩
    ⟨hb.1,fun j => hb.2 (e.mpr j)⟩ _ _ hp.le hq.le t).2 (f.mp h)⟩
theorem patch (xu : x ≤ u) (xv : x ≤ v)
    (lo : ∀ a ∈ common x u v, a ∈ x.val → a ∈ y.val)
    (hi : ∀ a ∈ common x u v, a ∈ y.val → a ∈ u.val ∧ a ∈ v.val) :
    ∃ w : Biclosed M, x ≤ w ∧ w ≤ u ∧ w ≤ v ∧
      ∀ a ∈ common x u v, a ∈ w.val ↔ a ∈ y.val := by
  let S := x.val ∪ (y.val ∩ common x u v)
  have l : x.val ⊆ S := Set.subset_union_left
  have r : S ⊆ u.val := by
    rintro a (h|⟨t,h⟩)
    · exact xu h
    · exact (hi a h t).1
  have s : S ⊆ v.val := by
    rintro a (h|⟨t,h⟩)
    · exact xv h
    · exact (hi a h t).2
  have m (a) (h : a ∈ common x u v) : a ∈ S ↔ a ∈ y.val :=
    ⟨fun t => t.elim (lo a h) And.left,fun t => .inr ⟨t,h⟩⟩
  have hm : ∃ w : Biclosed M, w.val = S := by
    apply from_local (r.trans u.property.1)
    intro a b _ _ p q hp hq _
    by_cases h : Inside (wing x u) a b (p • a + q • b)
    · by_cases k : Inside (wing x v) a b (p • a + q • b)
      · exact ⟨y,m _ ⟨h.1,k.1⟩,m _ ⟨h.2.1,k.2.1⟩,m _ ⟨h.2.2,k.2.2⟩⟩
      exact (outside_wing l s hp hq rfl k).elim (fun j => ⟨x,j⟩) (fun j => ⟨v,j⟩)
    exact (outside_wing l r hp hq rfl h).elim (fun j => ⟨x,j⟩) (fun j => ⟨u,j⟩)
  obtain ⟨w,hw⟩ := hm
  exact ⟨w,show x.val ⊆ w.val from hw.symm ▸ l,show w.val ⊆ u.val from hw.symm ▸ r,
    show w.val ⊆ v.val from hw.symm ▸ s,by rw [hw]; exact m⟩
end Local226
end
end

-- Forcing226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
def pins (x u v : Biclosed M) : Set (RootSpace I) :=
  (x.val ∩ common x u v) ∪
    (fun z => -z) '' (((opp u).val ∪ (opp v).val) ∩ common x u v)
abbrev Stuck (x u v : Biclosed M) : Prop :=
  ∀ t, x ≤ t → t ≤ u → t ≤ v → t ≤ x
theorem local_force (xu : x ≤ u) (xv : x ≤ v)
    (mx : Stuck x u v) (no : z ∉ x.val) (yes : z ∈ u.val) (also : z ∈ v.val)
    {P : Set (RootSpace I)} (law : ConeLaw P) (sub : pins x u v ⊆ P) :
    -z ∈ P := by
  by_contra h
  obtain ⟨Q,pq,g,out,full⟩ := total_extension law h
  let y := readCone g full x
  have pos (a) (ha : a ∈ common x u v) (t : a ∈ x.val) : a ∈ y.val :=
    ⟨x.property.1 t, pq (sub (.inl ⟨t,ha⟩)), fun _ => t⟩
  have neg (a) (ha : a ∈ common x u v) (t : a ∈ y.val) :
      a ∈ u.val ∧ a ∈ v.val := by
    have ban (d : a ∈ (opp u).val ∪ (opp v).val) : a ∈ x.val :=
      t.2.2 (pq (sub (.inr ⟨a,⟨d,ha⟩,rfl⟩)))
    exact ⟨Classical.byContradiction fun e => e (xu (ban (.inl ⟨t.1,e⟩))),
      Classical.byContradiction fun e => e (xv (ban (.inr ⟨t.1,e⟩)))⟩
  obtain ⟨w,xw,wu,wv,wh⟩ := patch xu xv pos neg
  have mem : z ∈ y.val := ⟨u.property.1 yes,(full z).resolve_right out,fun t => (out t).elim⟩
  exact no (mx w xw wu wv ((wh z (common_self no yes also)).mpr mem))
theorem negative_certificate (xu : x ≤ u) (xv : x ≤ v)
    (mx : Stuck x u v) (no : z ∉ x.val) (yes : z ∈ u.val) (also : z ∈ v.val) :
    Generated (pins x u v) (-z) :=
  local_force xu xv mx no yes also (generated_law _) (fun _ m => Generated.gen m)
end Local226
end
end

-- Opposite226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
abbrev Sealed (u x y : Biclosed M) : Prop :=
  ∀ t, t ≤ u → x ≤ t → y ≤ t → u ≤ t
lemma flip (mx : Sealed u x y) : Stuck (opp u) (opp x) (opp y) := by
  intro t s a b
  have t₁ := contravariant s
  have t₂ := contravariant a
  have t₃ := contravariant b
  rw [opp_opp] at t₁ t₂ t₃
  have v := contravariant (mx _ t₁ t₂ t₃)
  rwa [opp_opp] at v
lemma flip_gap (x u : Biclosed M) : (opp x).val \ (opp u).val = u.val \ x.val := by
  ext a
  exact ⟨fun h => ⟨Classical.byContradiction fun k => h.2 ⟨h.1.1,k⟩,h.1.2⟩,
    fun h => ⟨⟨u.property.1 h.1,h.2⟩,fun k => k.2 h.1⟩⟩
lemma flip_wing (x u : Biclosed M) : wing (opp u) (opp x) = wing x u := by
  unfold wing
  rw [flip_gap]
lemma inverse_law {P : Set (RootSpace I)} (m : ConeLaw P) :
    ConeLaw {a | -a ∈ P} := by
  refine ⟨show -(0 : RootSpace I) ∈ P by simpa using m.zero,?_,?_⟩
  · intro a b ha hb
    change -(a+b) ∈ P
    rw [neg_add]
    exact m.add ha hb
  intro r a hr ha
  change -(r • a) ∈ P
  rw [← smul_neg]
  exact m.mul hr ha
theorem upper_force (xu : x ≤ u) (yu : y ≤ u)
    (mu : Sealed u x y) (yes : z ∈ u.val) (no : z ∉ x.val) (nor : z ∉ y.val)
    {P : Set (RootSpace I)} (law : ConeLaw P)
    (sub : ∀ a ∈ pins (opp u) (opp x) (opp y), -a ∈ P) : z ∈ P := by
  have pos := u.property.1 yes
  have t : - -z ∈ P := local_force (contravariant xu) (contravariant yu) (flip mu)
    (z := z) (fun h => h.2 yes) ⟨pos,no⟩ ⟨pos,nor⟩ (inverse_law law) (fun a h => sub a h)
  rwa [neg_neg] at t
end Local226
end
end

-- Gap226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
def facePins (x y u v : Biclosed M) :=
  ((x.val ∪ y.val) ∩ wing x u) ∪
  (fun z => -z) '' (((opp u).val ∪ (opp v).val) ∩ wing x u)
lemma pins_on_face : pins x u v ⊆ facePins x y u v := by
  rintro a (⟨t,m,_⟩|⟨b,⟨t,m,_⟩,rfl⟩)
  · exact .inl ⟨.inl t,m⟩
  exact .inr ⟨b,⟨t,m⟩,rfl⟩
lemma upper_on_face (h : a ∈ pins (opp u) (opp x) (opp y)) :
    -a ∈ facePins x y u v := by
  unfold pins common at h
  rw [opp_opp,opp_opp,flip_wing] at h
  rcases h with ⟨hu,m,_⟩|⟨b,⟨t,m,_⟩,rfl⟩
  · exact .inr ⟨a,⟨.inl hu,m⟩,rfl⟩
  rw [neg_neg]
  exact .inl ⟨t,m⟩
lemma face_local {W : Submodule ℝ (RootSpace I)} (m : u.val \ x.val ⊆ W) :
    facePins x y u v ⊆ W := by
  rintro a (⟨_,h⟩|⟨b,⟨_,h⟩,rfl⟩)
  · exact wing_sub m h
  exact W.neg_mem (wing_sub m h)
theorem gap_sides (t : Tight x y u v) (m : z ∈ u.val \ x.val)
    {P : Set (RootSpace I)} (law : ConeLaw P) (sub : facePins x y u v ⊆ P) :
    z ∈ P ∧ -z ∈ P := by
  constructor
  · by_cases s : z ∈ y.val
    · exact sub (.inl ⟨.inr s,wing_self m⟩)
    exact upper_force t.xu t.yu t.mu m.1 m.2 s law (fun _ h => sub (upper_on_face h))
  by_cases r : z ∈ v.val
  · exact local_force t.xu t.xv t.mx m.2 m.1 r law (pins_on_face.trans sub)
  exact sub (.inr ⟨z,⟨.inr ⟨u.property.1 m.1,r⟩,wing_self m⟩,rfl⟩)
end Local226
end
end

-- PositiveSpan226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
section General
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {G D P : Set E} {t : E}
lemma span_inside (m : ConeLaw P) (h : ∀ a ∈ D, a ∈ P ∧ -a ∈ P)
    (ht : t ∈ Submodule.span ℝ D) : t ∈ P ∧ -t ∈ P := by
  induction ht using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => exact ⟨m.zero,by simpa using m.zero⟩
  | add a b _ _ ha hb =>
    rw [neg_add]
    exact ⟨m.add ha.1 hb.1,m.add ha.2 hb.2⟩
  | smul r a _ ha =>
    rcases le_total 0 r with u|u
    · exact ⟨m.mul u ha.1,by rw [← smul_neg]; exact m.mul u ha.2⟩
    have e := neg_nonneg.mpr u
    exact ⟨by simpa using m.mul e ha.2,by simpa using m.mul e ha.1⟩
lemma conic_span (incl : G ⊆ Submodule.span ℝ D)
    (h : ∀ a ∈ D, Generated G a ∧ Generated G (-a)) :
    {a | Generated G a} = (Submodule.span ℝ D : Set E) := by
  let W := Submodule.span ℝ D
  have law : ConeLaw (W : Set E) :=
    ⟨W.zero_mem,fun a b => W.add_mem a b,fun {r} _ _ b => W.smul_mem r b⟩
  exact Set.Subset.antisymm (fun _ p => generated_min law incl p)
    (fun _ a => (span_inside (generated_law G) h a).1)
lemma finite_generation (h : Generated G t) :
    ∃ F : Finset E, ↑F ⊆ G ∧ Generated (F : Set E) t := by
  induction h with
  | zero => exact ⟨∅,by simp,.zero⟩
  | gen m => exact ⟨{_},by simpa using m,.gen (by simp)⟩
  | add a b s t =>
    obtain ⟨A,u,v⟩ := s
    obtain ⟨B,w,r⟩ := t
    refine ⟨A ∪ B,by simpa using Set.union_subset u w,.add ?_ ?_⟩
    · exact generated_min (generated_law _) (fun _ h =>
        Generated.gen (Finset.mem_union.mpr (.inl h))) v
    exact generated_min (generated_law _) (fun _ h =>
      Generated.gen (Finset.mem_union.mpr (.inr h))) r
  | scale hm _ s =>
    obtain ⟨A,u,v⟩ := s
    exact ⟨A,u,.scale hm v⟩
end General
theorem single_gap (t : Tight x y u v) :
    {a | Generated (facePins x y u v) a} =
      (Submodule.span ℝ (u.val \ x.val) : Set (RootSpace I)) :=
  conic_span (face_local Submodule.subset_span) (fun _ m =>
    gap_sides t m (generated_law _) (fun _ g => Generated.gen g))
end Local226
end
end

-- Three226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
abbrev tripleRelation (a b c : RootSpace I) : Prop :=
  ∃ p q r : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ p • a + q • b + r • c = 0
lemma shift (e : tripleRelation a b c) : tripleRelation b c a := by
  obtain ⟨p,q,r,hp,hq,hr,g⟩ := e
  exact ⟨q,r,p,hq,hr,hp,by rwa [add_comm,← add_assoc]⟩
lemma all_neg (e : tripleRelation a b c) : tripleRelation (-a) (-b) (-c) := by
  obtain ⟨p,q,r,hp,hq,hr,g⟩ := e
  exact ⟨p,q,r,hp,hq,hr,by rw [smul_neg,smul_neg,smul_neg,← neg_add,← neg_add,g,neg_zero]⟩
lemma no_pos (ta : a ∈ positiveRoots M) (tb : b ∈ positiveRoots M)
    (tc : c ∈ positiveRoots M) : ¬ tripleRelation a b c := by
  rintro ⟨p,q,r,hp,hq,hr,e⟩
  apply ne_zero_of_mem_positiveRoots ta
  ext i
  have t := DFunLike.congr_fun e i
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.zero_apply] at t ⊢
  exact le_antisymm (le_of_mul_le_mul_left (by
    rw [mul_zero]
    linarith [mul_nonneg hq.le (tb.1 i),mul_nonneg hr.le (tc.1 i)]) hp) (ta.1 i)
lemma mixed (ha : a ∈ x.val) (hb : b ∈ x.val) (hc : -c ∈ (opp x).val) :
    ¬ tripleRelation a b c := by
  rintro ⟨p,q,r,hp,hq,hr,e⟩
  have eq : (r⁻¹*p) • a + (r⁻¹*q) • b = -c := by
    rw [mul_smul,mul_smul,← smul_add,eq_neg_of_add_eq_zero_left e,smul_neg,
      inv_smul_smul₀ hr.ne']
  have m := x.property.2.1 a b ha hb _ _ (mul_pos (inv_pos.mpr hr) hp).le
    (mul_pos (inv_pos.mpr hr) hq).le (eq.symm ▸ hc.1)
  exact hc.2 (eq ▸ m)
def yes (x y : Biclosed M) := x.val ∪ y.val
def no (u v : Biclosed M) := (opp u).val ∪ (opp v).val
lemma pin_bit (zmem : z ∈ facePins x y u v) : z ∈ yes x y ∨ -z ∈ no u v := by
  rcases zmem with ⟨h,_⟩|⟨a,⟨h,_⟩,rfl⟩
  · exact .inl h
  exact .inr (by rwa [neg_neg])
end Local226
end
end

-- Triangle226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
lemma to_upper (xu : x ≤ u) (yu : y ≤ u) (m : z ∈ yes x y) : z ∈ u.val :=
  m.elim (fun h => xu h) (fun h => yu h)
lemma to_out (xu : x ≤ u) (xv : x ≤ v) (m : z ∈ no u v) : z ∈ (opp x).val :=
  m.elim (fun h => contravariant xu h) (fun h => contravariant xv h)
lemma mixed_up (t : Tight x y u v)
    (pa : a ∈ yes x y) (pb : b ∈ yes x y) (nc : -c ∈ no u v) :
    ¬ tripleRelation a b c := by
  rcases nc with h|h
  · exact mixed (to_upper t.xu t.yu pa) (to_upper t.xu t.yu pb) h
  exact mixed (to_upper t.xv t.yv pa) (to_upper t.xv t.yv pb) h
lemma mixed_down (t : Tight x y u v)
    (na : -a ∈ no u v) (nb : -b ∈ no u v) (pc : c ∈ yes x y) :
    ¬ tripleRelation a b c := by
  intro g
  rcases pc with h|h
  · exact mixed (to_out t.xu t.xv na) (to_out t.xu t.xv nb)
      (by rw [opp_opp,neg_neg]; exact h) (all_neg g)
  exact mixed (to_out t.yu t.yv na) (to_out t.yu t.yv nb)
    (by rw [opp_opp,neg_neg]; exact h) (all_neg g)
theorem no_triangle (t : Tight x y u v)
    (ta : a ∈ facePins x y u v) (tb : b ∈ facePins x y u v)
    (tc : c ∈ facePins x y u v) : ¬ tripleRelation a b c := by
  have p {d} (s : d ∈ yes x y) := u.property.1 (to_upper t.xu t.yu s)
  have n {d} (s : d ∈ no u v) := (opp x).property.1 (to_out t.xu t.xv s)
  intro h
  rcases pin_bit ta with ha|ha <;>
    rcases pin_bit tb with hb|hb <;> rcases pin_bit tc with hc|hc
  · exact no_pos (p ha) (p hb) (p hc) h
  · exact mixed_up t ha hb hc h
  · exact mixed_up t hc ha hb (shift (shift h))
  · exact mixed_down t hb hc ha (shift h)
  · exact mixed_up t hb hc ha (shift h)
  · exact mixed_down t hc ha hb (shift (shift h))
  · exact mixed_down t ha hb hc h
  exact no_pos (n ha) (n hb) (n hc) (all_neg h)
end Local226
end
end

-- Origin226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
section General
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {G : Set E} {t : E}
lemma weigh {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {r s : E} (hr : r ∈ convexHull ℝ G) (hs : s ∈ convexHull ℝ G) :
    (p+q)⁻¹ • (p • r + q • s) ∈ convexHull ℝ G := by
  rw [smul_add,← mul_smul,← mul_smul]
  exact (convex_convexHull ℝ G) hr hs (by positivity) (by positivity)
    (by rw [← mul_add,inv_mul_cancel₀ (add_pos hp hq).ne'])
lemma normal (h : Generated G t) : t = 0 ∨
    ∃ a : ℝ, 0 < a ∧ ∃ x ∈ convexHull ℝ G, t = a • x := by
  induction h with
  | zero => exact .inl rfl
  | @gen x m => exact .inr ⟨1,one_pos,x,subset_convexHull ℝ G m,(one_smul _ _).symm⟩
  | @add x y _ _ u v =>
    rcases u with rfl|⟨a,ha,s,hs,k⟩
    · simpa only [zero_add] using v
    rcases v with rfl|⟨b,hb,r,hr,l⟩
    · exact .inr ⟨a,ha,s,hs,by rwa [add_zero]⟩
    subst x y
    exact .inr ⟨a+b,add_pos ha hb,_,weigh ha hb hs hr,
      (smul_inv_smul₀ (add_pos ha hb).ne' _).symm⟩
  | scale hm _ s =>
    rcases s with rfl|⟨p,hp,x,hx,e⟩
    · exact .inl (smul_zero _)
    rcases hm.eq_or_lt with rfl|m
    · exact .inl (zero_smul _ _)
    exact .inr ⟨_,mul_pos m hp,x,hx,by rw [e,mul_smul]⟩
lemma origin (ne : t ≠ 0) (a : Generated G t) (b : Generated G (-t)) :
    (0 : E) ∈ convexHull ℝ G := by
  obtain ⟨p,hp,r,hr,k⟩ := (normal a).resolve_left ne
  obtain ⟨q,hq,s,hs,l⟩ := (normal b).resolve_left (neg_ne_zero.mpr ne)
  have w := weigh hp hq hr hs
  rwa [← k,← l,add_neg_cancel,smul_zero] at w
end General
theorem gap_origin (t : Tight x y u v) (d : x ≠ u) :
    (0 : RootSpace I) ∈ convexHull ℝ (facePins x y u v) := by
  have n : ¬u.val ⊆ x.val := fun le => d (le_antisymm t.xu le)
  obtain ⟨z,h,k⟩ := Set.not_subset.mp n
  have b := gap_sides t (z := z) ⟨h,k⟩ (generated_law _) (fun _ m => Generated.gen m)
  exact origin (ne_zero_of_mem_positiveRoots (u.property.1 h)) b.1 b.2
end Local226
end
end

-- GapCircuit226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
lemma at_least_four (t : Tight x y u v)
    {J : Type} (s : Finset J) (p : J → RootSpace I) (w : J → ℝ)
    (mem : ∀ i, p i ∈ facePins x y u v) (hw : ∀ i, 0 < w i)
    (one : ∑ i ∈ s, w i = 1) (zero : ∑ i ∈ s, w i • p i = 0) : 4 ≤ s.card := by
  by_contra! h
  have sm : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases sm with e|e|e|e
  · rw [Finset.card_eq_zero.mp e,Finset.sum_empty] at one
    exact zero_ne_one one
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp e
    rw [Finset.sum_singleton] at zero
    exact no_triangle t (mem i) (mem i) (mem i)
      ⟨_,_,_,hw i,hw i,hw i,by simp [zero]⟩
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp e
    rw [Finset.sum_pair hij] at zero
    apply no_triangle t (mem i) (mem i) (mem j)
    exact ⟨_,_,_,hw i,hw i,add_pos (hw j) (hw j),by
      rw [add_smul,add_add_add_comm,zero,add_zero]⟩
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp e
  apply no_triangle t (mem i) (mem j) (mem k)
  exact ⟨_,_,_,hw i,hw j,hw k,by simpa [hij,hik,hjk,add_assoc] using zero⟩
theorem gap_circuit (t : Tight x y u v) (d : x ≠ u) :
    ∃ (J : Type) (_ : Fintype J) (p : J → RootSpace I) (w : J → ℝ),
      4 ≤ Fintype.card J ∧ (∀ i, p i ∈ facePins x y u v) ∧ AffineIndependent ℝ p ∧
        (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = 0 := by
  obtain ⟨J,f,p,w,h,a,pw,one,g⟩ :=
    eq_pos_convex_span_of_mem_convexHull (gap_origin t d)
  have m (i : J) : p i ∈ facePins x y u v := h ⟨i,rfl⟩
  exact ⟨J,f,p,w,at_least_four t Finset.univ p w m pw one g,m,a,pw,one,g⟩
theorem gap_dimension (t : Tight x y u v) (d : x ≠ u)
    {W : Submodule ℝ (RootSpace I)} [Module.Finite ℝ W] (h : u.val \ x.val ⊆ W) :
    3 ≤ Module.finrank ℝ W := by
  obtain ⟨J,f,p,w,n,s,a,_⟩ := gap_circuit t d
  have pin (i) : p i ∈ W := face_local h (s i)
  have le : vectorSpan ℝ (Set.range p) ≤ W := by
    rw [vectorSpan_def,Submodule.span_le]
    rintro _ ⟨_,⟨b,rfl⟩,_,⟨c,rfl⟩,rfl⟩
    exact W.sub_mem (pin b) (pin c)
  have z := n.trans (a.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_mono le) 1))
  omega
end Local226
end
end

-- Thin226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
abbrev Bridge (x y u v : Biclosed M) :=
  ∃ w, x ≤ w ∧ y ≤ w ∧ w ≤ u ∧ w ≤ v
def Thin (x u : Biclosed M) :=
  ∃ W : Submodule ℝ (RootSpace I), Module.Finite ℝ W ∧
    Module.finrank ℝ W ≤ 2 ∧ u.val \ x.val ⊆ W
lemma Thin.narrow (h : Thin x u) (xw : x ≤ y) (vu : v ≤ u) : Thin y v := by
  obtain ⟨W,f,d,t⟩ := h
  exact ⟨W,f,d,fun _ e => t ⟨vu e.1,fun k => e.2 (xw k)⟩⟩
lemma collapse (t : Tight x y u v) (h : Thin x u) : x = u := by
  obtain ⟨W,f,d,k⟩ := h
  by_contra ne
  exact (by decide : ¬ (3 : ℕ) ≤ 2) ((gap_dimension t ne k).trans d)
theorem one_thin (xu : x ≤ u) (yu : y ≤ u) (xv : x ≤ v) (yv : y ≤ v)
    (h : Thin x u) : Bridge x y u v := by
  obtain ⟨a,b,c,d,xa,yb,cu,dv,t⟩ := tighten xu yu xv yv
  have eq := collapse t (h.narrow xa cu)
  exact ⟨a,xa,(yb.trans t.yu).trans eq.ge,t.xu.trans cu,t.xv.trans dv⟩
theorem interpolate_thin (xu : x ≤ u) (yu : y ≤ u) (xv : x ≤ v) (yv : y ≤ v)
    (h : Thin x u ∨ Thin x v ∨ Thin y u ∨ Thin y v) : Bridge x y u v := by
  rcases h with k|k|k|k
  · exact one_thin xu yu xv yv k
  · obtain ⟨w,a,b,c,d⟩ := one_thin xv yv xu yu k
    exact ⟨w,a,b,d,c⟩
  · obtain ⟨w,a,b,c,d⟩ := one_thin yu xu yv xv k
    exact ⟨w,b,a,c,d⟩
  obtain ⟨w,a,b,c,d⟩ := one_thin yv xv yu xu k
  exact ⟨w,b,a,d,c⟩
end Local226
end
end

-- Global226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
lemma pair_lower (xu : x ≤ u) (xv : x ≤ v) (thin : Thin x u) :
    ∃ a : Biclosed M, a ≤ u ∧ a ≤ v ∧ ∀ y, y ≤ u → y ≤ v → y ≤ a := by
  obtain ⟨a,xa,au,av,m⟩ := maximize xu xv
  refine ⟨a,au,av,fun y yu yv => ?_⟩
  obtain ⟨w,aw,yw,wu,wv⟩ := one_thin au yu av yv (thin.narrow xa le_rfl)
  exact yw.trans (m _ aw wu wv)
lemma pair_upper (xu : x ≤ u) (yu : y ≤ u) (thin : Thin x u) :
    ∃ b : Biclosed M, x ≤ b ∧ y ≤ b ∧ ∀ v, x ≤ v → y ≤ v → b ≤ v := by
  obtain ⟨b,bu,xb,yb,m⟩ := minimize xu yu
  refine ⟨b,xb,yb,fun v xv yv => ?_⟩
  obtain ⟨w,xw,yw,wb,wv⟩ := one_thin xb yb xv yv (thin.narrow le_rfl bu)
  exact (m _ wb xw yw).trans wv
variable {S : Set (Biclosed M)}
theorem join_near (su : u ∈ upperBounds S) (xl : x ∈ lowerBounds (upperBounds S))
    (thin : Thin x u) : ∃ t, IsLUB S t := by
  have step (c : Set (Biclosed M)) (hc : c ⊆ upperBounds S) (ht : IsChain (· ≥ ·) c)
      (z : Biclosed M) (_hz : z ∈ c) : ∃ t ∈ upperBounds S, ∀ w ∈ c, t ≤ w := by
    obtain ⟨t,h,_⟩ := chain_down c ht
    exact ⟨t,fun _ ha => h.2 (fun _ hw => hc hw ha),h.1⟩
  let A := upperBounds S
  obtain ⟨t,tu,h⟩ := zorn_le_nonempty₀ (α := (Biclosed M)ᵒᵈ) A step u su
  refine ⟨t,h.1,fun v hv => ?_⟩
  obtain ⟨a,at',av,g⟩ := pair_lower (xl h.1) (xl hv) (thin.narrow le_rfl tu)
  have au : a ∈ upperBounds S := fun _ ha => g _ (h.1 ha) (hv ha)
  exact le_trans (h.2 au at') av
theorem meet_near (xs : x ∈ lowerBounds S) (uh : u ∈ upperBounds (lowerBounds S))
    (thin : Thin x u) : ∃ t, IsGLB S t := by
  have step (c : Set (Biclosed M)) (hc : c ⊆ lowerBounds S) (ht : IsChain (· ≤ ·) c)
      (z : Biclosed M) (_hz : z ∈ c) : ∃ t ∈ lowerBounds S, ∀ w ∈ c, w ≤ t := by
    obtain ⟨t,h,_⟩ := chain_up c ht
    exact ⟨t,fun _ ha => h.2 (fun _ hw => hc hw ha),h.1⟩
  obtain ⟨t,xt,h⟩ := zorn_le_nonempty₀ (lowerBounds S) step x xs
  refine ⟨t,h.1,fun v hv => ?_⟩
  obtain ⟨a,ta,va,g⟩ := pair_upper (uh h.1) (uh hv) (thin.narrow xt le_rfl)
  have al : a ∈ lowerBounds S := fun _ ha => g _ (h.1 ha) (hv ha)
  exact va.trans (h.2 al ta)
end Local226
end
end

-- Planar226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
theorem nonempty_bounds (thin : Thin x u) (S : Set (Biclosed M))
    (h : S ⊆ Set.Icc x u) (g : S.Nonempty) :
    (∃ t ∈ Set.Icc x u, IsLUB S t) ∧ (∃ t ∈ Set.Icc x u, IsGLB S t) := by
  obtain ⟨a,ha⟩ := g
  have su : u ∈ upperBounds S := fun _ h' => (h h').2
  have xs : x ∈ lowerBounds S := fun _ h' => (h h').1
  obtain ⟨t,mt⟩ := join_near su (x := x)
    (fun _ z => (xs ha).trans (z ha)) thin
  obtain ⟨r,mr⟩ := meet_near xs (u := u)
    (fun _ z => (z ha).trans (su ha)) thin
  exact ⟨⟨t,⟨(xs ha).trans (mt.1 ha),mt.2 su⟩,mt⟩,
    ⟨r,⟨mr.2 xs,(mr.1 ha).trans (su ha)⟩,mr⟩⟩
theorem planar_interval (xu : x ≤ u) (thin : Thin x u) :
    ∃ L : CompleteLattice (Set.Icc x u), ∀ a b, L.le a b ↔ a ≤ b := by
  have lub (S : Set (Set.Icc x u)) : ∃ t, IsLUB S t := by
    let T : Set (Biclosed M) := insert x (Subtype.val '' S)
    have h : T ⊆ Set.Icc x u := by
      rintro a (rfl|⟨b,_,rfl⟩)
      · exact ⟨le_rfl,xu⟩
      exact b.2
    obtain ⟨z,m,g⟩ := (nonempty_bounds thin T h (Set.insert_nonempty _ _)).1
    refine ⟨⟨z,m⟩,fun a ha => g.1 (show a.val ∈ T from .inr ⟨a,ha,rfl⟩),?_⟩
    intro b hb
    change z ≤ b.val
    apply g.2
    rintro a (rfl|⟨q,hq,rfl⟩)
    · exact b.2.1
    exact hb hq
  choose top good using lub
  let : SupSet (Set.Icc x u) := ⟨top⟩
  exact ⟨completeLatticeOfSup _ good,fun _ _ => Iff.rfl⟩
end Local226
end
end

-- Arrows226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
abbrev Diff (x u : Biclosed M) := u.val \ x.val
def Step (a c b : RootSpace I) : Prop :=
  ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p • a + q • c = b
lemma Step.flip (h : Step a c b) : Step c a b := by
  obtain ⟨p,q,hp,hq,e⟩ := h
  exact ⟨q,p,hq,hp,by rwa [add_comm]⟩
lemma Step.close (h : Step a b c) (ha : a ∈ x.val) (hb : b ∈ x.val)
    (hc : c ∈ positiveRoots M) : c ∈ x.val := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  exact x.property.2.1 a b ha hb _ _ hp.le hq.le hc
def Arrow (x u : Biclosed M) (a b : RootSpace I) : Prop :=
  a ∈ Diff x u ∧ b ∈ Diff x u ∧
    ((∃ c ∈ x.val, Step a c b) ∨ (∃ c ∈ (opp u).val, Step b c a))
theorem Arrow.turn (h : Arrow x u a b) : Arrow (opp u) (opp x) b a := by
  unfold Arrow Diff
  rw [opp_opp, flip_gap]
  exact ⟨h.2.1,h.1,h.2.2.symm⟩
theorem Arrow.force (h : Arrow x u a b) (xy : x ≤ y) (yu : y ≤ u)
    (ha : a ∈ y.val) : b ∈ y.val := by
  rcases h with ⟨_,hb,⟨c,m,d⟩|⟨c,m,d⟩⟩
  · exact d.close ha (xy m) (u.property.1 hb.1)
  by_contra e
  have n : b ∈ (opp y).val := ⟨u.property.1 hb.1,e⟩
  exact (d.close n (contravariant yu m) (y.property.1 ha)).2 ha
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : RootSpace I → E}
def Projective (x u : Biclosed M) (f : RootSpace I → E) :=
  ∀ a ∈ Diff x u, ∀ b ∈ Diff x u, ∀ c ∈ Diff x u, Step a b c →
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p + q = 1 ∧ p • f a + q • f b = f c
def directions (x u : Biclosed M) (f : RootSpace I → E) :=
  {z | ∃ a b, Arrow x u a b ∧ f b - f a = z}
lemma Projective.opp (k : Projective x u f) :
    Projective (Contact223.opp u) (Contact223.opp x) f := by
  unfold Projective Diff
  rw [flip_gap]
  exact k
omit [Module ℝ E] in
lemma reverse_direction {z' : E} (g : z' ∈ directions (opp u) (opp x) f) :
    -z' ∈ directions x u f := by
  obtain ⟨b,a,h,rfl⟩ := g
  have k := h.turn
  rw [opp_opp,opp_opp] at k
  exact ⟨a,b,k,(neg_sub _ _).symm⟩
end Local226
end
end

-- Paint226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
def paint (x u : Biclosed M) (A : Set (RootSpace I)) :=
  x.val ∪ (Diff x u ∩ A)
lemma bounds (xu : x ≤ u) (A : Set (RootSpace I)) :
    x.val ⊆ paint x u A ∧ paint x u A ⊆ u.val :=
  ⟨Set.subset_union_left,fun _ h => h.elim (fun t => xu t) (fun t => t.1.1)⟩
lemma on_diff {A : Set (RootSpace I)} (m : z ∈ Diff x u) :
    z ∈ paint x u A ↔ z ∈ A :=
  ⟨fun h => (h.resolve_left m.2).2,fun s => .inr ⟨m,s⟩⟩
lemma paint_compl (xu : x ≤ u) (A : Set (RootSpace I)) :
    positiveRoots M \ paint x u A = paint (opp u) (opp x) Aᶜ := by
  ext a
  unfold paint Diff
  rw [flip_gap]
  constructor
  · intro h
    by_cases au : a ∈ u.val
    · have ax : a ∉ x.val := fun m => h.2 (.inl m)
      exact .inr ⟨⟨au,ax⟩,fun k => h.2 (.inr ⟨⟨au,ax⟩,k⟩)⟩
    exact .inl ⟨h.1,au⟩
  rintro (m|⟨d,h⟩)
  · exact ⟨m.1,fun t => m.2 ((bounds xu A).2 t)⟩
  exact ⟨u.property.1 d.1,fun t => h ((on_diff d).mp t)⟩
def good (x u : Biclosed M) (A : Set (RootSpace I)) : Prop :=
  (∀ a b, Arrow x u a b → a ∈ A → b ∈ A) ∧
  ∀ a ∈ Diff x u, ∀ b ∈ Diff x u, ∀ c ∈ Diff x u,
    Step a b c → a ∈ A → b ∈ A → c ∈ A
lemma good.closed {A : Set (RootSpace I)} (g : good x u A) (xu : x ≤ u) :
    ClosedInRoots (positiveRoots M) (paint x u A) := by
  apply restore
  intro a b ma mb p q hp hq t
  let c := p • a + q • b
  have e : Step a b c := ⟨p,q,hp,hq,rfl⟩
  have k : c ∈ u.val := e.close ((bounds xu A).2 ma) ((bounds xu A).2 mb) t
  by_cases m : c ∈ x.val
  · exact .inl m
  have z : c ∈ Diff x u := ⟨k,m⟩
  apply (on_diff z).mpr
  rcases ma with sa|⟨da,ha⟩ <;> rcases mb with sb|⟨db,hb⟩
  · exact (m (e.close sa sb t)).elim
  · exact g.1 b c ⟨db,z,.inl ⟨a,sa,e.flip⟩⟩ hb
  · exact g.1 a c ⟨da,z,.inl ⟨b,sb,e⟩⟩ ha
  exact g.2 a da b db c z e ha hb
def decorate {A : Set (RootSpace I)} (xu : x ≤ u)
    (g : good x u A) (h : good (opp u) (opp x) Aᶜ) : Biclosed M :=
  ⟨paint x u A, ((bounds xu A).2.trans u.property.1),g.closed xu,by
    rw [paint_compl xu]
    exact h.closed (contravariant xu)⟩
end Local226
end
end

-- Routing226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
abbrev RootRel (I : Type) := RootSpace I → RootSpace I → Prop
structure Routing (x u : Biclosed M) (R : RootRel I) : Prop where
  fixed : ∀ a b, Arrow x u a b → R a b
  middle : ∀ a ∈ Diff x u, ∀ b ∈ Diff x u, ∀ c ∈ Diff x u, Step a b c →
    (R a c ∧ R c b) ∨ (R b c ∧ R c a)
variable {R : RootRel I}
lemma Routing.dual (r : Routing x u R) :
    Routing (opp u) (opp x) (fun a b => R b a) := by
  constructor
  · intro a b h
    have d := h.turn
    rw [opp_opp,opp_opp] at d
    exact r.fixed _ _ d
  intro a ha b hb c hc m
  unfold Diff at ha hb hc
  rw [flip_gap] at ha hb hc
  exact (r.middle a ha b hb c hc m).elim (fun k => .inr k.symm) (fun k => .inl k.symm)
lemma Routing.good_of {A : Set (RootSpace I)} (r : Routing x u R)
    (up : ∀ a b, R a b → a ∈ A → b ∈ A) : good x u A := by
  refine ⟨fun a b e => up a b (r.fixed a b e),?_⟩
  intro a ha b hb c hc m h g
  exact (r.middle a ha b hb c hc m).elim (fun e => up a c e.1 h) (fun e => up b c e.1 g)
lemma Routing.realize {A : Set (RootSpace I)} (r : Routing x u R) (xu : x ≤ u)
    (up : ∀ a b, R a b → a ∈ A → b ∈ A) :
    ∃ t, x ≤ t ∧ t ≤ u ∧ ∀ a ∈ Diff x u, a ∈ t.val ↔ a ∈ A := by
  have g : good (opp u) (opp x) Aᶜ := r.dual.good_of
    (fun a b m h e => h (up b a m e))
  exact ⟨decorate xu (r.good_of up) g,(bounds xu A).1,(bounds xu A).2,
    fun _ m => on_diff m⟩
def policy (y : Biclosed M) : RootRel I := fun a b => a ∈ y.val → b ∈ y.val
lemma policy_legal (xy : x ≤ y) (yu : y ≤ u) : Routing x u (policy y) := by
  refine ⟨fun _ _ h => h.force xy yu,?_⟩
  intro a ha b hb c hc m
  have both : a ∈ y.val → b ∈ y.val → c ∈ y.val :=
    fun s t => m.close s t (u.property.1 hc.1)
  have neither : a ∉ y.val → b ∉ y.val → c ∉ y.val := by
    intro s t
    have g : a ∈ (opp y).val := ⟨u.property.1 ha.1,s⟩
    exact (m.close g ⟨u.property.1 hb.1,t⟩ (u.property.1 hc.1)).2
  unfold policy
  tauto
end Local226
end
end

-- Paths226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
abbrev Path {I : Type} (R : RootRel I) := Relation.ReflTransGen R
variable {R : RootRel I}
lemma path_up {A : Set (RootSpace I)} (up : ∀ a b, R a b → a ∈ A → b ∈ A)
    (path : Path R a b) (ma : a ∈ A) : b ∈ A := by
  induction path with
  | refl => exact ma
  | tail _ e ih => exact up _ _ e ih
lemma path_policy (t : Biclosed M) (h : Path (policy t) a b) :
    a ∈ t.val → b ∈ t.val :=
  path_up (A := t.val) (fun _ _ m => m) h
theorem path_test (xu : x ≤ u) (yu : y ≤ u) (xv : x ≤ v) :
    (∃ t, x ≤ t ∧ y ≤ t ∧ t ≤ u ∧ t ≤ v) ↔
      ∃ R : RootRel I, Routing x u R ∧
        ∀ c ∈ Diff x y, ∀ e ∈ Diff v u, ¬ Path R c e := by
  constructor
  · rintro ⟨t,xt,yt,tu,tv⟩
    exact ⟨policy t,policy_legal xt tu,fun _ mc _ me h =>
      me.2 (tv (path_policy t h (yt mc.1)))⟩
  rintro ⟨R,legal,sep⟩
  let A := {a | ∃ c ∈ Diff x y, Path R c a}
  have up : ∀ a b, R a b → a ∈ A → b ∈ A := by
    rintro a b f ⟨c,mc,h⟩
    exact ⟨c,mc,h.tail f⟩
  obtain ⟨t,xt,tu,lab⟩ := legal.realize xu up
  refine ⟨t,xt,?_,tu,?_⟩
  · intro a ha
    by_cases q : a ∈ x.val
    · exact xt q
    exact (lab a ⟨yu ha,q⟩).mpr ⟨a,⟨ha,q⟩,.refl⟩
  intro b hb
  by_contra q
  obtain ⟨c,mc,h⟩ := (lab b ⟨tu hb,fun m => q (xv m)⟩).mp hb
  exact sep c mc b ⟨tu hb,q⟩ h
end Local226
end
end

-- Game226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
variable {R : RootRel I}
lemma stuck_iff (xu : x ≤ u) (xv : x ≤ v) :
    Stuck x u v ↔ ∀ R : RootRel I, Routing x u R →
        ∀ a ∈ Diff x u, ∃ e ∈ Diff v u, Path R a e := by
  constructor
  · intro mx R r a m
    let A := {b | Path R a b}
    obtain ⟨t,xt,tu,lab⟩ := r.realize (A := A) xu
      (fun _ _ h g => Relation.ReflTransGen.tail g h)
    by_contra no
    have tv : t ≤ v := by
      intro b mb
      by_contra f
      exact no ⟨b,⟨tu mb,f⟩,(lab b ⟨tu mb,fun w => f (xv w)⟩).mp mb⟩
    exact m.2 (mx t xt tu tv ((lab a m).mpr (show Path R a a from .refl)))
  intro h t xt tu tv a ma
  by_contra f
  obtain ⟨e,me,w⟩ := h (policy t) (policy_legal xt tu) a ⟨tu ma,f⟩
  exact me.2 (tv (path_policy t w ma))
lemma sealed_iff (xu : x ≤ u) (yu : y ≤ u) :
    Sealed u x y ↔ ∀ R : RootRel I, Routing x u R →
        ∀ a ∈ Diff x u, ∃ c ∈ Diff x y, Path R c a := by
  constructor
  · intro mu R r a m
    let A := {b | ∃ c ∈ Diff x y, Path R c b}
    have up : ∀ a b, R a b → a ∈ A → b ∈ A := by
      rintro s t f ⟨c,mc,h⟩
      exact ⟨c,mc,h.tail f⟩
    obtain ⟨t,xt,tu,lab⟩ := r.realize xu up
    have yt : y ≤ t := by
      intro b mb
      by_cases f : b ∈ x.val
      · exact xt f
      exact (lab b ⟨yu mb,f⟩).mpr ⟨b,⟨mb,f⟩,.refl⟩
    exact (lab a m).mp (mu t tu xt yt m.1)
  intro h t tu xt yt a ma
  by_cases f : a ∈ x.val
  · exact xt f
  obtain ⟨c,mc,w⟩ := h (policy t) (policy_legal xt tu) a ⟨ma,f⟩
  exact path_policy t w (yt mc.1)
theorem strongly_connected (t : Tight x y u v) (r : Routing x u R)
    (jump : ∀ e ∈ Diff v u, ∀ c ∈ Diff x y, R e c)
    (ma : a ∈ Diff x u) (mb : b ∈ Diff x u) : Path R a b := by
  obtain ⟨e,me,h⟩ := (stuck_iff t.xu t.xv).mp t.mx R r a ma
  obtain ⟨c,mc,k⟩ := (sealed_iff t.xu t.yu).mp t.mu R r b mb
  exact (h.tail (jump e me c mc)).trans k
end Local226
end
end

-- Free226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
structure Frame (x y u v : Biclosed M) : Prop where
  xu : x ≤ u
  yu : y ≤ u
  xv : x ≤ v
  yv : y ≤ v
lemma Frame.dual (f : Frame x y u v) : Frame (opp u) (opp v) (opp x) (opp y) :=
  ⟨contravariant f.xu,contravariant f.xv,contravariant f.yu,contravariant f.yv⟩
def free (x y u v : Biclosed M) := (u.val ∩ v.val) \ yes x y
lemma free_opp (x y u v : Biclosed M) :
    free (opp u) (opp v) (opp x) (opp y) = free x y u v := by
  ext a
  constructor
  · intro h
    have hu : a ∈ u.val := by
      by_contra g
      exact h.2 (.inl ⟨h.1.1.1,g⟩)
    have hv : a ∈ v.val := by
      by_contra g
      exact h.2 (.inr ⟨h.1.1.1,g⟩)
    exact ⟨⟨hu,hv⟩,fun e => e.elim h.1.1.2 h.1.2.2⟩
  intro h
  have p := u.property.1 h.1.1
  exact ⟨⟨⟨p,fun k => h.2 (.inl k)⟩,⟨p,fun k => h.2 (.inr k)⟩⟩,
    fun k => k.elim (fun d => d.2 h.1.1) (fun d => d.2 h.1.2)⟩
def fill (x y u v : Biclosed M) (A : Set (RootSpace I)) :=
  yes x y ∪ (free x y u v ∩ A)
lemma Frame.below (f : Frame x y u v) (A : Set (RootSpace I)) :
    fill x y u v A ⊆ u.val ∩ v.val := by
  rintro a (h|h)
  · exact ⟨to_upper f.xu f.yu h, to_upper f.xv f.yv h⟩
  exact h.1.1
lemma free_read {A : Set (RootSpace I)} (m : z ∈ free x y u v) :
    z ∈ fill x y u v A ↔ z ∈ A :=
  ⟨fun h => (h.resolve_left m.2).2,fun e => .inr ⟨m,e⟩⟩
lemma Frame.reversed (f : Frame x y u v) (A : Set (RootSpace I)) :
    positiveRoots M \ fill x y u v A = fill (opp u) (opp v) (opp x) (opp y) Aᶜ := by
  ext z
  unfold fill
  rw [free_opp]
  constructor
  · intro h
    by_cases au : z ∈ u.val
    · by_cases av : z ∈ v.val
      · have d : z ∈ free x y u v := ⟨⟨au,av⟩,fun e => h.2 (.inl e)⟩
        exact .inr ⟨d,fun a => h.2 (.inr ⟨d,a⟩)⟩
      exact .inl (.inr ⟨h.1,av⟩)
    exact .inl (.inl ⟨h.1,au⟩)
  rintro (h|⟨d,e⟩)
  · exact ⟨(to_out f.xu f.xv h).1,fun k => h.elim
      (fun r => r.2 (f.below A k).1) (fun r => r.2 (f.below A k).2)⟩
  exact ⟨u.property.1 d.1.1,fun k => e ((free_read d).mp k)⟩
end Local226
end
end

-- Seeds226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
def start (x y u v : Biclosed M) :=
  {z ∈ free x y u v | ∃ a ∈ yes x y, ∃ b ∈ yes x y, Step a b z}
def arc (x y u v : Biclosed M) (a b : RootSpace I) : Prop :=
  a ∈ free x y u v ∧ b ∈ free x y u v ∧
  ((∃ c ∈ yes x y, Step a c b) ∨ (∃ c ∈ no u v, Step b c a))
lemma arc_dual (h : arc (opp u) (opp v) (opp x) (opp y) a b) :
    arc x y u v b a := by
  unfold arc no yes at *
  rw [opp_opp,opp_opp,free_opp] at h
  exact ⟨h.2.1,h.1,h.2.2.symm⟩
def ready (x y u v : Biclosed M) (A : Set (RootSpace I)) :=
  start x y u v ⊆ A ∧ (∀ a b, arc x y u v a b → a ∈ A → b ∈ A) ∧
    ∀ a ∈ free x y u v, ∀ b ∈ free x y u v, ∀ c ∈ free x y u v,
    Step a b c → a ∈ A → b ∈ A → c ∈ A
variable {A : Set (RootSpace I)}
lemma ready.closed (f : Frame x y u v) (r : ready x y u v A) :
    ClosedInRoots (positiveRoots M) (fill x y u v A) := by
  apply restore
  intro a b ma mb p q hp hq t
  let c := p • a + q • b
  have e : Step a b c := ⟨p,q,hp,hq,rfl⟩
  have ha := f.below A ma
  have hb := f.below A mb
  by_cases s : c ∈ yes x y
  · exact .inl s
  have h : c ∈ free x y u v := ⟨⟨e.close ha.1 hb.1 t,e.close ha.2 hb.2 t⟩,s⟩
  apply (free_read h).mpr
  rcases ma with sa|⟨da,aa⟩ <;> rcases mb with sb|⟨db,ab⟩
  · exact r.1 ⟨h,a,sa,b,sb,e⟩
  · exact r.2.1 b c ⟨db,h,.inl ⟨a,sa,e.flip⟩⟩ ab
  · exact r.2.1 a c ⟨da,h,.inl ⟨b,sb,e⟩⟩ aa
  exact r.2.2 a da b db c h e aa ab
theorem fill_bridge (f : Frame x y u v)
    (r : ready x y u v A) (s : ready (opp u) (opp v) (opp x) (opp y) Aᶜ) :
    Bridge x y u v := by
  let t : Biclosed M := ⟨fill x y u v A,fun _ m => u.property.1 (f.below A m).1,
    r.closed f,by rw [f.reversed]; exact s.closed f.dual⟩
  exact ⟨t,fun _ h => .inl (.inl h),fun _ h => .inl (.inr h),
    fun _ h => (f.below A h).1,fun _ h => (f.below A h).2⟩
end Local226
end
end

-- Reduced226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
abbrev stop (x y u v : Biclosed M) := start (opp u) (opp v) (opp x) (opp y)
structure Rules (x y u v : Biclosed M) (R : RootRel I) : Prop where
  fixed : ∀ a b, arc x y u v a b → R a b
  middle : ∀ a ∈ free x y u v, ∀ b ∈ free x y u v, ∀ c ∈ free x y u v,
    Step a b c → (R a c ∧ R c b) ∨ (R b c ∧ R c a)
variable {R : RootRel I}
lemma Rules.dual (r : Rules x y u v R) :
    Rules (opp u) (opp v) (opp x) (opp y) (fun a b => R b a) := by
  refine ⟨fun _ _ h => r.fixed _ _ (arc_dual h),?_⟩
  rw [free_opp]
  intro a ha b hb c hc m
  exact (r.middle a ha b hb c hc m).elim (fun k => .inr k.symm) (fun k => .inl k.symm)
lemma Rules.ready_of {A : Set (RootSpace I)} (r : Rules x y u v R)
    (source : start x y u v ⊆ A)
    (up : ∀ a b, R a b → a ∈ A → b ∈ A) : ready x y u v A := by
  refine ⟨source,fun a b h => up a b (r.fixed a b h),?_⟩
  intro a ha b hb c hc m h g
  exact (r.middle a ha b hb c hc m).elim (fun e => up a c e.1 h) (fun e => up b c e.1 g)
lemma Rules.safe (f : Frame x y u v) (r : Rules x y u v R)
    (sep : ∀ c ∈ start x y u v, ∀ e ∈ stop x y u v, ¬ Path R c e) :
    Bridge x y u v := by
  let A := {a | ∃ c ∈ start x y u v, Path R c a}
  have up : ∀ a b, R a b → a ∈ A → b ∈ A := by
    rintro a b h ⟨c,m,p⟩
    exact ⟨c,m,p.tail h⟩
  have g : start x y u v ⊆ A := fun a m => ⟨a,m,.refl⟩
  have s : stop x y u v ⊆ Aᶜ := by
    rintro b m ⟨c,d,p⟩
    exact sep c d b m p
  exact fill_bridge f (r.ready_of g up) (r.dual.ready_of s
    (fun a b h m t => m (up b a h t)))
lemma start_mem {w : Biclosed M} (xw : x ≤ w) (yw : y ≤ w)
    (m : z ∈ start x y u v) : z ∈ w.val := by
  obtain ⟨f,a,ma,b,mb,h⟩ := m
  exact h.close (to_upper xw yw ma) (to_upper xw yw mb) (u.property.1 f.1.1)
lemma policy_rules {w : Biclosed M} (xw : x ≤ w) (yw : y ≤ w) (wu : w ≤ u)
    (wv : w ≤ v) : Rules x y u v (policy w) := by
  constructor
  · rintro a b ⟨ma,mb,⟨c,m,h⟩|⟨c,m,h⟩⟩ k
    · exact h.close k (to_upper xw yw m) (u.property.1 mb.1.1)
    by_contra e
    have d : b ∈ (opp w).val := ⟨u.property.1 mb.1.1,e⟩
    exact (h.close d (to_out wu wv m) (w.property.1 k)).2 k
  intro a ma b mb c mc h
  have inc : free x y u v ⊆ Diff x u := fun _ m =>
    ⟨m.1.1,fun t => m.2 (.inl t)⟩
  exact (policy_legal xw wu).middle a (inc ma) b (inc mb) c (inc mc) h
theorem free_test (f : Frame x y u v) :
    Bridge x y u v ↔ ∃ R : RootRel I, Rules x y u v R ∧
      ∀ c ∈ start x y u v, ∀ e ∈ stop x y u v, ¬ Path R c e := by
  constructor
  · rintro ⟨t,xt,yt,tu,tv⟩
    refine ⟨policy t,policy_rules xt yt tu tv,fun c mc e me h => ?_⟩
    exact (start_mem (contravariant tu) (contravariant tv) me).2
      (path_policy t h (start_mem xt yt mc))
  rintro ⟨R,r,s⟩
  exact r.safe f s
end Local226
end
end

-- Vote226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
open Filter
variable {J : Type} {L : Ultrafilter J} {R : J → RootRel I}
def vote (L : Ultrafilter J) (R : J → RootRel I) : RootRel I :=
  fun a b => ∀ᶠ j in L.toFilter, R j a b
lemma vote_path (p : Path (vote L R) a b) :
    ∀ᶠ j in L.toFilter, Path (R j) a b := by
  induction p with
  | refl => exact Eventually.of_forall (fun _ => .refl)
  | tail _ e ih =>
    exact (ih.and e).mono (fun _ h => h.1.tail h.2)
lemma vote_chain (h : ∀ᶠ j in L.toFilter,
    (R j a c ∧ R j c b) ∨ (R j b c ∧ R j c a)) :
    (vote L R a c ∧ vote L R c b) ∨ (vote L R b c ∧ vote L R c a) := by
  by_cases k : ∀ᶠ j in L.toFilter, R j a c ∧ R j c b
  · exact .inl ⟨k.mono fun _ t => t.1,k.mono fun _ t => t.2⟩
  have g : ∀ᶠ j in L.toFilter, ¬ (R j a c ∧ R j c b) :=
    Ultrafilter.eventually_not.mpr k
  have d := (h.and g).mono (fun _ t => t.1.resolve_left t.2)
  exact .inr ⟨d.mono fun _ t => t.1,d.mono fun _ t => t.2⟩
structure Board (x y u v : Biclosed M) (S : Finset (RootSpace I)) (R : RootRel I) : Prop where
  fixed : ∀ a ∈ S, ∀ b ∈ S, arc x y u v a b → R a b
  middle : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
    Step a b c → (R a c ∧ R c b) ∨ (R b c ∧ R c a)
def blocked (x y u v : Biclosed M) (S : Finset (RootSpace I)) :=
  ∀ R : RootRel I, Board x y u v S R →
    ∃ c ∈ S, c ∈ start x y u v ∧ ∃ e ∈ S, e ∈ stop x y u v ∧ Path R c e
theorem of_blocked (f : Frame x y u v) {S : Finset (RootSpace I)}
    (inc : (S : Set (RootSpace I)) ⊆ free x y u v) (g : blocked x y u v S) :
    ¬ Bridge x y u v := by
  intro t
  obtain ⟨R,r,k⟩ := (free_test f).mp t
  have h : Board x y u v S R :=
    ⟨fun _ _ _ _ j => r.fixed _ _ j,
     fun _ ma _ mb _ mc => r.middle _ (inc ma) _ (inc mb) _ (inc mc)⟩
  obtain ⟨c,_,s,e,_,m,p⟩ := g R h
  exact k c s e m p
end Local226
end
end

-- Finite226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
open Filter
lemma stop_free (m : z ∈ stop x y u v) : z ∈ free x y u v := by
  rw [← free_opp]
  exact m.1
theorem finite_test (f : Frame x y u v) :
    ¬ Bridge x y u v ↔ ∃ S : Finset (RootSpace I),
      (S : Set (RootSpace I)) ⊆ free x y u v ∧ blocked x y u v S := by
  refine ⟨?_,fun ⟨_,i,h⟩ => of_blocked f i h⟩
  intro nb
  by_contra n
  let J := Finset (RootSpace I)
  let D : J → J := fun S => S.filter (· ∈ free x y u v)
  have ex (S : J) : ∃ R : RootRel I, Board x y u v (D S) R ∧
      ∀ c ∈ D S, c ∈ start x y u v → ∀ e ∈ D S, e ∈ stop x y u v → ¬ Path R c e := by
    by_contra! h
    refine n ⟨D S,fun _ m => (Finset.mem_filter.mp m).2,?_⟩
    exact h
  choose R ok no using ex
  let L : Ultrafilter J := Ultrafilter.of atTop
  have large (a) (ha : a ∈ free x y u v) : ∀ᶠ S in L.toFilter, a ∈ D S := by
    have t : ∀ᶠ S in L.toFilter, ({a} : J) ⊆ S :=
      (eventually_ge_atTop ({a} : J)).filter_mono (Ultrafilter.of_le _)
    exact t.mono fun _ k => Finset.mem_filter.mpr ⟨k (Finset.mem_singleton_self _),ha⟩
  have legal : Rules x y u v (vote L R) := by
    constructor
    · intro a b e
      exact ((large a e.1).and (large b e.2.1)).mono
        (fun S h => (ok S).fixed a h.1 b h.2 e)
    intro a ma b mb c mc g
    apply vote_chain
    filter_upwards [large a ma, large b mb, large c mc] with S sa sb sc
    exact (ok S).middle a sa b sb c sc g
  apply nb
  apply legal.safe f
  intro c mc e me p
  obtain ⟨S,h,k,l⟩ := ((large c mc.1).and
    ((large e (stop_free me)).and (vote_path p))).exists
  exact no S c h mc e k me l
end Local226
end
end

-- Critical226
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
variable {S : Finset (RootSpace I)} {A : Set (RootSpace I)}
structure Label (x y u v : Biclosed M) (S : Finset (RootSpace I))
    (A : Set (RootSpace I)) : Prop where
  src : ∀ a ∈ S, a ∈ start x y u v → a ∈ A
  dst : ∀ a ∈ S, a ∈ stop x y u v → a ∉ A
  edge : ∀ a ∈ S, ∀ b ∈ S, arc x y u v a b → a ∈ A → b ∈ A
  triple : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, Step a b c →
    (a ∈ A → b ∈ A → c ∈ A) ∧ (a ∉ A → b ∉ A → c ∉ A)
lemma Label.safe (h : Label x y u v S A) : ¬ blocked x y u v S := by
  let R : RootRel I := fun a b => a ∈ A → b ∈ A
  have g : Board x y u v S R := by
    refine ⟨h.edge,?_⟩
    intro a ma b mb c mc e
    have d := h.triple a ma b mb c mc e
    unfold R
    tauto
  intro t
  obtain ⟨c,mc,sc,e,me,te,p⟩ := t R g
  exact h.dst e me te (path_up (A := A) (fun _ _ k => k) p (h.src c mc sc))
theorem label_iff : ¬ blocked x y u v S ↔ ∃ A, Label x y u v S A := by
  refine ⟨fun h => ?_,fun ⟨_,g⟩ => g.safe⟩
  unfold blocked at h
  push Not at h
  obtain ⟨R,g,s⟩ := h
  let A := {a | ∃ c ∈ S, c ∈ start x y u v ∧ Path R c a}
  have up : ∀ a b, R a b → a ∈ A → b ∈ A := by
    rintro a b k ⟨c,m,h,t⟩
    exact ⟨c,m,h,t.tail k⟩
  refine ⟨A,fun a ma d => ⟨a,ma,d,.refl⟩,?_,
    fun a ma b mb e => up a b (g.fixed a ma b mb e),?_⟩
  · rintro b mb e ⟨c,mc,t,p⟩
    exact s c mc t b mb e p
  intro a ma b mb c mc d
  rcases g.middle a ma b mb c mc d with ⟨e,k⟩|⟨e,k⟩
  · exact ⟨fun h _ => up _ _ e h,fun _ n h => n (up _ _ k h)⟩
  exact ⟨fun _ h => up _ _ e h,fun n _ h => n (up _ _ k h)⟩
def Critical (x y u v : Biclosed M) (S : Finset (RootSpace I)) :=
  (S : Set (RootSpace I)) ⊆ free x y u v ∧ blocked x y u v S ∧
  ∀ T : Finset (RootSpace I), T ⊂ S → ∃ A, Label x y u v T A
lemma exists_critical (f : Frame x y u v) (bad : ¬ Bridge x y u v) :
    ∃ S, Critical x y u v S := by
  let Q : ℕ → Prop := fun n => ∃ D : Finset (RootSpace I),
    (D : Set (RootSpace I)) ⊆ free x y u v ∧ blocked x y u v D ∧ D.card = n
  obtain ⟨B,h,g⟩ := (finite_test f).mp bad
  have ex : ∃ n, Q n := ⟨B.card,B,h,g,rfl⟩
  obtain ⟨S,hs,gs,e⟩ := Nat.find_spec ex
  refine ⟨S,hs,gs,fun T k => label_iff.mp fun b => ?_⟩
  have lt := Finset.card_lt_card k
  rw [e] at lt
  exact Nat.find_min ex lt ⟨T,fun _ m => hs (k.1 m),b,rfl⟩
end Local226
end
end

-- Restrict223
section
open Ind222.RankTwo
namespace Contact223
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M}
theorem cut_mono (J : Set I) : Monotone (cut (M := M) J) :=
  fun _ _ h _ hv => ⟨h hv.1,hv.2⟩
theorem cut_le (J : Set I) (x : Biclosed M) : cut J x ≤ x := fun _ hv => hv.1
theorem cut_lt {J : Set I} (h : x ≤ y) (d : sees x y J) : cut J x < cut J y :=
  lt_of_le_not_ge (cut_mono J h) (fun e => sees_iff.mp d (e.trans (cut_le J _)))
theorem restrict_cover (ip : IP M) (h : x ⋖ y) {J : Set I}
    (see : sees x y J) : cut J x ⋖ cut J y := by
  refine ⟨cut_lt h.1.le see,?_⟩
  intro z l u
  have ez : z ≤ extend J z := (adj J).mp (cut_le J _)
  obtain ⟨w,xw,zw,wy,ezw⟩ := ip x z y (extend J z) h.1.le
    (u.le.trans (cut_le J _)) ((adj J).mp l.le) ez
  have xz : ¬z ≤ x := by
    intro zx
    apply l.not_ge
    intro v hv
    exact ⟨zx hv,(u.le hv).2⟩
  exact h.2 (lt_of_le_not_ge xw (fun e => xz (zw.trans e)))
    (lt_of_le_not_ge wy (fun e => u.not_ge ((adj J).mpr (e.trans ezw))))
theorem crossing_support (ip : IP M) (h : x ⋖ y) {i : I} (hx : simpleRoot i ∉ x.val)
    (hy : simpleRoot i ∈ y.val) {v : RootSpace I} (vy : v ∈ y.val) (vx : v ∉ x.val) :
    i ∈ v.support := by
  classical
  obtain ⟨u,uy,_,s⟩ := least_support ip h
  have un := ne_zero_of_mem_positiveRoots (y.2.1 uy)
  obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr un
  have mem := s _ hy hx hj
  rw [simpleRoot_eq_single,Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton] at mem
  exact mem ▸ s _ vy vx hj
theorem crossing_full (ip : IP M) (h : x ⋖ y) {i : I} (hx : simpleRoot i ∉ x.val)
    (hy : simpleRoot i ∈ y.val)
    (smaller : ∀ (J : Set I), J ≠ Set.univ →
      ∀ a b : Biclosed M, cut J a ⋖ cut J b →
        simpleRoot i ∉ (cut J a).val → simpleRoot i ∈ (cut J b).val →
        ∀ v ∈ (cut J b).val, v ≠ simpleRoot i → v ∈ (cut J a).val)
    {v : RootSpace I} (vy : v ∈ y.val) (vx : v ∉ x.val) (ne : v ≠ simpleRoot i) :
    ∀ j, v j ≠ 0 := by
  classical
  intro j eq
  let J : Set I := ↑v.support
  have small : J ≠ Set.univ := by
    intro hJ
    exact Finsupp.mem_support_iff.mp (show j ∈ v.support from
      (show j ∈ J by rw [hJ]; exact Set.mem_univ _)) eq
  have vis : sees x y J := ⟨v,vy,vx,fun _ e => e⟩
  have sy : simpleRoot i ∈ (cut J y).val := by
    refine ⟨hy,?_⟩
    rw [simpleRoot_eq_single,Finsupp.support_single _ one_ne_zero]
    simpa [J] using crossing_support ip h hx hy vy vx
  exact vx (smaller J small x y (restrict_cover ip h vis)
    (fun t => hx t.1) sy _ ⟨vy,fun _ e => e⟩ ne).1
end Contact223
end

-- Opposite223
section
open Ind222.RankTwo RootWall222
namespace Contact223
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M} {u v : RootSpace I}
def low (x y : Biclosed M) (u : RootSpace I) : Prop :=
  ∃ a : Biclosed M, a ≤ y ∧ u ∈ a.val ∧ ∀ z ∈ a.val, z ≠ u → z ∈ x.val
def high (x y : Biclosed M) (u : RootSpace I) : Prop :=
  ∃ b : Biclosed M, x ≤ b ∧ u ∉ b.val ∧ ∀ z ∈ y.val, z ≠ u → z ∈ b.val
theorem same_root (ip : IP M) (h : x ⋖ y) (xu : u ∉ x.val) (yv : v ∈ y.val)
    (lo : low x y u) (hi : high x y v) : u = v := by
  by_contra ne
  obtain ⟨a,ay,ua,rest⟩ := lo
  obtain ⟨b,xb,vb,more⟩ := hi
  have ab : a ≤ b := by
    intro w hw
    by_cases e : w = u
    · exact more w (ay hw) (e.trans_ne ne)
    · exact xb (rest w hw e)
  obtain ⟨z,xz,az,zy,zb⟩ := ip x a y b h.1.le ay xb ab
  exact h.2 (lt_of_le_not_ge xz (fun e => xu (e (az ua))))
    (lt_of_le_not_ge zy (fun e => vb (zb (e yv))))
theorem isolated_on {J : Set I} (uy : u ∈ y.val)
    (us : ∀ i ∈ u.support, i ∈ J)
    (only : ∀ v ∈ y.val, v ∉ x.val → (∀ i ∈ v.support, i ∈ J) → v = u)
    (ux : u ∉ x.val) : low x y u ∧ high x y u := by
  constructor
  · refine ⟨cut J y,cut_le J _,⟨uy,us⟩,?_⟩
    intro z hz ne
    by_contra no
    exact ne (only z hz.1 no hz.2)
  · refine ⟨extend J x,(adj J).mp (cut_le J _),?_,?_⟩
    · exact fun ue => ue.2 ⟨⟨y.2.1 uy,ux⟩,us⟩
    · intro z hz ne
      refine ⟨y.2.1 hz,?_⟩
      rintro ⟨⟨_,nx⟩,s⟩
      exact ne (only z hz nx s)
theorem simple_witness {i : I} (hx : simpleRoot i ∉ x.val)
    (hy : simpleRoot i ∈ y.val) :
    low x y (simpleRoot i) ∧ high x y (simpleRoot i) := by
  let p := away M
  refine ⟨⟨turn p i (botBiclosed M),(turn_up p i y).mp hy,?_,?_⟩,
          ⟨turn p i (topBiclosed M),(turn_down p i x).mp hx,?_,?_⟩⟩
  · exact (toggle_on M i _).mpr (by simp [botBiclosed])
  · exact fun v hv ne => (hv.2.2 ne).elim
  · exact fun h => ((toggle_on M i _).mp h) (simpleRoot_mem_positiveRoots M i)
  · intro v hv ne
    have root := y.2.1 hv
    exact (toggle_off _ root ne).mpr (p _ _ root ne)
theorem hidden (ip : IP M) (h : x ⋖ y) {i : I}
    (hx : simpleRoot i ∉ x.val) (hy : simpleRoot i ∈ y.val)
    (vy : v ∈ y.val) (vx : v ∉ x.val) (ne : v ≠ simpleRoot i) :
    ¬low x y v ∧ ¬high x y v := by
  obtain ⟨lo,hi⟩ := simple_witness hx hy
  exact ⟨fun l => ne (same_root ip h vx hy l hi),fun r => ne (same_root ip h hx vy lo r).symm⟩
end Contact223
end

-- Pass223
section
open Ind222.RankTwo RootWall222
namespace Contact223
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M} {u : RootSpace I}
theorem mem_turn (p : Away M) (i : I) (a : Biclosed M)
    (hu : u ∈ positiveRoots M) (ne : u ≠ simpleRoot i) :
    reflect M u i ∈ (turn p i a).val ↔ u ∈ a.val := by
  change _ ∈ toggle M i a.val ↔ _
  rw [toggle_off _ (p i u hu ne) (never_simple hu i),reflect_involutive]
theorem low_pass (p : Away M) {i : I} (xy : x ≤ y) (hy : simpleRoot i ∉ y.val)
    (l : low x y u) :
    low (turn p i x) (turn p i y) (reflect M u i) := by
  obtain ⟨a,ay,au,rest⟩ := l
  have ha : simpleRoot i ∉ a.val := fun e => hy (ay e)
  have ne : u ≠ simpleRoot i := fun e => ha (e ▸ au)
  refine ⟨turn p i a,turn_mono p (iff_of_false ha hy) ay,
    (mem_turn p i a (a.2.1 au) ne).mpr au,?_⟩
  intro z hz diff
  by_cases e : z = simpleRoot i
  · subst z
    exact (toggle_on M i _).mpr (fun t => hy (xy t))
  · apply (toggle_off _ hz.1 e).mpr
    apply rest _ (hz.2.2 e)
    intro eq
    exact diff (by rw [← eq,reflect_involutive])
theorem high_pass (p : Away M) {i : I} (xy : x ≤ y) (hx : simpleRoot i ∈ x.val)
    (uy : u ∈ y.val) (ux : u ∉ x.val) (l : high x y u) :
    high (turn p i x) (turn p i y) (reflect M u i) := by
  obtain ⟨b,xb,bu,rest⟩ := l
  have ne : u ≠ simpleRoot i := fun e => ux (e.symm ▸ hx)
  refine ⟨turn p i b,turn_mono p (iff_of_true hx (xb hx)) xb,
    fun t => bu ((mem_turn p i b (y.2.1 uy) ne).mp t),?_⟩
  intro z hz diff
  have e : z ≠ simpleRoot i := fun h => hz.2.1 h (xy hx)
  apply (toggle_off _ hz.1 e).mpr
  apply rest _ (hz.2.2 e)
  intro eq
  exact diff (by rw [← eq,reflect_involutive])
theorem high_back (p : Away M) {i : I} (xy : x ≤ y) (hy : simpleRoot i ∉ y.val)
    (uy : u ∈ y.val) (ux : u ∉ x.val)
    (r : high (turn p i x) (turn p i y) (reflect M u i)) : high x y u := by
  have hx : simpleRoot i ∉ x.val := fun e => hy (xy e)
  obtain ⟨a,b⟩ := shift_diff p i uy ux (fun e => hy (e ▸ uy))
  have g := high_pass p (i := i) (x := turn p i x) (y := turn p i y)
    (turn_mono p (iff_of_false hx hy) xy) ((toggle_on M i _).mpr hx) a b r
  rwa [turn_turn,turn_turn,reflect_involutive] at g
theorem low_back (p : Away M) {i : I} (xy : x ≤ y) (hx : simpleRoot i ∈ x.val)
    (l : low (turn p i x) (turn p i y) (reflect M u i)) : low x y u := by
  have g := low_pass p (i := i) (x := turn p i x) (y := turn p i y)
    (turn_mono p (iff_of_true hx (xy hx)) xy)
    (fun h => ((toggle_on M i _).mp h) (xy hx)) l
  rwa [turn_turn,turn_turn,reflect_involutive] at g
end Contact223
end

-- Path223
section
open Ind222.RankTwo RootWall222
namespace Contact223
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M} {u : RootSpace I}
def move (p : Away M) (x : Biclosed M) (w : List I) : Biclosed M :=
  w.foldl (fun b i => turn p i b) x
noncomputable def act (M : CoxeterMatrix I) (u : RootSpace I) (w : List I) : RootSpace I :=
  w.foldl (reflect M) u
def Off (p : Away M) : List I → Biclosed M → Prop
  | [], _ => True
  | i :: w, y => simpleRoot i ∉ y.val ∧ Off p w (turn p i y)
def On (p : Away M) : List I → Biclosed M → Prop
  | [], _ => True
  | i :: w, x => simpleRoot i ∈ x.val ∧ On p w (turn p i x)
theorem off_path (p : Away M) (h : x ⋖ y) (uy : u ∈ y.val) (ux : u ∉ x.val)
    {w : List I} (ok : Off p w y) :
    move p x w ⋖ move p y w ∧ act M u w ∈ (move p y w).val ∧
    act M u w ∉ (move p x w).val ∧
    (low x y u → low (move p x w) (move p y w) (act M u w)) ∧
    (high (move p x w) (move p y w) (act M u w) → high x y u) := by
  induction w generalizing x y u with
  | nil => exact ⟨h,uy,ux,id,id⟩
  | cons i w ih =>
    rw [Off] at ok
    have right := ok.1
    have left : simpleRoot i ∉ x.val := fun e => right (h.1.le e)
    have cov := turn_cover p i h (iff_of_false left right)
    obtain ⟨a,b⟩ := shift_diff p i uy ux (fun e => right (e ▸ uy))
    obtain ⟨c,d,e,f,g⟩ := ih cov a b ok.2
    exact ⟨c,d,e,fun lo => f (low_pass p h.1.le right lo),
      fun hi => high_back p h.1.le right uy ux (g hi)⟩
theorem on_path (p : Away M) (h : x ⋖ y) (uy : u ∈ y.val) (ux : u ∉ x.val)
    {w : List I} (ok : On p w x) :
    move p x w ⋖ move p y w ∧ act M u w ∈ (move p y w).val ∧
    act M u w ∉ (move p x w).val ∧
    (high x y u → high (move p x w) (move p y w) (act M u w)) ∧
    (low (move p x w) (move p y w) (act M u w) → low x y u) := by
  induction w generalizing x y u with
  | nil => exact ⟨h,uy,ux,id,id⟩
  | cons i w ih =>
    rw [On] at ok
    have left := ok.1
    have right : simpleRoot i ∈ y.val := h.1.le left
    have cov := turn_cover p i h (iff_of_true left right)
    obtain ⟨a,b⟩ := shift_diff p i uy ux (fun e => ux (e.symm ▸ left))
    obtain ⟨c,d,e,f,g⟩ := ih cov a b ok.2
    exact ⟨c,d,e,fun hi => f (high_pass p h.1.le left uy ux hi),
      fun lo => low_back p h.1.le left (g lo)⟩
theorem never_simple_on_path (p : Away M) (ip : IP M)
    (h : x ⋖ y) {i : I} (hx : simpleRoot i ∉ x.val) (hy : simpleRoot i ∈ y.val)
    (uy : u ∈ y.val) (ux : u ∉ x.val) (ne : u ≠ simpleRoot i)
    {w : List I} (ok : Off p w y ∨ On p w x) (j : I) :
    act M u w ≠ simpleRoot j := by
  intro eq
  obtain ⟨l,r⟩ := hidden ip h hx hy uy ux ne
  rcases ok with f | f
  · obtain ⟨_,a,b,_,g⟩ := off_path p h uy ux f
    rw [eq] at a b g
    exact r (g (simple_witness b a).2)
  · obtain ⟨_,a,b,_,g⟩ := on_path p h uy ux f
    rw [eq] at a b g
    exact l (g (simple_witness b a).1)
end Contact223
end

-- Switch223
section
open Ind222.RankTwo RootWall222
namespace Contact223
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M} {u v : RootSpace I}
def proper (u : RootSpace I) : Prop := ∃ i, u i = 0
def SingleFaces (M : CoxeterMatrix I) : Prop :=
  ∀ (J : Set I), J ≠ Set.univ →
    ∀ a b : Biclosed M, cut J a ⋖ cut J b →
      ∀ u ∈ (cut J b).val, u ∉ (cut J a).val →
        ∀ v ∈ (cut J b).val, v ∉ (cut J a).val → u = v
theorem proper_witness (ip : IP M) (small : SingleFaces M) (h : x ⋖ y)
    (uy : u ∈ y.val) (ux : u ∉ x.val) (pr : proper u) :
    low x y u ∧ high x y u := by
  obtain ⟨i,hi⟩ := pr
  let J : Set I := ↑u.support
  have sj : ∀ i ∈ u.support, i ∈ J := fun _ e => e
  have j : J ≠ Set.univ := by
    intro e
    have mem : i ∈ J := by rw [e]; exact Set.mem_univ _
    exact Finsupp.mem_support_iff.mp mem hi
  have cv := restrict_cover ip h (show sees x y J from ⟨u,uy,ux,sj⟩)
  refine isolated_on uy sj ?_ ux
  intro v vy vx sub
  exact small J j x y cv v ⟨vy,sub⟩ (fun e => vx e.1) u ⟨uy,sj⟩ (fun e => ux e.1)
theorem one_proper (ip : IP M) (small : SingleFaces M) (h : x ⋖ y)
    (uy : u ∈ y.val) (ux : u ∉ x.val) (pu : proper u)
    (vy : v ∈ y.val) (vx : v ∉ x.val) (pv : proper v) :
    u = v :=
  same_root ip h ux vy (proper_witness ip small h uy ux pu).1
    (proper_witness ip small h vy vx pv).2
theorem no_switch (p : Away M) (ip : IP M) (small : SingleFaces M) (h : x ⋖ y)
    (uy : u ∈ y.val) (ux : u ∉ x.val) (pu : proper u)
    {i : I} (side : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ y.val)
    (vy : v ∈ (turn p i y).val) (vx : v ∉ (turn p i x).val) (pv : proper v) :
    reflect M u i = v := by
  obtain ⟨l,r⟩ := proper_witness ip small h uy ux pu
  have no : u ≠ simpleRoot i := by
    intro e; subst u; exact ux (side.mpr uy)
  obtain ⟨a,b⟩ := shift_diff p i uy ux no
  have cv := turn_cover p i h side
  obtain ⟨c,d⟩ := proper_witness ip small cv vy vx pv
  by_cases k : simpleRoot i ∈ x.val
  · exact (same_root ip cv vx a c (high_pass p h.1.le k uy ux r)).symm
  · exact same_root ip cv b vy (low_pass p h.1.le (mt side.mpr k) l) d
end Contact223
end

-- Walk223
section
open Ind222.RankTwo RootWall222
namespace Contact223
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M} {u v : RootSpace I}
theorem mono_full (p : Away M) (ip : IP M) (small : SingleFaces M)
    (h : x ⋖ y) (uy : u ∈ y.val) (ux : u ∉ x.val) (lu : low x y u) (hu : high x y u)
    (vy : v ∈ y.val) (vx : v ∉ x.val) (ne : v ≠ u)
    {w : List I} (ok : Off p w y ∨ On p w x) (j : I) :
    act M v w j ≠ 0 := by
  intro eq
  have pr : proper (act M v w) := ⟨j,eq⟩
  apply ne
  rcases ok with f | f
  · obtain ⟨c,a,b,_,g⟩ := off_path p h vy vx f
    exact (same_root ip h ux vy lu (g (proper_witness ip small c a b pr).2)).symm
  · obtain ⟨c,a,b,_,g⟩ := on_path p h vy vx f
    exact same_root ip h vx uy (g (proper_witness ip small c a b pr).1) hu
theorem move_cons (p : Away M) (i : I) (w : List I) (x : Biclosed M) :
    move p x (i :: w) = move p (turn p i x) w := rfl
theorem act_cons (M : CoxeterMatrix I) (u : RootSpace I) (i : I) (w : List I) :
    act M u (i :: w) = act M (reflect M u i) w := rfl
def Safe (p : Away M) : List I → Biclosed M → Biclosed M → RootSpace I → Prop
  | [], _, _, _ => True
  | i :: w, x, y, u => proper u ∧ (simpleRoot i ∈ x.val ↔ simpleRoot i ∈ y.val) ∧
      Safe p w (turn p i x) (turn p i y) (reflect M u i)
theorem safe_walk (p : Away M) (ip : IP M) (small : SingleFaces M)
    (h : x ⋖ y) (uy : u ∈ y.val) (ux : u ∉ x.val) (pu : proper u)
    {w : List I} (ok : Safe p w x y u) :
    move p x w ⋖ move p y w ∧ act M u w ∈ (move p y w).val ∧
    act M u w ∉ (move p x w).val ∧
    ∀ z ∈ (move p y w).val, z ∉ (move p x w).val → proper z → act M u w = z := by
  induction w generalizing x y u with
  | nil => exact ⟨h,uy,ux,fun _ hy hx hp => one_proper ip small h uy ux pu hy hx hp⟩
  | cons i w ih =>
    rw [Safe] at ok
    have side := ok.2.1
    have ne : u ≠ simpleRoot i := by
      intro e
      subst u
      exact ux (side.mpr uy)
    obtain ⟨a,b⟩ := shift_diff p i uy ux ne
    have c := turn_cover p i h side
    rw [move_cons, move_cons, act_cons]
    cases w with
    | nil => exact ⟨c,a,b,fun _ vy vx vp => no_switch p ip small h uy ux pu side vy vx vp⟩
    | cons j w =>
      have t := ok.2.2
      have pr : proper (reflect M u i) := by rw [Safe] at t; exact t.1
      exact ih (x := turn p i x) (y := turn p i y) (u := reflect M u i) c a b pr t
end Contact223
end

-- Omit223
section
open Ind222.RankTwo RootWall222
namespace Contact223
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M} {u : RootSpace I}
  {i j : I}
def common (x y : Biclosed M) (i : I) : Prop :=
  ∀ v ∈ y.val, v ∉ x.val → v i ≠ 0
theorem untouched (M : CoxeterMatrix I) (u : RootSpace I) (e : i ≠ j) :
    reflect M u j i = u i := by
  classical
  simp [reflect,Finsupp.sub_apply,simpleRoot_eq_single,e]
theorem same_side (c : common x y i) (h : x ≤ y) (e : i ≠ j) :
    simpleRoot j ∈ x.val ↔ simpleRoot j ∈ y.val := by
  refine ⟨fun a => h a,fun a => ?_⟩
  by_contra b
  exact c _ a b (by classical simp [simpleRoot_eq_single,e])
theorem common_step (p : Away M) (c : common x y i) (h : x ≤ y) (e : i ≠ j) :
    common (turn p j x) (turn p j y) i := by
  intro v hy hx
  have side := same_side c h e
  have ne : v ≠ simpleRoot j := by
    intro eq
    subst v
    exact hx ((toggle_on M j _).mpr (mt side.mp ((toggle_on M j _).mp hy)))
  obtain ⟨a,b⟩ := shift_diff p j hy hx ne
  rw [turn_turn] at a b
  have l := c _ a b
  rwa [untouched _ _ e] at l
theorem common_walk (p : Away M) (h : x ⋖ y) (c : common x y i)
    {w : List I} (ex : i ∉ w) :
    move p x w ⋖ move p y w ∧ common (move p x w) (move p y w) i := by
  induction w generalizing x y with
  | nil => exact ⟨h,c⟩
  | cons j w ih =>
    rw [List.mem_cons,not_or] at ex
    rw [move_cons,move_cons]
    exact ih (turn_cover p j h (same_side c h.1.le ex.1)) (common_step p c h.1.le ex.1) ex.2
theorem safe_when_omitted (p : Away M) (h : x ⋖ y) (c : common x y i)
    {w : List I} (ex : i ∉ w) (z : u j = 0) (miss : j ∉ w.dropLast) :
    Safe p w x y u := by
  induction w generalizing u x y with
  | nil => trivial
  | cons k w ih =>
    rw [List.mem_cons,not_or] at ex
    have side := same_side c h.1.le ex.1
    rw [Safe]
    refine ⟨⟨j,z⟩,side,?_⟩
    cases w with
    | nil => trivial
    | cons l w =>
      rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil l w),List.mem_cons,not_or] at miss
      exact ih (turn_cover p k h side) (common_step p c h.1.le ex.1)
        ex.2 ((untouched M u miss.1).trans z) miss.2
end Contact223
end

-- Height223
section
open Ind222.RankTwo RootWall222 TitsExchange159 SupportRestriction159
open scoped Classical
namespace Contact223
noncomputable section
variable {I : Type} [Fintype I] {M : CoxeterMatrix I} {v : RootSpace I}
def ht (v : RootSpace I) : ℝ := ∑ i, v i
theorem norm_one (hv : v ∈ positiveRoots M) :
    ∑ i, v i * bilin M i v = 1 := by
  obtain ⟨i,w,rfl⟩ := hv.2
  change bilinForm M _ _ = _
  rw [coe_word,coe_simple]
  exact bilinForm_root M.toCoxeterSystem _ _
theorem ht_reflect (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    ht (reflect M v i) = ht v - 2 * bilin M i v := by
  unfold ht
  rw [coe_reflect,sRefl_apply]
  simp [Pi.single_apply,Finset.sum_sub_distrib]
theorem ht_pos (hv : v ∈ positiveRoots M) : 0 < ht v := by
  obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr (ne_zero_of_mem_positiveRoots hv)
  exact Finset.sum_pos' (fun i _ => hv.1 i)
    ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hv.1 j) (Ne.symm (Finsupp.mem_support_iff.mp hj))⟩
theorem ht_simple (i : I) : ht (simpleRoot i) = 1 := by
  simp [ht,simpleRoot_eq_single,Finsupp.single_apply]
omit [Fintype I] in
theorem entry_gap (D : CoxeterMatrix I) {i j : I} (ne : i ≠ j) :
    cEntry D i j = 0 ∨ cEntry D i j ≤ -(1/2:ℝ) := by
  unfold cEntry
  rw [if_neg ne]
  split
  · right; norm_num
  next h0 =>
    by_cases h : D i j = 2
    · left; simp [h,Real.cos_pi_div_two]
    have h3 : 3 ≤ D i j := by
      have h1 := D.off_diagonal i j ne
      omega
    have le : Real.pi / (D i j : ℝ) ≤ Real.pi / 3 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast h3)
    have cc := Real.cos_le_cos_of_nonneg_of_le_pi
      (div_nonneg Real.pi_pos.le (Nat.cast_nonneg (D i j))) (by linarith [Real.pi_pos]) le
    rw [Real.cos_pi_div_three] at cc
    exact .inr (neg_le_neg cc)
omit [Fintype I] in
theorem nonpos_off (D : CoxeterMatrix I) {i j : I} (ne : i ≠ j) : cEntry D i j ≤ 0 := by
  rcases entry_gap D ne with h|h <;> linarith
theorem pairing_le (M : CoxeterMatrix I) (hv : ∀ i, 0 ≤ v i) (i : I) :
    bilin M i v ≤ v i := by
  have g : ∀ j ∈ Finset.univ, cEntry M i j * v j ≤ if j = i then v i else 0 := by
    intro j _
    by_cases h : j = i
    · simp [h,cEntry_self]
    · rw [if_neg h]
      exact mul_nonpos_of_nonpos_of_nonneg (nonpos_off M (Ne.symm h)) (hv _)
  simpa only [bilin,Finset.sum_ite_eq',Finset.mem_univ,if_true] using Finset.sum_le_sum g
theorem ht_lower (hv : v ∈ positiveRoots M) : 1 ≤ ht v := by
  have g : 1 ≤ ht v * ht v := by
    calc 1 = ∑ i, v i * bilin M i v := (norm_one hv).symm
      _ ≤ ∑ i, v i * ht v := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hv.1 i)
        exact (pairing_le M hv.1 i).trans (Finset.single_le_sum (fun j _ => hv.1 j) hi)
      _ = ht v * ht v := by rw [← Finset.sum_mul]; rfl
  nlinarith [ht_pos hv]
theorem large_pair (hv : v ∈ positiveRoots M) :
    ∃ i, 1 ≤ ht v * bilin M i v := by
  by_contra! h
  have pos := ht_pos hv
  obtain ⟨k,hk⟩ := Finsupp.support_nonempty_iff.mpr (ne_zero_of_mem_positiveRoots hv)
  have kp := lt_of_le_of_ne (hv.1 k) (Ne.symm (Finsupp.mem_support_iff.mp hk))
  have g : ∑ i, (ht v * bilin M i v) * v i < ht v := by
    apply Finset.sum_lt_sum
    · intro i _
      exact mul_le_of_le_one_left (hv.1 _) (h _).le
    · exact ⟨k,Finset.mem_univ _,mul_lt_of_lt_one_left kp (h _)⟩
  have eq : ∑ i, (ht v * bilin M i v) * v i = ht v := by
    conv_lhs => arg 2; ext i; rw [mul_assoc,mul_comm (bilin M i v)]
    rw [← Finset.mul_sum,norm_one hv,mul_one]
  exact g.ne eq
end
end Contact223
end

-- Ball223
section
open Ind222.RankTwo RootWall222 TitsExchange159 SupportRestriction159
open scoped Classical
namespace Contact223
noncomputable section
variable {I : Type} [Fintype I] {M : CoxeterMatrix I} {v : RootSpace I}
theorem ht_drop (hv : v ∈ positiveRoots M) {i : I} (ne : v ≠ simpleRoot i)
    (b : 1 ≤ ht v * bilin M i v) :
    ht (reflect M v i)^2 + 3 ≤ ht v ^ 2 := by
  have g := ht_lower (away M _ v hv ne)
  have e := ht_reflect M v i
  have pos : 0 < bilin M i v := pos_of_mul_pos_right (by linarith : 0 < ht v * bilin M i v)
    (ht_pos hv).le
  by_cases sm : 2 * bilin M i v ≤ 1
  · rw [e]
    nlinarith [mul_self_le_mul_self (show 0 ≤ 2 * bilin M i v by positivity) sm]
  · have d : ht (reflect M v i) + 1 ≤ ht v := by linarith
    have := mul_self_le_mul_self (by linarith : 0 ≤ ht (reflect M v i) + 1) d
    nlinarith
theorem ht_descent (hv : v ∈ positiveRoots M) :
    ∃ (i : I) (w : List I), act M v w = simpleRoot i ∧
      3 * (w.length : ℝ) + 1 ≤ ht v ^ 2 := by
  suffices ∀ n : ℕ, ∀ u ∈ positiveRoots M, ht u ^ 2 ≤ n →
      ∃ (i : I) (w : List I), act M u w = simpleRoot i ∧
        3 * (w.length : ℝ) + 1 ≤ ht u ^ 2 by
    obtain ⟨n,hn⟩ := exists_nat_ge (ht v ^ 2)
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
    obtain ⟨i,b⟩ := large_pair hu
    by_cases ne : u = simpleRoot i
    · refine ⟨i,[],ne,?_⟩
      simp [ne,ht_simple]
    have g := ht_drop hu ne b
    push_cast at le
    obtain ⟨j,w,e,f⟩ := ih _ (away M i _ hu ne) (by linarith)
    refine ⟨j,i :: w,by rw [act_cons,e],?_⟩
    rw [List.length_cons]
    push_cast
    linarith
theorem ht_bounded_finite (M : CoxeterMatrix I) (H : ℝ) :
    {v ∈ positiveRoots M | ht v ≤ H}.Finite := by
  obtain ⟨n,hn⟩ := exists_nat_ge (H ^ 2)
  have ball (k : ℕ) : {v | ∃ (j : I) (w : List I), w.length ≤ k ∧ act M v w = simpleRoot j}.Finite := by
    induction k with
    | zero =>
      apply (Set.finite_range (simpleRoot : I → RootSpace I)).subset
      rintro u ⟨i,w,b,e⟩
      rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero b)] at e
      exact ⟨i,e.symm⟩
    | succ k ih =>
      apply ((Set.finite_range (simpleRoot : I → RootSpace I)).union
        (Set.finite_iUnion (fun i : I => ih.image (fun z => reflect M z i)))).subset
      rintro u ⟨i,(_|⟨j,w⟩),b,e⟩
      · exact .inl ⟨i,e.symm⟩
      · rw [List.length_cons] at b
        rw [act_cons] at e
        exact .inr (Set.mem_iUnion.mpr ⟨j,reflect M u j,⟨i,w,Nat.le_of_succ_le_succ b,e⟩,
          reflect_involutive M u j⟩)
  apply (ball n).subset
  rintro u ⟨hu,le⟩
  obtain ⟨i,w,e,h⟩ := ht_descent hu
  have g := mul_self_le_mul_self (ht_pos hu).le le
  have a : (w.length:ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) w.length]
  exact ⟨i,w,by exact_mod_cast a,e⟩
end
end Contact223
end

-- SomeSimple224
section
open Ind222.RankTwo RootWall222 Projection222 Contact223
open TitsExchange159 SupportRestriction159
open scoped Classical
namespace Atom224
variable {I : Type} {M : CoxeterMatrix I} {x : Biclosed M}
theorem finite_rank_simple [Fintype I] (h : x.val.Nonempty) :
    ∃ i : I, simpleRoot i ∈ x.val := by
  obtain ⟨v,hv⟩ := h
  let R := {w ∈ x.val | ht w ≤ ht v}
  have fin : R.Finite :=
    (ht_bounded_finite M (ht v)).subset (fun _ hz => ⟨x.2.1 hz.1,hz.2⟩)
  have non : fin.toFinset.Nonempty := ⟨v,fin.mem_toFinset.mpr ⟨hv,le_rfl⟩⟩
  obtain ⟨w,hw,mn⟩ := Finset.exists_min_image fin.toFinset ht non
  have hw' := fin.mem_toFinset.mp hw
  have pos := x.2.1 hw'.1
  obtain ⟨i,b⟩ := large_pair pos
  have p := pos_of_mul_pos_right (show 0 < ht w * bilin M i w by linarith) (ht_pos pos).le
  refine ⟨i,?_⟩
  by_contra no
  have ne : w ≠ simpleRoot i := fun e => no (e ▸ hw'.1)
  have r := away M i w pos ne
  have lt : ht (reflect M w i) < ht w := by rw [ht_reflect]; linarith
  have out : reflect M w i ∉ x.val := fun a =>
    lt.not_ge (mn _ (fin.mem_toFinset.mpr ⟨a,lt.le.trans hw'.2⟩))
  have E : w.sum (fun j z => z * cartan M j i) = 2 * bilin M i w := by
    rw [Finsupp.sum_fintype w (fun j z => z * cartan M j i) (fun _ => zero_mul _),
      bilin,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [entry]
    ring
  have eq : (1:ℝ) • reflect M w i + (2 * bilin M i w) • simpleRoot i = w := by
    rw [one_smul,reflect,E,sub_add_cancel]
  exact (x.2.2.2 _ _ ⟨r,out⟩ ⟨simpleRoot_mem_positiveRoots M i,no⟩ _ _
    zero_le_one (by positivity) (eq.symm ▸ pos)).2 (eq.symm ▸ hw'.1)
theorem has_simple (h : x.val.Nonempty) : ∃ i : I, simpleRoot i ∈ x.val := by
  classical
  obtain ⟨v,hv⟩ := h
  let J := v.support
  let N : CoxeterMatrix (↥J) :=
    { M := Matrix.of fun x y => M x.val y.val
      isSymm := Matrix.IsSymm.ext fun x y => M.symmetric y.val x.val
      diagonal := fun x => M.diagonal x.val
      off_diagonal := fun x y hxy =>
        M.off_diagonal x.val y.val (Subtype.coe_ne_coe.mpr hxy) }
  have hn : ∀ i j : ↥J, N i j = M i.val j.val := fun _ _ => rfl
  have face := root_face hn (Parabolic222.parabolic_support_h2 I M J)
  obtain ⟨u,hu,eq⟩ := (face v (x.2.1 hv)).mp fun _ no =>
    Finsupp.notMem_support_iff.mp no
  obtain ⟨r,_,_,_,_,_,mem,_⟩ := face_maps hn face
  have nz : (r x).val.Nonempty :=
    ⟨u,(mem _ _).mpr ⟨hu,eq.symm ▸ hv⟩⟩
  obtain ⟨j,hj⟩ := finite_rank_simple nz
  have f := ((mem _ _).mp hj).2
  rw [Components222.mapDomain_simpleRoot] at f
  exact ⟨j.val,f⟩
end Atom224
end

-- SharedWall224
section
open Ind222.RankTwo RootWall222 Contact223
namespace Atom224
variable {I : Type} {M : CoxeterMatrix I} {x u v : Biclosed M} {s : RootSpace I}
  {i : I} {J : Set I}
def inside (J : Set I) (s : RootSpace I) : Prop := ∀ j ∈ s.support, j ∈ J
lemma simple_inside : inside J (simpleRoot i) ↔ i ∈ J := by
  classical
  simp [inside,simpleRoot_eq_single]
lemma refl_inside (j : I) (hj : j ∈ J) (h : inside J s) :
    inside J (reflect M s j) := by
  intro k hk
  by_cases e : k = j
  · exact e.symm ▸ hj
  exact h k (Finsupp.mem_support_iff.mpr ((untouched M s e).symm.trans_ne
    (Finsupp.mem_support_iff.mp hk)))
lemma inside_simple (h : s ∈ x.val) (hs : inside J s) :
    ∃ i ∈ J, simpleRoot i ∈ x.val := by
  have n : (cut J x).val.Nonempty := ⟨s,h,hs⟩
  obtain ⟨i,hi⟩ := has_simple n
  exact ⟨i,simple_inside.mp hi.2,hi.1⟩
lemma inside_full (all : ∀ i ∈ J, simpleRoot i ∈ x.val)
    (hs : inside J s) (h : s ∈ positiveRoots M) : s ∈ x.val := by
  by_contra no
  obtain ⟨k,hk,hf⟩ := inside_simple (x := opp x) (s := s) ⟨h,no⟩ hs
  exact hf.2 (all k hk)
structure Shared (x u v : Biclosed M) (J : Set I) : Prop where
  xu : x ≤ u
  xv : x ≤ v
  eq : ∀ w, inside J w → (w ∈ u.val ↔ w ∈ v.val)
  gap : ∃ w ∈ u.val, w ∉ x.val ∧ inside J w
theorem pair_shared (xu : x ≤ u) (xv : x ≤ v) (hx : simpleRoot i ∉ x.val)
    (hu : simpleRoot i ∈ u.val) (hv : simpleRoot i ∈ v.val)
    {j : I} (hj : simpleRoot j ∈ x.val) :
    Shared x u v {i,j} := by
  have all (w : Biclosed M) (xw : x ≤ w) (iw : simpleRoot i ∈ w.val) :
      ∀ k ∈ ({i,j} : Set I), simpleRoot k ∈ w.val := by
    rintro k (rfl|h)
    · exact iw
    · rw [Set.mem_singleton_iff.mp h]
      exact xw hj
  refine ⟨xu,xv,fun w t => ?_,simpleRoot i,hu,hx,simple_inside.mpr (by simp)⟩
  exact ⟨fun h => inside_full (all v xv hv) t (u.2.1 h),
    fun h => inside_full (all u xu hu) t (v.2.1 h)⟩
theorem Shared.move (h : Shared x u v J) (p : Away M) (hi : i ∈ J)
    (hx : simpleRoot i ∈ x.val) :
    Shared (turn p i x) (turn p i u) (turn p i v) J := by
  have hu := h.xu hx
  have hv := h.xv hx
  refine ⟨turn_mono p (iff_of_true hx hu) h.xu,turn_mono p (iff_of_true hx hv) h.xv,?_,?_⟩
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
  · obtain ⟨w,wu,wx,t⟩ := h.gap
    have ne : w ≠ simpleRoot i := fun e => wx (e.symm ▸ hx)
    obtain ⟨a,b⟩ := shift_diff p i wu wx ne
    exact ⟨_,a,b,refl_inside i hi t⟩
end Atom224
end

-- Move224
section
open Ind222.RankTwo Projection222 RootWall222 Contact223
namespace Atom224
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
theorem interval (p : Away M) (i : I)
    (side : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ u.val)
    {t : Biclosed M} (xt : turn p i x ≤ t) (tu : t ≤ turn p i u) :
    x ≤ turn p i t ∧ turn p i t ≤ u := by
  have eq : simpleRoot i ∈ (turn p i x).val ↔ simpleRoot i ∈ (turn p i u).val :=
    (toggle_on M i _).trans ((not_congr side).trans (toggle_on M i _).symm)
  have ex : simpleRoot i ∈ (turn p i x).val ↔ simpleRoot i ∈ t.val :=
    ⟨fun h => xt h,fun h => eq.mpr (tu h)⟩
  have a : turn p i (turn p i x) ≤ turn p i t :=
    turn_mono p ex (show (turn p i x).val ⊆ t.val from xt)
  have b : turn p i t ≤ turn p i (turn p i u) :=
    turn_mono p (ex.symm.trans eq) (show t.val ⊆ (turn p i u).val from tu)
  rw [turn_turn] at a b
  exact ⟨a,b⟩
theorem Tight.move (h : Tight x y u v) (e : Grow M) (p : Away M) (i : I) :
    Tight (turn p i x) (turn p i y) (turn p i u) (turn p i v) := by
  obtain ⟨a,b,c,d⟩ := h.bits e i
  have eq {s t : Biclosed M} (ts : s ≤ turn p i t) (st : turn p i t ≤ s) :
      turn p i s = t := by rw [le_antisymm ts st,turn_turn]
  refine ⟨turn_mono p a (show x.val ⊆ u.val from h.xu),
    turn_mono p b (show y.val ⊆ u.val from h.yu),
    turn_mono p c (show x.val ⊆ v.val from h.xv),
    turn_mono p d (show y.val ⊆ v.val from h.yv),?_,?_,?_,?_⟩
  · intro t xt tu tv
    obtain ⟨xt',tu'⟩ := interval p i a xt tu
    exact (eq xt' (h.mx _ xt' tu' (interval p i c xt tv).2)).ge
  · intro t yt tu tv
    obtain ⟨yt',tu'⟩ := interval p i b yt tu
    exact (eq yt' (h.my _ yt' tu' (interval p i d yt tv).2)).ge
  · intro t tu xt yt
    obtain ⟨xt',tu'⟩ := interval p i a xt tu
    exact (eq (h.mu _ tu' xt' (interval p i b yt tu).1) tu').le
  · intro t tv xt yt
    obtain ⟨xt',tv'⟩ := interval p i c xt tv
    exact (eq (h.mv _ tv' xt' (interval p i d yt tv).1) tv').le
end Atom224
end

-- AtomJoins224
section
open Ind222.RankTwo Projection222 RootWall222 Contact223
namespace Atom224
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
theorem Tight.collapse (h : Tight x y u v) (e : Grow M) : x = u := by
  let p := away M
  by_contra no
  obtain ⟨j,w,sep⟩ := reach p (show x.val ⊂ u.val from (lt_of_le_of_ne h.xu no : x < u))
  induction w generalizing x y u v with
  | nil => exact sep (h.bits e j).1
  | cons i w ih =>
    have ne : turn p i x ≠ turn p i u :=
      fun g => no ((show Function.Involutive (turn p i) from turn_turn p i).injective g)
    exact ih (h.move e p i) ne sep
theorem interpolate (e : Grow M) : IP M := by
  intro x y u v xu yu xv yv
  obtain ⟨a,b,c,d,xa,yb,cu,dv,t⟩ := tighten xu yu xv yv
  have eq := t.collapse e
  exact ⟨a,xa,(yb.trans t.yu).trans eq.ge,t.xu.trans cu,t.xv.trans dv⟩
def AtomJoins (M : CoxeterMatrix I) : Prop :=
  ∀ (i : I) (x : Biclosed M), ∃ y : Biclosed M, x ≤ y ∧ simpleRoot i ∈ y.val ∧
    ∀ z : Biclosed M, x ≤ z → simpleRoot i ∈ z.val → y ≤ z
theorem grow_of_atoms (j : AtomJoins M) : Grow M := by
  intro i x u v xu xv hx hu hv
  obtain ⟨y,xy,hy,least⟩ := j i x
  exact ⟨y,lt_of_le_not_ge xy (fun h => hx (h hy)),least u xu hu,least v xv hv⟩
theorem atoms_of_ip (e : IP M) : AtomJoins M := by
  have up (c : Set (Biclosed M)) (h : IsChain (· ≤ ·) c) : ∃ z, IsLUB c z := by
    obtain ⟨z,g,_⟩ := chain_up c h
    exact ⟨z,g⟩
  have down (c : Set (Biclosed M)) (h : IsChain (· ≥ ·) c) : ∃ z, IsGLB c z := by
    obtain ⟨z,g,_⟩ := chain_down c h
    exact ⟨z,g⟩
  obtain ⟨L,ord⟩ := complete_of_interpolation up down e
  intro i x
  let a := turn (away M) i (botBiclosed M)
  have mem (z : Biclosed M) : L.le a z ↔ simpleRoot i ∈ z.val :=
    (ord a z).trans (turn_up (away M) i z).symm
  refine ⟨L.sup x a,(ord _ _).mp (L.le_sup_left _ _),
    (mem _).mp (L.le_sup_right _ _),?_⟩
  intro z xz hz
  exact (ord _ _).mp (L.sup_le _ _ _ ((ord _ _).mpr xz) ((mem z).mpr hz))
theorem grow_iff (M : CoxeterMatrix I) : Grow M ↔ IP M :=
  ⟨interpolate,fun h => grow_of_atoms (atoms_of_ip h)⟩
theorem atoms_iff (M : CoxeterMatrix I) : AtomJoins M ↔ IP M :=
  ⟨fun h => interpolate (grow_of_atoms h),atoms_of_ip⟩
end Atom224
end

-- Strip224
section
open Ind222.RankTwo RootWall222 Contact223
namespace Atom224
variable {I : Type} {M : CoxeterMatrix I} {x u v : Biclosed M} {i : I} {J : Set I}
def Progress (x u v : Biclosed M) : Prop :=
  ∃ z, x < z ∧ z ≤ u ∧ z ≤ v
theorem progress_back (p : Away M) (hu : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ u.val)
    (hv : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ v.val)
    (g : Progress (turn p i x) (turn p i u) (turn p i v)) :
    Progress x u v := by
  obtain ⟨z,xz,zu,zv⟩ := g
  obtain ⟨xz',zu'⟩ := interval p i hu xz.le zu
  refine ⟨turn p i z,lt_of_le_of_ne xz' ?_,zu',(interval p i hv xz.le zv).2⟩
  intro eq
  have t := congrArg (turn p i) eq
  rw [turn_turn] at t
  exact xz.ne t
theorem turn_size (p : Away M) (fin : x.val.Finite) (hi : simpleRoot i ∈ x.val) :
    (turn p i x).val.Finite ∧ (turn p i x).val.ncard < x.val.ncard := by
  let R := x.val \ {simpleRoot i}
  have sub : (turn p i x).val ⊆ (fun w => reflect M w i) '' R := by
    intro w hw
    have ne : w ≠ simpleRoot i := by
      intro e
      subst w
      exact ((toggle_on M _ _).mp hw) hi
    exact ⟨reflect M w i,⟨hw.2.2 ne,never_simple hw.1 i⟩,reflect_involutive M w i⟩
  have sm : R ⊂ x.val :=
    ⟨Set.sdiff_subset,fun t => (t hi).2 (Set.mem_singleton _)⟩
  have f := fin.subset sm.1
  have b := f.image (fun w => reflect M w i)
  exact ⟨b.subset sub,lt_of_le_of_lt ((Set.ncard_le_ncard sub b).trans
    (Set.ncard_image_le (s := R) (f := fun w => reflect M w i) f)) (Set.ncard_lt_ncard sm fin)⟩
theorem Shared.new_simple (h : Shared x u v J)
    (empty : ¬∃ j ∈ J, simpleRoot j ∈ x.val) :
    ∃ i : I, simpleRoot i ∉ x.val ∧ simpleRoot i ∈ u.val ∧ simpleRoot i ∈ v.val := by
  obtain ⟨w,wu,_,hw⟩ := h.gap
  obtain ⟨j,hj,ju⟩ := inside_simple wu hw
  exact ⟨j,fun a => empty ⟨j,hj,a⟩,ju,(h.eq _ (simple_inside.mpr hj)).mp ju⟩
end Atom224
end

-- FiniteStep224
section
open Ind222.RankTwo RootWall222 Contact223
namespace Atom224
variable {I : Type} {M : CoxeterMatrix I} {x u v : Biclosed M} {i : I} {J : Set I}
theorem empty_progress (none : ¬x.val.Nonempty) (hu : simpleRoot i ∈ u.val)
    (hv : simpleRoot i ∈ v.val) : Progress x u v := by
  let a := turn (away M) i (botBiclosed M)
  have ha : simpleRoot i ∈ a.val := (toggle_on M _ _).mpr (by simp [botBiclosed])
  have le : x ≤ a := fun w h => (none ⟨w,h⟩).elim
  exact ⟨a,lt_of_le_not_ge le (fun ax => none ⟨_,ax ha⟩),
    (turn_up (away M) i u).mp hu,(turn_up (away M) i v).mp hv⟩
theorem Shared.progress (h : Shared x u v J) (fin : x.val.Finite) :
    Progress x u v := by
  let p := away M
  suffices ∀ n : ℕ, ∀ {x u v : Biclosed M} {J : Set I}, x.val.ncard ≤ n →
      x.val.Finite → Shared x u v J → Progress x u v from this _ le_rfl fin h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x u v J b f sh
    have reduce (K : Set I) (a : Shared x u v K)
        (k : I) (hk : k ∈ K) (kx : simpleRoot k ∈ x.val) : Progress x u v := by
      obtain ⟨fy,lt⟩ := turn_size p f kx
      exact progress_back p (iff_of_true kx (a.xu kx)) (iff_of_true kx (a.xv kx))
        (ih _ (lt.trans_le b) le_rfl fy (a.move p hk kx))
    by_cases ex : ∃ j ∈ J, simpleRoot j ∈ x.val
    · obtain ⟨j,hj,hx⟩ := ex
      exact reduce J sh j hj hx
    obtain ⟨a,ax,au,av⟩ := sh.new_simple ex
    by_cases non : x.val.Nonempty
    · obtain ⟨j,hj⟩ := has_simple non
      exact reduce {a,j} (pair_shared sh.xu sh.xv ax au av hj) j (by simp) hj
    exact empty_progress non au av
theorem finite_grow (fin : x.val.Finite) (xu : x ≤ u) (xv : x ≤ v)
    (hx : simpleRoot i ∉ x.val) (hu : simpleRoot i ∈ u.val)
    (hv : simpleRoot i ∈ v.val) : ∃ z, x < z ∧ z ≤ u ∧ z ≤ v := by
  by_cases non : x.val.Nonempty
  · obtain ⟨j,hj⟩ := has_simple non
    exact (pair_shared xu xv hx hu hv hj).progress fin
  exact empty_progress non hu hv
end Atom224
end

-- Peak224
section
open Ind222.RankTwo RootWall222 Contact223
namespace Atom224
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M} {i : I}
structure Peak (x u v : Biclosed M) : Prop where
  xu : x ≤ u
  xv : x ≤ v
  maximal : ∀ t, x ≤ t → t ≤ u → t ≤ v → t ≤ x
lemma Peak.bit (a : Peak x u v) (fin : x.val.Finite)
    (hu : simpleRoot i ∈ u.val) (hv : simpleRoot i ∈ v.val) :
    simpleRoot i ∈ x.val := by
  by_contra no
  obtain ⟨z,xz,zu,zv⟩ := finite_grow fin a.xu a.xv no hu hv
  exact xz.not_ge (a.maximal z xz.le zu zv)
lemma Peak.move (a : Peak x u v) (p : Away M) (hx : simpleRoot i ∈ x.val) :
    Peak (turn p i x) (turn p i u) (turn p i v) := by
  have b := iff_of_true hx (a.xu hx)
  have c := iff_of_true hx (a.xv hx)
  refine ⟨turn_mono p b a.xu,turn_mono p c a.xv,?_⟩
  intro t xt tu tv
  obtain ⟨xt',tu'⟩ := interval p i b xt tu
  have eq := le_antisymm xt' (a.maximal _ xt' tu' (interval p i c xt tv).2)
  rw [eq,turn_turn]
lemma unturn_finite (p : Away M) (i : I) (y : Biclosed M)
    (fin : (turn p i y).val.Finite) : y.val.Finite := by
  have sub : y.val ⊆ insert (simpleRoot i)
      ((fun w => reflect M w i) '' (turn p i y).val) := by
    intro w hw
    by_cases ne : w = simpleRoot i
    · exact .inl ne
    · exact .inr ⟨_,(mem_turn p i y (y.2.1 hw) ne).mpr hw,reflect_involutive M w i⟩
  exact ((fin.image _).insert _).subset sub
theorem Peak.all_finite (a : Peak x u v) (fin : x.val.Finite)
    (yu : y ≤ u) (yv : y ≤ v) : y.val.Finite := by
  suffices ∀ n : ℕ, ∀ {x y u v : Biclosed M}, x.val.ncard ≤ n → Peak x u v →
      x.val.Finite → y ≤ u → y ≤ v → y.val.Finite from this _ le_rfl a fin yu yv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y u v b h f yu yv
    by_cases non : x.val.Nonempty
    · obtain ⟨i,hx⟩ := has_simple non
      let p := away M
      obtain ⟨fx,lt⟩ := turn_size p f hx
      have g := h.move p hx
      by_cases hy : simpleRoot i ∈ y.val
      · exact unturn_finite p i y (ih _ (lt.trans_le b) le_rfl g fx
          (turn_mono p (iff_of_true hy (yu hy)) yu)
          (turn_mono p (iff_of_true hy (yv hy)) yv))
      · exact ih _ (lt.trans_le b) le_rfl g fx
          (turn_cross p hy (h.xu hx) yu) (turn_cross p hy (h.xv hx) yv)
    · apply f.subset
      intro w hw
      obtain ⟨i,hy⟩ := has_simple (x := y) ⟨w,hw⟩
      exact (non ⟨_,h.bit f (yu hy) (yv hy)⟩).elim
end Atom224
end

-- FiniteMeet224
section
open Ind222.RankTwo RootWall222 Contact223
namespace Atom224
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M} {i : I}
theorem Peak.unique (a : Peak x u v) (f : x.val.Finite) (b : Peak y u v) :
    x = y := by
  suffices ∀ n : ℕ, ∀ {x y u v : Biclosed M}, x.val.ncard ≤ n → Peak x u v →
      x.val.Finite → Peak y u v → x = y from this _ le_rfl a f b
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y u v c a f b
    have fy := a.all_finite f b.xu b.xv
    by_cases non : x.val.Nonempty
    · obtain ⟨j,hx⟩ := has_simple non
      have hy := b.bit fy (a.xu hx) (a.xv hx)
      let p := away M
      obtain ⟨fx,lt⟩ := turn_size p f hx
      have z := ih _ (lt.trans_le c) le_rfl (a.move p hx) fx (b.move p hy)
      exact (show Function.Involutive (turn p j) from turn_turn p j).injective z
    · have le : x ≤ y := fun _ h => (non ⟨_,h⟩).elim
      exact le_antisymm le (a.maximal y le b.xu b.xv)
theorem Peak.greatest (a : Peak x u v) (fin : x.val.Finite)
    (yu : y ≤ u) (yv : y ≤ v) : y ≤ x := by
  obtain ⟨w,yw,wu,wv,mx⟩ := maximize yu yv
  exact yw.trans (a.unique fin ⟨wu,wv,mx⟩).ge
theorem finite_meet (f : u.val.Finite) (v : Biclosed M) :
    ∃ z, z ≤ u ∧ z ≤ v ∧ ∀ t, t ≤ u → t ≤ v → t ≤ z := by
  let bot := botBiclosed M
  have bu : bot ≤ u := fun _ a => (Set.notMem_empty _ a).elim
  have bv : bot ≤ v := fun _ a => (Set.notMem_empty _ a).elim
  obtain ⟨z,_,zu,zv,hz⟩ := maximize bu bv
  exact ⟨z,zu,zv,fun _ => Peak.greatest ⟨zu,zv,hz⟩ (f.subset zu)⟩
theorem delete_simple (fin : x.val.Finite) (hi : simpleRoot i ∈ x.val) :
    ∃ z : Biclosed M, z ≤ x ∧ simpleRoot i ∉ z.val ∧
      ∀ t : Biclosed M, t ≤ x → simpleRoot i ∉ t.val → t ≤ z := by
  let p := away M
  obtain ⟨z,zx,zy,m⟩ := finite_meet fin (turn p i x)
  exact ⟨z,zx,fun h => ((toggle_on M _ _).mp (zy h)) hi,
    fun t tx nt => m _ tx (turn_cross p nt hi tx)⟩
theorem cofinite_join (fin : (opp x).val.Finite) (i : I) :
    ∃ y : Biclosed M, x ≤ y ∧ simpleRoot i ∈ y.val ∧
      ∀ z : Biclosed M, x ≤ z → simpleRoot i ∈ z.val → y ≤ z := by
  by_cases hx : simpleRoot i ∈ x.val
  · exact ⟨x,le_rfl,hx,fun _ t _ => t⟩
  have hm := simpleRoot_mem_positiveRoots M i
  obtain ⟨t,tx,ht,m⟩ := delete_simple fin (i := i) ⟨hm,hx⟩
  have xt := contravariant tx
  rw [opp_opp] at xt
  refine ⟨opp t,xt,⟨hm,ht⟩,?_⟩
  intro z xz hz
  have tz := contravariant (m (opp z) (contravariant xz) (fun h => h.2 hz))
  rwa [opp_opp] at tz
end Atom224
end

-- Edges224
section
open Ind222.RankTwo RootWall222 Contact223
namespace Atom224
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M} {i : I}
theorem finite_edges (hx : simpleRoot i ∉ x.val) (hu : simpleRoot i ∈ u.val)
    (hv : simpleRoot i ∈ v.val) (a : Peak x u v) :
    x.val.Infinite ∧ (opp x).val.Infinite ∧ ¬ u ≤ v ∧ ¬ v ≤ u := by
  refine ⟨fun f => hx (a.bit f hu hv),?_,?_,?_⟩
  · intro f
    obtain ⟨z,xz,hz,k⟩ := cofinite_join f i
    exact hx (a.maximal z xz (k u a.xu hu) (k v a.xv hv) hz)
  · intro le
    exact hx (a.maximal u a.xu le_rfl le hu)
  · intro le
    exact hx (a.maximal v a.xv le le_rfl hv)
theorem obstruction (M : CoxeterMatrix I) : ¬ IP M ↔
    ∃ (i : I) (x u v : Biclosed M), x.val.Infinite ∧ (opp x).val.Infinite ∧
      (¬u ≤ v) ∧ (¬v ≤ u) ∧ simpleRoot i ∉ x.val ∧ simpleRoot i ∈ u.val ∧
      simpleRoot i ∈ v.val ∧ Peak x u v := by
  rw [← grow_iff]
  constructor
  · intro fail
    by_contra no
    apply fail
    intro i x u v xu xv hx hu hv
    by_contra n
    have m : Peak x u v := ⟨xu,xv,fun t xt tu tv => by
      by_contra no
      exact n ⟨t,lt_of_le_not_ge xt no,tu,tv⟩⟩
    obtain ⟨a,b,c,d⟩ := finite_edges hx hu hv m
    exact no ⟨i,x,u,v,a,b,c,d,hx,hu,hv,m⟩
  · rintro ⟨i,x,u,v,_,_,_,_,hx,hu,hv,m⟩ g
    obtain ⟨t,xt,tu,tv⟩ := g i x u v m.xu m.xv hx hu hv
    exact xt.not_ge (m.maximal _ xt.le tu tv)
theorem nonunique_iff (M : CoxeterMatrix I) : ¬ IP M ↔
    ∃ (x y u v : Biclosed M), Peak x u v ∧ Peak y u v ∧ x ≠ y ∧
      x.val.Infinite ∧ y.val.Infinite := by
  constructor
  · intro f
    obtain ⟨i,x,u,v,inf,_,_,_,hx,hu,hv,m⟩ := (obstruction M).mp f
    let a := turn (away M) i (botBiclosed M)
    have ha : simpleRoot i ∈ a.val := (toggle_on M _ _).mpr (by simp [botBiclosed])
    have au : a ≤ u := (turn_up (away M) i u).mp hu
    have av : a ≤ v := (turn_up (away M) i v).mp hv
    obtain ⟨y,ay,yu,yv,h⟩ := maximize au av
    have peak : Peak y u v := ⟨yu,yv,h⟩
    exact ⟨x,y,u,v,m,peak,fun eq => hx (eq.symm ▸ (show simpleRoot i ∈ y.val from ay ha)),
      inf,fun g => inf (peak.all_finite g m.xu m.xv)⟩
  · rintro ⟨x,y,u,v,a,b,ne,_,_⟩ ip
    obtain ⟨t,xz,yz,zu,zv⟩ := ip x y u v a.xu b.xu a.xv b.xv
    exact ne (le_antisymm (xz.trans (b.maximal _ yz zu zv)) (yz.trans (a.maximal _ xz zu zv)))
end Atom224
end

-- FiniteCover224
section
open Ind222.RankTwo RootWall222 Contact223
namespace Atom224
variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M}
theorem finite_cover (h : x ⋖ y) (f : x.val.Finite) :
    ∀ a ∈ y.val, a ∉ x.val → ∀ b ∈ y.val, b ∉ x.val → a = b := by
  let p := away M
  suffices ∀ n : ℕ, ∀ {x y : Biclosed M}, x.val.ncard ≤ n → x ⋖ y →
      x.val.Finite → ∀ a ∈ y.val, a ∉ x.val → ∀ b ∈ y.val, b ∉ x.val → a = b from
    this _ le_rfl h f
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y le h f a ay ax b by' bx
    by_cases non : x.val.Nonempty
    · obtain ⟨i,hx⟩ := has_simple non
      obtain ⟨fx,lt⟩ := turn_size p f hx
      have c := turn_cover p i h (iff_of_true hx (h.1.le hx))
      obtain ⟨a1,a2⟩ := shift_diff p i ay ax (fun e => ax (e.symm ▸ hx))
      obtain ⟨b1,b2⟩ := shift_diff p i by' bx (fun e => bx (e.symm ▸ hx))
      have e := ih _ (lt.trans_le le) le_rfl c fx _ a1 a2 _ b1 b2
      simpa only [reflect_involutive] using congrArg (fun w => reflect M w i) e
    · obtain ⟨i,hy⟩ := has_simple (x := y) ⟨a,ay⟩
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
theorem opp_cover (h : x ⋖ y) : opp y ⋖ opp x := by
  have inv {s t : Biclosed M} (e : s < t) : opp t < opp s := by
    refine lt_of_le_not_ge (contravariant e.le) ?_
    intro g
    have r := contravariant g
    rw [opp_opp,opp_opp] at r
    exact e.not_ge r
  refine ⟨inv h.1,?_⟩
  intro t yt tx
  have a := inv yt
  have b := inv tx
  rw [opp_opp] at a b
  exact h.2 b a
theorem cofinite_cover (h : x ⋖ y) (f : (opp y).val.Finite) :
    ∀ a ∈ y.val, a ∉ x.val → ∀ b ∈ y.val, b ∉ x.val → a = b := by
  intro a ay ax b by' bx
  exact finite_cover (opp_cover h) f a ⟨y.2.1 ay,ax⟩ (fun g => g.2 ay)
    b ⟨y.2.1 by',bx⟩ (fun g => g.2 by')
theorem finite_positive (f : (positiveRoots M).Finite) :
    ∃ L : CompleteLattice (Biclosed M), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  apply local_to_profinite M
  · exact interpolate (M := M) (fun _ x _ _ => finite_grow (f.subset x.2.1))
  · exact (simple_iff_single M).mpr fun x _ h => finite_cover h (f.subset x.2.1)
end Atom224
end

-- Extremal224
section
open Ind222.RankTwo RootWall222 Contact223
namespace Atom224
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
lemma Tight.peak (a : Tight x y u v) : Peak x u v := ⟨a.xu,a.xv,a.mx⟩
lemma Tight.swap (a : Tight x y u v) : Tight y x u v :=
  ⟨a.yu,a.xu,a.yv,a.xv,a.my,a.mx,fun t tu yt xt => a.mu t tu xt yt,
    fun t tv yt xt => a.mv t tv xt yt⟩
lemma Tight.flip (a : Tight x y u v) : Tight (opp u) (opp v) (opp x) (opp y) := by
  refine ⟨contravariant a.xu,contravariant a.xv,contravariant a.yu,
    contravariant a.yv,?_,?_,?_,?_⟩
  · intro t h k l
    have e := contravariant h
    have f := contravariant k
    have g := contravariant l
    rw [opp_opp] at e f g
    have w := contravariant (a.mu _ e f g)
    rwa [opp_opp] at w
  · intro t h k l
    have e := contravariant h
    have f := contravariant k
    have g := contravariant l
    rw [opp_opp] at e f g
    have w := contravariant (a.mv _ e f g)
    rwa [opp_opp] at w
  · intro t h k l
    have e := contravariant h
    have f := contravariant k
    have g := contravariant l
    rw [opp_opp] at e f g
    have w := contravariant (a.mx _ e f g)
    rwa [opp_opp] at w
  · intro t h k l
    have e := contravariant h
    have f := contravariant k
    have g := contravariant l
    rw [opp_opp] at e f g
    have w := contravariant (a.my _ e f g)
    rwa [opp_opp] at w
lemma Tight.upper_ne (a : Tight x y u v) (b : x ≠ y) : u ≠ v := by
  intro e
  have t := a.mx u a.xu le_rfl e.le
  have s := a.my u a.yu le_rfl e.le
  exact b (le_antisymm (a.xu.trans s) (a.yu.trans t))
theorem Tight.infinite (a : Tight x y u v) (b : x ≠ y) :
    x.val.Infinite ∧ y.val.Infinite ∧ (opp u).val.Infinite ∧ (opp v).val.Infinite := by
  have z : opp u ≠ opp v := fun h =>
    a.upper_ne b ((show Function.Involutive (opp (M := M)) from opp_opp).injective h)
  exact ⟨fun f => b (a.peak.unique f a.swap.peak),fun f => b (a.swap.peak.unique f a.peak).symm,
    fun f => z (a.flip.peak.unique f a.flip.swap.peak),
    fun f => z (a.flip.swap.peak.unique f a.flip.peak).symm⟩
end Atom224
end

-- Kernel230
section
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
variable {i : I} {R : RootRel I}
def point (M : CoxeterMatrix I) (i : I) := turn (away M) i (botBiclosed M)
lemma point_below : point M i ≤ x ↔ simpleRoot i ∈ x.val :=
  (turn_up (away M) i x).symm
lemma point_iff : a ∈ (point M i).val ↔ a = simpleRoot i := by
  constructor
  · intro j
    by_contra n
    exact (show reflect M a i ∈ (botBiclosed M).val from j.2.2 n)
  rintro rfl
  exact point_below.mp le_rfl
structure Corner (i : I) (x u v : Biclosed M) : Prop where
  xu : x ≤ u
  xv : x ≤ v
  base : simpleRoot i ∉ x.val
  left : simpleRoot i ∈ u.val
  right : simpleRoot i ∈ v.val
  mx : Stuck x u v
  mu : Sealed u x (point M i)
  mv : Sealed v x (point M i)
lemma Corner.frame (h : Corner i x u v) : Frame x (point M i) u v :=
  ⟨h.xu,point_below.mpr h.left,h.xv,point_below.mpr h.right⟩
lemma Corner.swap (h : Corner i x u v) : Corner i x v u :=
  ⟨h.xv,h.xu,h.base,h.right,h.left,fun t k g j => h.mx t k j g,h.mv,h.mu⟩
theorem corner_iff (M : CoxeterMatrix I) :
    ¬ Grow M ↔ ∃ i x u v, Corner (M := M) i x u v := by
  constructor
  · intro f
    unfold Grow at f
    push Not at f
    obtain ⟨i,x,u,v,h,g,n,e,d,no⟩ := f
    obtain ⟨u',uu,xu,yu,mu⟩ := minimize h (point_below.mpr e)
    obtain ⟨v',vv,xv,yv,mv⟩ := minimize g (point_below.mpr d)
    refine ⟨i,x,u',v',xu,xv,n,point_below.mp yu,point_below.mp yv,?_,mu,mv⟩
    intro w xw wu wv
    by_contra k
    exact no w (lt_of_le_not_ge xw k) (wu.trans uu) (wv.trans vv)
  rintro ⟨i,x,u,v,h⟩ t
  obtain ⟨w,xw,wu,wv⟩ := t i x u v h.xu h.xv h.base h.left h.right
  exact xw.not_ge (h.mx w xw.le wu wv)
theorem Corner.extend (h : Corner i x u v) :
    ∃ y : Biclosed M, simpleRoot i ∈ y.val ∧ Tight x y u v := by
  obtain ⟨y,py,yu,yv,my⟩ := maximize h.frame.yu h.frame.yv
  exact ⟨y,point_below.mp py,h.xu,yu,h.xv,yv,h.mx,my,
    fun w wu xw yw => h.mu w wu xw (py.trans yw),
    fun w wv xw yw => h.mv w wv xw (py.trans yw)⟩
end Local226
end
noncomputable section
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224
open FreeOrbit131
open scoped Classical
namespace Local226
variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}
    {a b c z : RootSpace I}
variable {i : I} {R : RootRel I}
lemma Corner.no_bridge (h : Corner i x u v) : ¬ Bridge x (point M i) u v := by
  rintro ⟨w,xw,iw,wu,wv⟩
  exact h.base (h.mx w xw wu wv (point_below.mp iw))
theorem Corner.large (h : Corner i x u v) :
    x.val.Infinite ∧ (opp u).val.Infinite ∧ (opp v).val.Infinite ∧
    ¬Thin x u ∧ ¬Thin x v := by
  obtain ⟨y,e,t⟩ := h.extend
  obtain ⟨b,_,c,d⟩ := t.infinite (fun z => h.base (z.symm ▸ e))
  exact ⟨b,c,d,fun f => h.no_bridge (one_thin h.xu h.frame.yu h.xv h.frame.yv f),
    fun f => h.swap.no_bridge (one_thin h.xv h.frame.yv h.xu h.frame.yu f)⟩
theorem Corner.positive (h : Corner i x u v) :
    {a | Generated (facePins x (point M i) u v) a} =
      (Submodule.span ℝ (Diff x u) : Set (RootSpace I)) := by
  apply conic_span (face_local Submodule.subset_span)
  intro z m
  let G := facePins x (point M i) u v
  constructor
  · by_cases s : z ∈ (point M i).val
    · exact .gen (.inl ⟨.inr s,wing_self m⟩)
    exact upper_force h.xu h.frame.yu h.mu m.1 m.2 s (generated_law G)
      (fun _ q => Generated.gen (upper_on_face q))
  by_cases r : z ∈ v.val
  · exact local_force h.xu h.xv h.mx m.2 m.1 r (generated_law G)
      (fun _ q => Generated.gen (pins_on_face q))
  exact .gen (.inr ⟨z,⟨.inr ⟨u.property.1 m.1,r⟩,wing_self m⟩,rfl⟩)
end Local226
end
end

-- Force230
section
noncomputable section
namespace Interpolate230
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224 Local226 FreeOrbit131
open scoped Classical
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
theorem finite_force (A : Set E) (P : Submodule ℝ E)
    (all : ∀ a ∈ P, Generated A a) :
    ∃ U : Set E, U.Finite ∧ U ⊆ A ∧
      ∀ f : E →ₗ[ℝ] ℝ, (∀ a ∈ U, 0 ≤ f a) → P ≤ LinearMap.ker f := by
  obtain ⟨B,hB,e⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian P)
  have every (b : E) (hb : b ∈ B) :
      ∃ V : Set E, V.Finite ∧ V ⊆ A ∧
        ∀ f : E →ₗ[ℝ] ℝ, (∀ a ∈ V, 0 ≤ f a) → f b = 0 := by
    have m : b ∈ P := by rw [← e]; exact Submodule.subset_span hb
    obtain ⟨S,sub,plus⟩ := finite_generation (all b m)
    obtain ⟨T,inc,minus⟩ := finite_generation (all (-b) (P.neg_mem m))
    refine ⟨(S : Set E) ∪ (T : Set E),S.finite_toSet.union T.finite_toSet,
      Set.union_subset sub inc,?_⟩
    intro f h
    have law : ConeLaw {a | 0 ≤ f a} := by
      refine ⟨(map_zero f).ge,?_,?_⟩
      · intro a b ha hb
        exact le_trans (add_nonneg ha hb) (map_add f a b).ge
      intro t a ht ha
      change 0 ≤ f (t • a)
      rw [map_smul,smul_eq_mul]
      exact mul_nonneg ht ha
    have p : 0 ≤ f b := generated_min law (fun a z => h a (.inl z)) plus
    have q : 0 ≤ f (-b) := generated_min law (fun a z => h a (.inr z)) minus
    rw [map_neg,neg_nonneg] at q
    exact le_antisymm q p
  choose! V fin sub van using every
  refine ⟨⋃ b ∈ B, V b,hB.biUnion fin,Set.iUnion₂_subset sub,?_⟩
  intro f h
  rw [← e,Submodule.span_le]
  intro b hb
  exact van b hb f (fun a ha => h a (Set.mem_iUnion₂.mpr ⟨b,hb,ha⟩))
end Interpolate230
end
end

-- H3Bridge230
section
noncomputable section
namespace Interpolate230
open Ind222.RankTwo Projection222 RootWall222 Contact223 Atom224 Local226 FreeOrbit131
open scoped Classical
variable {T : Type} [Finite T] {D : CoxeterMatrix T} {i : T} {x u v : Biclosed D}
theorem face_test (h : Corner i x u v) :
    3 ≤ Module.finrank ℝ (Submodule.span ℝ (u.val \ x.val)) ∧
    ∃ F : Set (RootSpace T), F.Finite ∧
      (∀ a ∈ F, (a ∈ x.val ∨ a = simpleRoot i ∨ -a ∈ positiveRoots D \ u.val ∨
        -a ∈ positiveRoots D \ v.val) ∧
        ∃ b ∈ u.val \ x.val, ∃ c ∈ u.val \ x.val,
          a ∈ Submodule.span ℝ ({b,c} : Set (RootSpace T))) ∧
      ∀ g : RootSpace T →ₗ[ℝ] ℝ, (∀ a ∈ F, 0 ≤ g a) →
        ∀ z ∈ u.val \ x.val, g z = 0 := by
  let := Fintype.ofFinite T
  let P := Submodule.span ℝ (u.val \ x.val)
  have size : 3 ≤ Module.finrank ℝ P := by
    by_contra! e
    exact h.large.2.2.2.1 ⟨P,inferInstance,by omega,Submodule.subset_span⟩
  have gen : ∀ a ∈ P, Generated (facePins x (point D i) u v) a := by
    intro a ha
    change a ∈ {r | Generated (facePins x (point D i) u v) r}
    rw [h.positive]
    exact ha
  obtain ⟨F,fin,sub,cut⟩ := finite_force _ P gen
  refine ⟨size,F,fin,?_,fun g m z hz => cut g m (Submodule.subset_span hz)⟩
  intro a ha
  have plane (b c : RootSpace T) :
      b ∈ Submodule.span ℝ ({b,c} : Set (RootSpace T)) ∧
      c ∈ Submodule.span ℝ ({b,c} : Set (RootSpace T)) :=
    ⟨Submodule.subset_span (by simp),Submodule.subset_span (by simp)⟩
  rcases sub ha with ⟨e,b,hb,c,hc,m⟩ | ⟨r,⟨e,b,hb,c,hc,m⟩,rfl⟩
  · exact ⟨e.imp_right (fun k => .inl (point_iff.mp k)),b,hb,c,hc,
      m _ (plane b c).1 (plane b c).2⟩
  · rw [neg_neg]
    exact ⟨.inr (.inr e),b,hb,c,hc,
      Submodule.neg_mem _ (m _ (plane b c).1 (plane b c).2)⟩
theorem obstructions :
    ∀ (T : Type) [Finite T] (D : CoxeterMatrix T),
    ¬ (∀ x y u v : Biclosed D, x.val ⊆ u.val → y.val ⊆ u.val →
      x.val ⊆ v.val → y.val ⊆ v.val →
      ∃ z : Biclosed D, x.val ⊆ z.val ∧ y.val ⊆ z.val ∧ z.val ⊆ u.val ∧ z.val ⊆ v.val) →
    ∃ (i : T) (x u v : Biclosed D), u ≠ v ∧
      x.val.Infinite ∧ simpleRoot i ∉ x.val ∧
      ∀ w : Biclosed D, w = u ∨ w = v →
        x.val ⊆ w.val ∧ simpleRoot i ∈ w.val ∧ (positiveRoots D \ w.val).Infinite ∧
        (∀ y : Biclosed D, x.val ⊆ y.val → y.val ⊆ w.val →
          simpleRoot i ∈ y.val → w.val ⊆ y.val) ∧
        3 ≤ Module.finrank ℝ (Submodule.span ℝ (w.val \ x.val)) ∧
        ∃ F : Set (RootSpace T), F.Finite ∧
          (∀ a ∈ F, (a ∈ x.val ∨ a = simpleRoot i ∨ -a ∈ positiveRoots D \ u.val ∨
            -a ∈ positiveRoots D \ v.val) ∧
            ∃ b ∈ w.val \ x.val, ∃ c ∈ w.val \ x.val,
              a ∈ Submodule.span ℝ ({b,c} : Set (RootSpace T))) ∧
          ∀ g : RootSpace T →ₗ[ℝ] ℝ, (∀ a ∈ F, 0 ≤ g a) →
            ∀ z ∈ w.val \ x.val, g z = 0 := by
  intro T _ D fail
  have no : ¬ Grow D := fun good => fail (interpolate good)
  obtain ⟨i,x,u,v,h⟩ := (corner_iff D).mp no
  have diff : u ≠ v := by
    intro eq
    exact h.base (h.mx u h.xu le_rfl (le_of_eq eq) h.left)
  refine ⟨i,x,u,v,diff,h.large.1,h.base,?_⟩
  intro w hw
  rcases hw with rfl | rfl
  · exact ⟨h.xu,h.left,h.large.2.1,
      fun y xy yu ey => h.mu y yu xy (point_below.mpr ey),face_test h⟩
  · obtain ⟨dim,F,fin,m,q⟩ := face_test h.swap
    refine ⟨h.xv,h.right,h.large.2.2.1,fun y xy yv ey =>
      h.mv y yv xy (point_below.mpr ey),dim,F,fin,?_,q⟩
    intro a ha
    obtain ⟨r,b⟩ := m a ha
    exact ⟨r.imp_right (fun g => g.imp_right Or.symm),b⟩
end Interpolate230
end
end

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1.H3 :=
  Interpolate230.obstructions
