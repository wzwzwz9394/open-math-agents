import OMAStatements.S_mo_49533
open OMA.S_mo_49533
open Set unitInterval

namespace CylinderCounterexample

universe u

def Space (D : Type u) : Type u := Option (ℕ × D)

def top {D : Type u} : Space D := none

def point {D : Type u} (n : ℕ) (d : D) : Space D := some (n, d)

def Tail {D : Type u} (s : Set (Space D)) :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ d : D, point n d ∈ s

instance (D : Type u) : TopologicalSpace (Space D) where
  IsOpen s := s = ∅ ∨ top ∈ s ∧ Tail s
  isOpen_univ := Or.inr ⟨trivial, 0, fun _ _ _ => trivial⟩
  isOpen_inter := by
    rintro s t (rfl | ⟨hs, N, hN⟩) (rfl | ⟨ht, M, hM⟩)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (empty_inter _)
    · exact Or.inl (inter_empty _)
    · exact Or.inr ⟨⟨hs, ht⟩, max N M, fun n hn d =>
        ⟨hN n ((le_max_left _ _).trans hn) d, hM n ((le_max_right _ _).trans hn) d⟩⟩
  isOpen_sUnion := by
    intro S hS
    by_cases h : ⋃₀ S = ∅
    · exact Or.inl h
    · obtain ⟨x, t, ht, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
      rcases hS t ht with rfl | ⟨hp, N, hN⟩
      · exact False.elim hx
      · exact Or.inr ⟨⟨t, ht, hp⟩, N, fun n hn d => ⟨t, ht, hN n hn d⟩⟩

lemma cases_space {D : Type u} (b : Space D) :
    b = top ∨ ∃ n d, b = point n d := by
  change Option (ℕ × D) at b
  rcases b with _ | ⟨n,d⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨n,d,rfl⟩

def around {D : Type u} (N : ℕ) (b : Space D) : Set (Space D) :=
  {x | x = top ∨ x = b ∨ ∃ n ≥ N, ∃ d : D, x = point n d}

lemma open_around {D : Type u} (N : ℕ) (b : Space D) : IsOpen (around N b) :=
  Or.inr ⟨Or.inl rfl, N, fun n hn d => Or.inr (Or.inr ⟨n, hn, d, rfl⟩)⟩

abbrev J := {x : I // x ≠ 1}
abbrev R := {x : I // 0 < x}
abbrev B := Space (ULift.{u} J)
abbrev P := Space (ULift.{u} J × R)
abbrev E := ℕ × B

def p : E → B := Prod.snd
abbrev M := MappingCylinder p
abbrev A := {x : M // cylinderProjection p x = top}

def a₀ : A := ⟨Sum.inr top, rfl⟩

noncomputable def branch (n : ℕ) (t : I) : A := by
  refine ⟨cylinderQuotientMap p (Sum.inl ((n, top), t)), ?_⟩
  classical
  by_cases ht : t = 1 <;> simp [cylinderQuotientMap, Sum.elim, cylinderProjection, p, ht]

lemma branch_one (n : ℕ) : branch n 1 = a₀ := by
  apply Subtype.ext
  simp [branch, a₀, cylinderQuotientMap, Sum.elim, p] <;> rfl

lemma branch_continuous (n : ℕ) : Continuous (branch n) := by
  apply Continuous.subtype_mk
  have hc : Continuous (cylinderQuotientMap p) := by
    exact continuous_coinduced_rng
  exact hc.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))

noncomputable def path : P → I → B
  | none, _ => top
  | some (n, (j, r)), t => if t < r.1 then top else point n j

lemma path_zero (a : P) : path a 0 = top := by
  rcases cases_space a with rfl | ⟨n, ⟨j,r⟩, rfl⟩
  · rfl
  · exact if_pos r.2

lemma path_continuous : Continuous (fun x : P × I => path x.1 x.2) := by
  rw [continuous_def]
  intro s hs
  rw [isOpen_prod_iff]
  intro a t ha
  change path a t ∈ s at ha
  rcases hs with he | ⟨htop, N, hN⟩
  · rw [he] at ha
    exact False.elim ha
  have htail (a : P) (t : I) (ha : ∃ n ≥ N, ∃ d : ULift J × R, a = point n d) :
      path a t ∈ s := by
    rcases ha with ⟨n, hn, ⟨j,r⟩, rfl⟩
    change (if t < r.1 then top else point n j) ∈ s
    split
    · exact htop
    · exact hN n hn j
  have lift_aux (b : P) (V : Set I) (hV : IsOpen V) (ht : t ∈ V)
      (hb : ∀ t' ∈ V, path b t' ∈ s) :
      ∃ U V : _, IsOpen U ∧ IsOpen V ∧ b ∈ U ∧ t ∈ V ∧
        U ×ˢ V ⊆ (fun x : P × I => path x.1 x.2) ⁻¹' s := by
    refine ⟨around N b, V, open_around N b, hV, Or.inr (Or.inl rfl), ht, ?_⟩
    rintro ⟨a',t'⟩ ⟨(rfl | rfl | h),hv⟩
    · exact htop
    · exact hb _ hv
    · exact htail _ _ h
  rcases cases_space a with rfl | ⟨n, ⟨j,r⟩, rfl⟩
  · exact lift_aux top univ isOpen_univ trivial (fun _ _ => htop)
  · by_cases hr : t < r.1
    · exact lift_aux _ (Iio r.1) isOpen_Iio hr (fun t' h => by
        change (if t' < r.1 then top else point n j) ∈ s
        rw [if_pos (show t' < r.1 from h)]
        exact htop)
    · change (if t < r.1 then top else point n j) ∈ s at ha
      rw [if_neg hr] at ha
      refine lift_aux _ univ isOpen_univ trivial (fun t' _ => ?_)
      change (if t' < r.1 then top else point n j) ∈ s
      split
      · exact htop
      · exact ha

noncomputable def weight (n : ℕ) : M → ℝ
  | Sum.inl (e,t) => if e.1 = n then 1 - (t.1 : ℝ) else 0
  | Sum.inr _ => 0

lemma weight_continuous (n : ℕ) : Continuous (weight n) := by
  apply (continuous_coinduced_dom (f := cylinderQuotientMap p)).mpr
  rw [continuous_sum_dom]
  constructor
  · let f : ℕ → ℝ := fun m => if m = n then 1 else 0
    have hf : Continuous f := continuous_of_discreteTopology
    have hc : Continuous fun x : E × I => f x.1.1 * (1 - (x.2 : ℝ)) :=
      (hf.comp (continuous_fst.comp continuous_fst)).mul
        (continuous_const.sub continuous_snd.subtype_val)
    convert hc using 1
    ext ⟨⟨m,b⟩,t⟩
    classical
    by_cases ht : t = 1 <;> by_cases hm : m = n <;>
      simp [Function.comp_def, cylinderQuotientMap, Sum.elim, weight, f, ht, hm]
  · exact continuous_const

lemma weight_branch (n : ℕ) (t : J) : weight n (branch n t.1).1 = 1 - (t.1 : ℝ) := by
  simp [branch, cylinderQuotientMap, Sum.elim, t.2, weight]

lemma fibration_p : IsHurewiczFibration p := by
  refine ⟨continuous_snd, ?_⟩
  intro X _ H h hh
  refine ⟨⟨fun x => ((h x.1).1, H x), ?_⟩, ?_, fun _ _ => rfl⟩
  · exact (continuous_fst.comp (h.continuous.comp continuous_fst)).prodMk H.continuous
  · intro x
    exact Prod.ext rfl (hh x).symm

lemma endpoint (S : Set I) (hS : IsOpen S) (b : Bool)
    (hb : (if b then (1 : I) else 0) ∈ S) :
    ∃ t ∈ S, if b then t ≠ (1 : I) else 0 < t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS _ hb
  let d : ℝ := min (ε / 2) (1 / 2)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hd1 : d ≤ 1 / 2 := min_le_right _ _
  have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
  cases b
  · let t : I := ⟨d, hd.le, by linarith⟩
    refine ⟨t, hball ?_, hd⟩
    change dist d (0 : ℝ) < ε
    simpa [Real.dist_eq, abs_of_pos hd] using hdε
  · let t : I := ⟨1 - d, by linarith, by linarith⟩
    refine ⟨t, hball ?_, ?_⟩
    · change dist (1 - d) (1 : ℝ) < ε
      rw [Real.dist_eq, show 1 - d - 1 = -d by ring, abs_neg, abs_of_pos hd]
      exact hdε
    · intro h
      have hh := congrArg Subtype.val h
      change 1 - d = 1 at hh
      linarith

lemma top_spec (b : Space D) : top ⤳ b := by
  rw [specializes_iff_forall_open]
  intro s hs hb
  rcases hs with rfl | ⟨ht,_⟩
  · exact False.elim hb
  · exact ht

def ok (d : ℕ → ULift.{u} J → ℝ) (n : ℕ) (b : B) (t : I) :=
  ∀ j, b = point n j → 1 - (t : ℝ) < d n j

def good (d : ℕ → ULift.{u} J → ℝ) : Set M :=
  {z | match z with
    | Sum.inl (e,t) => ok d e.1 e.2 t.1
    | Sum.inr _ => True}

lemma around_point {b : B} {n : ℕ} {j : ULift.{u} J}
    (h : point n j ∈ around (n+1) b) : b = point n j := by
  rcases h with h | h | ⟨i, hi, k, hk⟩
  · cases h
  · exact h.symm
  · have hh := congrArg Prod.fst (Option.some.inj hk)
    change n = i at hh
    omega

lemma open_good (d : ℕ → ULift.{u} J → ℝ) (hd : ∀ n j, 0 < d n j) :
    IsOpen (good d) := by
  classical
  have he (e : E) (t : I) :
      cylinderQuotientMap p (Sum.inl (e,t)) ∈ good d ↔ ok d e.1 e.2 t := by
    by_cases ht : t = 1
    · subst t
      simp [cylinderQuotientMap, Sum.elim]
      exact ⟨fun _ j _ => by simpa using hd e.1 j, fun _ => trivial⟩
    · simp [cylinderQuotientMap, Sum.elim, ht] <;> rfl
  apply isOpen_coinduced.mpr
  rw [isOpen_sum_iff]
  constructor
  · rw [isOpen_prod_iff]
    rintro ⟨n,b⟩ t ht
    have ht' := (he (n,b) t).mp ht
    let W := ({n} : Set ℕ) ×ˢ around (n+1) b
    have hW : IsOpen W := (isOpen_discrete _).prod (open_around _ _)
    have hmem : (n,b) ∈ W := ⟨rfl, Or.inr (Or.inl rfl)⟩
    by_cases hb : ∃ j, b = point n j
    · obtain ⟨j,hj⟩ := hb
      refine ⟨W, {v : I | 1 - (v : ℝ) < d n j}, hW,
        isOpen_lt (continuous_const.sub continuous_subtype_val) continuous_const,
        hmem, ht' j hj, ?_⟩
      rintro ⟨⟨m,c⟩,s⟩ ⟨⟨hm,hc⟩,hs⟩
      change m = n at hm
      subst m
      apply (he _ _).mpr
      intro k hk
      change c = point n k at hk
      subst c
      have hh := Option.some.inj (hj.symm.trans (around_point hc))
      have hkj := congrArg Prod.snd hh
      change j = k at hkj
      subst k
      exact hs
    · refine ⟨W, univ, hW, isOpen_univ, hmem, trivial, ?_⟩
      rintro ⟨⟨m,c⟩,s⟩ ⟨⟨hm,hc⟩,hs⟩
      change m = n at hm
      subst m
      apply (he _ _).mpr
      intro k hk
      change c = point n k at hk
      subst c
      exact (hb ⟨k, around_point hc⟩).elim
  · change IsOpen (univ : Set B)
    exact isOpen_univ

end CylinderCounterexample

open CylinderCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_49533.main) := by
  classical
  intro h
  have q := h E B p fibration_p
  let X := A × P
  let H : C(X × I, B) := ⟨fun x => path x.1.2 x.2,
    path_continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩
  let g : C(X, M) := ⟨fun x => x.1.1, continuous_subtype_val.comp continuous_fst⟩
  obtain ⟨L,hL,hproj⟩ := q.2 X H g (fun x => x.1.2.trans (path_zero _).symm)
  have hs (n : ℕ) (j : ULift J) :
      ∃ s : R, 0 < weight n (L ((branch n j.down.1, top), s.1)) ∧ (s.1 : ℝ) < 1 - (j.down.1 : ℝ) := by
    let f : I → ℝ := fun s => weight n (L ((branch n j.down.1, top), s))
    have hf : Continuous f := (weight_continuous n).comp
      (L.continuous.comp (continuous_const.prodMk continuous_id))
    have hlt : (j.down.1 : ℝ) < 1 :=
      lt_of_le_of_ne j.down.1.2.2 (fun he => j.down.2 (Subtype.ext he))
    have h0 : 0 < f 0 := by
      change 0 < weight n (L ((branch n j.down.1, top), 0))
      rw [hL, show g (branch n j.down.1, top) = (branch n j.down.1).1 from rfl, weight_branch]
      linarith
    let S : Set I := f ⁻¹' Ioi 0 ∩ Subtype.val ⁻¹' Iio (1 - (j.down.1 : ℝ))
    have hS : IsOpen S := (isOpen_Ioi.preimage hf).inter (isOpen_Iio.preimage continuous_subtype_val)
    have hmem : (0 : I) ∈ S := ⟨h0, show (0 : ℝ) < 1 - (j.down.1 : ℝ) by linarith⟩
    obtain ⟨s, hs, hp⟩ := endpoint S hS false hmem
    exact ⟨⟨s,hp⟩,hs.1,hs.2⟩
  choose r hr using hs
  let d := fun n j => weight n (L ((branch n j.down.1, top), (r n j).1))
  have hU := open_good d (fun n j => (hr n j).1)
  let V := L ⁻¹' good d
  have hV : IsOpen V := hU.preimage L.continuous
  have hmid : ((a₀, top), (0 : I)) ∈ V := by
    change L ((a₀, top), 0) ∈ good d
    rw [hL]
    trivial
  obtain ⟨W,T,hW,hT,hw,ht,hWT⟩ := isOpen_prod_iff.mp hV _ _ hmid
  obtain ⟨U,S,hU',hS,hu,hp,hUS⟩ := isOpen_prod_iff.mp hW _ _ hw
  obtain ⟨N,hN⟩ : Tail S := by
    rcases hS with rfl | ⟨_,h⟩
    · exact False.elim hp
    · exact h
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hT 0 ht
  let S' : Set I := branch N ⁻¹' U ∩ Subtype.val ⁻¹' Ioi (1 - ε)
  have hS' : IsOpen S' := (hU'.preimage (branch_continuous N)).inter
    (isOpen_Ioi.preimage continuous_subtype_val)
  have h1 : (1 : I) ∈ S' := ⟨by simpa only [mem_preimage, branch_one] using hu,
    show 1 - ε < (1 : ℝ) by linarith⟩
  obtain ⟨t, htU, htn⟩ := endpoint S' hS' true h1
  let j : ULift J := ⟨⟨t,htn⟩⟩
  let a := branch N t
  let b := point N (j, r N j)
  let f : P → ℝ := fun k => weight N (L ((a,k),(r N j).1))
  have hf : Continuous f := (weight_continuous N).comp
    (L.continuous.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const))
  have hh : f top = f b := ((top_spec b).map hf).eq
  have hpos : 0 < f b := hh ▸ (hr N j).1
  have hproj' : cylinderProjection p (L ((a,b),(r N j).1)) = point N j := by
    rw [hproj]
    exact if_neg (lt_irrefl _)
  have bad : L ((a,b),(r N j).1) ∉ good d := by
    generalize he : L ((a,b),(r N j).1) = z at hproj' ⊢
    change 0 < weight N (L ((a,b),(r N j).1)) at hpos
    rw [he] at hpos
    have hh' : weight N z = d N j := by
      change f top = weight N (L ((a,b),(r N j).1)) at hh
      rw [he] at hh
      exact hh.symm
    cases z with
    | inr c => exact (lt_irrefl 0 hpos).elim
    | inl v =>
      rcases v with ⟨⟨m,c⟩,s⟩
      by_cases hm : m = N
      · subst m
        change c = point N j at hproj'
        intro hg
        have hlt := (show ok d N c s.1 from hg) j hproj'
        simp only [weight, if_pos rfl] at hh'
        exact (lt_irrefl _ (hh' ▸ hlt))
      · simp [weight, hm] at hpos
  have hbW : (a,b) ∈ W := hUS ⟨htU.1,hN N le_rfl _⟩
  have htime : (r N j).1 ∈ T := by
    apply hball
    change dist ((r N j).1 : ℝ) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (r N j).1.2.1]
    have hrt : ((r N j).1 : ℝ) < 1 - (t : ℝ) := (hr N j).2
    have he : 1 - ε < (t : ℝ) := htU.2
    linarith
  exact bad (hWT ⟨hbW, htime⟩)
