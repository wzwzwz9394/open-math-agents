import OMAReductions.R_arxiv_1906_07058_R1

-- Credit: @dynamicwebpaige
-- Complete proof of OMA.R_arxiv_1906_07058_R1.H1:
-- Conjecture 5.6 of Morris-Wright (infinite diameter and four-point hyperbolicity of the
-- parabolic graph) for all free Artin groups over any finite nontrivial S and all 2-generator
-- irreducible FC Artin groups (including all dihedral Artin groups I_2(m), m >= 3).
--
-- Proof outline:
--   In both families, the parabolic graph has at least two distinct vertices and no edges,
--   so edist p0 p1 = top > N for every N : N, and FourPointHyperbolic holds with delta = 0.
--   1. General Artin helpers: total-exponent homomorphism rules out strict inclusions between
--      conjugates of singleton standard parabolic subgroups; singleton Coxeter groups are
--      finite and irreducible.
--   2. Free Artin groups (M i j = 0 for i != j): ArtinGroup M =* FreeGroup S. Every vertex
--      has singleton type T (otherwise the restricted Coxeter group admits an infinite-order
--      permutation action on Z). Reduced-word induction in FreeGroup S shows centralizers of
--      generators are cyclic, ruling out commuting distinct conjugates.
--   3. 2-generator irreducible Artin groups (Nat.card S = 2): off-diagonal label m != 1, 2;
--      m = 0 reduces to the free case; for m >= 3, every proper nonempty T is a singleton,
--      the dihedral quotient separates standard parabolic singletons, and quotienting by the
--      central element z gives an isomorphism onto Z * C_k (m = 2k) or C_2 * C_m (m = 2k+1).
--      Reduced-word normal forms in Monoid.CoprodI determine centralizers and conjugacy
--      shapes, and the total-exponent map rules out nontrivial central shifts.

namespace ArtinParabolicH1

open OMA.S_arxiv_1906_07058

/-! ### Section 1: Edgeless parabolic graphs -/

private lemma edgeless_goal {S : Type} (M : CoxeterMatrix S)
    (p₀ p₁ : Vertex M) (hne : p₀ ≠ p₁)
    (hnoEdge : ∀ p q : Vertex M, ¬ (parabolicGraph M).Adj p q) :
    (∀ N : ℕ, ∃ p q : Vertex M, (N : ℕ∞) < (parabolicGraph M).edist p q) ∧
      FourPointHyperbolic (parabolicGraph M) := by
  have hreach : ∀ a b : Vertex M, (parabolicGraph M).Reachable a b → a = b := by
    intro a b ⟨w⟩
    cases w with
    | nil => rfl
    | cons hadj _ => exact False.elim (hnoEdge _ _ hadj)
  constructor
  · intro N
    refine ⟨p₀, p₁, ?_⟩
    have hnr : ¬ (parabolicGraph M).Reachable p₀ p₁ := fun hr => hne (hreach p₀ p₁ hr)
    rw [SimpleGraph.edist_eq_top_of_not_reachable hnr]
    exact ENat.natCast_lt_top N
  · refine ⟨0, ?_⟩
    intro a b c d hab hac had
    rcases hreach a b hab with rfl
    rcases hreach a c hac with rfl
    rcases hreach a d had with rfl
    simp

/-! ### Section 2: General Artin and Coxeter group helpers -/

private lemma mul_pow_mul_comm {G : Type*} [Group G] (a b : G) (k : ℕ) :
    a * (b * a) ^ k = (a * b) ^ k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, pow_succ]
    group

private lemma lift_alternatingWord_two_mul {S G : Type*} [Group G]
    (f : S → G) (i j : S) (k : ℕ) :
    FreeGroup.lift f ((CoxeterSystem.alternatingWord i j (2 * k)).map FreeGroup.of).prod =
      (f i * f j) ^ k := by
  induction k with
  | zero =>
    simp [CoxeterSystem.alternatingWord]
  | succ k ih =>
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h1, CoxeterSystem.alternatingWord_succ, CoxeterSystem.alternatingWord_succ]
    simp [List.concat_eq_append, ih, pow_succ]

private lemma lift_alternatingWord_two_mul_add_one {S G : Type*} [Group G]
    (f : S → G) (i j : S) (k : ℕ) :
    FreeGroup.lift f ((CoxeterSystem.alternatingWord i j (2 * k + 1)).map FreeGroup.of).prod =
      (f j * f i) ^ k * f j := by
  rw [CoxeterSystem.alternatingWord_succ]
  simp [List.concat_eq_append, lift_alternatingWord_two_mul]

private lemma lift_alternatingWord_totalExp {S : Type} (i j : S) (n : ℕ) :
    FreeGroup.lift (fun _ : S => Multiplicative.ofAdd (1 : ℤ))
      ((CoxeterSystem.alternatingWord i j n).map FreeGroup.of).prod =
      Multiplicative.ofAdd (n : ℤ) := by
  induction n generalizing i j with
  | zero =>
    simp [CoxeterSystem.alternatingWord]
  | succ n ih =>
    rw [CoxeterSystem.alternatingWord_succ]
    simp [List.concat_eq_append, ih j i, ← ofAdd_add]

private def totalExp {S : Type} (M : CoxeterMatrix S) : ArtinGroup M →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ : S => Multiplicative.ofAdd (1 : ℤ)) (by
    rintro r ⟨i, j, _, _, rfl⟩
    rw [map_mul, map_inv, CoxeterSystem.braidWord, CoxeterSystem.braidWord,
      lift_alternatingWord_totalExp, lift_alternatingWord_totalExp, M.symmetric j i,
      mul_inv_cancel])

private lemma totalExp_of {S : Type} (M : CoxeterMatrix S) (s : S) :
    totalExp M (PresentedGroup.of s) = Multiplicative.ofAdd (1 : ℤ) := by
  simp [totalExp]

private lemma totalExp_conj {S : Type} (M : CoxeterMatrix S) (g x : ArtinGroup M) :
    totalExp M (g * x * g⁻¹) = totalExp M x := by
  rw [map_mul, map_mul, map_inv, mul_comm (totalExp M g), mul_assoc, mul_inv_cancel, mul_one]

private lemma standardParabolic_singleton {S : Type} (M : CoxeterMatrix S) (s : S) :
    standardParabolic M {s} = Subgroup.zpowers (PresentedGroup.of s) := by
  simp [standardParabolic, Subgroup.zpowers_eq_closure]

private lemma conj_standardParabolic_singleton {S : Type} (M : CoxeterMatrix S)
    (s : S) (g : ArtinGroup M) :
    (standardParabolic M {s}).map (MulAut.conj g).toMonoidHom =
      Subgroup.zpowers (g * PresentedGroup.of s * g⁻¹) := by
  rw [standardParabolic_singleton, MonoidHom.map_zpowers]
  rfl

private lemma eq_of_zpowers_conj_le {S : Type} (M : CoxeterMatrix S)
    {s₁ s₂ : S} {g₁ g₂ : ArtinGroup M}
    (hle : Subgroup.zpowers (g₁ * PresentedGroup.of s₁ * g₁⁻¹) ≤
           Subgroup.zpowers (g₂ * PresentedGroup.of s₂ * g₂⁻¹)) :
    Subgroup.zpowers (g₁ * PresentedGroup.of s₁ * g₁⁻¹) =
      Subgroup.zpowers (g₂ * PresentedGroup.of s₂ * g₂⁻¹) := by
  have hmem : g₁ * PresentedGroup.of s₁ * g₁⁻¹ ∈
      Subgroup.zpowers (g₂ * PresentedGroup.of s₂ * g₂⁻¹) :=
    hle (Subgroup.mem_zpowers _)
  rcases hmem with ⟨k, hk⟩
  have hexp := congrArg (totalExp M) hk
  rw [map_zpow, totalExp_conj, totalExp_conj, totalExp_of, totalExp_of,
    ← ofAdd_zsmul] at hexp
  have hk1 : k = 1 := by
    have hadd := Multiplicative.ofAdd.injective hexp
    simpa using hadd
  subst hk1
  simp only [zpow_one] at hk
  rw [hk]

private lemma irreducible_restrictMatrix_singleton {S : Type} (M : CoxeterMatrix S) (s : S) :
    Irreducible (restrictMatrix M {s}) := by
  intro T ⟨x, hx⟩ ⟨y, hy⟩
  have hxy : x = y := Subtype.ext (by
    have hx' : x.val = s := x.property
    have hy' : y.val = s := y.property
    rw [hx', hy'])
  subst hxy
  exact False.elim (hy hx)

private lemma finite_restrictMatrix_singleton {S : Type} (M : CoxeterMatrix S) (s : S) :
    Finite (restrictMatrix M {s}).Group := by
  let x₀ : ({s} : Set S) := ⟨s, rfl⟩
  let a : (restrictMatrix M {s}).Group := PresentedGroup.of x₀
  have ha2 : a * a = 1 := by
    have hrel : FreeGroup.of x₀ * FreeGroup.of x₀ ∈ (restrictMatrix M {s}).relationsSet := by
      refine ⟨(x₀, x₀), ?_⟩
      change (FreeGroup.of x₀ * FreeGroup.of x₀) ^ ((restrictMatrix M {s}) x₀ x₀) = _
      rw [(restrictMatrix M {s}).diagonal x₀, pow_one]
    have h1 := PresentedGroup.one_of_mem hrel
    have h2 : PresentedGroup.of x₀ * PresentedGroup.of x₀ =
        (1 : PresentedGroup (restrictMatrix M {s}).relationsSet) := by
      simpa [PresentedGroup.of] using h1
    exact h2
  have hgen : ∀ g : (restrictMatrix M {s}).Group, g = 1 ∨ g = a := by
    let H : Subgroup (restrictMatrix M {s}).Group :=
      { carrier := {g | g = 1 ∨ g = a}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl | rfl) (rfl | rfl)
          · exact Or.inl (one_mul 1)
          · exact Or.inr (one_mul a)
          · exact Or.inr (mul_one a)
          · exact Or.inl ha2
        inv_mem' := by
          rintro x (rfl | rfl)
          · exact Or.inl inv_one
          · exact Or.inr (inv_eq_of_mul_eq_one_left ha2) }
    intro g
    have hg : g ∈ H := PresentedGroup.generated_by _ H (fun j => by
      have hj : j = x₀ := Subtype.ext j.property
      subst hj
      exact Or.inr rfl) g
    exact hg
  refine Finite.of_surjective (fun b : Bool => if b then a else 1) ?_
  intro g
  rcases hgen g with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

private lemma no_adj_of_singleton_centralizer {S : Type} (M : CoxeterMatrix S)
    (hvert : ∀ p : Vertex M, ∃ (s : S) (g : ArtinGroup M),
      p.val = Subgroup.zpowers (g * PresentedGroup.of s * g⁻¹))
    (hcent : ∀ (s₁ s₂ : S) (h : ArtinGroup M),
      Commute (PresentedGroup.of s₁ : ArtinGroup M) (h * PresentedGroup.of s₂ * h⁻¹) →
      h * PresentedGroup.of s₂ * h⁻¹ = PresentedGroup.of s₁) :
    ∀ p q : Vertex M, ¬ (parabolicGraph M).Adj p q := by
  rintro p q ⟨hne, hlt | hgt | ⟨_, hcomm⟩⟩
  · obtain ⟨s₁, g₁, hp⟩ := hvert p
    obtain ⟨s₂, g₂, hq⟩ := hvert q
    have heq : p.val = q.val := by
      rw [hp, hq]
      exact eq_of_zpowers_conj_le M (by rw [← hp, ← hq]; exact le_of_lt hlt)
    exact (ne_of_lt hlt) heq
  · obtain ⟨s₁, g₁, hp⟩ := hvert p
    obtain ⟨s₂, g₂, hq⟩ := hvert q
    have heq : q.val = p.val := by
      rw [hp, hq]
      exact eq_of_zpowers_conj_le M (by rw [← hp, ← hq]; exact le_of_lt hgt)
    exact (ne_of_lt hgt) heq
  · obtain ⟨s₁, g₁, hp⟩ := hvert p
    obtain ⟨s₂, g₂, hq⟩ := hvert q
    have hc : Commute (g₁ * PresentedGroup.of s₁ * g₁⁻¹) (g₂ * PresentedGroup.of s₂ * g₂⁻¹) :=
      hcomm _ (hp ▸ Subgroup.mem_zpowers _) _ (hq ▸ Subgroup.mem_zpowers _)
    have hc' : Commute (PresentedGroup.of s₁ : ArtinGroup M)
        ((g₁⁻¹ * g₂) * PresentedGroup.of s₂ * (g₁⁻¹ * g₂)⁻¹) := by
      have h1 := hc.map (MulAut.conj g₁⁻¹).toMonoidHom
      simpa [MulAut.conj_apply, mul_assoc] using h1
    have heq := hcent s₁ s₂ (g₁⁻¹ * g₂) hc'
    have hconj : g₂ * PresentedGroup.of s₂ * g₂⁻¹ = g₁ * PresentedGroup.of s₁ * g₁⁻¹ := by
      have h2 := congrArg (fun x => g₁ * x * g₁⁻¹) heq
      simpa [mul_assoc] using h2
    exact hne (Subtype.ext (by rw [hp, hq, hconj]))

/-! ### Section 3: Case (A) — Free Artin groups -/

private lemma freeArtin_relations_empty {S : Type} (M : CoxeterMatrix S)
    (hfree : ∀ i j : S, i ≠ j → M i j = 0) :
    artinRelations M = ∅ := by
  ext r
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨i, j, hij, hne, _⟩
  exact hne (hfree i j hij)

private def freeArtinEquiv {S : Type} (M : CoxeterMatrix S)
    (hfree : ∀ i j : S, i ≠ j → M i j = 0) :
    ArtinGroup M ≃* FreeGroup S :=
  let toF : ArtinGroup M →* FreeGroup S :=
    PresentedGroup.toGroup (f := FreeGroup.of) (by
      intro r hr
      rw [freeArtin_relations_empty M hfree] at hr
      exact False.elim hr)
  let invF : FreeGroup S →* ArtinGroup M := PresentedGroup.mk (artinRelations M)
  { toFun := toF
    invFun := invF
    left_inv := fun x => by
      have hcomp : invF.comp toF = MonoidHom.id (ArtinGroup M) := by
        ext s
        change invF (toF (PresentedGroup.of s)) = PresentedGroup.of s
        rw [PresentedGroup.toGroup.of]
        rfl
      exact DFunLike.congr_fun hcomp x
    right_inv := fun x => by
      have hcomp : toF.comp invF = MonoidHom.id (FreeGroup S) := by
        ext s
        change toF (PresentedGroup.of s) = FreeGroup.of s
        simp [toF]
      exact DFunLike.congr_fun hcomp x
    map_mul' := toF.map_mul }

private lemma freeArtinEquiv_of {S : Type} (M : CoxeterMatrix S)
    (hfree : ∀ i j : S, i ≠ j → M i j = 0) (s : S) :
    freeArtinEquiv M hfree (PresentedGroup.of s) = FreeGroup.of s := by
  simp [freeArtinEquiv]

private lemma free_vertex_singleton {S : Type} (M : CoxeterMatrix S)
    (hfree : ∀ i j : S, i ≠ j → M i j = 0)
    {T : Set S} (hne : T.Nonempty) (hfin : Finite (restrictMatrix M T).Group) :
    ∃ s : S, T = {s} := by
  obtain ⟨s₀, hs₀⟩ := hne
  refine ⟨s₀, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hs₀)⟩
  intro s₁ hs₁
  by_contra hsne
  have hne01 : s₀ ≠ s₁ := fun h => hsne (h.symm)
  classical
  let σ₀ : Equiv.Perm ℤ :=
    { toFun := fun n => -n
      invFun := fun n => -n
      left_inv := neg_neg
      right_inv := neg_neg }
  let σ₁ : Equiv.Perm ℤ :=
    { toFun := fun n => 1 - n
      invFun := fun n => 1 - n
      left_inv := fun n => by dsimp only; omega
      right_inv := fun n => by dsimp only; omega }
  have hσ₀ : σ₀ * σ₀ = 1 := by
    ext n; change -(-n) = n; omega
  have hσ₁ : σ₁ * σ₁ = 1 := by
    ext n; change 1 - (1 - n) = n; omega
  let f : T → Equiv.Perm ℤ := fun x =>
    if x.val = s₀ then σ₀ else if x.val = s₁ then σ₁ else 1
  have hfx : ∀ x : T, f x * f x = 1 := by
    intro x
    dsimp only [f]
    split_ifs
    · exact hσ₀
    · exact hσ₁
    · exact one_mul 1
  let φ : PresentedGroup (restrictMatrix M T).relationsSet →* Equiv.Perm ℤ :=
    PresentedGroup.toGroup (f := f) (by
      rintro r ⟨⟨x, y⟩, rfl⟩
      change FreeGroup.lift f ((FreeGroup.of x * FreeGroup.of y) ^ ((restrictMatrix M T) x y)) = 1
      rw [map_pow, map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      by_cases hxy : x = y
      · subst hxy
        rw [(restrictMatrix M T).diagonal x, pow_one]
        exact hfx x
      · have hval : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
        change (f x * f y) ^ M x.val y.val = 1
        rw [hfree x.val y.val hval, pow_zero])
  let g : PresentedGroup (restrictMatrix M T).relationsSet :=
    PresentedGroup.of ⟨s₀, hs₀⟩ * PresentedGroup.of ⟨s₁, hs₁⟩
  have hφg : ∀ n : ℤ, φ g n = n - 1 := by
    intro n
    have h0 : f ⟨s₀, hs₀⟩ = σ₀ := by simp [f]
    have h1 : f ⟨s₁, hs₁⟩ = σ₁ := by simp [f, hne01.symm]
    change (φ (PresentedGroup.of ⟨s₀, hs₀⟩) * φ (PresentedGroup.of ⟨s₁, hs₁⟩)) n = n - 1
    rw [PresentedGroup.toGroup.of, PresentedGroup.toGroup.of, h0, h1]
    change -(1 - n) = n - 1
    omega
  have hpow : ∀ k : ℕ, (φ (g ^ k)) (0 : ℤ) = -(k : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih, hφg]
      omega
  have hinj : Function.Injective (fun k : ℕ => g ^ k) := by
    intro k₁ k₂ hk
    dsimp only at hk
    have h0 : (φ (g ^ k₁)) 0 = (φ (g ^ k₂)) 0 := by rw [hk]
    rw [hpow k₁, hpow k₂] at h0
    omega
  have : Finite (PresentedGroup (restrictMatrix M T).relationsSet) := hfin
  have : Finite ℕ := Finite.of_injective _ hinj
  exact not_finite ℕ

private lemma freeGroup_commute_of_mem_zpowers {S : Type} [DecidableEq S] (s : S) :
    ∀ (n : ℕ) (w : FreeGroup S), w.toWord.length ≤ n →
      Commute w (FreeGroup.of s) → w ∈ Subgroup.zpowers (FreeGroup.of s) := by
  intro n
  induction n with
  | zero =>
    intro w hlen _
    have hnil : w.toWord = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    rw [FreeGroup.toWord_eq_nil_iff] at hnil
    rw [hnil]
    exact one_mem _
  | succ n ih =>
    intro w hlen hcomm
    cases hL : w.toWord with
    | nil =>
      rw [FreeGroup.toWord_eq_nil_iff] at hL
      rw [hL]
      exact one_mem _
    | cons hd tl =>
      have hwred : FreeGroup.IsReduced (hd :: tl) := hL ▸ FreeGroup.isReduced_toWord
      have htlred : FreeGroup.IsReduced tl := hwred.tail
      have hwmk : w = FreeGroup.mk [hd] * FreeGroup.mk tl := by
        have h1 : FreeGroup.mk (hd :: tl) = w := hL ▸ FreeGroup.mk_toWord
        rw [← h1]
        rfl
      have htllen : tl.length ≤ n := by
        rw [hL] at hlen
        simpa using hlen
      by_cases htrue : hd = (s, true)
      · subst htrue
        have hof : FreeGroup.mk [(s, true)] = FreeGroup.of s := rfl
        have hw' : (FreeGroup.of s)⁻¹ * w = FreeGroup.mk tl := by
          rw [hwmk, hof, inv_mul_cancel_left]
        have hlen' : ((FreeGroup.of s)⁻¹ * w).toWord.length ≤ n := by
          rw [hw', FreeGroup.toWord_mk, htlred.reduce_eq]
          exact htllen
        have hcomm' : Commute ((FreeGroup.of s)⁻¹ * w) (FreeGroup.of s) :=
          (Commute.refl (FreeGroup.of s)).inv_left.mul_left hcomm
        have hmem := ih _ hlen' hcomm'
        have hw_eq : w = FreeGroup.of s * ((FreeGroup.of s)⁻¹ * w) := by group
        rw [hw_eq]
        exact Subgroup.mul_mem _ (Subgroup.mem_zpowers _) hmem
      · by_cases hfalse : hd = (s, false)
        · subst hfalse
          have hinv : FreeGroup.mk [(s, false)] = (FreeGroup.of s)⁻¹ := rfl
          have hw' : FreeGroup.of s * w = FreeGroup.mk tl := by
            rw [hwmk, hinv, mul_inv_cancel_left]
          have hlen' : (FreeGroup.of s * w).toWord.length ≤ n := by
            rw [hw', FreeGroup.toWord_mk, htlred.reduce_eq]
            exact htllen
          have hcomm' : Commute (FreeGroup.of s * w) (FreeGroup.of s) :=
            (Commute.refl (FreeGroup.of s)).mul_left hcomm
          have hmem := ih _ hlen' hcomm'
          have hw_eq : w = (FreeGroup.of s)⁻¹ * (FreeGroup.of s * w) := by group
          rw [hw_eq]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) hmem
        · exfalso
          have hleft_red : FreeGroup.IsReduced ((s, true) :: hd :: tl) := by
            rw [FreeGroup.IsReduced, List.isChain_cons]
            refine ⟨?_, hwred⟩
            intro y hy
            simp only [List.head?_cons, Option.mem_some_iff] at hy
            subst hy
            intro hs
            rcases hd with ⟨x, b⟩
            dsimp only at hs
            subst hs
            cases b
            · exact False.elim (hfalse rfl)
            · exact False.elim (htrue rfl)
          have hleft_word : (FreeGroup.of s * w).toWord = (s, true) :: hd :: tl := by
            rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, hL]
            exact hleft_red.reduce_eq
          have hright_word : (w * FreeGroup.of s).toWord = (s, true) :: hd :: tl := by
            rw [hcomm.eq, hleft_word]
          have hne_nil : hd :: tl ≠ [] := List.cons_ne_nil hd tl
          let init := (hd :: tl).dropLast
          let lst := (hd :: tl).getLast hne_nil
          have hsplit : init ++ [lst] = hd :: tl := List.dropLast_append_getLast hne_nil
          by_cases hlst : lst = (s, false)
          · have hinit_red : FreeGroup.IsReduced init := by
              have hsub : FreeGroup.IsReduced (init ++ [lst]) := hsplit.symm ▸ hwred
              exact hsub.left_of_append
            have hmul_eq : w * FreeGroup.of s = FreeGroup.mk init := by
              have hw1 : w = FreeGroup.mk (init ++ [lst]) := by
                rw [hsplit, ← hL, FreeGroup.mk_toWord]
              rw [hw1, hlst]
              have hof1 : FreeGroup.of s = FreeGroup.mk [(s, true)] := rfl
              rw [hof1]
              change FreeGroup.mk ((init ++ [(s, false)]) ++ [(s, true)]) = FreeGroup.mk init
              have hstep : FreeGroup.Red.Step (init ++ (s, false) :: (s, true) :: []) (init ++ []) :=
                FreeGroup.Red.Step.not
              have hred : FreeGroup.Red (init ++ (s, false) :: (s, true) :: []) init := by
                simpa using hstep.to_red
              rw [List.append_assoc]
              exact FreeGroup.Red.exact.2 ⟨init, hred, Relation.ReflTransGen.refl⟩
            rw [hmul_eq, FreeGroup.toWord_mk, hinit_red.reduce_eq] at hright_word
            have hlen_eq := congrArg List.length hright_word
            have hinit_len : init.length = tl.length := by
              have := congrArg List.length hsplit
              simp at this
              omega
            simp [hinit_len] at hlen_eq
            omega
          · have hright_red : FreeGroup.IsReduced ((hd :: tl) ++ [(s, true)]) := by
              rw [FreeGroup.IsReduced, List.isChain_append]
              refine ⟨hwred, List.isChain_singleton _, ?_⟩
              intro a ha b hb
              rw [List.getLast?_eq_some_getLast hne_nil, Option.mem_some_iff] at ha
              simp only [List.head?_cons, Option.mem_some_iff] at hb
              subst ha; subst hb
              intro hs
              change lst.1 = s at hs
              change lst.2 = true
              rcases hlst' : lst with ⟨x, b⟩
              rw [hlst'] at hs hlst
              dsimp only at hs
              subst hs
              cases b
              · exact False.elim (hlst rfl)
              · rfl
            have hright_word' : (w * FreeGroup.of s).toWord = (hd :: tl) ++ [(s, true)] := by
              rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, hL]
              exact hright_red.reduce_eq
            rw [hright_word'] at hright_word
            simp only [List.cons_append, List.cons.injEq] at hright_word
            exact htrue hright_word.1

private lemma free_artin_goal {S : Type} [Finite S] [Nontrivial S] (M : CoxeterMatrix S)
    (hfree : ∀ i j : S, i ≠ j → M i j = 0) :
    (∀ N : ℕ, ∃ p q : Vertex M, (N : ℕ∞) < (parabolicGraph M).edist p q) ∧
      FourPointHyperbolic (parabolicGraph M) := by
  classical
  obtain ⟨s₀, s₁, hsne⟩ := exists_pair_ne S
  let e := freeArtinEquiv M hfree
  let mkVertex : ∀ s : S, Vertex M := fun s =>
    ⟨standardParabolic M {s},
      by
        intro htop
        obtain ⟨t, hts⟩ := exists_ne s
        let χ : FreeGroup S →* Multiplicative ℤ :=
          FreeGroup.lift (fun u => if u = t then Multiplicative.ofAdd (1 : ℤ) else 1)
        have hmem : PresentedGroup.of t ∈ standardParabolic M {s} := by
          rw [htop]; trivial
        rw [standardParabolic_singleton] at hmem
        rcases hmem with ⟨k, hk⟩
        have h1 := congrArg (fun x => χ (e x)) hk
        rw [map_zpow, map_zpow, freeArtinEquiv_of, freeArtinEquiv_of] at h1
        have hχs : χ (FreeGroup.of s) = 1 := by simp [χ, hts.symm]
        have hχt : χ (FreeGroup.of t) = Multiplicative.ofAdd (1 : ℤ) := by simp [χ]
        rw [hχs, one_zpow, hχt] at h1
        exact absurd (Multiplicative.ofAdd.injective h1) (by decide),
      ⟨{s}, 1, Set.singleton_nonempty s,
        finite_restrictMatrix_singleton M s,
        irreducible_restrictMatrix_singleton M s,
        by ext x; simp⟩⟩
  have hpne : mkVertex s₀ ≠ mkVertex s₁ := by
    intro heq
    have hval : standardParabolic M {s₀} = standardParabolic M {s₁} := congrArg Subtype.val heq
    have hmem : PresentedGroup.of s₀ ∈ standardParabolic M {s₁} := by
      rw [← hval, standardParabolic_singleton]
      exact Subgroup.mem_zpowers _
    rw [standardParabolic_singleton] at hmem
    rcases hmem with ⟨k, hk⟩
    let χ : FreeGroup S →* Multiplicative ℤ :=
      FreeGroup.lift (fun u => if u = s₀ then Multiplicative.ofAdd (1 : ℤ) else 1)
    have h1 := congrArg (fun x => χ (e x)) hk
    rw [map_zpow, map_zpow, freeArtinEquiv_of, freeArtinEquiv_of] at h1
    have hχ1 : χ (FreeGroup.of s₁) = 1 := by simp [χ, hsne.symm]
    have hχ0 : χ (FreeGroup.of s₀) = Multiplicative.ofAdd (1 : ℤ) := by simp [χ]
    rw [hχ1, one_zpow, hχ0] at h1
    exact absurd (Multiplicative.ofAdd.injective h1) (by decide)
  refine edgeless_goal M (mkVertex s₀) (mkVertex s₁) hpne ?_
  refine no_adj_of_singleton_centralizer M ?_ ?_
  · intro p
    obtain ⟨_, T, g, hne, hfin, _, hP⟩ := p.property
    obtain ⟨s, rfl⟩ := free_vertex_singleton M hfree hne hfin
    exact ⟨s, g, by rw [hP, conj_standardParabolic_singleton]⟩
  · intro a₁ a₂ h hcomm
    have hc : Commute (e (h * PresentedGroup.of a₂ * h⁻¹)) (FreeGroup.of a₁) := by
      rw [← freeArtinEquiv_of M hfree a₁]
      exact (hcomm.map e.toMonoidHom).symm
    have hmem := freeGroup_commute_of_mem_zpowers a₁ _ _ le_rfl hc
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
    have hk' : (PresentedGroup.of a₁ : ArtinGroup M) ^ k = h * PresentedGroup.of a₂ * h⁻¹ := by
      apply e.injective
      rw [map_zpow, freeArtinEquiv_of, hk]
    have hexp := congrArg (totalExp M) hk'
    rw [map_zpow, totalExp_conj, totalExp_of, totalExp_of, ← ofAdd_zsmul] at hexp
    have hk1 : k = 1 := by
      simpa using Multiplicative.ofAdd.injective hexp
    subst hk1
    simpa using hk'.symm

/-! ### Section 4: Free-product reduced word lemmas in `Monoid.CoprodI` -/

private abbrev TwoGrp (A B : Type) : Bool → Type
  | false => A
  | true => B

private instance twoGrpGroup (A B : Type) [Group A] [Group B] :
    ∀ b : Bool, Group (TwoGrp A B b)
  | false => inferInstance
  | true => inferInstance

private instance twoGrpDecEq (A B : Type) [DecidableEq A] [DecidableEq B] :
    ∀ b : Bool, DecidableEq (TwoGrp A B b)
  | false => inferInstance
  | true => inferInstance

private lemma toWord_eq_of_prod {G : Bool → Type} [∀ b, Group (G b)] [∀ b, DecidableEq (G b)]
    {x : Monoid.CoprodI G} {w : Monoid.CoprodI.Word G} (h : w.prod = x) :
    Monoid.CoprodI.Word.equiv x = w := by
  rw [← h]
  exact Monoid.CoprodI.Word.equiv.apply_symm_apply w

private lemma toList_toWord_eq_of_prod {G : Bool → Type} [∀ b, Group (G b)] [∀ b, DecidableEq (G b)]
    {x : Monoid.CoprodI G} (l : List (Σ b, G b))
    (hne : ∀ p ∈ l, p.2 ≠ 1)
    (hch : l.IsChain (fun p q => p.1 ≠ q.1))
    (hprod : (l.map fun p => Monoid.CoprodI.of p.2).prod = x) :
    (Monoid.CoprodI.Word.equiv x).toList = l := by
  let w : Monoid.CoprodI.Word G := ⟨l, hne, hch⟩
  exact congrArg Monoid.CoprodI.Word.toList (toWord_eq_of_prod (w := w) hprod)

private lemma word_prod_of_cons_ne {G : Bool → Type} [∀ b, Group (G b)] [∀ b, DecidableEq (G b)]
    {i : Bool} {a : G i} (ha : a ≠ 1) {l : List (Σ b, G b)}
    (hne : ∀ p ∈ l, p.2 ≠ 1) (hch : l.IsChain (fun p q => p.1 ≠ q.1))
    (hhead : ∀ p ∈ l.head?, i ≠ p.1) :
    (Monoid.CoprodI.Word.equiv
      (Monoid.CoprodI.of a * (l.map fun p => Monoid.CoprodI.of p.2).prod)).toList =
      ⟨i, a⟩ :: l := by
  apply toList_toWord_eq_of_prod
  · intro p hp
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ha
    · exact hne p hp
  · exact hch.cons hhead
  · simp

private lemma word_prod_concat_ne {G : Bool → Type} [∀ b, Group (G b)] [∀ b, DecidableEq (G b)]
    {i : Bool} {a : G i} (ha : a ≠ 1) {l : List (Σ b, G b)}
    (hne : ∀ p ∈ l, p.2 ≠ 1) (hch : l.IsChain (fun p q => p.1 ≠ q.1))
    (hlast : ∀ p ∈ l.getLast?, p.1 ≠ i) :
    (Monoid.CoprodI.Word.equiv
      ((l.map fun p => Monoid.CoprodI.of p.2).prod * Monoid.CoprodI.of a)).toList =
      l ++ [⟨i, a⟩] := by
  apply toList_toWord_eq_of_prod
  · intro p hp
    rw [List.mem_append] at hp
    rcases hp with hp | hp
    · exact hne p hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ha
  · exact List.IsChain.append hch (List.isChain_singleton _) (by
      intro x hx y hy
      simp only [List.head?_cons, Option.mem_some_iff] at hy
      subst hy
      exact hlast x hx)
  · simp

private lemma coprodI_commute_of_mem_range {G : Bool → Type} [∀ b, Group (G b)]
    [∀ b, DecidableEq (G b)] {i : Bool} {a₀ : G i} (ha₀ : a₀ ≠ 1)
    {w : Monoid.CoprodI G} (hcomm : Commute (Monoid.CoprodI.of a₀) w) :
    w ∈ (Monoid.CoprodI.of (i := i)).range := by
  let W := Monoid.CoprodI.Word.equiv w
  have hW : W.prod = w := Monoid.CoprodI.Word.equiv.symm_apply_apply w
  have hprod : (W.toList.map fun p => Monoid.CoprodI.of p.2).prod = w := hW
  cases hL : W.toList with
  | nil =>
    rw [hL, List.map_nil, List.prod_nil] at hprod
    exact ⟨1, by rw [map_one, hprod]⟩
  | cons p rest =>
    have hp_ne : p.2 ≠ 1 := W.ne_one p (hL ▸ List.mem_cons_self)
    have hchL : (p :: rest).IsChain (fun x y => x.1 ≠ y.1) := hL ▸ W.chain_ne
    have hneL : ∀ x ∈ p :: rest, x.2 ≠ 1 := fun x hx => W.ne_one x (hL ▸ hx)
    cases rest with
    | nil =>
      rw [hL] at hprod
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
      by_cases hpi : p.1 = i
      · rcases p with ⟨j, x⟩
        dsimp only at hpi
        subst hpi
        exact ⟨x, hprod⟩
      · exfalso
        have hleft := word_prod_of_cons_ne (i := i) ha₀ hneL hchL (by
          intro y hy; simp only [List.head?_cons, Option.mem_some_iff] at hy; subst hy
          exact Ne.symm hpi)
        have hright := word_prod_concat_ne (i := i) ha₀ hneL hchL (by
          intro y hy; simp only [List.getLast?_singleton, Option.mem_some_iff] at hy; subst hy
          exact hpi)
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hleft hright
        rw [hprod] at hleft hright
        rw [hcomm.eq] at hleft
        have heq := hleft.symm.trans hright
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
        have h1 : i = p.1 := congrArg Sigma.fst heq.1
        exact hpi h1.symm
    | cons r rest' =>
      exfalso
      have hrest_ne : r :: rest' ≠ [] := List.cons_ne_nil r rest'
      let mid := (r :: rest').dropLast
      let q := (r :: rest').getLast hrest_ne
      have hsplit : mid ++ [q] = r :: rest' := List.dropLast_append_getLast hrest_ne
      have hLsplit : p :: (mid ++ [q]) = p :: r :: rest' := by rw [hsplit]
      have hprodL : (W.toList.map fun x => Monoid.CoprodI.of x.2).prod = w := hprod
      rw [hL, ← hsplit] at hprodL
      have hch_split : (p :: (mid ++ [q])).IsChain (fun x y => x.1 ≠ y.1) := by
        rw [hsplit]; exact hchL
      have hne_split : ∀ x ∈ p :: (mid ++ [q]), x.2 ≠ 1 := by
        rw [hsplit]; exact hneL
      have hch_tail : (mid ++ [q]).IsChain (fun x y => x.1 ≠ y.1) := hch_split.tail
      have hne_tail : ∀ x ∈ mid ++ [q], x.2 ≠ 1 :=
        fun x hx => hne_split x (List.mem_cons_of_mem p hx)
      have hch_init : (p :: mid).IsChain (fun x y => x.1 ≠ y.1) := by
        have h1 : ((p :: mid) ++ [q]).IsChain (fun x y => x.1 ≠ y.1) := by
          simpa using hch_split
        exact h1.left_of_append
      have hne_init : ∀ x ∈ p :: mid, x.2 ≠ 1 := by
        intro x hx
        have hx' : x ∈ (p :: mid) ++ [q] := List.mem_append_left _ hx
        simpa using hne_split x hx'
      have hhead_tail_ne : ∀ y ∈ (mid ++ [q]).head?, p.1 ≠ y.1 :=
        (List.isChain_cons.mp hch_split).1
      have hlast_init_ne : ∀ y ∈ (p :: mid).getLast?, y.1 ≠ q.1 := by
        have h1 : ((p :: mid) ++ [q]).IsChain (fun x y => x.1 ≠ y.1) := by
          simpa using hch_split
        have h2 := (List.isChain_append.mp h1).2.2
        intro y hy
        exact h2 y hy q (by simp)
      -- Compute reduced word of (of a₀ * w)
      have hleft_cases :
          (p.1 ≠ i ∧ (Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of a₀ * w)).toList =
            ⟨i, a₀⟩ :: p :: (mid ++ [q])) ∨
          (∃ (hp1 : p.1 = i),
            let a₁ : G i := hp1 ▸ p.2
            (a₀ * a₁ ≠ 1 ∧
              (Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of a₀ * w)).toList =
                ⟨i, a₀ * a₁⟩ :: (mid ++ [q])) ∨
            (a₀ * a₁ = 1 ∧
              (Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of a₀ * w)).toList = mid ++ [q])) := by
        by_cases hpi : p.1 = i
        · refine Or.inr ⟨hpi, ?_⟩
          rcases p with ⟨pj, pa⟩
          dsimp only at hpi
          subst hpi
          dsimp only
          by_cases hmul : a₀ * pa = 1
          · refine Or.inr ⟨hmul, ?_⟩
            apply toList_toWord_eq_of_prod _ hne_tail hch_tail
            rw [← hprodL, List.map_cons, List.prod_cons, ← mul_assoc, ← map_mul, hmul, map_one,
              one_mul]
          · refine Or.inl ⟨hmul, ?_⟩
            apply toList_toWord_eq_of_prod
            · intro x hx
              rw [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hmul
              · exact hne_tail x hx
            · exact hch_tail.cons hhead_tail_ne
            · rw [← hprodL, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
                ← mul_assoc, ← map_mul]
        · refine Or.inl ⟨hpi, ?_⟩
          rw [← hprodL]
          exact word_prod_of_cons_ne ha₀ hne_split hch_split (by
            intro y hy; simp only [List.head?_cons, Option.mem_some_iff] at hy; subst hy
            exact Ne.symm hpi)
      -- Compute reduced word of (w * of a₀)
      have hright_cases :
          (q.1 ≠ i ∧ (Monoid.CoprodI.Word.equiv (w * Monoid.CoprodI.of a₀)).toList =
            (p :: (mid ++ [q])) ++ [⟨i, a₀⟩]) ∨
          (∃ (hq1 : q.1 = i),
            let a₂ : G i := hq1 ▸ q.2
            (a₂ * a₀ ≠ 1 ∧
              (Monoid.CoprodI.Word.equiv (w * Monoid.CoprodI.of a₀)).toList =
                (p :: mid) ++ [⟨i, a₂ * a₀⟩]) ∨
            (a₂ * a₀ = 1 ∧
              (Monoid.CoprodI.Word.equiv (w * Monoid.CoprodI.of a₀)).toList = p :: mid)) := by
        by_cases hqi : q.1 = i
        · refine Or.inr ⟨hqi, ?_⟩
          rcases q with ⟨qj, qa⟩
          dsimp only at hqi
          subst hqi
          dsimp only
          by_cases hmul : qa * a₀ = 1
          · refine Or.inr ⟨hmul, ?_⟩
            apply toList_toWord_eq_of_prod _ hne_init hch_init
            rw [← hprodL]
            simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons,
              List.prod_append, List.prod_nil, mul_one, mul_assoc]
            rw [← map_mul, hmul, map_one, mul_one]
          · refine Or.inl ⟨hmul, ?_⟩
            apply toList_toWord_eq_of_prod
            · intro x hx
              rw [List.mem_append] at hx
              rcases hx with hx | hx
              · exact hne_init x hx
              · simp only [List.mem_singleton] at hx; subst hx; exact hmul
            · exact List.IsChain.append hch_init (List.isChain_singleton _) (by
                intro x hx y hy
                simp only [List.head?_cons, Option.mem_some_iff] at hy; subst hy
                exact hlast_init_ne x hx)
            · rw [← hprodL]
              simp only [List.map_cons, List.map_append, List.map_nil, List.prod_cons,
                List.prod_append, List.prod_nil, mul_one, mul_assoc]
              rw [← map_mul]
        · refine Or.inl ⟨hqi, ?_⟩
          rw [← hprodL]
          exact word_prod_concat_ne ha₀ hne_split hch_split (by
            intro y hy
            have hgl : (p :: (mid ++ [q])).getLast? = some q := by
              rw [← List.cons_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil q [])]
              rfl
            rw [hgl, Option.mem_some_iff] at hy
            subst hy
            exact hqi)
      have hcomm_word :
          (Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of a₀ * w)).toList =
            (Monoid.CoprodI.Word.equiv (w * Monoid.CoprodI.of a₀)).toList := by
        rw [hcomm.eq]
      rcases hleft_cases with ⟨hpne, hl⟩ | ⟨hp1, ⟨hm1, hl⟩ | ⟨hm1, hl⟩⟩ <;>
      rcases hright_cases with ⟨hqne, hr⟩ | ⟨hq1, ⟨hm2, hr⟩ | ⟨hm2, hr⟩⟩
      · rw [hl, hr] at hcomm_word
        simp only [List.cons_append, List.cons.injEq] at hcomm_word
        exact hpne (congrArg Sigma.fst hcomm_word.1).symm
      · rw [hl, hr] at hcomm_word
        have hlen := congrArg List.length hcomm_word
        simp at hlen
      · rw [hl, hr] at hcomm_word
        have hlen := congrArg List.length hcomm_word
        simp at hlen
        omega
      · rw [hl, hr] at hcomm_word
        have hlen := congrArg List.length hcomm_word
        simp at hlen
      · rcases p with ⟨pj, pa⟩
        dsimp only at hp1
        subst hp1
        rw [hl, hr] at hcomm_word
        simp only [List.cons_append, List.cons.injEq] at hcomm_word
        have hpa : a₀ * pa = pa := by
          have := hcomm_word.1
          simpa using this
        exact ha₀ (mul_right_cancel (b := pa) (by simpa using hpa))
      · rw [hl, hr] at hcomm_word
        have hlen := congrArg List.length hcomm_word
        simp at hlen
      · rw [hl, hr] at hcomm_word
        have hlen := congrArg List.length hcomm_word
        simp at hlen
      · rw [hl, hr] at hcomm_word
        have hlen := congrArg List.length hcomm_word
        simp at hlen
      · rw [hl, hr] at hcomm_word
        have hhd := congrArg List.head? hcomm_word
        have hne_tail_nil : mid ++ [q] ≠ [] := by simp
        rw [List.head?_eq_some_head hne_tail_nil, List.head?_cons, Option.some.injEq] at hhd
        have h1 : p.1 ≠ ((mid ++ [q]).head hne_tail_nil).1 :=
          hhead_tail_ne _ (by rw [List.head?_eq_some_head hne_tail_nil]; rfl)
        rw [hhd] at h1
        exact h1 rfl

private lemma coprodI_length_of_mul_le {G : Bool → Type} [∀ b, Group (G b)]
    [∀ b, DecidableEq (G b)] {i : Bool} (a : G i) (w : Monoid.CoprodI G) :
    (Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of a * w)).toList.length ≤
      (Monoid.CoprodI.Word.equiv w).toList.length + 1 := by
  let W := Monoid.CoprodI.Word.equiv w
  have hW : (W.toList.map fun p => Monoid.CoprodI.of p.2).prod = w :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply w
  by_cases ha : a = 1
  · subst ha; simp
  cases hL : W.toList with
  | nil =>
    have hw1 : w = 1 := by
      rw [← hW, hL]; simp
    rw [hw1, mul_one]
    have h1 := word_prod_of_cons_ne (G := G) (i := i) ha (l := []) (by simp) List.isChain_nil (by simp)
    simp only [List.map_nil, List.prod_nil, mul_one] at h1
    rw [h1]; simp
  | cons p rest =>
    have hch : (p :: rest).IsChain (fun x y => x.1 ≠ y.1) := hL ▸ W.chain_ne
    have hne : ∀ x ∈ p :: rest, x.2 ≠ 1 := fun x hx => W.ne_one x (hL ▸ hx)
    rw [hL] at hW
    by_cases hpi : p.1 = i
    · rcases p with ⟨pj, pa⟩
      dsimp only at hpi
      subst hpi
      by_cases hmul : a * pa = 1
      · have heq : (Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of a * w)).toList = rest := by
          apply toList_toWord_eq_of_prod _ (fun x hx => hne x (List.mem_cons_of_mem _ hx)) hch.tail
          rw [← hW, List.map_cons, List.prod_cons, ← mul_assoc, ← map_mul, hmul, map_one, one_mul]
        rw [heq]; simp; omega
      · have heq : (Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of a * w)).toList =
            ⟨pj, a * pa⟩ :: rest := by
          apply toList_toWord_eq_of_prod
          · intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hmul
            · exact hne x (List.mem_cons_of_mem _ hx)
          · exact hch.tail.cons (List.isChain_cons.mp hch).1
          · rw [← hW, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
              ← mul_assoc, ← map_mul]
        rw [heq]; simp
    · have heq := word_prod_of_cons_ne (i := i) ha hne hch (by
        intro y hy; simp only [List.head?_cons, Option.mem_some_iff] at hy; subst hy
        exact Ne.symm hpi)
      rw [hW] at heq
      rw [heq]; simp

private lemma coprodI_length_of_mul_le_of_head_eq {G : Bool → Type} [∀ b, Group (G b)]
    [∀ b, DecidableEq (G b)] {i : Bool} (a : G i) (w : Monoid.CoprodI G)
    (hne : (Monoid.CoprodI.Word.equiv w).toList ≠ [])
    (hhd : ((Monoid.CoprodI.Word.equiv w).toList.head hne).1 = i) :
    (Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of a * w)).toList.length ≤
      (Monoid.CoprodI.Word.equiv w).toList.length := by
  let W := Monoid.CoprodI.Word.equiv w
  have hW : (W.toList.map fun p => Monoid.CoprodI.of p.2).prod = w :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply w
  cases hL : W.toList with
  | nil => exact False.elim (hne hL)
  | cons p rest =>
    have hch : (p :: rest).IsChain (fun x y => x.1 ≠ y.1) := hL ▸ W.chain_ne
    have hneL : ∀ x ∈ p :: rest, x.2 ≠ 1 := fun x hx => W.ne_one x (hL ▸ hx)
    have hpi : p.1 = i := by
      have : (W.toList.head hne) = p := by
        simp [W, hL]
      rw [← this]; exact hhd
    rw [hL] at hW
    rcases p with ⟨pj, pa⟩
    dsimp only at hpi
    subst hpi
    by_cases hmul : a * pa = 1
    · have heq : (Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of a * w)).toList = rest := by
        apply toList_toWord_eq_of_prod _ (fun x hx => hneL x (List.mem_cons_of_mem _ hx)) hch.tail
        rw [← hW, List.map_cons, List.prod_cons, ← mul_assoc, ← map_mul, hmul, map_one, one_mul]
      rw [heq]; simp
    · have heq : (Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of a * w)).toList =
          ⟨pj, a * pa⟩ :: rest := by
        apply toList_toWord_eq_of_prod
        · intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hmul
          · exact hneL x (List.mem_cons_of_mem _ hx)
        · exact hch.tail.cons (List.isChain_cons.mp hch).1
        · rw [← hW, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
            ← mul_assoc, ← map_mul]
      rw [heq]; simp

private lemma coprodI_length_mul_of_le {G : Bool → Type} [∀ b, Group (G b)]
    [∀ b, DecidableEq (G b)] {i : Bool} (a : G i) (w : Monoid.CoprodI G) :
    (Monoid.CoprodI.Word.equiv (w * Monoid.CoprodI.of a)).toList.length ≤
      (Monoid.CoprodI.Word.equiv w).toList.length + 1 := by
  let W := Monoid.CoprodI.Word.equiv w
  have hW : (W.toList.map fun p => Monoid.CoprodI.of p.2).prod = w :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply w
  by_cases ha : a = 1
  · subst ha; simp
  by_cases hnil : W.toList = []
  · have hw1 : w = 1 := by rw [← hW, hnil]; simp
    rw [hw1, one_mul]
    have h1 := word_prod_concat_ne (G := G) (i := i) ha (l := []) (by simp) List.isChain_nil (by simp)
    simp only [List.map_nil, List.prod_nil, one_mul, List.nil_append] at h1
    rw [h1]; simp
  · let init := W.toList.dropLast
    let q := W.toList.getLast hnil
    have hsplit : init ++ [q] = W.toList := List.dropLast_append_getLast hnil
    have hch : (init ++ [q]).IsChain (fun x y => x.1 ≠ y.1) := hsplit.symm ▸ W.chain_ne
    have hneL : ∀ x ∈ init ++ [q], x.2 ≠ 1 := fun x hx => W.ne_one x (hsplit ▸ hx)
    rw [← hsplit] at hW
    by_cases hqi : q.1 = i
    · rcases q with ⟨qj, qa⟩
      dsimp only at hqi
      subst hqi
      by_cases hmul : qa * a = 1
      · have heq : (Monoid.CoprodI.Word.equiv (w * Monoid.CoprodI.of a)).toList = init := by
          apply toList_toWord_eq_of_prod _ (fun x hx => hneL x (List.mem_append_left _ hx))
            hch.left_of_append
          rw [← hW]
          simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
            mul_assoc]
          rw [← map_mul, hmul, map_one, mul_one]
        rw [heq, ← hsplit]; simp; omega
      · have heq : (Monoid.CoprodI.Word.equiv (w * Monoid.CoprodI.of a)).toList =
            init ++ [⟨qj, qa * a⟩] := by
          apply toList_toWord_eq_of_prod
          · intro x hx
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · exact hneL x (List.mem_append_left _ hx)
            · simp only [List.mem_singleton] at hx; subst hx; exact hmul
          · exact List.IsChain.append hch.left_of_append (List.isChain_singleton _) (by
              intro x hx y hy
              simp only [List.head?_cons, Option.mem_some_iff] at hy; subst hy
              exact (List.isChain_append.mp hch).2.2 x hx ⟨qj, qa⟩ (by simp))
          · rw [← hW]
            simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
              mul_assoc, ← map_mul]
        rw [heq, ← hsplit]; simp
    · have heq := word_prod_concat_ne (i := i) ha hneL hch (by
        intro y hy
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil q []),
          List.getLast?_singleton, Option.mem_some_iff] at hy
        subst hy
        exact hqi)
      rw [hW] at heq
      rw [heq, ← hsplit]; simp

private lemma coprodI_length_mul_of_le_of_last_eq {G : Bool → Type} [∀ b, Group (G b)]
    [∀ b, DecidableEq (G b)] {i : Bool} (a : G i) (w : Monoid.CoprodI G)
    (hne : (Monoid.CoprodI.Word.equiv w).toList ≠ [])
    (hlast : ((Monoid.CoprodI.Word.equiv w).toList.getLast hne).1 = i) :
    (Monoid.CoprodI.Word.equiv (w * Monoid.CoprodI.of a)).toList.length ≤
      (Monoid.CoprodI.Word.equiv w).toList.length := by
  let W := Monoid.CoprodI.Word.equiv w
  have hW : (W.toList.map fun p => Monoid.CoprodI.of p.2).prod = w :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply w
  let init := W.toList.dropLast
  let q := W.toList.getLast hne
  have hsplit : init ++ [q] = W.toList := List.dropLast_append_getLast hne
  have hch : (init ++ [q]).IsChain (fun x y => x.1 ≠ y.1) := hsplit.symm ▸ W.chain_ne
  have hneL : ∀ x ∈ init ++ [q], x.2 ≠ 1 := fun x hx => W.ne_one x (hsplit ▸ hx)
  have hqi : q.1 = i := hlast
  rw [← hsplit] at hW
  rcases q with ⟨qj, qa⟩
  dsimp only at hqi
  subst hqi
  by_cases hmul : qa * a = 1
  · have heq : (Monoid.CoprodI.Word.equiv (w * Monoid.CoprodI.of a)).toList = init := by
      apply toList_toWord_eq_of_prod _ (fun x hx => hneL x (List.mem_append_left _ hx))
        hch.left_of_append
      rw [← hW]
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        mul_assoc, ← map_mul, hmul, map_one, mul_one]
    rw [heq, ← hsplit]; simp
  · have heq : (Monoid.CoprodI.Word.equiv (w * Monoid.CoprodI.of a)).toList =
        init ++ [⟨qj, qa * a⟩] := by
      apply toList_toWord_eq_of_prod
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · exact hneL x (List.mem_append_left _ hx)
        · simp only [List.mem_singleton] at hx; subst hx; exact hmul
      · exact List.IsChain.append hch.left_of_append (List.isChain_singleton _) (by
          intro x hx y hy
          simp only [List.head?_cons, Option.mem_some_iff] at hy; subst hy
          exact (List.isChain_append.mp hch).2.2 x hx ⟨qj, qa⟩ (by simp))
      · rw [← hW]
        simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
          mul_assoc, ← map_mul]
    rw [heq, ← hsplit]; simp

private lemma coprodI_toList_inv {G : Bool → Type} [∀ b, Group (G b)] [∀ b, DecidableEq (G b)]
    (w : Monoid.CoprodI G) :
    (Monoid.CoprodI.Word.equiv w⁻¹).toList =
      ((Monoid.CoprodI.Word.equiv w).toList.map fun p => (⟨p.1, p.2⁻¹⟩ : Σ b, G b)).reverse := by
  let W := Monoid.CoprodI.Word.equiv w
  have hW : (W.toList.map fun p => Monoid.CoprodI.of p.2).prod = w :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply w
  apply toList_toWord_eq_of_prod
  · intro x hx
    rw [List.mem_reverse, List.mem_map] at hx
    rcases hx with ⟨p, hp, rfl⟩
    exact inv_ne_one.mpr (W.ne_one p hp)
  · rw [List.isChain_reverse]
    have hmap : (W.toList.map fun p : Σ b, G b => (⟨p.1, p.2⁻¹⟩ : Σ b, G b)).IsChain
        (fun x y => y.1 ≠ x.1) := by
      rw [List.isChain_map]
      exact W.chain_ne.imp (fun _ _ h => Ne.symm h)
    exact hmap
  · have hprod_inv : ∀ l : List (Σ b, G b),
        (l.map fun p => Monoid.CoprodI.of p.2).prod⁻¹ =
          ((l.map fun p => Monoid.CoprodI.of p.2⁻¹).reverse).prod := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp [ih, mul_inv_rev, map_inv]
    conv_rhs => rw [← hW]
    rw [hprod_inv W.toList]
    simp only [List.map_reverse, List.map_map, Function.comp_def, map_inv]
    rfl

private lemma coprodI_commute_len2_true_false {G : Bool → Type} [∀ b, Group (G b)]
    [∀ b, DecidableEq (G b)] {b₀ : G true} {a₀ : G false} (hb₀ : b₀ ≠ 1) (ha₀ : a₀ ≠ 1) :
    ∀ (n : ℕ) (w : Monoid.CoprodI G),
      (Monoid.CoprodI.Word.equiv w).toList.length ≤ n →
      (∀ hne : (Monoid.CoprodI.Word.equiv w).toList ≠ [],
        ((Monoid.CoprodI.Word.equiv w).toList.head hne).1 = true ∧
        ((Monoid.CoprodI.Word.equiv w).toList.getLast hne).1 = false) →
      Commute (Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀) w →
      w ∈ Subgroup.zpowers (Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀) := by
  intro n
  induction n with
  | zero =>
    intro w hlen _ _
    have hnil : (Monoid.CoprodI.Word.equiv w).toList = [] :=
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    have hw1 : w = 1 := by
      have hW := Monoid.CoprodI.Word.equiv.symm_apply_apply w
      change ((Monoid.CoprodI.Word.equiv w).toList.map fun p => Monoid.CoprodI.of p.2).prod = w at hW
      rw [hnil] at hW
      simpa using hW.symm
    rw [hw1]
    exact one_mem _
  | succ n ih =>
    intro w hlen htf hcomm
    let W := Monoid.CoprodI.Word.equiv w
    have hW : (W.toList.map fun p => Monoid.CoprodI.of p.2).prod = w :=
      Monoid.CoprodI.Word.equiv.symm_apply_apply w
    cases hL : W.toList with
    | nil =>
      rw [hL] at hW
      have hw1 : w = 1 := by simpa using hW.symm
      rw [hw1]
      exact one_mem _
    | cons p₁ rest =>
      have hneL : W.toList ≠ [] := by rw [hL]; exact List.cons_ne_nil _ _
      obtain ⟨hhd, hlast⟩ := htf hneL
      have hp1 : p₁.1 = true := by
        simpa [W, hL] using hhd
      cases rest with
      | nil =>
        have hlast1 : p₁.1 = false := by simpa [W, hL] using hlast
        rw [hp1] at hlast1
        exact absurd hlast1 (by decide)
      | cons p₂ tail =>
        have hchL : (p₁ :: p₂ :: tail).IsChain (fun x y => x.1 ≠ y.1) := hL ▸ W.chain_ne
        have hneAll : ∀ x ∈ p₁ :: p₂ :: tail, x.2 ≠ 1 := fun x hx => W.ne_one x (hL ▸ hx)
        have hp2 : p₂.1 = false := by
          have h12 : p₁.1 ≠ p₂.1 := (List.isChain_cons_cons.mp hchL).1
          rw [hp1] at h12
          cases hp2b : p₂.1
          · rfl
          · exact False.elim (h12 hp2b.symm)
        have hlast_eq : (p₁ :: p₂ :: tail).getLast (List.cons_ne_nil _ _) =
            W.toList.getLast hneL := by
          simp [W, hL]
        have hleft_word :
            (Monoid.CoprodI.Word.equiv
              ((Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀) * w)).toList =
              ⟨true, b₀⟩ :: ⟨false, a₀⟩ :: p₁ :: p₂ :: tail := by
          apply toList_toWord_eq_of_prod
          · intro x hx
            rw [List.mem_cons, List.mem_cons] at hx
            rcases hx with rfl | rfl | hx
            · exact hb₀
            · exact ha₀
            · exact hneAll x hx
          · refine List.isChain_cons_cons.mpr ⟨by simp, ?_⟩
            exact hchL.cons (by
              intro y hy
              simp only [List.head?_cons, Option.mem_some_iff] at hy
              subst hy
              simp [hp1])
          · rw [← hW, hL]
            simp [mul_assoc]
        have hright_word :
            (Monoid.CoprodI.Word.equiv
              (w * (Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀))).toList =
              (p₁ :: p₂ :: tail) ++ [⟨true, b₀⟩, ⟨false, a₀⟩] := by
          apply toList_toWord_eq_of_prod
          · intro x hx
            rw [List.mem_append] at hx
            rcases hx with hx | hx
            · exact hneAll x hx
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact hb₀
              · exact ha₀
          · refine List.IsChain.append hchL (List.isChain_cons_cons.mpr ⟨by simp, List.isChain_singleton _⟩) ?_
            intro x hx y hy
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hx
            simp only [List.head?_cons, Option.mem_some_iff] at hy
            subst hx; subst hy
            rw [hlast_eq]
            change (W.toList.getLast hneL).1 ≠ true
            rw [hlast]
            decide
          · rw [← hW, hL]
            simp [mul_assoc]
        have heq : ⟨true, b₀⟩ :: ⟨false, a₀⟩ :: p₁ :: p₂ :: tail =
            (p₁ :: p₂ :: tail) ++ [⟨true, b₀⟩, ⟨false, a₀⟩] := by
          rw [← hleft_word, ← hright_word, hcomm.eq]
        simp only [List.cons_append, List.cons.injEq] at heq
        rcases heq with ⟨hp1_eq, hp2_eq, _⟩
        let u := Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀
        let w' := (tail.map fun p => Monoid.CoprodI.of p.2).prod
        have hw_eq : w = u * w' := by
          rw [← hW, hL, ← hp1_eq, ← hp2_eq]
          simp [u, w', mul_assoc]
        have hW'_list : (Monoid.CoprodI.Word.equiv w').toList = tail := by
          apply toList_toWord_eq_of_prod
          · intro x hx
            exact hneAll x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
          · exact hchL.tail.tail
          · rfl
        have hlen' : (Monoid.CoprodI.Word.equiv w').toList.length ≤ n := by
          rw [hW'_list]
          change W.toList.length ≤ n + 1 at hlen
          rw [hL] at hlen
          simp only [List.length_cons] at hlen
          omega
        have htf' : ∀ hne' : (Monoid.CoprodI.Word.equiv w').toList ≠ [],
            ((Monoid.CoprodI.Word.equiv w').toList.head hne').1 = true ∧
            ((Monoid.CoprodI.Word.equiv w').toList.getLast hne').1 = false := by
          intro hne'
          have htail_ne : tail ≠ [] := by rwa [← hW'_list]
          constructor
          · have h2hd : p₂.1 ≠ (tail.head htail_ne).1 :=
              (List.isChain_cons.mp hchL.tail).1 _ (by rw [List.head?_eq_some_head htail_ne]; rfl)
            rw [hp2] at h2hd
            have h1 : ((Monoid.CoprodI.Word.equiv w').toList.head hne').1 = (tail.head htail_ne).1 := by
              congr 1; simp [hW'_list]
            rw [h1]
            cases htb : (tail.head htail_ne).1
            · exact False.elim (h2hd htb.symm)
            · rfl
          · have hgl1 : (Monoid.CoprodI.Word.equiv w').toList.getLast hne' = tail.getLast htail_ne := by
              simp [hW'_list]
            have hgl2 : (p₁ :: p₂ :: tail).getLast (List.cons_ne_nil _ _) = tail.getLast htail_ne := by
              rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons htail_ne]
            rw [hgl1, ← hgl2, hlast_eq]
            exact hlast
        have hcomm' : Commute u w' := by
          have hw'_eq : w' = u⁻¹ * w := by rw [hw_eq, inv_mul_cancel_left]
          rw [hw'_eq]
          exact (Commute.refl u).inv_right.mul_right hcomm
        have hmem' := ih w' hlen' htf' hcomm'
        rw [hw_eq]
        exact Subgroup.mul_mem _ (Subgroup.mem_zpowers u) hmem'

private lemma coprodI_commute_len2_mem_zpowers {G : Bool → Type} [∀ b, Group (G b)]
    [∀ b, DecidableEq (G b)] {b₀ : G true} {a₀ : G false} (hb₀ : b₀ ≠ 1) (ha₀ : a₀ ≠ 1)
    {w : Monoid.CoprodI G}
    (hcomm : Commute (Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀) w) :
    w ∈ Subgroup.zpowers (Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀) := by
  let W := Monoid.CoprodI.Word.equiv w
  have hW : (W.toList.map fun p => Monoid.CoprodI.of p.2).prod = w :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply w
  by_cases hnil : W.toList = []
  · have hw1 : w = 1 := by rw [← hW, hnil]; simp
    rw [hw1]; exact one_mem _
  · cases hhd : (W.toList.head hnil).1 <;> cases hlast : (W.toList.getLast hnil).1
    · exfalso
      -- Starts with false, ends with false: |w * u| = |L| + 2, |u * w| <= |L| + 1
      have hright_word :
          (Monoid.CoprodI.Word.equiv
            (w * (Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀))).toList =
            W.toList ++ [⟨true, b₀⟩, ⟨false, a₀⟩] := by
        apply toList_toWord_eq_of_prod
        · intro x hx
          rw [List.mem_append] at hx
          rcases hx with hx | hx
          · exact W.ne_one x hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hb₀
            · exact ha₀
        · refine List.IsChain.append W.chain_ne
            (List.isChain_cons_cons.mpr ⟨by simp, List.isChain_singleton _⟩) ?_
          intro x hx y hy
          rw [List.getLast?_eq_some_getLast hnil, Option.mem_some_iff] at hx
          simp only [List.head?_cons, Option.mem_some_iff] at hy
          subst hx; subst hy
          simp [hlast]
        · rw [← hW]; simp
      have hlen_right :
          (Monoid.CoprodI.Word.equiv
            (w * (Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀))).toList.length =
            W.toList.length + 2 := by
        rw [hright_word]; simp
      have hlen_left1 :
          (Monoid.CoprodI.Word.equiv (Monoid.CoprodI.of a₀ * w)).toList.length ≤
            W.toList.length :=
        coprodI_length_of_mul_le_of_head_eq a₀ w hnil hhd
      have hlen_left2 :
          (Monoid.CoprodI.Word.equiv
            ((Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀) * w)).toList.length ≤
            W.toList.length + 1 := by
        rw [mul_assoc]
        exact (coprodI_length_of_mul_le b₀ (Monoid.CoprodI.of a₀ * w)).trans
          (Nat.add_le_add_right hlen_left1 1)
      rw [hcomm.eq, hlen_right] at hlen_left2
      omega
    · -- Starts with false, ends with true: apply true_false lemma to w⁻¹
      have hmem_inv : w⁻¹ ∈ Subgroup.zpowers (Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀) := by
        apply coprodI_commute_len2_true_false hb₀ ha₀ _ w⁻¹ le_rfl
        · intro hne_inv
          have hinv_list := coprodI_toList_inv w
          have hne_map : (W.toList.map fun p => (⟨p.1, p.2⁻¹⟩ : Σ b, G b)) ≠ [] := by
            simp [hnil]
          constructor
          · have h1 : (Monoid.CoprodI.Word.equiv w⁻¹).toList.head hne_inv =
                ((W.toList.map fun p => (⟨p.1, p.2⁻¹⟩ : Σ b, G b)).reverse).head (by simp [hnil]) := by
              simp [hinv_list, W]
            rw [h1, List.head_reverse]
            have hgl : ((W.toList.map fun p => (⟨p.1, p.2⁻¹⟩ : Σ b, G b)).getLast hne_map).1 =
                (W.toList.getLast hnil).1 := by
              rw [List.getLast_map]
            rw [hgl, hlast]
          · have h1 : (Monoid.CoprodI.Word.equiv w⁻¹).toList.getLast hne_inv =
                ((W.toList.map fun p => (⟨p.1, p.2⁻¹⟩ : Σ b, G b)).reverse).getLast (by simp [hnil]) := by
              simp [hinv_list, W]
            rw [h1, List.getLast_reverse]
            have hhd' : ((W.toList.map fun p => (⟨p.1, p.2⁻¹⟩ : Σ b, G b)).head hne_map).1 =
                (W.toList.head hnil).1 := by
              rw [List.head_map]
            rw [hhd', hhd]
        · exact hcomm.inv_right
      exact (Subgroup.inv_mem_iff _).mp hmem_inv
    · -- Starts with true, ends with false
      exact coprodI_commute_len2_true_false hb₀ ha₀ _ w le_rfl (fun _ => ⟨hhd, hlast⟩) hcomm
    · exfalso
      -- Starts with true, ends with true: |u * w| = |L| + 2, |w * u| <= |L| + 1
      have hleft_word :
          (Monoid.CoprodI.Word.equiv
            ((Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀) * w)).toList =
            ⟨true, b₀⟩ :: ⟨false, a₀⟩ :: W.toList := by
        apply toList_toWord_eq_of_prod
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | rfl | hx
          · exact hb₀
          · exact ha₀
          · exact W.ne_one x hx
        · refine List.isChain_cons_cons.mpr ⟨by simp, ?_⟩
          exact W.chain_ne.cons (by
            intro y hy
            rw [List.head?_eq_some_head hnil, Option.mem_some_iff] at hy
            subst hy
            simp [hhd])
        · rw [← hW]; simp [mul_assoc]
      have hlen_left :
          (Monoid.CoprodI.Word.equiv
            ((Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀) * w)).toList.length =
            W.toList.length + 2 := by
        rw [hleft_word]; simp
      have hlen_right1 :
          (Monoid.CoprodI.Word.equiv (w * Monoid.CoprodI.of b₀)).toList.length ≤
            W.toList.length :=
        coprodI_length_mul_of_le_of_last_eq b₀ w hnil hlast
      have hlen_right2 :
          (Monoid.CoprodI.Word.equiv
            (w * (Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀))).toList.length ≤
            W.toList.length + 1 := by
        rw [← mul_assoc]
        exact (coprodI_length_mul_of_le a₀ (w * Monoid.CoprodI.of b₀)).trans
          (Nat.add_le_add_right hlen_right1 1)
      rw [← hcomm.eq, hlen_left] at hlen_right2
      omega

private lemma coprodI_conj_single_len2 {G : Bool → Type} [∀ b, Group (G b)]
    [∀ b, DecidableEq (G b)] {i : Bool} {x : G i} (hx : x ≠ 1)
    (v : Monoid.CoprodI.Word G) (hv : v.toList.length = 2) :
    let C := Monoid.CoprodI.Word.equiv
      (Monoid.CoprodI.of x * v.prod * (Monoid.CoprodI.of x)⁻¹)
    C.toList.length = 2 ∨
      (3 ≤ C.toList.length ∧
       ∃ hC : C.toList ≠ [],
         (C.toList.head hC).1 = i ∧ (C.toList.getLast hC).1 = i) := by
  intro C
  rcases hL : v.toList with _ | ⟨p, _ | ⟨q, _ | _⟩⟩
  · simp [hL] at hv
  · simp [hL] at hv
  · have hp_ne : p.2 ≠ 1 := v.ne_one p (hL ▸ List.mem_cons_self)
    have hq_ne : q.2 ≠ 1 := v.ne_one q (hL ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hch_pq : ([p, q] : List (Σ b, G b)).IsChain (fun l l' => l.1 ≠ l'.1) := hL ▸ v.chain_ne
    have hpq : p.1 ≠ q.1 := (List.isChain_cons_cons.mp hch_pq).1
    have hvprod : v.prod = Monoid.CoprodI.of p.2 * Monoid.CoprodI.of q.2 := by
      change (v.toList.map fun a => Monoid.CoprodI.of a.2).prod = _
      rw [hL]; simp
    have hinv_x : (Monoid.CoprodI.of x)⁻¹ = Monoid.CoprodI.of x⁻¹ := (map_inv _ _).symm
    have hx_inv : x⁻¹ ≠ 1 := inv_ne_one.mpr hx
    by_cases hpi : p.1 = i
    · have hqi : q.1 ≠ i := fun h => hpq (hpi.trans h.symm)
      rcases p with ⟨pj, pa⟩
      dsimp only at hpi hp_ne hpq hvprod
      subst hpi
      by_cases hmul : x * pa = 1
      · refine Or.inl ?_
        have hClist : C.toList = [q, ⟨pj, x⁻¹⟩] := by
          apply toList_toWord_eq_of_prod
          · intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact hq_ne
            · exact hx_inv
          · exact List.isChain_cons_cons.mpr ⟨hqi, List.isChain_singleton _⟩
          · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
            rw [hvprod, hinv_x, ← mul_assoc, ← map_mul, hmul, map_one, one_mul]
        rw [hClist]; rfl
      · refine Or.inr ?_
        have hClist : C.toList = [⟨pj, x * pa⟩, q, ⟨pj, x⁻¹⟩] := by
          apply toList_toWord_eq_of_prod
          · intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl
            · exact hmul
            · exact hq_ne
            · exact hx_inv
          · exact List.isChain_cons_cons.mpr ⟨Ne.symm hqi,
              List.isChain_cons_cons.mpr ⟨hqi, List.isChain_singleton _⟩⟩
          · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
            rw [hvprod, hinv_x, map_mul]
            group
        refine ⟨by rw [hClist]; simp, by rw [hClist]; simp, ?_, ?_⟩
        · simp [hClist]
        · simp [hClist]
    · have hqi : q.1 = i := by
        cases h1 : p.1 <;> cases h2 : q.1 <;> cases i <;> simp_all
      rcases q with ⟨qj, qa⟩
      dsimp only at hqi hq_ne hpq hvprod
      subst hqi
      by_cases hmul : qa * x⁻¹ = 1
      · refine Or.inl ?_
        have hClist : C.toList = [⟨qj, x⟩, p] := by
          apply toList_toWord_eq_of_prod
          · intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl
            · exact hx
            · exact hp_ne
          · exact List.isChain_cons_cons.mpr ⟨Ne.symm hpi, List.isChain_singleton _⟩
          · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
            rw [hvprod, hinv_x, mul_assoc, mul_assoc, ← map_mul, hmul, map_one, mul_one]
        rw [hClist]; rfl
      · refine Or.inr ?_
        have hClist : C.toList = [⟨qj, x⟩, p, ⟨qj, qa * x⁻¹⟩] := by
          apply toList_toWord_eq_of_prod
          · intro y hy
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            rcases hy with rfl | rfl | rfl
            · exact hx
            · exact hp_ne
            · exact hmul
          · exact List.isChain_cons_cons.mpr ⟨Ne.symm hpi,
              List.isChain_cons_cons.mpr ⟨hpi, List.isChain_singleton _⟩⟩
          · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
            rw [hvprod, hinv_x, map_mul]
            group
        refine ⟨by rw [hClist]; simp, by rw [hClist]; simp, ?_, ?_⟩
        · simp [hClist]
        · simp [hClist]
  · simp [hL] at hv

private lemma coprodI_conj_len2_shape {G : Bool → Type} [∀ b, Group (G b)]
    [∀ b, DecidableEq (G b)]
    (W : Monoid.CoprodI.Word G) (v : Monoid.CoprodI.Word G) (hv : v.toList.length = 2) :
    let C := Monoid.CoprodI.Word.equiv (W.prod * v.prod * W.prod⁻¹)
    C.toList.length = 2 ∨
      (3 ≤ C.toList.length ∧
       ∃ (hW : W.toList ≠ []) (hC : C.toList ≠ []),
         (C.toList.head hC).1 = (W.toList.head hW).1 ∧
         (C.toList.getLast hC).1 = (W.toList.head hW).1) := by
  induction W using Monoid.CoprodI.Word.consRecOn with
  | empty =>
    refine Or.inl ?_
    simp only [Monoid.CoprodI.Word.prod_empty, one_mul, inv_one, mul_one]
    rw [toWord_eq_of_prod rfl]
    exact hv
  | cons i x tail hfst hx ih =>
    let v' := Monoid.CoprodI.Word.equiv (tail.prod * v.prod * tail.prod⁻¹)
    have hconj_eq :
        (Monoid.CoprodI.Word.cons x tail hfst hx).prod * v.prod *
          (Monoid.CoprodI.Word.cons x tail hfst hx).prod⁻¹ =
        Monoid.CoprodI.of x * v'.prod * (Monoid.CoprodI.of x)⁻¹ := by
      have hv' : v'.prod = tail.prod * v.prod * tail.prod⁻¹ :=
        Monoid.CoprodI.Word.equiv.symm_apply_apply _
      rw [Monoid.CoprodI.Word.prod_cons, hv']
      group
    change (Monoid.CoprodI.Word.equiv _).toList.length = 2 ∨ _
    rw [hconj_eq]
    rcases ih with hv'2 | ⟨hv'3, htail_ne, hv'_ne, hhd', hlast'⟩
    · rcases coprodI_conj_single_len2 hx v' hv'2 with h2 | ⟨h3, hC_ne, hChd, hClast⟩
      · exact Or.inl h2
      · refine Or.inr ⟨h3, by simp [Monoid.CoprodI.Word.cons], hC_ne, ?_, ?_⟩
        · simpa [Monoid.CoprodI.Word.cons] using hChd
        · simpa [Monoid.CoprodI.Word.cons] using hClast
    · refine Or.inr ?_
      have htail_hd_ne : (tail.toList.head htail_ne).1 ≠ i := by
        intro heq
        apply hfst
        simp [Monoid.CoprodI.Word.fstIdx, List.head?_eq_some_head htail_ne, heq]
      have hinv_x : (Monoid.CoprodI.of x)⁻¹ = Monoid.CoprodI.of x⁻¹ := (map_inv _ _).symm
      have hx_inv : x⁻¹ ≠ 1 := inv_ne_one.mpr hx
      have hClist :
          (Monoid.CoprodI.Word.equiv
            (Monoid.CoprodI.of x * v'.prod * (Monoid.CoprodI.of x)⁻¹)).toList =
            ⟨i, x⟩ :: v'.toList ++ [⟨i, x⁻¹⟩] := by
        apply toList_toWord_eq_of_prod
        · intro y hy
          rw [List.mem_append, List.mem_cons] at hy
          rcases hy with (rfl | hy) | hy
          · exact hx
          · exact v'.ne_one y hy
          · simp only [List.mem_singleton] at hy; subst hy; exact hx_inv
        · refine List.IsChain.append ?_ (List.isChain_singleton _) ?_
          · exact v'.chain_ne.cons (by
              intro y hy
              rw [List.head?_eq_some_head hv'_ne, Option.mem_some_iff] at hy
              subst hy
              rw [hhd']
              exact Ne.symm htail_hd_ne)
          · intro y hy z hz
            simp only [List.head?_cons, Option.mem_some_iff] at hz
            subst hz
            rw [List.getLast?_cons_of_ne_nil hv'_ne, List.getLast?_eq_some_getLast hv'_ne,
              Option.mem_some_iff] at hy
            subst hy
            rw [hlast']
            exact htail_hd_ne
        · rw [hinv_x]
          change (((⟨i, x⟩ : Σ b, G b) :: v'.toList ++ [(⟨i, x⁻¹⟩ : Σ b, G b)]).map
            fun p : Σ b, G b => Monoid.CoprodI.of p.2).prod = _
          simp only [List.cons_append, List.map_cons, List.map_append,
            List.prod_cons, List.prod_append]
          change Monoid.CoprodI.of x * (v'.prod * Monoid.CoprodI.of x⁻¹) = _
          rw [mul_assoc]
      have hv'3' : 3 ≤ v'.toList.length := hv'3
      refine ⟨by rw [hClist]; simp; omega, by simp [Monoid.CoprodI.Word.cons],
        by rw [hClist]; simp, ?_, ?_⟩
      · simp [hClist, Monoid.CoprodI.Word.cons]
      · simp [hClist, Monoid.CoprodI.Word.cons]

private lemma toWord_len2_pow {G : Bool → Type} [∀ b, Group (G b)] [∀ b, DecidableEq (G b)]
    {i j : Bool} (hij : i ≠ j) {x : G i} {y : G j} (hx : x ≠ 1) (hy : y ≠ 1) (n : ℕ) :
    (Monoid.CoprodI.Word.equiv ((Monoid.CoprodI.of x * Monoid.CoprodI.of y) ^ n)).toList =
      (List.replicate n [⟨i, x⟩, ⟨j, y⟩]).flatten := by
  apply toList_toWord_eq_of_prod
  · intro p hp
    rw [List.mem_flatten] at hp
    rcases hp with ⟨l, hl, hp⟩
    rw [List.mem_replicate] at hl
    rcases hl with ⟨_, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hx
    · exact hy
  · induction n with
    | zero => exact List.isChain_nil
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons]
      refine List.IsChain.append (List.isChain_cons_cons.mpr ⟨hij, List.isChain_singleton _⟩) ih ?_
      intro a ha b hb
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_some_iff] at ha
      subst ha
      cases n with
      | zero => simp at hb
      | succ m =>
        rw [List.replicate_succ, List.flatten_cons] at hb
        simp only [List.cons_append, List.head?_cons, Option.mem_some_iff] at hb
        subst hb
        exact Ne.symm hij
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append, ih,
        pow_succ']
      simp [mul_assoc]

private lemma coprodI_conj_len2_zpow_eq {G : Bool → Type} [∀ b, Group (G b)]
    [∀ b, DecidableEq (G b)] {b₀ : G true} {a₀ : G false} (hb₀ : b₀ ≠ 1) (ha₀ : a₀ ≠ 1)
    {g : Monoid.CoprodI G} {r : ℤ}
    (hconj : g * (Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀) * g⁻¹ =
      (Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀) ^ r) :
    r = 1 ∨ r = -1 := by
  let u := Monoid.CoprodI.of b₀ * Monoid.CoprodI.of a₀
  let v : Monoid.CoprodI.Word G :=
    ⟨[⟨true, b₀⟩, ⟨false, a₀⟩],
      by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hb₀
        · exact ha₀,
      List.isChain_cons_cons.mpr ⟨by simp, List.isChain_singleton _⟩⟩
  have hvprod : v.prod = u := by simp [v, Monoid.CoprodI.Word.prod, u]
  let W := Monoid.CoprodI.Word.equiv g
  have hWprod : W.prod = g := Monoid.CoprodI.Word.equiv.symm_apply_apply g
  have hshape := coprodI_conj_len2_shape W v rfl
  rw [hWprod, hvprod, hconj] at hshape
  cases r with
  | ofNat n =>
    have hlist : (Monoid.CoprodI.Word.equiv (u ^ (Int.ofNat n))).toList =
        (List.replicate n [⟨true, b₀⟩, ⟨false, a₀⟩]).flatten := by
      simpa [u] using toWord_len2_pow (by decide : true ≠ false) hb₀ ha₀ n
    have hlen : (Monoid.CoprodI.Word.equiv (u ^ (Int.ofNat n))).toList.length = 2 * n := by
      rw [hlist, List.length_flatten, List.map_replicate, List.sum_replicate]
      simp [mul_comm]
    rcases hshape with h2 | ⟨h3, _, hCne, hhd, hlast⟩
    · rw [hlen] at h2
      have hn : n = 1 := by omega
      subst hn; exact Or.inl rfl
    · exfalso
      cases n with
      | zero => rw [hlen] at h3; omega
      | succ m =>
        have hhd_eq : ((Monoid.CoprodI.Word.equiv (u ^ (Int.ofNat (m + 1)))).toList.head hCne).1 =
            true := by
          have h1 : (Monoid.CoprodI.Word.equiv (u ^ (Int.ofNat (m + 1)))).toList =
              ⟨true, b₀⟩ :: ⟨false, a₀⟩ :: (List.replicate m [⟨true, b₀⟩, ⟨false, a₀⟩]).flatten := by
            rw [hlist, List.replicate_succ, List.flatten_cons]; rfl
          simp only [h1, List.head_cons]
        have hlast_eq :
            ((Monoid.CoprodI.Word.equiv (u ^ (Int.ofNat (m + 1)))).toList.getLast hCne).1 =
            false := by
          have h1 : (Monoid.CoprodI.Word.equiv (u ^ (Int.ofNat (m + 1)))).toList =
              (List.replicate m [⟨true, b₀⟩, ⟨false, a₀⟩]).flatten ++ [⟨true, b₀⟩, ⟨false, a₀⟩] := by
            rw [hlist, List.replicate_succ', List.flatten_append, List.flatten_singleton]
          simp only [h1, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
        change ((Monoid.CoprodI.Word.equiv (u ^ (Int.ofNat (m + 1)))).toList.head hCne).1 = _ at hhd
        change ((Monoid.CoprodI.Word.equiv (u ^ (Int.ofNat (m + 1)))).toList.getLast hCne).1 = _ at hlast
        rw [hhd_eq] at hhd
        rw [hlast_eq] at hlast
        have hcontra := hhd.trans hlast.symm
        exact absurd hcontra (by decide)
  | negSucc m =>
    have huinv : u ^ Int.negSucc m = (Monoid.CoprodI.of a₀⁻¹ * Monoid.CoprodI.of b₀⁻¹) ^ (m + 1) := by
      rw [zpow_negSucc, ← inv_pow]
      simp [u, mul_inv_rev, map_inv]
    have hlist : (Monoid.CoprodI.Word.equiv (u ^ Int.negSucc m)).toList =
        (List.replicate (m + 1) [⟨false, a₀⁻¹⟩, ⟨true, b₀⁻¹⟩]).flatten := by
      rw [huinv]
      exact toWord_len2_pow (by decide : false ≠ true) (inv_ne_one.mpr ha₀) (inv_ne_one.mpr hb₀)
        (m + 1)
    have hlen : (Monoid.CoprodI.Word.equiv (u ^ Int.negSucc m)).toList.length = 2 * (m + 1) := by
      rw [hlist, List.length_flatten, List.map_replicate, List.sum_replicate]
      simp [mul_comm]
    rcases hshape with h2 | ⟨h3, _, hCne, hhd, hlast⟩
    · rw [hlen] at h2
      have hm : m = 0 := by omega
      subst hm; exact Or.inr rfl
    · exfalso
      have hhd_eq : ((Monoid.CoprodI.Word.equiv (u ^ Int.negSucc m)).toList.head hCne).1 =
          false := by
        have h1 : (Monoid.CoprodI.Word.equiv (u ^ Int.negSucc m)).toList =
            ⟨false, a₀⁻¹⟩ :: ⟨true, b₀⁻¹⟩ ::
              (List.replicate m [⟨false, a₀⁻¹⟩, ⟨true, b₀⁻¹⟩]).flatten := by
          rw [hlist, List.replicate_succ, List.flatten_cons]; rfl
        simp only [h1, List.head_cons]
      have hlast_eq : ((Monoid.CoprodI.Word.equiv (u ^ Int.negSucc m)).toList.getLast hCne).1 =
          true := by
        have h1 : (Monoid.CoprodI.Word.equiv (u ^ Int.negSucc m)).toList =
            (List.replicate m [⟨false, a₀⁻¹⟩, ⟨true, b₀⁻¹⟩]).flatten ++
              [⟨false, a₀⁻¹⟩, ⟨true, b₀⁻¹⟩] := by
          rw [hlist, List.replicate_succ', List.flatten_append, List.flatten_singleton]
        simp only [h1, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
      change ((Monoid.CoprodI.Word.equiv (u ^ Int.negSucc m)).toList.head hCne).1 = _ at hhd
      change ((Monoid.CoprodI.Word.equiv (u ^ Int.negSucc m)).toList.getLast hCne).1 = _ at hlast
      rw [hhd_eq] at hhd
      rw [hlast_eq] at hlast
      have hcontra := hhd.trans hlast.symm
      exact absurd hcontra (by decide)

/-! ### Section 5: Homomorphisms from `Multiplicative (ZMod m)` and `Multiplicative ℤ` -/

private def zmodHom {G : Type*} [Group G] (m : ℕ) [NeZero m] (g : G) (hg : g ^ m = 1) :
    Multiplicative (ZMod m) →* G where
  toFun x := g ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
      g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
    rw [ZMod.val_add, ← pow_add]
    have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) m
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hg, one_pow, one_mul]

private lemma zmodHom_ofAdd_one {G : Type*} [Group G] (m : ℕ) [NeZero m] (hm : 1 < m)
    (g : G) (hg : g ^ m = 1) :
    zmodHom m g hg (Multiplicative.ofAdd (1 : ZMod m)) = g := by
  have : Fact (1 < m) := ⟨hm⟩
  simp [zmodHom, ZMod.val_one]

private def intHom {G : Type*} [Group G] (g : G) : Multiplicative ℤ →* G where
  toFun x := g ^ (Multiplicative.toAdd x)
  map_one' := by simp
  map_mul' x y := by
    change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y) =
      g ^ (Multiplicative.toAdd x) * g ^ (Multiplicative.toAdd y)
    rw [zpow_add]

private lemma intHom_ofAdd_one {G : Type*} [Group G] (g : G) :
    intHom g (Multiplicative.ofAdd (1 : ℤ)) = g := by
  simp [intHom]

/-! ### Section 6: Case (B) — 2-generator dihedral Artin groups `I_2(m)` (`m >= 3`) -/

private lemma dihedralGroup_r_pow (m : ℕ) (c : ZMod m) (k : ℕ) :
    (DihedralGroup.r c) ^ k = DihedralGroup.r ((k : ZMod m) * c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, DihedralGroup.r_mul_r]
    push_cast
    ring_nf

private lemma dihedral_braid_eq (m : ℕ) :
    (∀ k : ℕ, m = 2 * k →
      ((DihedralGroup.sr (0 : ZMod m) * DihedralGroup.sr 1) ^ k : DihedralGroup m) =
        (DihedralGroup.sr 1 * DihedralGroup.sr 0) ^ k) ∧
    (∀ k : ℕ, m = 2 * k + 1 →
      ((DihedralGroup.sr (1 : ZMod m) * DihedralGroup.sr 0) ^ k * DihedralGroup.sr 1 :
        DihedralGroup m) =
        (DihedralGroup.sr 0 * DihedralGroup.sr 1) ^ k * DihedralGroup.sr 0) := by
  constructor
  · intro k hm
    rw [DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_sr, dihedralGroup_r_pow, dihedralGroup_r_pow]
    congr 1
    have hzero : ((2 * k : ℕ) : ZMod m) = 0 := by
      rw [← hm]; exact ZMod.natCast_self m
    have hzero' : (k : ZMod m) + (k : ZMod m) = 0 := by
      simpa [two_mul] using hzero
    calc
      (k : ZMod m) * (1 - 0) = (k : ZMod m) := by ring
      _ = -(k : ZMod m) := eq_neg_of_add_eq_zero_left hzero'
      _ = (k : ZMod m) * (0 - 1) := by ring
  · intro k hm
    rw [DihedralGroup.sr_mul_sr, DihedralGroup.sr_mul_sr, dihedralGroup_r_pow, dihedralGroup_r_pow,
      DihedralGroup.r_mul_sr, DihedralGroup.r_mul_sr]
    congr 1
    have hzero : ((2 * k + 1 : ℕ) : ZMod m) = 0 := by
      rw [← hm]; exact ZMod.natCast_self m
    have hzero' : (k : ZMod m) + (k : ZMod m) + 1 = 0 := by
      simpa [two_mul, add_assoc] using hzero
    calc
      1 - (k : ZMod m) * (0 - 1) = (k : ZMod m) + 1 := by ring
      _ = -(k : ZMod m) := by
        apply eq_neg_of_add_eq_zero_left
        linear_combination hzero'
      _ = 0 - (k : ZMod m) * (1 - 0) := by ring

private lemma two_gen_artin_hom {S G : Type} [DecidableEq S] [Group G] (M : CoxeterMatrix S)
    {s₀ s₁ : S} (hsne : s₀ ≠ s₁) (hcov : ∀ s : S, s = s₀ ∨ s = s₁)
    (a b : G)
    (hrel : FreeGroup.lift (fun s => if s = s₀ then a else b)
        ((CoxeterSystem.braidWord M s₀ s₁).map FreeGroup.of).prod =
      FreeGroup.lift (fun s => if s = s₀ then a else b)
        ((CoxeterSystem.braidWord M s₁ s₀).map FreeGroup.of).prod) :
    ∃ φ : ArtinGroup M →* G, φ (PresentedGroup.of s₀) = a ∧ φ (PresentedGroup.of s₁) = b := by
  let f : S → G := fun s => if s = s₀ then a else b
  let φ : ArtinGroup M →* G :=
    PresentedGroup.toGroup (f := f) (by
      rintro r ⟨i, j, hij, _, rfl⟩
      rw [map_mul, map_inv]
      rcases hcov i with rfl | rfl <;> rcases hcov j with rfl | rfl
      · exact False.elim (hij rfl)
      · rw [hrel, mul_inv_cancel]
      · rw [hrel, mul_inv_cancel]
      · exact False.elim (hij rfl))
  refine ⟨φ, ?_, ?_⟩
  · simp [φ, f]
  · simp [φ, f, hsne.symm]

private lemma two_gen_dihedral_hom {S : Type} (M : CoxeterMatrix S)
    {s₀ s₁ : S} (hsne : s₀ ≠ s₁) (hcov : ∀ s : S, s = s₀ ∨ s = s₁) :
    ∃ φ : ArtinGroup M →* DihedralGroup (M s₀ s₁),
      φ (PresentedGroup.of s₀) = DihedralGroup.sr 0 ∧
      φ (PresentedGroup.of s₁) = DihedralGroup.sr 1 := by
  classical
  let m := M s₀ s₁
  refine two_gen_artin_hom M hsne hcov (DihedralGroup.sr (0 : ZMod m))
    (DihedralGroup.sr (1 : ZMod m)) ?_
  have hsym : M s₁ s₀ = m := M.symmetric s₁ s₀
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hm : m = 2 * k := by omega
    have hm0 : M s₀ s₁ = 2 * k := hm
    rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hsym, hm, hm0]
    rw [lift_alternatingWord_two_mul, lift_alternatingWord_two_mul]
    simp only [if_true, hsne.symm, if_false]
    exact (dihedral_braid_eq (2 * k)).1 k rfl
  · have hk0 : M s₀ s₁ = 2 * k + 1 := hk
    rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hsym, hk, hk0]
    rw [lift_alternatingWord_two_mul_add_one, lift_alternatingWord_two_mul_add_one]
    simp only [if_true, hsne.symm, if_false]
    exact (dihedral_braid_eq (2 * k + 1)).2 k rfl

private lemma dihedral_sr_zpow_mem {m : ℕ} (c : ZMod m) (k : ℤ) :
    (DihedralGroup.sr c) ^ k = DihedralGroup.r 0 ∨
      (DihedralGroup.sr c) ^ k = DihedralGroup.sr c := by
  have hsq : (DihedralGroup.sr c) * (DihedralGroup.sr c) = 1 := by
    simp
  have hpow : ∀ n : ℕ, (DihedralGroup.sr c) ^ n = DihedralGroup.r 0 ∨
      (DihedralGroup.sr c) ^ n = DihedralGroup.sr c := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rcases ih with h | h
      · refine Or.inr ?_
        rw [pow_succ, h]
        simp
      · refine Or.inl ?_
        rw [pow_succ, h]
        simp [hsq]
  cases k with
  | ofNat n => exact hpow n
  | negSucc n =>
    rw [zpow_negSucc]
    rcases hpow (n + 1) with h | h
    · rw [h]; exact Or.inl (by simp)
    · rw [h]; exact Or.inr rfl

private lemma two_gen_vertex_singleton {S : Type} (M : CoxeterMatrix S)
    {s₀ s₁ : S} (hcov : ∀ s : S, s = s₀ ∨ s = s₁) (p : Vertex M) :
    ∃ (s : S) (g : ArtinGroup M),
      p.val = Subgroup.zpowers (g * PresentedGroup.of s * g⁻¹) := by
  obtain ⟨hnot_top, T, g, ⟨t, ht⟩, _, _, hP⟩ := p.property
  have hnot_univ : T ≠ Set.univ := by
    intro huniv
    apply hnot_top
    rw [hP, huniv]
    have hsp : standardParabolic M Set.univ = ⊤ := by
      simp [standardParabolic]
    rw [hsp]
    exact Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective
  have hT_eq : T = {t} := by
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hxt
      apply hnot_univ
      ext y
      simp only [Set.mem_univ, iff_true]
      rcases hcov t with rfl | rfl <;> rcases hcov x with rfl | rfl
      · exact False.elim (hxt rfl)
      · rcases hcov y with rfl | rfl
        · exact ht
        · exact hx
      · rcases hcov y with rfl | rfl
        · exact hx
        · exact ht
      · exact False.elim (hxt rfl)
    · rintro rfl; exact ht
  rw [hT_eq] at hP
  exact ⟨t, g, by rw [hP, conj_standardParabolic_singleton]⟩

private lemma two_gen_braid_rel {S : Type} (M : CoxeterMatrix S)
    {s₀ s₁ : S} (hsne : s₀ ≠ s₁) (hm0 : M s₀ s₁ ≠ 0) :
    PresentedGroup.mk (artinRelations M)
        ((CoxeterSystem.braidWord M s₀ s₁).map FreeGroup.of).prod =
      PresentedGroup.mk (artinRelations M)
        ((CoxeterSystem.braidWord M s₁ s₀).map FreeGroup.of).prod := by
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨s₀, s₁, hsne, hm0, rfl⟩

private lemma mk_eq_lift_of {S : Type} (M : CoxeterMatrix S) :
    PresentedGroup.mk (artinRelations M) = FreeGroup.lift PresentedGroup.of := by
  ext s
  rfl

private lemma dihedral_even_centralizer {S : Type} (M : CoxeterMatrix S)
    {s₀ s₁ : S} (hsne : s₀ ≠ s₁) (hcov : ∀ s : S, s = s₀ ∨ s = s₁)
    {k : ℕ} (hk : 2 ≤ k) (hm : M s₀ s₁ = 2 * k)
    (c : S) (h : ArtinGroup M)
    (hcomm : Commute (PresentedGroup.of s₀ : ArtinGroup M) (h * PresentedGroup.of c * h⁻¹)) :
    h * PresentedGroup.of c * h⁻¹ = PresentedGroup.of s₀ := by
  classical
  have : NeZero k := ⟨by omega⟩
  have : Fact (1 < k) := ⟨by omega⟩
  let a : ArtinGroup M := PresentedGroup.of s₀
  let b : ArtinGroup M := PresentedGroup.of s₁
  let x : ArtinGroup M := h * PresentedGroup.of c * h⁻¹
  have hrel : (a * b) ^ k = (b * a) ^ k := by
    have h1 := two_gen_braid_rel M hsne (by omega)
    rw [mk_eq_lift_of, CoxeterSystem.braidWord, CoxeterSystem.braidWord,
      M.symmetric s₁ s₀, hm, lift_alternatingWord_two_mul, lift_alternatingWord_two_mul] at h1
    exact h1
  let z : ArtinGroup M := (a * b) ^ k
  have hza : Commute a z := by
    change a * (a * b) ^ k = (a * b) ^ k * a
    rw [hrel, mul_pow_mul_comm, ← hrel]
  have hzb : Commute b z := by
    change b * (a * b) ^ k = (a * b) ^ k * b
    rw [mul_pow_mul_comm, hrel]
  have hz_central : ∀ g : ArtinGroup M, Commute g z := by
    intro g
    have hg : g ∈ Subgroup.centralizer ({z} : Set (ArtinGroup M)) :=
      PresentedGroup.generated_by _ _ (fun s => by
        rw [Subgroup.mem_centralizer_iff]
        rintro y rfl
        rcases hcov s with rfl | rfl
        · exact hza.symm.eq
        · exact hzb.symm.eq) g
    exact (Subgroup.mem_centralizer_iff.mp hg z rfl).symm
  have hnorm : (Subgroup.zpowers z).Normal := ⟨by
    intro n hn g
    rcases hn with ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    have hct : Commute g (z ^ t) := (hz_central g).zpow_right t
    rw [hct.eq, mul_inv_cancel_right]⟩
  let Q := ArtinGroup M ⧸ Subgroup.zpowers z
  let π : ArtinGroup M →* Q := QuotientGroup.mk' (Subgroup.zpowers z)
  let Gf := TwoGrp (Multiplicative ℤ) (Multiplicative (ZMod k))
  let u : Monoid.CoprodI Gf := Monoid.CoprodI.of (M := Gf) (i := false) (Multiplicative.ofAdd (1 : ℤ))
  let v : Monoid.CoprodI Gf := Monoid.CoprodI.of (M := Gf) (i := true) (Multiplicative.ofAdd (1 : ZMod k))
  have hvk : v ^ k = 1 := by
    change (Monoid.CoprodI.of (M := Gf) (i := true) (Multiplicative.ofAdd (1 : ZMod k))) ^ k = 1
    rw [← map_pow, ← ofAdd_nsmul]
    have hk0 : k • (1 : ZMod k) = 0 := by simp
    rw [hk0, ofAdd_zero, map_one]
  obtain ⟨φ, hφa, hφb⟩ := two_gen_artin_hom (G := Monoid.CoprodI Gf) M hsne hcov u (u⁻¹ * v) (by
    rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, M.symmetric s₁ s₀, hm,
      lift_alternatingWord_two_mul, lift_alternatingWord_two_mul]
    simp only [if_true, hsne.symm, if_false]
    have h1 : u * (u⁻¹ * v) = v := by group
    have h2 : (u⁻¹ * v * u) ^ k = u⁻¹ * v ^ k * u := conj_pow
    rw [h1, h2, hvk, mul_one, inv_mul_cancel])
  let ψ : Monoid.CoprodI Gf →* Q := Monoid.CoprodI.lift (fun b_idx =>
    match b_idx with
    | false => intHom (π a)
    | true => zmodHom k (π (a * b)) (by
        rw [← map_pow]
        change QuotientGroup.mk z = 1
        exact (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z)))
  have hψφ : ψ.comp φ = π := by
    ext s
    rcases hcov s with rfl | rfl
    · simp only [MonoidHom.comp_apply]
      rw [hφa]
      change ψ (Monoid.CoprodI.of (M := Gf) (i := false) (Multiplicative.ofAdd (1 : ℤ))) = π a
      rw [Monoid.CoprodI.lift_of]
      exact intHom_ofAdd_one (π a)
    · simp only [MonoidHom.comp_apply]
      rw [hφb, map_mul, map_inv]
      have h1 : ψ u = π a := by
        change ψ (Monoid.CoprodI.of (M := Gf) (i := false) (Multiplicative.ofAdd (1 : ℤ))) = π a
        rw [Monoid.CoprodI.lift_of]
        exact intHom_ofAdd_one (π a)
      have h2 : ψ v = π (a * b) := by
        change ψ (Monoid.CoprodI.of (M := Gf) (i := true) (Multiplicative.ofAdd (1 : ZMod k))) = π (a * b)
        rw [Monoid.CoprodI.lift_of]
        exact zmodHom_ofAdd_one k (by omega) _ _
      rw [h1, h2, map_mul, inv_mul_cancel_left]
  have hφcomm : Commute u (φ x) := by
    rw [← hφa]
    exact hcomm.map φ
  have hφx_range : φ x ∈ (Monoid.CoprodI.of (M := Gf) (i := false)).range :=
    coprodI_commute_of_mem_range (G := Gf) (i := false) (a₀ := Multiplicative.ofAdd (1 : ℤ))
      (by intro h1; exact absurd (Multiplicative.ofAdd.injective h1) (by decide)) hφcomm
  rcases hφx_range with ⟨r, hr⟩
  let p₂ : Monoid.CoprodI Gf →* Multiplicative (ZMod k) := Monoid.CoprodI.lift (fun b_idx =>
    match b_idx with
    | false => 1
    | true => MonoidHom.id _)
  have hp₂x : p₂ (φ x) = 1 := by
    rw [← hr, Monoid.CoprodI.lift_of]; rfl
  have hp₂c : p₂ (φ (PresentedGroup.of c)) = 1 := by
    have hconj_ab : p₂ (φ x) = p₂ (φ (PresentedGroup.of c)) := by
      simp [x, map_mul, map_inv, mul_assoc]
    rw [← hconj_ab, hp₂x]
  have hc_eq : c = s₀ := by
    rcases hcov c with rfl | rfl
    · rfl
    · exfalso
      rw [hφb, map_mul, map_inv] at hp₂c
      have hp₂u : p₂ u = 1 := by
        change p₂ (Monoid.CoprodI.of (i := false) _) = 1
        rw [Monoid.CoprodI.lift_of]; rfl
      have hp₂v : p₂ v = Multiplicative.ofAdd (1 : ZMod k) := by
        change p₂ (Monoid.CoprodI.of (i := true) _) = _
        rw [Monoid.CoprodI.lift_of]; rfl
      rw [hp₂u, inv_one, one_mul, hp₂v] at hp₂c
      have h10 : (1 : ZMod k) = 0 := Multiplicative.ofAdd.injective hp₂c
      have hval : (1 : ZMod k).val = (0 : ZMod k).val := congrArg ZMod.val h10
      rw [ZMod.val_one, ZMod.val_zero] at hval
      omega
  subst hc_eq
  let p₁ : Monoid.CoprodI Gf →* Multiplicative ℤ := Monoid.CoprodI.lift (fun b_idx =>
    match b_idx with
    | false => MonoidHom.id _
    | true => 1)
  have hp₁x1 : p₁ (φ x) = r := by
    rw [← hr, Monoid.CoprodI.lift_of]; rfl
  have hp₁x2 : p₁ (φ x) = Multiplicative.ofAdd (1 : ℤ) := by
    have hconj_ab : p₁ (φ x) = p₁ (φ a) := by
      simp [x, a, map_mul, map_inv, mul_assoc]
    rw [hconj_ab, hφa]
    change p₁ (Monoid.CoprodI.of (i := false) (Multiplicative.ofAdd (1 : ℤ))) = _
    rw [Monoid.CoprodI.lift_of]; rfl
  have hr_eq : r = Multiplicative.ofAdd (1 : ℤ) := hp₁x1.symm.trans hp₁x2
  have hφx_eq : φ x = φ a := by
    rw [← hr, hr_eq, hφa]
  have hmem_z : x * a⁻¹ ∈ Subgroup.zpowers z := by
    rw [← QuotientGroup.eq_one_iff]
    change π (x * a⁻¹) = 1
    rw [← hψφ, MonoidHom.comp_apply, map_mul, map_inv, hφx_eq, mul_inv_cancel, map_one]
  rcases Subgroup.mem_zpowers_iff.mp hmem_z with ⟨s, hs⟩
  have hx_eq : x = z ^ s * a := eq_mul_of_mul_inv_eq hs.symm
  have hexp := congrArg (totalExp M) hx_eq
  have hexp_z : totalExp M z = Multiplicative.ofAdd (2 * (k : ℤ)) := by
    simp only [z, a, b, map_pow, map_mul, totalExp_of, ← ofAdd_add, ← ofAdd_nsmul, nsmul_eq_mul]
    congr 1; ring
  rw [totalExp_conj, map_mul, map_zpow, hexp_z, totalExp_of,
    ← ofAdd_zsmul, ← ofAdd_add, zsmul_eq_mul, Int.cast_id] at hexp
  have hadd := Multiplicative.ofAdd.injective hexp
  have hs0 : s = 0 := by
    have hmul0 : s * (2 * (k : ℤ)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · exact h1
    · omega
  subst hs0
  simpa using hx_eq

private lemma dihedral_odd_centralizer {S : Type} (M : CoxeterMatrix S)
    {s₀ s₁ : S} (hsne : s₀ ≠ s₁) (hcov : ∀ s : S, s = s₀ ∨ s = s₁)
    {k : ℕ} (hk : 1 ≤ k) (hm : M s₀ s₁ = 2 * k + 1)
    (c : S) (h : ArtinGroup M)
    (hcomm : Commute (PresentedGroup.of s₀ : ArtinGroup M) (h * PresentedGroup.of c * h⁻¹)) :
    h * PresentedGroup.of c * h⁻¹ = PresentedGroup.of s₀ := by
  classical
  let m := 2 * k + 1
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  have : NeZero (2 : ℕ) := ⟨by decide⟩
  have : Fact (1 < 2) := ⟨by decide⟩
  let a : ArtinGroup M := PresentedGroup.of s₀
  let b : ArtinGroup M := PresentedGroup.of s₁
  let x : ArtinGroup M := h * PresentedGroup.of c * h⁻¹
  have hrel : (b * a) ^ k * b = (a * b) ^ k * a := by
    have h1 := two_gen_braid_rel M hsne (by omega)
    rw [mk_eq_lift_of, CoxeterSystem.braidWord, CoxeterSystem.braidWord,
      M.symmetric s₁ s₀, hm, lift_alternatingWord_two_mul_add_one,
      lift_alternatingWord_two_mul_add_one] at h1
    exact h1
  let x₀ : ArtinGroup M := (a * b) ^ k * a
  let y₀ : ArtinGroup M := a * b
  let z : ArtinGroup M := x₀ ^ 2
  have hx₀_b : x₀ = b * y₀ ^ k := by
    dsimp only [x₀, y₀]
    rw [← hrel, mul_pow_mul_comm]
  have hz_eq : z = y₀ ^ m := by
    change x₀ ^ 2 = y₀ ^ (2 * k + 1)
    rw [sq]
    nth_rw 2 [hx₀_b]
    dsimp only [x₀, y₀]
    calc
      (a * b) ^ k * a * (b * (a * b) ^ k)
        = (a * b) ^ k * (a * b) * (a * b) ^ k := by group
      _ = (a * b) ^ (k + 1 + k) := by rw [← pow_succ, ← pow_add]
      _ = (a * b) ^ (2 * k + 1) := by congr 1; omega
  have ha_eq : a = (y₀ ^ k)⁻¹ * x₀ := by
    dsimp only [x₀, y₀]; group
  have hb_eq : b = x₀ * (y₀ ^ k)⁻¹ := by
    rw [hx₀_b]; group
  have hcx₀ : Commute x₀ z := Commute.pow_right (Commute.refl x₀) 2
  have hcy₀ : Commute y₀ z := by rw [hz_eq]; exact Commute.pow_right (Commute.refl y₀) m
  have hza : Commute a z := by
    rw [ha_eq]
    exact (hcy₀.pow_left k).inv_left.mul_left hcx₀
  have hzb : Commute b z := by
    rw [hb_eq]
    exact hcx₀.mul_left (hcy₀.pow_left k).inv_left
  have hz_central : ∀ g : ArtinGroup M, Commute g z := by
    intro g
    have hg : g ∈ Subgroup.centralizer ({z} : Set (ArtinGroup M)) :=
      PresentedGroup.generated_by _ _ (fun s => by
        rw [Subgroup.mem_centralizer_iff]
        rintro y rfl
        rcases hcov s with rfl | rfl
        · exact hza.symm.eq
        · exact hzb.symm.eq) g
    exact (Subgroup.mem_centralizer_iff.mp hg z rfl).symm
  have hnorm : (Subgroup.zpowers z).Normal := ⟨by
    intro n hn g
    rcases hn with ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    have hct : Commute g (z ^ t) := (hz_central g).zpow_right t
    rw [hct.eq, mul_inv_cancel_right]⟩
  let Q := ArtinGroup M ⧸ Subgroup.zpowers z
  let π : ArtinGroup M →* Q := QuotientGroup.mk' (Subgroup.zpowers z)
  let Gf := TwoGrp (Multiplicative (ZMod 2)) (Multiplicative (ZMod m))
  let α_el : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  let β_el : Multiplicative (ZMod m) := Multiplicative.ofAdd (1 : ZMod m)
  let γ_el : Multiplicative (ZMod m) := Multiplicative.ofAdd (-(k : ZMod m))
  let α : Monoid.CoprodI Gf := Monoid.CoprodI.of (M := Gf) (i := false) α_el
  let β : Monoid.CoprodI Gf := Monoid.CoprodI.of (M := Gf) (i := true) β_el
  let γ : Monoid.CoprodI Gf := Monoid.CoprodI.of (M := Gf) (i := true) γ_el
  have hα_ne : α_el ≠ 1 := by
    intro h1
    have h0 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h1
    exact absurd h0 (by decide)
  have hγ_ne : γ_el ≠ 1 := by
    intro h1
    have h0 : (-(k : ZMod m)) = 0 := Multiplicative.ofAdd.injective h1
    have hk0 : (k : ZMod m) = 0 := neg_eq_zero.mp h0
    have hval := congrArg ZMod.val hk0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  have hα2 : α * α = 1 := by
    change Monoid.CoprodI.of (M := Gf) (i := false) α_el *
      Monoid.CoprodI.of (M := Gf) (i := false) α_el = 1
    rw [← map_mul]
    have h1 : α_el * α_el = 1 := by
      change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd 0
      congr 1
    rw [h1, map_one]
  have hγ2 : γ * γ = β := by
    change Monoid.CoprodI.of (M := Gf) (i := true) γ_el *
      Monoid.CoprodI.of (M := Gf) (i := true) γ_el =
      Monoid.CoprodI.of (M := Gf) (i := true) β_el
    rw [← map_mul]
    congr 1
    change Multiplicative.ofAdd (-(k : ZMod m) + -(k : ZMod m)) = Multiplicative.ofAdd (1 : ZMod m)
    congr 1
    have hzero : ((2 * k + 1 : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
    have hzero' : (k : ZMod m) + (k : ZMod m) + 1 = 0 := by
      simpa [two_mul, add_assoc] using hzero
    linear_combination -hzero'
  have hβkγ : β ^ k * γ = 1 := by
    change (Monoid.CoprodI.of (M := Gf) (i := true) β_el) ^ k *
      Monoid.CoprodI.of (M := Gf) (i := true) γ_el = 1
    rw [← map_pow, ← map_mul]
    have h1 : β_el ^ k * γ_el = 1 := by
      change Multiplicative.ofAdd (k • (1 : ZMod m) + -(k : ZMod m)) = Multiplicative.ofAdd 0
      congr 1
      simp
    rw [h1, map_one]
  have hγβk : γ * β ^ k = 1 := by
    change Monoid.CoprodI.of (M := Gf) (i := true) γ_el *
      (Monoid.CoprodI.of (M := Gf) (i := true) β_el) ^ k = 1
    rw [← map_pow, ← map_mul]
    have h1 : γ_el * β_el ^ k = 1 := by
      change Multiplicative.ofAdd (-(k : ZMod m) + k • (1 : ZMod m)) = Multiplicative.ofAdd 0
      congr 1
      simp
    rw [h1, map_one]
  obtain ⟨φ, hφa, hφb⟩ := two_gen_artin_hom (G := Monoid.CoprodI Gf) M hsne hcov (γ * α) (α * γ) (by
    rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, M.symmetric s₁ s₀, hm,
      lift_alternatingWord_two_mul_add_one, lift_alternatingWord_two_mul_add_one]
    simp only [if_true, hsne.symm, if_false]
    have hab : (γ * α) * (α * γ) = β := by
      rw [mul_assoc, ← mul_assoc α α γ, hα2, one_mul, hγ2]
    rw [← mul_pow_mul_comm, hab, ← mul_assoc, hβkγ, one_mul, mul_assoc, hγβk, mul_one])
  let ψ : Monoid.CoprodI Gf →* Q := Monoid.CoprodI.lift (fun b_idx =>
    match b_idx with
    | false => zmodHom 2 (π x₀) (by
        rw [← map_pow]
        change QuotientGroup.mk z = 1
        exact (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z))
    | true => zmodHom m (π y₀) (by
        rw [← map_pow, ← hz_eq]
        change QuotientGroup.mk z = 1
        exact (QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z)))
  have hψα : ψ α = π x₀ := by
    change ψ (Monoid.CoprodI.of (M := Gf) (i := false) (Multiplicative.ofAdd (1 : ZMod 2))) = π x₀
    rw [Monoid.CoprodI.lift_of]
    exact zmodHom_ofAdd_one 2 (by decide) _ _
  have hψβ : ψ β = π y₀ := by
    change ψ (Monoid.CoprodI.of (M := Gf) (i := true) (Multiplicative.ofAdd (1 : ZMod m))) = π y₀
    rw [Monoid.CoprodI.lift_of]
    exact zmodHom_ofAdd_one m (by omega) _ _
  have hψγ : ψ γ = (π y₀ ^ k)⁻¹ := by
    have h1 := congrArg ψ hγβk
    rw [map_mul, map_pow, hψβ, map_one] at h1
    exact eq_inv_of_mul_eq_one_left h1
  have hψφ : ψ.comp φ = π := by
    ext s
    rcases hcov s with rfl | rfl
    · simp only [MonoidHom.comp_apply]
      rw [hφa, map_mul, hψγ, hψα, ← map_pow, ← map_inv, ← map_mul, ← ha_eq]
    · simp only [MonoidHom.comp_apply]
      rw [hφb, map_mul, hψα, hψγ, ← map_pow, ← map_inv, ← map_mul, ← hb_eq]
  let u := γ * α
  have hφcomm : Commute u (φ x) := by
    change Commute (γ * α) (φ x)
    rw [← hφa]
    exact hcomm.map φ
  have hφx_pow : φ x ∈ Subgroup.zpowers u :=
    coprodI_commute_len2_mem_zpowers hγ_ne hα_ne hφcomm
  rcases Subgroup.mem_zpowers_iff.mp hφx_pow with ⟨r, hr⟩
  have hconj : ∃ g : Monoid.CoprodI Gf, g * u * g⁻¹ = u ^ r := by
    rcases hcov c with hc0 | hc1
    · refine ⟨φ h, ?_⟩
      rw [hr]
      simp [x, hc0, u, ← hφa, map_mul, map_inv]
    · refine ⟨φ h * α, ?_⟩
      rw [hr]
      have hαinv : α⁻¹ = α := inv_eq_of_mul_eq_one_left hα2
      have hαuα : α * u * α⁻¹ = φ b := by
        rw [hφb, hαinv]
        dsimp only [u]
        rw [mul_assoc, mul_assoc γ α α, hα2, mul_one]
      calc
        φ h * α * u * (φ h * α)⁻¹
          = φ h * (α * u * α⁻¹) * (φ h)⁻¹ := by group
        _ = φ h * φ b * (φ h)⁻¹ := by rw [hαuα]
        _ = φ x := by simp [x, hc1, b, map_mul, map_inv]
  obtain ⟨g, hg⟩ := hconj
  have hr_cases : r = 1 ∨ r = -1 := coprodI_conj_len2_zpow_eq hγ_ne hα_ne hg
  have hexp_z : totalExp M z = Multiplicative.ofAdd (2 * (m : ℤ)) := by
    rw [hz_eq]
    simp only [y₀, a, b, map_pow, map_mul, totalExp_of, ← ofAdd_add, ← ofAdd_nsmul, nsmul_eq_mul]
    congr 1; ring
  rcases hr_cases with rfl | rfl
  · rw [zpow_one] at hr
    have hφx_eq : φ x = φ a := hr.symm.trans hφa.symm
    have hmem_z : x * a⁻¹ ∈ Subgroup.zpowers z := by
      rw [← QuotientGroup.eq_one_iff]
      change π (x * a⁻¹) = 1
      rw [← hψφ, MonoidHom.comp_apply, map_mul, map_inv, hφx_eq, mul_inv_cancel, map_one]
    rcases Subgroup.mem_zpowers_iff.mp hmem_z with ⟨s, hs⟩
    have hx_eq : x = z ^ s * a := eq_mul_of_mul_inv_eq hs.symm
    have hexp := congrArg (totalExp M) hx_eq
    rw [totalExp_conj, map_mul, map_zpow, hexp_z, totalExp_of, totalExp_of,
      ← ofAdd_zsmul, ← ofAdd_add, zsmul_eq_mul, Int.cast_id] at hexp
    have hadd := Multiplicative.ofAdd.injective hexp
    have hs0 : s = 0 := by
      have hmul0 : s * (2 * (m : ℤ)) = 0 := by linarith
      rcases mul_eq_zero.mp hmul0 with h1 | h2
      · exact h1
      · omega
    subst hs0
    simpa using hx_eq
  · exfalso
    rw [zpow_neg_one] at hr
    have hφx_eq : φ x = (φ a)⁻¹ := by rw [← hr, hφa]
    have hmem_z : x * a ∈ Subgroup.zpowers z := by
      rw [← QuotientGroup.eq_one_iff]
      change π (x * a) = 1
      rw [← hψφ, MonoidHom.comp_apply, map_mul, hφx_eq, inv_mul_cancel, map_one]
    rcases Subgroup.mem_zpowers_iff.mp hmem_z with ⟨s, hs⟩
    have hx_eq : x = z ^ s * a⁻¹ := by
      rw [hs]; group
    have hexp := congrArg (totalExp M) hx_eq
    rw [totalExp_conj, map_mul, map_zpow, map_inv, hexp_z, totalExp_of, totalExp_of,
      ← ofAdd_zsmul, ← ofAdd_neg, ← ofAdd_add, zsmul_eq_mul, Int.cast_id] at hexp
    have hadd := Multiplicative.ofAdd.injective hexp
    have hsm : s * (m : ℤ) = 1 := by linarith
    have h1 := Int.eq_one_or_neg_one_of_mul_eq_one' hsm
    rcases h1 with ⟨_, hm1⟩ | ⟨_, hm1⟩ <;> omega

private lemma dihedral_artin_goal {S : Type} [Finite S] (M : CoxeterMatrix S)
    {s₀ s₁ : S} (hsne : s₀ ≠ s₁) (hcov : ∀ s : S, s = s₀ ∨ s = s₁)
    (hm3 : 3 ≤ M s₀ s₁) :
    (∀ N : ℕ, ∃ p q : Vertex M, (N : ℕ∞) < (parabolicGraph M).edist p q) ∧
      FourPointHyperbolic (parabolicGraph M) := by
  let m := M s₀ s₁
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  obtain ⟨φ, hφ0, hφ1⟩ := two_gen_dihedral_hom M hsne hcov
  have h10 : (1 : ZMod m) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_one, ZMod.val_zero] at hv
    omega
  have hnot01 : PresentedGroup.of s₁ ∉ standardParabolic M {s₀} := by
    rw [standardParabolic_singleton]
    rintro ⟨k, hk⟩
    have h1 := congrArg φ hk
    rw [map_zpow, hφ0, hφ1] at h1
    rcases dihedral_sr_zpow_mem (0 : ZMod m) k with h0 | h0
    · rw [h0] at h1; cases h1
    · rw [h0] at h1
      have h01 : (0 : ZMod m) = 1 := DihedralGroup.sr.inj h1
      exact h10 h01.symm
  have hnot10 : PresentedGroup.of s₀ ∉ standardParabolic M {s₁} := by
    rw [standardParabolic_singleton]
    rintro ⟨k, hk⟩
    have h1 := congrArg φ hk
    rw [map_zpow, hφ1, hφ0] at h1
    rcases dihedral_sr_zpow_mem (1 : ZMod m) k with h0 | h0
    · rw [h0] at h1; cases h1
    · rw [h0] at h1
      have h01 : (1 : ZMod m) = 0 := DihedralGroup.sr.inj h1
      exact h10 h01
  let p₀ : Vertex M :=
    ⟨standardParabolic M {s₀},
      fun htop => hnot01 (htop ▸ Subgroup.mem_top _),
      ⟨{s₀}, 1, Set.singleton_nonempty s₀,
        finite_restrictMatrix_singleton M s₀,
        irreducible_restrictMatrix_singleton M s₀,
        by ext x; simp⟩⟩
  let p₁ : Vertex M :=
    ⟨standardParabolic M {s₁},
      fun htop => hnot10 (htop ▸ Subgroup.mem_top _),
      ⟨{s₁}, 1, Set.singleton_nonempty s₁,
        finite_restrictMatrix_singleton M s₁,
        irreducible_restrictMatrix_singleton M s₁,
        by ext x; simp⟩⟩
  have hpne : p₀ ≠ p₁ := by
    intro heq
    have hval : standardParabolic M {s₀} = standardParabolic M {s₁} := congrArg Subtype.val heq
    apply hnot01
    rw [hval, standardParabolic_singleton]
    exact Subgroup.mem_zpowers _
  refine edgeless_goal M p₀ p₁ hpne ?_
  refine no_adj_of_singleton_centralizer M (two_gen_vertex_singleton M hcov) ?_
  intro a₁ a₂ h hcomm
  rcases hcov a₁ with ha₁ | ha₁
  · rw [ha₁] at hcomm ⊢
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact dihedral_even_centralizer M hsne hcov (k := k) (by omega) (by omega) a₂ h hcomm
    · exact dihedral_odd_centralizer M hsne hcov (k := k) (by omega) (by omega) a₂ h hcomm
  · rw [ha₁] at hcomm ⊢
    have hcov' : ∀ s : S, s = s₁ ∨ s = s₀ := fun s => (hcov s).symm
    have hsym : M s₁ s₀ = m := M.symmetric s₁ s₀
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact dihedral_even_centralizer M hsne.symm hcov' (k := k) (by omega) (by omega) a₂ h hcomm
    · exact dihedral_odd_centralizer M hsne.symm hcov' (k := k) (by omega) (by omega) a₂ h hcomm

private lemma exists_two_cover {S : Type} [Finite S] (hcard : Nat.card S = 2) :
    ∃ s₀ s₁ : S, s₀ ≠ s₁ ∧ ∀ s : S, s = s₀ ∨ s = s₁ := by
  classical
  let : Fintype S := Fintype.ofFinite S
  have hfc : Fintype.card S = 2 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨s₀, s₁, hne, huniv⟩ := Finset.card_eq_two.mp hfc
  refine ⟨s₀, s₁, hne, fun s => ?_⟩
  have hs : s ∈ ({s₀, s₁} : Finset S) := huniv ▸ Finset.mem_univ s
  simpa using hs

private theorem main_H1 : OMA.R_arxiv_1906_07058_R1.H1 := by
  intro S _ _ M hirr _ hcase
  rcases hcase with hfree | hcard2
  · exact free_artin_goal M hfree
  · obtain ⟨s₀, s₁, hsne, hcov⟩ := exists_two_cover hcard2
    by_cases hm0 : M s₀ s₁ = 0
    · refine free_artin_goal M ?_
      intro i j hij
      rcases hcov i with hi | hi <;> rcases hcov j with hj | hj
      · exact False.elim (hij (hi.trans hj.symm))
      · rw [hi, hj]; exact hm0
      · rw [hi, hj, M.symmetric s₁ s₀]; exact hm0
      · exact False.elim (hij (hi.trans hj.symm))
    · have hm1 : M s₀ s₁ ≠ 1 := M.off_diagonal s₀ s₁ hsne
      have hm2 : M s₀ s₁ ≠ 2 := by
        obtain ⟨i, hi, j, hj, hne2⟩ :=
          hirr {s₀} (Set.singleton_nonempty s₀) ⟨s₁, by simp [hsne.symm]⟩
        have hi0 : i = s₀ := hi
        have hj1 : j = s₁ := by
          rcases hcov j with hj0 | hj1
          · exact False.elim (hj hj0)
          · exact hj1
        rw [hi0, hj1] at hne2
        exact hne2
      exact dihedral_artin_goal M hsne hcov (by omega)

end ArtinParabolicH1

theorem OMA.solution : OMA.R_arxiv_1906_07058_R1.H1 :=
  ArtinParabolicH1.main_H1
