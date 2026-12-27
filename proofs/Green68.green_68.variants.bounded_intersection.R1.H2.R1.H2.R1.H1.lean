import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H2_R1

/-!
# Proof of step Green68.green_68.variants.bounded_intersection.R1.H2.R1.H2.R1.H1

Proves affine Bezout over any field via rank-nullity on the exact sequence of bounded-degree
bivariate polynomials, filters pairwise curve intersections, greedily selects coordinates avoiding
vertical and horizontal lines, and extends the partial bijection to a permutation of ZMod p.
-/

-- Step Green68.green_68.variants.bounded_intersection.R1.H2.R1.H2.R1.H1
-- Credit: @benfavre

open Green68 MvPolynomial Finset
open scoped Classical BigOperators

section Bezout2D

private noncomputable def toExp (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma toExp_apply_zero (a b : ℕ) : toExp a b 0 = a := by
  simp [toExp]

private lemma toExp_apply_one (a b : ℕ) : toExp a b 1 = b := by
  simp [toExp]

private lemma toExp_sum (a b : ℕ) : (toExp a b).sum (fun _ e => e) = a + b := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two, toExp_apply_zero, toExp_apply_one]

private lemma exp_eq_toExp (s : Fin 2 →₀ ℕ) : s = toExp (s 0) (s 1) := by
  ext i
  fin_cases i
  · simp [toExp_apply_zero]
  · simp [toExp_apply_one]

private lemma exp_sum_eq (s : Fin 2 →₀ ℕ) : s.sum (fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private lemma totalDegree_mul_eq {K : Type*} [Field K]
    {P Q : MvPolynomial (Fin 2) K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).totalDegree = P.totalDegree + Q.totalDegree := by
  apply le_antisymm (MvPolynomial.totalDegree_mul P Q)
  have hPsup : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  have hQsup : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ
  have hPmax_ne : (P.support.filter (fun s => s 0 + s 1 = P.totalDegree)).Nonempty := by
    obtain ⟨s, hs, hsm⟩ := Finset.exists_max_image P.support (fun s => s.sum (fun _ e => e)) hPsup
    refine ⟨s, mem_filter.mpr ⟨hs, ?_⟩⟩
    rw [← exp_sum_eq]
    apply le_antisymm
    · exact MvPolynomial.le_totalDegree hs
    · unfold MvPolynomial.totalDegree
      exact Finset.sup_le (fun t ht => hsm t ht)
  have hQmax_ne : (Q.support.filter (fun s => s 0 + s 1 = Q.totalDegree)).Nonempty := by
    obtain ⟨s, hs, hsm⟩ := Finset.exists_max_image Q.support (fun s => s.sum (fun _ e => e)) hQsup
    refine ⟨s, mem_filter.mpr ⟨hs, ?_⟩⟩
    rw [← exp_sum_eq]
    apply le_antisymm
    · exact MvPolynomial.le_totalDegree hs
    · unfold MvPolynomial.totalDegree
      exact Finset.sup_le (fun t ht => hsm t ht)
  obtain ⟨a, ha_mem, ha_max⟩ :=
    Finset.exists_max_image _ (fun s : Fin 2 →₀ ℕ => s 0) hPmax_ne
  obtain ⟨b, hb_mem, hb_max⟩ :=
    Finset.exists_max_image _ (fun s : Fin 2 →₀ ℕ => s 0) hQmax_ne
  have ha_sup : a ∈ P.support := (mem_filter.mp ha_mem).1
  have ha_deg : a 0 + a 1 = P.totalDegree := (mem_filter.mp ha_mem).2
  have hb_sup : b ∈ Q.support := (mem_filter.mp hb_mem).1
  have hb_deg : b 0 + b 1 = Q.totalDegree := (mem_filter.mp hb_mem).2
  have hcoeff_ne : MvPolynomial.coeff (a + b) (P * Q) ≠ 0 := by
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (a, b)]
    · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp ha_sup)
        (MvPolynomial.mem_support_iff.mp hb_sup)
    · intro x hx hne
      by_cases hx1 : x.1 ∈ P.support
      · by_cases hx2 : x.2 ∈ Q.support
        · exfalso
          have hsum : x.1 + x.2 = a + b := by simpa using hx
          have h0 : x.1 0 + x.2 0 = a 0 + b 0 := by
            simpa [Finsupp.add_apply] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsum
          have h1 : x.1 1 + x.2 1 = a 1 + b 1 := by
            simpa [Finsupp.add_apply] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsum
          have hx1_le : x.1 0 + x.1 1 ≤ P.totalDegree := by
            rw [← exp_sum_eq]; exact MvPolynomial.le_totalDegree hx1
          have hx2_le : x.2 0 + x.2 1 ≤ Q.totalDegree := by
            rw [← exp_sum_eq]; exact MvPolynomial.le_totalDegree hx2
          have hx1_eq : x.1 0 + x.1 1 = P.totalDegree := by omega
          have hx2_eq : x.2 0 + x.2 1 = Q.totalDegree := by omega
          have hx1_0 : x.1 0 ≤ a 0 := ha_max x.1 (mem_filter.mpr ⟨hx1, hx1_eq⟩)
          have hx2_0 : x.2 0 ≤ b 0 := hb_max x.2 (mem_filter.mpr ⟨hx2, hx2_eq⟩)
          have hx1_0_eq : x.1 0 = a 0 := by omega
          have hx2_0_eq : x.2 0 = b 0 := by omega
          have hx1_1_eq : x.1 1 = a 1 := by omega
          have hx2_1_eq : x.2 1 = b 1 := by omega
          have hx1_eq' : x.1 = a := by
            ext i; fin_cases i
            · exact hx1_0_eq
            · exact hx1_1_eq
          have hx2_eq' : x.2 = b := by
            ext i; fin_cases i
            · exact hx2_0_eq
            · exact hx2_1_eq
          exact hne (Prod.ext hx1_eq' hx2_eq')
        · rw [MvPolynomial.notMem_support_iff.mp hx2, mul_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hx1, zero_mul]
    · simp
  have hab_sup : a + b ∈ (P * Q).support := MvPolynomial.mem_support_iff.mpr hcoeff_ne
  have hle := MvPolynomial.le_totalDegree hab_sup
  rw [exp_sum_eq, Finsupp.add_apply, Finsupp.add_apply] at hle
  omega

private def degLe (K : Type*) [Field K] (n : ℕ) : Submodule K (MvPolynomial (Fin 2) K) where
  carrier := {P | P.totalDegree ≤ n}
  add_mem' := fun hP hQ => (MvPolynomial.totalDegree_add _ _).trans (max_le hP hQ)
  zero_mem' := by simp
  smul_mem' := fun c P hP => by
    rw [MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.totalDegree_mul (MvPolynomial.C c) P).trans (by simp; exact hP)

private def triFinset (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter (fun ab => ab.1 + ab.2 ≤ n)

private lemma mem_triFinset {n : ℕ} {ab : ℕ × ℕ} :
    ab ∈ triFinset n ↔ ab.1 + ab.2 ≤ n := by
  simp only [triFinset, mem_filter, mem_product, mem_range]
  omega

private lemma card_triFinset (n : ℕ) : 2 * (triFinset n).card = (n + 1) * (n + 2) := by
  induction n with
  | zero =>
    have h : triFinset 0 = {(0, 0)} := by
      ext ⟨a, b⟩
      simp [mem_triFinset]
    rw [h]
    norm_num
  | succ n ih =>
    let diag : Finset (ℕ × ℕ) := (Finset.range (n + 2)).image (fun i => (i, n + 1 - i))
    have hdisj : Disjoint (triFinset n) diag := by
      rw [Finset.disjoint_left]
      intro ab hab hdiag
      rw [mem_triFinset] at hab
      rcases mem_image.mp hdiag with ⟨i, hi, rfl⟩
      rw [mem_range] at hi
      omega
    have hunion : triFinset (n + 1) = triFinset n ∪ diag := by
      ext ⟨a, b⟩
      simp only [mem_triFinset, mem_union, diag, mem_image, mem_range]
      constructor
      · intro h
        by_cases hle : a + b ≤ n
        · exact Or.inl hle
        · refine Or.inr ⟨a, by omega, ?_⟩
          exact Prod.ext rfl (by omega)
      · rintro (h | ⟨i, hi, heq⟩)
        · omega
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          omega
    have hdiag_card : diag.card = n + 2 := by
      rw [Finset.card_image_of_injOn]
      · simp
      · intro i _ j _ hij
        exact (Prod.mk.inj hij).1
    rw [hunion, Finset.card_union_of_disjoint hdisj, hdiag_card]
    linarith

private noncomputable def degLeBasis (K : Type*) [Field K] (n : ℕ) :
    Module.Basis (triFinset n) K (degLe K n) := by
  let v : triFinset n → degLe K n := fun ab =>
    ⟨MvPolynomial.monomial (toExp ab.1.1 ab.1.2) (1 : K), by
      show (MvPolynomial.monomial (toExp ab.1.1 ab.1.2) (1 : K)).totalDegree ≤ n
      calc (MvPolynomial.monomial (toExp ab.1.1 ab.1.2) (1 : K)).totalDegree
          ≤ (toExp ab.1.1 ab.1.2).sum (fun _ e => e) := MvPolynomial.totalDegree_monomial_le _ 1
        _ = ab.1.1 + ab.1.2 := toExp_sum _ _
        _ ≤ n := mem_triFinset.mp ab.2⟩
  refine Module.Basis.mk (v := v) ?_ ?_
  · rw [linearIndependent_iff']
    intro s g hsum i hi
    have hval : (∑ j ∈ s, g j • (v j).1) = (0 : MvPolynomial (Fin 2) K) := by
      have h1 := congrArg Subtype.val hsum
      simpa using h1
    have hcoeff := congrArg (MvPolynomial.coeff (toExp i.1.1 i.1.2)) hval
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_zero] at hcoeff
    have hsingle : ∀ j ∈ s, j ≠ i →
        g j * MvPolynomial.coeff (toExp i.1.1 i.1.2) (v j).1 = 0 := by
      intro j _ hji
      dsimp [v]
      rw [MvPolynomial.coeff_monomial, if_neg]
      · simp
      · intro heq
        apply hji
        apply Subtype.ext
        ext
        · simpa [toExp_apply_zero] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
        · simpa [toExp_apply_one] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
    rw [Finset.sum_eq_single i hsingle (fun h => absurd hi h)] at hcoeff
    dsimp [v] at hcoeff
    rw [MvPolynomial.coeff_monomial, if_pos rfl, mul_one] at hcoeff
    exact hcoeff
  · intro P _
    have hPeq : P = ∑ ab : triFinset n, MvPolynomial.coeff (toExp ab.1.1 ab.1.2) P.1 • v ab := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul]
      ext s
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hs : s 0 + s 1 ≤ n
      · let ab₀ : triFinset n := ⟨(s 0, s 1), mem_triFinset.mpr hs⟩
        have hsingle : ∀ ab ∈ (Finset.univ : Finset (triFinset n)), ab ≠ ab₀ →
            MvPolynomial.coeff (toExp ab.1.1 ab.1.2) P.1 *
              MvPolynomial.coeff s (v ab).1 = 0 := by
          intro ab _ hab
          dsimp [v]
          rw [MvPolynomial.coeff_monomial, if_neg]
          · simp
          · intro heq
            apply hab
            apply Subtype.ext
            ext
            · simpa [ab₀, toExp_apply_zero] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
            · simpa [ab₀, toExp_apply_one] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        rw [Finset.sum_eq_single ab₀ hsingle (by simp)]
        dsimp [v, ab₀]
        rw [MvPolynomial.coeff_monomial, if_pos (exp_eq_toExp s).symm, mul_one, ← exp_eq_toExp s]
      · have hzero_lhs : MvPolynomial.coeff s P.1 = 0 := by
          by_contra hne
          have hmem : s ∈ P.1.support := MvPolynomial.mem_support_iff.mpr hne
          have hle : s 0 + s 1 ≤ P.1.totalDegree := by
            rw [← exp_sum_eq]; exact MvPolynomial.le_totalDegree hmem
          have hPn : P.1.totalDegree ≤ n := P.2
          omega
        rw [hzero_lhs]
        symm
        apply Finset.sum_eq_zero
        intro ab _
        dsimp [v]
        rw [MvPolynomial.coeff_monomial, if_neg]
        · simp
        · intro heq
          have h0 : ab.1.1 = s 0 := by
            simpa [toExp_apply_zero] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
          have h1 : ab.1.2 = s 1 := by
            simpa [toExp_apply_one] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          have hab : ab.1.1 + ab.1.2 ≤ n := mem_triFinset.mp ab.2
          omega
    rw [hPeq]
    exact Submodule.sum_mem _ (fun ab _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨ab, rfl⟩))

private lemma finiteDimensional_degLe (K : Type*) [Field K] (n : ℕ) :
    FiniteDimensional K (degLe K n) :=
  Module.Finite.of_basis (degLeBasis K n)

private lemma two_mul_finrank_degLe (K : Type*) [Field K] (n : ℕ) :
    2 * Module.finrank K (degLe K n) = (n + 1) * (n + 2) := by
  rw [Module.finrank_eq_card_basis (degLeBasis K n), Fintype.card_coe, card_triFinset]

private lemma bezout_card_le {K : Type*} [Field K]
    {F G : MvPolynomial (Fin 2) K}
    (hF : Irreducible F) (hG : Irreducible G) (hFG : ¬ Associated F G)
    (Z : Finset (Fin 2 → K))
    (hZ : ∀ x ∈ Z, eval x F = 0 ∧ eval x G = 0) :
    Z.card ≤ F.totalDegree * G.totalDegree := by
  set d₁ := F.totalDegree
  set d₂ := G.totalDegree
  set N := d₁ + d₂ + Z.card
  have : FiniteDimensional K (degLe K N) := finiteDimensional_degLe K N
  have : FiniteDimensional K (degLe K (N - d₁)) := finiteDimensional_degLe K (N - d₁)
  have : FiniteDimensional K (degLe K (N - d₂)) := finiteDimensional_degLe K (N - d₂)
  have : FiniteDimensional K (degLe K (N - d₁ - d₂)) := finiteDimensional_degLe K (N - d₁ - d₂)
  let Ψ : (degLe K (N - d₁) × degLe K (N - d₂)) →ₗ[K] degLe K N :=
    { toFun := fun PQ =>
        ⟨PQ.1.1 * F + PQ.2.1 * G, by
          show (PQ.1.1 * F + PQ.2.1 * G).totalDegree ≤ N
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
          · calc (PQ.1.1 * F).totalDegree ≤ PQ.1.1.totalDegree + d₁ := MvPolynomial.totalDegree_mul _ _
              _ ≤ (N - d₁) + d₁ := Nat.add_le_add_right PQ.1.2 _
              _ = N := by omega
          · calc (PQ.2.1 * G).totalDegree ≤ PQ.2.1.totalDegree + d₂ := MvPolynomial.totalDegree_mul _ _
              _ ≤ (N - d₂) + d₂ := Nat.add_le_add_right PQ.2.2 _
              _ = N := by omega⟩
      map_add' := fun x y => by apply Subtype.ext; dsimp; ring
      map_smul' := fun c x => by
        apply Subtype.ext
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply]
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
        ring }
  let ι : degLe K (N - d₁ - d₂) →ₗ[K] (degLe K (N - d₁) × degLe K (N - d₂)) :=
    { toFun := fun R =>
        (⟨R.1 * G, by
            show (R.1 * G).totalDegree ≤ N - d₁
            calc (R.1 * G).totalDegree ≤ R.1.totalDegree + d₂ := MvPolynomial.totalDegree_mul _ _
              _ ≤ (N - d₁ - d₂) + d₂ := Nat.add_le_add_right R.2 _
              _ = N - d₁ := by omega⟩,
         ⟨-(R.1 * F), by
            show (-(R.1 * F)).totalDegree ≤ N - d₂
            rw [MvPolynomial.totalDegree_neg]
            calc (R.1 * F).totalDegree ≤ R.1.totalDegree + d₁ := MvPolynomial.totalDegree_mul _ _
              _ ≤ (N - d₁ - d₂) + d₁ := Nat.add_le_add_right R.2 _
              _ = N - d₂ := by omega⟩)
      map_add' := fun x y => by
        apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring
      map_smul' := fun c x => by
        apply Prod.ext <;> apply Subtype.ext <;>
          simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, RingHom.id_apply,
            MvPolynomial.smul_eq_C_mul] <;> ring }
  have hι_inj : Function.Injective ι := by
    intro R₁ R₂ h
    have h1 : R₁.1 * G = R₂.1 * G := congrArg (fun p => p.1.1) h
    exact Subtype.ext (mul_right_cancel₀ hG.ne_zero h1)
  have hker_eq : LinearMap.ker Ψ = LinearMap.range ι := by
    apply le_antisymm
    · rintro ⟨P, Q⟩ hPQ
      rw [LinearMap.mem_ker] at hPQ
      have heq : P.1 * F + Q.1 * G = 0 := congrArg Subtype.val hPQ
      have hmul : P.1 * F = (-Q.1) * G := by linear_combination heq
      have hFprime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
      have hdvd_prod : F ∣ (-Q.1) * G := ⟨P.1, by rw [← hmul, mul_comm]⟩
      have hF_dvd_Q : F ∣ -Q.1 := by
        rcases hFprime.dvd_or_dvd hdvd_prod with h1 | h2
        · exact h1
        · exfalso
          exact hFG (hF.associated_of_dvd hG h2)
      obtain ⟨R, hR⟩ := hF_dvd_Q
      have hQeq : Q.1 = -(R * F) := by linear_combination -hR
      have hPeq : P.1 = R * G := by
        apply mul_right_cancel₀ hF.ne_zero
        linear_combination heq - G * hQeq
      have hRdeg : R.totalDegree ≤ N - d₁ - d₂ := by
        by_cases hR0 : R = 0
        · simp [hR0]
        · have htot := totalDegree_mul_eq hR0 hG.ne_zero
          have hPle : P.1.totalDegree ≤ N - d₁ := P.2
          rw [hPeq] at hPle
          omega
      refine ⟨⟨R, hRdeg⟩, ?_⟩
      apply Prod.ext <;> apply Subtype.ext
      · exact hPeq.symm
      · exact hQeq.symm
    · rintro _ ⟨R, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      dsimp [Ψ, ι]
      ring
  have hker_rank : Module.finrank K (LinearMap.ker Ψ) = Module.finrank K (degLe K (N - d₁ - d₂)) := by
    rw [hker_eq]
    exact LinearMap.finrank_range_of_inj hι_inj
  have hΨ_rn : Module.finrank K (LinearMap.range Ψ) + Module.finrank K (degLe K (N - d₁ - d₂)) =
      Module.finrank K (degLe K (N - d₁)) + Module.finrank K (degLe K (N - d₂)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [hker_rank, Module.finrank_prod] at h1
    exact h1
  let ev : degLe K N →ₗ[K] (Z → K) :=
    { toFun := fun P x => eval x.1 P.1
      map_add' := fun P Q => by ext x; simp
      map_smul' := fun c P => by ext x; simp }
  have hev_surj : Function.Surjective ev := by
    have hsep : ∀ a : Z, ∃ L : degLe K N, eval a.1 L.1 ≠ 0 ∧ ∀ x : Z, x ≠ a → eval x.1 L.1 = 0 := by
      intro a
      let coord : (Fin 2 → K) → Fin 2 := fun x => if a.1 0 ≠ x 0 then 0 else 1
      let L : MvPolynomial (Fin 2) K :=
        ∏ x ∈ Z.erase a.1, (MvPolynomial.X (coord x) - MvPolynomial.C (x (coord x)))
      have hLdeg : L.totalDegree ≤ N := by
        calc L.totalDegree
            ≤ ∑ x ∈ Z.erase a.1,
                (MvPolynomial.X (coord x) - MvPolynomial.C (x (coord x))).totalDegree :=
              MvPolynomial.totalDegree_finsetProd _ _
          _ ≤ ∑ _x ∈ Z.erase a.1, 1 := by
              refine Finset.sum_le_sum (fun x _ => ?_)
              refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
              · exact (MvPolynomial.totalDegree_X (coord x)).le
              · simp
          _ = (Z.erase a.1).card := by simp
          _ ≤ Z.card := Finset.card_le_card (Finset.erase_subset _ _)
          _ ≤ N := by omega
      refine ⟨⟨L, hLdeg⟩, ?_, ?_⟩
      · dsimp [L]
        rw [map_prod]
        change (∏ x ∈ Z.erase a.1, (eval a.1) (MvPolynomial.X (coord x) - MvPolynomial.C (x (coord x)))) ≠ 0
        rw [Finset.prod_ne_zero_iff]
        intro x hx
        have hxa : x ≠ a.1 := (Finset.mem_erase.mp hx).1
        simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_ne_zero]
        by_cases h0 : a.1 0 ≠ x 0
        · simp [coord, h0]
        · have h0' : a.1 0 = x 0 := not_ne_iff.mp h0
          simp only [coord, h0', ne_eq, not_true_eq_false, ↓reduceIte]
          intro h1
          apply hxa
          ext i; fin_cases i
          · exact h0'.symm
          · exact h1.symm
      · intro x hxa
        dsimp [L]
        rw [map_prod]
        apply Finset.prod_eq_zero (i := x.1)
        · exact Finset.mem_erase.mpr ⟨fun h => hxa (Subtype.ext h), x.2⟩
        · simp
    choose L hLa hLx using hsep
    intro v
    refine ⟨∑ a : Z, (v a * (eval a.1 (L a).1)⁻¹) • L a, ?_⟩
    ext x
    simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul,
      map_sum, Finset.sum_apply, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_eq_single x]
    · rw [mul_assoc, inv_mul_cancel₀ (hLa x), mul_one]
    · intro a _ hax
      rw [hLx a x hax.symm, mul_zero]
    · simp
  have hΨ_le_ker : LinearMap.range Ψ ≤ LinearMap.ker ev := by
    rintro _ ⟨⟨P, Q⟩, rfl⟩
    rw [LinearMap.mem_ker]
    ext x
    simp only [ev, Ψ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_mul,
      (hZ x.1 x.2).1, (hZ x.1 x.2).2, mul_zero, add_zero, Pi.zero_apply]
  have hrange_ev : Module.finrank K (LinearMap.range ev) = Z.card := by
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_pi, Fintype.card_coe]
  have hev_rn := LinearMap.finrank_range_add_finrank_ker ev
  rw [hrange_ev] at hev_rn
  have hmono : Module.finrank K (LinearMap.range Ψ) ≤ Module.finrank K (LinearMap.ker ev) :=
    Submodule.finrank_mono hΨ_le_ker
  have hkey : Z.card + Module.finrank K (degLe K (N - d₁)) + Module.finrank K (degLe K (N - d₂)) ≤
      Module.finrank K (degLe K N) + Module.finrank K (degLe K (N - d₁ - d₂)) := by
    omega
  have h2 := Nat.mul_le_mul_left 2 hkey
  simp only [Nat.mul_add, two_mul_finrank_degLe] at h2
  have hsub1 : N - d₁ = d₂ + Z.card := by omega
  have hsub2 : N - d₂ = d₁ + Z.card := by omega
  have hsub12 : N - d₁ - d₂ = Z.card := by omega
  rw [hsub12, hsub1, hsub2] at h2
  have hN : N = d₁ + d₂ + Z.card := rfl
  rw [hN] at h2
  nlinarith

end Bezout2D

section GreedyPerm

private lemma extend_partial_perm {α : Type*} [Fintype α] [DecidableEq α]
    (dom rng : Finset α) (val : α → α)
    (hcard : dom.card = rng.card)
    (hmap : ∀ x ∈ dom, val x ∈ rng)
    (hinj : Set.InjOn val (dom : Set α)) :
    ∃ f : Equiv.Perm α, ∀ x ∈ dom, f x = val x := by
  have hcomp_card : Fintype.card {x : α // x ∉ dom} = Fintype.card {y : α // y ∉ rng} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, hcard]
  obtain ⟨e⟩ := Fintype.card_eq.mp hcomp_card
  let g : α → α := fun x => if hx : x ∈ dom then val x else (e ⟨x, hx⟩).1
  have hg_inj : Function.Injective g := by
    intro x y hxy
    dsimp [g] at hxy
    by_cases hx : x ∈ dom <;> by_cases hy : y ∈ dom
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exact hinj hx hy hxy
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exfalso
      exact (e ⟨y, hy⟩).2 (hxy ▸ hmap x hx)
    · simp only [hx, hy, ↓reduceDIte] at hxy
      exfalso
      exact (e ⟨x, hx⟩).2 (hxy.symm ▸ hmap y hy)
    · simp only [hx, hy, ↓reduceDIte] at hxy
      have hsub : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext hxy
      exact congrArg Subtype.val (e.injective hsub)
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), ?_⟩
  intro x hx
  simp [g, hx]

end GreedyPerm

theorem OMA.solution :
    OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H2_R1.H1 := by
  intro p hp k d m A hA S hpair hS
  have hvert : ∀ x₀ : ZMod p, (A.filter (fun pt => pt 0 = x₀)).card ≤ k :=
    OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H2_R1.CapSets.vertical_bound hA
  have hhoriz : ∀ y₀ : ZMod p, (A.filter (fun pt => pt 1 = y₀)).card ≤ k := by
    intro y₀
    have h := OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R1_H2_R1.CapSets.slope_bound
      hA 0 y₀
    simpa using h
  have hU_exists : ∀ F ∈ S, ∃ U ⊆ A, S.card * m * (2 * k) < U.card ∧
      ∀ pt ∈ U, eval pt F = 0 ∧ ∀ G ∈ S, G ≠ F → eval pt G ≠ 0 := by
    intro F hF
    obtain ⟨hF_irr, hF_deg, B, hBA, hBcard, hBeval⟩ := hS F hF
    let U := B.filter (fun pt => ∀ G ∈ S, G ≠ F → eval pt G ≠ 0)
    refine ⟨U, (filter_subset _ _).trans hBA, ?_, ?_⟩
    · have hdiff_sub : B \ U ⊆ (S.erase F).biUnion (fun G => B.filter (fun pt => eval pt G = 0)) := by
        intro pt hpt
        rcases mem_sdiff.mp hpt with ⟨hptB, hptU⟩
        simp only [U, mem_filter, hptB, true_and, not_forall, not_not] at hptU
        rcases hptU with ⟨G, hGS, hGF, hG0⟩
        exact mem_biUnion.mpr ⟨G, mem_erase.mpr ⟨hGF, hGS⟩, mem_filter.mpr ⟨hptB, hG0⟩⟩
      have hdiff_le : (B \ U).card ≤ S.card * d ^ 2 := by
        calc (B \ U).card
            ≤ ((S.erase F).biUnion (fun G => B.filter (fun pt => eval pt G = 0))).card :=
              Finset.card_le_card hdiff_sub
          _ ≤ ∑ G ∈ S.erase F, (B.filter (fun pt => eval pt G = 0)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _G ∈ S.erase F, d ^ 2 := by
              refine Finset.sum_le_sum (fun G hG => ?_)
              rcases mem_erase.mp hG with ⟨hGF, hGS⟩
              obtain ⟨hG_irr, hG_deg, _⟩ := hS G hGS
              have hnot_assoc : ¬ Associated F G := hpair hF hGS hGF.symm
              have hbez := bezout_card_le hF_irr hG_irr hnot_assoc
                (B.filter (fun pt => eval pt G = 0))
                (fun pt hpt => ⟨hBeval pt (mem_filter.mp hpt).1, (mem_filter.mp hpt).2⟩)
              calc (B.filter (fun pt => eval pt G = 0)).card
                  ≤ F.totalDegree * G.totalDegree := hbez
                _ ≤ d * d := Nat.mul_le_mul hF_deg hG_deg
                _ = d ^ 2 := (sq d).symm
          _ = (S.erase F).card * d ^ 2 := by simp
          _ ≤ S.card * d ^ 2 := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))
      have hBU : B.card = U.card + (B \ U).card := by
        rw [add_comm, Finset.card_sdiff_add_card_eq_card (filter_subset _ _)]
      omega
    · intro pt hpt
      exact ⟨hBeval pt (mem_filter.mp hpt).1, (mem_filter.mp hpt).2⟩
  choose U hUA hUcard hUeval using hU_exists
  have hgreedy : ∀ T ⊆ S,
      ∃ (dom rng : Finset (ZMod p)) (val : ZMod p → ZMod p)
        (X : MvPolynomial (Fin 2) (ZMod p) → Finset (ZMod p)),
        dom.card = T.card * m ∧ rng.card = T.card * m ∧
        (∀ x ∈ dom, val x ∈ rng) ∧ Set.InjOn val (dom : Set (ZMod p)) ∧
        ∀ F ∈ T, X F ⊆ dom ∧ (X F).card = m ∧
          ∀ x ∈ X F, ![x, val x] ∈ A ∧ eval ![x, val x] F = 0 ∧
            ∀ G ∈ S, G ≠ F → eval ![x, val x] G ≠ 0 := by
    intro T hTS
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨∅, ∅, id, fun _ => ∅, by simp, by simp, by simp, by simp, by simp⟩
    | @insert F T hFT ih =>
      have hFS : F ∈ S := hTS (mem_insert_self F T)
      have hTS' : T ⊆ S := (Finset.subset_insert F T).trans hTS
      obtain ⟨dom₀, rng₀, val₀, X₀, hdom₀, hrng₀, hmap₀, hinj₀, hX₀⟩ := ih hTS'
      have hstep : ∀ r ≤ m,
          ∃ (dom rng : Finset (ZMod p)) (val : ZMod p → ZMod p) (XF : Finset (ZMod p)),
            dom₀ ⊆ dom ∧ (∀ x ∈ dom₀, val x = val₀ x) ∧
            dom.card = T.card * m + r ∧ rng.card = T.card * m + r ∧
            (∀ x ∈ dom, val x ∈ rng) ∧ Set.InjOn val (dom : Set (ZMod p)) ∧
            XF ⊆ dom ∧ XF.card = r ∧
            ∀ x ∈ XF, ![x, val x] ∈ U F hFS := by
        intro r hr
        induction r with
        | zero =>
          exact ⟨dom₀, rng₀, val₀, ∅, Subset.rfl, fun _ _ => rfl, by simpa using hdom₀,
            by simpa using hrng₀, hmap₀, hinj₀, empty_subset _, rfl, by simp⟩
        | succ r ihr =>
          obtain ⟨dom, rng, val, XF, hdom_sub, hval_ag, hdom_c, hrng_c, hmap, hinj, hXF_sub,
            hXF_c, hXF_U⟩ := ihr (Nat.le_of_succ_le hr)
          let bad := (U F hFS).filter (fun pt => pt 0 ∈ dom ∨ pt 1 ∈ rng)
          have hbad_sub : bad ⊆
              (dom.biUnion (fun x₀ => A.filter (fun pt => pt 0 = x₀))) ∪
              (rng.biUnion (fun y₀ => A.filter (fun pt => pt 1 = y₀))) := by
            intro pt hpt
            rcases mem_filter.mp hpt with ⟨hptU, hpt0 | hpt1⟩
            · exact mem_union_left _ (mem_biUnion.mpr ⟨pt 0, hpt0,
                mem_filter.mpr ⟨hUA F hFS hptU, rfl⟩⟩)
            · exact mem_union_right _ (mem_biUnion.mpr ⟨pt 1, hpt1,
                mem_filter.mpr ⟨hUA F hFS hptU, rfl⟩⟩)
          have hbad_le : bad.card ≤ (T.card * m + r) * (2 * k) := by
            have h1 : (dom.biUnion (fun x₀ => A.filter (fun pt => pt 0 = x₀))).card ≤
                dom.card * k := by
              calc (dom.biUnion (fun x₀ => A.filter (fun pt => pt 0 = x₀))).card
                  ≤ ∑ x₀ ∈ dom, (A.filter (fun pt => pt 0 = x₀)).card := Finset.card_biUnion_le
                _ ≤ ∑ _x₀ ∈ dom, k := Finset.sum_le_sum (fun x₀ _ => hvert x₀)
                _ = dom.card * k := by simp
            have h2 : (rng.biUnion (fun y₀ => A.filter (fun pt => pt 1 = y₀))).card ≤
                rng.card * k := by
              calc (rng.biUnion (fun y₀ => A.filter (fun pt => pt 1 = y₀))).card
                  ≤ ∑ y₀ ∈ rng, (A.filter (fun pt => pt 1 = y₀)).card := Finset.card_biUnion_le
                _ ≤ ∑ _y₀ ∈ rng, k := Finset.sum_le_sum (fun y₀ _ => hhoriz y₀)
                _ = rng.card * k := by simp
            calc bad.card
                ≤ ((dom.biUnion (fun x₀ => A.filter (fun pt => pt 0 = x₀))) ∪
                   (rng.biUnion (fun y₀ => A.filter (fun pt => pt 1 = y₀)))).card :=
                  Finset.card_le_card hbad_sub
              _ ≤ (dom.biUnion (fun x₀ => A.filter (fun pt => pt 0 = x₀))).card +
                  (rng.biUnion (fun y₀ => A.filter (fun pt => pt 1 = y₀))).card :=
                  Finset.card_union_le _ _
              _ ≤ dom.card * k + rng.card * k := Nat.add_le_add h1 h2
              _ = (T.card * m + r) * (2 * k) := by rw [hdom_c, hrng_c]; ring
          have hTlt : T.card + 1 ≤ S.card := by
            have h1 := Finset.card_le_card hTS
            rw [Finset.card_insert_of_notMem hFT] at h1
            exact h1
          have hlt_sm : T.card * m + r < S.card * m := by
            have h1 : T.card * m + r < T.card * m + m := Nat.add_lt_add_left hr _
            have h2 : T.card * m + m = (T.card + 1) * m := by ring
            have h3 : (T.card + 1) * m ≤ S.card * m := Nat.mul_le_mul_right m hTlt
            omega
          have hbad_lt : bad.card < (U F hFS).card := by
            have h1 : (T.card * m + r) * (2 * k) ≤ S.card * m * (2 * k) :=
              Nat.mul_le_mul_right (2 * k) hlt_sm.le
            exact lt_of_le_of_lt (hbad_le.trans h1) (hUcard F hFS)
          have hrem_ne : ((U F hFS) \ bad).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]
            intro hemp
            have hsub : U F hFS ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
            exact absurd (Finset.card_le_card hsub) (not_le.mpr hbad_lt)
          obtain ⟨pt, hpt_rem⟩ := hrem_ne
          rcases mem_sdiff.mp hpt_rem with ⟨hptU, hpt_not_bad⟩
          simp only [bad, mem_filter, hptU, true_and, not_or] at hpt_not_bad
          rcases hpt_not_bad with ⟨hpt0_not, hpt1_not⟩
          let val' := Function.update val (pt 0) (pt 1)
          refine ⟨insert (pt 0) dom, insert (pt 1) rng, val', insert (pt 0) XF,
            hdom_sub.trans (Finset.subset_insert _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            have hne : x ≠ pt 0 := fun h => hpt0_not (h ▸ hdom_sub hx)
            dsimp [val']
            rw [Function.update_of_ne hne, hval_ag x hx]
          · rw [Finset.card_insert_of_notMem hpt0_not, hdom_c]; omega
          · rw [Finset.card_insert_of_notMem hpt1_not, hrng_c]; omega
          · intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · simp [val']
            · have hne : x ≠ pt 0 := fun h => hpt0_not (h ▸ hx')
              exact mem_insert_of_mem (by dsimp [val']; rw [Function.update_of_ne hne]; exact hmap x hx')
          · intro x hx y hy hxy
            rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
            · rfl
            · exfalso
              have hne : y ≠ pt 0 := fun h => hpt0_not (h ▸ hy')
              simp only [val', Function.update_self, Function.update_of_ne hne] at hxy
              exact hpt1_not (hxy ▸ hmap y hy')
            · exfalso
              have hne : x ≠ pt 0 := fun h => hpt0_not (h ▸ hx')
              simp only [val', Function.update_self, Function.update_of_ne hne] at hxy
              exact hpt1_not (hxy.symm ▸ hmap x hx')
            · have hnex : x ≠ pt 0 := fun h => hpt0_not (h ▸ hx')
              have hney : y ≠ pt 0 := fun h => hpt0_not (h ▸ hy')
              simp only [val', Function.update_of_ne hnex, Function.update_of_ne hney] at hxy
              exact hinj hx' hy' hxy
          · exact Finset.insert_subset_insert _ hXF_sub
          · have hnotXF : pt 0 ∉ XF := fun h => hpt0_not (hXF_sub h)
            rw [Finset.card_insert_of_notMem hnotXF, hXF_c]
          · intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · simp only [val', Function.update_self]
              have hpt_eq : ![pt 0, pt 1] = pt := by
                ext i; fin_cases i <;> rfl
              rwa [hpt_eq]
            · have hne : x ≠ pt 0 := fun h => hpt0_not (h ▸ hXF_sub hx')
              simp only [val', Function.update_of_ne hne]
              exact hXF_U x hx'
      obtain ⟨dom, rng, val, XF, hdom_sub, hval_ag, hdom_c, hrng_c, hmap, hinj, hXF_sub,
        hXF_c, hXF_U⟩ := hstep m le_rfl
      refine ⟨dom, rng, val, Function.update X₀ F XF, ?_, ?_, hmap, hinj, ?_⟩
      · rw [Finset.card_insert_of_notMem hFT, hdom_c]; ring
      · rw [Finset.card_insert_of_notMem hFT, hrng_c]; ring
      · intro G hG
        rcases mem_insert.mp hG with rfl | hGT
        · rw [Function.update_self]
          refine ⟨hXF_sub, hXF_c, fun x hx => ?_⟩
          have hmemU := hXF_U x hx
          exact ⟨hUA G hFS hmemU, (hUeval G hFS _ hmemU).1, (hUeval G hFS _ hmemU).2⟩
        · have hne : G ≠ F := fun h => hFT (h ▸ hGT)
          rw [Function.update_of_ne hne]
          obtain ⟨hXG_sub, hXG_c, hXG_prop⟩ := hX₀ G hGT
          refine ⟨hXG_sub.trans hdom_sub, hXG_c, fun x hx => ?_⟩
          rw [hval_ag x (hXG_sub hx)]
          exact hXG_prop x hx
  obtain ⟨dom, rng, val, X, hdom_c, hrng_c, hmap, hinj, hX⟩ := hgreedy S Subset.rfl
  obtain ⟨f, hf⟩ := extend_partial_perm dom rng val (hdom_c.trans hrng_c.symm) hmap hinj
  refine ⟨f, X, fun F hF => ?_⟩
  obtain ⟨hXF_sub, hXF_c, hXF_prop⟩ := hX F hF
  refine ⟨hXF_c, fun x hx => ?_⟩
  rw [hf x (hXF_sub hx)]
  exact hXF_prop x hx
