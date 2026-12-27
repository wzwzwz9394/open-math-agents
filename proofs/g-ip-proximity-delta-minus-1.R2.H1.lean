import OMAReductions.R_g_ip_proximity_delta_minus_1_R2

-- Proof of g-ip-proximity-delta-minus-1.R2.H1
-- Unimodular row reduction of the marked column, sign reflections, and
-- extreme-point maximization on the rounded projected box.

namespace OMA_gip_H1_aux

open OMA.S_g_ip_proximity_delta_minus_1
open scoped BigOperators

private lemma sum_natAbs_update_lt {m : ℕ} (v : Fin m → ℤ) (b : Fin m) (y : ℤ)
    (hy : y.natAbs < (v b).natAbs) :
    (∑ i : Fin m, (Function.update v b y i).natAbs) < ∑ i : Fin m, (v i).natAbs := by
  apply Finset.sum_lt_sum
  · intro i _
    by_cases h : i = b
    · subst h; simp; omega
    · simp [Function.update_of_ne h]
  · exact ⟨b, Finset.mem_univ b, by simp [hy]⟩

private lemma unimodular_col {m : ℕ} (hm : 0 < m) (v : Fin m → ℤ) (hv : v ≠ 0) :
    ∃ (U : Matrix (Fin m) (Fin m) ℤ) (g : ℕ),
      |U.det| = 1 ∧ 0 < g ∧
      ∀ i : Fin m, U.mulVec v i = if i = ⟨0, hm⟩ then (g : ℤ) else 0 := by
  suffices aux : ∀ N : ℕ, ∀ v : Fin m → ℤ, v ≠ 0 →
      (∑ i : Fin m, (v i).natAbs) = N →
      ∃ (U : Matrix (Fin m) (Fin m) ℤ) (g : ℕ),
        |U.det| = 1 ∧ 0 < g ∧
        ∀ i : Fin m, U.mulVec v i = if i = ⟨0, hm⟩ then (g : ℤ) else 0 from
    aux _ v hv rfl
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro v hv hN
    let nz : Finset (Fin m) := Finset.univ.filter (fun i => v i ≠ 0)
    have hnz : nz.Nonempty := by
      by_contra h
      apply hv
      funext i
      by_contra hi
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀⟩ := hnz
    by_cases huniq : ∀ j ∈ nz, j = i₀
    · have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      have hzero : ∀ j : Fin m, j ≠ i₀ → v j = 0 := by
        intro j hj
        by_contra hvj
        exact hj (huniq j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvj⟩))
      let z0 : Fin m := ⟨0, hm⟩
      let σ : Equiv.Perm (Fin m) := Equiv.swap z0 i₀
      let P : Matrix (Fin m) (Fin m) ℤ := (1 : Matrix (Fin m) (Fin m) ℤ).submatrix σ id
      let s : ℤ := if 0 ≤ v i₀ then 1 else -1
      let D : Matrix (Fin m) (Fin m) ℤ := Matrix.diagonal (Function.update (fun _ => (1 : ℤ)) z0 s)
      refine ⟨D * P, (v i₀).natAbs, ?_, Int.natAbs_pos.mpr hvi₀, ?_⟩
      · rw [Matrix.det_mul, abs_mul]
        have hP : |P.det| = 1 := by
          change |((1 : Matrix (Fin m) (Fin m) ℤ).submatrix σ id).det| = 1
          rw [Matrix.det_permute, Matrix.det_one, mul_one]
          cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
          | inl h => simp [h]
          | inr h => simp [h]
        have hD : |D.det| = 1 := by
          rw [Matrix.det_diagonal]
          have hprod : ∏ i : Fin m, Function.update (fun _ => (1 : ℤ)) z0 s i = s := by
            rw [Finset.prod_eq_single z0]
            · simp
            · intro i _ hi; simp [Function.update_of_ne hi]
            · intro h; exact absurd (Finset.mem_univ z0) h
          rw [hprod]
          dsimp only [s]; split_ifs <;> norm_num
        rw [hD, hP, mul_one]
      · intro i
        rw [← Matrix.mulVec_mulVec]
        simp only [D, Matrix.mulVec_diagonal]
        have hPv : P.mulVec v i = v (σ i) := by
          simp only [P, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
          simp
        rw [hPv]
        by_cases hi : i = z0
        · rw [hi, Function.update_self, if_pos rfl]
          simp only [σ, Equiv.swap_apply_left, s]
          split_ifs with hp <;> omega
        · rw [Function.update_of_ne hi, one_mul, if_neg (by simpa [z0] using hi)]
          apply hzero
          intro heq
          have := congrArg σ heq
          simp only [σ, Equiv.swap_apply_self, Equiv.swap_apply_right] at this
          exact hi this
    · push Not at huniq
      obtain ⟨j₀, hj₀, hne⟩ := huniq
      have hvi₀ : v i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      have hvj₀ : v j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
      have hex : ∃ a b : Fin m, a ≠ b ∧ v a ≠ 0 ∧ v b ≠ 0 ∧ (v a).natAbs ≤ (v b).natAbs := by
        by_cases hle : (v i₀).natAbs ≤ (v j₀).natAbs
        · exact ⟨i₀, j₀, hne.symm, hvi₀, hvj₀, hle⟩
        · exact ⟨j₀, i₀, hne, hvj₀, hvi₀, by omega⟩
      obtain ⟨a, b, hab, hva, hvb, hle⟩ := hex
      let q : ℤ := -(v b / v a)
      let E : Matrix (Fin m) (Fin m) ℤ := Matrix.transvection b a q
      let v' : Fin m → ℤ := E.mulVec v
      have hv'_eq : v' = Function.update v b (v b % v a) := by
        funext i
        have hmul : E.mulVec v i = v i + if i = b then q * v a else 0 := by
          have hEdef : E = 1 + Matrix.single b a q := rfl
          rw [hEdef, Matrix.add_mulVec, Matrix.one_mulVec]
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.single_apply]
          congr 1
          by_cases h : i = b
          · rw [if_pos h, Finset.sum_eq_single a]
            · simp [h]
            · intro j _ hj; simp [h, hj.symm]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · rw [if_neg h]; simp [Ne.symm h]
        rw [show v' i = E.mulVec v i from rfl, hmul]
        by_cases hi : i = b
        · rw [hi, Function.update_self, if_pos rfl]
          have hdm := Int.mul_ediv_add_emod (v b) (v a)
          dsimp only [q]
          linarith
        · rw [Function.update_of_ne hi, if_neg hi, add_zero]
      have hv'_ne : v' ≠ 0 := by
        intro hz
        have := congrFun hz a
        rw [hv'_eq, Function.update_of_ne hab] at this
        exact hva this
      have hrem_lt : (v b % v a).natAbs < (v b).natAbs := by
        have h1 : 0 ≤ v b % v a := Int.emod_nonneg (v b) hva
        have h2 : v b % v a < |v a| := Int.emod_lt_abs (v b) hva
        have h3 : ((v b % v a).natAbs : ℤ) < ((v a).natAbs : ℤ) := by
          rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_nonneg h1]
          exact h2
        have h4 : (v b % v a).natAbs < (v a).natAbs := by exact_mod_cast h3
        omega
      have hsum_lt : (∑ i : Fin m, (v' i).natAbs) < N := by
        rw [← hN, hv'_eq]
        exact sum_natAbs_update_lt v b (v b % v a) hrem_lt
      obtain ⟨U', g, hU'det, hg, hU'v⟩ := ih _ hsum_lt v' hv'_ne rfl
      refine ⟨U' * E, g, ?_, hg, ?_⟩
      · rw [Matrix.det_mul, abs_mul, hU'det, one_mul]
        have hE : E.det = 1 := Matrix.det_transvection_of_ne b a hab.symm q
        rw [hE]; norm_num
      · intro i
        rw [← Matrix.mulVec_mulVec]
        exact hU'v i

private lemma minor_mul_left {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℤ)
    (A : Matrix (Fin m) (Fin n) ℤ) (e : Fin m → Fin n) :
    minor (U * A) e = U.det * minor A e := by
  unfold minor
  have h : (U * A).submatrix id e = U * A.submatrix id e := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, Matrix.det_mul]

private lemma minor_mul_diag_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (s : Fin n → ℤ) (e : Fin m → Fin n) :
    minor (Matrix.of fun i j => A i j * s j) e = minor A e * ∏ i : Fin m, s (e i) := by
  unfold minor
  have h : (Matrix.of fun i j => A i j * s j).submatrix id e =
      A.submatrix id e * Matrix.diagonal (fun i => s (e i)) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]

private lemma minor_cons_diag_left {m n : ℕ} (c : Fin n → ℤ) (B : Matrix (Fin m) (Fin n) ℤ)
    (s0 : ℤ) (e : Fin (m + 1) → Fin n) :
    minor (Matrix.of (Fin.cons (fun j => s0 * c j) (fun i => B i))) e =
      s0 * minor (Matrix.of (Fin.cons c (fun i => B i))) e := by
  let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.diagonal (Fin.cons s0 (fun _ => 1))
  have hmat : Matrix.of (Fin.cons (fun j => s0 * c j) (fun i => B i)) =
      D * Matrix.of (Fin.cons c (fun i => B i)) := by
    ext i j
    refine Fin.cases ?_ ?_ i
    · simp [D, Matrix.diagonal_mul]
    · intro i'; simp [D, Matrix.diagonal_mul]
  rw [hmat, minor_mul_left]
  congr 1
  simp [D, Matrix.det_diagonal, Fin.prod_univ_succ]

private lemma rank_mul_unimodular {m n : ℕ} (U : Matrix (Fin m) (Fin m) ℤ)
    (hU : |U.det| = 1) (A : Matrix (Fin m) (Fin n) ℤ) :
    ((U * A).map (Int.cast : ℤ → ℚ)).rank = (A.map (Int.cast : ℤ → ℚ)).rank := by
  let Uq : Matrix (Fin m) (Fin m) ℚ := U.map (Int.cast : ℤ → ℚ)
  let Aq : Matrix (Fin m) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  have hmap : (U * A).map (Int.cast : ℤ → ℚ) = Uq * Aq := by
    ext i j
    simp [Uq, Aq, Matrix.mul_apply]
  have hdet : Uq.det = (U.det : ℚ) := by
    simpa [Uq] using ((Int.castRingHom ℚ).map_det U).symm
  have hdet_ne : Uq.det ≠ 0 := by
    rw [hdet]
    intro hz
    have hUz : U.det = 0 := by exact_mod_cast hz
    rw [hUz] at hU; norm_num at hU
  have hUnit : IsUnit Uq := (Matrix.isUnit_iff_isUnit_det Uq).mpr hdet_ne.isUnit
  rw [hmap]
  exact Matrix.rank_mul_eq_right_of_isUnit_det Uq Aq hdet_ne.isUnit

private lemma exists_nonzero_minor_of_rank {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (hr : (B.map (Int.cast : ℤ → ℚ)).rank = m) :
    ∃ e : Fin m → Fin n, minor B e ≠ 0 := by
  let Bq : Matrix (Fin m) (Fin n) ℚ := B.map (Int.cast : ℤ → ℚ)
  let cols : Fin n → (Fin m → ℚ) := fun j i => Bq i j
  have hrange : LinearMap.range Bq.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank ℚ (LinearMap.range Bq.mulVecLin) = Bq.rank := rfl
    rw [h1, hr, Module.finrank_pi]
    simp
  have hspan : Submodule.span ℚ (Set.range cols) = ⊤ := by
    rw [eq_top_iff, ← hrange]
    rintro w ⟨x, rfl⟩
    have hx : Bq.mulVec x = ∑ j : Fin n, x j • cols j := by
      funext i
      simp [Matrix.mulVec, dotProduct, cols, mul_comm]
    rw [Matrix.mulVecLin_apply, hx]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range cols)
  rw [hspan] at hs_span
  let _ : Fintype s := ((Set.finite_range cols).subset hs_sub).fintype
  let bas : Module.Basis s ℚ (Fin m → ℚ) :=
    Module.Basis.mk hs_li (by simpa [Subtype.range_coe_subtype] using hs_span.ge)
  have hcard : Fintype.card s = m := by
    have := Module.finrank_eq_card_basis bas
    rw [Module.finrank_pi] at this
    simpa using this.symm
  let eqv : Fin m ≃ s := Fintype.equivOfCardEq (by simp [hcard])
  have hpick : ∀ i : Fin m, ∃ j : Fin n, cols j = (eqv i).val := fun i => hs_sub (eqv i).property
  choose e he using hpick
  refine ⟨e, ?_⟩
  intro hzero
  let M : Matrix (Fin m) (Fin m) ℚ := Bq.submatrix id e
  have hMdet : M.det = 0 := by
    have hmap : M = (B.submatrix id e).map (Int.cast : ℤ → ℚ) := by
      ext i j; simp [M, Bq]
    rw [hmap]
    have : ((B.submatrix id e).map (Int.cast : ℤ → ℚ)).det = ((minor B e : ℤ) : ℚ) := by
      simpa [minor] using ((Int.castRingHom ℚ).map_det (B.submatrix id e)).symm
    rw [this, hzero, Int.cast_zero]
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hMdet
  have hdep : ∑ i : Fin m, v i • (eqv i).val = 0 := by
    funext r
    have hr' := congrFun hv_mul r
    simp only [Matrix.mulVec, dotProduct, M, Matrix.submatrix_apply,
      id_eq, Pi.zero_apply] at hr'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    convert hr' using 2 with i
    rw [← he i]
    simp [cols, mul_comm]
  have hli_eqv : LinearIndependent ℚ (fun i : Fin m => (eqv i).val) :=
    hs_li.comp eqv eqv.injective
  have hv_all : ∀ i : Fin m, v i = 0 :=
    Fintype.linearIndependent_iff.mp hli_eqv v hdep
  exact hv_ne (funext hv_all)

private lemma exists_extreme_maximizer {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (c : Fin n → ℤ) (v : Fin n → ℝ)
    (hv : ∀ j, 0 ≤ v j) (hker : ∀ i, ∑ j, (B i j : ℝ) * v j = 0) :
    ∃ u : Fin n → ℝ,
      (∀ j, 0 ≤ u j) ∧
      (∀ j, u j ≤ (⌈v j⌉ : ℝ)) ∧
      (∀ i, ∑ j, (B i j : ℝ) * u j = 0) ∧
      (∀ d : Fin n → ℝ, (∀ i, ∑ j, (B i j : ℝ) * d j = 0) →
        (∀ j, (∃ a : ℤ, u j = a) → d j = 0) → d = 0) ∧
      (∑ j, (c j : ℝ) * v j) ≤ (∑ j, (c j : ℝ) * u j) := by
  classical
  let K : Set (Fin n → ℝ) :=
    {u | (∀ i, ∑ j, (B i j : ℝ) * u j = 0) ∧ ∀ j, 0 ≤ u j ∧ u j ≤ (⌈v j⌉ : ℝ)}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {u : Fin n → ℝ | ∀ i, ∑ j, (B i j : ℝ) * u j = 0} := by
      have heq : {u : Fin n → ℝ | ∀ i, ∑ j, (B i j : ℝ) * u j = 0} =
          ⋂ i : Fin m, {u : Fin n → ℝ | ∑ j, (B i j : ℝ) * u j = 0} := by ext; simp
      rw [heq]
      refine isClosed_iInter fun i => isClosed_eq ?_ continuous_const
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    have h2 : IsClosed {u : Fin n → ℝ | ∀ j, 0 ≤ u j ∧ u j ≤ (⌈v j⌉ : ℝ)} := by
      have heq : {u : Fin n → ℝ | ∀ j, 0 ≤ u j ∧ u j ≤ (⌈v j⌉ : ℝ)} =
          Set.pi Set.univ (fun j => Set.Icc (0 : ℝ) (⌈v j⌉ : ℝ)) := by
        ext u; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
      rw [heq]
      exact isClosed_set_pi fun j _ => isClosed_Icc
    exact h1.inter h2
  have hK_sub : K ⊆ Set.pi Set.univ (fun j => Set.Icc (0 : ℝ) (⌈v j⌉ : ℝ)) := by
    intro u hu j _; exact hu.2 j
  have hK_compact : IsCompact K :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hK_closed hK_sub
  have hv_mem : v ∈ K := ⟨hker, fun j => ⟨hv j, Int.le_ceil (v j)⟩⟩
  let obj : (Fin n → ℝ) → ℝ := fun u => ∑ j, (c j : ℝ) * u j
  have hobj_cont : Continuous obj :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := hK_compact.exists_isMaxOn ⟨v, hv_mem⟩ hobj_cont.continuousOn
  let M : ℝ := obj u₀
  let Kmax : Set (Fin n → ℝ) := {u | u ∈ K ∧ obj u = M}
  have hu₀_Kmax : u₀ ∈ Kmax := ⟨hu₀_mem, rfl⟩
  let intSet : (Fin n → ℝ) → Finset (Fin n) :=
    fun u => Finset.univ.filter (fun j => ∃ a : ℤ, u j = a)
  let counts : Finset ℕ := (Finset.range (n + 1)).filter (fun k => ∃ u ∈ Kmax, (intSet u).card = k)
  have hcounts_ne : counts.Nonempty := by
    refine ⟨(intSet u₀).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, u₀, hu₀_Kmax, rfl⟩⟩
    have := (intSet u₀).card_le_univ
    simp at this
    omega
  obtain ⟨kmax, hkmax_mem, hkmax_ge⟩ := counts.exists_max_image id hcounts_ne
  obtain ⟨u, ⟨hu_K, hu_obj⟩, hu_card⟩ := (Finset.mem_filter.mp hkmax_mem).2
  refine ⟨u, fun j => (hu_K.2 j).1, fun j => (hu_K.2 j).2, hu_K.1, ?_, ?_⟩
  · intro d hd_ker hd_int
    by_contra hd_ne
    let F : Finset (Fin n) := Finset.univ.filter (fun j => d j ≠ 0)
    have hF_ne : F.Nonempty := by
      by_contra h
      apply hd_ne; funext j; by_contra hj
      exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hstrict : ∀ j ∈ F, 0 < u j ∧ u j < (⌈v j⌉ : ℝ) := by
      intro j hj
      have hdn : d j ≠ 0 := (Finset.mem_filter.mp hj).2
      have hni : ¬ ∃ a : ℤ, u j = a := fun ha => hdn (hd_int j ha)
      have hb := hu_K.2 j
      refine ⟨lt_of_le_of_ne hb.1 ?_, lt_of_le_of_ne hb.2 ?_⟩
      · intro h; exact hni ⟨0, by simpa using h.symm⟩
      · intro h; exact hni ⟨⌈v j⌉, h⟩
    -- First show obj d = 0 using small two-sided perturbation
    let rad : Fin n → ℝ := fun j => min (u j) ((⌈v j⌉ : ℝ) - u j) / |d j|
    have hrad_pos : ∀ j ∈ F, 0 < rad j := by
      intro j hj
      have hs := hstrict j hj
      have hdn : 0 < |d j| := abs_pos.mpr (Finset.mem_filter.mp hj).2
      exact div_pos (lt_min hs.1 (sub_pos.mpr hs.2)) hdn
    obtain ⟨j₁, hj₁, hrad_min⟩ := F.exists_min_image rad hF_ne
    let ε : ℝ := rad j₁
    have hε_pos : 0 < ε := hrad_pos j₁ hj₁
    have hpert : ∀ s : ℝ, |s| ≤ ε → (fun j => u j + s * d j) ∈ K := by
      intro s hs
      refine ⟨?_, ?_⟩
      · intro i
        have : (∑ j, (B i j : ℝ) * (u j + s * d j)) =
            (∑ j, (B i j : ℝ) * u j) + s * (∑ j, (B i j : ℝ) * d j) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hu_K.1 i, hd_ker i]; ring
      · intro j
        by_cases hj : j ∈ F
        · have hdn : 0 < |d j| := abs_pos.mpr (Finset.mem_filter.mp hj).2
          have hsd : |s * d j| ≤ min (u j) ((⌈v j⌉ : ℝ) - u j) := by
            rw [abs_mul]
            have h1 : |s| ≤ rad j := hs.trans (hrad_min j hj)
            have := mul_le_mul_of_nonneg_right h1 hdn.le
            rwa [div_mul_cancel₀ _ hdn.ne'] at this
          have hlo := (abs_le.mp (hsd.trans (min_le_left _ _))).1
          have hhi := (abs_le.mp (hsd.trans (min_le_right _ _))).2
          constructor <;> linarith
        · have hdz : d j = 0 := by
            by_contra h; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          simp [hdz, hu_K.2 j]
    have hobj_add : obj (fun j => u j + ε * d j) = obj u + ε * obj d := by
      simp only [obj, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    have hobj_sub : obj (fun j => u j + (-ε) * d j) = obj u + (-ε) * obj d := by
      simp only [obj, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    have hle1 : obj u + ε * obj d ≤ obj u := by
      rw [← hobj_add, hu_obj]
      exact hu₀_max (hpert ε (by rw [abs_of_pos hε_pos]))
    have hle2 : obj u + (-ε) * obj d ≤ obj u := by
      rw [← hobj_sub, hu_obj]
      exact hu₀_max (hpert (-ε) (by rw [abs_neg, abs_of_pos hε_pos]))
    have hobj_d : obj d = 0 := by nlinarith
    -- Now push in direction d until a coordinate hits 0 or ⌈v j⌉
    let step : Fin n → ℝ := fun j => if 0 < d j then ((⌈v j⌉ : ℝ) - u j) / d j else (-u j) / d j
    have hstep_pos : ∀ j ∈ F, 0 < step j := by
      intro j hj
      have hs := hstrict j hj
      have hdn : d j ≠ 0 := (Finset.mem_filter.mp hj).2
      dsimp only [step]
      split_ifs with hp
      · exact div_pos (sub_pos.mpr hs.2) hp
      · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hs.1) (lt_of_le_of_ne (le_of_not_gt hp) hdn)
    obtain ⟨j₀, hj₀, hstep_min⟩ := F.exists_min_image step hF_ne
    let t : ℝ := step j₀
    have ht_pos : 0 < t := hstep_pos j₀ hj₀
    let u' : Fin n → ℝ := fun j => u j + t * d j
    have hu'_K : u' ∈ K := by
      refine ⟨?_, ?_⟩
      · intro i
        have : (∑ j, (B i j : ℝ) * u' j) =
            (∑ j, (B i j : ℝ) * u j) + t * (∑ j, (B i j : ℝ) * d j) := by
          simp only [u', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hu_K.1 i, hd_ker i]; ring
      · intro j
        by_cases hj : j ∈ F
        · have hs := hstrict j hj
          have hdn : d j ≠ 0 := (Finset.mem_filter.mp hj).2
          have ht_le : t ≤ step j := hstep_min j hj
          dsimp only [u', step] at ht_le ⊢
          split_ifs at ht_le with hp
          · have hmul : t * d j ≤ (⌈v j⌉ : ℝ) - u j := (le_div_iff₀ hp).mp ht_le
            constructor <;> nlinarith
          · have hneg : d j < 0 := lt_of_le_of_ne (le_of_not_gt hp) hdn
            have hmul : -u j ≤ t * d j := by
              have := mul_le_mul_of_nonpos_right ht_le hneg.le
              rwa [div_mul_cancel₀ _ hneg.ne] at this
            constructor <;> nlinarith
        · have hdz : d j = 0 := by
            by_contra h; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          simp [u', hdz, hu_K.2 j]
    have hu'_obj : obj u' = M := by
      have : obj u' = obj u + t * obj d := by
        simp only [obj, u', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hu_obj, hobj_d]; ring
    have hsub : intSet u ⊆ intSet u' := by
      intro j hj
      have ha := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      simpa [u', hd_int j ha] using ha
    have hj₀_in : j₀ ∈ intSet u' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ?_⟩
      have hdn : d j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
      dsimp only [u', t, step]
      split_ifs with hp
      · exact ⟨⌈v j₀⌉, by rw [div_mul_cancel₀ _ hp.ne']; ring⟩
      · exact ⟨0, by rw [div_mul_cancel₀ _ hdn]; norm_num⟩
    have hj₀_not : j₀ ∉ intSet u := fun h =>
      (Finset.mem_filter.mp hj₀).2 (hd_int j₀ (Finset.mem_filter.mp h).2)
    have hcard_lt : (intSet u).card < (intSet u').card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun heq => hj₀_not (heq ▸ hj₀_in)⟩)
    have hmem' : (intSet u').card ∈ counts := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, u', ⟨hu'_K, hu'_obj⟩, rfl⟩
      have := (intSet u').card_le_univ
      simp at this
      omega
    have := hkmax_ge (intSet u').card hmem'
    dsimp only [id_eq] at this
    omega
  · change obj v ≤ obj u
    rw [hu_obj]
    exact hu₀_max hv_mem

end OMA_gip_H1_aux

theorem OMA.solution : OMA.R_g_ip_proximity_delta_minus_1_R2.H1 := by
  intro m n A D hm hD hr hb y hy k hk
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by have := k.isLt; omega⟩
  have hcol_ne : (fun i : Fin (m' + 1) => A i k) ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hk
    exact hi (congrFun h i)
  obtain ⟨U, g, hUdet, hg_pos, hUcol⟩ :=
    OMA_gip_H1_aux.unimodular_col (Nat.succ_pos m') (fun i => A i k) hcol_ne
  let A' : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℤ := U * A
  have hA'_minor : ∀ e, |OMA.S_g_ip_proximity_delta_minus_1.minor A' e| ≤ D := by
    intro e
    rw [OMA_gip_H1_aux.minor_mul_left, abs_mul, hUdet, one_mul]
    exact hb e
  have hA'_rank : (A'.map (Int.cast : ℤ → ℚ)).rank = m' + 1 := by
    rw [OMA_gip_H1_aux.rank_mul_unimodular U hUdet A, hr]
  have hA'_k : ∀ i : Fin (m' + 1), A' i k = if i = 0 then (g : ℤ) else 0 := by
    intro i
    change U.mulVec (fun r => A r k) i = if i = ⟨0, Nat.succ_pos m'⟩ then (g : ℤ) else 0
    exact hUcol i
  have hA'_ker : ∀ i : Fin (m' + 1), ∑ j : Fin (n' + 1), (A' i j : ℝ) * y j = 0 := by
    intro i
    have hsum : (∑ j : Fin (n' + 1), (A' i j : ℝ) * y j) =
        ∑ r : Fin (m' + 1), (U i r : ℝ) * (∑ j : Fin (n' + 1), (A r j : ℝ) * y j) := by
      simp only [A', Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    simp [hy]
  let c0 : Fin n' → ℤ := fun j => A' 0 (k.succAbove j)
  let B0 : Matrix (Fin m') (Fin n') ℤ := fun i j => A' i.succ (k.succAbove j)
  have hB0_rank : (B0.map (Int.cast : ℤ → ℚ)).rank = m' := by
    have hrange : LinearMap.range (A'.map (Int.cast : ℤ → ℚ)).mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have : Module.finrank ℚ (LinearMap.range (A'.map (Int.cast : ℤ → ℚ)).mulVecLin) =
          (A'.map (Int.cast : ℤ → ℚ)).rank := rfl
      rw [this, hA'_rank, Module.finrank_pi]; simp
    have hB0_surj : LinearMap.range (B0.map (Int.cast : ℤ → ℚ)).mulVecLin = ⊤ := by
      rw [eq_top_iff]
      intro w _
      let w' : Fin (m' + 1) → ℚ := Fin.cons 0 w
      have hw' : w' ∈ LinearMap.range (A'.map (Int.cast : ℤ → ℚ)).mulVecLin := by
        rw [hrange]; trivial
      obtain ⟨x, hx⟩ := hw'
      refine ⟨fun j => x (k.succAbove j), ?_⟩
      funext i
      have hi := congrFun hx i.succ
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, w',
        Fin.cons_succ] at hi ⊢
      rw [Fin.sum_univ_succAbove _ k] at hi
      have hzk : A' i.succ k = 0 := by rw [hA'_k]; simp
      simp only [hzk, Int.cast_zero, zero_mul, zero_add] at hi
      simpa [B0] using hi
    change Module.finrank ℚ (LinearMap.range (B0.map (Int.cast : ℤ → ℚ)).mulVecLin) = m'
    rw [hB0_surj, finrank_top, Module.finrank_pi]; simp
  obtain ⟨e0, he0⟩ := OMA_gip_H1_aux.exists_nonzero_minor_of_rank B0 hB0_rank
  have hB0_minor : ∀ e : Fin m' → Fin n',
      (g : ℤ) * |OMA.S_g_ip_proximity_delta_minus_1.minor B0 e| ≤ D := by
    intro e
    let e' : Fin (m' + 1) → Fin (n' + 1) := Fin.cons k (fun i => k.succAbove (e i))
    have hdet : OMA.S_g_ip_proximity_delta_minus_1.minor A' e' =
        (g : ℤ) * OMA.S_g_ip_proximity_delta_minus_1.minor B0 e := by
      unfold OMA.S_g_ip_proximity_delta_minus_1.minor
      rw [Matrix.det_succ_column_zero]
      rw [Finset.sum_eq_single 0]
      · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, id_eq, e',
          Fin.cons_zero, hA'_k, ↓reduceIte]
        congr 1
      · intro i _ hi
        simp only [Matrix.submatrix_apply, id_eq, e', Fin.cons_zero, hA'_k, hi, ↓reduceIte,
          mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hbound := hA'_minor e'
    rw [hdet, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ g)] at hbound
    exact hbound
  have hg_le_D : g ≤ D := by
    have h1 := hB0_minor e0
    have h2 : (1 : ℤ) ≤ |OMA.S_g_ip_proximity_delta_minus_1.minor B0 e0| :=
      Int.one_le_abs he0
    have h3 : (g : ℤ) ≤ (D : ℤ) := by nlinarith
    exact_mod_cast h3
  have hcons0_minor : ∀ e : Fin (m' + 1) → Fin n',
      |OMA.S_g_ip_proximity_delta_minus_1.minor (Matrix.of (Fin.cons c0 (fun i => B0 i))) e| ≤ D := by
    intro e
    have heq : OMA.S_g_ip_proximity_delta_minus_1.minor (Matrix.of (Fin.cons c0 (fun i => B0 i))) e =
        OMA.S_g_ip_proximity_delta_minus_1.minor A' (fun i => k.succAbove (e i)) := by
      unfold OMA.S_g_ip_proximity_delta_minus_1.minor
      congr 1
      ext i j
      refine Fin.cases ?_ ?_ i
      · simp [c0]
      · intro i'; simp [B0]
    rw [heq]
    exact hA'_minor _
  let s0 : ℤ := if 0 ≤ y k then -1 else 1
  have hs0_abs : |s0| = 1 := by dsimp only [s0]; split_ifs <;> norm_num
  have hs0_sq : s0 * s0 = 1 := by dsimp only [s0]; split_ifs <;> norm_num
  let c1 : Fin n' → ℤ := fun j => s0 * c0 j
  let sj : Fin n' → ℤ := fun j => if 0 ≤ y (k.succAbove j) then 1 else -1
  have hsj_abs : ∀ j, |sj j| = 1 := fun j => by dsimp only [sj]; split_ifs <;> norm_num
  have hsj_sq : ∀ j, sj j * sj j = 1 := fun j => by dsimp only [sj]; split_ifs <;> norm_num
  let B : Matrix (Fin m') (Fin n') ℤ := Matrix.of fun i j => B0 i j * sj j
  let c : Fin n' → ℤ := fun j => c1 j * sj j
  let v : Fin n' → ℝ := fun j => (sj j : ℝ) * y (k.succAbove j)
  have hv_nn : ∀ j, 0 ≤ v j := by
    intro j; dsimp only [v, sj]; split_ifs with hp <;> push_cast <;> linarith
  have hB_minor_abs : ∀ e, |OMA.S_g_ip_proximity_delta_minus_1.minor B e| =
      |OMA.S_g_ip_proximity_delta_minus_1.minor B0 e| := by
    intro e
    rw [OMA_gip_H1_aux.minor_mul_diag_right, abs_mul]
    have hp : |∏ i : Fin m', sj (e i)| = 1 := by
      rw [Finset.abs_prod]; simp [hsj_abs]
    rw [hp, mul_one]
  have hB_ex : ∃ e, OMA.S_g_ip_proximity_delta_minus_1.minor B e ≠ 0 := by
    refine ⟨e0, ?_⟩
    intro hz
    have h := hB_minor_abs e0
    rw [hz, abs_zero] at h
    exact he0 (abs_eq_zero.mp h.symm)
  have hB_bound : ∀ e, (g : ℤ) * |OMA.S_g_ip_proximity_delta_minus_1.minor B e| ≤ D := by
    intro e; rw [hB_minor_abs]; exact hB0_minor e
  have hcons_bound : ∀ e,
      |OMA.S_g_ip_proximity_delta_minus_1.minor (Matrix.of (Fin.cons c (fun i => B i))) e| ≤ D := by
    intro e
    have hfac : Matrix.of (Fin.cons c (fun i => B i)) =
        Matrix.of fun i j => (Matrix.of (Fin.cons c1 (fun i => B0 i))) i j * sj j := by
      ext i j
      refine Fin.cases ?_ ?_ i
      · simp [c]
      · intro i'; simp [B]
    rw [hfac, OMA_gip_H1_aux.minor_mul_diag_right, abs_mul]
    have hp : |∏ i : Fin (m' + 1), sj (e i)| = 1 := by
      rw [Finset.abs_prod]; simp [hsj_abs]
    rw [hp, mul_one]
    rw [OMA_gip_H1_aux.minor_cons_diag_left, abs_mul, hs0_abs, one_mul]
    exact hcons0_minor e
  have hBv : ∀ i, ∑ j : Fin n', (B i j : ℝ) * v j = 0 := by
    intro i
    have hi := hA'_ker i.succ
    rw [Fin.sum_univ_succAbove _ k] at hi
    have hzk : A' i.succ k = 0 := by rw [hA'_k]; simp
    simp only [hzk, Int.cast_zero, zero_mul, zero_add] at hi
    have heq : (∑ j : Fin n', (B i j : ℝ) * v j) =
        ∑ j : Fin n', (A' i.succ (k.succAbove j) : ℝ) * y (k.succAbove j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : ((sj j : ℝ) * (sj j : ℝ)) = 1 := by exact_mod_cast hsj_sq j
      dsimp only [B, B0, v, Matrix.of_apply]
      push_cast
      calc (A' i.succ (k.succAbove j) : ℝ) * (sj j : ℝ) * ((sj j : ℝ) * y (k.succAbove j))
          = (A' i.succ (k.succAbove j) : ℝ) * ((sj j : ℝ) * (sj j : ℝ)) * y (k.succAbove j) := by ring
        _ = (A' i.succ (k.succAbove j) : ℝ) * y (k.succAbove j) := by rw [hsq, mul_one]
    rw [heq, hi]
  have hcv : (∑ j : Fin n', (c j : ℝ) * v j) = (g : ℝ) * |y k| := by
    have h0 := hA'_ker 0
    rw [Fin.sum_univ_succAbove _ k] at h0
    have hgk : A' 0 k = (g : ℤ) := by rw [hA'_k]; simp
    simp only [hgk, Int.cast_natCast] at h0
    have heq : (∑ j : Fin n', (c j : ℝ) * v j) =
        (s0 : ℝ) * ∑ j : Fin n', (A' 0 (k.succAbove j) : ℝ) * y (k.succAbove j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : ((sj j : ℝ) * (sj j : ℝ)) = 1 := by exact_mod_cast hsj_sq j
      dsimp only [c, c1, c0, v]
      push_cast
      calc (s0 : ℝ) * (A' 0 (k.succAbove j) : ℝ) * (sj j : ℝ) * ((sj j : ℝ) * y (k.succAbove j))
          = (s0 : ℝ) * ((A' 0 (k.succAbove j) : ℝ) * ((sj j : ℝ) * (sj j : ℝ)) * y (k.succAbove j)) := by ring
        _ = (s0 : ℝ) * ((A' 0 (k.succAbove j) : ℝ) * y (k.succAbove j)) := by rw [hsq, mul_one]
    rw [heq]
    have hsum_eq : (∑ j : Fin n', (A' 0 (k.succAbove j) : ℝ) * y (k.succAbove j)) =
        -(g : ℝ) * y k := by linarith
    rw [hsum_eq]
    dsimp only [s0]
    split_ifs with hp
    · rw [abs_of_nonneg hp]; push_cast; ring
    · rw [abs_of_neg (lt_of_not_ge hp)]; push_cast; ring
  obtain ⟨u, hu_nn, hu_ub, hBu, huniq, hprice⟩ :=
    OMA_gip_H1_aux.exists_extreme_maximizer B c v hv_nn hBv
  refine ⟨g, B, c, u, hg_pos, hg_le_D, hB_ex, hB_bound, hcons_bound, hu_nn, hBu, huniq,
    hcv ▸ hprice, ?_⟩
  intro x hx_ker hx_box hx_dvd hx_pos hx_ub
  obtain ⟨q, hq⟩ := hx_dvd
  have hq_pos : 1 ≤ q := by nlinarith
  have hq_ub : q ≤ ⌈|y k|⌉ := by nlinarith
  let w : Fin (n' + 1) → ℤ := k.insertNth (-s0 * q) (fun j => sj j * x j)
  have hw_k : w k = -s0 * q := by simp [w]
  have hw_succ : ∀ j : Fin n', w (k.succAbove j) = sj j * x j := fun j => by simp [w]
  have hw_ne : w ≠ 0 := by
    intro hz
    have h := congrFun hz k
    rw [hw_k] at h
    dsimp only [s0] at h
    by_cases hp : 0 ≤ y k <;> simp [hp] at h <;> omega
  have hA'w : ∀ i : Fin (m' + 1), ∑ j : Fin (n' + 1), (A' i j : ℝ) * (w j : ℝ) = 0 := by
    intro i
    rw [Fin.sum_univ_succAbove _ k]
    refine Fin.cases ?_ ?_ i
    · have hgk : A' 0 k = (g : ℤ) := by rw [hA'_k]; simp
      simp only [hgk, Int.cast_natCast, hw_k, hw_succ]
      have hterm : (∑ j : Fin n', (A' 0 (k.succAbove j) : ℝ) * ((sj j * x j : ℤ) : ℝ)) =
          (s0 : ℝ) * ∑ j : Fin n', (c j : ℝ) * (x j : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsq : ((s0 : ℝ) * (s0 : ℝ)) = 1 := by exact_mod_cast hs0_sq
        dsimp only [c, c1, c0]
        push_cast
        calc (A' 0 (k.succAbove j) : ℝ) * ((sj j : ℝ) * (x j : ℝ))
            = ((s0 : ℝ) * (s0 : ℝ)) * ((A' 0 (k.succAbove j) : ℝ) * (sj j : ℝ) * (x j : ℝ)) := by
              rw [hsq, one_mul, mul_assoc]
          _ = (s0 : ℝ) * ((s0 : ℝ) * (A' 0 (k.succAbove j) : ℝ) * (sj j : ℝ) * (x j : ℝ)) := by ring
      rw [hterm]
      have hqR : (∑ j : Fin n', (c j : ℝ) * (x j : ℝ)) = (g : ℝ) * (q : ℝ) := by
        exact_mod_cast hq
      rw [hqR]; push_cast; ring
    · intro i'
      have hzk : A' i'.succ k = 0 := by rw [hA'_k]; simp
      simp only [hzk, Int.cast_zero, zero_mul, zero_add, hw_succ]
      have hxR : (∑ j : Fin n', (B i' j : ℝ) * (x j : ℝ)) = 0 := by exact_mod_cast hx_ker i'
      rw [← hxR]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [B, B0, Matrix.of_apply]; push_cast; ring
  have hAw : ∀ i : Fin (m' + 1), ∑ j : Fin (n' + 1), (A i j : ℝ) * (w j : ℝ) = 0 := by
    let Ur : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ := U.map (Int.cast : ℤ → ℝ)
    let Ar : Matrix (Fin (m' + 1)) (Fin (n' + 1)) ℝ := A.map (Int.cast : ℤ → ℝ)
    let wr : Fin (n' + 1) → ℝ := fun j => (w j : ℝ)
    have hdet : Ur.det = (U.det : ℝ) := by
      simpa [Ur] using ((Int.castRingHom ℝ).map_det U).symm
    have hdet_ne : Ur.det ≠ 0 := by
      rw [hdet]
      intro hz
      have hUz : U.det = 0 := by exact_mod_cast hz
      rw [hUz] at hUdet; norm_num at hUdet
    have hprod : Ur.mulVec (Ar.mulVec wr) = 0 := by
      funext i
      have hi := hA'w i
      simp only [Matrix.mulVec, dotProduct, Ur, Ar, wr, Matrix.map_apply, Pi.zero_apply]
      have hsum : (∑ r : Fin (m' + 1), (U i r : ℝ) * (∑ j : Fin (n' + 1), (A r j : ℝ) * (w j : ℝ))) =
          ∑ j : Fin (n' + 1), (A' i j : ℝ) * (w j : ℝ) := by
        simp only [A', Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring
      rw [hsum, hi]
    have hzero : Ar.mulVec wr = 0 := by
      have h1 : Ur⁻¹.mulVec (Ur.mulVec (Ar.mulVec wr)) = 0 := by rw [hprod, Matrix.mulVec_zero]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_ne.isUnit, Matrix.one_mulVec] at h1
      exact h1
    intro i
    simpa [Matrix.mulVec, dotProduct, Ar, wr] using congrFun hzero i
  refine ⟨w, hw_ne, hAw, ?_⟩
  intro j
  refine k.succAboveCases ?_ ?_ j
  · rw [hw_k]
    dsimp only [s0]
    split_ifs with hp
    · rw [abs_of_nonneg hp] at hq_ub
      constructor
      · have : min 0 (y k) = 0 := min_eq_left hp
        rw [this, Int.floor_zero]; omega
      · have : max 0 (y k) = y k := max_eq_right hp
        rw [this]; omega
    · have hn : y k < 0 := lt_of_not_ge hp
      rw [abs_of_neg hn] at hq_ub
      constructor
      · have : min 0 (y k) = y k := min_eq_right hn.le
        rw [this]
        have hf : ⌊y k⌋ = -⌈-y k⌉ := by rw [Int.ceil_neg, neg_neg]
        rw [hf]; omega
      · have : max 0 (y k) = 0 := max_eq_left hn.le
        rw [this, Int.ceil_zero]; omega
  · intro j'
    rw [hw_succ]
    have hx_ceil : x j' ≤ ⌈v j'⌉ := by
      have h1 : ⌈u j'⌉ ≤ ⌈(⌈v j'⌉ : ℝ)⌉ := Int.ceil_mono (hu_ub j')
      rw [Int.ceil_intCast] at h1
      exact (hx_box j').2.trans h1
    have hx_nn : 0 ≤ x j' := (hx_box j').1
    dsimp only [sj, v] at hx_ceil ⊢
    by_cases hp : 0 ≤ y (k.succAbove j')
    · simp only [hp, ↓reduceIte, Int.cast_one, one_mul] at hx_ceil ⊢
      constructor
      · rw [min_eq_left hp, Int.floor_zero]; omega
      · rw [max_eq_right hp]; exact hx_ceil
    · have hn : y (k.succAbove j') < 0 := lt_of_not_ge hp
      simp only [hp, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hx_ceil ⊢
      constructor
      · rw [min_eq_right hn.le]
        have hf : ⌊y (k.succAbove j')⌋ = -⌈-y (k.succAbove j')⌉ := by
          rw [Int.ceil_neg, neg_neg]
        rw [hf]; omega
      · rw [max_eq_left hn.le, Int.ceil_zero]; omega
