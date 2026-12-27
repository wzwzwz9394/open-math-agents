import OMAReductions.R_g_ip_proximity_delta_minus_1_R1_H2_R1

-- Step g-ip-proximity-delta-minus-1.R1.H2.R1.H2: hypothesis H2 of reduction g-ip-proximity-delta-minus-1.R1.H2.R1
-- Credit: @csjune

namespace OMA.P_g_ip_proximity_delta_minus_1_R1_H2_R1_H2

open Matrix Finset

/-! ### Part 1: Unimodular matrices and primitive row completion -/

private lemma unimodular_inv {d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ)
    (hU : U.det = 1 ∨ U.det = -1) :
    ∃ V : Matrix (Fin d) (Fin d) ℤ,
      U * V = 1 ∧ V * U = 1 ∧ (V.det = 1 ∨ V.det = -1) := by
  set V : Matrix (Fin d) (Fin d) ℤ := U.det • U.adjugate
  refine ⟨V, ?_, ?_, ?_⟩
  · dsimp [V]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
    rcases hU with h | h <;> simp [h]
  · dsimp [V]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul]
    rcases hU with h | h <;> simp [h]
  · have hmul : U.det * V.det = 1 := by
      dsimp [V]
      rw [← Matrix.det_mul, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
      rcases hU with h | h <;> simp [h]
    rcases hU with h | h
    · left; rw [h, one_mul] at hmul; exact hmul
    · right; rw [h] at hmul; omega

private lemma abs_det_eq_one_iff {d : ℕ} (U : Matrix (Fin d) (Fin d) ℤ) :
    |U.det| = 1 ↔ U.det = 1 ∨ U.det = -1 := abs_eq (by decide : (0 : ℤ) ≤ 1)

private lemma abs_det_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix β β ℤ) (e₁ e₂ : α ≃ β) :
    |(M.submatrix e₁ e₂).det| = |M.det| := by
  let σ : Equiv.Perm α := e₂.trans e₁.symm
  have h1 : M.submatrix e₁ e₂ = (M.submatrix e₁ e₁).submatrix id σ := by
    ext i j; simp [σ]
  rw [h1, Matrix.det_permute' σ, Matrix.det_submatrix_equiv_self e₁ M, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma gcd_fin_succ {d : ℕ} (f : Fin (d + 1) → ℕ) :
    Finset.univ.gcd f = Nat.gcd (f 0) (Finset.univ.gcd fun j : Fin d => f j.succ) := by
  rw [Fin.univ_succ, Finset.gcd_cons, Finset.map_eq_image, Finset.gcd_image]
  rfl

private lemma exists_unimodular_first_row :
    ∀ {d : ℕ} (r : Fin (d + 1) → ℤ),
      Finset.univ.gcd (fun j => (r j).natAbs) = 1 →
      ∃ U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ,
        (U.det = 1 ∨ U.det = -1) ∧ ∀ j, U 0 j = r j
  | 0, r, hg => by
    have h0 : (r 0).natAbs = 1 := by simpa using hg
    have hr : r 0 = 1 ∨ r 0 = -1 := Int.natAbs_eq_iff.mp h0
    refine ⟨Matrix.of fun _ _ => r 0, ?_, fun j => by fin_cases j; rfl⟩
    simpa [Matrix.det_fin_one] using hr
  | d + 1, r, hg => by
    let r' : Fin (d + 1) → ℤ := fun j => r j.succ
    let g : ℕ := Finset.univ.gcd (fun j => (r' j).natAbs)
    have hsplit : Nat.gcd (r 0).natAbs g = 1 := by
      have := gcd_fin_succ (fun j : Fin (d + 2) => (r j).natAbs)
      rw [hg] at this
      exact this.symm
    by_cases hg0 : g = 0
    · have hr0_abs : (r 0).natAbs = 1 := by simpa [hg0] using hsplit
      have hr0 : r 0 = 1 ∨ r 0 = -1 := Int.natAbs_eq_iff.mp hr0_abs
      have hr'_zero : ∀ j : Fin (d + 1), r j.succ = 0 := by
        intro j
        have hdvd : g ∣ (r' j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
        rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
        exact hdvd
      refine ⟨Matrix.diagonal (Fin.cons (r 0) fun _ => (1 : ℤ)), ?_, ?_⟩
      · rw [Matrix.det_diagonal, Fin.prod_univ_succ]
        simpa using hr0
      · intro j
        refine Fin.cases ?_ ?_ j
        · simp [Matrix.diagonal]
        · intro k
          simp [Matrix.diagonal, hr'_zero k, Ne.symm (Fin.succ_ne_zero k)]
    · have hg_pos : 0 < g := Nat.pos_of_ne_zero hg0
      let p : Fin (d + 1) → ℤ := fun j => r' j / (g : ℤ)
      have hp_mul : ∀ j : Fin (d + 1), (g : ℤ) * p j = r' j := by
        intro j
        have hdvd : (g : ℤ) ∣ r' j := by
          have hnat : g ∣ (r' j).natAbs := Finset.gcd_dvd (Finset.mem_univ j)
          exact Int.natCast_dvd.mpr hnat
        exact Int.mul_ediv_cancel' hdvd
      have hp_gcd : Finset.univ.gcd (fun j => (p j).natAbs) = 1 := by
        have h1 : g * Finset.univ.gcd (fun j => (p j).natAbs) = g := by
          calc
            g * Finset.univ.gcd (fun j => (p j).natAbs)
                = Finset.univ.gcd (fun j => g * (p j).natAbs) := by
                  rw [Finset.gcd_mul_left]; simp
            _ = Finset.univ.gcd (fun j => (r' j).natAbs) := by
                congr 1; ext j
                rw [← hp_mul j, Int.natAbs_mul, Int.natAbs_natCast]
            _ = g := rfl
        have := Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans (mul_one g).symm)
        exact this
      obtain ⟨W, hWdet, hW0⟩ := exists_unimodular_first_row p hp_gcd
      have hbez : (1 : ℤ) = r 0 * Int.gcdA (r 0) (g : ℤ) + (g : ℤ) * Int.gcdB (r 0) (g : ℤ) := by
        have h := Int.gcd_eq_gcd_ab (r 0) (g : ℤ)
        have hgcd_eq : Int.gcd (r 0) (g : ℤ) = 1 := by
          simpa [Int.gcd] using hsplit
        rw [hgcd_eq] at h
        exact h
      let a : ℤ := Int.gcdA (r 0) (g : ℤ)
      let b : ℤ := Int.gcdB (r 0) (g : ℤ)
      let M₂ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℤ :=
        Matrix.of fun i j =>
          if i = 0 then
            if j = 0 then r 0 else if j = 1 then (g : ℤ) else 0
          else if i = 1 then
            if j = 0 then -b else if j = 1 then a else 0
          else
            if i = j then 1 else 0
      let BW : Matrix (Fin (d + 2)) (Fin (d + 2)) ℤ :=
        Matrix.of fun i j =>
          Fin.cases
            (Fin.cases (1 : ℤ) (fun _ => 0) j)
            (fun i' => Fin.cases (0 : ℤ) (fun j' => W i' j') j)
            i
      have hBW_det : BW.det = W.det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have hrest : ∀ j : Fin (d + 1), BW 0 j.succ = 0 := fun j => rfl
        simp only [Fin.val_zero, pow_zero, one_mul, hrest, mul_zero, zero_mul,
          Finset.sum_const_zero, add_zero]
        have h00 : BW 0 0 = 1 := rfl
        rw [h00, one_mul]
        rfl
      have hM₂_det : M₂.det = 1 := by
        let e : Fin 2 ⊕ Fin d ≃ Fin (d + 2) :=
          (finSumFinEquiv (m := 2) (n := d)).trans (finCongr (by omega))
        have he0 : e (Sum.inl 0) = (0 : Fin (d + 2)) := by ext; rfl
        have he1 : e (Sum.inl 1) = (1 : Fin (d + 2)) := by ext; rfl
        have her0 : ∀ j : Fin d, e (Sum.inr j) ≠ (0 : Fin (d + 2)) := fun j h => by
          have := congrArg Fin.val h; change 2 + j.val = 0 at this; omega
        have her1 : ∀ j : Fin d, e (Sum.inr j) ≠ (1 : Fin (d + 2)) := fun j h => by
          have := congrArg Fin.val h; change 2 + j.val = 1 at this; omega
        have h01 : (0 : Fin (d + 2)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
        have hsub : M₂.submatrix e e =
            Matrix.fromBlocks !![r 0, (g : ℤ); -b, a] 0 0 (1 : Matrix (Fin d) (Fin d) ℤ) := by
          ext x y
          cases x with
          | inl i =>
            cases y with
            | inl j =>
              fin_cases i <;> fin_cases j <;>
                simp [M₂, he0, he1, h01.symm]
            | inr j =>
              fin_cases i <;> simp [M₂, he0, he1, her0 j, her1 j, h01.symm]
          | inr i =>
            cases y with
            | inl j =>
              fin_cases j <;> simp [M₂, he0, he1, her0 i, her1 i]
            | inr j =>
              simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
                M₂, Matrix.of_apply, her0 i, her1 i, ↓reduceIte]
              have hinj : e (Sum.inr i) = e (Sum.inr j) ↔ i = j := by
                constructor
                · intro h; exact Sum.inr.inj (e.injective h)
                · intro h; rw [h]
              simp [hinj]
        have hd := Matrix.det_submatrix_equiv_self e M₂
        rw [← hd, hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        linarith [hbez]
      refine ⟨M₂ * BW, ?_, ?_⟩
      · rw [Matrix.det_mul, hM₂_det, one_mul, hBW_det]
        exact hWdet
      · intro j
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have htail : ∀ k : Fin d, M₂ 0 k.succ.succ * BW k.succ.succ j = 0 := by
          intro k
          have hk0 : k.succ.succ ≠ (0 : Fin (d + 2)) := Fin.succ_ne_zero _
          have hk1 : k.succ.succ ≠ (1 : Fin (d + 2)) := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [M₂, hk0, hk1]
        simp only [htail, Finset.sum_const_zero, add_zero]
        have hm00 : M₂ 0 0 = r 0 := by simp [M₂]
        have hm01 : M₂ 0 (Fin.succ 0) = (g : ℤ) := by
          have h1 : (Fin.succ 0 : Fin (d + 2)) = 1 := by ext; rfl
          rw [h1]
          have h01 : (1 : Fin (d + 2)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
          simp [M₂, h01]
        rw [hm00, hm01]
        refine Fin.cases ?_ ?_ j
        · have hbw00 : BW 0 0 = 1 := rfl
          have hbw10 : BW (Fin.succ 0) 0 = 0 := rfl
          rw [hbw00, hbw10]
          ring
        · intro k
          simp only [BW, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
          rw [hW0 k, hp_mul k]

private lemma exists_unimodular_kill_row {s : ℕ} (r : Fin (s + 1) → ℤ) (hr : r ≠ 0) :
    ∃ (g : ℤ) (V Vinv : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ),
      g ≠ 0 ∧ V * Vinv = 1 ∧ Vinv * V = 1 ∧ (V.det = 1 ∨ V.det = -1) ∧
      (∑ k, r k * V k 0 = g) ∧ (∀ j : Fin s, ∑ k, r k * V k j.succ = 0) := by
  let g : ℕ := Finset.univ.gcd (fun j => (r j).natAbs)
  have hg_pos : 0 < g := by
    by_contra h
    have hg0 : g = 0 := by omega
    apply hr
    ext j
    have hd := Finset.gcd_dvd (f := fun j => (r j).natAbs) (Finset.mem_univ j)
    rw [show Finset.univ.gcd (fun j => (r j).natAbs) = 0 from hg0, zero_dvd_iff,
      Int.natAbs_eq_zero] at hd
    exact hd
  let p : Fin (s + 1) → ℤ := fun j => r j / (g : ℤ)
  have hp_mul : ∀ j, (g : ℤ) * p j = r j := fun j =>
    Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ j)))
  have hp_gcd : Finset.univ.gcd (fun j => (p j).natAbs) = 1 := by
    have h1 : g * Finset.univ.gcd (fun j => (p j).natAbs) = g := by
      calc
        g * Finset.univ.gcd (fun j => (p j).natAbs)
            = Finset.univ.gcd (fun j => g * (p j).natAbs) := by
              rw [Finset.gcd_mul_left]; simp
        _ = Finset.univ.gcd (fun j => (r j).natAbs) := by
            congr 1; ext j; rw [← hp_mul j, Int.natAbs_mul, Int.natAbs_natCast]
        _ = g := rfl
    exact Nat.eq_of_mul_eq_mul_left hg_pos (h1.trans (mul_one g).symm)
  obtain ⟨U, hUdet, hU0⟩ := exists_unimodular_first_row p hp_gcd
  obtain ⟨V, hUV, hVU, hVdet⟩ := unimodular_inv U hUdet
  refine ⟨(g : ℤ), V, U, by positivity, hVU, hUV, hVdet, ?_, ?_⟩
  · calc
      ∑ k, r k * V k 0 = ∑ k, ((g : ℤ) * U 0 k) * V k 0 := by
          congr 1; ext k; rw [hU0 k, hp_mul k]
      _ = (g : ℤ) * ∑ k, U 0 k * V k 0 := by
          rw [Finset.mul_sum]; congr 1; ext k; ring
      _ = (g : ℤ) * (U * V) 0 0 := rfl
      _ = (g : ℤ) := by rw [hUV]; simp
  · intro j
    calc
      ∑ k, r k * V k j.succ = ∑ k, ((g : ℤ) * U 0 k) * V k j.succ := by
          congr 1; ext k; rw [hU0 k, hp_mul k]
      _ = (g : ℤ) * ∑ k, U 0 k * V k j.succ := by
          rw [Finset.mul_sum]; congr 1; ext k; ring
      _ = (g : ℤ) * (U * V) 0 j.succ := rfl
      _ = 0 := by rw [hUV]; simp [Ne.symm (Fin.succ_ne_zero j)]

/-! ### Part 2: Unimodular kernel basis for integer matrices -/

private lemma rank_mul_unimodular {m s : ℕ} (B : Matrix (Fin m) (Fin s) ℤ)
    (V Vinv : Matrix (Fin s) (Fin s) ℤ) (hVV : V * Vinv = 1) (_hVV' : Vinv * V = 1) :
    ((B * V).map (Int.cast : ℤ → ℚ)).rank = (B.map (Int.cast : ℤ → ℚ)).rank := by
  let BQ := B.map (Int.cast : ℤ → ℚ)
  let VQ := V.map (Int.cast : ℤ → ℚ)
  let VQinv := Vinv.map (Int.cast : ℤ → ℚ)
  have hmul : (B * V).map (Int.cast : ℤ → ℚ) = BQ * VQ := by
    change (B * V).map (Int.castRingHom ℚ) = B.map (Int.castRingHom ℚ) * V.map (Int.castRingHom ℚ)
    exact Matrix.map_mul
  have h1 : VQ * VQinv = 1 := by
    have h : (V * Vinv).map (Int.castRingHom ℚ) =
        V.map (Int.castRingHom ℚ) * Vinv.map (Int.castRingHom ℚ) := Matrix.map_mul
    change V.map (Int.castRingHom ℚ) * Vinv.map (Int.castRingHom ℚ) = 1
    rw [← h, hVV]; simp [Matrix.map_one]
  have hrange : LinearMap.range (BQ * VQ).mulVecLin = LinearMap.range BQ.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨VQ.mulVec x, by rw [Matrix.mulVec_mulVec]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨VQinv.mulVec x, by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h1, Matrix.mul_one]⟩
  rw [hmul]
  change Module.finrank ℚ (LinearMap.range (BQ * VQ).mulVecLin) =
    Module.finrank ℚ (LinearMap.range BQ.mulVecLin)
  rw [hrange]

private lemma rank_cons_zero_row {m s : ℕ} (B : Matrix (Fin (m + 1)) (Fin s) ℤ)
    (h0 : ∀ j, B 0 j = 0) :
    (B.map (Int.cast : ℤ → ℚ)).rank =
      ((Matrix.of fun (i : Fin m) (j : Fin s) => B i.succ j).map (Int.cast : ℤ → ℚ)).rank := by
  let M := B.map (Int.cast : ℤ → ℚ)
  let M' := (Matrix.of fun (i : Fin m) (j : Fin s) => B i.succ j).map (Int.cast : ℤ → ℚ)
  have hker : LinearMap.ker M.mulVecLin = LinearMap.ker M'.mulVecLin := by
    ext x
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Matrix.mulVec, dotProduct,
      Pi.zero_apply]
    constructor
    · intro hx i; exact hx i.succ
    · intro hx i
      refine Fin.cases ?_ hx i
      simp [M, h0]
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker M'.mulVecLin
  rw [hker] at h1
  change Module.finrank ℚ (LinearMap.range M.mulVecLin) =
    Module.finrank ℚ (LinearMap.range M'.mulVecLin)
  omega

private lemma rank_pivot_block {m s : ℕ} (M : Matrix (Fin (m + 1)) (Fin (s + 1)) ℤ)
    (g : ℤ) (hg : g ≠ 0) (h00 : M 0 0 = g) (h0s : ∀ j : Fin s, M 0 j.succ = 0) :
    (M.map (Int.cast : ℤ → ℚ)).rank =
      ((Matrix.of fun (i : Fin m) (j : Fin s) => M i.succ j.succ).map (Int.cast : ℤ → ℚ)).rank + 1 := by
  let MQ := M.map (Int.cast : ℤ → ℚ)
  let M'Q := (Matrix.of fun (i : Fin m) (j : Fin s) => M i.succ j.succ).map (Int.cast : ℤ → ℚ)
  have hgQ : (g : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hg
  have hker_eq :
      Module.finrank ℚ (LinearMap.ker MQ.mulVecLin) =
        Module.finrank ℚ (LinearMap.ker M'Q.mulVecLin) := by
    have hzero : ∀ x : LinearMap.ker MQ.mulVecLin, x.1 0 = 0 := by
      intro x
      have hx := congrFun x.2 0
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
        Fin.sum_univ_succ] at hx
      have hrest : ∀ j : Fin s, MQ 0 j.succ * x.1 j.succ = 0 := by
        intro j; simp [MQ, h0s j]
      simp only [hrest, Finset.sum_const_zero, add_zero] at hx
      have hmq0 : MQ 0 0 = (g : ℚ) := by simp [MQ, h00]
      rw [hmq0] at hx
      exact (mul_eq_zero.mp hx).resolve_left hgQ
    let φ : LinearMap.ker MQ.mulVecLin ≃ₗ[ℚ] LinearMap.ker M'Q.mulVecLin :=
      { toFun := fun x => ⟨fun j => x.1 j.succ, by
          rw [LinearMap.mem_ker]; ext i
          have hx := congrFun x.2 i.succ
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
            Fin.sum_univ_succ, hzero x, mul_zero, zero_add] at hx ⊢
          exact hx⟩
        invFun := fun y => ⟨Fin.cons 0 y.1, by
          rw [LinearMap.mem_ker]; ext i
          refine Fin.cases ?_ ?_ i
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, MQ, h0s]
          · intro i'
            have hy := congrFun y.2 i'
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
              Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add] at hy ⊢
            exact hy⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun x => by
          apply Subtype.ext; ext j
          refine Fin.cases ?_ (fun _ => rfl) j
          simp [hzero x]
        right_inv := fun y => by
          apply Subtype.ext; ext j; simp }
    exact φ.finrank_eq
  have h1 := LinearMap.finrank_range_add_finrank_ker MQ.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker M'Q.mulVecLin
  simp only [Module.finrank_pi, Fintype.card_fin] at h1 h2
  rw [hker_eq] at h1
  change Module.finrank ℚ (LinearMap.range MQ.mulVecLin) =
    Module.finrank ℚ (LinearMap.range M'Q.mulVecLin) + 1
  omega

private lemma exists_unimodular_ker_basis :
    ∀ {m s : ℕ} (B : Matrix (Fin m) (Fin s) ℤ),
      ∃ (r : ℕ) (_ : r ≤ s) (V Vinv : Matrix (Fin s) (Fin s) ℤ),
        V * Vinv = 1 ∧ Vinv * V = 1 ∧ (V.det = 1 ∨ V.det = -1) ∧
        (B.map (Int.cast : ℤ → ℚ)).rank = r ∧
        (∀ (i : Fin m) (j : Fin s), r ≤ j.val → (B * V) i j = 0)
  | 0, s, B => by
    refine ⟨0, Nat.zero_le s, 1, 1, Matrix.mul_one 1, Matrix.mul_one 1, Or.inl Matrix.det_one,
      ?_, fun i => Fin.elim0 i⟩
    change Module.finrank ℚ (LinearMap.range (B.map (Int.cast : ℤ → ℚ)).mulVecLin) = 0
    have hsub : Subsingleton (Fin 0 → ℚ) := inferInstance
    exact Module.finrank_zero_of_subsingleton
  | m + 1, s, B => by
    by_cases h0 : ∀ j : Fin s, B 0 j = 0
    · let B' : Matrix (Fin m) (Fin s) ℤ := Matrix.of fun i j => B i.succ j
      obtain ⟨r, hrs, V, Vinv, h1, h2, hdet, hrank, hzero⟩ := exists_unimodular_ker_basis B'
      refine ⟨r, hrs, V, Vinv, h1, h2, hdet, ?_, ?_⟩
      · rw [rank_cons_zero_row B h0]; exact hrank
      · intro i j hj
        refine Fin.cases ?_ (fun i' => hzero i' j hj) i
        simp [Matrix.mul_apply, h0]
    · push Not at h0
      obtain ⟨j₀, hj₀⟩ := h0
      cases s with
      | zero => exact Fin.elim0 j₀
      | succ s' =>
        have hr0 : (fun j : Fin (s' + 1) => B 0 j) ≠ 0 := fun heq => hj₀ (congrFun heq j₀)
        obtain ⟨g, V₀, V₀inv, hg, hV₀1, hV₀2, hV₀det, hg0, hgs⟩ :=
          exists_unimodular_kill_row (fun j => B 0 j) hr0
        let B₁ : Matrix (Fin m) (Fin s') ℤ := Matrix.of fun i j => (B * V₀) i.succ j.succ
        obtain ⟨r₁, hr₁, V₁, V₁inv, hV₁1, hV₁2, hV₁det, hrk₁, hzero₁⟩ :=
          exists_unimodular_ker_basis B₁
        let E₁ : Matrix (Fin (s' + 1)) (Fin (s' + 1)) ℤ :=
          Matrix.of fun i j =>
            Fin.cases
              (Fin.cases (1 : ℤ) (fun _ => 0) j)
              (fun i' => Fin.cases (0 : ℤ) (fun j' => V₁ i' j') j)
              i
        let E₁inv : Matrix (Fin (s' + 1)) (Fin (s' + 1)) ℤ :=
          Matrix.of fun i j =>
            Fin.cases
              (Fin.cases (1 : ℤ) (fun _ => 0) j)
              (fun i' => Fin.cases (0 : ℤ) (fun j' => V₁inv i' j') j)
              i
        have hE12 : E₁ * E₁inv = 1 := by
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          refine Fin.cases ?_ ?_ i
          · refine Fin.cases ?_ ?_ j
            · simp [E₁, E₁inv]
            · intro j'; simp [E₁, E₁inv, Ne.symm (Fin.succ_ne_zero j')]
          · intro i'
            refine Fin.cases ?_ ?_ j
            · simp [E₁, E₁inv]
            · intro j'
              have h := congrFun (congrFun hV₁1 i') j'
              simpa [E₁, E₁inv, Matrix.mul_apply, Matrix.one_apply] using h
        have hE21 : E₁inv * E₁ = 1 := by
          ext i j
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          refine Fin.cases ?_ ?_ i
          · refine Fin.cases ?_ ?_ j
            · simp [E₁, E₁inv]
            · intro j'; simp [E₁, E₁inv, Ne.symm (Fin.succ_ne_zero j')]
          · intro i'
            refine Fin.cases ?_ ?_ j
            · simp [E₁, E₁inv]
            · intro j'
              have h := congrFun (congrFun hV₁2 i') j'
              simpa [E₁, E₁inv, Matrix.mul_apply, Matrix.one_apply] using h
        have hEdet : E₁.det = V₁.det := by
          rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
          have hr : ∀ j : Fin s', E₁ 0 j.succ = 0 := fun _ => rfl
          simp only [Fin.val_zero, pow_zero, one_mul, hr, mul_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
          have h00 : E₁ 0 0 = 1 := rfl
          rw [h00, one_mul]
          rfl
        let V := V₀ * E₁
        let Vinv := E₁inv * V₀inv
        have hVV : V * Vinv = 1 := by
          dsimp [V, Vinv]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc E₁, hE12, Matrix.one_mul, hV₀1]
        have hVV' : Vinv * V = 1 := by
          dsimp [V, Vinv]
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc V₀inv, hV₀2, Matrix.one_mul, hE21]
        have hVdet : V.det = 1 ∨ V.det = -1 := by
          rw [Matrix.det_mul, hEdet]
          rcases hV₀det with ha | ha <;> rcases hV₁det with hb | hb <;> simp [ha, hb]
        have hBV0 : (B * V) 0 0 = g := by
          dsimp [V]
          rw [← Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
          simp [E₁, Matrix.mul_apply, hg0]
        have hBVs : ∀ j : Fin s', (B * V) 0 j.succ = 0 := by
          intro j
          dsimp [V]
          rw [← Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
          have h0k : ∀ k : Fin s', (B * V₀) 0 k.succ = 0 := fun k => hgs k
          simp [E₁, h0k]
        have hBVsub : ∀ (i : Fin m) (j : Fin s'), (B * V) i.succ j.succ = (B₁ * V₁) i j := by
          intro i j
          dsimp [V]
          rw [← Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
          simp [E₁, B₁, Matrix.mul_apply]
        refine ⟨r₁ + 1, by omega, V, Vinv, hVV, hVV', hVdet, ?_, ?_⟩
        · rw [← rank_mul_unimodular B V Vinv hVV hVV',
            rank_pivot_block (B * V) g hg hBV0 hBVs]
          have heq : (Matrix.of fun (i : Fin m) (j : Fin s') => (B * V) i.succ j.succ) = B₁ * V₁ := by
            ext i j; exact hBVsub i j
          rw [heq, rank_mul_unimodular B₁ V₁ V₁inv hV₁1 hV₁2, hrk₁]
        · intro i j hj
          cases j using Fin.cases with
          | zero => simp at hj
          | succ j' =>
            have hj' : r₁ ≤ j'.val := by simpa using hj
            cases i using Fin.cases with
            | zero => exact hBVs j'
            | succ i' => rw [hBVsub i' j']; exact hzero₁ i' j' hj'

/-! ### Part 3: Basis extension and bimodularity of the kernel basis -/

private lemma exists_col_extension {m n r : ℕ} (hr : r ≤ m)
    (W : Matrix (Fin m) (Fin r) ℚ) (hW : LinearIndependent ℚ (fun j : Fin r => fun i => W i j))
    (A : Matrix (Fin m) (Fin n) ℚ) (hA : A.rank = m) :
    ∃ K : Fin (m - r) → Fin n,
      LinearIndependent ℚ (Sum.elim (fun j : Fin r => fun i => W i j)
        (fun j : Fin (m - r) => fun i => A i (K j))) := by
  have hspan : Submodule.span ℚ (Set.range (fun j : Fin n => fun i => A i j)) = ⊤ := by
    have hrange : LinearMap.range A.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      change A.rank = Module.finrank ℚ (Fin m → ℚ)
      rw [hA, Module.finrank_pi, Fintype.card_fin]
    rw [eq_top_iff, ← hrange]
    rintro y ⟨x, rfl⟩
    have hy : A.mulVec x = ∑ j : Fin n, x j • (fun i => A i j) := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [Matrix.mulVecLin_apply, hy]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have aux : ∀ k : ℕ, ∀ (r' : ℕ), r' + k = m →
      ∀ (u : Fin r' → (Fin m → ℚ)), LinearIndependent ℚ u →
      ∃ K : Fin k → Fin n, LinearIndependent ℚ (Sum.elim u (fun j => fun i => A i (K j))) := by
    intro k
    induction k with
    | zero =>
      intro r' _ u hu
      refine ⟨Fin.elim0, ?_⟩
      let e : Fin r' ≃ Fin r' ⊕ Fin 0 := (Equiv.sumEmpty (Fin r') (Fin 0)).symm
      have hcomp : (Sum.elim u (fun j : Fin 0 => fun i => A i (Fin.elim0 j))) ∘ e = u := by
        ext j; rfl
      exact (linearIndependent_equiv' e hcomp).mp hu
    | succ k ih =>
      intro r' hrk u hu
      have hlt : Module.finrank ℚ (Submodule.span ℚ (Set.range u)) < Module.finrank ℚ (Fin m → ℚ) := by
        rw [finrank_span_eq_card hu, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin]
        omega
      have hne : Submodule.span ℚ (Set.range u) ≠ ⊤ := fun htop => by
        rw [htop, finrank_top] at hlt; exact lt_irrefl _ hlt
      have hex : ∃ j₀ : Fin n, (fun i => A i j₀) ∉ Submodule.span ℚ (Set.range u) := by
        by_contra hall
        push Not at hall
        apply hne
        rw [eq_top_iff, ← hspan, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hall j
      obtain ⟨j₀, hj₀⟩ := hex
      let u' : Fin (r' + 1) → (Fin m → ℚ) := Fin.snoc u (fun i => A i j₀)
      have hu' : LinearIndependent ℚ u' := by
        let e : Option (Fin r') ≃ Fin (r' + 1) :=
          { toFun := Option.elim' (Fin.last r') Fin.castSucc
            invFun := Fin.lastCases none some
            left_inv := fun x => by cases x <;> simp
            right_inv := fun y => by refine Fin.lastCases ?_ ?_ y <;> simp }
        have hli_opt : LinearIndependent ℚ (Option.elim' (fun i => A i j₀) u) :=
          linearIndependent_option.mpr ⟨hu, hj₀⟩
        have hcomp : u' ∘ e = Option.elim' (fun i => A i j₀) u := by
          ext x
          cases x with
          | none => simp [u', e]
          | some j => simp [u', e]
        exact (linearIndependent_equiv' e hcomp).mp hli_opt
      obtain ⟨K', hK'⟩ := ih (r' + 1) (by omega) u' hu'
      let K : Fin (k + 1) → Fin n := Fin.cons j₀ K'
      refine ⟨K, ?_⟩
      let e : Fin (r' + 1) ⊕ Fin k ≃ Fin r' ⊕ Fin (k + 1) :=
        { toFun := fun x => match x with
            | Sum.inl a => Fin.lastCases (Sum.inr 0) Sum.inl a
            | Sum.inr b => Sum.inr b.succ
          invFun := fun y => match y with
            | Sum.inl a => Sum.inl a.castSucc
            | Sum.inr b => Fin.cases (Sum.inl (Fin.last r')) Sum.inr b
          left_inv := fun x => by
            cases x with
            | inl a => refine Fin.lastCases ?_ ?_ a <;> simp
            | inr b => simp
          right_inv := fun y => by
            cases y with
            | inl a => simp
            | inr b => refine Fin.cases ?_ ?_ b <;> simp }
      have hcomp : (Sum.elim u (fun j => fun i => A i (K j))) ∘ e =
          Sum.elim u' (fun j => fun i => A i (K' j)) := by
        ext x
        cases x with
        | inl a =>
          refine Fin.lastCases ?_ ?_ a
          · simp [e, u', K]
          · intro a'; simp [e, u', Fin.snoc]
        | inr b => simp [e, K]
      exact (linearIndependent_equiv' e hcomp).mp hK'
  exact aux (m - r) r (Nat.add_sub_of_le hr) (fun j i => W i j) hW

private lemma bimodular_ker_basis {m n s r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ)
    (hArank : (A.map (Int.cast : ℤ → ℚ)).rank = m)
    (hAbimod : ∀ f : Fin m → Fin n, |(A.submatrix id f).det| ≤ 2)
    (eS : Fin s → Fin n)
    (hr_le : r ≤ s) (hr_m : r ≤ m)
    (V Vinv : Matrix (Fin s) (Fin s) ℤ)
    (hVV : V * Vinv = 1) (hVV' : Vinv * V = 1) (hVdet : V.det = 1 ∨ V.det = -1)
    (hAS_rank : ((A.submatrix id eS).map (Int.cast : ℤ → ℚ)).rank = r)
    (hzero : ∀ (i : Fin m) (j : Fin s), r ≤ j.val → ((A.submatrix id eS) * V) i j = 0) :
    let d := s - r
    let Z : Matrix (Fin s) (Fin d) ℤ := Matrix.of fun i j => V i ⟨r + j.val, by omega⟩
    ∀ I : Fin d → Fin s, |(Z.submatrix I id).det| ≤ 2 := by
  intro d Z I
  by_cases hinj : Function.Injective I
  · let AS : Matrix (Fin m) (Fin s) ℤ := A.submatrix id eS
    let W : Matrix (Fin s) (Fin r) ℤ := Matrix.of fun i j => V i ⟨j.val, by omega⟩
    let AW : Matrix (Fin m) (Fin r) ℤ := AS * W
    have hAW_li : LinearIndependent ℚ (fun j : Fin r => fun i : Fin m => (AW i j : ℚ)) := by
      have hrange_eq :
          LinearMap.range (AW.map (Int.cast : ℤ → ℚ)).mulVecLin =
            LinearMap.range ((AS * V).map (Int.cast : ℤ → ℚ)).mulVecLin := by
        apply le_antisymm
        · rintro y ⟨x, rfl⟩
          refine ⟨fun k => if hk : k.val < r then x ⟨k.val, hk⟩ else 0, ?_⟩
          ext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
          have h1 : ∑ k : Fin s, (((AS * V) i k : ℤ) : ℚ) *
              (if hk : k.val < r then x ⟨k.val, hk⟩ else 0) =
              ∑ k : Fin r, (((AS * V) i ⟨k.val, by omega⟩ : ℤ) : ℚ) * x k := by
            let e : Fin (r + d) ≃ Fin s := finCongr (by omega)
            rw [← Equiv.sum_comp e]
            rw [Fin.sum_univ_add]
            have hleft : ∑ a : Fin r, (((AS * V) i (e (Fin.castAdd d a)) : ℤ) : ℚ) *
                (if hk : (e (Fin.castAdd d a)).val < r then
                  x ⟨(e (Fin.castAdd d a)).val, hk⟩ else 0) =
                ∑ a : Fin r, (((AS * V) i ⟨a.val, by omega⟩ : ℤ) : ℚ) * x a := by
              congr 1; ext a
              have ha : (e (Fin.castAdd d a)).val = a.val := rfl
              simp only [ha, a.isLt, ↓reduceDIte]
              rfl
            have hright : ∑ b : Fin d, (((AS * V) i (e (Fin.natAdd r b)) : ℤ) : ℚ) *
                (if hk : (e (Fin.natAdd r b)).val < r then
                  x ⟨(e (Fin.natAdd r b)).val, hk⟩ else 0) = 0 := by
              apply Finset.sum_eq_zero; intro b _
              have hb : ¬ (e (Fin.natAdd r b)).val < r := by
                change ¬ r + b.val < r; omega
              simp [hb]
            rw [hleft, hright, add_zero]
          rw [h1]
          rfl
        · rintro y ⟨x, rfl⟩
          refine ⟨fun k => x ⟨k.val, by omega⟩, ?_⟩
          ext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
          let e : Fin (r + d) ≃ Fin s := finCongr (by omega)
          rw [← Equiv.sum_comp e, Fin.sum_univ_add]
          have hright : ∑ b : Fin d, (((AS * V) i (e (Fin.natAdd r b)) : ℤ) : ℚ) *
              x (e (Fin.natAdd r b)) = 0 := by
            apply Finset.sum_eq_zero; intro b _
            have hz := hzero i (e (Fin.natAdd r b)) (by change r ≤ r + b.val; omega)
            simp [AS, hz]
          rw [hright, add_zero]
          rfl
      have hAW_rank : (AW.map (Int.cast : ℤ → ℚ)).rank = r := by
        change Module.finrank ℚ (LinearMap.range (AW.map (Int.cast : ℤ → ℚ)).mulVecLin) = r
        rw [hrange_eq]
        change ((AS * V).map (Int.cast : ℤ → ℚ)).rank = r
        rw [rank_mul_unimodular AS V Vinv hVV hVV']
        exact hAS_rank
      have hker0 : LinearMap.ker (AW.map (Int.cast : ℤ → ℚ)).mulVecLin = ⊥ := by
        have h := LinearMap.finrank_range_add_finrank_ker (AW.map (Int.cast : ℤ → ℚ)).mulVecLin
        simp only [Module.finrank_pi, Fintype.card_fin] at h
        change (AW.map (Int.cast : ℤ → ℚ)).rank +
          Module.finrank ℚ (LinearMap.ker (AW.map (Int.cast : ℤ → ℚ)).mulVecLin) = r at h
        rw [hAW_rank] at h
        exact Submodule.finrank_eq_zero.mp (by omega)
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hmem : c ∈ LinearMap.ker (AW.map (Int.cast : ℤ → ℚ)).mulVecLin := by
        rw [LinearMap.mem_ker]; ext i
        have hi := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
      rw [hker0, Submodule.mem_bot] at hmem
      exact congrFun hmem j
    obtain ⟨K, hK_li⟩ := exists_col_extension hr_m (AW.map (Int.cast : ℤ → ℚ)) hAW_li
      (A.map (Int.cast : ℤ → ℚ)) hArank
    -- Complement of range I in Fin s has cardinality r
    let imgI : Finset (Fin s) := Finset.univ.image I
    have himgI_card : imgI.card = d := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hcomp_card : (Finset.univ \ imgI).card = r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        himgI_card]
      omega
    let eJ : Fin r ≃ (Finset.univ \ imgI : Finset (Fin s)) :=
      (Fintype.equivFinOfCardEq (by simp only [Fintype.card_coe]; exact hcomp_card)).symm
    let J : Fin r → Fin s := fun a => (eJ a).1
    have hJI_disj : ∀ (a : Fin r) (b : Fin d), J a ≠ I b := by
      intro a b heq
      have hmem := (eJ a).2
      dsimp [J] at heq
      rw [Finset.mem_sdiff, heq] at hmem
      exact hmem.2 (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)
    have hJ_inj : Function.Injective J := fun a b h => eJ.injective (Subtype.ext h)
    let σ_fn : Fin r ⊕ Fin d → Fin s := Sum.elim J I
    have hσ_inj : Function.Injective σ_fn := by
      intro x y h
      cases x with
      | inl a =>
        cases y with
        | inl b => exact congrArg Sum.inl (hJ_inj h)
        | inr b => exact (hJI_disj a b h).elim
      | inr a =>
        cases y with
        | inl b => exact (hJI_disj b a h.symm).elim
        | inr b => exact congrArg Sum.inr (hinj h)
    have hσ_card : Fintype.card (Fin r ⊕ Fin d) = Fintype.card (Fin s) := by
      simp [d]; omega
    let σ : Fin r ⊕ Fin d ≃ Fin s := Equiv.ofBijective σ_fn
      ((Fintype.bijective_iff_injective_and_card σ_fn).mpr ⟨hσ_inj, hσ_card⟩)
    -- Equivalence Fin m ≃ Fin r ⊕ Fin (m - r)
    let em : Fin r ⊕ Fin (m - r) ≃ Fin m :=
      (finSumFinEquiv (m := r) (n := m - r)).trans (finCongr (by omega))
    -- Build the (Fin m ⊕ Fin d) × (Fin s ⊕ Fin (m - r)) matrix Mbig
    let E_I : Matrix (Fin d) (Fin s) ℤ := Matrix.of fun t j => if j = I t then 1 else 0
    let AK : Matrix (Fin m) (Fin (m - r)) ℤ := A.submatrix id K
    let Mbig : Matrix (Fin m ⊕ Fin d) (Fin s ⊕ Fin (m - r)) ℤ :=
      Matrix.fromBlocks AS AK E_I 0
    -- Reindex columns via e1 : (Fin m ⊕ Fin d) ≃ (Fin s ⊕ Fin (m - r)) putting (J, K) first, I last
    let e_col1 : Fin m ⊕ Fin d ≃ Fin s ⊕ Fin (m - r) :=
      { toFun := fun x => match x with
          | Sum.inl u => match em.symm u with
            | Sum.inl a => Sum.inl (J a)
            | Sum.inr b => Sum.inr b
          | Sum.inr t => Sum.inl (I t)
        invFun := fun y => match y with
          | Sum.inl j => match σ.symm j with
            | Sum.inl a => Sum.inl (em (Sum.inl a))
            | Sum.inr t => Sum.inr t
          | Sum.inr b => Sum.inl (em (Sum.inr b))
        left_inv := fun x => by
          cases x with
          | inl u =>
            rcases h : em.symm u with a | b
            · have hσa : σ.symm (J a) = Sum.inl a := σ.symm_apply_apply (Sum.inl a)
              simp [h, hσa]
              exact em.apply_symm_apply u |>.symm ▸ congrArg em h.symm
            · simp [h]
              exact congrArg em h.symm |>.trans (em.apply_symm_apply u)
          | inr t =>
            have hσt : σ.symm (I t) = Sum.inr t := σ.symm_apply_apply (Sum.inr t)
            simp [hσt]
        right_inv := fun y => by
          cases y with
          | inl j =>
            rcases h : σ.symm j with a | t
            · simp [h]
              have := congrArg σ h
              simpa [σ, σ_fn] using this.symm
            · simp [h]
              have := congrArg σ h
              simpa [σ, σ_fn] using this.symm
          | inr b => simp }
    -- Reindex columns via e_col2 putting (first r of Fin s, Fin (m - r)) first, last d of Fin s last
    let e_col2 : Fin m ⊕ Fin d ≃ Fin s ⊕ Fin (m - r) :=
      { toFun := fun x => match x with
          | Sum.inl u => match em.symm u with
            | Sum.inl a => Sum.inl ⟨a.val, by omega⟩
            | Sum.inr b => Sum.inr b
          | Sum.inr t => Sum.inl ⟨r + t.val, by omega⟩
        invFun := fun y => match y with
          | Sum.inl j =>
            if hj : j.val < r then Sum.inl (em (Sum.inl ⟨j.val, hj⟩))
            else Sum.inr ⟨j.val - r, by omega⟩
          | Sum.inr b => Sum.inl (em (Sum.inr b))
        left_inv := fun x => by
          cases x with
          | inl u =>
            rcases h : em.symm u with a | b
            · simp [h, a.isLt]
              exact congrArg em h.symm |>.trans (em.apply_symm_apply u)
            · simp [h]
              exact congrArg em h.symm |>.trans (em.apply_symm_apply u)
          | inr t =>
            have hnot : ¬ r + t.val < r := by omega
            simp [hnot]
        right_inv := fun y => by
          cases y with
          | inl j =>
            by_cases hj : j.val < r
            · simp [hj]
            · simp only [hj, ↓reduceDIte]
              congr 1; ext; dsimp; omega
          | inr b => simp }
    -- Way 1: |det(Mbig.submatrix id e_col1)| <= 2
    let fJK : Fin m → Fin n := fun u =>
      match em.symm u with
      | Sum.inl a => eS (J a)
      | Sum.inr b => K b
    have hway1 : |(Mbig.submatrix id e_col1).det| = |(A.submatrix id fJK).det| := by
      have hblk : Mbig.submatrix id e_col1 =
          Matrix.fromBlocks (A.submatrix id fJK) (AS.submatrix id I) 0 (1 : Matrix (Fin d) (Fin d) ℤ) := by
        ext x y
        cases x with
        | inl i =>
          cases y with
          | inl u =>
            simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁, fJK, e_col1,
              Equiv.coe_fn_mk]
            rcases em.symm u with a | b <;> simp [Mbig, AS, AK]
          | inr t => simp [Mbig, AS, e_col1]
        | inr t =>
          cases y with
          | inl u =>
            simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
              e_col1, Equiv.coe_fn_mk]
            rcases em.symm u with a | b
            · simp [Mbig, E_I, hJI_disj a t]
            · simp [Mbig]
          | inr t' =>
            simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
              e_col1, Mbig, E_I]
            by_cases h : t = t'
            · subst h; simp
            · have hne : I t' ≠ I t := fun heq => h (hinj heq).symm
              simp [h, hne]
      rw [hblk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    -- Way 2: Mbig * blockDiag(V, 1) reindexed by e_col2
    let BV : Matrix (Fin s ⊕ Fin (m - r)) (Fin s ⊕ Fin (m - r)) ℤ :=
      Matrix.fromBlocks V 0 0 (1 : Matrix (Fin (m - r)) (Fin (m - r)) ℤ)
    have hBV_det : |BV.det| = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
      exact (abs_det_eq_one_iff V).mpr hVdet
    let C : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i u =>
      match em.symm u with
      | Sum.inl a => AW i a
      | Sum.inr b => AK i b
    have hway2 : |((Mbig * BV).submatrix id e_col2).det| = |C.det| * |(Z.submatrix I id).det| := by
      have hblk : (Mbig * BV).submatrix id e_col2 =
          Matrix.fromBlocks C 0
            (Matrix.of fun t u => match em.symm u with
              | Sum.inl a => W (I t) a
              | Sum.inr _ => 0)
            (Z.submatrix I id) := by
        have hmul : Mbig * BV = Matrix.fromBlocks (AS * V) AK (E_I * V) 0 := by
          simp [Mbig, BV, Matrix.fromBlocks_multiply]
        rw [hmul]
        ext x y
        cases x with
        | inl i =>
          cases y with
          | inl u =>
            simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁, C, e_col2,
              Equiv.coe_fn_mk, Matrix.of_apply]
            rcases em.symm u with a | b
            · simp [AW, W, Matrix.mul_apply]
            · simp
          | inr t =>
            simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
              e_col2]
            exact hzero i ⟨r + t.val, by omega⟩ (by simp)
        | inr t =>
          cases y with
          | inl u =>
            simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
              e_col2, Equiv.coe_fn_mk]
            rcases em.symm u with a | b
            · simp [E_I, W, Matrix.mul_apply]
            · simp
          | inr t' =>
            simp [E_I, Z, e_col2, Matrix.mul_apply]
      rw [hblk, Matrix.det_fromBlocks_zero₁₂, abs_mul]
    -- Compare Way 1 and Way 2: |det(Mbig.submatrix id e_col1)| = |det((Mbig * BV).submatrix id e_col2)|
    have hrel : |((Mbig * BV).submatrix id e_col2).det| = |(Mbig.submatrix id e_col1).det| := by
      let P1 := Mbig.submatrix id e_col1
      let P2 := BV.submatrix e_col1 e_col2
      have hprod : (Mbig * BV).submatrix id e_col2 = P1 * P2 := by
        ext x y
        simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, P1, P2]
        exact (Equiv.sum_comp e_col1 (fun z => Mbig x z * BV z (e_col2 y))).symm
      rw [hprod, Matrix.det_mul, abs_mul, abs_det_submatrix_equiv BV e_col1 e_col2, hBV_det,
        mul_one]
    -- C is nonsingular since its columns are linearly independent over ℚ
    have hC_det_ne : C.det ≠ 0 := by
      intro hC0
      have hCQ0 : (C.map (Int.cast : ℤ → ℚ)).det = 0 := by
        change ((Int.castRingHom ℚ).mapMatrix C).det = 0
        rw [← RingHom.map_det, hC0, map_zero]
      obtain ⟨x, hx0, hCx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hCQ0
      have hC_li : LinearIndependent ℚ (fun u : Fin m => fun i : Fin m => (C i u : ℚ)) := by
        have hcomp : (fun u : Fin m => fun i : Fin m => (C i u : ℚ)) ∘ em =
            Sum.elim (fun j : Fin r => fun i => (AW i j : ℚ))
              (fun j : Fin (m - r) => fun i => (A i (K j) : ℚ)) := by
          ext u i
          cases u <;> simp [C, AK]
        exact (linearIndependent_equiv' em hcomp).mp hK_li
      have hsum : ∑ u : Fin m, x u • (fun i : Fin m => (C i u : ℚ)) = 0 := by
        ext i
        have hi := congrFun hCx i
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
      have hx_all := Fintype.linearIndependent_iff.mp hC_li x hsum
      exact hx0 (funext hx_all)
    have hC_ge : (1 : ℤ) ≤ |C.det| := Int.one_le_abs hC_det_ne
    have hZ_le : |(Z.submatrix I id).det| ≤ |C.det| * |(Z.submatrix I id).det| :=
      le_mul_of_one_le_left (abs_nonneg _) hC_ge
    calc
      |(Z.submatrix I id).det| ≤ |C.det| * |(Z.submatrix I id).det| := hZ_le
      _ = |((Mbig * BV).submatrix id e_col2).det| := hway2.symm
      _ = |(Mbig.submatrix id e_col1).det| := hrel
      _ = |(A.submatrix id fJK).det| := hway1
      _ ≤ 2 := hAbimod fJK
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    have hdet0 : (Z.submatrix I id).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext j; simp [hab])
    rw [hdet0]; norm_num

/-! ### Part 4: Veselov-Chirkov theorem for full-dimensional bounded bimodular polytopes -/

private lemma exists_det_ne_zero_of_ker_eq_bot {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (M : Matrix ι (Fin d) ℤ)
    (hker : ∀ u : Fin d → ℝ, (∀ i : ι, ∑ j, (M i j : ℝ) * u j = 0) → u = 0) :
    ∃ B : Fin d → ι, (M.submatrix B id).det ≠ 0 := by
  let MQ : Matrix ι (Fin d) ℚ := M.map (Int.cast : ℤ → ℚ)
  have hkerQ : LinearMap.ker MQ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have hR : (fun j => (u j : ℝ)) = 0 := hker (fun j => (u j : ℝ)) (fun i => by
      have hi := congrFun hu i
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply,
        Matrix.map_apply, MQ] at hi
      have hcast := congrArg (Rat.cast : ℚ → ℝ) hi
      simpa using hcast)
    ext j
    exact Rat.cast_eq_zero.mp (congrFun hR j)
  have hrank : MQ.rank = d := by
    have h := LinearMap.finrank_range_add_finrank_ker MQ.mulVecLin
    rw [hkerQ, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at h
    exact h
  have hrow_rank : MQᵀ.rank = d := by rw [Matrix.rank_transpose]; exact hrank
  -- Columns of MQᵀ (= rows of MQ) span ℚ^d
  have hspan : Submodule.span ℚ (Set.range fun i : ι => fun j : Fin d => MQ i j) = ⊤ := by
    have hrange : LinearMap.range MQᵀ.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      change MQᵀ.rank = Module.finrank ℚ (Fin d → ℚ)
      rw [hrow_rank, Module.finrank_pi, Fintype.card_fin]
    rw [eq_top_iff, ← hrange]
    rintro y ⟨x, rfl⟩
    have hy : MQᵀ.mulVec x = ∑ i : ι, x i • (fun j => MQ i j) := by
      ext j; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [Matrix.mulVecLin_apply, hy]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- Pick d linearly independent rows using exists_col_extension on MQᵀ from r = 0
  let W0 : Matrix (Fin d) (Fin 0) ℚ := Matrix.of fun _ j => Fin.elim0 j
  have hW0 : LinearIndependent ℚ (fun j : Fin 0 => fun i : Fin d => W0 i j) :=
    linearIndependent_empty_type
  -- Convert ι to Fin (Fintype.card ι) to reuse exists_col_extension
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let MT : Matrix (Fin d) (Fin (Fintype.card ι)) ℚ := MQᵀ.submatrix id eι
  have hMT_rank : MT.rank = d := by
    have hrange : LinearMap.range MT.mulVecLin = LinearMap.range MQᵀ.mulVecLin := by
      ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨x ∘ eι.symm, ?_⟩
        ext i; simp only [Matrix.mulVec, dotProduct, MT, Matrix.submatrix_apply, id_eq]
        exact (Equiv.sum_comp eι (fun z => MQᵀ i z * x (eι.symm z))).symm.trans (by
          congr 1; ext j; simp)
      · rintro ⟨x, rfl⟩
        refine ⟨x ∘ eι, ?_⟩
        ext i; simp only [Matrix.mulVec, dotProduct, MT, Matrix.submatrix_apply, id_eq]
        exact Equiv.sum_comp eι (fun z => MQᵀ i z * x z)
    change Module.finrank ℚ (LinearMap.range MT.mulVecLin) = d
    rw [hrange]; exact hrow_rank
  obtain ⟨K, hK⟩ := exists_col_extension (Nat.zero_le d) W0 hW0 MT hMT_rank
  let B : Fin d → ι := fun a => eι (K ⟨a.val, by omega⟩)
  refine ⟨B, ?_⟩
  intro hdet0
  have hdetQ0 : ((M.submatrix B id).map (Int.cast : ℤ → ℚ)).det = 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (M.submatrix B id)).det = 0
    rw [← RingHom.map_det, hdet0, map_zero]
  rw [← Matrix.det_transpose] at hdetQ0
  obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ0
  have hB_li : LinearIndependent ℚ (fun a : Fin d => fun j : Fin d => MQ (B a) j) := by
    let e : Fin d ≃ Fin 0 ⊕ Fin (d - 0) :=
      (finCongr (by omega : d = d - 0)).trans (Equiv.emptySum (Fin 0) (Fin (d - 0))).symm
    have hcomp : (Sum.elim (fun j : Fin 0 => fun i : Fin d => W0 i j)
        (fun a : Fin (d - 0) => fun j : Fin d => MT j (K a))) ∘ e =
        (fun a : Fin d => fun j : Fin d => MQ (B a) j) := by
      ext a j; simp [e, MT, B, MQ]
    exact (linearIndependent_equiv' e hcomp).mpr hK
  have hsum : ∑ a : Fin d, c a • (fun j : Fin d => MQ (B a) j) = 0 := by
    ext j
    have hj := congrFun hMc j
    simpa [Matrix.mulVec, dotProduct, MQ, mul_comm] using hj
  exact hc0 (funext (Fintype.linearIndependent_iff.mp hB_li c hsum))

private lemma bimodular_polytope_has_int_point :
    ∀ (d : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
      (M : Matrix ι (Fin d) ℤ) (b : ι → ℤ),
      (∀ f : Fin d → ι, |(M.submatrix f id).det| ≤ 2) →
      (∃ R : ℝ, ∀ x : Fin d → ℝ, (∀ i, ∑ j, (M i j : ℝ) * x j ≤ (b i : ℝ)) → ∀ j, |x j| ≤ R) →
      (∃ x₀ : Fin d → ℝ, ∀ i, ∑ j, (M i j : ℝ) * x₀ j < (b i : ℝ)) →
      ∃ x : Fin d → ℤ, ∀ i, ∑ j, M i j * x j ≤ b i
  | 0, ι, _, _, M, b, _, _, ⟨x₀, hx₀⟩ => by
    refine ⟨Fin.elim0, fun i => ?_⟩
    have hi := hx₀ i
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hi ⊢
    exact_mod_cast hi.le
  | 1, ι, _, _, M, b, hbm, ⟨R, hR⟩, ⟨x₀, hx₀⟩ => by
    let P : Finset ι := Finset.univ.filter fun i => 0 < M i 0
    let N : Finset ι := Finset.univ.filter fun i => M i 0 < 0
    have hPne : P.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hle0 : ∀ i, M i 0 ≤ 0 := by
        intro i; by_contra hgt; push Not at hgt
        have : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
        rw [h] at this; exact Finset.notMem_empty i this
      let t : ℝ := max (|x₀ 0| + R + 1) 1
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let x : Fin 1 → ℝ := fun _ => x₀ 0 + t
      have hfeas : ∀ i, ∑ j : Fin 1, (M i j : ℝ) * x j ≤ (b i : ℝ) := by
        intro i
        have hi := hx₀ i
        simp only [Fin.sum_univ_one] at hi ⊢
        have hm : (M i 0 : ℝ) ≤ 0 := by exact_mod_cast hle0 i
        dsimp [x]; nlinarith
      have hbd := hR x hfeas 0
      dsimp [x] at hbd
      have h1 : |x₀ 0| + R + 1 ≤ t := le_max_left _ _
      have h2 : t - |x₀ 0| ≤ |x₀ 0 + t| := by
        have hsum : t = (x₀ 0 + t) + (-x₀ 0) := by ring
        have htri := abs_add_le (x₀ 0 + t) (-x₀ 0)
        rw [← hsum, abs_neg, abs_of_pos ht_pos] at htri
        linarith
      linarith
    have hNne : N.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hge0 : ∀ i, 0 ≤ M i 0 := by
        intro i; by_contra hlt; push Not at hlt
        have : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        rw [h] at this; exact Finset.notMem_empty i this
      let t : ℝ := max (|x₀ 0| + R + 1) 1
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      let x : Fin 1 → ℝ := fun _ => x₀ 0 - t
      have hfeas : ∀ i, ∑ j : Fin 1, (M i j : ℝ) * x j ≤ (b i : ℝ) := by
        intro i
        have hi := hx₀ i
        simp only [Fin.sum_univ_one] at hi ⊢
        have hm : (0 : ℝ) ≤ (M i 0 : ℝ) := by exact_mod_cast hge0 i
        dsimp [x]; nlinarith
      have hbd := hR x hfeas 0
      dsimp [x] at hbd
      have h1 : |x₀ 0| + R + 1 ≤ t := le_max_left _ _
      have h2 : t - |x₀ 0| ≤ |x₀ 0 - t| := by
        have hsum : -t = (x₀ 0 - t) + (-x₀ 0) := by ring
        have htri := abs_add_le (x₀ 0 - t) (-x₀ 0)
        rw [← hsum, abs_neg, abs_neg, abs_of_pos ht_pos] at htri
        linarith
      linarith
    obtain ⟨iU, hiU_mem, hiU_min⟩ := P.exists_min_image (fun i => (b i : ℝ) / (M i 0 : ℝ)) hPne
    obtain ⟨iL, hiL_mem, hiL_max⟩ := N.exists_max_image (fun i => (b i : ℝ) / (M i 0 : ℝ)) hNne
    have hUpos : 0 < M iU 0 := (Finset.mem_filter.mp hiU_mem).2
    have hLneg : M iL 0 < 0 := (Finset.mem_filter.mp hiL_mem).2
    have hUbd : |M iU 0| ≤ 2 := by simpa [Matrix.det_fin_one] using hbm (fun _ => iU)
    have hLbd : |M iL 0| ≤ 2 := by simpa [Matrix.det_fin_one] using hbm (fun _ => iL)
    have hUcases : M iU 0 = 1 ∨ M iU 0 = 2 := by rw [abs_of_pos hUpos] at hUbd; omega
    have hLcases : M iL 0 = -1 ∨ M iL 0 = -2 := by rw [abs_of_neg hLneg] at hLbd; omega
    let L : ℝ := (b iL : ℝ) / (M iL 0 : ℝ)
    let U : ℝ := (b iU : ℝ) / (M iU 0 : ℝ)
    have hLx₀ : L < x₀ 0 := by
      have hi := hx₀ iL; simp only [Fin.sum_univ_one] at hi
      have hm : (M iL 0 : ℝ) < 0 := by exact_mod_cast hLneg
      dsimp [L]; rw [div_lt_iff_of_neg hm]; linarith
    have hx₀U : x₀ 0 < U := by
      have hi := hx₀ iU; simp only [Fin.sum_univ_one] at hi
      have hm : (0 : ℝ) < (M iU 0 : ℝ) := by exact_mod_cast hUpos
      dsimp [U]; rw [lt_div_iff₀ hm]; linarith
    have hLU : L < U := hLx₀.trans hx₀U
    have h2L : ∃ a : ℤ, 2 * L = (a : ℝ) := by
      rcases hLcases with h | h
      · exact ⟨-2 * b iL, by dsimp [L]; rw [h]; push_cast; ring⟩
      · exact ⟨-b iL, by dsimp [L]; rw [h]; push_cast; ring⟩
    have h2U : ∃ c : ℤ, 2 * U = (c : ℝ) := by
      rcases hUcases with h | h
      · exact ⟨2 * b iU, by dsimp [U]; rw [h]; push_cast; ring⟩
      · exact ⟨b iU, by dsimp [U]; rw [h]; push_cast; ring⟩
    obtain ⟨a, ha⟩ := h2L
    obtain ⟨c, hc⟩ := h2U
    have hac : a < c := by
      have : (a : ℝ) < (c : ℝ) := by linarith
      exact_mod_cast this
    let z : ℤ := (a + 1) / 2
    have hLz : L ≤ (z : ℝ) := by
      have h1 : a ≤ 2 * z := by dsimp [z]; omega
      have h1R : (a : ℝ) ≤ 2 * (z : ℝ) := by exact_mod_cast h1
      linarith
    have hzU : (z : ℝ) ≤ U := by
      have h2 : 2 * z ≤ c := by dsimp [z]; omega
      have h2R : 2 * (z : ℝ) ≤ (c : ℝ) := by exact_mod_cast h2
      linarith
    refine ⟨fun _ => z, fun i => ?_⟩
    simp only [Fin.sum_univ_one]
    have hR_ineq : (M i 0 : ℝ) * (z : ℝ) ≤ (b i : ℝ) := by
      rcases lt_trichotomy (M i 0) 0 with hlt | heq | hgt
      · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        have hleL : (b i : ℝ) / (M i 0 : ℝ) ≤ L := hiL_max i hiN
        have hm : (M i 0 : ℝ) < 0 := by exact_mod_cast hlt
        have h1 : (b i : ℝ) / (M i 0 : ℝ) ≤ (z : ℝ) := hleL.trans hLz
        have h2 := mul_le_mul_of_nonpos_left h1 hm.le
        rwa [mul_div_cancel₀ _ hm.ne] at h2
      · have hi := hx₀ i; simp only [Fin.sum_univ_one, heq, Int.cast_zero, zero_mul] at hi ⊢
        exact hi.le
      · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
        have hUle : U ≤ (b i : ℝ) / (M i 0 : ℝ) := hiU_min i hiP
        have hm : (0 : ℝ) < (M i 0 : ℝ) := by exact_mod_cast hgt
        have h1 : (z : ℝ) ≤ (b i : ℝ) / (M i 0 : ℝ) := hzU.trans hUle
        have h2 := mul_le_mul_of_nonneg_left h1 hm.le
        rwa [mul_div_cancel₀ _ hm.ne'] at h2
    exact_mod_cast hR_ineq
  | d + 2, ι, _, _, M, b, hbm, ⟨R, hR⟩, ⟨x₀, hx₀⟩ => by
    classical
    let Valid : Finset ι → Prop := fun S =>
      ∀ x : Fin (d + 2) → ℝ, (∀ i ∈ S, ∑ j, (M i j : ℝ) * x j ≤ (b i : ℝ)) →
        ∀ i : ι, ∑ j, (M i j : ℝ) * x j ≤ (b i : ℝ)
    let Cands : Finset (Finset ι) := Finset.univ.filter Valid
    have hCne : Cands.Nonempty :=
      ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ hx i => hx i (Finset.mem_univ i)⟩⟩
    obtain ⟨S, hS_mem, hS_min⟩ := Cands.exists_min_image Finset.card hCne
    have hS_valid : Valid S := (Finset.mem_filter.mp hS_mem).2
    -- Rows in S have trivial kernel, hence contain a nonsingular (d+2)x(d+2) submatrix
    let MS : Matrix S (Fin (d + 2)) ℤ := Matrix.of fun i j => M i.1 j
    have hMS_ker : ∀ u : Fin (d + 2) → ℝ, (∀ i : S, ∑ j, (MS i j : ℝ) * u j = 0) → u = 0 := by
      intro u hu
      by_contra hu0
      have ⟨j₀, hj₀⟩ : ∃ j₀, u j₀ ≠ 0 := by
        by_contra h; push Not at h; exact hu0 (funext h)
      let t : ℝ := (|x₀ j₀| + R + 1) / |u j₀|
      let x : Fin (d + 2) → ℝ := fun j => x₀ j + t * u j
      have hfeasS : ∀ i ∈ S, ∑ j, (M i j : ℝ) * x j ≤ (b i : ℝ) := by
        intro i hi
        have hzero : ∑ j, (M i j : ℝ) * u j = 0 := hu ⟨i, hi⟩
        have hsum : ∑ j, (M i j : ℝ) * x j =
            (∑ j, (M i j : ℝ) * x₀ j) + t * (∑ j, (M i j : ℝ) * u j) := by
          simp only [x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1; congr 1; ext j; ring
        rw [hsum, hzero, mul_zero, add_zero]
        exact (hx₀ i).le
      have hbd := hR x (hS_valid x hfeasS) j₀
      have htu : |t * u j₀| = |x₀ j₀| + R + 1 := by
        rw [abs_mul]
        have hu_pos : 0 < |u j₀| := abs_pos.mpr hj₀
        have hnum_pos : 0 < |x₀ j₀| + R + 1 := by
          have := hR x₀ (fun i => (hx₀ i).le) j₀
          linarith [abs_nonneg (x₀ j₀)]
        rw [abs_of_pos (div_pos hnum_pos hu_pos), div_mul_cancel₀ _ hu_pos.ne']
      have htri : |t * u j₀| - |x₀ j₀| ≤ |x j₀| := by
        dsimp [x]
        have hsum : t * u j₀ = (x₀ j₀ + t * u j₀) + (-x₀ j₀) := by ring
        have h2 := abs_add_le (x₀ j₀ + t * u j₀) (-x₀ j₀)
        rw [← hsum, abs_neg] at h2
        linarith
      linarith
    obtain ⟨B, hB_det⟩ := exists_det_ne_zero_of_ker_eq_bot MS hMS_ker
    have hB_bm : |(MS.submatrix B id).det| ≤ 2 := by
      have hsub : MS.submatrix B id = M.submatrix (fun a => (B a).1) id := rfl
      rw [hsub]; exact hbm (fun a => (B a).1)
    -- At least one row of B is primitive (gcd = 1) since 2^(d+2) >= 4 > 2
    have hex_prim : ∃ a : Fin (d + 2), Finset.univ.gcd (fun c => (M (B a).1 c).natAbs) = 1 := by
      have hnot_all_even : ∃ a : Fin (d + 2), ¬ 2 ∣ Finset.univ.gcd (fun c => (M (B a).1 c).natAbs) := by
        by_contra hall
        push Not at hall
        let MB' : Matrix (Fin (d + 2)) (Fin (d + 2)) ℤ := Matrix.of fun a c => M (B a).1 c / 2
        have hMB_eq : MS.submatrix B id = (2 : ℤ) • MB' := by
          ext a c
          have h2 : (2 : ℤ) ∣ M (B a).1 c :=
            Int.natCast_dvd.mpr ((hall a).trans (Finset.gcd_dvd (Finset.mem_univ c)))
          simp [MS, MB', Int.mul_ediv_cancel' h2]
        rw [hMB_eq, Matrix.det_smul, Fintype.card_fin] at hB_det hB_bm
        have hMB'_ne : MB'.det ≠ 0 := fun h => hB_det (by simp [h])
        have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ (d + 2) := by
          have : (2 : ℤ) ^ 2 ≤ (2 : ℤ) ^ (d + 2) :=
            pow_le_pow_right₀ (by decide) (by omega)
          norm_num at this; exact this
        have h1 : (1 : ℤ) ≤ |MB'.det| := Int.one_le_abs hMB'_ne
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ (d + 2))] at hB_bm
        nlinarith
      obtain ⟨a, ha⟩ := hnot_all_even
      refine ⟨a, ?_⟩
      let g : ℕ := Finset.univ.gcd (fun c => (M (B a).1 c).natAbs)
      have hg_dvd : (g : ℤ) ∣ (MS.submatrix B id).det := by
        let MB0 := MS.submatrix B id
        let r' : Fin (d + 2) → ℤ := fun c => M (B a).1 c / (g : ℤ)
        have hupd : MB0 = Matrix.updateRow MB0 a ((g : ℤ) • r') := by
          ext i c
          by_cases hi : i = a
          · subst hi
            have hd : (g : ℤ) ∣ M (B i).1 c :=
              Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ c))
            simp [MB0, MS, r', Int.mul_ediv_cancel' hd]
          · simp [Matrix.updateRow_ne hi]
        rw [show (MS.submatrix B id).det = MB0.det from rfl, hupd, Matrix.det_updateRow_smul]
        exact dvd_mul_right _ _
      have hg_le : g ≤ 2 := by
        have hnat : g ∣ (MS.submatrix B id).det.natAbs := Int.natCast_dvd.mp hg_dvd
        have hpos : 0 < (MS.submatrix B id).det.natAbs := Int.natAbs_pos.mpr hB_det
        have hle := Nat.le_of_dvd hpos hnat
        have h2 : (MS.submatrix B id).det.natAbs ≤ 2 := by
          have hz : ((MS.submatrix B id).det.natAbs : ℤ) ≤ 2 := by
            rw [Int.natCast_natAbs]; exact hB_bm
          omega
        exact hle.trans h2
      have hg_ne0 : g ≠ 0 := by
        intro hg0
        rw [hg0, Nat.cast_zero, zero_dvd_iff] at hg_dvd
        exact hB_det hg_dvd
      have hg_ne2 : g ≠ 2 := fun h2 => ha (by change 2 ∣ g; rw [h2])
      omega
    obtain ⟨a₀, ha₀_prim⟩ := hex_prim
    let jstar : ι := (B a₀).1
    have hjstar_S : jstar ∈ S := (B a₀).2
    -- Complete row jstar to unimodular matrix U
    obtain ⟨U, hUdet, hU0⟩ := exists_unimodular_first_row (fun c => M jstar c) ha₀_prim
    obtain ⟨Uinv, hUU, hUinvU, hUinv_det⟩ := unimodular_inv U hUdet
    -- By minimality of S, S.erase jstar is not Valid, yielding a strict relative interior point p of facet jstar
    have hnot_valid : ¬ Valid (S.erase jstar) := by
      intro hv
      have hmem : S.erase jstar ∈ Cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hle := hS_min (S.erase jstar) hmem
      have hlt : (S.erase jstar).card < S.card := Finset.card_erase_lt_of_mem hjstar_S
      omega
    unfold Valid at hnot_valid
    push Not at hnot_valid
    obtain ⟨y, hyS', i_bad, hi_bad⟩ := hnot_valid
    have hy_jstar : (b jstar : ℝ) < ∑ j, (M jstar j : ℝ) * y j := by
      by_contra hle; push Not at hle
      have hyS : ∀ i ∈ S, ∑ j, (M i j : ℝ) * y j ≤ (b i : ℝ) := by
        intro i hi
        by_cases heq : i = jstar
        · rw [heq]; exact hle
        · exact hyS' i (Finset.mem_erase.mpr ⟨heq, hi⟩)
      exact hi_bad.not_ge (hS_valid y hyS i_bad)
    let lhs0 : ℝ := ∑ j, (M jstar j : ℝ) * x₀ j
    let lhsy : ℝ := ∑ j, (M jstar j : ℝ) * y j
    have hdenom_pos : 0 < lhsy - lhs0 := by linarith [hx₀ jstar, hy_jstar]
    let t : ℝ := ((b jstar : ℝ) - lhs0) / (lhsy - lhs0)
    have ht_pos : 0 < t := div_pos (by linarith [hx₀ jstar]) hdenom_pos
    have ht_lt1 : t < 1 := (div_lt_one hdenom_pos).mpr (by linarith [hy_jstar])
    let p : Fin (d + 2) → ℝ := fun j => (1 - t) * x₀ j + t * y j
    have hp_eq : ∑ j, (M jstar j : ℝ) * p j = (b jstar : ℝ) := by
      have h1 : ∑ j, (M jstar j : ℝ) * p j = (1 - t) * lhs0 + t * lhsy := by
        simp only [p, lhs0, lhsy, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> (congr 1; ext j; ring)
      rw [h1]
      have hne : lhsy - lhs0 ≠ 0 := hdenom_pos.ne'
      calc
        (1 - t) * lhs0 + t * lhsy = lhs0 + t * (lhsy - lhs0) := by ring
        _ = lhs0 + ((b jstar : ℝ) - lhs0) := by dsimp [t]; rw [div_mul_cancel₀ _ hne]
        _ = (b jstar : ℝ) := by ring
    have hp_lt : ∀ i ∈ S.erase jstar, ∑ j, (M i j : ℝ) * p j < (b i : ℝ) := by
      intro i hi
      have h1 : ∑ j, (M i j : ℝ) * p j =
          (1 - t) * (∑ j, (M i j : ℝ) * x₀ j) + t * (∑ j, (M i j : ℝ) * y j) := by
        simp only [p, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> (congr 1; ext j; ring)
      rw [h1]
      have hxi : ∑ j, (M i j : ℝ) * x₀ j < (b i : ℝ) := hx₀ i
      have hyi : ∑ j, (M i j : ℝ) * y j ≤ (b i : ℝ) := hyS' i hi
      nlinarith
    -- Slice polytope to dimension d + 1 via x = Uinv * (b jstar, z)
    let ι' := {i : ι // i ∈ S.erase jstar}
    let N : Matrix ι (Fin (d + 2)) ℤ := M * Uinv
    let M' : Matrix ι' (Fin (d + 1)) ℤ := Matrix.of fun i c => N i.1 c.succ
    let b' : ι' → ℤ := fun i => b i.1 - N i.1 0 * b jstar
    -- Helper: Uinv * (Fin.cons c z) dot product with M i
    have hslice_int : ∀ (i : ι) (z : Fin (d + 1) → ℤ),
        ∑ j, M i j * (Uinv.mulVec (Fin.cons (b jstar) z)) j =
          N i 0 * b jstar + ∑ c : Fin (d + 1), N i c.succ * z c := by
      intro i z
      let v : Fin (d + 2) → ℤ := Fin.cons (b jstar) z
      have h1 : ∑ j, M i j * (Uinv.mulVec v) j = ∑ k : Fin (d + 2), N i k * v k := by
        simp only [Matrix.mulVec, dotProduct, N, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1; ext k; congr 1; ext j; ring
      change ∑ j, M i j * (Uinv.mulVec v) j = _
      rw [h1, Fin.sum_univ_succ]
      simp [v]
    have hslice_real : ∀ (i : ι) (z : Fin (d + 1) → ℝ),
        ∑ j, (M i j : ℝ) * ((Uinv.map (Int.cast : ℤ → ℝ)).mulVec (Fin.cons (b jstar : ℝ) z)) j =
          (N i 0 : ℝ) * (b jstar : ℝ) + ∑ c : Fin (d + 1), (N i c.succ : ℝ) * z c := by
      intro i z
      let v : Fin (d + 2) → ℝ := Fin.cons (b jstar : ℝ) z
      have h1 : ∑ j, (M i j : ℝ) * ((Uinv.map (Int.cast : ℤ → ℝ)).mulVec v) j =
          ∑ k : Fin (d + 2), (N i k : ℝ) * v k := by
        simp only [Matrix.mulVec, dotProduct, N, Matrix.mul_apply, Int.cast_sum, Int.cast_mul,
          Matrix.map_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1; ext k; congr 1; ext j; ring
      change ∑ j, (M i j : ℝ) * ((Uinv.map (Int.cast : ℤ → ℝ)).mulVec v) j = _
      rw [h1, Fin.sum_univ_succ]
      simp [v]
    have hN_jstar : ∀ k : Fin (d + 2), N jstar k = if k = 0 then 1 else 0 := by
      intro k
      calc
        N jstar k = ∑ j, M jstar j * Uinv j k := rfl
        _ = ∑ j, U 0 j * Uinv j k := by congr 1; ext j; rw [hU0 j]
        _ = (U * Uinv) 0 k := rfl
        _ = (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℤ) 0 k := by rw [hUU]
        _ = if k = 0 then 1 else 0 := by simp [Matrix.one_apply, eq_comm]
    -- Verify the 3 hypotheses for M', b' in dimension d + 1
    have hbm' : ∀ f : Fin (d + 1) → ι', |(M'.submatrix f id).det| ≤ 2 := by
      intro f
      let g : Fin (d + 2) → ι := Fin.cons jstar (fun a => (f a).1)
      have hdet_eq : (N.submatrix g id).det = (M'.submatrix f id).det := by
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have h0 : (N.submatrix g id) 0 0 = 1 := by simp [g, hN_jstar]
        have hs : ∀ c : Fin (d + 1), (N.submatrix g id) 0 c.succ = 0 := by
          intro c; simp [g, hN_jstar]
        simp only [Fin.val_zero, pow_zero, one_mul, h0, hs, mul_zero, zero_mul,
          Finset.sum_const_zero, add_zero]
        rfl
      have hNsub : N.submatrix g id = (M.submatrix g id) * Uinv := by
        ext a c; simp [N, Matrix.mul_apply]
      rw [← hdet_eq, hNsub, Matrix.det_mul, abs_mul, (abs_det_eq_one_iff Uinv).mpr hUinv_det,
        mul_one]
      exact hbm g
    have hbd' : ∃ R' : ℝ, ∀ z : Fin (d + 1) → ℝ,
        (∀ i : ι', ∑ c, (M' i c : ℝ) * z c ≤ (b' i : ℝ)) → ∀ c, |z c| ≤ R' := by
      let C_U : ℝ := ∑ k : Fin (d + 2), ∑ j : Fin (d + 2), |(U k j : ℝ)|
      refine ⟨C_U * max R 0, fun z hz c => ?_⟩
      let x : Fin (d + 2) → ℝ := (Uinv.map (Int.cast : ℤ → ℝ)).mulVec (Fin.cons (b jstar : ℝ) z)
      have hxS : ∀ i ∈ S, ∑ j, (M i j : ℝ) * x j ≤ (b i : ℝ) := by
        intro i hi
        rw [hslice_real i z]
        by_cases heq : i = jstar
        · subst heq
          simp only [hN_jstar, ↓reduceIte, Int.cast_one, one_mul, Fin.succ_ne_zero, Int.cast_zero,
            zero_mul, Finset.sum_const_zero, add_zero, le_refl]
        · have hi' : i ∈ S.erase jstar := Finset.mem_erase.mpr ⟨heq, hi⟩
          have hzi := hz ⟨i, hi'⟩
          simp only [M', b', Matrix.of_apply, Int.cast_sub, Int.cast_mul] at hzi
          linarith
      have hxR : ∀ j, |x j| ≤ max R 0 := fun j => (hR x (hS_valid x hxS) j).trans (le_max_left _ _)
      have hUx : (U.map (Int.cast : ℤ → ℝ)).mulVec x = Fin.cons (b jstar : ℝ) z := by
        dsimp [x]
        have hUmul : U.map (Int.cast : ℤ → ℝ) * Uinv.map (Int.cast : ℤ → ℝ) = 1 := by
          change U.map (Int.castRingHom ℝ) * Uinv.map (Int.castRingHom ℝ) = 1
          rw [← Matrix.map_mul, hUU]; simp [Matrix.map_one]
        rw [Matrix.mulVec_mulVec, hUmul, Matrix.one_mulVec]
      have hzc : z c = ∑ j : Fin (d + 2), (U c.succ j : ℝ) * x j := by
        have := congrFun hUx c.succ
        simpa [Matrix.mulVec, dotProduct] using this.symm
      rw [hzc]
      calc
        |∑ j, (U c.succ j : ℝ) * x j|
            ≤ ∑ j, |(U c.succ j : ℝ) * x j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |(U c.succ j : ℝ)| * |x j| := by congr 1; ext j; exact abs_mul _ _
        _ ≤ ∑ j, |(U c.succ j : ℝ)| * max R 0 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxR j) (abs_nonneg _)
        _ = (∑ j, |(U c.succ j : ℝ)|) * max R 0 := (Finset.sum_mul _ _ _).symm
        _ ≤ C_U * max R 0 := by
            apply mul_le_mul_of_nonneg_right _ (le_max_right _ _)
            exact Finset.single_le_sum (f := fun k => ∑ j, |(U k j : ℝ)|)
              (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ c.succ)
    have hint' : ∃ z₀ : Fin (d + 1) → ℝ, ∀ i : ι', ∑ c, (M' i c : ℝ) * z₀ c < (b' i : ℝ) := by
      let Up : Fin (d + 2) → ℝ := (U.map (Int.cast : ℤ → ℝ)).mulVec p
      have hUp0 : Up 0 = (b jstar : ℝ) := by
        dsimp [Up]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        calc
          ∑ j, (U 0 j : ℝ) * p j = ∑ j, (M jstar j : ℝ) * p j := by
              congr 1; ext j; rw [hU0 j]
          _ = (b jstar : ℝ) := hp_eq
      let z₀ : Fin (d + 1) → ℝ := fun c => Up c.succ
      have hUinv_z0 : (Uinv.map (Int.cast : ℤ → ℝ)).mulVec (Fin.cons (b jstar : ℝ) z₀) = p := by
        have hcons : Fin.cons (b jstar : ℝ) z₀ = Up := by
          ext k; refine Fin.cases ?_ (fun _ => rfl) k; exact hUp0.symm
        rw [hcons]
        dsimp [Up]
        have hUmul' : Uinv.map (Int.cast : ℤ → ℝ) * U.map (Int.cast : ℤ → ℝ) = 1 := by
          change Uinv.map (Int.castRingHom ℝ) * U.map (Int.castRingHom ℝ) = 1
          rw [← Matrix.map_mul, hUinvU]; simp [Matrix.map_one]
        rw [Matrix.mulVec_mulVec, hUmul', Matrix.one_mulVec]
      refine ⟨z₀, fun i => ?_⟩
      have h1 := hslice_real i.1 z₀
      rw [hUinv_z0] at h1
      have h2 := hp_lt i.1 i.2
      simp only [M', b', Matrix.of_apply, Int.cast_sub, Int.cast_mul]
      linarith
    -- Apply induction hypothesis in dimension d + 1
    obtain ⟨zstar, hzstar⟩ := bimodular_polytope_has_int_point (d + 1) M' b' hbm' hbd' hint'
    let xstar : Fin (d + 2) → ℤ := Uinv.mulVec (Fin.cons (b jstar) zstar)
    refine ⟨xstar, fun i => ?_⟩
    have hxS : ∀ i' ∈ S, ∑ j, (M i' j : ℝ) * (xstar j : ℝ) ≤ (b i' : ℝ) := by
      intro i' hi'
      have hint_le : ∑ j, M i' j * xstar j ≤ b i' := by
        dsimp [xstar]
        rw [hslice_int i' zstar]
        by_cases heq : i' = jstar
        · subst heq
          simp [hN_jstar]
        · have hi'' : i' ∈ S.erase jstar := Finset.mem_erase.mpr ⟨heq, hi'⟩
          have hz := hzstar ⟨i', hi''⟩
          simp only [M', b', Matrix.of_apply] at hz
          omega
      exact_mod_cast hint_le
    exact_mod_cast hS_valid (fun j => (xstar j : ℝ)) hxS i

/-! ### Part 5: Assembly of H2 -/

private lemma solution_aux : OMA.R_g_ip_proximity_delta_minus_1_R1_H2_R1.H2 := by
  intro m n A e _ _ hArank _ hAbimod _ v hv_nonneg hv_ker _ _ hno_int j₀
  by_contra hgt
  push Not at hgt
  -- Support S = {j | 0 < v j}
  let S : Finset (Fin n) := Finset.univ.filter fun j => 0 < v j
  have hj₀S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, lt_trans zero_lt_one hgt⟩
  let s : ℕ := S.card
  let eS_equiv : Fin s ≃ S := (Fintype.equivFinOfCardEq (by simp [s])).symm
  let eS : Fin s → Fin n := fun k => (eS_equiv k).1
  have heS_inj : Function.Injective eS := fun a b h => eS_equiv.injective (Subtype.ext h)
  let AS : Matrix (Fin m) (Fin s) ℤ := A.submatrix id eS
  obtain ⟨r, hr_le, V, Vinv, hVV, hVV', hVdet, hAS_rank, hzero⟩ :=
    exists_unimodular_ker_basis AS
  have hr_m : r ≤ m := by
    rw [← hAS_rank]
    change Module.finrank ℚ (LinearMap.range (AS.map (Int.cast : ℤ → ℚ)).mulVecLin) ≤ m
    have hle := Submodule.finrank_le (LinearMap.range (AS.map (Int.cast : ℤ → ℚ)).mulVecLin)
    simpa [Module.finrank_pi, Fintype.card_fin] using hle
  let d : ℕ := s - r
  let Z : Matrix (Fin s) (Fin d) ℤ := Matrix.of fun i j => V i ⟨r + j.val, by omega⟩
  have hZ_bimod : ∀ I : Fin d → Fin s, |(Z.submatrix I id).det| ≤ 2 :=
    bimodular_ker_basis A hArank hAbimod eS hr_le hr_m V Vinv hVV hVV' hVdet hAS_rank hzero
  -- Express v_S as Z * y_v
  let vS : Fin s → ℝ := fun k => v (eS k)
  have hvS_pos : ∀ k : Fin s, 0 < vS k := fun k => (Finset.mem_filter.mp (eS_equiv k).2).2
  have hvS_ker : (AS.map (Int.cast : ℤ → ℝ)).mulVec vS = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, AS, Matrix.submatrix_apply, id_eq,
      vS, Pi.zero_apply]
    have hsum := hv_ker i
    rw [← Finset.sum_subset (Finset.subset_univ S)] at hsum
    · rw [← hsum]
      exact (Finset.sum_bij (fun (k : Fin s) _ => eS k)
        (fun k _ => (eS_equiv k).2)
        (fun a _ b _ h => heS_inj h)
        (fun j hj => ⟨eS_equiv.symm ⟨j, hj⟩, Finset.mem_univ _, by simp [eS]⟩)
        (fun _ _ => rfl))
    · intro j _ hjS
      have hle : v j ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
      have heq0 : v j = 0 := le_antisymm hle (hv_nonneg j)
      simp [heq0]
  -- Decompose Vinv * vS into first r coordinates (must be 0!) and last d coordinates y_v
  let u : Fin s → ℝ := (Vinv.map (Int.cast : ℤ → ℝ)).mulVec vS
  have hVu : (V.map (Int.cast : ℤ → ℝ)).mulVec u = vS := by
    dsimp [u]
    have hVmul : V.map (Int.cast : ℤ → ℝ) * Vinv.map (Int.cast : ℤ → ℝ) = 1 := by
      change V.map (Int.castRingHom ℝ) * Vinv.map (Int.castRingHom ℝ) = 1
      rw [← Matrix.map_mul, hVV]; simp [Matrix.map_one]
    rw [Matrix.mulVec_mulVec, hVmul, Matrix.one_mulVec]
  -- Prove u k = 0 for k < r using linear independence of first r columns of AS * V over ℝ
  have hu_first_zero : ∀ a : Fin r, u ⟨a.val, by omega⟩ = 0 := by
    let W : Matrix (Fin s) (Fin r) ℤ := Matrix.of fun i j => V i ⟨j.val, by omega⟩
    let AW : Matrix (Fin m) (Fin r) ℤ := AS * W
    have hAW_rank : (AW.map (Int.cast : ℤ → ℚ)).rank = r := by
      have hrange_eq :
          LinearMap.range (AW.map (Int.cast : ℤ → ℚ)).mulVecLin =
            LinearMap.range ((AS * V).map (Int.cast : ℤ → ℚ)).mulVecLin := by
        apply le_antisymm
        · rintro y ⟨x, rfl⟩
          refine ⟨fun k => if hk : k.val < r then x ⟨k.val, hk⟩ else 0, ?_⟩
          ext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
          let eqv : Fin (r + d) ≃ Fin s := finCongr (by omega)
          rw [← Equiv.sum_comp eqv, Fin.sum_univ_add]
          have hright : ∑ b : Fin d, (((AS * V) i (eqv (Fin.natAdd r b)) : ℤ) : ℚ) *
              (if hk : (eqv (Fin.natAdd r b)).val < r then
                x ⟨(eqv (Fin.natAdd r b)).val, hk⟩ else 0) = 0 := by
            apply Finset.sum_eq_zero; intro b _
            have hb : ¬ (eqv (Fin.natAdd r b)).val < r := by change ¬ r + b.val < r; omega
            simp [hb]
          rw [hright, add_zero]
          congr 1; ext k
          have hk : (eqv (Fin.castAdd d k)).val = k.val := rfl
          simp only [hk, k.isLt, ↓reduceDIte]
          have hcol : AW i k = (AS * V) i ⟨k.val, by omega⟩ := by simp [AW, W, Matrix.mul_apply]
          rw [hcol]; rfl
        · rintro y ⟨x, rfl⟩
          refine ⟨fun k => x ⟨k.val, by omega⟩, ?_⟩
          ext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
          let eqv : Fin (r + d) ≃ Fin s := finCongr (by omega)
          rw [← Equiv.sum_comp eqv, Fin.sum_univ_add]
          have hright : ∑ b : Fin d, (((AS * V) i (eqv (Fin.natAdd r b)) : ℤ) : ℚ) *
              x (eqv (Fin.natAdd r b)) = 0 := by
            apply Finset.sum_eq_zero; intro b _
            have hz := hzero i (eqv (Fin.natAdd r b)) (by change r ≤ r + b.val; omega)
            simp [AS, hz]
          rw [hright, add_zero]
          rfl
      change Module.finrank ℚ (LinearMap.range (AW.map (Int.cast : ℤ → ℚ)).mulVecLin) = r
      rw [hrange_eq]
      change ((AS * V).map (Int.cast : ℤ → ℚ)).rank = r
      rw [rank_mul_unimodular AS V Vinv hVV hVV']
      exact hAS_rank
    -- There exist r rows of AW with nonzero determinant over ℤ (hence over ℝ)
    have hAW_kerQ : ∀ x : Fin r → ℚ, (AW.map (Int.cast : ℤ → ℚ)).mulVec x = 0 → x = 0 := by
      have hker0 : LinearMap.ker (AW.map (Int.cast : ℤ → ℚ)).mulVecLin = ⊥ := by
        have h := LinearMap.finrank_range_add_finrank_ker (AW.map (Int.cast : ℤ → ℚ)).mulVecLin
        simp only [Module.finrank_pi, Fintype.card_fin] at h
        change (AW.map (Int.cast : ℤ → ℚ)).rank +
          Module.finrank ℚ (LinearMap.ker (AW.map (Int.cast : ℤ → ℚ)).mulVecLin) = r at h
        rw [hAW_rank] at h
        exact Submodule.finrank_eq_zero.mp (by omega)
      intro x hx
      have hmem : x ∈ LinearMap.ker (AW.map (Int.cast : ℤ → ℚ)).mulVecLin := hx
      rw [hker0, Submodule.mem_bot] at hmem
      exact hmem
    -- Use rank_transpose of AW to find an r x r invertible submatrix over ℚ (hence over ℝ)
    have hAW_det : ∃ R_rows : Fin r → Fin m, (AW.submatrix R_rows id).det ≠ 0 := by
      -- Direct over ℚ via exists_col_extension on (AWᵀ)
      let W0 : Matrix (Fin r) (Fin 0) ℚ := Matrix.of fun _ j => Fin.elim0 j
      have hW0 : LinearIndependent ℚ (fun j : Fin 0 => fun i : Fin r => W0 i j) :=
        linearIndependent_empty_type
      have hAWT_rank : (AW.map (Int.cast : ℤ → ℚ))ᵀ.rank = r := by
        rw [Matrix.rank_transpose]; exact hAW_rank
      obtain ⟨R_rows, hR_li⟩ :=
        exists_col_extension (Nat.zero_le r) W0 hW0 (AW.map (Int.cast : ℤ → ℚ))ᵀ hAWT_rank
      refine ⟨fun a => R_rows ⟨a.val, by omega⟩, ?_⟩
      intro hdet0
      have hdetQ0 : ((AW.submatrix (fun a => R_rows ⟨a.val, by omega⟩) id).map
          (Int.cast : ℤ → ℚ)).det = 0 := by
        change ((Int.castRingHom ℚ).mapMatrix
          (AW.submatrix (fun a => R_rows ⟨a.val, by omega⟩) id)).det = 0
        rw [← RingHom.map_det, hdet0, map_zero]
      rw [← Matrix.det_transpose] at hdetQ0
      obtain ⟨c, hc0, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ0
      have hli : LinearIndependent ℚ
          (fun a : Fin r => fun j : Fin r => (AW (R_rows ⟨a.val, by omega⟩) j : ℚ)) := by
        let eqv : Fin r ≃ Fin 0 ⊕ Fin (r - 0) :=
          (finCongr (by omega : r = r - 0)).trans (Equiv.emptySum (Fin 0) (Fin (r - 0))).symm
        have hcomp : (Sum.elim (fun j : Fin 0 => fun i : Fin r => W0 i j)
            (fun a : Fin (r - 0) => fun j : Fin r => (AW (R_rows a) j : ℚ))) ∘ eqv =
            (fun a : Fin r => fun j : Fin r => (AW (R_rows ⟨a.val, by omega⟩) j : ℚ)) := by
          ext a j; simp [eqv]
        exact (linearIndependent_equiv' eqv hcomp).mpr hR_li
      have hsum : ∑ a : Fin r, c a • (fun j : Fin r => (AW (R_rows ⟨a.val, by omega⟩) j : ℚ)) = 0 := by
        ext j
        have hj := congrFun hMc j
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hj
      exact hc0 (funext (Fintype.linearIndependent_iff.mp hli c hsum))
    obtain ⟨R_rows, hR_det⟩ := hAW_det
    let u₁ : Fin r → ℝ := fun a => u ⟨a.val, by omega⟩
    have hAW_u1 : (AW.map (Int.cast : ℤ → ℝ)).mulVec u₁ = 0 := by
      ext i
      have hi := congrFun hvS_ker i
      have hASVmul : (AS * V).map (Int.cast : ℤ → ℝ) =
          AS.map (Int.cast : ℤ → ℝ) * V.map (Int.cast : ℤ → ℝ) := by
        change (AS * V).map (Int.castRingHom ℝ) =
          AS.map (Int.castRingHom ℝ) * V.map (Int.castRingHom ℝ)
        exact Matrix.map_mul
      rw [← hVu, Matrix.mulVec_mulVec, ← hASVmul] at hi
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at hi ⊢
      let eqv : Fin (r + d) ≃ Fin s := finCongr (by omega)
      rw [← Equiv.sum_comp eqv, Fin.sum_univ_add] at hi
      have hright : ∑ b : Fin d, (((AS * V) i (eqv (Fin.natAdd r b)) : ℤ) : ℝ) *
          u (eqv (Fin.natAdd r b)) = 0 := by
        apply Finset.sum_eq_zero; intro b _
        have hz := hzero i (eqv (Fin.natAdd r b)) (by change r ≤ r + b.val; omega)
        simp [AS, hz]
      rw [hright, add_zero] at hi
      rw [← hi]
      rfl
    have hsub_u1 : ((AW.submatrix R_rows id).map (Int.cast : ℤ → ℝ)).mulVec u₁ = 0 := by
      ext a; exact congrFun hAW_u1 (R_rows a)
    have hdetR_ne : ((AW.submatrix R_rows id).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      change ((Int.castRingHom ℝ).mapMatrix (AW.submatrix R_rows id)).det ≠ 0
      rw [← RingHom.map_det]
      exact Int.cast_ne_zero.mpr hR_det
    have hu1_zero : u₁ = 0 := by
      by_contra hne
      exact hdetR_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u₁, hne, hsub_u1⟩)
    exact fun a => congrFun hu1_zero a
  -- Hence vS = Z * y_v
  let yv : Fin d → ℝ := fun b => u ⟨r + b.val, by omega⟩
  have hZyv : (Z.map (Int.cast : ℤ → ℝ)).mulVec yv = vS := by
    ext k
    rw [← congrFun hVu k]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    let eqv : Fin (r + d) ≃ Fin s := finCongr (by omega)
    rw [← Equiv.sum_comp eqv, Fin.sum_univ_add]
    have hleft : ∑ a : Fin r, (V k (eqv (Fin.castAdd d a)) : ℝ) * u (eqv (Fin.castAdd d a)) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      have heq : eqv (Fin.castAdd d a) = ⟨a.val, by omega⟩ := by ext; rfl
      rw [heq, hu_first_zero a, mul_zero]
    rw [hleft, zero_add]
    rfl
  -- Build the bounded full-dimensional bimodular polytope Q = {y : 0 <= Z y <= ceil(vS), 1 <= (Z y)_j0}
  let k₀ : Fin s := eS_equiv.symm ⟨j₀, hj₀S⟩
  have hk₀_eq : eS k₀ = j₀ := by simp [eS, k₀]
  let ι := Fin s ⊕ Fin s ⊕ Unit
  let M : Matrix ι (Fin d) ℤ := Matrix.of fun i c =>
    match i with
    | Sum.inl k => -Z k c
    | Sum.inr (Sum.inl k) => Z k c
    | Sum.inr (Sum.inr ()) => -Z k₀ c
  let b : ι → ℤ := fun i =>
    match i with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl k) => ⌈vS k⌉
    | Sum.inr (Sum.inr ()) => -1
  -- 1. Bimodularity of M
  have hM_bm : ∀ f : Fin d → ι, |(M.submatrix f id).det| ≤ 2 := by
    intro f
    let idx : ι → Fin s := fun i => match i with
      | Sum.inl k => k
      | Sum.inr (Sum.inl k) => k
      | Sum.inr (Sum.inr ()) => k₀
    let sgn : ι → ℤ := fun i => match i with
      | Sum.inl _ => -1
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr ()) => -1
    have hMf : M.submatrix f id =
        Matrix.diagonal (fun a => sgn (f a)) * Z.submatrix (idx ∘ f) id := by
      ext a c
      simp only [Matrix.submatrix_apply, id_eq, Matrix.diagonal_mul, Function.comp_apply]
      rcases f a with k | (k | ⟨⟩) <;> simp [M, idx, sgn]
    rw [hMf, Matrix.det_mul, Matrix.det_diagonal, abs_mul]
    have hprod_abs : |∏ a : Fin d, sgn (f a)| = 1 := by
      rw [Finset.abs_prod]
      apply Finset.prod_eq_one
      intro a _
      rcases f a with k | (k | ⟨⟩) <;> simp [sgn]
    rw [hprod_abs, one_mul]
    exact hZ_bimod (idx ∘ f)
  -- 2. Boundedness of Q
  have hM_bd : ∃ R : ℝ, ∀ y : Fin d → ℝ,
      (∀ i : ι, ∑ c, (M i c : ℝ) * y c ≤ (b i : ℝ)) → ∀ c, |y c| ≤ R := by
    let Bmax : ℝ := ∑ k : Fin s, |(⌈vS k⌉ : ℝ)|
    let Cinv : ℝ := ∑ i : Fin s, ∑ k : Fin s, |(Vinv i k : ℝ)|
    refine ⟨Cinv * Bmax, fun y hy c => ?_⟩
    have hZy_bd : ∀ k : Fin s, |(Z.map (Int.cast : ℤ → ℝ)).mulVec y k| ≤ Bmax := by
      intro k
      have hlo := hy (Sum.inl k)
      have hhi := hy (Sum.inr (Sum.inl k))
      have hlo' : 0 ≤ ∑ j, (Z k j : ℝ) * y j := by
        simp only [M, b, Matrix.of_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
          Int.cast_zero] at hlo
        linarith
      simp only [M, b, Matrix.of_apply] at hhi
      have hval : (Z.map (Int.cast : ℤ → ℝ)).mulVec y k = ∑ j, (Z k j : ℝ) * y j := rfl
      rw [hval, abs_of_nonneg hlo']
      exact hhi.trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun k' => |(⌈vS k'⌉ : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))
    -- Recover y from Vinv * (Z * y)
    have hrec : y c = ∑ k : Fin s, (Vinv ⟨r + c.val, by omega⟩ k : ℝ) *
        (Z.map (Int.cast : ℤ → ℝ)).mulVec y k := by
      let yext : Fin s → ℝ := fun j =>
        if hj : r ≤ j.val then y ⟨j.val - r, by omega⟩ else 0
      have hV_yext : (V.map (Int.cast : ℤ → ℝ)).mulVec yext =
          (Z.map (Int.cast : ℤ → ℝ)).mulVec y := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        let eqv : Fin (r + d) ≃ Fin s := finCongr (by omega)
        rw [← Equiv.sum_comp eqv, Fin.sum_univ_add]
        have hleft : ∑ a : Fin r, (V k (eqv (Fin.castAdd d a)) : ℝ) *
            yext (eqv (Fin.castAdd d a)) = 0 := by
          apply Finset.sum_eq_zero; intro a _
          have ha : ¬ r ≤ (eqv (Fin.castAdd d a)).val := by change ¬ r ≤ a.val; omega
          simp [yext, ha]
        rw [hleft, zero_add]
        congr 1; ext j
        have hj : r ≤ (eqv (Fin.natAdd r j)).val := by change r ≤ r + j.val; omega
        have hsub : (eqv (Fin.natAdd r j)).val - r = j.val := by change r + j.val - r = j.val; omega
        have hfin : (⟨(eqv (Fin.natAdd r j)).val - r, by omega⟩ : Fin d) = j := Fin.ext hsub
        simp only [yext, hj, ↓reduceDIte, hfin, Z, Matrix.of_apply]
        rfl
      have hmul : (Vinv.map (Int.cast : ℤ → ℝ)).mulVec ((Z.map (Int.cast : ℤ → ℝ)).mulVec y) =
          yext := by
        have hVmul' : Vinv.map (Int.cast : ℤ → ℝ) * V.map (Int.cast : ℤ → ℝ) = 1 := by
          change Vinv.map (Int.castRingHom ℝ) * V.map (Int.castRingHom ℝ) = 1
          rw [← Matrix.map_mul, hVV']; simp [Matrix.map_one]
        rw [← hV_yext, Matrix.mulVec_mulVec, hVmul', Matrix.one_mulVec]
      have hc := congrFun hmul ⟨r + c.val, by omega⟩
      have hge : r ≤ (⟨r + c.val, by omega⟩ : Fin s).val := by simp
      have hsub : (⟨r + c.val, by omega⟩ : Fin s).val - r = c.val := by simp
      have hyext_c : yext ⟨r + c.val, by omega⟩ = y c := by
        simp only [yext, hge, ↓reduceDIte]
        congr 1; ext; exact hsub
      rw [hyext_c] at hc
      exact hc.symm
    rw [hrec]
    calc
      |∑ k, (Vinv ⟨r + c.val, by omega⟩ k : ℝ) * (Z.map (Int.cast : ℤ → ℝ)).mulVec y k|
          ≤ ∑ k, |(Vinv ⟨r + c.val, by omega⟩ k : ℝ) * (Z.map (Int.cast : ℤ → ℝ)).mulVec y k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |(Vinv ⟨r + c.val, by omega⟩ k : ℝ)| * |(Z.map (Int.cast : ℤ → ℝ)).mulVec y k| := by
          congr 1; ext k; exact abs_mul _ _
      _ ≤ ∑ k, |(Vinv ⟨r + c.val, by omega⟩ k : ℝ)| * Bmax :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hZy_bd k) (abs_nonneg _)
      _ = (∑ k, |(Vinv ⟨r + c.val, by omega⟩ k : ℝ)|) * Bmax := (Finset.sum_mul _ _ _).symm
      _ ≤ Cinv * Bmax := by
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          exact Finset.single_le_sum (f := fun i => ∑ k, |(Vinv i k : ℝ)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ (⟨r + c.val, by omega⟩ : Fin s))
  -- 3. Strict interior point y0 = lam • yv with lam = (1 + 1 / v j0) / 2
  have hM_int : ∃ y₀ : Fin d → ℝ, ∀ i : ι, ∑ c, (M i c : ℝ) * y₀ c < (b i : ℝ) := by
    have hvj0_pos : 0 < v j₀ := lt_trans zero_lt_one hgt
    let lam : ℝ := (1 + 1 / v j₀) / 2
    have hlam_pos : 0 < lam := by dsimp [lam]; positivity
    have hlam_lt1 : lam < 1 := by
      have hinv : 1 / v j₀ < 1 := (div_lt_one hvj0_pos).mpr hgt
      dsimp [lam]; linarith
    have hlam_gt : 1 < lam * v j₀ := by
      have hcalc : lam * v j₀ = (v j₀ + 1) / 2 := by
        calc
          lam * v j₀ = (v j₀ + (1 / v j₀) * v j₀) / 2 := by dsimp [lam]; ring
          _ = (v j₀ + 1) / 2 := by rw [one_div_mul_cancel hvj0_pos.ne']
      linarith
    refine ⟨fun c => lam * yv c, fun i => ?_⟩
    have hlin : ∀ k : Fin s, ∑ c, (Z k c : ℝ) * (lam * yv c) = lam * vS k := by
      intro k
      calc
        ∑ c, (Z k c : ℝ) * (lam * yv c) = lam * ∑ c, (Z k c : ℝ) * yv c := by
            rw [Finset.mul_sum]; congr 1; ext c; ring
        _ = lam * (Z.map (Int.cast : ℤ → ℝ)).mulVec yv k := rfl
        _ = lam * vS k := by rw [hZyv]
    rcases i with k | (k | ⟨⟩)
    · simp only [M, b, Matrix.of_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Int.cast_zero]
      rw [hlin k]
      have : 0 < lam * vS k := mul_pos hlam_pos (hvS_pos k)
      linarith
    · simp only [M, b, Matrix.of_apply]
      rw [hlin k]
      have h1 : lam * vS k < vS k := by nlinarith [hvS_pos k]
      exact lt_of_lt_of_le h1 (Int.le_ceil (vS k))
    · simp only [M, b, Matrix.of_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, Int.cast_one]
      rw [hlin k₀]
      have hk0v : vS k₀ = v j₀ := by simp [vS, hk₀_eq]
      rw [hk0v]; linarith
  -- Apply Veselov-Chirkov to obtain an integer point ystar in Q
  obtain ⟨ystar, hystar⟩ := bimodular_polytope_has_int_point d M b hM_bm hM_bd hM_int
  -- Extend Z * ystar by 0 outside S to w : Fin n → ℤ
  let wS : Fin s → ℤ := Z.mulVec ystar
  let w : Fin n → ℤ := fun j => if hj : j ∈ S then wS (eS_equiv.symm ⟨j, hj⟩) else 0
  have hw_ker : ∀ i : Fin m, ∑ j : Fin n, (A i j : ℝ) * (w j : ℝ) = 0 := by
    intro i
    have hAw_int : ∑ j : Fin n, A i j * w j = 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · have hbij : ∑ j ∈ S, A i j * w j = ∑ k : Fin s, AS i k * wS k := by
          refine (Finset.sum_bij (fun (k : Fin s) _ => eS k)
            (fun k _ => (eS_equiv k).2)
            (fun a _ b _ h => heS_inj h)
            (fun j hj => ⟨eS_equiv.symm ⟨j, hj⟩, Finset.mem_univ _, by simp [eS]⟩)
            (fun k _ => ?_)).symm
          have hkS : eS k ∈ S := (eS_equiv k).2
          have hsym : eS_equiv.symm ⟨eS k, hkS⟩ = k := by
            apply eS_equiv.injective; apply Subtype.ext; simp [eS]
          simp [w, hkS, hsym, AS]
        rw [hbij]
        calc
          ∑ k : Fin s, AS i k * wS k
              = ∑ c : Fin d, ((AS * Z) i c) * ystar c := by
                simp only [wS, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum,
                  Finset.sum_mul]
                rw [Finset.sum_comm]
                congr 1; ext c; congr 1; ext k; ring
          _ = 0 := by
              apply Finset.sum_eq_zero; intro c _
              have hAZ : (AS * Z) i c = (AS * V) i ⟨r + c.val, by omega⟩ := by
                simp [Z, Matrix.mul_apply]
              rw [hAZ, hzero i ⟨r + c.val, by omega⟩ (by simp), zero_mul]
      · intro j _ hjS; simp [w, hjS]
    exact_mod_cast hAw_int
  have hw_box : ∀ j : Fin n, 0 ≤ w j ∧ w j ≤ ⌈v j⌉ := by
    intro j
    by_cases hjS : j ∈ S
    · let k : Fin s := eS_equiv.symm ⟨j, hjS⟩
      have hwk : w j = wS k := by simp [w, hjS, k]
      have hvk : vS k = v j := by simp [vS, eS, k]
      rw [hwk, ← hvk]
      have hlo := hystar (Sum.inl k)
      have hhi := hystar (Sum.inr (Sum.inl k))
      simp only [M, b, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib] at hlo
      simp only [M, b, Matrix.of_apply] at hhi
      exact ⟨by change 0 ≤ ∑ c, Z k c * ystar c; omega, hhi⟩
    · have hle : v j ≤ 0 := by
        by_contra hpos; push Not at hpos
        exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩)
      have heq0 : v j = 0 := le_antisymm hle (hv_nonneg j)
      simp [w, hjS, heq0]
  have hw_zero := hno_int w hw_ker hw_box
  have hw_j0 : 1 ≤ w j₀ := by
    have hwk0 : w j₀ = wS k₀ := by simp [w, hj₀S, k₀]
    rw [hwk0]
    have h1 := hystar (Sum.inr (Sum.inr ()))
    simp only [M, b, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib] at h1
    change 1 ≤ ∑ c, Z k₀ c * ystar c
    omega
  have := congrFun hw_zero j₀
  simp only [Pi.zero_apply] at this
  omega

end OMA.P_g_ip_proximity_delta_minus_1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_g_ip_proximity_delta_minus_1_R1_H2_R1.H2 :=
  OMA.P_g_ip_proximity_delta_minus_1_R1_H2_R1_H2.solution_aux
