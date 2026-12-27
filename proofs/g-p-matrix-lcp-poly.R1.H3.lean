import OMAReductions.R_g_p_matrix_lcp_poly_R1

/-!
# Proof of `g-p-matrix-lcp-poly.R1.H3`

Given any polynomial-time support-mask producer `f : List Bool → List Bool`, we construct a
polynomial-time algorithm `fun x => solveFromMask (encPair (f x) x)` that parses `(n, M, q)`,
extracts the support `S ⊆ Fin n`, clears row denominators, solves the `|S| × |S|` linear system
over `ℤ` via fraction-free Gauss-Jordan (Bareiss) elimination with row pivoting, reduces each
coordinate by its `gcd`, and outputs `encodeVec` padded with zeros outside `S`.

The Turing machine model `PolyTimeFun` is developed directly against the definitions of
`OMA.S_g_p_matrix_lcp_poly` (two-tape binary TM primitives, self-delimiting pairs and lists,
bounded iteration, binary `ℕ`/`ℤ`/`ℚ` arithmetic, and Cramer/Bareiss determinant algebra).
-/

open OMA.S_g_p_matrix_lcp_poly

namespace OMA.P_g_p_matrix_lcp_poly_R1_H3

-- === sec3a_bareiss_math.lean ===

section BareissMath

variable {m : ℕ}

/-- Leading `k × k` principal submatrix of `M` (first `k` rows and columns). -/
def leadSub (M : Matrix (Fin m) (Fin (m + 1)) ℤ) (k : ℕ) (hk : k ≤ m) :
    Matrix (Fin k) (Fin k) ℤ :=
  fun i j => M (Fin.castLE hk i) (Fin.castLE (by omega) j)

/-- Determinant of the leading `k × k` principal submatrix (`1` for `k = 0`). -/
def leadDet (M : Matrix (Fin m) (Fin (m + 1)) ℤ) (k : ℕ) (hk : k ≤ m) : ℤ :=
  (leadSub M k hk).det

/-- Bordered `(k + 1) × (k + 1)` matrix formed by rows `0..k-1, i` and columns `0..k-1, j`. -/
def borderSub (M : Matrix (Fin m) (Fin (m + 1)) ℤ) (k : ℕ) (hk : k ≤ m)
    (i : Fin m) (j : Fin (m + 1)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  fun r c =>
    let row := Fin.lastCases i (fun r' => Fin.castLE hk r') r
    let col := Fin.lastCases j (fun c' => Fin.castLE (by omega) c') c
    M row col

/-- Canonical Bareiss matrix at stage `k` (after eliminating columns `0..k-1` both above and below):
- For `i < k`: `adj(P_k) · M_{[0..k-1], :}` (which equals `det(P_k)` times column `j` with col `i` replaced).
- For `i ≥ k`: `det(borderSub M k i j)`. -/
def bareissMat (M : Matrix (Fin m) (Fin (m + 1)) ℤ) (k : ℕ) (hk : k ≤ m) :
    Matrix (Fin m) (Fin (m + 1)) ℤ :=
  fun i j =>
    if hi : i.val < k then
      ∑ r : Fin k, (leadSub M k hk).adjugate ⟨i.val, hi⟩ r * M (Fin.castLE hk r) j
    else
      (borderSub M k hk i j).det

lemma leadDet_zero (M : Matrix (Fin m) (Fin (m + 1)) ℤ) : leadDet M 0 (Nat.zero_le _) = 1 := by
  simp [leadDet]

lemma bareissMat_zero (M : Matrix (Fin m) (Fin (m + 1)) ℤ) :
    bareissMat M 0 (Nat.zero_le _) = fun i j => M i j := by
  ext i j
  simp only [bareissMat, Nat.not_lt_zero, ↓reduceDIte]
  rw [Matrix.det_fin_one]
  rfl

/-- Schur-complement identity for `borderSub`:
`(borderSub M k i j).det = leadDet M k * M i j - ∑ r : Fin k, M i r * (adj(P_k) · M_{·, j}) r`. -/
lemma det_borderSub_eq (M : Matrix (Fin m) (Fin (m + 1)) ℤ) (k : ℕ) (hk : k ≤ m)
    (i : Fin m) (j : Fin (m + 1)) (hdet : leadDet M k hk ≠ 0) :
    (borderSub M k hk i j).det =
      leadDet M k hk * M i j -
        ∑ r : Fin k, M i (Fin.castLE (by omega) r) *
          (∑ s : Fin k, (leadSub M k hk).adjugate r s * M (Fin.castLE hk s) j) := by
  -- Prove over ℚ using block triangular factorization!
  have hcast : ((borderSub M k hk i j).det : ℚ) =
      (leadDet M k hk : ℚ) * (M i j : ℚ) -
        ∑ r : Fin k, (M i (Fin.castLE (by omega) r) : ℚ) *
          (∑ s : Fin k, ((leadSub M k hk).adjugate r s : ℚ) * (M (Fin.castLE hk s) j : ℚ)) := by
    let e : Fin k ⊕ Unit ≃ Fin (k + 1) :=
      { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last k)
        invFun := Fin.lastCases (Sum.inr ()) Sum.inl
        left_inv := fun x => by cases x with | inl r => simp | inr u => cases u; simp
        right_inv := fun x => by cases x using Fin.lastCases <;> simp }
    let P : Matrix (Fin k) (Fin k) ℚ := (Int.castRingHom ℚ).mapMatrix (leadSub M k hk)
    let u : Matrix (Fin k) Unit ℚ := fun r _ => (M (Fin.castLE hk r) j : ℚ)
    let v : Matrix Unit (Fin k) ℚ := fun _ c => (M i (Fin.castLE (by omega) c) : ℚ)
    let w : Matrix Unit Unit ℚ := fun _ _ => (M i j : ℚ)
    have hPdet : P.det = (leadDet M k hk : ℚ) := by
      simpa [P, leadDet] using ((Int.castRingHom ℚ).map_det (leadSub M k hk)).symm
    have hPne : P.det ≠ 0 := by rw [hPdet]; exact_mod_cast hdet
    have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hPne
    have hblk : Matrix.reindex e.symm e.symm ((Int.castRingHom ℚ).mapMatrix (borderSub M k hk i j)) =
        Matrix.fromBlocks P u v w := by
      ext r c
      cases r with
      | inl r => cases c with
        | inl c => simp [e, P, leadSub, borderSub, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks]
        | inr _ => simp [e, u, borderSub, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks]
      | inr _ => cases c with
        | inl c => simp [e, v, borderSub, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks]
        | inr _ => simp [e, w, borderSub, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks]
    have hdet_blk : (Matrix.fromBlocks P u v w).det = P.det * (w - v * P⁻¹ * u).det := by
      have hfac : Matrix.fromBlocks P u v w =
          Matrix.fromBlocks P 0 v 1 * Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) ℚ) (P⁻¹ * u) 0 (w - v * P⁻¹ * u) := by
        rw [Matrix.fromBlocks_multiply]
        ext r c
        cases r with
        | inl r => cases c with
          | inl c => simp
          | inr _ => simp only [Matrix.mul_one, Matrix.zero_mul, add_zero, Matrix.fromBlocks_apply₁₂, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hPunit, Matrix.one_mul]
        | inr _ => cases c with
          | inl c => simp
          | inr _ => simp [Matrix.mul_assoc]
      rw [hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁]
      simp
    have hdet_eq : ((borderSub M k hk i j).det : ℚ) = (Matrix.fromBlocks P u v w).det := by
      rw [← hblk, Matrix.det_reindex_self]
      simpa using (Int.castRingHom ℚ).map_det (borderSub M k hk i j)
    rw [hdet_eq, hdet_blk, Matrix.det_unique (w - v * P⁻¹ * u)]
    have hinv : P⁻¹ = (P.det)⁻¹ • P.adjugate := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    have hadj : P.adjugate = (Int.castRingHom ℚ).mapMatrix (leadSub M k hk).adjugate := by
      exact ((Int.castRingHom ℚ).map_adjugate (leadSub M k hk)).symm
    rw [hinv, hadj, hPdet]
    have hPne' : (leadDet M k hk : ℚ) ≠ 0 := by exact_mod_cast hdet
    have hmat_sub : (w - v * ((leadDet M k hk : ℚ)⁻¹ • (Int.castRingHom ℚ).mapMatrix (leadSub M k hk).adjugate) * u) () () =
        (M i j : ℚ) - ∑ r : Fin k, (∑ s : Fin k, (M i (Fin.castLE (by omega) s) : ℚ) *
          ((leadDet M k hk : ℚ)⁻¹ * ((leadSub M k hk).adjugate s r : ℚ))) * (M (Fin.castLE hk r) j : ℚ) := by
      rfl
    change (leadDet M k hk : ℚ) *
        (w - v * ((leadDet M k hk : ℚ)⁻¹ • (Int.castRingHom ℚ).mapMatrix (leadSub M k hk).adjugate) * u) () () = _
    rw [hmat_sub, mul_sub]
    congr 1
    calc (leadDet M k hk : ℚ) * ∑ r : Fin k, (∑ s : Fin k, (M i (Fin.castLE (by omega) s) : ℚ) *
              ((leadDet M k hk : ℚ)⁻¹ * ((leadSub M k hk).adjugate s r : ℚ))) * (M (Fin.castLE hk r) j : ℚ)
        = ∑ r : Fin k, ∑ s : Fin k, (leadDet M k hk : ℚ) *
            ((M i (Fin.castLE (by omega) s) : ℚ) * ((leadDet M k hk : ℚ)⁻¹ * ((leadSub M k hk).adjugate s r : ℚ)) *
              (M (Fin.castLE hk r) j : ℚ)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ s : Fin k, ∑ r : Fin k, (M i (Fin.castLE (by omega) s) : ℚ) *
            (((leadSub M k hk).adjugate s r : ℚ) * (M (Fin.castLE hk r) j : ℚ)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro r _
          field_simp
      _ = _ := by
          apply Finset.sum_congr rfl; intro s _
          rw [Finset.mul_sum]
  exact_mod_cast hcast

/-- For `i < k`, `bareissMat M k` is a Cramer determinant (size `k × k`). -/
lemma bareissMat_lt_eq_det (M : Matrix (Fin m) (Fin (m + 1)) ℤ) (k : ℕ) (hk : k ≤ m)
    (i : Fin m) (hi : i.val < k) (j : Fin (m + 1)) :
    bareissMat M k hk i j =
      ((leadSub M k hk).updateCol ⟨i.val, hi⟩ (fun r => M (Fin.castLE hk r) j)).det := by
  simp only [bareissMat, hi, ↓reduceDIte]
  have h := Matrix.cramer_apply (leadSub M k hk) (fun r => M (Fin.castLE hk r) j) ⟨i.val, hi⟩
  rw [← h, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec, dotProduct]

/-- For `i < k`, the linear combination property: `∑_{c < k} M r c * T_k c j = leadDet M k * M r j`. -/
lemma bareissMat_mul_top (M : Matrix (Fin m) (Fin (m + 1)) ℤ) (k : ℕ) (hk : k ≤ m)
    (r : Fin k) (j : Fin (m + 1)) :
    ∑ c : Fin k, M (Fin.castLE hk r) (Fin.castLE (by omega) c) *
      bareissMat M k hk (Fin.castLE hk c) j = leadDet M k hk * M (Fin.castLE hk r) j := by
  have hsub : ∀ c : Fin k, bareissMat M k hk (Fin.castLE hk c) j =
      ∑ s : Fin k, (leadSub M k hk).adjugate c s * M (Fin.castLE hk s) j := by
    intro c; simp [bareissMat, c.isLt]
  simp_rw [hsub]
  have h := congrFun (congrFun (Matrix.mul_adjugate (leadSub M k hk)) r)
  calc ∑ c : Fin k, M (Fin.castLE hk r) (Fin.castLE (by omega) c) *
          (∑ s : Fin k, (leadSub M k hk).adjugate c s * M (Fin.castLE hk s) j)
      = ∑ s : Fin k, (∑ c : Fin k, leadSub M k hk r c * (leadSub M k hk).adjugate c s) *
          M (Fin.castLE hk s) j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro c _; simp [leadSub]; ring
    _ = ∑ s : Fin k, (leadDet M k hk • (1 : Matrix (Fin k) (Fin k) ℤ)) r s * M (Fin.castLE hk s) j := by
        have hm := Matrix.mul_adjugate (leadSub M k hk)
        apply Finset.sum_congr rfl; intro s _
        rw [show (∑ c : Fin k, leadSub M k hk r c * (leadSub M k hk).adjugate c s) =
          (leadSub M k hk * (leadSub M k hk).adjugate) r s from rfl, hm]; rfl
    _ = leadDet M k hk * M (Fin.castLE hk r) j := by
        simp [Matrix.one_apply]

/-- For `i ≥ k`, `bareissMat M k i j` equals `leadDet * M i j - ∑_{r < k} M i r * T_k r j`. -/
lemma bareissMat_ge_eq (M : Matrix (Fin m) (Fin (m + 1)) ℤ) (k : ℕ) (hk : k ≤ m)
    (i : Fin m) (hi : ¬ i.val < k) (j : Fin (m + 1)) (hdet : leadDet M k hk ≠ 0) :
    bareissMat M k hk i j =
      leadDet M k hk * M i j -
        ∑ r : Fin k, M i (Fin.castLE (by omega) r) * bareissMat M k hk (Fin.castLE hk r) j := by
  simp only [bareissMat, hi, ↓reduceDIte]
  rw [det_borderSub_eq M k hk i j hdet]
  congr 1; apply Finset.sum_congr rfl; intro r _
  simp [r.isLt]

/-- Entry bound: `|bareissMat M k i j| ≤ m! * B^m` when every entry of `M` satisfies `|M i j| ≤ B`. -/
lemma abs_det_le_fact_pow {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (B : ℕ)
    (hX : ∀ i j, (X i j).natAbs ≤ B) :
    X.det.natAbs ≤ s.factorial * B ^ s := by
  rw [Matrix.det_apply]
  calc (∑ σ : Equiv.Perm (Fin s), Equiv.Perm.sign σ • ∏ i : Fin s, X (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin s), (Equiv.Perm.sign σ • ∏ i : Fin s, X (σ i) i).natAbs :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), B ^ s := by
        apply Finset.sum_le_sum; intro σ _
        rw [show (Equiv.Perm.sign σ • ∏ i : Fin s, X (σ i) i).natAbs =
          (∏ i : Fin s, X (σ i) i).natAbs by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]]
        have hnap : ∀ (t : Finset (Fin s)) (f : Fin s → ℤ),
            (∏ i ∈ t, f i).natAbs = ∏ i ∈ t, (f i).natAbs := by
          intro t f; classical
          induction t using Finset.induction_on with
          | empty => simp
          | insert a t' ha ih => simp [Finset.prod_insert ha, Int.natAbs_mul, ih]
        rw [hnap]
        calc ∏ i : Fin s, (X (σ i) i).natAbs
            ≤ ∏ _i : Fin s, B := Finset.prod_le_prod' fun i _ => hX (σ i) i
          _ = B ^ s := by simp
    _ = s.factorial * B ^ s := by simp [Fintype.card_perm, Fintype.card_fin]

lemma bareissMat_bound (M : Matrix (Fin m) (Fin (m + 1)) ℤ) (k : ℕ) (hk : k ≤ m)
    (B : ℕ) (hB : 1 ≤ B) (hM : ∀ i j, (M i j).natAbs ≤ B) (i : Fin m) (j : Fin (m + 1)) :
    (bareissMat M k hk i j).natAbs ≤ m.factorial * B ^ m := by
  by_cases hi : i.val < k
  · rw [bareissMat_lt_eq_det M k hk i hi j]
    have h1 := abs_det_le_fact_pow ((leadSub M k hk).updateCol ⟨i.val, hi⟩ (fun r => M (Fin.castLE hk r) j)) B
      (fun r c => by by_cases hc : c = ⟨i.val, hi⟩ <;> simp [hc, leadSub, hM])
    exact le_trans h1 (Nat.mul_le_mul (Nat.factorial_le hk) (Nat.pow_le_pow_right hB hk))
  · simp only [bareissMat, hi, ↓reduceDIte]
    have hkm : k + 1 ≤ m := by omega
    have h1 := abs_det_le_fact_pow (borderSub M k hk i j) B (fun r c => hM _ _)
    exact le_trans h1 (Nat.mul_le_mul (Nat.factorial_le hkm) (Nat.pow_le_pow_right hB hkm))

/-- Row-pivot existence when the `m × m` left block of `M` is nonsingular. -/
lemma bareiss_pivot_exists (M : Matrix (Fin m) (Fin (m + 1)) ℤ) (k : ℕ) (hk : k < m)
    (hdetA : (Matrix.submatrix M id Fin.castSucc).det ≠ 0)
    (hprev : leadDet M k (le_of_lt hk) ≠ 0) :
    ∃ r : Fin m, k ≤ r.val ∧ bareissMat M k (le_of_lt hk) r ⟨k, by omega⟩ ≠ 0 := by
  by_contra hnone; push Not at hnone
  let A : Matrix (Fin m) (Fin m) ℚ := (Matrix.submatrix M id Fin.castSucc).map (Int.castRingHom ℚ)
  have hAdet : A.det ≠ 0 := by
    have : A.det = ((Matrix.submatrix M id Fin.castSucc).det : ℚ) := by
      exact ((Int.castRingHom ℚ).map_det (Matrix.submatrix M id Fin.castSucc)).symm
    rw [this]; exact_mod_cast hdetA
  let w : Fin m → ℚ := fun c =>
    if hc : c.val < k then (bareissMat M k (le_of_lt hk) ⟨c.val, by omega⟩ ⟨k, by omega⟩ : ℚ)
    else if c.val = k then -(leadDet M k (le_of_lt hk) : ℚ)
    else 0
  have hw_ne : w ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨k, hk⟩
    simp [w] at this
    exact hprev this
  have hAw : A.mulVec w = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A, Matrix.map_apply, Matrix.submatrix_apply,
      id_eq, Int.coe_castRingHom]
    have hsum : ∑ c : Fin m, (M i c.castSucc : ℚ) * w c =
        (∑ r : Fin k, (M i (Fin.castLE (by omega) r) : ℚ) *
          (bareissMat M k (le_of_lt hk) (Fin.castLE (le_of_lt hk) r) ⟨k, by omega⟩ : ℚ)) -
        (leadDet M k (le_of_lt hk) : ℚ) * (M i ⟨k, by omega⟩ : ℚ) := by
      have hsplit : ∑ c : Fin m, (M i c.castSucc : ℚ) * w c =
          (∑ c ∈ Finset.univ.filter (fun c : Fin m => c.val < k), (M i c.castSucc : ℚ) * w c) +
          (M i ⟨k, by omega⟩ : ℚ) * w ⟨k, hk⟩ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin m => c.val < k)]
        congr 1
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · rfl
        · intro c hc hne
          have hge : ¬ c.val < k := by simpa using hc
          have hnek : c.val ≠ k := fun h => hne (Fin.ext h)
          simp [w, hge, hnek]
        · intro hm; exact absurd (by simp : (⟨k, hk⟩ : Fin m) ∈ Finset.univ.filter (fun c : Fin m => ¬ c.val < k)) hm
      rw [hsplit]
      have hw_k : w ⟨k, hk⟩ = -(leadDet M k (le_of_lt hk) : ℚ) := by simp [w]
      rw [hw_k]
      have hf : ∑ c ∈ Finset.univ.filter (fun c : Fin m => c.val < k), (M i c.castSucc : ℚ) * w c =
          ∑ r : Fin k, (M i (Fin.castLE (by omega) r) : ℚ) *
            (bareissMat M k (le_of_lt hk) (Fin.castLE (le_of_lt hk) r) ⟨k, by omega⟩ : ℚ) := by
        refine Finset.sum_bij (fun c hc => ⟨c.val, (Finset.mem_filter.mp hc).2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun c₁ _ c₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun r _ => ⟨Fin.castLE (le_of_lt hk) r, by simp [r.isLt], rfl⟩)
          (fun c hc => by
            have hlt := (Finset.mem_filter.mp hc).2
            simp only [w, hlt, ↓reduceDIte]; rfl)
      rw [hf]; ring
    rw [hsum]
    by_cases hi : i.val < k
    · have ht := bareissMat_mul_top M k (le_of_lt hk) ⟨i.val, hi⟩ ⟨k, by omega⟩
      have htq : ∑ r : Fin k, (M i (Fin.castLE (by omega) r) : ℚ) *
          (bareissMat M k (le_of_lt hk) (Fin.castLE (le_of_lt hk) r) ⟨k, by omega⟩ : ℚ) =
          (leadDet M k (le_of_lt hk) : ℚ) * (M i ⟨k, by omega⟩ : ℚ) := by exact_mod_cast ht
      rw [htq, sub_self]
    · have hge := bareissMat_ge_eq M k (le_of_lt hk) i hi ⟨k, by omega⟩ hprev
      have hz := hnone i (by omega)
      rw [hz] at hge
      have hgeq : (leadDet M k (le_of_lt hk) : ℚ) * (M i ⟨k, by omega⟩ : ℚ) -
          ∑ r : Fin k, (M i (Fin.castLE (by omega) r) : ℚ) *
            (bareissMat M k (le_of_lt hk) (Fin.castLE (le_of_lt hk) r) ⟨k, by omega⟩ : ℚ) = 0 := by
        exact_mod_cast hge.symm
      linarith
  have h0 : w = 0 := by
    have := congrArg A⁻¹.mulVec hAw
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet)] using this
  exact hw_ne h0

/-- Exact Bareiss recurrence: swapping row `k` and `r ≥ k` keeps stage `k` unchanged,
and `pivot * T_k'[i, j] - T_k'[i, k] * T_k'[k, j] = prev * T_{k+1}[i, j]` for all `i ≠ k`. -/
lemma bareiss_swap_eq (M : Matrix (Fin m) (Fin (m + 1)) ℤ) (k : ℕ) (hk : k < m)
    (r : Fin m) (hr : k ≤ r.val) :
    let M' := M.submatrix (Equiv.swap ⟨k, hk⟩ r) id
    leadDet M' k (le_of_lt hk) = leadDet M k (le_of_lt hk) ∧
    ∀ i j, bareissMat M' k (le_of_lt hk) i j =
      bareissMat M k (le_of_lt hk) (Equiv.swap ⟨k, hk⟩ r i) j := by
  intro M'
  have hfix : ∀ s : Fin k, Equiv.swap (⟨k, hk⟩ : Fin m) r (Fin.castLE (le_of_lt hk) s) =
      Fin.castLE (le_of_lt hk) s := by
    intro s
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h; have hv := congrArg Fin.val h; have hs := s.isLt; simp only [Fin.val_castLE] at hv; omega
    · intro h; have hv := congrArg Fin.val h; have hs := s.isLt; simp only [Fin.val_castLE] at hv; omega
  have hlead : leadSub M' k (le_of_lt hk) = leadSub M k (le_of_lt hk) := by
    ext s c; simp [M', leadSub, hfix s]
  refine ⟨by simp [leadDet, hlead], fun i j => ?_⟩
  by_cases hi : i.val < k
  · have hsw : Equiv.swap (⟨k, hk⟩ : Fin m) r i = i := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      · intro h; have hv := congrArg Fin.val h; omega
    simp [bareissMat, hi, hsw, hlead, M', hfix]
  · have hsw_ge : ¬ (Equiv.swap (⟨k, hk⟩ : Fin m) r i).val < k := by
      by_cases h1 : i = ⟨k, hk⟩
      · subst h1; simp; omega
      · by_cases h2 : i = r
        · subst h2; simp
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
    simp only [bareissMat, hi, hsw_ge, ↓reduceDIte]
    congr 1; ext s c
    simp only [borderSub, M', Matrix.submatrix_apply, id_eq]
    cases s using Fin.lastCases with
    | last => simp
    | cast s' => simp [hfix s']

lemma bareiss_step_rec (M' : Matrix (Fin m) (Fin (m + 1)) ℤ) (k : ℕ) (hk : k < m)
    (hprev : leadDet M' k (le_of_lt hk) ≠ 0)
    (hpiv : bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ ⟨k, by omega⟩ ≠ 0) :
    let prev := leadDet M' k (le_of_lt hk)
    let pivot := bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ ⟨k, by omega⟩
    leadDet M' (k + 1) (by omega) = pivot ∧
    (∀ j, bareissMat M' (k + 1) (by omega) ⟨k, hk⟩ j = bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j) ∧
    (∀ i j, i ≠ ⟨k, hk⟩ →
      pivot * bareissMat M' k (le_of_lt hk) i j -
        bareissMat M' k (le_of_lt hk) i ⟨k, by omega⟩ *
          bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j =
      prev * bareissMat M' (k + 1) (by omega) i j) := by
  intro prev pivot
  have hdet_succ : leadDet M' (k + 1) (by omega) = pivot := by
    simp only [pivot, bareissMat, lt_irrefl, ↓reduceDIte, leadDet]
    congr 1; ext s c
    simp only [leadSub, borderSub]
    cases s using Fin.lastCases <;> cases c using Fin.lastCases <;> simp [Fin.castLE]
  have hT_k_eq : ∀ j, bareissMat M' (k + 1) (by omega) ⟨k, hk⟩ j =
      bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j := by
    intro j
    have h1 := bareissMat_lt_eq_det M' (k + 1) (by omega) ⟨k, hk⟩ (by simp) j
    rw [h1]
    simp only [bareissMat, lt_irrefl, ↓reduceDIte]
    congr 1; ext s c
    simp only [leadSub, borderSub, Matrix.updateCol_apply]
    cases c using Fin.lastCases with
    | last =>
      rw [show (⟨(⟨k, hk⟩ : Fin m).val, by simp⟩ : Fin (k + 1)) = Fin.last k from rfl]
      cases s using Fin.lastCases <;> simp [Fin.castLE]
    | cast c' =>
      have hne : c'.castSucc ≠ (⟨k, by simp⟩ : Fin (k + 1)) := fun h => by
        have := congrArg Fin.val h; exact absurd this (by have := c'.isLt; simp; omega)
      simp [hne]; cases s using Fin.lastCases <;> simp [Fin.castLE]
  -- Define the candidate vector z for rows 0..k
  have hz_prop : ∀ j (s : Fin (k + 1)),
      let z : Fin (k + 1) → ℤ := fun c =>
        if hc : c.val < k then
          pivot * bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) ⟨c.val, hc⟩) j -
            bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) ⟨c.val, hc⟩) ⟨k, by omega⟩ *
              bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j
        else prev * bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j
      ∑ c : Fin (k + 1), leadSub M' (k + 1) (by omega) s c * z c =
        prev * pivot * M' (Fin.castLE (by omega) s) j := by
    intro j s z
    rw [Fin.sum_univ_castSucc]
    have hlast : z (Fin.last k) = prev * bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j := by
      simp [z]
    have hcast_z : ∀ c : Fin k, z c.castSucc =
        pivot * bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) c) j -
          bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) c) ⟨k, by omega⟩ *
            bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j := by
      intro c; simp [z, c.isLt, Fin.castLE]
    simp_rw [hlast, hcast_z, mul_sub, Finset.sum_sub_distrib,
      show ∀ c : Fin k, leadSub M' (k + 1) (by omega) s c.castSucc *
        (pivot * bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) c) j) =
        pivot * (M' (Fin.castLE (by omega) s) (Fin.castLE (by omega) c) *
          bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) c) j) by
            intro c; simp [leadSub, Fin.castLE]; ring,
      show ∀ c : Fin k, leadSub M' (k + 1) (by omega) s c.castSucc *
        (bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) c) ⟨k, by omega⟩ *
          bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j) =
        bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j *
          (M' (Fin.castLE (by omega) s) (Fin.castLE (by omega) c) *
            bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) c) ⟨k, by omega⟩) by
            intro c; simp [leadSub, Fin.castLE]; ring,
      ← Finset.mul_sum]
    cases s using Fin.lastCases with
    | cast s' =>
      have h1 := bareissMat_mul_top M' k (le_of_lt hk) s' j
      have h2 := bareissMat_mul_top M' k (le_of_lt hk) s' ⟨k, by omega⟩
      simp only [Fin.castLE_castSucc] at *
      rw [h1, h2]
      simp [leadSub, Fin.castLE, prev]; ring
    | last =>
      have h1 := bareissMat_ge_eq M' k (le_of_lt hk) ⟨k, hk⟩ (by simp) j hprev
      have h2 := bareissMat_ge_eq M' k (le_of_lt hk) ⟨k, hk⟩ (by simp) ⟨k, by omega⟩ hprev
      have hs1 : ∑ c : Fin k, M' ⟨k, hk⟩ (Fin.castLE (by omega) c) *
          bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) c) j =
          prev * M' ⟨k, hk⟩ j - bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j := by linarith
      have hs2 : ∑ c : Fin k, M' ⟨k, hk⟩ (Fin.castLE (by omega) c) *
          bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) c) ⟨k, by omega⟩ =
          prev * M' ⟨k, hk⟩ ⟨k, by omega⟩ - pivot := by linarith
      change pivot * (∑ c : Fin k, M' ⟨k, hk⟩ (Fin.castLE (by omega) c) *
            bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) c) j) -
          bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j *
            (∑ c : Fin k, M' ⟨k, hk⟩ (Fin.castLE (by omega) c) *
              bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) c) ⟨k, by omega⟩) +
          M' ⟨k, hk⟩ ⟨k, by omega⟩ * (prev * bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j) =
          prev * pivot * M' ⟨k, hk⟩ j
      rw [hs1, hs2]; ring
  have hz_eq : ∀ j (i : Fin k),
      pivot * bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) i) j -
        bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) i) ⟨k, by omega⟩ *
          bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j =
      prev * bareissMat M' (k + 1) (by omega) (Fin.castLE (le_of_lt hk) i) j := by
    intro j i
    let z : Fin (k + 1) → ℤ := fun c =>
      if hc : c.val < k then
        pivot * bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) ⟨c.val, hc⟩) j -
          bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) ⟨c.val, hc⟩) ⟨k, by omega⟩ *
            bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j
      else prev * bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j
    have hmul : (leadSub M' (k + 1) (by omega)).mulVec z =
        fun s => prev * pivot * M' (Fin.castLE (by omega) s) j := by
      ext s; exact hz_prop j s
    have hadj := congrFun (congrArg (leadSub M' (k + 1) (by omega)).adjugate.mulVec hmul) i.castSucc
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul] at hadj
    change (leadDet M' (k + 1) (by omega) • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)).mulVec z i.castSucc = _ at hadj
    rw [hdet_succ] at hadj
    have hlhs : (pivot • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ)).mulVec z i.castSucc = pivot * z i.castSucc := by
      simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    rw [hlhs] at hadj
    have hrhs : prev * bareissMat M' (k + 1) (by omega) (Fin.castLE (le_of_lt hk) i) j =
        ∑ s : Fin (k + 1), (leadSub M' (k + 1) (by omega)).adjugate i.castSucc s *
          (prev * M' (Fin.castLE (by omega) s) j) := by
      simp only [bareissMat, show (Fin.castLE (le_of_lt hk) i).val < k + 1 by simp, ↓reduceDIte]
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
      change prev * ((leadSub M' (k + 1) (by omega)).adjugate i.castSucc s * M' (Fin.castLE (by omega) s) j) = _
      ring
    have heq' : pivot * z i.castSucc =
        pivot * (prev * bareissMat M' (k + 1) (by omega) (Fin.castLE (le_of_lt hk) i) j) := by
      rw [hrhs, Finset.mul_sum, hadj]
      change ∑ x : Fin (k + 1), (leadSub M' (k + 1) (by omega)).adjugate i.castSucc x *
          (prev * pivot * M' (Fin.castLE (by omega) x) j) = _
      apply Finset.sum_congr rfl; intro s _; ring
    have hzc : z i.castSucc = pivot * bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) i) j -
        bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) i) ⟨k, by omega⟩ *
          bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j := by
      simp only [z, Fin.val_castSucc, i.isLt, ↓reduceDIte]
    rw [← hzc]
    exact mul_left_cancel₀ hpiv heq'
  refine ⟨hdet_succ, hT_k_eq, fun i j hne => ?_⟩
  by_cases hi : i.val < k
  · exact hz_eq j ⟨i.val, hi⟩
  · have hgt : k < i.val := by
      have : i.val ≠ k := fun h => hne (Fin.ext h); omega
    have h1 := bareissMat_ge_eq M' k (le_of_lt hk) i hi j hprev
    have h2 := bareissMat_ge_eq M' k (le_of_lt hk) i hi ⟨k, by omega⟩ hprev
    have h3 := bareissMat_ge_eq M' (k + 1) (by omega) i (by omega) j (by rw [hdet_succ]; exact hpiv)
    rw [hdet_succ, Fin.sum_univ_castSucc] at h3
    have h3_last : bareissMat M' (k + 1) (by omega) (Fin.castLE (by omega) (Fin.last k)) j =
        bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j := hT_k_eq j
    have hmul_sum : prev * ∑ r : Fin k, M' i (Fin.castLE (by omega) r.castSucc) *
        bareissMat M' (k + 1) (by omega) (Fin.castLE (by omega) r.castSucc) j =
        pivot * (∑ r : Fin k, M' i (Fin.castLE (by omega) r) *
          bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) r) j) -
        bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j *
          (∑ r : Fin k, M' i (Fin.castLE (by omega) r) *
            bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) r) ⟨k, by omega⟩) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro r _
      have := hz_eq j r
      change prev * (M' i (Fin.castLE (by omega) r) * bareissMat M' (k + 1) (by omega) (Fin.castLE (le_of_lt hk) r) j) = _
      linear_combination -M' i (Fin.castLE (by omega) r) * this
    have hcl_m : Fin.castLE (by omega : k + 1 ≤ m) (Fin.last k) = (⟨k, hk⟩ : Fin m) := rfl
    have hcl_m1 : Fin.castLE (by omega : k + 1 ≤ m + 1) (Fin.last k) = (⟨k, by omega⟩ : Fin (m + 1)) := rfl
    rw [h1, h2, h3, h3_last, hcl_m1]
    change pivot * (prev * M' i j - ∑ r : Fin k, M' i (Fin.castLE (by omega) r) * bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) r) j) -
      (prev * M' i ⟨k, by omega⟩ - ∑ r : Fin k, M' i (Fin.castLE (by omega) r) * bareissMat M' k (le_of_lt hk) (Fin.castLE (le_of_lt hk) r) ⟨k, by omega⟩) *
        bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j =
      prev * (pivot * M' i j - (∑ r : Fin k, M' i (Fin.castLE (by omega) r.castSucc) * bareissMat M' (k + 1) (by omega) (Fin.castLE (by omega) r.castSucc) j +
        M' i ⟨k, by omega⟩ * bareissMat M' k (le_of_lt hk) ⟨k, hk⟩ j))
    linear_combination hmul_sum

/-- Final stage `k = m`: `(bareissMat M m i m) / (bareissMat M m i i) = cramer A b i / det A`. -/
lemma bareiss_final_sol (M : Matrix (Fin m) (Fin (m + 1)) ℤ)
    (A : Matrix (Fin m) (Fin m) ℚ) (b : Fin m → ℚ)
    (σ : Equiv.Perm (Fin m))
    (hA : ∀ i j, (M i j.castSucc : ℚ) = A (σ i) j)
    (hb : ∀ i, (M i (Fin.last m) : ℚ) = b (σ i))
    (hdet : A.det ≠ 0) :
    ∀ i : Fin m,
      bareissMat M m le_rfl i i.castSucc = leadDet M m le_rfl ∧
      leadDet M m le_rfl ≠ 0 ∧
      (bareissMat M m le_rfl i (Fin.last m) : ℚ) / (bareissMat M m le_rfl i i.castSucc : ℚ) =
        A.cramer b i / A.det := by
  have hP_eq : (leadSub M m le_rfl).map (Int.castRingHom ℚ) = A.submatrix σ id := by
    ext i j; exact hA i j
  have hdet_eq : (leadDet M m le_rfl : ℚ) = (Equiv.Perm.sign σ : ℚ) * A.det := by
    have : (leadDet M m le_rfl : ℚ) = ((leadSub M m le_rfl).map (Int.castRingHom ℚ)).det :=
      (Int.castRingHom ℚ).map_det (leadSub M m le_rfl)
    rw [this, hP_eq, Matrix.det_permute]
  have hdet_ne : leadDet M m le_rfl ≠ 0 := by
    intro h0; rw [h0, Int.cast_zero] at hdet_eq
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h] at hdet_eq <;> exact hdet (by linarith)
  intro i
  have hdiag : bareissMat M m le_rfl i i.castSucc = leadDet M m le_rfl := by
    rw [bareissMat_lt_eq_det M m le_rfl i i.isLt i.castSucc]
    have : (leadSub M m le_rfl).updateCol ⟨i.val, i.isLt⟩ (fun r => M (Fin.castLE le_rfl r) i.castSucc) = leadSub M m le_rfl := by
      ext r c; by_cases hc : c = i <;> simp [hc, leadSub]; rfl
    rw [this]; rfl
  refine ⟨hdiag, hdet_ne, ?_⟩
  rw [hdiag]
  have htop := fun r => bareissMat_mul_top M m le_rfl r (Fin.last m)
  have hlin : A.mulVec (fun c => (bareissMat M m le_rfl c (Fin.last m) : ℚ)) =
      fun r => (leadDet M m le_rfl : ℚ) * b r := by
    ext r
    have hr := htop (σ.symm r)
    have hrq : ∑ c : Fin m, (M (σ.symm r) c.castSucc : ℚ) * (bareissMat M m le_rfl c (Fin.last m) : ℚ) =
        (leadDet M m le_rfl : ℚ) * (M (σ.symm r) (Fin.last m) : ℚ) := by exact_mod_cast hr
    simpa [Matrix.mulVec, dotProduct, hA, hb] using hrq
  have hmul_cram : A.mulVec (A.cramer b) = fun r => A.det * b r := by
    ext r; change (A.mulVec (A.cramer b)) r = A.det * b r
    rw [Matrix.mulVec_cramer]; rfl
  have huniq : (fun c => (bareissMat M m le_rfl c (Fin.last m) : ℚ) / (leadDet M m le_rfl : ℚ)) =
      (fun c => A.cramer b c / A.det) := by
    have h1 : A.mulVec (fun c => (bareissMat M m le_rfl c (Fin.last m) : ℚ) / (leadDet M m le_rfl : ℚ)) = b := by
      ext r
      have hr : ∑ x : Fin m, A r x * (bareissMat M m le_rfl x (Fin.last m) : ℚ) = (leadDet M m le_rfl : ℚ) * b r :=
        congrFun hlin r
      have hld : (leadDet M m le_rfl : ℚ) ≠ 0 := by exact_mod_cast hdet_ne
      change ∑ x : Fin m, A r x * ((bareissMat M m le_rfl x (Fin.last m) : ℚ) / (leadDet M m le_rfl : ℚ)) = b r
      simp_rw [← mul_div_assoc, ← Finset.sum_div, hr]
      exact mul_div_cancel_left₀ _ hld
    have h2 : A.mulVec (fun c => A.cramer b c / A.det) = b := by
      ext r
      have hr : ∑ x : Fin m, A r x * A.cramer b x = A.det * b r := congrFun hmul_cram r
      change ∑ x : Fin m, A r x * (A.cramer b x / A.det) = b r
      simp_rw [← mul_div_assoc, ← Finset.sum_div, hr]
      exact mul_div_cancel_left₀ _ hdet
    have := congrArg A⁻¹.mulVec (h1.trans h2.symm)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)] using this
  exact congrFun huniq i

end BareissMath


section TM2Prims

-- === sec1_tm2.lean ===

open Computability Turing Turing.TM2 Turing.TM2.Stmt StateTransition


/-! ### Part 1.1: Self-delimiting binary encodings -/

def encSelf (x : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false]

def encPair (a b : List Bool) : List Bool :=
  encSelf a ++ b

def encList (xs : List (List Bool)) : List Bool :=
  xs.flatMap encSelf

@[simp] lemma encSelf_nil : encSelf [] = [false, false] := rfl
@[simp] lemma encSelf_cons (b : Bool) (bs : List Bool) :
    encSelf (b :: bs) = true :: b :: encSelf bs := rfl
@[simp] lemma encSelf_length (x : List Bool) :
    (encSelf x).length = 2 * x.length + 2 := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp [encSelf_cons, ih]; omega

@[simp] lemma encPair_length (a b : List Bool) :
    (encPair a b).length = 2 * a.length + 2 + b.length := by
  simp [encPair, encSelf_length]

@[simp] lemma encList_nil : encList [] = [] := rfl
@[simp] lemma encList_cons (x : List Bool) (xs : List (List Bool)) :
    encList (x :: xs) = encPair x (encList xs) := rfl

lemma encList_append (xs ys : List (List Bool)) :
    encList (xs ++ ys) = encList xs ++ encList ys := by
  simp [encList, List.flatMap_append]

lemma encList_length_le_mul (xs : List (List Bool)) (B : ℕ)
    (h : ∀ x ∈ xs, x.length ≤ B) :
    (encList xs).length ≤ xs.length * (2 * B + 2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    simp only [encList_cons, encPair_length, List.length_cons, Nat.succ_mul]
    linarith

lemma encodeNat_eq_encSelf (k : ℕ) :
    OMA.S_g_p_matrix_lcp_poly.encodeNat k = encSelf (Nat.bits k) := rfl

lemma encodeInt_eq_cons_encSelf (z : ℤ) :
    encodeInt z = decide (z < 0) :: encSelf z.natAbs.bits := rfl

/-! ### Part 1.2: General `FinTM2` bounds and helper lemmas -/

def maxPushes {K : Type} {Γ : K → Type} {Λ σ : Type} : Stmt Γ Λ σ → ℕ
  | push _ _ q => maxPushes q + 1
  | peek _ _ q => maxPushes q
  | pop _ _ q => maxPushes q
  | load _ q => maxPushes q
  | branch _ q₁ q₂ => max (maxPushes q₁) (maxPushes q₂)
  | goto _ => 0
  | halt => 0

lemma stepAux_len_le {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (q : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((stepAux q v S).stk k).length ≤ (S k).length + maxPushes q := by
  induction q generalizing v S with
  | push k' f q ih =>
    have h := ih v (Function.update S k' (f v :: S k'))
    simp only [stepAux, maxPushes] at h ⊢
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' f q ih => exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    simp only [stepAux, maxPushes] at h ⊢
    by_cases hk : k = k'
    · subst hk
      simp only [Function.update_self] at h
      have ht : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
      omega
    · simp only [Function.update_of_ne hk] at h; omega
  | load f q ih => exact ih (f v) S
  | branch p q₁ q₂ ih₁ ih₂ =>
    simp only [stepAux, maxPushes]
    cases p v
    · exact le_trans (ih₂ v S) (by omega)
    · exact le_trans (ih₁ v S) (by omega)
  | goto _ => simp [stepAux, maxPushes]
  | halt => simp [stepAux, maxPushes]

def tmMaxPush (tm : FinTM2) : ℕ :=
  letI := tm.ΛFin
  Finset.univ.sup (fun l : tm.Λ => maxPushes (tm.m l))

lemma step_len_le (tm : FinTM2) (c c' : tm.Cfg) (h : tm.step c = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + tmMaxPush tm := by
  letI := tm.kDecidableEq
  cases c with
  | mk l v S =>
    cases l with
    | none => simp [FinTM2.step, TM2.step] at h
    | some l₀ =>
      simp only [FinTM2.step, TM2.step] at h
      have heq : stepAux (tm.m l₀) v S = c' := Option.some.inj h
      subst heq
      have h1 := stepAux_len_le (tm.m l₀) v S k
      have h2 : maxPushes (tm.m l₀) ≤ tmMaxPush tm := by
        unfold tmMaxPush
        letI := tm.ΛFin
        exact Finset.le_sup (f := fun l : tm.Λ => maxPushes (tm.m l)) (Finset.mem_univ l₀)
      exact le_trans h1 (Nat.add_le_add_left h2 _)

lemma iter_bind_none {α : Type} (f : α → Option α) (t : ℕ) :
    (flip bind f)^[t] none = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply]; exact ih

lemma evals_len_le (tm : FinTM2) (s : ℕ) (c c' : tm.Cfg)
    (h : (flip bind tm.step)^[s] (some c) = some c') (k : tm.K) :
    (c'.stk k).length ≤ (c.stk k).length + s * tmMaxPush tm := by
  induction s generalizing c with
  | zero => simp at h; subst h; simp
  | succ s ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[s] (tm.step c) = some c' at h
    cases hs : tm.step c with
    | none => rw [hs, iter_bind_none] at h; cases h
    | some c₁ =>
      rw [hs] at h
      have h1 := step_len_le tm c c₁ hs k
      have h2 := ih c₁ h
      calc (c'.stk k).length ≤ (c₁.stk k).length + s * tmMaxPush tm := h2
        _ ≤ (c.stk k).length + tmMaxPush tm + s * tmMaxPush tm := by omega
        _ = (c.stk k).length + (s + 1) * tmMaxPush tm := by ring

def evals_trans {α : Type} {f : α → Option α} {a b c : α} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime f a (some b) m₁) (h₂ : EvalsToInTime f b (some c) m₂) :
    EvalsToInTime f a (some c) (m₁ + m₂) := by
  refine ⟨⟨h₁.steps + h₂.steps, ?_⟩, Nat.add_le_add h₁.steps_le_m h₂.steps_le_m⟩
  rw [Nat.add_comm, Function.iterate_add_apply, h₁.evals_in_steps]
  exact h₂.evals_in_steps

def evals_step {α : Type} {f : α → Option α} {a b : α}
    (h : f a = some b) : EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by rw [Function.iterate_one]; exact h⟩, le_rfl⟩

def evals_refl {α : Type} {f : α → Option α} (a : α) :
    EvalsToInTime f a (some a) 0 :=
  ⟨⟨0, rfl⟩, le_rfl⟩

def evals_mono {α : Type} {f : α → Option α} {a b : α} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a (some b) m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime f a (some b) m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

/-- `Prop` wrapper around `EvalsToInTime` so we can use `have`/`induction` cleanly. -/
def ReachesT {α : Type} (f : α → Option α) (a b : α) (m : ℕ) : Prop :=
  Nonempty (EvalsToInTime f a (some b) m)

lemma reaches_trans {α : Type} {f : α → Option α} {a b c : α} {m₁ m₂ : ℕ}
    (h₁ : ReachesT f a b m₁) (h₂ : ReachesT f b c m₂) : ReachesT f a c (m₁ + m₂) :=
  ⟨evals_trans h₁.some h₂.some⟩

lemma reaches_step {α : Type} {f : α → Option α} {a b : α} (h : f a = some b) :
    ReachesT f a b 1 := ⟨evals_step h⟩

lemma reaches_mono {α : Type} {f : α → Option α} {a b : α} {m₁ m₂ : ℕ}
    (h : ReachesT f a b m₁) (hle : m₁ ≤ m₂) : ReachesT f a b m₂ :=
  ⟨evals_mono h.some hle⟩

lemma reaches_of_evals {α : Type} {f : α → Option α} {a b : α} {m : ℕ}
    (h : EvalsToInTime f a (some b) m) : ReachesT f a b m := ⟨h⟩

lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [Polynomial.eval_add]; exact Nat.add_le_add ihp ihq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

lemma hlen_mpr {K : Type} {Γ : K → Type} {x y : K} (h : x = y) (l : List (Γ y)) :
    (Eq.mpr (by subst h; rfl : List (Γ x) = List (Γ y)) l).length = l.length := by
  subst h; rfl

lemma out_len_le {f : List Bool → List Bool}
    (h : TM2ComputableInPolyTime id id f) (a : List Bool) :
    (f a).length ≤ a.length + tmMaxPush h.tm * h.time.eval a.length := by
  letI := h.tm.kDecidableEq
  have ho := h.outputsFun a
  simp only [TM2OutputsInTime, Option.map_some] at ho
  have hrun := evals_len_le h.tm ho.steps
    (initList h.tm (List.map h.inputAlphabet.invFun a))
    (haltList h.tm (List.map h.outputAlphabet.invFun (f a))) ho.evals_in_steps h.tm.k₁
  have hinit_le :
      ((initList h.tm (List.map h.inputAlphabet.invFun a)).stk h.tm.k₁).length ≤ a.length := by
    simp only [initList]
    split_ifs with hk
    · exact le_of_eq ((hlen_mpr hk (List.map h.inputAlphabet.invFun a)).trans (List.length_map _))
    · simp
  have hhalt_len :
      ((haltList h.tm (List.map h.outputAlphabet.invFun (f a))).stk h.tm.k₁).length = (f a).length := by
    simp [haltList]
  rw [hhalt_len] at hrun
  calc (f a).length
      ≤ ((initList h.tm _).stk h.tm.k₁).length + ho.steps * tmMaxPush h.tm := hrun
    _ ≤ a.length + h.time.eval a.length * tmMaxPush h.tm :=
        Nat.add_le_add hinit_le (Nat.mul_le_mul_right _ ho.steps_le_m)
    _ = a.length + tmMaxPush h.tm * h.time.eval a.length := by ring

lemma poly_out_bound {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    ∃ p : Polynomial ℕ, ∀ a, (f a).length ≤ p.eval a.length := by
  obtain ⟨h, _⟩ := hf
  refine ⟨Polynomial.X + Polynomial.C (tmMaxPush h.tm) * h.time, fun a => ?_⟩
  simpa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using
    out_len_le h a

lemma upd_upd {K : Type} [DecidableEq K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (v₁ v₂ : List (Γ k)) :
    Function.update (Function.update S k v₁) k v₂ = Function.update S k v₂ := by
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · simp [Function.update, h]

lemma upd_emp_nil {K : Type} [DecidableEq K] {Γ : K → Type} (k : K) :
    Function.update (fun k' : K => ([] : List (Γ k'))) k [] = (fun k' : K => ([] : List (Γ k'))) := by
  funext k'
  by_cases h : k' = k
  · subst h; simp
  · simp [Function.update, h]

lemma emp_upd_apply_self {K : Type} [DecidableEq K] {Γ : K → Type}
    (S : ∀ k, List (Γ k)) (k : K) (v : List (Γ k)) :
    Function.update S k v k = v := Function.update_self k v S

/-! ### Part 1.3: Composition (`poly_comp`), pairing (`poly_pair`), branching (`poly_ifHead`) -/

section Comb

abbrev binK (tm₁ tm₂ : FinTM2) : Type := tm₁.K ⊕ tm₂.K ⊕ Fin 2
abbrev binσ (tm₁ tm₂ : FinTM2) := (tm₁.σ × tm₂.σ) × (Option Bool × Bool)

abbrev binΓ (tm₁ tm₂ : FinTM2) : binK tm₁ tm₂ → Type
  | Sum.inl k => tm₁.Γ k
  | Sum.inr (Sum.inl k) => tm₂.Γ k
  | Sum.inr (Sum.inr _) => Bool

def binDec (tm₁ tm₂ : FinTM2) : DecidableEq (binK tm₁ tm₂) :=
  letI := tm₁.kDecidableEq; letI := tm₂.kDecidableEq
  inferInstanceAs (DecidableEq (tm₁.K ⊕ tm₂.K ⊕ Fin 2))

def binStk (tm₁ tm₂ : FinTM2) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 : List Bool) :
    ∀ k : binK tm₁ tm₂, List (binΓ tm₁ tm₂ k)
  | Sum.inl k => S₁ k
  | Sum.inr (Sum.inl k) => S₂ k
  | Sum.inr (Sum.inr 0) => s0
  | Sum.inr (Sum.inr 1) => s1

lemma bin_upd_inl (tm₁ tm₂ : FinTM2) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 : List Bool) (k : tm₁.K) (v : List (tm₁.Γ k)) :
    @Function.update (binK tm₁ tm₂) (fun x => List (binΓ tm₁ tm₂ x)) (binDec tm₁ tm₂)
      (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inl k) v =
    binStk tm₁ tm₂ (@Function.update tm₁.K (fun x => List (tm₁.Γ x)) tm₁.kDecidableEq S₁ k v) S₂ s0 s1 := by
  funext x
  cases x with
  | inl k' =>
    dsimp only [Function.update, binStk]
    by_cases hk : k' = k
    · subst hk; simp only [dif_pos]
    · simp only [dif_neg hk, dif_neg (show (Sum.inl k' : binK tm₁ tm₂) ≠ Sum.inl k from fun e => hk (Sum.inl.inj e))]
  | inr x' => cases x' with
    | inl _ => dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e)
    | inr i => fin_cases i <;> (dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e))

lemma bin_upd_inr_inl (tm₁ tm₂ : FinTM2) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 : List Bool) (k : tm₂.K) (v : List (tm₂.Γ k)) :
    @Function.update (binK tm₁ tm₂) (fun x => List (binΓ tm₁ tm₂ x)) (binDec tm₁ tm₂)
      (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inr (Sum.inl k)) v =
    binStk tm₁ tm₂ S₁ (@Function.update tm₂.K (fun x => List (tm₂.Γ x)) tm₂.kDecidableEq S₂ k v) s0 s1 := by
  funext x
  cases x with
  | inl _ => dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e)
  | inr x' => cases x' with
    | inl k' =>
      dsimp only [Function.update, binStk]
      by_cases hk : k' = k
      · subst hk; simp only [dif_pos]
      · simp only [dif_neg hk, dif_neg (show (Sum.inr (Sum.inl k') : binK tm₁ tm₂) ≠ Sum.inr (Sum.inl k) from
          fun e => hk (Sum.inl.inj (Sum.inr.inj e)))]
    | inr i => fin_cases i <;> (dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e))

lemma bin_upd_0 (tm₁ tm₂ : FinTM2) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 v : List Bool) :
    @Function.update (binK tm₁ tm₂) (fun x => List (binΓ tm₁ tm₂ x)) (binDec tm₁ tm₂)
      (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inr (Sum.inr 0)) v =
    binStk tm₁ tm₂ S₁ S₂ v s1 := by
  funext x
  cases x with
  | inl _ => dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e)
  | inr x' => cases x' with
    | inl _ => dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e)
    | inr i => fin_cases i <;> simp [Function.update, binStk]

lemma bin_upd_1 (tm₁ tm₂ : FinTM2) (S₁ : ∀ k, List (tm₁.Γ k))
    (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 v : List Bool) :
    @Function.update (binK tm₁ tm₂) (fun x => List (binΓ tm₁ tm₂ x)) (binDec tm₁ tm₂)
      (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inr (Sum.inr 1)) v =
    binStk tm₁ tm₂ S₁ S₂ s0 v := by
  funext x
  cases x with
  | inl _ => dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e)
  | inr x' => cases x' with
    | inl _ => dsimp only [Function.update, binStk]; exact dif_neg (fun e => nomatch e)
    | inr i => fin_cases i <;> simp [Function.update, binStk]

def liftBin₁ (tm₁ tm₂ : FinTM2) {ΛE : Type} (onHalt : ΛE) :
    Stmt tm₁.Γ tm₁.Λ tm₁.σ → Stmt (binΓ tm₁ tm₂) (tm₁.Λ ⊕ tm₂.Λ ⊕ ΛE) (binσ tm₁ tm₂)
  | push k f q => push (Sum.inl k) (fun v => f v.1.1) (liftBin₁ tm₁ tm₂ onHalt q)
  | peek k f q => peek (Sum.inl k) (fun v o => ((f v.1.1 o, v.1.2), v.2)) (liftBin₁ tm₁ tm₂ onHalt q)
  | pop k f q => pop (Sum.inl k) (fun v o => ((f v.1.1 o, v.1.2), v.2)) (liftBin₁ tm₁ tm₂ onHalt q)
  | load f q => load (fun v => ((f v.1.1, v.1.2), v.2)) (liftBin₁ tm₁ tm₂ onHalt q)
  | branch p q₁ q₂ => branch (fun v => p v.1.1) (liftBin₁ tm₁ tm₂ onHalt q₁) (liftBin₁ tm₁ tm₂ onHalt q₂)
  | goto l => goto (fun v => Sum.inl (l v.1.1))
  | halt => goto (fun _ => Sum.inr (Sum.inr onHalt))

def liftBin₂ (tm₁ tm₂ : FinTM2) {ΛE : Type} (onHalt : Option ΛE) :
    Stmt tm₂.Γ tm₂.Λ tm₂.σ → Stmt (binΓ tm₁ tm₂) (tm₁.Λ ⊕ tm₂.Λ ⊕ ΛE) (binσ tm₁ tm₂)
  | push k f q => push (Sum.inr (Sum.inl k)) (fun v => f v.1.2) (liftBin₂ tm₁ tm₂ onHalt q)
  | peek k f q => peek (Sum.inr (Sum.inl k)) (fun v o => ((v.1.1, f v.1.2 o), v.2)) (liftBin₂ tm₁ tm₂ onHalt q)
  | pop k f q => pop (Sum.inr (Sum.inl k)) (fun v o => ((v.1.1, f v.1.2 o), v.2)) (liftBin₂ tm₁ tm₂ onHalt q)
  | load f q => load (fun v => ((v.1.1, f v.1.2), v.2)) (liftBin₂ tm₁ tm₂ onHalt q)
  | branch p q₁ q₂ => branch (fun v => p v.1.2) (liftBin₂ tm₁ tm₂ onHalt q₁) (liftBin₂ tm₁ tm₂ onHalt q₂)
  | goto l => goto (fun v => Sum.inr (Sum.inl (l v.1.2)))
  | halt => match onHalt with | some e => goto (fun _ => Sum.inr (Sum.inr e)) | none => halt

lemma liftBin₁_aux (tm₁ tm₂ : FinTM2) {ΛE : Type} (onHalt : ΛE)
    (q : Stmt tm₁.Γ tm₁.Λ tm₁.σ) (v₁ : tm₁.σ) (v₂ : tm₂.σ) (ex : Option Bool × Bool)
    (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 : List Bool) :
    @stepAux (binK tm₁ tm₂) (binΓ tm₁ tm₂) (tm₁.Λ ⊕ tm₂.Λ ⊕ ΛE) (binσ tm₁ tm₂)
      (binDec tm₁ tm₂) (liftBin₁ tm₁ tm₂ onHalt q) ((v₁, v₂), ex)
      (binStk tm₁ tm₂ S₁ S₂ s0 s1) =
      let c := @stepAux tm₁.K tm₁.Γ tm₁.Λ tm₁.σ tm₁.kDecidableEq q v₁ S₁
      ⟨match c.l with | some l₁ => some (Sum.inl l₁) | none => some (Sum.inr (Sum.inr onHalt)),
       ((c.var, v₂), ex), binStk tm₁ tm₂ c.stk S₂ s0 s1⟩ := by
  letI d1 : DecidableEq tm₁.K := tm₁.kDecidableEq
  letI dc : DecidableEq (binK tm₁ tm₂) := binDec tm₁ tm₂
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
    have hupd := bin_upd_inl tm₁ tm₂ S₁ S₂ s0 s1 k (f v₁ :: S₁ k)
    change @stepAux _ _ _ _ dc (liftBin₁ tm₁ tm₂ onHalt q) ((v₁, v₂), ex)
        (@Function.update _ _ dc (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inl k) (f v₁ :: S₁ k)) = _
    rw [Subsingleton.elim dc (binDec tm₁ tm₂), hupd]
    exact ih v₁ (@Function.update _ _ d1 S₁ k (f v₁ :: S₁ k))
  | peek k f q ih => exact ih (f v₁ (S₁ k).head?) S₁
  | pop k f q ih =>
    have hupd := bin_upd_inl tm₁ tm₂ S₁ S₂ s0 s1 k (S₁ k).tail
    change @stepAux _ _ _ _ dc (liftBin₁ tm₁ tm₂ onHalt q) ((f v₁ (S₁ k).head?, v₂), ex)
        (@Function.update _ _ dc (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inl k) (S₁ k).tail) = _
    rw [Subsingleton.elim dc (binDec tm₁ tm₂), hupd]
    exact ih (f v₁ (S₁ k).head?) (@Function.update _ _ d1 S₁ k (S₁ k).tail)
  | load f q ih => exact ih (f v₁) S₁
  | branch p q₁ q₂ ih₁ ih₂ =>
    show cond (p v₁) _ _ = _
    cases hp : p v₁
    · simpa [stepAux, hp] using ih₂ v₁ S₁
    · simpa [stepAux, hp] using ih₁ v₁ S₁
  | goto _ => rfl
  | halt => rfl

lemma liftBin₂_aux (tm₁ tm₂ : FinTM2) {ΛE : Type} (onHalt : Option ΛE)
    (q : Stmt tm₂.Γ tm₂.Λ tm₂.σ) (v₁ : tm₁.σ) (v₂ : tm₂.σ) (ex : Option Bool × Bool)
    (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k)) (s0 s1 : List Bool) :
    @stepAux (binK tm₁ tm₂) (binΓ tm₁ tm₂) (tm₁.Λ ⊕ tm₂.Λ ⊕ ΛE) (binσ tm₁ tm₂)
      (binDec tm₁ tm₂) (liftBin₂ tm₁ tm₂ onHalt q) ((v₁, v₂), ex)
      (binStk tm₁ tm₂ S₁ S₂ s0 s1) =
      let c := @stepAux tm₂.K tm₂.Γ tm₂.Λ tm₂.σ tm₂.kDecidableEq q v₂ S₂
      ⟨match c.l with | some l₂ => some (Sum.inr (Sum.inl l₂)) | none => onHalt.map (Sum.inr ∘ Sum.inr),
       ((v₁, c.var), ex), binStk tm₁ tm₂ S₁ c.stk s0 s1⟩ := by
  letI d2 : DecidableEq tm₂.K := tm₂.kDecidableEq
  letI dc : DecidableEq (binK tm₁ tm₂) := binDec tm₁ tm₂
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
    have hupd := bin_upd_inr_inl tm₁ tm₂ S₁ S₂ s0 s1 k (f v₂ :: S₂ k)
    change @stepAux _ _ _ _ dc (liftBin₂ tm₁ tm₂ onHalt q) ((v₁, v₂), ex)
        (@Function.update _ _ dc (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inr (Sum.inl k)) (f v₂ :: S₂ k)) = _
    rw [Subsingleton.elim dc (binDec tm₁ tm₂), hupd]
    exact ih v₂ (@Function.update _ _ d2 S₂ k (f v₂ :: S₂ k))
  | peek k f q ih => exact ih (f v₂ (S₂ k).head?) S₂
  | pop k f q ih =>
    have hupd := bin_upd_inr_inl tm₁ tm₂ S₁ S₂ s0 s1 k (S₂ k).tail
    change @stepAux _ _ _ _ dc (liftBin₂ tm₁ tm₂ onHalt q) ((v₁, f v₂ (S₂ k).head?), ex)
        (@Function.update _ _ dc (binStk tm₁ tm₂ S₁ S₂ s0 s1) (Sum.inr (Sum.inl k)) (S₂ k).tail) = _
    rw [Subsingleton.elim dc (binDec tm₁ tm₂), hupd]
    exact ih (f v₂ (S₂ k).head?) (@Function.update _ _ d2 S₂ k (S₂ k).tail)
  | load f q ih => exact ih (f v₂) S₂
  | branch p q₁ q₂ ih₁ ih₂ =>
    show cond (p v₂) _ _ = _
    cases hp : p v₂
    · simpa [stepAux, hp] using ih₂ v₂ S₂
    · simpa [stepAux, hp] using ih₁ v₂ S₂
  | goto _ => rfl
  | halt => cases onHalt <;> rfl

/-- Composition of two `PolyTimeFun`s. -/
def compTM {f₁ f₂ : List Bool → List Bool}
    (h₁ : TM2ComputableInPolyTime id id f₁) (h₂ : TM2ComputableInPolyTime id id f₂) : FinTM2 where
  K := binK h₁.tm h₂.tm
  kDecidableEq := binDec h₁.tm h₂.tm
  kFin := by letI := h₁.tm.kFin; letI := h₂.tm.kFin; unfold binK; infer_instance
  k₀ := Sum.inl h₁.tm.k₀
  k₁ := Sum.inr (Sum.inl h₂.tm.k₁)
  Γ := binΓ h₁.tm h₂.tm
  Λ := h₁.tm.Λ ⊕ h₂.tm.Λ ⊕ Fin 2
  main := Sum.inl h₁.tm.main
  ΛFin := by letI := h₁.tm.ΛFin; letI := h₂.tm.ΛFin; infer_instance
  σ := binσ h₁.tm h₂.tm
  initialState := ((h₁.tm.initialState, h₂.tm.initialState), (none, false))
  σFin := by letI := h₁.tm.σFin; letI := h₂.tm.σFin; unfold binσ; infer_instance
  Γk₀Fin := h₁.tm.Γk₀Fin
  m
    | Sum.inl l₁ => liftBin₁ h₁.tm h₂.tm (0 : Fin 2) (h₁.tm.m l₁)
    | Sum.inr (Sum.inl l₂) => liftBin₂ h₁.tm h₂.tm none (h₂.tm.m l₂)
    | Sum.inr (Sum.inr 0) =>
      pop (Sum.inl h₁.tm.k₁) (fun v o => (v.1, (o.map h₁.outputAlphabet, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 0)) (fun v => v.2.1.getD false)
            (goto (fun _ => Sum.inr (Sum.inr 0))))
          (goto (fun _ => Sum.inr (Sum.inr 1))))
    | Sum.inr (Sum.inr 1) =>
      pop (Sum.inr (Sum.inr 0)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inl h₂.tm.k₀)) (fun v => h₂.inputAlphabet.invFun (v.2.1.getD false))
            (goto (fun _ => Sum.inr (Sum.inr 1))))
          (load (fun _ => ((h₁.tm.initialState, h₂.tm.initialState), (none, false)))
            (goto (fun _ => Sum.inr (Sum.inl h₂.tm.main)))))

lemma poly_comp {f₁ f₂ : List Bool → List Bool} (hf₁ : PolyTimeFun f₁) (hf₂ : PolyTimeFun f₂) :
    PolyTimeFun (f₂ ∘ f₁) := by
  obtain ⟨h₁, fin₁⟩ := hf₁
  obtain ⟨h₂, fin₂⟩ := hf₂
  let M := compTM h₁ h₂
  let pMid : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush h₁.tm) * h₁.time
  refine ⟨⟨⟨M, h₁.inputAlphabet, h₂.outputAlphabet⟩,
    h₁.time + (pMid + 1) + (pMid + 1) + h₂.time.comp pMid, ?_⟩, ?_⟩
  · intro a
    refine Classical.choice ?_
    letI := h₁.tm.kDecidableEq
    letI := h₂.tm.kDecidableEq
    letI := M.kDecidableEq
    have ho₁ := h₁.outputsFun a
    have ho₂ := h₂.outputsFun (f₁ a)
    simp only [TM2OutputsInTime, Option.map_some] at ho₁ ho₂ ⊢
    let emp₁ : ∀ k, List (h₁.tm.Γ k) := fun _ => []
    let emp₂ : ∀ k, List (h₂.tm.Γ k) := fun _ => []
    have hmid_len : (f₁ a).length ≤ pMid.eval a.length := by
      simpa [pMid, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
        using out_len_le h₁ a
    let emb₁ : h₁.tm.Cfg → M.Cfg := fun c =>
      ⟨match c.l with | some l₁ => some (Sum.inl l₁) | none => some (Sum.inr (Sum.inr 0)),
       ((c.var, h₂.tm.initialState), (none, false)), binStk h₁.tm h₂.tm c.stk emp₂ [] []⟩
    have hsim₁ : ∀ s c,
        (flip bind h₁.tm.step)^[s] (some c) =
          some (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))) →
        (flip bind M.step)^[s] (some (emb₁ c)) =
          some (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) := by
      intro s; induction s with
      | zero => intro c hc; simp at hc ⊢; subst hc; rfl
      | succ s ih =>
        intro c hc
        rw [Function.iterate_succ_apply] at hc ⊢
        change (flip bind h₁.tm.step)^[s] (h₁.tm.step c) = _ at hc
        change (flip bind M.step)^[s] (M.step (emb₁ c)) = _
        cases c with | mk l v S =>
          cases l with
          | none =>
            change (flip bind h₁.tm.step)^[s] none = _ at hc
            rw [iter_bind_none] at hc; cases hc
          | some l₁ =>
            have hs : M.step (emb₁ ⟨some l₁, v, S⟩) =
                some (emb₁ (@stepAux h₁.tm.K h₁.tm.Γ h₁.tm.Λ h₁.tm.σ h₁.tm.kDecidableEq (h₁.tm.m l₁) v S)) := by
              change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (liftBin₁ h₁.tm h₂.tm (0 : Fin 2) (h₁.tm.m l₁))
                ((v, h₂.tm.initialState), (none, false)) (binStk h₁.tm h₂.tm S emp₂ [] [])) = _
              rw [liftBin₁_aux h₁.tm h₂.tm (0 : Fin 2) (h₁.tm.m l₁) v h₂.tm.initialState (none, false) S emp₂ [] []]
              dsimp only [emb₁]
              cases (stepAux (h₁.tm.m l₁) v S) with | mk l' v' S' => cases l' <;> rfl
            rw [hs]; exact ih _ hc
    have hinit_eq : initList M (List.map h₁.inputAlphabet.invFun a) =
        emb₁ (initList h₁.tm (List.map h₁.inputAlphabet.invFun a)) := by
      simp only [initList, emb₁]; congr 1; funext x
      cases x with
      | inl k =>
        dsimp only [binStk, M, compTM]
        by_cases hk : k = h₁.tm.k₀
        · subst hk; simp only [↓reduceDIte]
        · simp only [hk, show (Sum.inl k : binK h₁.tm h₂.tm) ≠ Sum.inl h₁.tm.k₀ from fun e => hk (Sum.inl.inj e), ↓reduceDIte]
      | inr x' => cases x' with
        | inl _ => dsimp only [binStk, M, compTM]; exact dif_neg (fun e => nomatch e)
        | inr i => fin_cases i <;> (dsimp only [binStk, M, compTM]; exact dif_neg (fun e => nomatch e))
    have hp1 : ReachesT M.step (initList M (List.map h₁.inputAlphabet.invFun a))
        (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))))
        (h₁.time.eval a.length) :=
      ⟨⟨⟨ho₁.steps, by rw [hinit_eq]; exact hsim₁ ho₁.steps _ ho₁.evals_in_steps⟩, ho₁.steps_le_m⟩⟩
    have hdrain₀ : ∀ (s : List (h₁.tm.Γ h₁.tm.k₁)) (tmp : List Bool) (v₁ : h₁.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 0)), ((v₁, h₂.tm.initialState), (o, false)),
            binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ s) emp₂ tmp []⟩
          ⟨some (Sum.inr (Sum.inr 1)), ((v₁, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ ((s.map h₁.outputAlphabet).reverse ++ tmp) []⟩
          (s.length + 1) := by
      intro s; induction s with
      | nil =>
        intro tmp v₁ o
        refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
        have hhd : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ []) emp₂ tmp [] (Sum.inl h₁.tm.k₁) = [] := by
          simp [binStk, emp₁]
        simp only [M, compTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
          Option.isSome_none, cond_false, bin_upd_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
        have hu := upd_emp_nil (Γ := h₁.tm.Γ) h₁.tm.k₁
        dsimp only [emp₁] at hu ⊢
        rw [hu]
        rfl
      | cons x xs ih =>
        intro tmp v₁ o
        have hs : M.step
            ⟨some (Sum.inr (Sum.inr 0)), ((v₁, h₂.tm.initialState), (o, false)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ tmp []⟩ =
            some ⟨some (Sum.inr (Sum.inr 0)), ((v₁, h₂.tm.initialState), (some (h₁.outputAlphabet x), false)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ xs) emp₂ (h₁.outputAlphabet x :: tmp) []⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
          have hhd : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ tmp [] (Sum.inl h₁.tm.k₁) = x :: xs :=
            by simp [binStk]
          simp only [M, compTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.map_some,
            Option.isSome_some, cond_true, Option.getD_some, bin_upd_inl, bin_upd_0, upd_upd]
          rfl
        have htot := reaches_trans (reaches_step hs) (ih (h₁.outputAlphabet x :: tmp) v₁ (some (h₁.outputAlphabet x)))
        rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    have hdrain₁ : ∀ (tmp : List Bool) (s₂ : List (h₂.tm.Γ h₂.tm.k₀)) (v₁ : h₁.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((v₁, h₂.tm.initialState), (o, false)),
            binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ s₂) tmp []⟩
          ⟨some (Sum.inr (Sum.inl h₂.tm.main)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ (tmp.reverse.map h₂.inputAlphabet.invFun ++ s₂)) [] []⟩
          (tmp.length + 1) := by
      intro tmp; induction tmp with
      | nil =>
        intro s₂ v₁ o
        refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
        have hhd : binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ s₂) [] [] (Sum.inr (Sum.inr 0)) = [] := rfl
        simp only [M, compTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_0, List.reverse_nil, List.map_nil, List.nil_append]
        rfl
      | cons b bs ih =>
        intro s₂ v₁ o
        have hs : M.step
            ⟨some (Sum.inr (Sum.inr 1)), ((v₁, h₂.tm.initialState), (o, false)),
              binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ s₂) (b :: bs) []⟩ =
            some ⟨some (Sum.inr (Sum.inr 1)), ((v₁, h₂.tm.initialState), (some b, false)),
              binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ (h₂.inputAlphabet.invFun b :: s₂)) bs []⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
          have hhd : binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ s₂) (b :: bs) [] (Sum.inr (Sum.inr 0)) = b :: bs := rfl
          have hhd2 : binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ s₂) bs [] (Sum.inr (Sum.inl h₂.tm.k₀)) = s₂ := by
            simp [binStk]
          simp only [M, compTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_0, hhd2, bin_upd_inr_inl, upd_upd]
          rfl
        have htot := reaches_trans (reaches_step hs) (ih (h₂.inputAlphabet.invFun b :: s₂) v₁ (some b))
        rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    let emb₂ : h₂.tm.Cfg → M.Cfg := fun c =>
      ⟨match c.l with | some l₂ => some (Sum.inr (Sum.inl l₂)) | none => none,
       ((h₁.tm.initialState, c.var), (none, false)), binStk h₁.tm h₂.tm emp₁ c.stk [] []⟩
    have hsim₂ : ∀ s c,
        (flip bind h₂.tm.step)^[s] (some c) =
          some (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ (f₁ a)))) →
        (flip bind M.step)^[s] (some (emb₂ c)) =
          some (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ (f₁ a))))) := by
      intro s; induction s with
      | zero => intro c hc; simp at hc ⊢; subst hc; rfl
      | succ s ih =>
        intro c hc
        rw [Function.iterate_succ_apply] at hc ⊢
        change (flip bind h₂.tm.step)^[s] (h₂.tm.step c) = _ at hc
        change (flip bind M.step)^[s] (M.step (emb₂ c)) = _
        cases c with | mk l v S =>
          cases l with
          | none =>
            change (flip bind h₂.tm.step)^[s] none = _ at hc
            rw [iter_bind_none] at hc; cases hc
          | some l₂ =>
            have hs : M.step (emb₂ ⟨some l₂, v, S⟩) =
                some (emb₂ (@stepAux h₂.tm.K h₂.tm.Γ h₂.tm.Λ h₂.tm.σ h₂.tm.kDecidableEq (h₂.tm.m l₂) v S)) := by
              change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (liftBin₂ h₁.tm h₂.tm none (h₂.tm.m l₂))
                ((h₁.tm.initialState, v), (none, false)) (binStk h₁.tm h₂.tm emp₁ S [] [])) = _
              rw [liftBin₂_aux h₁.tm h₂.tm none (h₂.tm.m l₂) h₁.tm.initialState v (none, false) emp₁ S [] []]
              dsimp only [emb₂]
              cases (stepAux (h₂.tm.m l₂) v S) with | mk l' v' S' => cases l' <;> rfl
            rw [hs]; exact ih _ hc
    have hp0 := hdrain₀ (List.map h₁.outputAlphabet.invFun (f₁ a)) [] h₁.tm.initialState none
    have hmap1 : (List.map h₁.outputAlphabet.invFun (f₁ a)).map h₁.outputAlphabet = f₁ a := by simp [List.map_map]
    rw [hmap1, List.append_nil] at hp0
    have hp0' := reaches_mono hp0 (by simp only [List.length_map]; exact Nat.add_le_add_right hmid_len 1)
    have hp_d1 := hdrain₁ (f₁ a).reverse [] h₁.tm.initialState none
    have hu2 := upd_emp_nil (Γ := h₂.tm.Γ) h₂.tm.k₀
    change ReachesT M.step _
      ⟨some (Sum.inr (Sum.inl h₂.tm.main)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
        binStk h₁.tm h₂.tm emp₁ (Function.update (fun k' => []) h₂.tm.k₀ _) [] []⟩ _ at hp_d1
    rw [List.reverse_reverse, List.append_nil] at hp_d1
    have hp_d1' := reaches_mono hp_d1 (by simp only [List.length_reverse]; exact Nat.add_le_add_right hmid_len 1)
    have hS2i_eq : Function.update emp₂ h₂.tm.k₀ (List.map h₂.inputAlphabet.invFun (f₁ a)) =
        (initList h₂.tm (List.map h₂.inputAlphabet.invFun (f₁ a))).stk := by
      funext k
      by_cases hk : k = h₂.tm.k₀
      · subst hk; simp [Function.update, initList, emp₂]
      · simp [Function.update, initList, emp₂, hk]
    have hS1f_eq : (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))).stk =
        Function.update emp₁ h₁.tm.k₁ (List.map h₁.outputAlphabet.invFun (f₁ a)) := by
      funext k
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [Function.update, haltList, emp₁]
      · simp [Function.update, haltList, emp₁, hk]
    have hp2 : ReachesT M.step
        (emb₂ (initList h₂.tm (List.map h₂.inputAlphabet.invFun (f₁ a))))
        (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ (f₁ a)))))
        (h₂.time.eval (pMid.eval a.length)) :=
      ⟨⟨⟨ho₂.steps, hsim₂ ho₂.steps _ ho₂.evals_in_steps⟩,
        le_trans ho₂.steps_le_m (poly_eval_mono h₂.time hmid_len)⟩⟩
    have hhalt_eq : emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ (f₁ a)))) =
        haltList M (List.map h₂.outputAlphabet.invFun (f₂ (f₁ a))) := by
      simp only [emb₂, haltList]; congr 1; funext x
      cases x with
      | inl _ => simp [binStk, emp₁, M, compTM]
      | inr x' => cases x' with
        | inl k =>
          dsimp only [binStk, M, compTM]
          by_cases hk : k = h₂.tm.k₁
          · subst hk; simp only [↓reduceDIte]
          · simp only [hk, show (Sum.inr (Sum.inl k) : binK h₁.tm h₂.tm) ≠ Sum.inr (Sum.inl h₂.tm.k₁) from
              fun e => hk (Sum.inl.inj (Sum.inr.inj e)), ↓reduceDIte]
        | inr i => fin_cases i <;> simp [binStk, M, compTM]
    have hp0'' : ReachesT M.step (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))))
        ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm emp₁ emp₂ (f₁ a).reverse []⟩ (pMid.eval a.length + 1) := by
      show ReachesT M.step ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
        binStk h₁.tm h₂.tm (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))).stk emp₂ [] []⟩ _ _
      rw [hS1f_eq]; exact hp0'
    have hp_d1'' : ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm emp₁ emp₂ (f₁ a).reverse []⟩
        (emb₂ (initList h₂.tm (List.map h₂.inputAlphabet.invFun (f₁ a)))) (pMid.eval a.length + 1) := by
      dsimp only [emb₂]; rw [← hS2i_eq]; rw [hu2] at hp_d1'; exact hp_d1'
    have hchain := reaches_trans (reaches_trans (reaches_trans hp1 hp0'') hp_d1'') hp2
    rw [hhalt_eq] at hchain
    refine reaches_mono hchain ?_
    simp [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_one]
  · intro k; cases k with
    | inl k => exact fin₁ k
    | inr x => cases x with
      | inl k => exact fin₂ k
      | inr _ => exact inferInstanceAs (Finite Bool)

/-- Pairing machine: outputs `encPair (f₁ x) (f₂ x)`. -/
def pairTM {f₁ f₂ : List Bool → List Bool}
    (h₁ : TM2ComputableInPolyTime id id f₁) (h₂ : TM2ComputableInPolyTime id id f₂) : FinTM2 where
  K := binK h₁.tm h₂.tm
  kDecidableEq := binDec h₁.tm h₂.tm
  kFin := by letI := h₁.tm.kFin; letI := h₂.tm.kFin; unfold binK; infer_instance
  k₀ := Sum.inr (Sum.inr 0)
  k₁ := Sum.inr (Sum.inr 0)
  Γ := binΓ h₁.tm h₂.tm
  Λ := h₁.tm.Λ ⊕ h₂.tm.Λ ⊕ Fin 7
  main := Sum.inr (Sum.inr 0)
  ΛFin := by letI := h₁.tm.ΛFin; letI := h₂.tm.ΛFin; infer_instance
  σ := binσ h₁.tm h₂.tm
  initialState := ((h₁.tm.initialState, h₂.tm.initialState), (none, false))
  σFin := by letI := h₁.tm.σFin; letI := h₂.tm.σFin; unfold binσ; infer_instance
  Γk₀Fin := inferInstance
  m
    | Sum.inl l₁ => liftBin₁ h₁.tm h₂.tm (2 : Fin 7) (h₁.tm.m l₁)
    | Sum.inr (Sum.inl l₂) => liftBin₂ h₁.tm h₂.tm (some (3 : Fin 7)) (h₂.tm.m l₂)
    | Sum.inr (Sum.inr 0) => -- reverse inp (0) -> tmp (1)
      pop (Sum.inr (Sum.inr 0)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 1)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 0))))
          (goto (fun _ => Sum.inr (Sum.inr 1))))
    | Sum.inr (Sum.inr 1) => -- distribute tmp (1) -> h1.k0 and h2.k0
      pop (Sum.inr (Sum.inr 1)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inl h₁.tm.k₀) (fun v => h₁.inputAlphabet.invFun (v.2.1.getD false))
            (push (Sum.inr (Sum.inl h₂.tm.k₀)) (fun v => h₂.inputAlphabet.invFun (v.2.1.getD false))
              (goto (fun _ => Sum.inr (Sum.inr 1)))))
          (load (fun _ => ((h₁.tm.initialState, h₂.tm.initialState), (none, false)))
            (goto (fun _ => Sum.inl h₁.tm.main))))
    | Sum.inr (Sum.inr 2) => -- after h1 halts, start h2
      load (fun _ => ((h₁.tm.initialState, h₂.tm.initialState), (none, false)))
        (goto (fun _ => Sum.inr (Sum.inl h₂.tm.main)))
    | Sum.inr (Sum.inr 3) => -- drain h2.k1 -> tmp (1)
      pop (Sum.inr (Sum.inl h₂.tm.k₁)) (fun v o => (v.1, (o.map h₂.outputAlphabet, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 1)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 3))))
          (goto (fun _ => Sum.inr (Sum.inr 4))))
    | Sum.inr (Sum.inr 4) => -- rev tmp (1) -> out (0); on empty push [false, false] and go to 5
      pop (Sum.inr (Sum.inr 1)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 0)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 4))))
          (push (Sum.inr (Sum.inr 0)) (fun _ => false)
            (push (Sum.inr (Sum.inr 0)) (fun _ => false)
              (goto (fun _ => Sum.inr (Sum.inr 5))))))
    | Sum.inr (Sum.inr 5) => -- drain h1.k1 -> tmp (1)
      pop (Sum.inl h₁.tm.k₁) (fun v o => (v.1, (o.map h₁.outputAlphabet, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 1)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 5))))
          (goto (fun _ => Sum.inr (Sum.inr 6))))
    | Sum.inr (Sum.inr 6) => -- encSelf tmp (1) -> out (0) (pushes b, then true)
      pop (Sum.inr (Sum.inr 1)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 0)) (fun v => v.2.1.getD false)
            (push (Sum.inr (Sum.inr 0)) (fun _ => true)
              (goto (fun _ => Sum.inr (Sum.inr 6)))))
          halt)

lemma poly_pair {f₁ f₂ : List Bool → List Bool} (hf₁ : PolyTimeFun f₁) (hf₂ : PolyTimeFun f₂) :
    PolyTimeFun (fun x => encPair (f₁ x) (f₂ x)) := by
  obtain ⟨h₁, fin₁⟩ := hf₁
  obtain ⟨h₂, fin₂⟩ := hf₂
  let M := pairTM h₁ h₂
  let p1 : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush h₁.tm) * h₁.time
  let p2 : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush h₂.tm) * h₂.time
  let pTot : Polynomial ℕ := (Polynomial.X + 1) + (Polynomial.X + 1) + h₁.time + 1 + h₂.time +
    (p2 + 1) + (p2 + 1) + (p1 + 1) + (p1 + 1)
  refine ⟨⟨⟨M, Equiv.refl Bool, Equiv.refl Bool⟩, pTot, ?_⟩, ?_⟩
  · intro a
    refine Classical.choice ?_
    letI := h₁.tm.kDecidableEq
    letI := h₂.tm.kDecidableEq
    letI := M.kDecidableEq
    have ho₁ := h₁.outputsFun a
    have ho₂ := h₂.outputsFun a
    simp only [TM2OutputsInTime, Option.map_some] at ho₁ ho₂ ⊢
    let emp₁ : ∀ k, List (h₁.tm.Γ k) := fun _ => []
    let emp₂ : ∀ k, List (h₂.tm.Γ k) := fun _ => []
    have hl1 : (f₁ a).length ≤ p1.eval a.length := by
      simpa [p1, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using out_len_le h₁ a
    have hl2 : (f₂ a).length ≤ p2.eval a.length := by
      simpa [p2, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using out_len_le h₂ a
    -- Phase 0: rev 0 -> 1
    have hp0 : ∀ (s0 s1 : List Bool) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (o, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ s0 s1⟩
          ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ [] (s0.reverse ++ s1)⟩
          (s0.length + 1) := by
      intro s0; induction s0 with
      | nil =>
        intro s1 o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
        simp only [M, pairTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_0, List.reverse_nil, List.nil_append]; rfl
      | cons b bs ih =>
        intro s1 o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (o, false)),
              binStk h₁.tm h₂.tm emp₁ emp₂ (b :: bs) s1⟩ =
            some ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (some b, false)),
              binStk h₁.tm h₂.tm emp₁ emp₂ bs (b :: s1)⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
          simp only [M, pairTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_0, bin_upd_1]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (b :: s1) (some b))
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    -- Phase 1: dist 1 -> h1.k0 and h2.k0
    have hp1 : ∀ (s1 : List Bool) (t₁ : List (h₁.tm.Γ h₁.tm.k₀)) (t₂ : List (h₂.tm.Γ h₂.tm.k₀)) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (o, false)),
            binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ t₁) (Function.update emp₂ h₂.tm.k₀ t₂) [] s1⟩
          ⟨some (Sum.inl h₁.tm.main), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ (s1.reverse.map h₁.inputAlphabet.invFun ++ t₁))
              (Function.update emp₂ h₂.tm.k₀ (s1.reverse.map h₂.inputAlphabet.invFun ++ t₂)) [] []⟩
          (s1.length + 1) := by
      intro s1; induction s1 with
      | nil =>
        intro t₁ t₂ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
        simp only [M, pairTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_1, List.reverse_nil, List.map_nil, List.nil_append]; rfl
      | cons b bs ih =>
        intro t₁ t₂ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (o, false)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ t₁) (Function.update emp₂ h₂.tm.k₀ t₂) [] (b :: bs)⟩ =
            some ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (some b, false)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ (h₁.inputAlphabet.invFun b :: t₁))
                (Function.update emp₂ h₂.tm.k₀ (h₂.inputAlphabet.invFun b :: t₂)) [] bs⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
          have hk1 : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ t₁) (Function.update emp₂ h₂.tm.k₀ t₂) [] bs (Sum.inl h₁.tm.k₀) = t₁ := by simp [binStk]
          simp only [M, pairTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_1, bin_upd_inl, upd_upd, bin_upd_inr_inl,
            Function.update_self]
          rfl
        have htot := reaches_trans (reaches_step hs) (ih (h₁.inputAlphabet.invFun b :: t₁) (h₂.inputAlphabet.invFun b :: t₂) (some b))
        have hstep_le : 1 + (bs.length + 1) ≤ (b :: bs).length + 1 := by simp [List.length_cons]; omega
        rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append,
          List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
        exact reaches_mono htot hstep_le
    -- Phase run1
    let S₂i := (initList h₂.tm (List.map h₂.inputAlphabet.invFun a)).stk
    let S₁f := (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))).stk
    let emb₁ : h₁.tm.Cfg → M.Cfg := fun c =>
      ⟨match c.l with | some l₁ => some (Sum.inl l₁) | none => some (Sum.inr (Sum.inr 2)),
       ((c.var, h₂.tm.initialState), (none, false)), binStk h₁.tm h₂.tm c.stk S₂i [] []⟩
    have hsim₁ : ∀ s c,
        (flip bind h₁.tm.step)^[s] (some c) = some (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))) →
        (flip bind M.step)^[s] (some (emb₁ c)) = some (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) := by
      intro s; induction s with
      | zero => intro c hc; simp at hc ⊢; subst hc; rfl
      | succ s ih =>
        intro c hc
        rw [Function.iterate_succ_apply] at hc ⊢
        change (flip bind h₁.tm.step)^[s] (h₁.tm.step c) = _ at hc
        change (flip bind M.step)^[s] (M.step (emb₁ c)) = _
        cases c with | mk l v S =>
          cases l with
          | none => change (flip bind h₁.tm.step)^[s] none = _ at hc; rw [iter_bind_none] at hc; cases hc
          | some l₁ =>
            have hs : M.step (emb₁ ⟨some l₁, v, S⟩) =
                some (emb₁ (@stepAux h₁.tm.K h₁.tm.Γ h₁.tm.Λ h₁.tm.σ h₁.tm.kDecidableEq (h₁.tm.m l₁) v S)) := by
              change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (liftBin₁ h₁.tm h₂.tm (2 : Fin 7) (h₁.tm.m l₁))
                ((v, h₂.tm.initialState), (none, false)) (binStk h₁.tm h₂.tm S S₂i [] [])) = _
              rw [liftBin₁_aux h₁.tm h₂.tm (2 : Fin 7) (h₁.tm.m l₁) v h₂.tm.initialState (none, false) S S₂i [] []]
              dsimp only [emb₁]
              cases (stepAux (h₁.tm.m l₁) v S) with | mk l' v' S' => cases l' <;> rfl
            rw [hs]; exact ih _ hc
    have hrun1 : ReachesT M.step (emb₁ (initList h₁.tm (List.map h₁.inputAlphabet.invFun a)))
        (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) (h₁.time.eval a.length) :=
      ⟨⟨⟨ho₁.steps, hsim₁ ho₁.steps _ ho₁.evals_in_steps⟩, ho₁.steps_le_m⟩⟩
    -- Phase 2: transition h1 -> h2
    have hstep2 : M.step (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) =
        some ⟨some (Sum.inr (Sum.inl h₂.tm.main)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm S₁f S₂i [] []⟩ := rfl
    -- Phase run2
    let emb₂ : h₂.tm.Cfg → M.Cfg := fun c =>
      ⟨match c.l with | some l₂ => some (Sum.inr (Sum.inl l₂)) | none => some (Sum.inr (Sum.inr 3)),
       ((h₁.tm.initialState, c.var), (none, false)), binStk h₁.tm h₂.tm S₁f c.stk [] []⟩
    have hsim₂ : ∀ s c,
        (flip bind h₂.tm.step)^[s] (some c) = some (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a))) →
        (flip bind M.step)^[s] (some (emb₂ c)) = some (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a)))) := by
      intro s; induction s with
      | zero => intro c hc; simp at hc ⊢; subst hc; rfl
      | succ s ih =>
        intro c hc
        rw [Function.iterate_succ_apply] at hc ⊢
        change (flip bind h₂.tm.step)^[s] (h₂.tm.step c) = _ at hc
        change (flip bind M.step)^[s] (M.step (emb₂ c)) = _
        cases c with | mk l v S =>
          cases l with
          | none => change (flip bind h₂.tm.step)^[s] none = _ at hc; rw [iter_bind_none] at hc; cases hc
          | some l₂ =>
            have hs : M.step (emb₂ ⟨some l₂, v, S⟩) =
                some (emb₂ (@stepAux h₂.tm.K h₂.tm.Γ h₂.tm.Λ h₂.tm.σ h₂.tm.kDecidableEq (h₂.tm.m l₂) v S)) := by
              change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (liftBin₂ h₁.tm h₂.tm (some (3 : Fin 7)) (h₂.tm.m l₂))
                ((h₁.tm.initialState, v), (none, false)) (binStk h₁.tm h₂.tm S₁f S [] [])) = _
              rw [liftBin₂_aux h₁.tm h₂.tm (some (3 : Fin 7)) (h₂.tm.m l₂) h₁.tm.initialState v (none, false) S₁f S [] []]
              dsimp only [emb₂]
              cases (stepAux (h₂.tm.m l₂) v S) with | mk l' v' S' => cases l' <;> rfl
            rw [hs]; exact ih _ hc
    have hrun2 : ReachesT M.step (emb₂ (initList h₂.tm (List.map h₂.inputAlphabet.invFun a)))
        (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a)))) (h₂.time.eval a.length) :=
      ⟨⟨⟨ho₂.steps, hsim₂ ho₂.steps _ ho₂.evals_in_steps⟩, ho₂.steps_le_m⟩⟩
    -- Phase 3: drain h2.k1 -> tmp (1)
    have hp3 : ∀ (s : List (h₂.tm.Γ h₂.tm.k₁)) (tmp : List Bool) (v₂ : h₂.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, v₂), (o, false)),
            binStk h₁.tm h₂.tm S₁f (Function.update emp₂ h₂.tm.k₁ s) [] tmp⟩
          ⟨some (Sum.inr (Sum.inr 4)), ((h₁.tm.initialState, v₂), (none, false)),
            binStk h₁.tm h₂.tm S₁f emp₂ [] ((s.map h₂.outputAlphabet).reverse ++ tmp)⟩
          (s.length + 1) := by
      intro s; induction s with
      | nil =>
        intro tmp v₂ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 3))) _ _) = _
        have hhd : binStk h₁.tm h₂.tm S₁f (Function.update emp₂ h₂.tm.k₁ []) [] tmp (Sum.inr (Sum.inl h₂.tm.k₁)) = [] := by simp [binStk, emp₂]
        simp only [M, pairTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
          Option.isSome_none, cond_false, bin_upd_inr_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
        dsimp only [emp₂]; rw [upd_emp_nil (Γ := h₂.tm.Γ) h₂.tm.k₁]; rfl
      | cons x xs ih =>
        intro tmp v₂ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, v₂), (o, false)),
              binStk h₁.tm h₂.tm S₁f (Function.update emp₂ h₂.tm.k₁ (x :: xs)) [] tmp⟩ =
            some ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, v₂), (some (h₂.outputAlphabet x), false)),
              binStk h₁.tm h₂.tm S₁f (Function.update emp₂ h₂.tm.k₁ xs) [] (h₂.outputAlphabet x :: tmp)⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 3))) _ _) = _
          have hhd : binStk h₁.tm h₂.tm S₁f (Function.update emp₂ h₂.tm.k₁ (x :: xs)) [] tmp (Sum.inr (Sum.inl h₂.tm.k₁)) = x :: xs := by simp [binStk]
          simp only [M, pairTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.map_some,
            Option.isSome_some, cond_true, Option.getD_some, bin_upd_inr_inl, bin_upd_1, upd_upd]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (h₂.outputAlphabet x :: tmp) v₂ (some (h₂.outputAlphabet x)))
        rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    -- Phase 4: rev tmp (1) -> out (0), push [false, false]
    have hp4 : ∀ (tmp s0 : List Bool) (v₂ : h₂.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 4)), ((h₁.tm.initialState, v₂), (o, false)),
            binStk h₁.tm h₂.tm S₁f emp₂ s0 tmp⟩
          ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (none, false)),
            binStk h₁.tm h₂.tm S₁f emp₂ ([false, false] ++ tmp.reverse ++ s0) []⟩
          (tmp.length + 1) := by
      intro tmp; induction tmp with
      | nil =>
        intro s0 v₂ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 4))) _ _) = _
        simp only [M, pairTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_1, bin_upd_0, List.reverse_nil, List.append_nil, List.cons_append, List.nil_append]; rfl
      | cons b bs ih =>
        intro s0 v₂ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 4)), ((h₁.tm.initialState, v₂), (o, false)),
              binStk h₁.tm h₂.tm S₁f emp₂ s0 (b :: bs)⟩ =
            some ⟨some (Sum.inr (Sum.inr 4)), ((h₁.tm.initialState, v₂), (some b, false)),
              binStk h₁.tm h₂.tm S₁f emp₂ (b :: s0) bs⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 4))) _ _) = _
          simp only [M, pairTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_1, bin_upd_0]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (b :: s0) v₂ (some b))
        rw [List.reverse_cons, List.append_assoc, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    -- Phase 5: drain h1.k1 -> tmp (1)
    have hp5 : ∀ (s : List (h₁.tm.Γ h₁.tm.k₁)) (tmp s0 : List Bool) (v₂ : h₂.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (o, false)),
            binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ s) emp₂ s0 tmp⟩
          ⟨some (Sum.inr (Sum.inr 6)), ((h₁.tm.initialState, v₂), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ s0 ((s.map h₁.outputAlphabet).reverse ++ tmp)⟩
          (s.length + 1) := by
      intro s; induction s with
      | nil =>
        intro tmp s0 v₂ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 5))) _ _) = _
        have hhd : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ []) emp₂ s0 tmp (Sum.inl h₁.tm.k₁) = [] := by simp [binStk, emp₁]
        simp only [M, pairTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
          Option.isSome_none, cond_false, bin_upd_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
        dsimp only [emp₁]; rw [upd_emp_nil (Γ := h₁.tm.Γ) h₁.tm.k₁]; rfl
      | cons x xs ih =>
        intro tmp s0 v₂ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (o, false)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ s0 tmp⟩ =
            some ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (some (h₁.outputAlphabet x), false)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ xs) emp₂ s0 (h₁.outputAlphabet x :: tmp)⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 5))) _ _) = _
          have hhd : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ s0 tmp (Sum.inl h₁.tm.k₁) = x :: xs := by simp [binStk]
          simp only [M, pairTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.map_some,
            Option.isSome_some, cond_true, Option.getD_some, bin_upd_inl, bin_upd_1, upd_upd]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (h₁.outputAlphabet x :: tmp) s0 v₂ (some (h₁.outputAlphabet x)))
        rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    -- Phase 6: encSelf tmp (1) -> out (0)
    have hp6 : ∀ (tmp s0 : List Bool) (v₂ : h₂.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 6)), ((h₁.tm.initialState, v₂), (o, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ s0 tmp⟩
          ⟨none, ((h₁.tm.initialState, v₂), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ (tmp.reverse.flatMap (fun b => [true, b]) ++ s0) []⟩
          (tmp.length + 1) := by
      intro tmp; induction tmp with
      | nil =>
        intro s0 v₂ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 6))) _ _) = _
        simp only [M, pairTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_1, List.reverse_nil, List.flatMap_nil, List.nil_append]; rfl
      | cons b bs ih =>
        intro s0 v₂ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 6)), ((h₁.tm.initialState, v₂), (o, false)),
              binStk h₁.tm h₂.tm emp₁ emp₂ s0 (b :: bs)⟩ =
            some ⟨some (Sum.inr (Sum.inr 6)), ((h₁.tm.initialState, v₂), (some b, false)),
              binStk h₁.tm h₂.tm emp₁ emp₂ (true :: b :: s0) bs⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 6))) _ _) = _
          simp only [M, pairTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_1, bin_upd_0]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (true :: b :: s0) v₂ (some b))
        rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    -- Chain phases
    have hinit_eq : initList M a =
        ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ := by
      simp only [initList, M, pairTM, binΓ]
      congr 1; funext x
      cases x with
      | inl _ => rfl
      | inr x' => cases x' with
        | inl _ => rfl
        | inr i =>
          fin_cases i
          · change (if h : (Sum.inr (Sum.inr 0) : binK h₁.tm h₂.tm) = Sum.inr (Sum.inr 0) then _ else []) = a
            simp only [↓reduceDIte]; rfl
          · simp [binStk]
    have hS₁i : Function.update emp₁ h₁.tm.k₀ (List.map h₁.inputAlphabet.invFun a) =
        (initList h₁.tm (List.map h₁.inputAlphabet.invFun a)).stk := by
      funext k
      by_cases hk : k = h₁.tm.k₀
      · subst hk; simp [Function.update, initList, emp₁]
      · simp [Function.update, initList, emp₁, hk]
    have hS₂i : Function.update emp₂ h₂.tm.k₀ (List.map h₂.inputAlphabet.invFun a) = S₂i := by
      funext k
      by_cases hk : k = h₂.tm.k₀
      · subst hk; simp [Function.update, S₂i, initList, emp₂]
      · simp [Function.update, S₂i, initList, emp₂, hk]
    have hS₁f : S₁f = Function.update emp₁ h₁.tm.k₁ (List.map h₁.outputAlphabet.invFun (f₁ a)) := by
      funext k
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [Function.update, S₁f, haltList, emp₁]
      · simp [Function.update, S₁f, haltList, emp₁, hk]
    have hS₂f : (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a))).stk =
        Function.update emp₂ h₂.tm.k₁ (List.map h₂.outputAlphabet.invFun (f₂ a)) := by
      funext k
      by_cases hk : k = h₂.tm.k₁
      · subst hk; simp [Function.update, haltList, emp₂]
      · simp [Function.update, haltList, emp₂, hk]
    have hc0 := hp0 a [] none
    rw [List.append_nil] at hc0
    have hc1 := hp1 a.reverse [] [] none
    rw [upd_emp_nil, upd_emp_nil, List.reverse_reverse, List.append_nil, List.append_nil, hS₁i, hS₂i] at hc1
    have hmap2 : (List.map h₂.outputAlphabet.invFun (f₂ a)).map h₂.outputAlphabet = f₂ a := by simp [List.map_map]
    have hmap1 : (List.map h₁.outputAlphabet.invFun (f₁ a)).map h₁.outputAlphabet = f₁ a := by simp [List.map_map]
    have hc3 := hp3 (List.map h₂.outputAlphabet.invFun (f₂ a)) [] h₂.tm.initialState none
    rw [hmap2, List.append_nil] at hc3
    have hc4 := hp4 (f₂ a).reverse [] h₂.tm.initialState none
    rw [List.reverse_reverse, List.append_nil] at hc4
    have hc5 := hp5 (List.map h₁.outputAlphabet.invFun (f₁ a)) [] ([false, false] ++ f₂ a) h₂.tm.initialState none
    rw [hmap1, List.append_nil] at hc5
    have hc6 := hp6 (f₁ a).reverse ([false, false] ++ f₂ a) h₂.tm.initialState none
    rw [List.reverse_reverse] at hc6
    have hc3' := reaches_mono hc3 (by simp [List.length_map]; omega : (List.map h₂.outputAlphabet.invFun (f₂ a)).length + 1 ≤ p2.eval a.length + 1)
    have hc4' := reaches_mono hc4 (by simp [List.length_reverse]; omega : (f₂ a).reverse.length + 1 ≤ p2.eval a.length + 1)
    have hc5' := reaches_mono hc5 (by simp [List.length_map]; omega : (List.map h₁.outputAlphabet.invFun (f₁ a)).length + 1 ≤ p1.eval a.length + 1)
    have hc6' := reaches_mono hc6 (by simp [List.length_reverse]; omega : (f₁ a).reverse.length + 1 ≤ p1.eval a.length + 1)
    rw [List.length_reverse] at hc1
    rw [← hS₂f] at hc3'
    rw [← hS₁f] at hc5'
    have hc_all := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
      (reaches_trans (reaches_trans hc0 hc1) hrun1)
      (reaches_step hstep2)) hrun2) hc3') hc4') hc5') hc6'
    have hfin : (⟨none, ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm emp₁ emp₂ ((f₁ a).flatMap (fun b => [true, b]) ++ ([false, false] ++ f₂ a)) []⟩ : M.Cfg) =
        haltList M (encPair (f₁ a) (f₂ a)) := by
      simp only [haltList, encPair, encSelf, M, pairTM, binΓ]
      congr 1; funext x
      cases x with
      | inl _ => rfl
      | inr x' => cases x' with
        | inl _ => rfl
        | inr i =>
          fin_cases i
          · change (f₁ a).flatMap (fun b => [true, b]) ++ ([false, false] ++ f₂ a) =
              (if h : (Sum.inr (Sum.inr 0) : binK h₁.tm h₂.tm) = Sum.inr (Sum.inr 0) then _ else [])
            simp only [↓reduceDIte, List.append_assoc]; rfl
          · simp [binStk]
    have hgoal : Nonempty (EvalsToInTime M.step (initList M a)
        (some (haltList M (encPair (f₁ a) (f₂ a)))) (pTot.eval a.length)) := by
      rw [hinit_eq, ← hfin]
      have htime : (a.length + 1) + (a.length + 1) + h₁.time.eval a.length + 1 + h₂.time.eval a.length +
          (p2.eval a.length + 1) + (p2.eval a.length + 1) + (p1.eval a.length + 1) + (p1.eval a.length + 1) =
          pTot.eval a.length := by
        simp [pTot, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      exact reaches_mono hc_all (le_of_eq htime)
    have hmap_a : List.map (Equiv.refl Bool).invFun a = a := List.map_id a
    have hmap_p : List.map (Equiv.refl Bool).invFun (encPair (f₁ a) (f₂ a)) = encPair (f₁ a) (f₂ a) :=
      List.map_id _
    simpa [TM2OutputsInTime, M, pairTM, binΓ, hmap_a, hmap_p] using hgoal
  · intro k; cases k with
    | inl k => exact fin₁ k
    | inr x => cases x with
      | inl k => exact fin₂ k
      | inr _ => exact inferInstanceAs (Finite Bool)

end Comb


-- === sec1b_iter_prims.lean ===

open Computability Turing Turing.TM2 Turing.TM2.Stmt StateTransition


/-! ### Part 1.4: Conditional branching (`poly_ifHead`) -/

def ifHeadTM {f₁ f₂ : List Bool → List Bool}
    (h₁ : TM2ComputableInPolyTime id id f₁) (h₂ : TM2ComputableInPolyTime id id f₂) : FinTM2 where
  K := binK h₁.tm h₂.tm
  kDecidableEq := binDec h₁.tm h₂.tm
  kFin := by letI := h₁.tm.kFin; letI := h₂.tm.kFin; unfold binK; infer_instance
  k₀ := Sum.inr (Sum.inr 0)
  k₁ := Sum.inr (Sum.inr 0)
  Γ := binΓ h₁.tm h₂.tm
  Λ := h₁.tm.Λ ⊕ h₂.tm.Λ ⊕ Fin 7
  main := Sum.inr (Sum.inr 0)
  ΛFin := by letI := h₁.tm.ΛFin; letI := h₂.tm.ΛFin; infer_instance
  σ := binσ h₁.tm h₂.tm
  initialState := ((h₁.tm.initialState, h₂.tm.initialState), (none, false))
  σFin := by letI := h₁.tm.σFin; letI := h₂.tm.σFin; unfold binσ; infer_instance
  Γk₀Fin := inferInstance
  m
    | Sum.inl l₁ => liftBin₁ h₁.tm h₂.tm (4 : Fin 7) (h₁.tm.m l₁)
    | Sum.inr (Sum.inl l₂) => liftBin₂ h₁.tm h₂.tm (some (5 : Fin 7)) (h₂.tm.m l₂)
    | Sum.inr (Sum.inr 0) =>
      peek (Sum.inr (Sum.inr 0)) (fun v o => (v.1, (none, o == some true))) (goto (fun _ => Sum.inr (Sum.inr 1)))
    | Sum.inr (Sum.inr 1) =>
      pop (Sum.inr (Sum.inr 0)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 1)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 1))))
          (branch (fun v => v.2.2) (goto (fun _ => Sum.inr (Sum.inr 2))) (goto (fun _ => Sum.inr (Sum.inr 3)))))
    | Sum.inr (Sum.inr 2) =>
      pop (Sum.inr (Sum.inr 1)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inl h₁.tm.k₀) (fun v => h₁.inputAlphabet.invFun (v.2.1.getD false))
            (goto (fun _ => Sum.inr (Sum.inr 2))))
          (load (fun _ => ((h₁.tm.initialState, h₂.tm.initialState), (none, true)))
            (goto (fun _ => Sum.inl h₁.tm.main))))
    | Sum.inr (Sum.inr 3) =>
      pop (Sum.inr (Sum.inr 1)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inl h₂.tm.k₀)) (fun v => h₂.inputAlphabet.invFun (v.2.1.getD false))
            (goto (fun _ => Sum.inr (Sum.inr 3))))
          (load (fun _ => ((h₁.tm.initialState, h₂.tm.initialState), (none, false)))
            (goto (fun _ => Sum.inr (Sum.inl h₂.tm.main)))))
    | Sum.inr (Sum.inr 4) =>
      pop (Sum.inl h₁.tm.k₁) (fun v o => (v.1, (o.map h₁.outputAlphabet, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 1)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 4))))
          (goto (fun _ => Sum.inr (Sum.inr 6))))
    | Sum.inr (Sum.inr 5) =>
      pop (Sum.inr (Sum.inl h₂.tm.k₁)) (fun v o => (v.1, (o.map h₂.outputAlphabet, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 1)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 5))))
          (goto (fun _ => Sum.inr (Sum.inr 6))))
    | Sum.inr (Sum.inr 6) =>
      pop (Sum.inr (Sum.inr 1)) (fun v o => (v.1, (o, v.2.2)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr (Sum.inr 0)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 6))))
          (load (fun _ => ((h₁.tm.initialState, h₂.tm.initialState), (none, false))) halt))

lemma poly_ifHead {f₁ f₂ : List Bool → List Bool} (hf₁ : PolyTimeFun f₁) (hf₂ : PolyTimeFun f₂) :
    PolyTimeFun (fun x => if x.head? == some true then f₁ x else f₂ x) := by
  obtain ⟨h₁, fin₁⟩ := hf₁
  obtain ⟨h₂, fin₂⟩ := hf₂
  let M := ifHeadTM h₁ h₂
  let p1 : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush h₁.tm) * h₁.time
  let p2 : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush h₂.tm) * h₂.time
  let pTot : Polynomial ℕ := 1 + (Polynomial.X + 1) + (Polynomial.X + 1) +
    (h₁.time + h₂.time) + (p1 + p2 + 1) + (p1 + p2 + 1)
  refine ⟨⟨⟨M, Equiv.refl Bool, Equiv.refl Bool⟩, pTot, ?_⟩, ?_⟩
  · intro a
    refine Classical.choice ?_
    letI := h₁.tm.kDecidableEq
    letI := h₂.tm.kDecidableEq
    letI := M.kDecidableEq
    simp only [TM2OutputsInTime, Option.map_some]
    let emp₁ : ∀ k, List (h₁.tm.Γ k) := fun _ => []
    let emp₂ : ∀ k, List (h₂.tm.Γ k) := fun _ => []
    let fl := (a.head? == some true)
    have hinit_eq : initList M (List.map (Equiv.refl Bool).invFun a) =
        ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ := by
      simp only [initList, Equiv.refl_symm, Equiv.invFun_as_coe, Equiv.coe_refl, List.map_id]
      congr 1; funext x
      cases x with
      | inl _ => simp [binStk, M, ifHeadTM, emp₁]
      | inr x' => cases x' with
        | inl _ => simp [binStk, M, ifHeadTM, emp₂]
        | inr i => fin_cases i <;> simp [binStk, M, ifHeadTM]; rfl
    have hstep0 : M.step ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
          binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ =
        some ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, fl)),
          binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ := by
      change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
      simp only [M, ifHeadTM, stepAux, binStk, fl]; rfl
    have hp1 : ∀ (s0 s1 : List Bool) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (o, fl)),
            binStk h₁.tm h₂.tm emp₁ emp₂ s0 s1⟩
          ⟨some (Sum.inr (Sum.inr (if fl then (2 : Fin 7) else 3))),
            ((h₁.tm.initialState, h₂.tm.initialState), (none, fl)),
            binStk h₁.tm h₂.tm emp₁ emp₂ [] (s0.reverse ++ s1)⟩
          (s0.length + 1) := by
      intro s0; induction s0 with
      | nil =>
        intro s1 o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
        simp only [M, ifHeadTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_0, List.reverse_nil, List.nil_append]
        cases fl <;> rfl
      | cons b bs ih =>
        intro s1 o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (o, fl)),
              binStk h₁.tm h₂.tm emp₁ emp₂ (b :: bs) s1⟩ =
            some ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (some b, fl)),
              binStk h₁.tm h₂.tm emp₁ emp₂ bs (b :: s1)⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
          simp only [M, ifHeadTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_0, bin_upd_1]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (b :: s1) (some b))
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp; omega)
    have hp6 : ∀ (tmp s0 : List Bool) (v₁ : h₁.tm.σ) (v₂ : h₂.tm.σ) (o : Option Bool) (fb : Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 6)), ((v₁, v₂), (o, fb)), binStk h₁.tm h₂.tm emp₁ emp₂ s0 tmp⟩
          ⟨none, ((h₁.tm.initialState, h₂.tm.initialState), (none, false)), binStk h₁.tm h₂.tm emp₁ emp₂ (tmp.reverse ++ s0) []⟩
          (tmp.length + 1) := by
      intro tmp; induction tmp with
      | nil =>
        intro s0 v₁ v₂ o fb; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 6))) _ _) = _
        simp only [M, ifHeadTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_1, List.reverse_nil, List.nil_append]; rfl
      | cons b bs ih =>
        intro s0 v₁ v₂ o fb
        have hs : M.step ⟨some (Sum.inr (Sum.inr 6)), ((v₁, v₂), (o, fb)), binStk h₁.tm h₂.tm emp₁ emp₂ s0 (b :: bs)⟩ =
            some ⟨some (Sum.inr (Sum.inr 6)), ((v₁, v₂), (some b, fb)), binStk h₁.tm h₂.tm emp₁ emp₂ (b :: s0) bs⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 6))) _ _) = _
          simp only [M, ifHeadTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_1, bin_upd_0]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (b :: s0) v₁ v₂ (some b) fb)
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp; omega)
    have hfin : ∀ (res : List Bool),
        (⟨none, ((h₁.tm.initialState, h₂.tm.initialState), (none, false)), binStk h₁.tm h₂.tm emp₁ emp₂ res []⟩ : M.Cfg) =
        haltList M (List.map (Equiv.refl Bool).invFun res) := by
      intro res
      simp only [haltList, Equiv.refl_symm, Equiv.invFun_as_coe, Equiv.coe_refl, List.map_id]
      congr 1; funext x
      cases x with
      | inl _ => simp [binStk, M, ifHeadTM, emp₁]
      | inr x' => cases x' with
        | inl _ => simp [binStk, M, ifHeadTM, emp₂]
        | inr i => fin_cases i <;> simp [binStk, M, ifHeadTM]; rfl
    change Nonempty (EvalsToInTime M.step (initList M (List.map (Equiv.refl Bool).invFun a)) _ _)
    rw [hinit_eq]
    have hc1 := hp1 a [] none; rw [List.append_nil] at hc1
    cases hfl : fl
    · have hfl' : (a.head? == some true) = false := hfl
      simp only [hfl', Bool.false_eq_true, ↓reduceIte]
      have ho₂ := h₂.outputsFun a
      simp only [TM2OutputsInTime, Option.map_some] at ho₂
      have hl2 : (f₂ a).length ≤ p2.eval a.length := by
        simpa [p2, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using out_len_le h₂ a
      have hp3 : ∀ (s1 : List Bool) (t₂ : List (h₂.tm.Γ h₂.tm.k₀)) (o : Option Bool),
          ReachesT M.step
            ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, h₂.tm.initialState), (o, false)),
              binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ t₂) [] s1⟩
            ⟨some (Sum.inr (Sum.inl h₂.tm.main)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
              binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ (s1.reverse.map h₂.inputAlphabet.invFun ++ t₂)) [] []⟩
            (s1.length + 1) := by
        intro s1; induction s1 with
        | nil =>
          intro t₂ o; refine reaches_step ?_
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 3))) _ _) = _
          simp only [M, ifHeadTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
            cond_false, bin_upd_1, List.reverse_nil, List.map_nil, List.nil_append]; rfl
        | cons b bs ih =>
          intro t₂ o
          have hs : M.step ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, h₂.tm.initialState), (o, false)),
                binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ t₂) [] (b :: bs)⟩ =
              some ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, h₂.tm.initialState), (some b, false)),
                binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ (h₂.inputAlphabet.invFun b :: t₂)) [] bs⟩ := by
            change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 3))) _ _) = _
            have hk : binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₀ t₂) [] bs (Sum.inr (Sum.inl h₂.tm.k₀)) = t₂ := by simp [binStk]
            simp only [M, ifHeadTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
              cond_true, Option.getD_some, bin_upd_1, hk, bin_upd_inr_inl, upd_upd, Function.update_self]; rfl
          have htot := reaches_trans (reaches_step hs) (ih (h₂.inputAlphabet.invFun b :: t₂) (some b))
          rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
          exact reaches_mono htot (by simp; omega)
      let emb₂ : h₂.tm.Cfg → M.Cfg := fun c =>
        ⟨match c.l with | some l₂ => some (Sum.inr (Sum.inl l₂)) | none => some (Sum.inr (Sum.inr 5)),
         ((h₁.tm.initialState, c.var), (none, false)), binStk h₁.tm h₂.tm emp₁ c.stk [] []⟩
      have hsim₂ : ∀ s c,
          (flip bind h₂.tm.step)^[s] (some c) = some (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a))) →
          (flip bind M.step)^[s] (some (emb₂ c)) = some (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a)))) := by
        intro s; induction s with
        | zero => intro c hc; simp at hc ⊢; subst hc; rfl
        | succ s ih =>
          intro c hc
          rw [Function.iterate_succ_apply] at hc ⊢
          change (flip bind h₂.tm.step)^[s] (h₂.tm.step c) = _ at hc
          change (flip bind M.step)^[s] (M.step (emb₂ c)) = _
          cases c with | mk l v S => cases l with
            | none => change (flip bind h₂.tm.step)^[s] none = _ at hc; rw [iter_bind_none] at hc; cases hc
            | some l₂ =>
              have hs : M.step (emb₂ ⟨some l₂, v, S⟩) =
                  some (emb₂ (@stepAux h₂.tm.K h₂.tm.Γ h₂.tm.Λ h₂.tm.σ h₂.tm.kDecidableEq (h₂.tm.m l₂) v S)) := by
                change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (liftBin₂ h₁.tm h₂.tm (some (5 : Fin 7)) (h₂.tm.m l₂))
                  ((h₁.tm.initialState, v), (none, false)) (binStk h₁.tm h₂.tm emp₁ S [] [])) = _
                rw [liftBin₂_aux h₁.tm h₂.tm (some (5 : Fin 7)) (h₂.tm.m l₂) h₁.tm.initialState v (none, false) emp₁ S [] []]
                dsimp only [emb₂]; cases (stepAux (h₂.tm.m l₂) v S) with | mk l' v' S' => cases l' <;> rfl
              rw [hs]; exact ih _ hc
      have hp5 : ∀ (s : List (h₂.tm.Γ h₂.tm.k₁)) (tmp : List Bool) (v₂ : h₂.tm.σ) (o : Option Bool),
          ReachesT M.step
            ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (o, false)),
              binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₁ s) [] tmp⟩
            ⟨some (Sum.inr (Sum.inr 6)), ((h₁.tm.initialState, v₂), (none, false)),
              binStk h₁.tm h₂.tm emp₁ emp₂ [] ((s.map h₂.outputAlphabet).reverse ++ tmp)⟩
            (s.length + 1) := by
        intro s; induction s with
        | nil =>
          intro tmp v₂ o; refine reaches_step ?_
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 5))) _ _) = _
          have hhd : binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₁ []) [] tmp (Sum.inr (Sum.inl h₂.tm.k₁)) = [] := by simp [binStk, emp₂]
          simp only [M, ifHeadTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
            Option.isSome_none, cond_false, bin_upd_inr_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
          have hu2 : Function.update emp₂ h₂.tm.k₁ [] = emp₂ := upd_emp_nil (Γ := h₂.tm.Γ) h₂.tm.k₁
          rw [hu2]; rfl
        | cons x xs ih =>
          intro tmp v₂ o
          have hs : M.step ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (o, false)),
                binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₁ (x :: xs)) [] tmp⟩ =
              some ⟨some (Sum.inr (Sum.inr 5)), ((h₁.tm.initialState, v₂), (some (h₂.outputAlphabet x), false)),
                binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₁ xs) [] (h₂.outputAlphabet x :: tmp)⟩ := by
            change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 5))) _ _) = _
            have hhd : binStk h₁.tm h₂.tm emp₁ (Function.update emp₂ h₂.tm.k₁ (x :: xs)) [] tmp (Sum.inr (Sum.inl h₂.tm.k₁)) = x :: xs := by simp [binStk]
            simp only [M, ifHeadTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.map_some,
              Option.isSome_some, cond_true, Option.getD_some, bin_upd_inr_inl, bin_upd_1, upd_upd]; rfl
          have htot := reaches_trans (reaches_step hs) (ih (h₂.outputAlphabet x :: tmp) v₂ (some (h₂.outputAlphabet x)))
          rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact reaches_mono htot (by simp; omega)
      have hc3 := hp3 a.reverse [] none
      rw [upd_emp_nil, List.reverse_reverse, List.append_nil] at hc3
      have hS₂i : Function.update emp₂ h₂.tm.k₀ (List.map h₂.inputAlphabet.invFun a) = (initList h₂.tm (List.map h₂.inputAlphabet.invFun a)).stk := by
        funext k; by_cases hk : k = h₂.tm.k₀
        · subst hk; simp [Function.update, initList, emp₂]
        · simp [Function.update, initList, emp₂, hk]
      have hS₂f : (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a))).stk = Function.update emp₂ h₂.tm.k₁ (List.map h₂.outputAlphabet.invFun (f₂ a)) := by
        funext k; by_cases hk : k = h₂.tm.k₁
        · subst hk; simp [Function.update, haltList, emp₂]
        · simp [Function.update, haltList, emp₂, hk]
      rw [hS₂i] at hc3
      have hrun2 : ReachesT M.step (emb₂ (initList h₂.tm (List.map h₂.inputAlphabet.invFun a)))
          (emb₂ (haltList h₂.tm (List.map h₂.outputAlphabet.invFun (f₂ a)))) (h₂.time.eval a.length) :=
        ⟨⟨⟨ho₂.steps, hsim₂ ho₂.steps _ ho₂.evals_in_steps⟩, ho₂.steps_le_m⟩⟩
      have hc5 := hp5 (List.map h₂.outputAlphabet.invFun (f₂ a)) [] h₂.tm.initialState none
      have hmap2 : (List.map h₂.outputAlphabet.invFun (f₂ a)).map h₂.outputAlphabet = f₂ a := by simp [List.map_map]
      rw [hmap2, List.append_nil, ← hS₂f] at hc5
      have hc6 := hp6 (f₂ a).reverse [] h₁.tm.initialState h₂.tm.initialState none false
      rw [List.reverse_reverse, List.append_nil] at hc6
      have hstep0' : M.step ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ =
          some ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ := by simpa [hfl] using hstep0
      have hc1' : ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩
          ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ [] a.reverse⟩ (a.length + 1) := by simpa [hfl] using hc1
      have hc3' : ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 3)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ [] a.reverse⟩
          (emb₂ (initList h₂.tm (List.map h₂.inputAlphabet.invFun a))) (a.length + 1) := by
        rw [List.length_reverse] at hc3; exact hc3
      have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_step hstep0') hc1') hc3') hrun2) hc5) hc6
      rw [hfin] at htot
      refine reaches_mono htot ?_
      simp only [pTot, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, List.length_map, List.length_reverse, id_eq]
      omega
    · have hfl' : (a.head? == some true) = true := hfl
      simp only [hfl', ↓reduceIte]
      have ho₁ := h₁.outputsFun a
      simp only [TM2OutputsInTime, Option.map_some] at ho₁
      have hl1 : (f₁ a).length ≤ p1.eval a.length := by
        simpa [p1, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using out_len_le h₁ a
      have hp2 : ∀ (s1 : List Bool) (t₁ : List (h₁.tm.Γ h₁.tm.k₀)) (o : Option Bool),
          ReachesT M.step
            ⟨some (Sum.inr (Sum.inr 2)), ((h₁.tm.initialState, h₂.tm.initialState), (o, true)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ t₁) emp₂ [] s1⟩
            ⟨some (Sum.inl h₁.tm.main), ((h₁.tm.initialState, h₂.tm.initialState), (none, true)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ (s1.reverse.map h₁.inputAlphabet.invFun ++ t₁)) emp₂ [] []⟩
            (s1.length + 1) := by
        intro s1; induction s1 with
        | nil =>
          intro t₁ o; refine reaches_step ?_
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 2))) _ _) = _
          simp only [M, ifHeadTM, stepAux, binStk, List.head?_nil, List.tail_nil, Option.isSome_none,
            cond_false, bin_upd_1, List.reverse_nil, List.map_nil, List.nil_append]; rfl
        | cons b bs ih =>
          intro t₁ o
          have hs : M.step ⟨some (Sum.inr (Sum.inr 2)), ((h₁.tm.initialState, h₂.tm.initialState), (o, true)),
                binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ t₁) emp₂ [] (b :: bs)⟩ =
              some ⟨some (Sum.inr (Sum.inr 2)), ((h₁.tm.initialState, h₂.tm.initialState), (some b, true)),
                binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ (h₁.inputAlphabet.invFun b :: t₁)) emp₂ [] bs⟩ := by
            change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 2))) _ _) = _
            have hk : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₀ t₁) emp₂ [] bs (Sum.inl h₁.tm.k₀) = t₁ := by simp [binStk]
            simp only [M, ifHeadTM, stepAux, binStk, List.head?_cons, List.tail_cons, Option.isSome_some,
              cond_true, Option.getD_some, bin_upd_1, hk, bin_upd_inl, upd_upd, Function.update_self]; rfl
          have htot := reaches_trans (reaches_step hs) (ih (h₁.inputAlphabet.invFun b :: t₁) (some b))
          rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
          exact reaches_mono htot (by simp; omega)
      let emb₁ : h₁.tm.Cfg → M.Cfg := fun c =>
        ⟨match c.l with | some l₁ => some (Sum.inl l₁) | none => some (Sum.inr (Sum.inr 4)),
         ((c.var, h₂.tm.initialState), (none, true)), binStk h₁.tm h₂.tm c.stk emp₂ [] []⟩
      have hsim₁ : ∀ s c,
          (flip bind h₁.tm.step)^[s] (some c) = some (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))) →
          (flip bind M.step)^[s] (some (emb₁ c)) = some (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) := by
        intro s; induction s with
        | zero => intro c hc; simp at hc ⊢; subst hc; rfl
        | succ s ih =>
          intro c hc
          rw [Function.iterate_succ_apply] at hc ⊢
          change (flip bind h₁.tm.step)^[s] (h₁.tm.step c) = _ at hc
          change (flip bind M.step)^[s] (M.step (emb₁ c)) = _
          cases c with | mk l v S => cases l with
            | none => change (flip bind h₁.tm.step)^[s] none = _ at hc; rw [iter_bind_none] at hc; cases hc
            | some l₁ =>
              have hs : M.step (emb₁ ⟨some l₁, v, S⟩) =
                  some (emb₁ (@stepAux h₁.tm.K h₁.tm.Γ h₁.tm.Λ h₁.tm.σ h₁.tm.kDecidableEq (h₁.tm.m l₁) v S)) := by
                change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (liftBin₁ h₁.tm h₂.tm (4 : Fin 7) (h₁.tm.m l₁))
                  ((v, h₂.tm.initialState), (none, true)) (binStk h₁.tm h₂.tm S emp₂ [] [])) = _
                rw [liftBin₁_aux h₁.tm h₂.tm (4 : Fin 7) (h₁.tm.m l₁) v h₂.tm.initialState (none, true) S emp₂ [] []]
                dsimp only [emb₁]; cases (stepAux (h₁.tm.m l₁) v S) with | mk l' v' S' => cases l' <;> rfl
              rw [hs]; exact ih _ hc
      have hp4 : ∀ (s : List (h₁.tm.Γ h₁.tm.k₁)) (tmp : List Bool) (v₁ : h₁.tm.σ) (o : Option Bool),
          ReachesT M.step
            ⟨some (Sum.inr (Sum.inr 4)), ((v₁, h₂.tm.initialState), (o, true)),
              binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ s) emp₂ [] tmp⟩
            ⟨some (Sum.inr (Sum.inr 6)), ((v₁, h₂.tm.initialState), (none, true)),
              binStk h₁.tm h₂.tm emp₁ emp₂ [] ((s.map h₁.outputAlphabet).reverse ++ tmp)⟩
            (s.length + 1) := by
        intro s; induction s with
        | nil =>
          intro tmp v₁ o; refine reaches_step ?_
          change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 4))) _ _) = _
          have hhd : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ []) emp₂ [] tmp (Sum.inl h₁.tm.k₁) = [] := by simp [binStk, emp₁]
          simp only [M, ifHeadTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
            Option.isSome_none, cond_false, bin_upd_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
          have hu1 : Function.update emp₁ h₁.tm.k₁ [] = emp₁ := upd_emp_nil (Γ := h₁.tm.Γ) h₁.tm.k₁
          rw [hu1]; rfl
        | cons x xs ih =>
          intro tmp v₁ o
          have hs : M.step ⟨some (Sum.inr (Sum.inr 4)), ((v₁, h₂.tm.initialState), (o, true)),
                binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ [] tmp⟩ =
              some ⟨some (Sum.inr (Sum.inr 4)), ((v₁, h₂.tm.initialState), (some (h₁.outputAlphabet x), true)),
                binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ xs) emp₂ [] (h₁.outputAlphabet x :: tmp)⟩ := by
            change some (@stepAux _ _ _ _ (binDec h₁.tm h₂.tm) (M.m (Sum.inr (Sum.inr 4))) _ _) = _
            have hhd : binStk h₁.tm h₂.tm (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ [] tmp (Sum.inl h₁.tm.k₁) = x :: xs := by simp [binStk]
            simp only [M, ifHeadTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.map_some,
              Option.isSome_some, cond_true, Option.getD_some, bin_upd_inl, bin_upd_1, upd_upd]; rfl
          have htot := reaches_trans (reaches_step hs) (ih (h₁.outputAlphabet x :: tmp) v₁ (some (h₁.outputAlphabet x)))
          rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          exact reaches_mono htot (by simp; omega)
      have hc2 := hp2 a.reverse [] none
      rw [upd_emp_nil, List.reverse_reverse, List.append_nil] at hc2
      have hS₁i : Function.update emp₁ h₁.tm.k₀ (List.map h₁.inputAlphabet.invFun a) = (initList h₁.tm (List.map h₁.inputAlphabet.invFun a)).stk := by
        funext k; by_cases hk : k = h₁.tm.k₀
        · subst hk; simp [Function.update, initList, emp₁]
        · simp [Function.update, initList, emp₁, hk]
      have hS₁f : (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))).stk = Function.update emp₁ h₁.tm.k₁ (List.map h₁.outputAlphabet.invFun (f₁ a)) := by
        funext k; by_cases hk : k = h₁.tm.k₁
        · subst hk; simp [Function.update, haltList, emp₁]
        · simp [Function.update, haltList, emp₁, hk]
      rw [hS₁i] at hc2
      have hrun1 : ReachesT M.step (emb₁ (initList h₁.tm (List.map h₁.inputAlphabet.invFun a)))
          (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) (h₁.time.eval a.length) :=
        ⟨⟨⟨ho₁.steps, hsim₁ ho₁.steps _ ho₁.evals_in_steps⟩, ho₁.steps_le_m⟩⟩
      have hc4 := hp4 (List.map h₁.outputAlphabet.invFun (f₁ a)) [] h₁.tm.initialState none
      have hmap1 : (List.map h₁.outputAlphabet.invFun (f₁ a)).map h₁.outputAlphabet = f₁ a := by simp [List.map_map]
      rw [hmap1, List.append_nil, ← hS₁f] at hc4
      have hc6 := hp6 (f₁ a).reverse [] h₁.tm.initialState h₂.tm.initialState none true
      rw [List.reverse_reverse, List.append_nil] at hc6
      have hstep0' : M.step ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, h₂.tm.initialState), (none, false)),
            binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ =
          some ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, true)),
            binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩ := by simpa [hfl] using hstep0
      have hc1' : ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, h₂.tm.initialState), (none, true)),
            binStk h₁.tm h₂.tm emp₁ emp₂ a []⟩
          ⟨some (Sum.inr (Sum.inr 2)), ((h₁.tm.initialState, h₂.tm.initialState), (none, true)),
            binStk h₁.tm h₂.tm emp₁ emp₂ [] a.reverse⟩ (a.length + 1) := by simpa [hfl] using hc1
      have hc2' : ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 2)), ((h₁.tm.initialState, h₂.tm.initialState), (none, true)),
            binStk h₁.tm h₂.tm emp₁ emp₂ [] a.reverse⟩
          (emb₁ (initList h₁.tm (List.map h₁.inputAlphabet.invFun a))) (a.length + 1) := by
        rw [List.length_reverse] at hc2; exact hc2
      have htot := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_step hstep0') hc1') hc2') hrun1) hc4) hc6
      rw [hfin] at htot
      refine reaches_mono htot ?_
      simp only [pTot, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, List.length_map, List.length_reverse, id_eq]
      omega
  · intro k; cases k with
    | inl k => exact fin₁ k
    | inr x => cases x with
      | inl k => exact fin₂ k
      | inr _ => exact inferInstanceAs (Finite Bool)

/-! ### Part 1.5: Bounded iteration (`poly_iter`) -/

section Iter

abbrev itK (tm : FinTM2) : Type := tm.K ⊕ Fin 3
abbrev itΛ (tm : FinTM2) : Type := tm.Λ ⊕ tm.K ⊕ Fin 6
abbrev itσ (tm : FinTM2) : Type := tm.σ × (Option Bool × Option Bool)
abbrev itΓ (tm : FinTM2) : itK tm → Type
  | Sum.inl k => tm.Γ k
  | Sum.inr _ => Bool

def itDec (tm : FinTM2) : DecidableEq (itK tm) :=
  letI := tm.kDecidableEq
  inferInstanceAs (DecidableEq (tm.K ⊕ Fin 3))

def itStk (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (s0 s1 s2 : List Bool) :
    ∀ k : itK tm, List (itΓ tm k)
  | Sum.inl k => S k
  | Sum.inr 0 => s0
  | Sum.inr 1 => s1
  | Sum.inr 2 => s2

lemma it_upd_inl (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (s0 s1 s2 : List Bool)
    (k : tm.K) (v : List (tm.Γ k)) :
    @Function.update (itK tm) (fun x => List (itΓ tm x)) (itDec tm)
      (itStk tm S s0 s1 s2) (Sum.inl k) v =
    itStk tm (@Function.update tm.K (fun x => List (tm.Γ x)) tm.kDecidableEq S k v) s0 s1 s2 := by
  funext x; cases x with
  | inl k' =>
    dsimp only [Function.update, itStk]
    by_cases hk : k' = k
    · subst hk; simp only [dif_pos]
    · simp only [dif_neg hk, dif_neg (show (Sum.inl k' : itK tm) ≠ Sum.inl k from fun e => hk (Sum.inl.inj e))]
  | inr i => fin_cases i <;> (dsimp only [Function.update, itStk]; exact dif_neg (fun e => nomatch e))

lemma it_upd_0 (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (s0 s1 s2 v : List Bool) :
    @Function.update (itK tm) (fun x => List (itΓ tm x)) (itDec tm)
      (itStk tm S s0 s1 s2) (Sum.inr 0) v = itStk tm S v s1 s2 := by
  funext x; cases x with
  | inl _ => dsimp only [Function.update, itStk]; exact dif_neg (fun e => nomatch e)
  | inr i => fin_cases i <;> simp [Function.update, itStk]

lemma it_upd_1 (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (s0 s1 s2 v : List Bool) :
    @Function.update (itK tm) (fun x => List (itΓ tm x)) (itDec tm)
      (itStk tm S s0 s1 s2) (Sum.inr 1) v = itStk tm S s0 v s2 := by
  funext x; cases x with
  | inl _ => dsimp only [Function.update, itStk]; exact dif_neg (fun e => nomatch e)
  | inr i => fin_cases i <;> simp [Function.update, itStk]

lemma it_upd_2 (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) (s0 s1 s2 v : List Bool) :
    @Function.update (itK tm) (fun x => List (itΓ tm x)) (itDec tm)
      (itStk tm S s0 s1 s2) (Sum.inr 2) v = itStk tm S s0 s1 v := by
  funext x; cases x with
  | inl _ => dsimp only [Function.update, itStk]; exact dif_neg (fun e => nomatch e)
  | inr i => fin_cases i <;> simp [Function.update, itStk]

def liftIt (tm : FinTM2) :
    Stmt tm.Γ tm.Λ tm.σ → Stmt (itΓ tm) (itΛ tm) (itσ tm)
  | push k f q => push (Sum.inl k) (fun v => f v.1) (liftIt tm q)
  | peek k f q => peek (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftIt tm q)
  | pop k f q => pop (Sum.inl k) (fun v o => (f v.1 o, v.2)) (liftIt tm q)
  | load f q => load (fun v => (f v.1, v.2)) (liftIt tm q)
  | branch p q₁ q₂ => branch (fun v => p v.1) (liftIt tm q₁) (liftIt tm q₂)
  | goto l => goto (fun v => Sum.inl (l v.1))
  | halt => goto (fun _ => Sum.inr (Sum.inr 4))

lemma liftIt_aux (tm : FinTM2)
    (q : Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (ex : Option Bool × Option Bool)
    (S : ∀ k, List (tm.Γ k)) (s0 s1 s2 : List Bool) :
    @stepAux (itK tm) (itΓ tm) (itΛ tm) (itσ tm) (itDec tm) (liftIt tm q) (v, ex)
      (itStk tm S s0 s1 s2) =
      let c := @stepAux tm.K tm.Γ tm.Λ tm.σ tm.kDecidableEq q v S
      ⟨match c.l with | some l => some (Sum.inl l) | none => some (Sum.inr (Sum.inr 4)),
       (c.var, ex), itStk tm c.stk s0 s1 s2⟩ := by
  letI d1 : DecidableEq tm.K := tm.kDecidableEq
  letI dc : DecidableEq (itK tm) := itDec tm
  induction q generalizing v S with
  | push k f q ih =>
    have hupd := it_upd_inl tm S s0 s1 s2 k (f v :: S k)
    change @stepAux _ _ _ _ dc (liftIt tm q) (v, ex)
        (@Function.update _ _ dc (itStk tm S s0 s1 s2) (Sum.inl k) (f v :: S k)) = _
    rw [Subsingleton.elim dc (itDec tm), hupd]
    exact ih v (@Function.update _ _ d1 S k (f v :: S k))
  | peek k f q ih => exact ih (f v (S k).head?) S
  | pop k f q ih =>
    have hupd := it_upd_inl tm S s0 s1 s2 k (S k).tail
    change @stepAux _ _ _ _ dc (liftIt tm q) (f v (S k).head?, ex)
        (@Function.update _ _ dc (itStk tm S s0 s1 s2) (Sum.inl k) (S k).tail) = _
    rw [Subsingleton.elim dc (itDec tm), hupd]
    exact ih (f v (S k).head?) (@Function.update _ _ d1 S k (S k).tail)
  | load f q ih => exact ih (f v) S
  | branch p q₁ q₂ ih₁ ih₂ =>
    show cond (p v) _ _ = _
    cases hp : p v
    · simpa [stepAux, hp] using ih₂ v S
    · simpa [stepAux, hp] using ih₁ v S
  | goto _ => rfl
  | halt => rfl

/-- Iteration machine parameterized by an explicit enumeration `e : Fin nK ≃ hs.tm.K`. -/
def iterTM {step : List Bool → List Bool} (hs : TM2ComputableInPolyTime id id step)
    {nK : ℕ} (e : Fin nK ≃ hs.tm.K) : FinTM2 where
  K := itK hs.tm
  kDecidableEq := itDec hs.tm
  kFin := by letI := hs.tm.kFin; unfold itK; infer_instance
  k₀ := Sum.inr 0
  k₁ := Sum.inr 0
  Γ := itΓ hs.tm
  Λ := itΛ hs.tm
  main := Sum.inr (Sum.inr 0)
  ΛFin := by letI := hs.tm.ΛFin; letI := hs.tm.kFin; unfold itΛ; infer_instance
  σ := itσ hs.tm
  initialState := (hs.tm.initialState, (none, none))
  σFin := by letI := hs.tm.σFin; unfold itσ; infer_instance
  Γk₀Fin := inferInstance
  m
    | Sum.inl l => liftIt hs.tm (hs.tm.m l)
    | Sum.inr (Sum.inr 0) =>
      pop (Sum.inr 0) (fun v o => (v.1, (o, v.2.2)))
        (pop (Sum.inr 0) (fun v o => (v.1, (v.2.1, o)))
          (branch (fun v => (v.2.1 == some true) && v.2.2.isSome)
            (push (Sum.inr 1) (fun v => v.2.2.getD false) (goto (fun _ => Sum.inr (Sum.inr 0))))
            (goto (fun _ => Sum.inr (Sum.inr 1)))))
    | Sum.inr (Sum.inr 1) =>
      pop (Sum.inr 1) (fun v o => (v.1, (o, none)))
        (branch (fun v => v.2.1.isSome)
          (goto (fun _ => Sum.inr (Sum.inr 2)))
          (load (fun _ => (hs.tm.initialState, (none, none))) halt))
    | Sum.inr (Sum.inr 2) =>
      pop (Sum.inr 0) (fun v o => (v.1, (o, none)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr 2) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 2))))
          (goto (fun _ => Sum.inr (Sum.inr 3))))
    | Sum.inr (Sum.inr 3) =>
      pop (Sum.inr 2) (fun v o => (v.1, (o, none)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inl hs.tm.k₀) (fun v => hs.inputAlphabet.invFun (v.2.1.getD false))
            (goto (fun _ => Sum.inr (Sum.inr 3))))
          (load (fun _ => (hs.tm.initialState, (none, none)))
            (goto (fun _ => Sum.inl hs.tm.main))))
    | Sum.inr (Sum.inr 4) =>
      pop (Sum.inl hs.tm.k₁) (fun v o => (v.1, (o.map hs.outputAlphabet, none)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr 2) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 4))))
          (goto (fun _ => Sum.inr (Sum.inr 5))))
    | Sum.inr (Sum.inr 5) =>
      pop (Sum.inr 2) (fun v o => (v.1, (o, none)))
        (branch (fun v => v.2.1.isSome)
          (push (Sum.inr 0) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 5))))
          (goto (fun _ =>
            if h : 0 < nK then Sum.inr (Sum.inl (e ⟨0, h⟩)) else Sum.inr (Sum.inr 1))))
    | Sum.inr (Sum.inl k) =>
      peek (Sum.inl k) (fun v o => (v.1, (none, if o.isSome then some true else none)))
        (branch (fun v => v.2.2.isSome)
          (pop (Sum.inl k) (fun v _ => (v.1, (none, none)))
            (goto (fun _ => Sum.inr (Sum.inl k))))
          (goto (fun _ =>
            if h : (e.symm k).val + 1 < nK then
              Sum.inr (Sum.inl (e ⟨(e.symm k).val + 1, h⟩))
            else Sum.inr (Sum.inr 1))))

lemma iterTM_reaches {step : List Bool → List Bool} (hs : TM2ComputableInPolyTime id id step)
    {nK : ℕ} (e : Fin nK ≃ hs.tm.K) (c s : List Bool) (B : ℕ)
    (hb : ∀ i ≤ c.length, (step^[i] s).length ≤ B) :
    ReachesT (iterTM hs e).step
      (initList (iterTM hs e) (encPair c s))
      (haltList (iterTM hs e) (step^[c.length] s))
      ((c.length + 1) + c.length * (1 + 2 * (B + 1) + hs.time.eval B +
        2 * (B + 1) + nK * (B + tmMaxPush hs.tm * hs.time.eval B + 1)) + 1) := by
  let M := iterTM hs e
  letI := hs.tm.kDecidableEq
  letI := M.kDecidableEq
  let empS : ∀ k, List (hs.tm.Γ k) := fun _ => []
  have hclear : ∀ (m j : ℕ) (hm : m = nK - j) (hj : j ≤ nK)
      (S : ∀ k, List (hs.tm.Γ k)) (s0 s1 : List Bool) (v : hs.tm.σ) (ex : Option Bool × Option Bool)
      (Kbd : ℕ) (hS : ∀ k, (S k).length ≤ Kbd),
      (∀ i : Fin nK, i.val < j → S (e i) = []) →
      (j = nK → ex = (none, none)) →
      ∃ v', ReachesT M.step
        ⟨some (if h : j < nK then Sum.inr (Sum.inl (e ⟨j, h⟩)) else Sum.inr (Sum.inr 1)),
          (v, ex), itStk hs.tm S s0 s1 []⟩
        ⟨some (Sum.inr (Sum.inr 1)), (v', (none, none)), itStk hs.tm empS s0 s1 []⟩
        ((nK - j) * (Kbd + 1)) := by
    intro m; induction m with
    | zero =>
      intro j hm hj S s0 s1 v ex Kbd hS hdone hex
      have hge : ¬ (j < nK) := by omega
      simp only [hge, ↓reduceDIte, Nat.sub_eq_zero_of_le hj, Nat.zero_mul]
      have hSe : S = empS := by
        funext k
        have h := hdone (e.symm k) (by have := (e.symm k).isLt; omega)
        rwa [Equiv.apply_symm_apply] at h
      subst hSe
      have hex0 : ex = (none, none) := hex (by omega)
      subst hex0
      exact ⟨v, ⟨⟨⟨0, rfl⟩, Nat.zero_le _⟩⟩⟩
    | succ m ih =>
      intro j hm hj S s0 s1 v ex Kbd hS hdone _
      have hlt : j < nK := by omega
      simp only [hlt, ↓reduceDIte]
      let k := e ⟨j, hlt⟩
      have hclrk : ∀ (l : List (hs.tm.Γ k)) (ex' : Option Bool × Option Bool),
          ReachesT M.step
            ⟨some (Sum.inr (Sum.inl k)), (v, ex'), itStk hs.tm (Function.update S k l) s0 s1 []⟩
            ⟨some (if h : j + 1 < nK then Sum.inr (Sum.inl (e ⟨j + 1, h⟩)) else Sum.inr (Sum.inr 1)),
              (v, (none, none)), itStk hs.tm (Function.update S k []) s0 s1 []⟩
            (l.length + 1) := by
        intro l; induction l with
        | nil =>
          intro ex'; refine reaches_step ?_
          change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inl k))) _ _) = _
          have hhd : itStk hs.tm (Function.update S k []) s0 s1 [] (Sum.inl k) = [] := by simp [itStk]
          have hsym : (e.symm k).val = j := by simp [k]
          simp only [M, iterTM, stepAux, hhd, List.head?_nil, Option.isSome_none, Bool.false_eq_true,
            ↓reduceIte, cond_false, hsym]; rfl
        | cons x xs ihx =>
          intro ex'
          have hst : M.step ⟨some (Sum.inr (Sum.inl k)), (v, ex'), itStk hs.tm (Function.update S k (x :: xs)) s0 s1 []⟩ =
              some ⟨some (Sum.inr (Sum.inl k)), (v, (none, none)), itStk hs.tm (Function.update S k xs) s0 s1 []⟩ := by
            change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inl k))) _ _) = _
            have hhd : itStk hs.tm (Function.update S k (x :: xs)) s0 s1 [] (Sum.inl k) = x :: xs := by simp [itStk]
            simp only [M, iterTM, stepAux, hhd, List.head?_cons, List.tail_cons, Option.isSome_some,
              ↓reduceIte, cond_true, it_upd_inl, upd_upd]; rfl
          exact reaches_mono (reaches_trans (reaches_step hst) (ihx (none, none))) (by simp; omega)
      have hupdS : Function.update S k (S k) = S := by
        funext k'; by_cases hk : k' = k
        · subst hk; simp
        · simp [Function.update, hk]
      have hstep_k := hclrk (S k) ex
      rw [hupdS] at hstep_k
      have hdone' : ∀ i : Fin nK, i.val < j + 1 → (Function.update S k []) (e i) = [] := by
        intro i hi
        by_cases heq : i.val = j
        · have hik : e i = k := by simp [k]; congr 1; exact Fin.ext heq
          rw [hik]; simp
        · have hne : e i ≠ k := fun h => heq (by have := congrArg (fun x => (e.symm x).val) h; simpa [k] using this)
          simp [Function.update, hne, hdone i (by omega)]
      have hS' : ∀ k', ((Function.update S k []) k').length ≤ Kbd := by
        intro k'; by_cases hk : k' = k
        · subst hk; simp
        · simp [Function.update, hk, hS k']
      obtain ⟨v', hrest⟩ := ih (j + 1) (by omega) (by omega) (Function.update S k []) s0 s1 v (none, none) Kbd hS' hdone' (fun _ => rfl)
      refine ⟨v', reaches_mono (reaches_trans hstep_k hrest) ?_⟩
      have hlk := hS k
      have : nK - j = (nK - (j + 1)) + 1 := by omega
      rw [this, Nat.succ_mul]; omega
  -- Phase 0: parse c
  have hp0 : ∀ (cs s0 s1 : List Bool) (ex : Option Bool × Option Bool),
      ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 0)), (hs.tm.initialState, ex), itStk hs.tm empS (encPair cs s0) s1 []⟩
        ⟨some (Sum.inr (Sum.inr 1)), (hs.tm.initialState, (some false, some false)), itStk hs.tm empS s0 (cs.reverse ++ s1) []⟩
        (cs.length + 1) := by
    intro cs; induction cs with
    | nil =>
      intro s0 s1 ex; refine reaches_step ?_
      change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
      simp only [M, iterTM, stepAux, itStk, encPair, encSelf_nil, List.head?_cons, List.tail_cons,
        List.head?_nil, List.tail_nil, Bool.false_eq_true, cond_false, it_upd_0, List.reverse_nil, List.nil_append]; rfl
    | cons b bs ih =>
      intro s0 s1 ex
      have hst : M.step ⟨some (Sum.inr (Sum.inr 0)), (hs.tm.initialState, ex), itStk hs.tm empS (encPair (b :: bs) s0) s1 []⟩ =
          some ⟨some (Sum.inr (Sum.inr 0)), (hs.tm.initialState, (some true, some b)), itStk hs.tm empS (encPair bs s0) (b :: s1) []⟩ := by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, encPair, encSelf_cons, List.cons_append,
          List.head?_cons, List.tail_cons, Option.isSome_some, Bool.true_and, cond_true,
          beq_self_eq_true, Option.getD_some, it_upd_0, it_upd_1]; rfl
      have htot := reaches_trans (reaches_step hst) (ih s0 (b :: s1) (some true, some b))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  -- Helper phases 2,3,4,5
  have hp2 : ∀ (s0 s1 s2 : List Bool) (v : hs.tm.σ) (ex : Option Bool × Option Bool),
      ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 2)), (v, ex), itStk hs.tm empS s0 s1 s2⟩
        ⟨some (Sum.inr (Sum.inr 3)), (v, (none, none)), itStk hs.tm empS [] s1 (s0.reverse ++ s2)⟩
        (s0.length + 1) := by
    intro s0; induction s0 with
    | nil =>
      intro s1 s2 v ex; exact reaches_step (by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 2))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, it_upd_0, List.reverse_nil, List.nil_append]; rfl)
    | cons b bs ih =>
      intro s1 s2 v ex
      have hst : M.step ⟨some (Sum.inr (Sum.inr 2)), (v, ex), itStk hs.tm empS (b :: bs) s1 s2⟩ =
          some ⟨some (Sum.inr (Sum.inr 2)), (v, (some b, none)), itStk hs.tm empS bs s1 (b :: s2)⟩ := by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 2))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, List.head?_cons, List.tail_cons, Option.isSome_some,
          cond_true, Option.getD_some, it_upd_0, it_upd_2]; rfl
      have htot := reaches_trans (reaches_step hst) (ih s1 (b :: s2) v (some b, none))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have hp3 : ∀ (s2 s1 : List Bool) (t : List (hs.tm.Γ hs.tm.k₀)) (v : hs.tm.σ) (ex : Option Bool × Option Bool),
      ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 3)), (v, ex), itStk hs.tm (Function.update empS hs.tm.k₀ t) [] s1 s2⟩
        ⟨some (Sum.inl hs.tm.main), (hs.tm.initialState, (none, none)),
          itStk hs.tm (Function.update empS hs.tm.k₀ (s2.reverse.map hs.inputAlphabet.invFun ++ t)) [] s1 []⟩
        (s2.length + 1) := by
    intro s2; induction s2 with
    | nil =>
      intro s1 t v ex; exact reaches_step (by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 3))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, it_upd_2, List.reverse_nil, List.map_nil, List.nil_append]; rfl)
    | cons b bs ih =>
      intro s1 t v ex
      have hst : M.step ⟨some (Sum.inr (Sum.inr 3)), (v, ex), itStk hs.tm (Function.update empS hs.tm.k₀ t) [] s1 (b :: bs)⟩ =
          some ⟨some (Sum.inr (Sum.inr 3)), (v, (some b, none)),
            itStk hs.tm (Function.update empS hs.tm.k₀ (hs.inputAlphabet.invFun b :: t)) [] s1 bs⟩ := by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 3))) _ _) = _
        have hhd : itStk hs.tm (Function.update empS hs.tm.k₀ t) [] s1 bs (Sum.inl hs.tm.k₀) = t := by simp [itStk]
        simp only [M, iterTM, stepAux, itStk, List.head?_cons, List.tail_cons, Option.isSome_some,
          cond_true, Option.getD_some, it_upd_2, hhd, it_upd_inl, upd_upd, Function.update_self]; rfl
      have htot := reaches_trans (reaches_step hst) (ih s1 (hs.inputAlphabet.invFun b :: t) v (some b, none))
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have hp4 : ∀ (l : List (hs.tm.Γ hs.tm.k₁)) (s1 s2 : List Bool) (v : hs.tm.σ) (ex : Option Bool × Option Bool),
      ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 4)), (v, ex), itStk hs.tm (Function.update empS hs.tm.k₁ l) [] s1 s2⟩
        ⟨some (Sum.inr (Sum.inr 5)), (v, (none, none)), itStk hs.tm empS [] s1 ((l.map hs.outputAlphabet).reverse ++ s2)⟩
        (l.length + 1) := by
    intro l; induction l with
    | nil =>
      intro s1 s2 v ex; refine reaches_step ?_
      change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 4))) _ _) = _
      have hhd : itStk hs.tm (Function.update empS hs.tm.k₁ []) [] s1 s2 (Sum.inl hs.tm.k₁) = [] := by simp [itStk, empS]
      simp only [M, iterTM, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
        Option.isSome_none, cond_false, it_upd_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
      have hu1 : Function.update empS hs.tm.k₁ [] = empS := upd_emp_nil (Γ := hs.tm.Γ) hs.tm.k₁
      rw [hu1]; rfl
    | cons x xs ih =>
      intro s1 s2 v ex
      have hst : M.step ⟨some (Sum.inr (Sum.inr 4)), (v, ex), itStk hs.tm (Function.update empS hs.tm.k₁ (x :: xs)) [] s1 s2⟩ =
          some ⟨some (Sum.inr (Sum.inr 4)), (v, (some (hs.outputAlphabet x), none)),
            itStk hs.tm (Function.update empS hs.tm.k₁ xs) [] s1 (hs.outputAlphabet x :: s2)⟩ := by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 4))) _ _) = _
        have hhd : itStk hs.tm (Function.update empS hs.tm.k₁ (x :: xs)) [] s1 s2 (Sum.inl hs.tm.k₁) = x :: xs := by simp [itStk]
        simp only [M, iterTM, stepAux, itStk, List.head?_cons, List.tail_cons, Option.map_some,
          Option.isSome_some, cond_true, Option.getD_some, hhd, it_upd_inl, it_upd_2, upd_upd, Function.update_self]; rfl
      have htot := reaches_trans (reaches_step hst) (ih s1 (hs.outputAlphabet x :: s2) v (some (hs.outputAlphabet x), none))
      rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have hp5 : ∀ (s2 s0 s1 : List Bool) (v : hs.tm.σ) (ex : Option Bool × Option Bool),
      ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 5)), (v, ex), itStk hs.tm empS s0 s1 s2⟩
        ⟨some (if h : 0 < nK then Sum.inr (Sum.inl (e ⟨0, h⟩)) else Sum.inr (Sum.inr 1)),
          (v, (none, none)), itStk hs.tm empS (s2.reverse ++ s0) s1 []⟩
        (s2.length + 1) := by
    intro s2; induction s2 with
    | nil =>
      intro s0 s1 v ex; exact reaches_step (by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 5))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, it_upd_2, List.reverse_nil, List.nil_append]; rfl)
    | cons b bs ih =>
      intro s0 s1 v ex
      have hst : M.step ⟨some (Sum.inr (Sum.inr 5)), (v, ex), itStk hs.tm empS s0 s1 (b :: bs)⟩ =
          some ⟨some (Sum.inr (Sum.inr 5)), (v, (some b, none)), itStk hs.tm empS (b :: s0) s1 bs⟩ := by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 5))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, List.head?_cons, List.tail_cons, Option.isSome_some,
          cond_true, Option.getD_some, it_upd_2, it_upd_0]; rfl
      have htot := reaches_trans (reaches_step hst) (ih (b :: s0) s1 v (some b, none))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  -- Phase loop
  have hloop : ∀ (cnt : List Bool) (cur : List Bool) (v : hs.tm.σ) (ex : Option Bool × Option Bool),
      (∀ i ≤ cnt.length, (step^[i] cur).length ≤ B) →
      ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 1)), (v, ex), itStk hs.tm empS cur cnt []⟩
        ⟨none, (hs.tm.initialState, (none, none)), itStk hs.tm empS (step^[cnt.length] cur) [] []⟩
        (cnt.length * (1 + 2 * (B + 1) + hs.time.eval B +
          2 * (B + 1) + nK * (B + tmMaxPush hs.tm * hs.time.eval B + 1)) + 1) := by
    intro cnt; induction cnt with
    | nil =>
      intro cur v ex _
      refine reaches_mono (reaches_step ?_) (by simp)
      change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
      simp only [M, iterTM, stepAux, itStk, List.head?_nil, List.tail_nil, Option.isSome_none,
        cond_false, it_upd_1]; rfl
    | cons b bs ih =>
      intro cur v ex hbd
      have hcur_le : cur.length ≤ B := hbd 0 (Nat.zero_le _)
      have hnxt_le : (step cur).length ≤ B := hbd 1 (by simp)
      have hst1 : M.step ⟨some (Sum.inr (Sum.inr 1)), (v, ex), itStk hs.tm empS cur (b :: bs) []⟩ =
          some ⟨some (Sum.inr (Sum.inr 2)), (v, (some b, none)), itStk hs.tm empS cur bs []⟩ := by
        change some (@stepAux _ _ _ _ (itDec hs.tm) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
        simp only [M, iterTM, stepAux, itStk, List.head?_cons, List.tail_cons, Option.isSome_some,
          cond_true, it_upd_1]; rfl
      have h2 := hp2 cur bs [] v (some b, none); rw [List.append_nil] at h2
      have h3 := hp3 cur.reverse bs [] v (none, none)
      have hu0 : Function.update empS hs.tm.k₀ [] = empS := upd_emp_nil (Γ := hs.tm.Γ) hs.tm.k₀
      rw [hu0, List.reverse_reverse, List.append_nil] at h3
      have hSi : Function.update empS hs.tm.k₀ (List.map hs.inputAlphabet.invFun cur) =
          (initList hs.tm (List.map hs.inputAlphabet.invFun cur)).stk := by
        funext k; by_cases hk : k = hs.tm.k₀
        · subst hk; simp [Function.update, initList, empS]
        · simp [Function.update, initList, empS, hk]
      rw [hSi] at h3
      -- Run hs.tm on cur
      have ho := hs.outputsFun cur
      simp only [TM2OutputsInTime, Option.map_some] at ho
      let emb : hs.tm.Cfg → M.Cfg := fun cfg =>
        ⟨match cfg.l with | some l => some (Sum.inl l) | none => some (Sum.inr (Sum.inr 4)),
          (cfg.var, (none, none)), itStk hs.tm cfg.stk [] bs []⟩
      have hsim : ∀ t cfg,
          (flip bind hs.tm.step)^[t] (some cfg) =
            some (haltList hs.tm (List.map hs.outputAlphabet.invFun (step cur))) →
          (flip bind M.step)^[t] (some (emb cfg)) =
            some (emb (haltList hs.tm (List.map hs.outputAlphabet.invFun (step cur)))) := by
        intro t; induction t with
        | zero => intro cfg hcfg; simp at hcfg ⊢; subst hcfg; rfl
        | succ t iht =>
          intro cfg hcfg
          rw [Function.iterate_succ_apply] at hcfg ⊢
          change (flip bind hs.tm.step)^[t] (hs.tm.step cfg) = _ at hcfg
          change (flip bind M.step)^[t] (M.step (emb cfg)) = _
          cases cfg with | mk l v' S' => cases l with
            | none => change (flip bind hs.tm.step)^[t] none = _ at hcfg; rw [iter_bind_none] at hcfg; cases hcfg
            | some l₀ =>
              have hms : M.step (emb ⟨some l₀, v', S'⟩) =
                  some (emb (@stepAux hs.tm.K hs.tm.Γ hs.tm.Λ hs.tm.σ hs.tm.kDecidableEq (hs.tm.m l₀) v' S')) := by
                change some (@stepAux _ _ _ _ (itDec hs.tm) (liftIt hs.tm (hs.tm.m l₀)) (v', (none, none))
                  (itStk hs.tm S' [] bs [])) = _
                rw [liftIt_aux hs.tm (hs.tm.m l₀) v' (none, none) S' [] bs []]
                dsimp only [emb]
                cases (stepAux (hs.tm.m l₀) v' S') with | mk l' v'' S'' => cases l' <;> rfl
              rw [hms]; exact iht _ hcfg
      have hrun : ReachesT M.step
          (emb (initList hs.tm (List.map hs.inputAlphabet.invFun cur)))
          (emb (haltList hs.tm (List.map hs.outputAlphabet.invFun (step cur))))
          (hs.time.eval B) :=
        ⟨⟨⟨ho.steps, hsim ho.steps _ ho.evals_in_steps⟩,
          le_trans ho.steps_le_m (poly_eval_mono hs.time hcur_le)⟩⟩
      -- Note: all stacks after running hs.tm have length ≤ B + tmMaxPush * hs.time.eval B
      -- We only drained k1 to tmp; k1 is now empty, other stacks unchanged ≤ Kbd
      have hS_bd : ∀ k, ((haltList hs.tm (List.map hs.outputAlphabet.invFun (step cur))).stk k).length ≤
          B + tmMaxPush hs.tm * hs.time.eval B := by
        intro k
        have hlen := evals_len_le hs.tm ho.steps
          (initList hs.tm (List.map hs.inputAlphabet.invFun cur))
          (haltList hs.tm (List.map hs.outputAlphabet.invFun (step cur))) ho.evals_in_steps k
        have h0_le : ((initList hs.tm (List.map hs.inputAlphabet.invFun cur)).stk k).length ≤ cur.length := by
          simp only [initList]; split_ifs with hk
          · exact le_of_eq ((hlen_mpr hk (List.map hs.inputAlphabet.invFun cur)).trans (List.length_map _))
          · simp
        calc _ ≤ cur.length + ho.steps * tmMaxPush hs.tm := le_trans hlen (Nat.add_le_add_right h0_le _)
          _ ≤ B + hs.time.eval B * tmMaxPush hs.tm := Nat.add_le_add hcur_le (Nat.mul_le_mul_right _ (le_trans ho.steps_le_m (poly_eval_mono hs.time hcur_le)))
          _ = B + tmMaxPush hs.tm * hs.time.eval B := by ring
      have hSf : (haltList hs.tm (List.map hs.outputAlphabet.invFun (step cur))).stk =
          Function.update empS hs.tm.k₁ (List.map hs.outputAlphabet.invFun (step cur)) := by
        funext k; by_cases hk : k = hs.tm.k₁
        · subst hk; simp [Function.update, haltList, empS]
        · simp [Function.update, haltList, empS, hk]
      have h4 := hp4 (List.map hs.outputAlphabet.invFun (step cur)) bs [] hs.tm.initialState (none, none)
      have hmap : (List.map hs.outputAlphabet.invFun (step cur)).map hs.outputAlphabet = step cur := by simp [List.map_map]
      rw [hmap, List.append_nil, ← hSf] at h4
      have h5 := hp5 (step cur).reverse [] bs hs.tm.initialState (none, none)
      rw [List.reverse_reverse, List.append_nil] at h5
      obtain ⟨v1, hclr⟩ := hclear nK 0 (by omega) (Nat.zero_le _) empS (step cur) bs hs.tm.initialState (none, none)
        (B + tmMaxPush hs.tm * hs.time.eval B) (fun _ => by simp [empS]) (fun i hi => by omega) (fun _ => rfl)
      have hbd' : ∀ i ≤ bs.length, (step^[i] (step cur)).length ≤ B := by
        intro i hi
        have := hbd (i + 1) (by simp; omega)
        rwa [Function.iterate_succ_apply] at this
      have hrest := ih (step cur) v1 (none, none) hbd'
      have hiter_step := reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans (reaches_trans
        (reaches_step hst1) h2) h3) hrun) h4) h5) hclr
      have htot := reaches_trans hiter_step hrest
      simp only [List.length_cons, Function.iterate_succ_apply] at *
      refine reaches_mono htot ?_
      simp only [List.length_map, List.length_reverse, Nat.sub_zero, Nat.succ_mul]
      omega
  -- Combine init, hp0, hloop
  have hinit_eq : initList M (encPair c s) =
      ⟨some (Sum.inr (Sum.inr 0)), (hs.tm.initialState, (none, none)), itStk hs.tm empS (encPair c s) [] []⟩ := by
    simp only [initList]
    congr 1; funext x; cases x with
    | inl _ => simp [itStk, M, iterTM, empS]
    | inr i => fin_cases i <;> simp [itStk, M, iterTM]; rfl
  have hc0 := hp0 c s [] (none, none); rw [List.append_nil] at hc0
  have hbd_rev : ∀ i ≤ c.reverse.length, (step^[i] s).length ≤ B := by simpa using hb
  have hcl := hloop c.reverse s hs.tm.initialState (some false, some false) hbd_rev
  have hfin_eq : (⟨none, (hs.tm.initialState, (none, none)), itStk hs.tm empS (step^[c.length] s) [] []⟩ : M.Cfg) =
      haltList M (step^[c.length] s) := by
    simp only [haltList]
    congr 1; funext x; cases x with
    | inl _ => simp [itStk, M, iterTM, empS]
    | inr i => fin_cases i <;> simp [itStk, M, iterTM]; rfl
  rw [hinit_eq, ← hfin_eq]
  have htot := reaches_trans hc0 (by simpa [List.length_reverse] using hcl)
  exact reaches_mono htot (by omega)

lemma poly_comp_reaches {f₁ g : List Bool → List Bool} (hf₁ : PolyTimeFun f₁)
    (tm₂ : FinTM2) (fin₂ : ∀ k, Finite (tm₂.Γ k))
    (e0 : tm₂.Γ tm₂.k₀ ≃ Bool) (e1 : tm₂.Γ tm₂.k₁ ≃ Bool)
    (q₂ : Polynomial ℕ)
    (hrun : ∀ a : List Bool,
      ReachesT tm₂.step
        (initList tm₂ (List.map e0.invFun (f₁ a)))
        (haltList tm₂ (List.map e1.invFun (g a)))
        (q₂.eval a.length)) :
    PolyTimeFun g := by
  obtain ⟨h₁, fin₁⟩ := hf₁
  let M : FinTM2 :=
    { K := binK h₁.tm tm₂
      kDecidableEq := binDec h₁.tm tm₂
      kFin := by letI := h₁.tm.kFin; letI := tm₂.kFin; unfold binK; infer_instance
      k₀ := Sum.inl h₁.tm.k₀
      k₁ := Sum.inr (Sum.inl tm₂.k₁)
      Γ := binΓ h₁.tm tm₂
      Λ := h₁.tm.Λ ⊕ tm₂.Λ ⊕ Fin 2
      main := Sum.inl h₁.tm.main
      ΛFin := by letI := h₁.tm.ΛFin; letI := tm₂.ΛFin; infer_instance
      σ := binσ h₁.tm tm₂
      initialState := ((h₁.tm.initialState, tm₂.initialState), (none, false))
      σFin := by letI := h₁.tm.σFin; letI := tm₂.σFin; unfold binσ; infer_instance
      Γk₀Fin := h₁.tm.Γk₀Fin
      m
        | Sum.inl l₁ => liftBin₁ h₁.tm tm₂ (0 : Fin 2) (h₁.tm.m l₁)
        | Sum.inr (Sum.inl l₂) => liftBin₂ h₁.tm tm₂ none (tm₂.m l₂)
        | Sum.inr (Sum.inr 0) =>
          pop (Sum.inl h₁.tm.k₁) (fun v o => (v.1, (o.map h₁.outputAlphabet, v.2.2)))
            (branch (fun v => v.2.1.isSome)
              (push (Sum.inr (Sum.inr 0)) (fun v => v.2.1.getD false) (goto (fun _ => Sum.inr (Sum.inr 0))))
              (goto (fun _ => Sum.inr (Sum.inr 1))))
        | Sum.inr (Sum.inr 1) =>
          pop (Sum.inr (Sum.inr 0)) (fun v o => (v.1, (o, v.2.2)))
            (branch (fun v => v.2.1.isSome)
              (push (Sum.inr (Sum.inl tm₂.k₀)) (fun v => e0.invFun (v.2.1.getD false))
                (goto (fun _ => Sum.inr (Sum.inr 1))))
              (load (fun _ => ((h₁.tm.initialState, tm₂.initialState), (none, false)))
                (goto (fun _ => Sum.inr (Sum.inl tm₂.main))))) }
  let pMid : Polynomial ℕ := Polynomial.X + Polynomial.C (tmMaxPush h₁.tm) * h₁.time
  refine ⟨⟨⟨M, h₁.inputAlphabet, e1⟩, h₁.time + (pMid + 1) + (pMid + 1) + q₂, fun a => Classical.choice ?_⟩, ?_⟩
  · letI := h₁.tm.kDecidableEq
    letI := tm₂.kDecidableEq
    letI := M.kDecidableEq
    have ho₁ := h₁.outputsFun a
    obtain ⟨ho₂⟩ := hrun a
    simp only [TM2OutputsInTime, Option.map_some] at ho₁ ⊢
    let emp₁ : ∀ k, List (h₁.tm.Γ k) := fun _ => []
    let emp₂ : ∀ k, List (tm₂.Γ k) := fun _ => []
    have hmid_len : (f₁ a).length ≤ pMid.eval a.length := by
      simpa [pMid, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
        using out_len_le h₁ a
    let emb₁ : h₁.tm.Cfg → M.Cfg := fun c =>
      ⟨match c.l with | some l₁ => some (Sum.inl l₁) | none => some (Sum.inr (Sum.inr 0)),
       ((c.var, tm₂.initialState), (none, false)), binStk h₁.tm tm₂ c.stk emp₂ [] []⟩
    have hsim₁ : ∀ s c,
        (flip bind h₁.tm.step)^[s] (some c) = some (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))) →
        (flip bind M.step)^[s] (some (emb₁ c)) = some (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) := by
      intro s; induction s with
      | zero => intro c hc; simp at hc ⊢; subst hc; rfl
      | succ s ih =>
        intro c hc; rw [Function.iterate_succ_apply] at hc ⊢
        change (flip bind h₁.tm.step)^[s] (h₁.tm.step c) = _ at hc
        change (flip bind M.step)^[s] (M.step (emb₁ c)) = _
        cases c with | mk l v S => cases l with
          | none => change (flip bind h₁.tm.step)^[s] none = _ at hc; rw [iter_bind_none] at hc; cases hc
          | some l₁ =>
            have hs : M.step (emb₁ ⟨some l₁, v, S⟩) =
                some (emb₁ (@stepAux h₁.tm.K h₁.tm.Γ h₁.tm.Λ h₁.tm.σ h₁.tm.kDecidableEq (h₁.tm.m l₁) v S)) := by
              change some (@stepAux _ _ _ _ (binDec h₁.tm tm₂) (liftBin₁ h₁.tm tm₂ (0 : Fin 2) (h₁.tm.m l₁))
                ((v, tm₂.initialState), (none, false)) (binStk h₁.tm tm₂ S emp₂ [] [])) = _
              rw [liftBin₁_aux h₁.tm tm₂ (0 : Fin 2) (h₁.tm.m l₁) v tm₂.initialState (none, false) S emp₂ [] []]
              dsimp only [emb₁]; cases (stepAux (h₁.tm.m l₁) v S) with | mk l' v' S' => cases l' <;> rfl
            rw [hs]; exact ih _ hc
    have hinit_eq : initList M (List.map h₁.inputAlphabet.invFun a) =
        emb₁ (initList h₁.tm (List.map h₁.inputAlphabet.invFun a)) := by
      simp only [initList, emb₁]; congr 1; funext x
      cases x with
      | inl k =>
        dsimp only [binStk, M]; by_cases hk : k = h₁.tm.k₀
        · subst hk; simp only [↓reduceDIte]
        · simp only [hk, show (Sum.inl k : binK h₁.tm tm₂) ≠ Sum.inl h₁.tm.k₀ from fun e => hk (Sum.inl.inj e), ↓reduceDIte]
      | inr x' => cases x' with
        | inl _ => simp [binStk, M, emp₂]
        | inr i => fin_cases i <;> simp [binStk, M]
    have hp1 : ReachesT M.step (initList M (List.map h₁.inputAlphabet.invFun a))
        (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a)))) (h₁.time.eval a.length) :=
      ⟨⟨⟨ho₁.steps, by rw [hinit_eq]; exact hsim₁ ho₁.steps _ ho₁.evals_in_steps⟩, ho₁.steps_le_m⟩⟩
    have hdrain₀ : ∀ (s : List (h₁.tm.Γ h₁.tm.k₁)) (tmp : List Bool) (v₁ : h₁.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 0)), ((v₁, tm₂.initialState), (o, false)),
            binStk h₁.tm tm₂ (Function.update emp₁ h₁.tm.k₁ s) emp₂ tmp []⟩
          ⟨some (Sum.inr (Sum.inr 1)), ((v₁, tm₂.initialState), (none, false)),
            binStk h₁.tm tm₂ emp₁ emp₂ ((s.map h₁.outputAlphabet).reverse ++ tmp) []⟩ (s.length + 1) := by
      intro s; induction s with
      | nil =>
        intro tmp v₁ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm tm₂) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
        have hhd : binStk h₁.tm tm₂ (Function.update emp₁ h₁.tm.k₁ []) emp₂ tmp [] (Sum.inl h₁.tm.k₁) = [] := by simp [binStk, emp₁]
        simp only [M, stepAux, hhd, List.head?_nil, List.tail_nil, Option.map_none,
          Option.isSome_none, cond_false, bin_upd_inl, upd_upd, List.map_nil, List.reverse_nil, List.nil_append]
        have hu1 : Function.update emp₁ h₁.tm.k₁ [] = emp₁ := upd_emp_nil (Γ := h₁.tm.Γ) h₁.tm.k₁
        rw [hu1]; rfl
      | cons x xs ih =>
        intro tmp v₁ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 0)), ((v₁, tm₂.initialState), (o, false)),
              binStk h₁.tm tm₂ (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ tmp []⟩ =
            some ⟨some (Sum.inr (Sum.inr 0)), ((v₁, tm₂.initialState), (some (h₁.outputAlphabet x), false)),
              binStk h₁.tm tm₂ (Function.update emp₁ h₁.tm.k₁ xs) emp₂ (h₁.outputAlphabet x :: tmp) []⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm tm₂) (M.m (Sum.inr (Sum.inr 0))) _ _) = _
          have hhd : binStk h₁.tm tm₂ (Function.update emp₁ h₁.tm.k₁ (x :: xs)) emp₂ tmp [] (Sum.inl h₁.tm.k₁) = x :: xs := by simp [binStk]
          simp only [M, stepAux, hhd, List.head?_cons, List.tail_cons, Option.map_some,
            Option.isSome_some, cond_true, Option.getD_some, bin_upd_inl, bin_upd_0, upd_upd]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (h₁.outputAlphabet x :: tmp) v₁ (some (h₁.outputAlphabet x)))
        rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    have hdrain₁ : ∀ (tmp : List Bool) (s₂ : List (tm₂.Γ tm₂.k₀)) (v₁ : h₁.tm.σ) (o : Option Bool),
        ReachesT M.step
          ⟨some (Sum.inr (Sum.inr 1)), ((v₁, tm₂.initialState), (o, false)),
            binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ s₂) tmp []⟩
          ⟨some (Sum.inr (Sum.inl tm₂.main)), ((h₁.tm.initialState, tm₂.initialState), (none, false)),
            binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ (tmp.reverse.map e0.invFun ++ s₂)) [] []⟩ (tmp.length + 1) := by
      intro tmp; induction tmp with
      | nil =>
        intro s₂ v₁ o; refine reaches_step ?_
        change some (@stepAux _ _ _ _ (binDec h₁.tm tm₂) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
        have hhd : binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ s₂) [] [] (Sum.inr (Sum.inr 0)) = [] := rfl
        simp only [M, stepAux, hhd, List.head?_nil, List.tail_nil, Option.isSome_none,
          cond_false, bin_upd_0, List.reverse_nil, List.map_nil, List.nil_append]; rfl
      | cons b bs ih =>
        intro s₂ v₁ o
        have hs : M.step ⟨some (Sum.inr (Sum.inr 1)), ((v₁, tm₂.initialState), (o, false)),
              binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ s₂) (b :: bs) []⟩ =
            some ⟨some (Sum.inr (Sum.inr 1)), ((v₁, tm₂.initialState), (some b, false)),
              binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ (e0.invFun b :: s₂)) bs []⟩ := by
          change some (@stepAux _ _ _ _ (binDec h₁.tm tm₂) (M.m (Sum.inr (Sum.inr 1))) _ _) = _
          have hhd : binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ s₂) (b :: bs) [] (Sum.inr (Sum.inr 0)) = b :: bs := rfl
          have hhd2 : binStk h₁.tm tm₂ emp₁ (Function.update emp₂ tm₂.k₀ s₂) bs [] (Sum.inr (Sum.inl tm₂.k₀)) = s₂ := by simp [binStk]
          simp only [M, stepAux, hhd, List.head?_cons, List.tail_cons, Option.isSome_some,
            cond_true, Option.getD_some, bin_upd_0, hhd2, bin_upd_inr_inl, upd_upd]; rfl
        have htot := reaches_trans (reaches_step hs) (ih (e0.invFun b :: s₂) v₁ (some b))
        rw [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
        exact reaches_mono htot (by simp [List.length_cons]; omega)
    let emb₂ : tm₂.Cfg → M.Cfg := fun c =>
      ⟨match c.l with | some l₂ => some (Sum.inr (Sum.inl l₂)) | none => none,
       ((h₁.tm.initialState, c.var), (none, false)), binStk h₁.tm tm₂ emp₁ c.stk [] []⟩
    have hsim₂ : ∀ s c,
        (flip bind tm₂.step)^[s] (some c) = some (haltList tm₂ (List.map e1.invFun (g a))) →
        (flip bind M.step)^[s] (some (emb₂ c)) = some (emb₂ (haltList tm₂ (List.map e1.invFun (g a)))) := by
      intro s; induction s with
      | zero => intro c hc; simp at hc ⊢; subst hc; rfl
      | succ s ih =>
        intro c hc; rw [Function.iterate_succ_apply] at hc ⊢
        change (flip bind tm₂.step)^[s] (tm₂.step c) = _ at hc
        change (flip bind M.step)^[s] (M.step (emb₂ c)) = _
        cases c with | mk l v S => cases l with
          | none => change (flip bind tm₂.step)^[s] none = _ at hc; rw [iter_bind_none] at hc; cases hc
          | some l₂ =>
            have hs : M.step (emb₂ ⟨some l₂, v, S⟩) =
                some (emb₂ (@stepAux tm₂.K tm₂.Γ tm₂.Λ tm₂.σ tm₂.kDecidableEq (tm₂.m l₂) v S)) := by
              change some (@stepAux _ _ _ _ (binDec h₁.tm tm₂) (liftBin₂ h₁.tm tm₂ none (tm₂.m l₂))
                ((h₁.tm.initialState, v), (none, false)) (binStk h₁.tm tm₂ emp₁ S [] [])) = _
              rw [liftBin₂_aux h₁.tm tm₂ none (tm₂.m l₂) h₁.tm.initialState v (none, false) emp₁ S [] []]
              dsimp only [emb₂]; cases (stepAux (tm₂.m l₂) v S) with | mk l' v' S' => cases l' <;> rfl
            rw [hs]; exact ih _ hc
    have hS1f_eq : (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))).stk =
        Function.update emp₁ h₁.tm.k₁ (List.map h₁.outputAlphabet.invFun (f₁ a)) := by
      funext k; by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [Function.update, haltList, emp₁]
      · simp [Function.update, haltList, emp₁, hk]
    have hS2i_eq : Function.update emp₂ tm₂.k₀ (List.map e0.invFun (f₁ a)) =
        (initList tm₂ (List.map e0.invFun (f₁ a))).stk := by
      funext k; by_cases hk : k = tm₂.k₀
      · subst hk; simp [Function.update, initList, emp₂]
      · simp [Function.update, initList, emp₂, hk]
    have hp0 := hdrain₀ (List.map h₁.outputAlphabet.invFun (f₁ a)) [] h₁.tm.initialState none
    have hmap1 : (List.map h₁.outputAlphabet.invFun (f₁ a)).map h₁.outputAlphabet = f₁ a := by simp [List.map_map]
    rw [hmap1, List.append_nil] at hp0
    have hp0' := reaches_mono hp0 (by simp only [List.length_map]; exact Nat.add_le_add_right hmid_len 1)
    have hp0'' : ReachesT M.step (emb₁ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))))
        ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, tm₂.initialState), (none, false)),
          binStk h₁.tm tm₂ emp₁ emp₂ (f₁ a).reverse []⟩ (pMid.eval a.length + 1) := by
      show ReachesT M.step ⟨some (Sum.inr (Sum.inr 0)), ((h₁.tm.initialState, tm₂.initialState), (none, false)),
        binStk h₁.tm tm₂ (haltList h₁.tm (List.map h₁.outputAlphabet.invFun (f₁ a))).stk emp₂ [] []⟩ _ _
      rw [hS1f_eq]; exact hp0'
    have hp_d1 := hdrain₁ (f₁ a).reverse [] h₁.tm.initialState none
    have hu2 := upd_emp_nil (Γ := tm₂.Γ) tm₂.k₀
    change ReachesT M.step _ ⟨some (Sum.inr (Sum.inl tm₂.main)), ((h₁.tm.initialState, tm₂.initialState), (none, false)),
      binStk h₁.tm tm₂ emp₁ (Function.update (fun k' => []) tm₂.k₀ _) [] []⟩ _ at hp_d1
    rw [List.reverse_reverse, List.append_nil, hu2] at hp_d1
    have hp_d1' := reaches_mono hp_d1 (by simp only [List.length_reverse]; exact Nat.add_le_add_right hmid_len 1)
    have hp_d1'' : ReachesT M.step
        ⟨some (Sum.inr (Sum.inr 1)), ((h₁.tm.initialState, tm₂.initialState), (none, false)),
          binStk h₁.tm tm₂ emp₁ emp₂ (f₁ a).reverse []⟩
        (emb₂ (initList tm₂ (List.map e0.invFun (f₁ a)))) (pMid.eval a.length + 1) := by
      dsimp only [emb₂]; rw [← hS2i_eq]; exact hp_d1'
    have hp2 : ReachesT M.step (emb₂ (initList tm₂ (List.map e0.invFun (f₁ a))))
        (emb₂ (haltList tm₂ (List.map e1.invFun (g a)))) (q₂.eval a.length) :=
      ⟨⟨⟨ho₂.steps, hsim₂ ho₂.steps _ ho₂.evals_in_steps⟩, ho₂.steps_le_m⟩⟩
    have hhalt_eq : emb₂ (haltList tm₂ (List.map e1.invFun (g a))) = haltList M (List.map e1.invFun (g a)) := by
      simp only [emb₂, haltList]; congr 1; funext x
      cases x with
      | inl _ => simp [binStk, emp₁, M]
      | inr x' => cases x' with
        | inl k =>
          dsimp only [binStk, M]; by_cases hk : k = tm₂.k₁
          · subst hk; simp only [↓reduceDIte]
          · simp only [hk, show (Sum.inr (Sum.inl k) : binK h₁.tm tm₂) ≠ Sum.inr (Sum.inl tm₂.k₁) from
              fun e => hk (Sum.inl.inj (Sum.inr.inj e)), ↓reduceDIte]
        | inr i => fin_cases i <;> simp [binStk, M]
    have hchain := reaches_trans (reaches_trans (reaches_trans hp1 hp0'') hp_d1'') hp2
    rw [hhalt_eq] at hchain
    exact reaches_mono hchain (by simp [Polynomial.eval_add, Polynomial.eval_one])
  · intro k; cases k with
    | inl k => exact fin₁ k
    | inr x => cases x with
      | inl k => exact fin₂ k
      | inr _ => exact inferInstanceAs (Finite Bool)

lemma poly_iter {step cList init : List Bool → List Bool}
    (hstep : PolyTimeFun step) (hc : PolyTimeFun cList) (hi : PolyTimeFun init)
    (B : Polynomial ℕ)
    (hb : ∀ x i, i ≤ (cList x).length → (step^[i] (init x)).length ≤ B.eval x.length) :
    PolyTimeFun (fun x => step^[(cList x).length] (init x)) := by
  obtain ⟨hs, finS⟩ := hstep
  obtain ⟨pC, hpC⟩ := poly_out_bound hc
  letI := hs.tm.kFin
  let nK := Fintype.card hs.tm.K
  let e : Fin nK ≃ hs.tm.K := (Fintype.equivFin hs.tm.K).symm
  let q₂ : Polynomial ℕ :=
    (pC + 1) + pC * (1 + 2 * (B + 1) + hs.time.comp B +
      2 * (B + 1) + Polynomial.C nK * (B + Polynomial.C (tmMaxPush hs.tm) * hs.time.comp B + 1)) + 1
  refine poly_comp_reaches (poly_pair hc hi) (iterTM hs e) ?_ (Equiv.refl Bool) (Equiv.refl Bool) q₂ ?_
  · intro k; cases k with
    | inl k => exact finS k
    | inr _ => exact inferInstanceAs (Finite Bool)
  · intro a
    have hr := iterTM_reaches hs e (cList a) (init a) (B.eval a.length) (hb a)
    refine reaches_mono (by
      change ReachesT (iterTM hs e).step
        (initList (iterTM hs e) (List.map (Equiv.refl Bool).invFun (encPair (cList a) (init a))))
        (haltList (iterTM hs e) (List.map (Equiv.refl Bool).invFun (step^[(cList a).length] (init a)))) _
      have hl : List.map (Equiv.refl Bool).invFun (encPair (cList a) (init a)) = encPair (cList a) (init a) := List.map_id _
      have hr' : List.map (Equiv.refl Bool).invFun (step^[(cList a).length] (init a)) = step^[(cList a).length] (init a) := List.map_id _
      exact (hl ▸ hr' ▸ hr)) ?_
    have hcl := hpC a
    simp only [q₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hcl 1) (Nat.mul_le_mul_right _ hcl)) 1

end Iter


-- === sec1c_prims.lean ===

open Computability Turing Turing.TM2 Turing.TM2.Stmt StateTransition


/-! ### Helper: 3-stack `Bool` `FinTM2` builder -/

abbrev BStmt (Λ : Type) := Stmt (fun _ : Fin 3 => Bool) Λ (Option Bool × Option Bool)

def bStk (s0 s1 s2 : List Bool) : Fin 3 → List Bool
  | 0 => s0
  | 1 => s1
  | 2 => s2

@[simp] lemma bStk_0 (s0 s1 s2 : List Bool) : bStk s0 s1 s2 0 = s0 := rfl
@[simp] lemma bStk_1 (s0 s1 s2 : List Bool) : bStk s0 s1 s2 1 = s1 := rfl
@[simp] lemma bStk_2 (s0 s1 s2 : List Bool) : bStk s0 s1 s2 2 = s2 := rfl

lemma b_upd_0 (s0 s1 s2 v : List Bool) : Function.update (bStk s0 s1 s2) 0 v = bStk v s1 s2 := by
  funext i; fin_cases i <;> simp [Function.update, bStk]
lemma b_upd_1 (s0 s1 s2 v : List Bool) : Function.update (bStk s0 s1 s2) 1 v = bStk s0 v s2 := by
  funext i; fin_cases i <;> simp [Function.update, bStk]
lemma b_upd_2 (s0 s1 s2 v : List Bool) : Function.update (bStk s0 s1 s2) 2 v = bStk s0 s1 v := by
  funext i; fin_cases i <;> simp [Function.update, bStk]

abbrev mkBTM (Λ : Type) [Fintype Λ] (main : Λ) (m : Λ → BStmt Λ) : FinTM2 where
  K := Fin 3
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := 0
  k₁ := 0
  Γ := fun _ => Bool
  Λ := Λ
  main := main
  ΛFin := inferInstance
  σ := Option Bool × Option Bool
  initialState := (none, none)
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := m

private lemma mkBTM_step {Λ : Type} [Fintype Λ] (main : Λ) (m : Λ → BStmt Λ)
    (l : Λ) (v : Option Bool × Option Bool) (s : Fin 3 → List Bool) :
    (mkBTM Λ main m).step ⟨some l, v, s⟩ = some (stepAux (m l) v s) := rfl

lemma poly_of_bTM {Λ : Type} [Fintype Λ] (main : Λ) (m : Λ → BStmt Λ)
    (g : List Bool → List Bool) (p : Polynomial ℕ)
    (h : ∀ a : List Bool,
      ReachesT (mkBTM Λ main m).step
        ⟨some main, (none, none), bStk a [] []⟩
        ⟨none, (none, none), bStk (g a) [] []⟩
        (p.eval a.length)) :
    PolyTimeFun g := by
  let M := mkBTM Λ main m
  refine ⟨⟨⟨M, Equiv.refl Bool, Equiv.refl Bool⟩, p, fun a => Classical.choice ?_⟩, ?_⟩
  · have hr := h a
    have h1 : initList M a = ⟨some main, (none, none), bStk a [] []⟩ := by
      simp only [initList]
      congr 1; funext (i : Fin 3); fin_cases i <;> rfl
    have h2 : (⟨none, (none, none), bStk (g a) [] []⟩ : M.Cfg) = haltList M (g a) := by
      simp only [haltList]
      congr 1; funext (i : Fin 3); fin_cases i <;> rfl
    change Nonempty (EvalsToInTime M.step (initList M (List.map id a)) (some (haltList M (List.map id (g a)))) (p.eval a.length))
    have hm1 : List.map (id : Bool → Bool) a = a := List.map_id a
    have hm2 : List.map (id : Bool → Bool) (g a) = g a := List.map_id (g a)
    rw [hm1, hm2, h1, ← h2]
    exact hr
  · intro _; exact inferInstanceAs (Finite Bool)

/-! ### Part 1.6: Pure specs of primitive operations -/

def decFstAux : List Bool → List Bool → List Bool
  | true :: b :: rest, acc => decFstAux rest (b :: acc)
  | _, acc => acc.reverse

def decFst (x : List Bool) : List Bool := decFstAux x []

def decSnd : List Bool → List Bool
  | true :: _ :: rest => decSnd rest
  | false :: _ :: rest => rest
  | _ => []

def decAppendAux : List Bool → List Bool → List Bool
  | true :: b :: rest, acc => decAppendAux rest (b :: acc)
  | false :: _ :: rest, acc => acc.reverse ++ rest
  | _, acc => acc.reverse

def decAppend (x : List Bool) : List Bool := decAppendAux x []

def decLenLeAux : List Bool → List Bool → Bool
  | true :: b :: rest, acc => decLenLeAux rest (b :: acc)
  | false :: _ :: rest, acc => decide (rest.length ≤ acc.length)
  | _, acc => decide (0 ≤ acc.length)

def decLenLe (x : List Bool) : List Bool := [decLenLeAux x []]

lemma decFstAux_encPair (a b acc : List Bool) :
    decFstAux (encPair a b) acc = acc.reverse ++ a := by
  induction a generalizing acc with
  | nil => simp [encPair, encSelf_nil, decFstAux]
  | cons x xs ih =>
    simp only [encPair, encSelf_cons, List.cons_append, decFstAux]
    have := ih (x :: acc)
    simp only [encPair, List.reverse_cons, List.append_assoc, List.singleton_append] at this
    exact this

@[simp] lemma decFst_encPair (a b : List Bool) : decFst (encPair a b) = a := by
  simpa [decFst] using decFstAux_encPair a b []

@[simp] lemma decSnd_encPair (a b : List Bool) : decSnd (encPair a b) = b := by
  induction a with
  | nil => simp [encPair, encSelf_nil, decSnd]
  | cons x xs ih => simpa [encPair, encSelf_cons, List.cons_append, decSnd] using ih

lemma decAppendAux_encPair (a b acc : List Bool) :
    decAppendAux (encPair a b) acc = acc.reverse ++ a ++ b := by
  induction a generalizing acc with
  | nil => simp [encPair, encSelf_nil, decAppendAux]
  | cons x xs ih =>
    simp only [encPair, encSelf_cons, List.cons_append, decAppendAux]
    have := ih (x :: acc)
    simp only [encPair, List.reverse_cons, List.append_assoc, List.singleton_append] at this
    simpa [List.append_assoc] using this

@[simp] lemma decAppend_encPair (a b : List Bool) : decAppend (encPair a b) = a ++ b := by
  simpa [decAppend] using decAppendAux_encPair a b []

lemma decLenLeAux_encPair (c y acc : List Bool) :
    decLenLeAux (encPair c y) acc = decide (y.length ≤ c.length + acc.length) := by
  induction c generalizing acc with
  | nil => simp [encPair, encSelf_nil, decLenLeAux]
  | cons b bs ih =>
    simp only [encPair, encSelf_cons, List.cons_append, decLenLeAux]
    have := ih (b :: acc)
    simp only [encPair, List.length_cons] at this
    rw [this]; congr 1; apply propext; simp only [List.length_cons]; omega

@[simp] lemma decLenLe_encPair (c y : List Bool) :
    decLenLe (encPair c y) = [decide (y.length ≤ c.length)] := by
  simp [decLenLe, decLenLeAux_encPair]

/-! ### Part 1.7: `PolyTimeFun` proofs for the 12 primitives -/

lemma poly_id : PolyTimeFun id :=
  poly_of_bTM () (fun _ => halt) id 1 fun a =>
    reaches_mono (reaches_step (show (mkBTM Unit () (fun _ => halt)).step ⟨some (), (none, none), bStk a [] []⟩ =
      some ⟨none, (none, none), bStk a [] []⟩ from rfl)) (by simp)

lemma poly_cons (b : Bool) : PolyTimeFun (fun x => b :: x) :=
  poly_of_bTM () (fun _ => push 0 (fun _ => b) halt) (fun x => b :: x) 1 fun a =>
    reaches_mono (reaches_step (by
      rw [mkBTM_step]; simp [stepAux, b_upd_0]; rfl)) (by simp)

lemma poly_tail : PolyTimeFun List.tail :=
  poly_of_bTM () (fun _ => pop 0 (fun _ _ => (none, none)) halt) List.tail 1 fun a =>
    reaches_mono (reaches_step (by
      rw [mkBTM_step]; simp [stepAux, b_upd_0]; rfl)) (by simp)

lemma poly_isEmpty : PolyTimeFun (fun x => [x.isEmpty]) := by
  let m : Fin 2 → BStmt (Fin 2)
    | 0 => peek 0 (fun _ o => (o, none)) (goto (fun _ => 1))
    | 1 => pop 0 (fun v o => (v.1, o))
        (branch (fun v => v.2.isSome) (goto (fun _ => 1))
          (push 0 (fun v => v.1.isNone) (load (fun _ => (none, none)) halt)))
  refine poly_of_bTM (0 : Fin 2) m (fun x => [x.isEmpty]) (Polynomial.X + 2) fun a => ?_
  let M := mkBTM (Fin 2) 0 m
  have hs0 : M.step ⟨some 0, (none, none), bStk a [] []⟩ = some ⟨some 1, (a.head?, none), bStk a [] []⟩ := by
    rw [mkBTM_step]; simp [m, stepAux]; rfl
  have hclr : ∀ (s : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 1, (a.head?, o), bStk s [] []⟩ ⟨none, (none, none), bStk [a.isEmpty] [] []⟩ (s.length + 1) := by
    intro s; induction s with
    | nil =>
      intro o; refine reaches_step ?_
      rw [mkBTM_step]
      have hi : a.head?.isNone = a.isEmpty := by cases a <;> rfl
      simp [m, stepAux, b_upd_0, hi]; rfl
    | cons b bs ih =>
      intro o
      have hs : M.step ⟨some 1, (a.head?, o), bStk (b :: bs) [] []⟩ = some ⟨some 1, (a.head?, some b), bStk bs [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some b))) (by simp; omega)
  exact reaches_mono (reaches_trans (reaches_step hs0) (hclr a none)) (by simp [Polynomial.eval_add, Polynomial.eval_X]; omega)

lemma poly_headTrue : PolyTimeFun (fun x => [x.head? == some true]) := by
  let m : Fin 2 → BStmt (Fin 2)
    | 0 => peek 0 (fun _ o => (o, none)) (goto (fun _ => 1))
    | 1 => pop 0 (fun v o => (v.1, o))
        (branch (fun v => v.2.isSome) (goto (fun _ => 1))
          (push 0 (fun v => v.1 == some true) (load (fun _ => (none, none)) halt)))
  refine poly_of_bTM (0 : Fin 2) m (fun x => [x.head? == some true]) (Polynomial.X + 2) fun a => ?_
  let M := mkBTM (Fin 2) 0 m
  have hs0 : M.step ⟨some 0, (none, none), bStk a [] []⟩ = some ⟨some 1, (a.head?, none), bStk a [] []⟩ := by
    rw [mkBTM_step]; simp [m, stepAux]; rfl
  have hclr : ∀ (s : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 1, (a.head?, o), bStk s [] []⟩ ⟨none, (none, none), bStk [a.head? == some true] [] []⟩ (s.length + 1) := by
    intro s; induction s with
    | nil =>
      intro o; refine reaches_step ?_
      rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
    | cons b bs ih =>
      intro o
      have hs : M.step ⟨some 1, (a.head?, o), bStk (b :: bs) [] []⟩ = some ⟨some 1, (a.head?, some b), bStk bs [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some b))) (by simp; omega)
  exact reaches_mono (reaches_trans (reaches_step hs0) (hclr a none)) (by simp [Polynomial.eval_add, Polynomial.eval_X]; omega)

private def pushListStmt (c : List Bool) : BStmt Unit :=
  c.foldr (fun b q => push 0 (fun _ => b) q) halt

private lemma pushListStmt_aux (c s0 s1 s2 : List Bool) (v : Option Bool × Option Bool) :
    stepAux (pushListStmt c) v (bStk s0 s1 s2) = ⟨none, v, bStk (c.reverse ++ s0) s1 s2⟩ := by
  induction c generalizing s0 with
  | nil => simp [pushListStmt, stepAux]
  | cons b bs ih =>
    simp only [pushListStmt, List.foldr_cons, stepAux, bStk_0, b_upd_0]
    change stepAux (pushListStmt bs) v (bStk (b :: s0) s1 s2) = _
    rw [ih (b :: s0)]
    simp [List.reverse_cons, List.append_assoc]

lemma poly_const (c : List Bool) : PolyTimeFun (fun _ => c) := by
  let m : Unit → BStmt Unit := fun _ =>
    pop 0 (fun _ o => (o, none))
      (branch (fun v => v.1.isSome) (goto (fun _ => ())) (pushListStmt c.reverse))
  refine poly_of_bTM () m (fun _ => c) (Polynomial.X + 1) fun a => ?_
  let M := mkBTM Unit () m
  have hclr : ∀ (s : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some (), (o, none), bStk s [] []⟩ ⟨none, (none, none), bStk c [] []⟩ (s.length + 1) := by
    intro s; induction s with
    | nil =>
      intro o; refine reaches_step ?_
      rw [mkBTM_step]
      simp only [m, stepAux, bStk_0, List.head?_nil, List.tail_nil, b_upd_0, Option.isSome_none, cond_false]
      rw [pushListStmt_aux]; simp; rfl
    | cons b bs ih =>
      intro o
      have hs : M.step ⟨some (), (o, none), bStk (b :: bs) [] []⟩ = some ⟨some (), (some b, none), bStk bs [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some b))) (by simp; omega)
  exact reaches_mono (hclr a none) (by simp [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one])

lemma poly_rev : PolyTimeFun List.reverse := by
  let m : Fin 3 → BStmt (Fin 3)
    | 0 => pop 0 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (push 1 (fun v => v.1.getD false) (goto (fun _ => 0))) (goto (fun _ => 1)))
    | 1 => pop 1 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (push 2 (fun v => v.1.getD false) (goto (fun _ => 1))) (goto (fun _ => 2)))
    | 2 => pop 2 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (push 0 (fun v => v.1.getD false) (goto (fun _ => 2))) halt)
  refine poly_of_bTM (0 : Fin 3) m List.reverse (3 * Polynomial.X + 3) fun a => ?_
  let M := mkBTM (Fin 3) 0 m
  have h0 : ∀ (s0 s1 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 0, (o, none), bStk s0 s1 []⟩ ⟨some 1, (none, none), bStk [] (s0.reverse ++ s1) []⟩ (s0.length + 1) := by
    intro s0; induction s0 with
    | nil => intro s1 o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl)
    | cons b bs ih =>
      intro s1 o
      have hs : M.step ⟨some 0, (o, none), bStk (b :: bs) s1 []⟩ = some ⟨some 0, (some b, none), bStk bs (b :: s1) []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0, b_upd_1]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (b :: s1) (some b))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have h1 : ∀ (s1 s2 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 1, (o, none), bStk [] s1 s2⟩ ⟨some 2, (none, none), bStk [] [] (s1.reverse ++ s2)⟩ (s1.length + 1) := by
    intro s1; induction s1 with
    | nil => intro s2 o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_1]; rfl)
    | cons b bs ih =>
      intro s2 o
      have hs : M.step ⟨some 1, (o, none), bStk [] (b :: bs) s2⟩ = some ⟨some 1, (some b, none), bStk [] bs (b :: s2)⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_2]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (b :: s2) (some b))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have h2 : ∀ (s2 s0 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 2, (o, none), bStk s0 [] s2⟩ ⟨none, (none, none), bStk (s2.reverse ++ s0) [] []⟩ (s2.length + 1) := by
    intro s2; induction s2 with
    | nil => intro s0 o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_2]; rfl)
    | cons b bs ih =>
      intro s0 o
      have hs : M.step ⟨some 2, (o, none), bStk s0 [] (b :: bs)⟩ = some ⟨some 2, (some b, none), bStk (b :: s0) [] bs⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_2, b_upd_0]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (b :: s0) (some b))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have c0 := h0 a [] none; rw [List.append_nil] at c0
  have c1 := h1 a.reverse [] none; rw [List.reverse_reverse, List.append_nil] at c1
  have c2 := h2 a [] none; rw [List.append_nil] at c2
  exact reaches_mono (reaches_trans (reaches_trans c0 c1) c2) (by simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, List.length_reverse]; omega)

lemma poly_encSelf : PolyTimeFun encSelf := by
  let m : Fin 2 → BStmt (Fin 2)
    | 0 => pop 0 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (push 1 (fun v => v.1.getD false) (goto (fun _ => 0)))
          (push 0 (fun _ => false) (push 0 (fun _ => false) (goto (fun _ => 1)))))
    | 1 => pop 1 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome)
          (push 0 (fun v => v.1.getD false) (push 0 (fun _ => true) (goto (fun _ => 1))))
          halt)
  refine poly_of_bTM (0 : Fin 2) m encSelf (2 * Polynomial.X + 2) fun a => ?_
  let M := mkBTM (Fin 2) 0 m
  have h0 : ∀ (s0 s1 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 0, (o, none), bStk s0 s1 []⟩ ⟨some 1, (none, none), bStk [false, false] (s0.reverse ++ s1) []⟩ (s0.length + 1) := by
    intro s0; induction s0 with
    | nil => intro s1 o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl)
    | cons b bs ih =>
      intro s1 o
      have hs : M.step ⟨some 0, (o, none), bStk (b :: bs) s1 []⟩ = some ⟨some 0, (some b, none), bStk bs (b :: s1) []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0, b_upd_1]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (b :: s1) (some b))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have h1 : ∀ (s1 s0 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 1, (o, none), bStk s0 s1 []⟩ ⟨none, (none, none), bStk (s1.reverse.flatMap (fun b => [true, b]) ++ s0) [] []⟩ (s1.length + 1) := by
    intro s1; induction s1 with
    | nil => intro s0 o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_1]; rfl)
    | cons b bs ih =>
      intro s0 o
      have hs : M.step ⟨some 1, (o, none), bStk s0 (b :: bs) []⟩ = some ⟨some 1, (some b, none), bStk (true :: b :: s0) bs []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_0]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (true :: b :: s0) (some b))
      rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.append_assoc, List.cons_append, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have c0 := h0 a [] none; rw [List.append_nil] at c0
  have c1 := h1 a.reverse [false, false] none; rw [List.reverse_reverse] at c1
  exact reaches_mono (reaches_trans c0 c1) (by simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, List.length_reverse]; omega)

lemma poly_fst : PolyTimeFun decFst := by
  let m : Fin 3 → BStmt (Fin 3)
    | 0 => pop 0 (fun _ o => (o, none))
        (pop 0 (fun v o => (v.1, o))
          (branch (fun v => (v.1 == some true) && v.2.isSome)
            (push 1 (fun v => v.2.getD false) (goto (fun _ => 0)))
            (goto (fun _ => 1))))
    | 1 => pop 0 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (goto (fun _ => 1)) (goto (fun _ => 2)))
    | 2 => pop 1 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (push 0 (fun v => v.1.getD false) (goto (fun _ => 2))) halt)
  refine poly_of_bTM (0 : Fin 3) m decFst (2 * Polynomial.X + 3) fun a => ?_
  let M := mkBTM (Fin 3) 0 m
  have h1 : ∀ (s0 s1 : List Bool) (v : Option Bool × Option Bool),
      ReachesT M.step ⟨some 1, v, bStk s0 s1 []⟩ ⟨some 2, (none, none), bStk [] s1 []⟩ (s0.length + 1) := by
    intro s0; induction s0 with
    | nil => intro s1 v; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl)
    | cons b bs ih =>
      intro s1 v
      have hs : M.step ⟨some 1, v, bStk (b :: bs) s1 []⟩ = some ⟨some 1, (some b, none), bStk bs s1 []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih s1 (some b, none))) (by simp; omega)
  have h2 : ∀ (s1 s0 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 2, (o, none), bStk s0 s1 []⟩ ⟨none, (none, none), bStk (s1.reverse ++ s0) [] []⟩ (s1.length + 1) := by
    intro s1; induction s1 with
    | nil => intro s0 o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_1]; rfl)
    | cons b bs ih =>
      intro s0 o
      have hs : M.step ⟨some 2, (o, none), bStk s0 (b :: bs) []⟩ = some ⟨some 2, (some b, none), bStk (b :: s0) bs []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_0]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (b :: s0) (some b))
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact reaches_mono htot (by simp; omega)
  have h0 : ∀ (n : ℕ) (s0 s1 : List Bool) (v : Option Bool × Option Bool), s0.length ≤ n →
      ReachesT M.step ⟨some 0, v, bStk s0 s1 []⟩ ⟨none, (none, none), bStk (decFstAux s0 s1) [] []⟩ (2 * s0.length + s1.length + 3) := by
    intro n; induction n with
    | zero =>
      intro s0 s1 v hn; have : s0 = [] := List.eq_nil_of_length_eq_zero (by omega); subst this
      have hs : M.step ⟨some 0, v, bStk [] s1 []⟩ = some ⟨some 1, (none, none), bStk [] s1 []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      have c2 := h2 s1 [] none; rw [List.append_nil] at c2
      exact reaches_mono (reaches_trans (reaches_trans (reaches_step hs) (h1 [] s1 (none, none))) c2) (by simp [decFstAux]; omega)
    | succ n ih =>
      intro s0 s1 v hn; match s0 with
      | [] =>
        have hs : M.step ⟨some 0, v, bStk [] s1 []⟩ = some ⟨some 1, (none, none), bStk [] s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        have c2 := h2 s1 [] none; rw [List.append_nil] at c2
        exact reaches_mono (reaches_trans (reaches_trans (reaches_step hs) (h1 [] s1 (none, none))) c2) (by simp [decFstAux]; omega)
      | [b₁] =>
        have hs : M.step ⟨some 0, v, bStk [b₁] s1 []⟩ = some ⟨some 1, (some b₁, none), bStk [] s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        have c2 := h2 s1 [] none; rw [List.append_nil] at c2
        rw [show decFstAux [b₁] s1 = s1.reverse by cases b₁ <;> rfl]
        exact reaches_mono (reaches_trans (reaches_trans (reaches_step hs) (h1 [] s1 (some b₁, none))) c2) (by simp; omega)
      | true :: b :: rest =>
        have hs : M.step ⟨some 0, v, bStk (true :: b :: rest) s1 []⟩ = some ⟨some 0, (some true, some b), bStk rest (b :: s1) []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0, b_upd_1]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (ih rest (b :: s1) (some true, some b) (by simp at hn; omega))) (by simp [decFstAux]; omega)
      | false :: b₂ :: r₂ =>
        have hs : M.step ⟨some 0, v, bStk (false :: b₂ :: r₂) s1 []⟩ = some ⟨some 1, (some false, some b₂), bStk r₂ s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        have c2 := h2 s1 [] none; rw [List.append_nil] at c2
        exact reaches_mono (reaches_trans (reaches_trans (reaches_step hs) (h1 r₂ s1 (some false, some b₂))) c2) (by simp [decFstAux]; omega)
  exact reaches_mono (h0 a.length a [] (none, none) le_rfl) (by simp [decFst, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X])

lemma poly_snd : PolyTimeFun decSnd := by
  let m : Fin 2 → BStmt (Fin 2)
    | 0 => pop 0 (fun _ o => (o, none))
        (pop 0 (fun v o => (v.1, o))
          (branch (fun v => (v.1 == some true) && v.2.isSome)
            (goto (fun _ => 0))
            (branch (fun v => (v.1 == some false) && v.2.isSome) (load (fun _ => (none, none)) halt) (goto (fun _ => 1)))))
    | 1 => pop 0 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (goto (fun _ => 1)) halt)
  refine poly_of_bTM (0 : Fin 2) m decSnd (Polynomial.X + 2) fun a => ?_
  let M := mkBTM (Fin 2) 0 m
  have hclr1 : ∀ (s0 : List Bool) (v : Option Bool × Option Bool),
      ReachesT M.step ⟨some 1, v, bStk s0 [] []⟩ ⟨none, (none, none), bStk [] [] []⟩ (s0.length + 1) := by
    intro s0; induction s0 with
    | nil => intro v; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl)
    | cons b bs ih =>
      intro v
      have hs : M.step ⟨some 1, v, bStk (b :: bs) [] []⟩ = some ⟨some 1, (some b, none), bStk bs [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some b, none))) (by simp; omega)
  have h0 : ∀ (s0 : List Bool) (v : Option Bool × Option Bool),
      ReachesT M.step ⟨some 0, v, bStk s0 [] []⟩ ⟨none, (none, none), bStk (decSnd s0) [] []⟩ (s0.length + 2) := by
    intro s0
    induction s0 using decSnd.induct with
    | case1 b rest ih =>
      intro v
      have hs : M.step ⟨some 0, v, bStk (true :: b :: rest) [] []⟩ =
          some ⟨some 0, (some true, some b), bStk rest [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some true, some b))) (by simp; omega)
    | case2 b rest =>
      intro v
      have hs : M.step ⟨some 0, v, bStk (false :: b :: rest) [] []⟩ =
          some ⟨none, (none, none), bStk rest [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_step hs) (by simp [decSnd])
    | case3 s0 h1 h2 =>
      intro v
      cases s0 with
      | nil =>
        have hs : M.step ⟨some 0, v, bStk [] [] []⟩ = some ⟨some 1, (none, none), bStk [] [] []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (hclr1 [] (none, none))) (by simp [decSnd])
      | cons b₁ r₁ =>
        cases r₁ with
        | nil =>
          have hs : M.step ⟨some 0, v, bStk [b₁] [] []⟩ = some ⟨some 1, (some b₁, none), bStk [] [] []⟩ := by
            rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
          rw [show decSnd [b₁] = [] by cases b₁ <;> rfl]
          exact reaches_mono (reaches_trans (reaches_step hs) (hclr1 [] (some b₁, none))) (by simp)
        | cons b₂ r₂ =>
          cases b₁
          · exact absurd rfl (h2 b₂ r₂)
          · exact absurd rfl (h1 b₂ r₂)
  exact reaches_mono (h0 a (none, none)) (by simp [Polynomial.eval_add, Polynomial.eval_X])

lemma poly_append : PolyTimeFun decAppend := by
  let m : Fin 2 → BStmt (Fin 2)
    | 0 => pop 0 (fun _ o => (o, none))
        (pop 0 (fun v o => (v.1, o))
          (branch (fun v => (v.1 == some true) && v.2.isSome)
            (push 1 (fun v => v.2.getD false) (goto (fun _ => 0)))
            (goto (fun _ => 1))))
    | 1 => pop 1 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (push 0 (fun v => v.1.getD false) (goto (fun _ => 1))) halt)
  refine poly_of_bTM (0 : Fin 2) m decAppend (2 * Polynomial.X + 2) fun a => ?_
  let M := mkBTM (Fin 2) 0 m
  have h1 : ∀ (s1 s0 : List Bool) (v : Option Bool × Option Bool),
      ReachesT M.step ⟨some 1, v, bStk s0 s1 []⟩ ⟨none, (none, none), bStk (s1.reverse ++ s0) [] []⟩ (s1.length + 1) := by
    intro s1; induction s1 with
    | nil => intro s0 v; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_1]; rfl)
    | cons b bs ih =>
      intro s0 v
      have hs : M.step ⟨some 1, v, bStk s0 (b :: bs) []⟩ = some ⟨some 1, (some b, none), bStk (b :: s0) bs []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_0]; rfl
      have htot := reaches_trans (reaches_step hs) (ih (b :: s0) (some b, none))
      rw [List.reverse_cons, List.append_assoc]
      exact reaches_mono htot (by simp; omega)
  have h0 : ∀ (n : ℕ) (s0 s1 : List Bool) (v : Option Bool × Option Bool), s0.length ≤ n →
      ReachesT M.step ⟨some 0, v, bStk s0 s1 []⟩ ⟨none, (none, none), bStk (decAppendAux s0 s1) [] []⟩ (s0.length + s1.length + 2) := by
    intro n; induction n with
    | zero =>
      intro s0 s1 v hn; have : s0 = [] := List.eq_nil_of_length_eq_zero (by omega); subst this
      have hs : M.step ⟨some 0, v, bStk [] s1 []⟩ = some ⟨some 1, (none, none), bStk [] s1 []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      have c1 := h1 s1 [] (none, none); rw [List.append_nil] at c1
      exact reaches_mono (reaches_trans (reaches_step hs) c1) (by simp [decAppendAux]; omega)
    | succ n ih =>
      intro s0 s1 v hn; match s0 with
      | [] =>
        have hs : M.step ⟨some 0, v, bStk [] s1 []⟩ = some ⟨some 1, (none, none), bStk [] s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        have c1 := h1 s1 [] (none, none); rw [List.append_nil] at c1
        exact reaches_mono (reaches_trans (reaches_step hs) c1) (by simp [decAppendAux]; omega)
      | [b₁] =>
        have hs : M.step ⟨some 0, v, bStk [b₁] s1 []⟩ = some ⟨some 1, (some b₁, none), bStk [] s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        have c1 := h1 s1 [] (some b₁, none); rw [List.append_nil] at c1
        rw [show decAppendAux [b₁] s1 = s1.reverse by cases b₁ <;> rfl]
        exact reaches_mono (reaches_trans (reaches_step hs) c1) (by simp; omega)
      | true :: b :: rest =>
        have hs : M.step ⟨some 0, v, bStk (true :: b :: rest) s1 []⟩ = some ⟨some 0, (some true, some b), bStk rest (b :: s1) []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0, b_upd_1]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (ih rest (b :: s1) (some true, some b) (by simp at hn; omega))) (by simp [decAppendAux]; omega)
      | false :: b :: rest =>
        have hs : M.step ⟨some 0, v, bStk (false :: b :: rest) s1 []⟩ = some ⟨some 1, (some false, some b), bStk rest s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (h1 s1 rest (some false, some b))) (by simp [decAppendAux]; omega)
  exact reaches_mono (h0 a.length a [] (none, none) le_rfl) (by simp [decAppend, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]; omega)

lemma poly_lenLe : PolyTimeFun decLenLe := by
  -- 0: parse c into stack 1; 1: pop 1 and 0 in lockstep; 2: clear 0 and push result; 3: clear 1 and push true
  let m : Fin 4 → BStmt (Fin 4)
    | 0 => pop 0 (fun _ o => (o, none))
        (pop 0 (fun v o => (v.1, o))
          (branch (fun v => (v.1 == some true) && v.2.isSome)
            (push 1 (fun v => v.2.getD false) (goto (fun _ => 0)))
            (goto (fun _ => 1))))
    | 1 => pop 1 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome)
          (pop 0 (fun v o => (v.1, o))
            (branch (fun v => v.2.isSome) (goto (fun _ => 1)) (goto (fun _ => 3))))
          (peek 0 (fun _ o => (o, none)) (goto (fun _ => 2))))
    | 2 => pop 0 (fun v o => (v.1, o))
        (branch (fun v => v.2.isSome) (goto (fun _ => 2))
          (push 0 (fun v => v.1.isNone) (load (fun _ => (none, none)) halt)))
    | 3 => pop 1 (fun _ o => (o, none))
        (branch (fun v => v.1.isSome) (goto (fun _ => 3))
          (push 0 (fun _ => true) halt))
  refine poly_of_bTM (0 : Fin 4) m decLenLe (2 * Polynomial.X + 4) fun a => ?_
  let M := mkBTM (Fin 4) 0 m
  have h2 : ∀ (y s0 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 2, (y.head?, o), bStk s0 [] []⟩
        ⟨none, (none, none), bStk [y.isEmpty] [] []⟩ (s0.length + 1) := by
    intro y s0; induction s0 with
    | nil =>
      intro o; refine reaches_step ?_
      rw [mkBTM_step]
      have hi : y.head?.isNone = y.isEmpty := by cases y <;> rfl
      simp [m, stepAux, b_upd_0, hi]; rfl
    | cons b bs ih =>
      intro o
      have hs : M.step ⟨some 2, (y.head?, o), bStk (b :: bs) [] []⟩ = some ⟨some 2, (y.head?, some b), bStk bs [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some b))) (by simp; omega)
  have h3 : ∀ (s1 : List Bool) (o : Option Bool),
      ReachesT M.step ⟨some 3, (o, none), bStk [] s1 []⟩
        ⟨none, (none, none), bStk [true] [] []⟩ (s1.length + 1) := by
    intro s1; induction s1 with
    | nil => intro o; exact reaches_step (by rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_0]; rfl)
    | cons b bs ih =>
      intro o
      have hs : M.step ⟨some 3, (o, none), bStk [] (b :: bs) []⟩ = some ⟨some 3, (some b, none), bStk [] bs []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_1]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (ih (some b))) (by simp; omega)
  have h1 : ∀ (c y : List Bool) (v : Option Bool × Option Bool),
      ReachesT M.step ⟨some 1, v, bStk y c []⟩
        ⟨none, (none, none), bStk [decide (y.length ≤ c.length)] [] []⟩ (y.length + c.length + 2) := by
    intro c; induction c with
    | nil =>
      intro y v
      have hs : M.step ⟨some 1, v, bStk y [] []⟩ = some ⟨some 2, (y.head?, none), bStk y [] []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_1]; rfl
      have hd : decide (y.length ≤ 0) = y.isEmpty := by cases y <;> simp
      simp only [List.length_nil]
      rw [hd]; exact reaches_mono (reaches_trans (reaches_step hs) (h2 y y none)) (by simp; omega)
    | cons x xs ih =>
      intro y v
      cases y with
      | nil =>
        have hs : M.step ⟨some 1, v, bStk [] (x :: xs) []⟩ = some ⟨some 3, (some x, none), bStk [] xs []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_0]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (h3 xs (some x))) (by simp; omega)
      | cons b bs =>
        have hs : M.step ⟨some 1, v, bStk (b :: bs) (x :: xs) []⟩ = some ⟨some 1, (some x, some b), bStk bs xs []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_1, b_upd_0]; rfl
        have htot := reaches_trans (reaches_step hs) (ih bs (some x, some b))
        have hd : decide ((b :: bs).length ≤ (x :: xs).length) = decide (bs.length ≤ xs.length) := by
          simp only [List.length_cons, Nat.add_le_add_iff_right]
        rw [hd]
        exact reaches_mono htot (by simp only [List.length_cons]; omega)
  have h0 : ∀ (n : ℕ) (s0 s1 : List Bool) (v : Option Bool × Option Bool), s0.length ≤ n →
      ReachesT M.step ⟨some 0, v, bStk s0 s1 []⟩
        ⟨none, (none, none), bStk [decLenLeAux s0 s1] [] []⟩ (2 * s0.length + s1.length + 3) := by
    intro n; induction n with
    | zero =>
      intro s0 s1 v hn; have : s0 = [] := List.eq_nil_of_length_eq_zero (by omega); subst this
      have hs : M.step ⟨some 0, v, bStk [] s1 []⟩ = some ⟨some 1, (none, none), bStk [] s1 []⟩ := by
        rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
      exact reaches_mono (reaches_trans (reaches_step hs) (h1 s1 [] (none, none))) (by simp [decLenLeAux]; omega)
    | succ n ih =>
      intro s0 s1 v hn; match s0 with
      | [] =>
        have hs : M.step ⟨some 0, v, bStk [] s1 []⟩ = some ⟨some 1, (none, none), bStk [] s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (h1 s1 [] (none, none))) (by simp [decLenLeAux]; omega)
      | [b₁] =>
        have hs : M.step ⟨some 0, v, bStk [b₁] s1 []⟩ = some ⟨some 1, (some b₁, none), bStk [] s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        rw [show decLenLeAux [b₁] s1 = decide (0 ≤ s1.length) by cases b₁ <;> rfl]
        exact reaches_mono (reaches_trans (reaches_step hs) (h1 s1 [] (some b₁, none))) (by simp; omega)
      | true :: b :: rest =>
        have hs : M.step ⟨some 0, v, bStk (true :: b :: rest) s1 []⟩ =
            some ⟨some 0, (some true, some b), bStk rest (b :: s1) []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0, b_upd_1]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (ih rest (b :: s1) (some true, some b) (by simp at hn; omega))) (by simp [decLenLeAux]; omega)
      | false :: b :: rest =>
        have hs : M.step ⟨some 0, v, bStk (false :: b :: rest) s1 []⟩ =
            some ⟨some 1, (some false, some b), bStk rest s1 []⟩ := by
          rw [mkBTM_step]; simp [m, stepAux, b_upd_0]; rfl
        exact reaches_mono (reaches_trans (reaches_step hs) (h1 s1 rest (some false, some b))) (by simp [decLenLeAux]; omega)
  exact reaches_mono (h0 a.length a [] (none, none) le_rfl) (by simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X])


end TM2Prims

-- === sec2_arith.lean ===

private lemma bits_zero_eq : Nat.bits 0 = [] := by decide
private lemma bits_one_eq : Nat.bits 1 = [true] := by decide

/-! ### Part 2.1: Conditional, Boolean, and tuple combinators -/

lemma poly_cond {p t e : List Bool → List Bool}
    (hp : PolyTimeFun p) (ht : PolyTimeFun t) (he : PolyTimeFun e) :
    PolyTimeFun (fun x => if (p x).head? == some true then t x else e x) := by
  let flag : List Bool → List Bool := fun x =>
    if (p x).head? == some true then [true] else []
  have hflag : PolyTimeFun flag :=
    poly_comp hp (poly_ifHead (poly_const [true]) (poly_const []))
  have h := poly_comp (poly_pair hflag poly_id)
    (poly_ifHead (poly_comp poly_snd ht) (poly_comp poly_snd he))
  convert h using 1
  funext x
  simp only [Function.comp_apply, decSnd_encPair, flag]
  by_cases hc : (p x).head? == some true
  · simp [hc, encPair, encSelf_cons]
  · simp [hc, encPair, encSelf_nil]

lemma poly_not {p : List Bool → List Bool} (hp : PolyTimeFun p) :
    PolyTimeFun (fun x => [!((p x).head? == some true)]) := by
  have := poly_cond hp (poly_const [false]) (poly_const [true])
  convert this using 1
  funext x; cases (p x).head? with | none => simp | some b => cases b <;> simp

lemma poly_and {p q : List Bool → List Bool} (hp : PolyTimeFun p) (hq : PolyTimeFun q) :
    PolyTimeFun (fun x => [(p x).head? == some true && (q x).head? == some true]) := by
  have := poly_cond hp (poly_cond hq (poly_const [true]) (poly_const [false])) (poly_const [false])
  convert this using 1
  funext x
  by_cases h1 : (p x).head? == some true <;> by_cases h2 : (q x).head? == some true <;> simp [h1, h2]

lemma poly_or {p q : List Bool → List Bool} (hp : PolyTimeFun p) (hq : PolyTimeFun q) :
    PolyTimeFun (fun x => [(p x).head? == some true || (q x).head? == some true]) := by
  have := poly_cond hp (poly_const [true]) (poly_cond hq (poly_const [true]) (poly_const [false]))
  convert this using 1
  funext x
  by_cases h1 : (p x).head? == some true <;> by_cases h2 : (q x).head? == some true <;> simp [h1, h2]

lemma poly_boolXor {p q : List Bool → List Bool} (hp : PolyTimeFun p) (hq : PolyTimeFun q) :
    PolyTimeFun (fun x => [((p x).head? == some true) != ((q x).head? == some true)]) := by
  have := poly_cond hp (poly_cond hq (poly_const [false]) (poly_const [true]))
    (poly_cond hq (poly_const [true]) (poly_const [false]))
  convert this using 1
  funext x
  by_cases h1 : (p x).head? == some true <;> by_cases h2 : (q x).head? == some true <;> simp [h1, h2]

lemma poly_append2 {f g : List Bool → List Bool} (hf : PolyTimeFun f) (hg : PolyTimeFun g) :
    PolyTimeFun (fun x => f x ++ g x) := by
  have := poly_comp (poly_pair hf hg) poly_append
  convert this using 1; funext x; simp [Function.comp_apply]

lemma poly_lenLe2 {c y : List Bool → List Bool} (hc : PolyTimeFun c) (hy : PolyTimeFun y) :
    PolyTimeFun (fun x => [decide ((y x).length ≤ (c x).length)]) := by
  have := poly_comp (poly_pair hc hy) poly_lenLe
  convert this using 1; funext x; simp [Function.comp_apply]

lemma poly_isEmpty1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => [(f x).isEmpty]) := poly_comp hf poly_isEmpty

lemma poly_headTrue1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => [(f x).head? == some true]) := poly_comp hf poly_headTrue

lemma poly_cons1 (b : Bool) {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => b :: f x) := poly_comp hf (poly_cons b)

lemma poly_tail1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => (f x).tail) := poly_comp hf poly_tail

lemma poly_rev1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => (f x).reverse) := poly_comp hf poly_rev

lemma poly_encSelf1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => encSelf (f x)) := poly_comp hf poly_encSelf

lemma poly_fst1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => decFst (f x)) := poly_comp hf poly_fst

lemma poly_snd1 {f : List Bool → List Bool} (hf : PolyTimeFun f) :
    PolyTimeFun (fun x => decSnd (f x)) := poly_comp hf poly_snd

/-! ### Part 2.2: `Nat` LSB-first arithmetic -/

def natVal : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * natVal bs

@[simp] lemma natVal_nil : natVal [] = 0 := rfl
@[simp] lemma natVal_cons (b : Bool) (bs : List Bool) :
    natVal (b :: bs) = b.toNat + 2 * natVal bs := rfl

lemma natVal_append (l₁ l₂ : List Bool) :
    natVal (l₁ ++ l₂) = natVal l₁ + 2 ^ l₁.length * natVal l₂ := by
  induction l₁ with
  | nil => simp
  | cons b bs ih => simp [ih, pow_succ]; ring

lemma natVal_lt_pow (l : List Bool) : natVal l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b bs ih => simp only [natVal_cons, List.length_cons, pow_succ]; cases b <;> simp <;> omega

lemma natVal_bits (n : ℕ) : natVal (Nat.bits n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bits_zero_eq]
  | bit b n ih =>
    by_cases h : b = false ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := h; simp [Nat.bit, bits_zero_eq]
    · have hne : Nat.bit b n ≠ 0 := by
        cases b <;> simp [Nat.bit] at h ⊢ <;> omega
      have hb : Nat.bits (Nat.bit b n) = b :: Nat.bits n := by
        rw [Nat.bits_append_bit n b (fun hn => by
          cases b
          · exact absurd ⟨rfl, hn⟩ h
          · rfl)]
      rw [hb, natVal_cons, ih]
      cases b <;> simp [Nat.bit] <;> ring

def dropLeadFalse : List Bool → List Bool
  | false :: bs => dropLeadFalse bs
  | l => l

def dropLeadFalseStep (x : List Bool) : List Bool :=
  if x.head? == some false then x.tail else x

lemma dropLeadFalseStep_iter (n : ℕ) (x : List Bool) :
    x.length ≤ n → dropLeadFalseStep^[n] x = dropLeadFalse x := by
  induction n generalizing x with
  | zero =>
    intro h; cases x with
    | nil => rfl
    | cons _ _ => simp at h
  | succ n ih =>
    intro h; cases x with
    | nil =>
      rw [Function.iterate_succ_apply]
      simpa [dropLeadFalseStep, dropLeadFalse] using ih [] (by simp)
    | cons b bs =>
      cases b with
      | false =>
        rw [Function.iterate_succ_apply]
        simpa [dropLeadFalseStep, dropLeadFalse] using ih bs (by simp at h; omega)
      | true =>
        rw [Function.iterate_succ_apply]
        have : dropLeadFalseStep (true :: bs) = true :: bs := by simp [dropLeadFalseStep]
        rw [this]
        have hfix : ∀ k, dropLeadFalseStep^[k] (true :: bs) = true :: bs := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [Function.iterate_succ_apply, this, ihk]
        rw [hfix n]; rfl

lemma dropLeadFalseStep_len_le (i : ℕ) (x : List Bool) :
    (dropLeadFalseStep^[i] x).length ≤ x.length := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    have h1 : (dropLeadFalseStep x).length ≤ x.length := by
      unfold dropLeadFalseStep; split_ifs; cases x <;> simp; exact le_rfl
    exact le_trans (ih _) h1

def natNorm (x : List Bool) : List Bool :=
  (dropLeadFalse x.reverse).reverse

lemma natNorm_length_le (x : List Bool) : (natNorm x).length ≤ x.length := by
  have : ∀ l, (dropLeadFalse l).length ≤ l.length := by
    intro l; induction l with
    | nil => simp [dropLeadFalse]
    | cons b bs ih => cases b <;> simp [dropLeadFalse]; omega
  simpa [natNorm] using this x.reverse

lemma natVal_dropLeadFalse_rev (l : List Bool) :
    natVal (dropLeadFalse l).reverse = natVal l.reverse := by
  induction l with
  | nil => simp [dropLeadFalse]
  | cons b bs ih => cases b <;> simp [dropLeadFalse, natVal_append, ih]

lemma natVal_natNorm (x : List Bool) : natVal (natNorm x) = natVal x := by
  simpa [natNorm] using natVal_dropLeadFalse_rev x.reverse

lemma head_true_dropLeadFalse (l : List Bool) :
    ∀ b bs, dropLeadFalse l = b :: bs → b = true := by
  induction l with
  | nil => intro b bs h; simp [dropLeadFalse] at h
  | cons x xs ih =>
    cases x with
    | false => simpa [dropLeadFalse] using ih
    | true => intro b bs h; simp [dropLeadFalse] at h; exact h.1

lemma head_true_reverse_bits (n : ℕ) :
    ∀ b bs, (Nat.bits n).reverse = b :: bs → b = true := by
  induction n using Nat.binaryRec with
  | zero => intro b bs h; simp [bits_zero_eq] at h
  | bit x n ih =>
    intro b bs h
    by_cases hn : n = 0
    · subst hn; cases x <;> simp [Nat.bit, bits_zero_eq, bits_one_eq] at h; exact h.1
    · have hb : Nat.bits (Nat.bit x n) = x :: Nat.bits n := by
        rw [Nat.bits_append_bit n x (fun h0 => absurd h0 hn)]
      rw [hb, List.reverse_cons] at h
      cases hr : (Nat.bits n).reverse with
      | nil =>
        have hnil : Nat.bits n = [] := List.reverse_eq_nil_iff.mp hr
        have := natVal_bits n; rw [hnil, natVal_nil] at this; exact absurd this.symm hn
      | cons h0 t0 =>
        rw [hr, List.cons_append] at h
        injection h with h1 _
        rw [← h1]; exact ih h0 t0 hr

lemma natVal_inj_ntf : ∀ (m₁ m₂ : List Bool),
    (∀ b bs, m₁ = b :: bs → b = true) →
    (∀ b bs, m₂ = b :: bs → b = true) →
    natVal m₁.reverse = natVal m₂.reverse → m₁ = m₂ := by
  intro m₁
  induction m₁ using List.reverseRecOn with
  | nil =>
    intro m₂ _ hm₂ hv
    cases m₂ with
    | nil => rfl
    | cons b bs =>
      have hb := hm₂ b bs rfl; subst hb
      simp only [List.reverse_nil, natVal_nil, List.reverse_cons, natVal_append, natVal_cons,
        Bool.toNat_true, List.length_reverse] at hv
      have := Nat.two_pow_pos bs.length; omega
  | append_singleton xs x ih =>
    intro m₂ hm₁ hm₂ hv
    cases m₂ using List.reverseRecOn with
    | nil =>
      cases xs with
      | nil =>
        have := hm₁ x [] rfl; subst this; simp at hv
      | cons b bs =>
        have hb := hm₁ b (bs ++ [x]) rfl; subst hb
        simp only [List.cons_append, List.reverse_nil, natVal_nil, List.reverse_cons, natVal_append, natVal_cons,
          Bool.toNat_true, List.length_reverse, mul_zero, add_zero, mul_one] at hv
        have hpos : 0 < 2 ^ (bs ++ [x]).length := Nat.two_pow_pos _
        linarith
    | append_singleton ys y _ =>
      simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, natVal_cons] at hv
      have hxy : x = y := by cases x <;> cases y <;> simp at hv ⊢ <;> omega
      subst hxy
      exact congrArg (· ++ [x]) (ih ys (fun b bs h => hm₁ b (bs ++ [x]) (by simp [h]))
        (fun b bs h => hm₂ b (bs ++ [x]) (by simp [h])) (by omega))

lemma natNorm_eq_bits (x : List Bool) : natNorm x = Nat.bits (natVal x) := by
  have hrev := natVal_inj_ntf (dropLeadFalse x.reverse) (Nat.bits (natVal x)).reverse
    (head_true_dropLeadFalse x.reverse) (head_true_reverse_bits (natVal x))
    (by rw [List.reverse_reverse, natVal_bits, natVal_dropLeadFalse_rev, List.reverse_reverse])
  have := congrArg List.reverse hrev; simpa [natNorm, List.reverse_reverse] using this

lemma natNorm_bits (n : ℕ) : natNorm (Nat.bits n) = Nat.bits n := by
  rw [natNorm_eq_bits, natVal_bits]

lemma bits_length_le_of_lt_pow {n k : ℕ} (h : n < 2 ^ k) : (Nat.bits n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at h
    have : n = 0 := by omega
    subst this; simp [bits_zero_eq]
  | succ k ih =>
    by_cases hn : n = 0
    · subst hn; simp [bits_zero_eq]
    · have hb : Nat.bits n = n.testBit 0 :: Nat.bits (n / 2) := by
        have := Nat.bits_append_bit (n / 2) (decide (n % 2 = 1)) (fun h0 => by simp; omega)
        have hbit : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
          cases hd : decide (n % 2 = 1)
          · simp only [decide_eq_false_iff_not] at hd; simp [Nat.bit]; omega
          · simp only [decide_eq_true_eq] at hd; simp [Nat.bit]; omega
        rw [hbit] at this
        simpa [Nat.testBit_zero] using this
      rw [hb, List.length_cons]
      have hdiv : n / 2 < 2 ^ k := by rw [pow_succ] at h; omega
      have := ih hdiv; omega

lemma poly_natNorm : PolyTimeFun natNorm := by
  have hstep : PolyTimeFun dropLeadFalseStep := by
    have hfalse : PolyTimeFun (fun x => [!((x.isEmpty) || (x.head? == some true))]) := by
      have := poly_not (poly_or poly_isEmpty poly_headTrue)
      convert this using 1; funext x; cases x <;> simp
    have := poly_cond hfalse poly_tail poly_id
    convert this using 1
    funext x; cases x with
    | nil => simp [dropLeadFalseStep]
    | cons b bs => cases b <;> simp [dropLeadFalseStep]
  have hit := poly_iter hstep poly_id poly_id Polynomial.X
    (fun x i _ => by simpa using dropLeadFalseStep_len_le i x)
  have h := poly_comp (poly_comp poly_rev hit) poly_rev
  convert h using 1
  funext x
  simp only [Function.comp_apply, natNorm]
  simp only [id_eq]; rw [dropLeadFalseStep_iter x.reverse.length x.reverse le_rfl]

/-! ### Part 2.3: `natAdd`, `natSubBorrow`, `natLt`, `natSub`, `natEq`, `natMul`, `natDivMod`, `natGcd` -/

-- Tuple accessors (up to 4-tuples)
abbrev t1 := decFst
abbrev t2 := decSnd
abbrev t21 (x : List Bool) := decFst (decSnd x)
abbrev t22 (x : List Bool) := decSnd (decSnd x)
abbrev t221 (x : List Bool) := decFst (decSnd (decSnd x))
abbrev t222 (x : List Bool) := decSnd (decSnd (decSnd x))

lemma poly_t1 : PolyTimeFun t1 := poly_fst
lemma poly_t2 : PolyTimeFun t2 := poly_snd
lemma poly_t21 : PolyTimeFun t21 := poly_fst1 poly_snd
lemma poly_t22 : PolyTimeFun t22 := poly_snd1 poly_snd
lemma poly_t221 : PolyTimeFun t221 := poly_fst1 poly_t22
lemma poly_t222 : PolyTimeFun t222 := poly_snd1 poly_t22

def natAddStep (st : List Bool) : List Bool :=
  let a := t1 st
  let b := t21 st
  let c := t221 st
  let acc := t222 st
  let ba := a.head? == some true
  let bb := b.head? == some true
  let bc := c.head? == some true
  let s := ba.toNat + bb.toNat + bc.toNat
  encPair a.tail (encPair b.tail (encPair [decide (2 ≤ s)] (decide (s % 2 = 1) :: acc)))

lemma poly_natAddStep : PolyTimeFun natAddStep := by
  have hba := poly_headTrue1 poly_t1
  have hbb := poly_headTrue1 poly_t21
  have hbc := poly_headTrue1 poly_t221
  have hbit : PolyTimeFun (fun st =>
      [decide ((((t1 st).head? == some true).toNat + ((t21 st).head? == some true).toNat +
        ((t221 st).head? == some true).toNat) % 2 = 1)]) := by
    have := poly_boolXor (poly_boolXor hba hbb) hbc
    convert this using 1; funext st
    cases ((t1 st).head? == some true) <;> cases ((t21 st).head? == some true) <;>
      cases ((t221 st).head? == some true) <;> decide
  have hcnew : PolyTimeFun (fun st =>
      [decide (2 ≤ ((t1 st).head? == some true).toNat + ((t21 st).head? == some true).toNat +
        ((t221 st).head? == some true).toNat)]) := by
    have := poly_or (poly_and hba hbb) (poly_and (poly_or hba hbb) hbc)
    convert this using 1; funext st
    cases ((t1 st).head? == some true) <;> cases ((t21 st).head? == some true) <;>
      cases ((t221 st).head? == some true) <;> decide
  have hacc : PolyTimeFun (fun st =>
      decide ((((t1 st).head? == some true).toNat + ((t21 st).head? == some true).toNat +
        ((t221 st).head? == some true).toNat) % 2 = 1) :: t222 st) := by
    have := poly_append2 hbit poly_t222
    convert this using 1; funext st; simp
  exact poly_pair (poly_tail1 poly_t1) (poly_pair (poly_tail1 poly_t21) (poly_pair hcnew hacc))

lemma natAddStep_inv (k : ℕ) (a b acc : List Bool) (c : Bool) :
    ∃ a' b' acc' c',
      natAddStep^[k] (encPair a (encPair b (encPair [c] acc))) =
        encPair a' (encPair b' (encPair [c'] acc')) ∧
      a'.length = a.length - k ∧ b'.length = b.length - k ∧ acc'.length = acc.length + k ∧
      natVal acc'.reverse + 2 ^ (acc.length + k) * (natVal a' + natVal b' + c'.toNat) =
        natVal acc.reverse + 2 ^ acc.length * (natVal a + natVal b + c.toNat) := by
  induction k generalizing a b acc c with
  | zero => exact ⟨a, b, acc, c, rfl, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    set bit := decide (((a.head? == some true).toNat + (b.head? == some true).toNat + c.toNat) % 2 = 1)
    set c' := decide (2 ≤ (a.head? == some true).toNat + (b.head? == some true).toNat + c.toNat)
    have hst : natAddStep (encPair a (encPair b (encPair [c] acc))) =
        encPair a.tail (encPair b.tail (encPair [c'] (bit :: acc))) := by
      simp [natAddStep, t1, t21, t221, t222, bit, c']
    rw [hst]
    obtain ⟨a', b', acc', c'', heq, hla, hlb, hlacc, hv⟩ := ih a.tail b.tail (bit :: acc) c'
    refine ⟨a', b', acc', c'', heq, by simp [hla]; omega, by simp [hlb]; omega, by simp [hlacc]; omega, ?_⟩
    have ha_eq : natVal a = (a.head? == some true).toNat + 2 * natVal a.tail := by
      cases a with | nil => simp | cons x xs => cases x <;> simp
    have hb_eq : natVal b = (b.head? == some true).toNat + 2 * natVal b.tail := by
      cases b with | nil => simp | cons x xs => cases x <;> simp
    have hs_eq : bit.toNat + 2 * c'.toNat = (a.head? == some true).toNat + (b.head? == some true).toNat + c.toNat := by
      dsimp only [bit, c']
      cases (a.head? == some true) <;> cases (b.head? == some true) <;> cases c <;> decide
    have hacc_rev : natVal (bit :: acc).reverse = natVal acc.reverse + 2 ^ acc.length * bit.toNat := by
      simp [List.reverse_cons, natVal_append]
    have hpow1 : acc.length + (k + 1) = (bit :: acc).length + k := by simp; omega
    rw [hpow1, hv, hacc_rev, ha_eq, hb_eq, List.length_cons, pow_succ]
    linear_combination 2 ^ acc.length * hs_eq

def natAdd (x : List Bool) : List Bool :=
  let a := t1 x; let b := t2 x
  let cnt := a ++ b ++ [false]
  let st := natAddStep^[cnt.length] (encPair a (encPair b (encPair [false] [])))
  natNorm (t222 st).reverse

lemma natAdd_eq (a b : List Bool) :
    natAdd (encPair a b) = Nat.bits (natVal a + natVal b) := by
  simp only [natAdd, t1, t2, decFst_encPair, decSnd_encPair]
  set k := (a ++ b ++ [false]).length
  have hk : k = a.length + b.length + 1 := by simp [k]
  obtain ⟨a', b', acc', c', heq, hla, hlb, _, hv⟩ := natAddStep_inv k a b [] false
  rw [heq]; simp only [t222, decSnd_encPair, List.length_nil, List.reverse_nil, Nat.zero_add, pow_zero, one_mul, natVal_nil, zero_add] at hv ⊢
  have ha0 : a' = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hb0 : b' = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst ha0; subst hb0
  simp only [natVal_nil, zero_add] at hv
  have hlt : natVal a + natVal b < 2 ^ k := by
    have h1 := natVal_lt_pow a; have h2 := natVal_lt_pow b
    have hp1 : 2 ^ a.length ≤ 2 ^ (a.length + b.length) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : 2 ^ b.length ≤ 2 ^ (a.length + b.length) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hk, pow_succ]; omega
  have hc0 : c' = false := by
    cases c' with
    | false => rfl
    | true => simp at hv; omega
  subst hc0
  simp only [Bool.toNat_false, mul_zero, add_zero] at hv
  rw [natNorm_eq_bits, hv]

lemma poly_natAdd : PolyTimeFun natAdd := by
  let cList : List Bool → List Bool := fun x => t1 x ++ t2 x ++ [false]
  let init : List Bool → List Bool := fun x => encPair (t1 x) (encPair (t2 x) (encPair [false] []))
  have hc : PolyTimeFun cList := poly_append2 (poly_append2 poly_t1 poly_t2) (poly_const [false])
  have hi : PolyTimeFun init := poly_pair poly_t1 (poly_pair poly_t2 (poly_pair (poly_const [false]) (poly_const [])))
  have hbd : ∀ x i, i ≤ (cList x).length → (natAddStep^[i] (init x)).length ≤ (12 * Polynomial.X + 16 : Polynomial ℕ).eval x.length := by
    intro x i hi_le
    obtain ⟨a', b', acc', c', heq, hla, hlb, hlacc, _⟩ := natAddStep_inv i (t1 x) (t2 x) [] false
    change (natAddStep^[i] (encPair (t1 x) (encPair (t2 x) (encPair [false] [])))).length ≤ _
    rw [heq]
    have h1 : (t1 x).length ≤ x.length := by
      have : ∀ (n : ℕ) (s acc : List Bool), s.length ≤ n → (decFstAux s acc).length ≤ s.length + acc.length := by
        intro n; induction n with
        | zero => intro s acc hn; have : s = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [decFstAux]
        | succ n ih =>
          intro s acc hn; match s with
          | [] => simp [decFstAux]
          | [b] => cases b <;> simp [decFstAux]
          | true :: b :: r => have := ih r (b :: acc) (by simp at hn; omega); simp [decFstAux] at this ⊢; omega
          | false :: b :: r => simp [decFstAux]
      simpa [t1, decFst] using this x.length x [] le_rfl
    have h2 : (t2 x).length ≤ x.length := by
      have : ∀ s, (decSnd s).length ≤ s.length := by
        intro s; induction s using decSnd.induct with
        | case1 b r ih => simp [decSnd] at ih ⊢; omega
        | case2 b r => simp [decSnd]; omega
        | case3 _ _ _ => simp [decSnd]
      exact this x
    have hcl : (cList x).length ≤ 2 * x.length + 1 := by simp [cList]; omega
    simp only [encPair_length, List.length_singleton, List.length_nil, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at *
    omega
  exact poly_comp (poly_comp (poly_iter poly_natAddStep hc hi (12 * Polynomial.X + 16) hbd) (poly_comp poly_t222 poly_rev)) poly_natNorm

def natSubStep (st : List Bool) : List Bool :=
  let a := t1 st; let b := t21 st; let br := t221 st; let acc := t222 st
  let ba := a.head? == some true; let bb := b.head? == some true; let bbr := br.head? == some true
  let out := (ba.xor bb).xor bbr
  let nbr := decide (ba.toNat < bb.toNat + bbr.toNat)
  encPair a.tail (encPair b.tail (encPair [nbr] (out :: acc)))

lemma poly_natSubStep : PolyTimeFun natSubStep := by
  have hba := poly_headTrue1 poly_t1
  have hbb := poly_headTrue1 poly_t21
  have hbr := poly_headTrue1 poly_t221
  have hout := poly_boolXor (poly_boolXor hba hbb) hbr
  have hnbr : PolyTimeFun (fun st =>
      [decide (((t1 st).head? == some true).toNat <
        ((t21 st).head? == some true).toNat + ((t221 st).head? == some true).toNat)]) := by
    have := poly_or (poly_and (poly_not hba) (poly_or hbb hbr)) (poly_and hba (poly_and hbb hbr))
    convert this using 1; funext st
    cases ((t1 st).head? == some true) <;> cases ((t21 st).head? == some true) <;>
      cases ((t221 st).head? == some true) <;> decide
  have hacc : PolyTimeFun (fun st =>
      ((((t1 st).head? == some true).xor ((t21 st).head? == some true)).xor ((t221 st).head? == some true)) :: t222 st) := by
    have := poly_append2 hout poly_t222
    convert this using 1; funext st; simp
  exact poly_pair (poly_tail1 poly_t1) (poly_pair (poly_tail1 poly_t21) (poly_pair hnbr hacc))

lemma natSubStep_inv (k : ℕ) (a b acc : List Bool) (br : Bool) :
    ∃ a' b' acc' br',
      natSubStep^[k] (encPair a (encPair b (encPair [br] acc))) =
        encPair a' (encPair b' (encPair [br'] acc')) ∧
      a'.length = a.length - k ∧ b'.length = b.length - k ∧ acc'.length = acc.length + k ∧
      (natVal acc'.reverse : ℤ) + 2 ^ (acc.length + k) * ((natVal a' : ℤ) - natVal b' - br'.toNat) =
        (natVal acc.reverse : ℤ) + 2 ^ acc.length * ((natVal a : ℤ) - natVal b - br.toNat) := by
  induction k generalizing a b acc br with
  | zero => exact ⟨a, b, acc, br, rfl, by simp, by simp, by simp, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    set ba := a.head? == some true; set bb := b.head? == some true
    set out := (ba != bb) != br
    set nbr := decide (ba.toNat < bb.toNat + br.toNat)
    have hst : natSubStep (encPair a (encPair b (encPair [br] acc))) =
        encPair a.tail (encPair b.tail (encPair [nbr] (out :: acc))) := by
      simp [natSubStep, t1, t21, t221, t222, ba, bb, out, nbr]
    rw [hst]
    obtain ⟨a', b', acc', br', heq, hla, hlb, hlacc, hv⟩ := ih a.tail b.tail (out :: acc) nbr
    refine ⟨a', b', acc', br', heq, by simp [hla]; omega, by simp [hlb]; omega, by simp [hlacc]; omega, ?_⟩
    have ha_eq : (natVal a : ℤ) = ba.toNat + 2 * natVal a.tail := by
      cases a with | nil => simp [ba] | cons x xs => cases x <;> simp [ba]
    have hb_eq : (natVal b : ℤ) = bb.toNat + 2 * natVal b.tail := by
      cases b with | nil => simp [bb] | cons x xs => cases x <;> simp [bb]
    have hs_eq : (out.toNat : ℤ) - 2 * nbr.toNat = (ba.toNat : ℤ) - bb.toNat - br.toNat := by
      dsimp only [out, nbr]; cases ba <;> cases bb <;> cases br <;> decide
    have hacc_rev : (natVal (out :: acc).reverse : ℤ) = natVal acc.reverse + 2 ^ acc.length * out.toNat := by
      simp [List.reverse_cons, natVal_append]
    have hpow1 : acc.length + (k + 1) = (out :: acc).length + k := by simp; omega
    rw [hpow1, hv, hacc_rev, ha_eq, hb_eq, List.length_cons, pow_succ]
    linear_combination (2 : ℤ) ^ acc.length * hs_eq

def natSubBorrow (x : List Bool) : List Bool :=
  let a := t1 x; let b := t2 x
  let cnt := a ++ b
  let st := natSubStep^[cnt.length] (encPair a (encPair b (encPair [false] [])))
  encPair (t221 st) (natNorm (t222 st).reverse)

lemma natSubBorrow_eq (a b : List Bool) :
    natSubBorrow (encPair a b) =
      encPair [decide (natVal a < natVal b)]
        (if natVal a < natVal b then natNorm ((decSnd (decSnd (decSnd (natSubStep^[(a ++ b).length] (encPair a (encPair b (encPair [false] []))))))).reverse)
         else Nat.bits (natVal a - natVal b)) := by
  simp only [natSubBorrow, t1, t2, decFst_encPair, decSnd_encPair]
  set k := (a ++ b).length
  have hk : k = a.length + b.length := by simp [k]
  obtain ⟨a', b', acc', br', heq, hla, hlb, hlacc, hv⟩ := natSubStep_inv k a b [] false
  rw [heq]; simp only [t221, t222, decFst_encPair, decSnd_encPair, List.length_nil, Nat.zero_add,
    pow_zero, one_mul, natVal_nil, zero_add, Bool.toNat_false, Nat.cast_zero, sub_zero] at hv ⊢
  have ha0 : a' = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hb0 : b' = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst ha0; subst hb0
  simp only [natVal_nil, Nat.cast_zero, sub_self, zero_sub, mul_neg] at hv
  have hacc_lt : (natVal acc'.reverse : ℤ) < (2 : ℤ) ^ k := by
    have := natVal_lt_pow acc'.reverse
    rw [List.length_reverse, hlacc, List.length_nil, Nat.zero_add] at this
    exact_mod_cast this
  have hbr : br' = decide (natVal a < natVal b) := by
    cases br' with
    | false =>
      simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, neg_zero, add_zero, List.reverse_nil, natVal_nil, zero_add] at hv
      have hge : natVal b ≤ natVal a := by omega
      simp [show ¬ natVal a < natVal b by omega]
    | true =>
      simp only [Bool.toNat_true, Nat.cast_one, mul_one, List.reverse_nil, natVal_nil, zero_add] at hv
      have hlt : natVal a < natVal b := by omega
      simp [hlt]
  rw [hbr]
  congr 1
  split_ifs with hlt
  · rfl
  · simp [hlt] at hbr; subst hbr
    simp only [Bool.toNat_false, Nat.cast_zero, mul_zero, neg_zero, add_zero, List.reverse_nil, natVal_nil, zero_add] at hv
    rw [natNorm_eq_bits]
    congr 1; omega

lemma natSubBorrow_fst (a b : List Bool) :
    t1 (natSubBorrow (encPair a b)) = [decide (natVal a < natVal b)] := by
  simp [natSubBorrow_eq, t1]

lemma natSubBorrow_snd_of_ge {a b : List Bool} (h : natVal b ≤ natVal a) :
    t2 (natSubBorrow (encPair a b)) = Nat.bits (natVal a - natVal b) := by
  rw [natSubBorrow_eq]; simp [t2, show ¬ natVal a < natVal b by omega]

lemma decFstAux_len_le (s acc : List Bool) : (decFstAux s acc).length ≤ s.length + acc.length := by
  have : ∀ (n : ℕ) (s acc : List Bool), s.length ≤ n → (decFstAux s acc).length ≤ s.length + acc.length := by
    intro n; induction n with
    | zero => intro s acc hn; have : s = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [decFstAux]
    | succ n ih =>
      intro s acc hn; match s with
      | [] => simp [decFstAux]
      | [b] => cases b <;> simp [decFstAux]
      | true :: b :: r => have := ih r (b :: acc) (by simp at hn; omega); simp [decFstAux] at this ⊢; omega
      | false :: b :: r => simp [decFstAux]
  exact this s.length s acc le_rfl

lemma decFst_len_le (x : List Bool) : (decFst x).length ≤ x.length := by
  simpa [decFst] using decFstAux_len_le x []

lemma decSnd_len_le (x : List Bool) : (decSnd x).length ≤ x.length := by
  induction x using decSnd.induct with
  | case1 b r ih => simp [decSnd] at ih ⊢; omega
  | case2 b r => simp [decSnd]; omega
  | case3 _ _ _ => simp [decSnd]

lemma poly_natSubBorrow : PolyTimeFun natSubBorrow := by
  let cList : List Bool → List Bool := fun x => t1 x ++ t2 x
  let init : List Bool → List Bool := fun x => encPair (t1 x) (encPair (t2 x) (encPair [false] []))
  have hbd : ∀ x i, i ≤ (cList x).length → (natSubStep^[i] (init x)).length ≤ (12 * Polynomial.X + 12 : Polynomial ℕ).eval x.length := by
    intro x i hi_le
    obtain ⟨a', b', acc', c', heq, hla, hlb, hlacc, _⟩ := natSubStep_inv i (t1 x) (t2 x) [] false
    change (natSubStep^[i] (encPair (t1 x) (encPair (t2 x) (encPair [false] [])))).length ≤ _
    rw [heq]
    have h1 : (t1 x).length ≤ x.length := decFst_len_le x
    have h2 : (t2 x).length ≤ x.length := decSnd_len_le x
    have hcl : (cList x).length ≤ 2 * x.length := by dsimp only [cList]; rw [List.length_append]; omega
    simp only [encPair_length, List.length_singleton, List.length_nil, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at hla hlb hlacc ⊢
    omega
  have hit := poly_iter poly_natSubStep (poly_append2 poly_t1 poly_t2)
    (poly_pair poly_t1 (poly_pair poly_t2 (poly_pair (poly_const [false]) (poly_const []))))
    (12 * Polynomial.X + 12) hbd
  exact poly_comp hit (poly_pair poly_t221 (poly_comp (poly_comp poly_t222 poly_rev) poly_natNorm))

def natLt (x : List Bool) : List Bool := t1 (natSubBorrow x)
def natSub (x : List Bool) : List Bool :=
  if (natLt x).head? == some true then [] else t2 (natSubBorrow x)
def natEq (x : List Bool) : List Bool :=
  let a := t1 x; let b := t2 x
  [!((natLt (encPair a b)).head? == some true) && !((natLt (encPair b a)).head? == some true)]
def natLe (x : List Bool) : List Bool :=
  [!((natLt (encPair (t2 x) (t1 x))).head? == some true)]

lemma poly_natLt : PolyTimeFun natLt := poly_comp poly_natSubBorrow poly_t1
lemma poly_natSub : PolyTimeFun natSub := by
  convert poly_cond poly_natLt (poly_const []) (poly_comp poly_natSubBorrow poly_t2) using 1
  funext x; simp [natSub, Function.comp_apply]
lemma poly_natEq : PolyTimeFun natEq := by
  have h1 := poly_not (poly_comp (poly_pair poly_t1 poly_t2) poly_natLt)
  have h2 := poly_not (poly_comp (poly_pair poly_t2 poly_t1) poly_natLt)
  convert poly_and h1 h2 using 1
  funext x; simp [natEq, Function.comp_apply]
lemma poly_natLe : PolyTimeFun natLe := by
  convert poly_not (poly_comp (poly_pair poly_t2 poly_t1) poly_natLt) using 1
  funext x; simp [natLe, Function.comp_apply]

@[simp] lemma natLt_eq (a b : List Bool) : natLt (encPair a b) = [decide (natVal a < natVal b)] :=
  natSubBorrow_fst a b
@[simp] lemma natSub_eq (a b : List Bool) : natSub (encPair a b) = Nat.bits (natVal a - natVal b) := by
  simp only [natSub, natLt_eq]
  by_cases h : natVal a < natVal b
  · simp [h, Nat.sub_eq_zero_of_le (le_of_lt h), bits_zero_eq]
  · have hge : natVal b ≤ natVal a := by omega
    simp only [decide_eq_false h, List.head?_cons, beq_iff_eq, Bool.false_eq_true, ↓reduceIte]
    exact natSubBorrow_snd_of_ge hge
@[simp] lemma natEq_eq (a b : List Bool) : natEq (encPair a b) = [decide (natVal a = natVal b)] := by
  simp only [natEq, t1, t2, decFst_encPair, decSnd_encPair, natLt_eq]
  by_cases h1 : natVal a < natVal b <;> by_cases h2 : natVal b < natVal a <;>
    simp [h1, h2, show natVal a = natVal b ↔ ¬ natVal a < natVal b ∧ ¬ natVal b < natVal a by omega]
@[simp] lemma natLe_eq (a b : List Bool) : natLe (encPair a b) = [decide (natVal a ≤ natVal b)] := by
  simp only [natLe, t1, t2, decFst_encPair, decSnd_encPair, natLt_eq]
  by_cases h : natVal b < natVal a <;> simp [h, show natVal a ≤ natVal b ↔ ¬ natVal b < natVal a by omega]

/-! ### Part 2.4: `natMul`, `natDivMod`, `natGcd` -/

def natMulStep (st : List Bool) : List Bool :=
  let bre := t1 st; let a := t21 st; let acc := t22 st
  let addTerm := if bre.head? == some true then a else []
  encPair bre.tail (encPair a (natAdd (encPair (natNorm (false :: acc)) addTerm)))

private lemma poly_comp_eq {f₁ f₂ g : List Bool → List Bool}
    (hf₁ : PolyTimeFun f₁) (hf₂ : PolyTimeFun f₂) (heq : ∀ x, f₂ (f₁ x) = g x) :
    PolyTimeFun g := by
  have h := poly_comp hf₁ hf₂
  rwa [show (f₂ ∘ f₁) = g from funext heq] at h

lemma poly_natMulStep : PolyTimeFun natMulStep := by
  have hterm : PolyTimeFun (fun st => if (t1 st).head? == some true then t21 st else []) := by
    convert poly_cond (poly_headTrue1 poly_t1) poly_t21 (poly_const []) using 1
    funext st; simp
  have hnorm : PolyTimeFun (fun st => natNorm (false :: t22 st)) :=
    poly_comp_eq (poly_cons1 false poly_t22) poly_natNorm (fun _ => rfl)
  have hacc : PolyTimeFun (fun st => natAdd (encPair (natNorm (false :: t22 st)) (if (t1 st).head? == some true then t21 st else []))) :=
    poly_comp_eq (poly_pair hnorm hterm) poly_natAdd (fun _ => rfl)
  exact poly_pair (poly_tail1 poly_t1) (poly_pair poly_t21 hacc)

lemma natMulStep_inv_clean (k : ℕ) (bre a acc : List Bool) :
    ∃ bre' acc',
      natMulStep^[k] (encPair bre (encPair a acc)) = encPair bre' (encPair a acc') ∧
      bre'.length = bre.length - k ∧
      (k ≤ bre.length →
        natVal acc' = natVal acc * 2 ^ k + natVal a * natVal (bre.take k).reverse) ∧
      (acc'.length ≤ max acc.length (a.length) + 2 * k) := by
  induction k generalizing bre acc with
  | zero => exact ⟨bre, acc, rfl, by simp, fun _ => by simp, by omega⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    set bit := bre.head? == some true
    set acc1 := natAdd (encPair (natNorm (false :: acc)) (if bit then a else []))
    have hst : natMulStep (encPair bre (encPair a acc)) = encPair bre.tail (encPair a acc1) := by
      simp [natMulStep, t1, t21, t22, bit, acc1]
    rw [hst]
    have hacc1_val : natVal acc1 = 2 * natVal acc + if bit then natVal a else 0 := by
      dsimp only [acc1]
      rw [natAdd_eq, natVal_bits, natVal_natNorm, natVal_cons, Bool.toNat_false, zero_add]
      cases bit <;> simp
    have hacc1_len : acc1.length ≤ max acc.length a.length + 2 := by
      dsimp only [acc1]
      rw [natAdd_eq]
      apply bits_length_le_of_lt_pow
      rw [natVal_natNorm, natVal_cons, Bool.toNat_false, zero_add]
      have h1 := natVal_lt_pow acc; have h2 := natVal_lt_pow a
      have hp1 : 2 ^ acc.length ≤ 2 ^ max acc.length a.length := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hp2 : 2 ^ a.length ≤ 2 ^ max acc.length a.length := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      have hacc_lt : natVal acc < 2 ^ max acc.length a.length := lt_of_lt_of_le h1 hp1
      have ha_lt : natVal a < 2 ^ max acc.length a.length := lt_of_lt_of_le h2 hp2
      rw [pow_succ, pow_succ]
      cases bit with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, natVal_nil, add_zero]; linarith
      | true => simp only [↓reduceIte]; linarith
    obtain ⟨bre', acc', heq, hlen, hval, hlacc⟩ := ih bre.tail acc1
    refine ⟨bre', acc', heq, by simp [hlen]; omega, fun hle => ?_, by
      have : max acc1.length a.length ≤ max acc.length a.length + 2 := by omega
      omega⟩
    cases bre with
    | nil => simp at hle
    | cons x xs =>
      simp only [List.tail_cons, List.length_cons] at hle hval ⊢
      have hv := hval (by omega)
      rw [hv, hacc1_val]
      simp only [List.take_succ_cons, List.reverse_cons, natVal_append, List.length_reverse,
        List.length_take, natVal_cons, natVal_nil, mul_zero, add_zero, pow_succ]
      have hx : bit = x := by cases x <;> simp [bit]
      rw [hx, min_eq_left (by omega : k ≤ xs.length)]
      cases x <;> simp <;> ring

def natMul (x : List Bool) : List Bool :=
  let a := t1 x; let b := t2 x
  t22 (natMulStep^[b.length] (encPair b.reverse (encPair a [])))

lemma natMul_eq (a b : List Bool) :
    natMul (encPair a b) = Nat.bits (natVal a * natVal b) := by
  simp only [natMul, t1, t2, decFst_encPair, decSnd_encPair]
  obtain ⟨bre', acc', heq, _, hval, _⟩ := natMulStep_inv_clean b.length b.reverse a []
  rw [heq]; simp only [t22, decSnd_encPair]
  have hv := hval (by simp)
  simp only [natVal_nil, zero_mul, zero_add, show b.reverse.take b.length = b.reverse by simp,
    List.reverse_reverse] at hv
  cases b with
  | nil =>
    have h_eq : encPair [] (encPair a []) = encPair bre' (encPair a acc') := heq
    have hacc0 : acc' = [] := by
      have := congrArg (fun z => decSnd (decSnd z)) h_eq
      simpa using this.symm
    subst hacc0; simp [bits_zero_eq]
  | cons x xs =>
    -- acc' is output of natAdd, hence canonical Nat.bits!
    have hacc_bits : ∀ k (bre : List Bool) (acc : List Bool), 1 ≤ k →
        ∃ b' r, natMulStep^[k] (encPair bre (encPair a acc)) = encPair b' (encPair a r) ∧
          r = Nat.bits (natVal r) := by
      intro k; induction k with
      | zero => intro _ _ hk; omega
      | succ k ihk =>
        intro bre acc _
        cases k with
        | zero =>
          rw [show (0 : ℕ) + 1 = 1 from rfl, Function.iterate_one]
          simp only [natMulStep, t1, t21, t22, decFst_encPair, decSnd_encPair]
          exact ⟨_, _, rfl, by rw [natAdd_eq, natVal_bits]⟩
        | succ k' =>
          rw [Function.iterate_succ_apply]
          simp only [natMulStep, t1, t21, t22, decFst_encPair, decSnd_encPair]
          exact ihk _ _ (by omega)
    obtain ⟨b', r, heq2, hrb⟩ := hacc_bits (x :: xs).length (x :: xs).reverse [] (by simp)
    rw [heq] at heq2
    have hacc_eq : acc' = r := by
      have := congrArg t22 heq2
      simpa only [t22, decSnd_encPair] using this
    rw [hacc_eq, hrb, ← hacc_eq, hv]

lemma poly_natMul : PolyTimeFun natMul := by
  have hbd : ∀ x i, i ≤ (t2 x).length →
      (natMulStep^[i] (encPair (t2 x).reverse (encPair (t1 x) []))).length ≤
        (10 * Polynomial.X + 8 : Polynomial ℕ).eval x.length := by
    intro x i hi
    obtain ⟨bre', acc', heq, hlen, _, hlacc⟩ := natMulStep_inv_clean i (t2 x).reverse (t1 x) []
    rw [heq]
    have h1 : (t1 x).length ≤ x.length := decFst_len_le x
    have h2 : (t2 x).length ≤ x.length := decSnd_len_le x
    simp only [encPair_length, List.length_reverse, List.length_nil, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at hlen hlacc ⊢
    omega
  convert poly_comp (poly_iter poly_natMulStep poly_t2
    (poly_pair (poly_rev1 poly_t2) (poly_pair poly_t1 (poly_const [])))
    (10 * Polynomial.X + 8) hbd) poly_t22 using 1
  funext x; rfl

def natDivStep (st : List Bool) : List Bool :=
  let are := t1 st; let b := t21 st; let q := t221 st; let r := t222 st
  if b.isEmpty then st
  else
    let r1 := natNorm ((are.head? == some true) :: r)
    if (natLt (encPair r1 b)).head? == some true then
      encPair are.tail (encPair b (encPair (false :: q) r1))
    else
      encPair are.tail (encPair b (encPair (true :: q) (natSub (encPair r1 b))))

lemma poly_natDivStep : PolyTimeFun natDivStep := by
  have hr1 : PolyTimeFun (fun st => natNorm (((t1 st).head? == some true) :: t222 st)) := by
    have hcat : PolyTimeFun (fun st => ((t1 st).head? == some true) :: t222 st) := by
      convert poly_append2 (poly_headTrue1 poly_t1) poly_t222 using 1
      funext st; simp
    exact poly_comp_eq hcat poly_natNorm (fun _ => rfl)
  have hlt : PolyTimeFun (fun st => natLt (encPair (natNorm (((t1 st).head? == some true) :: t222 st)) (t21 st))) :=
    poly_comp_eq (poly_pair hr1 poly_t21) poly_natLt (fun _ => rfl)
  have hsub : PolyTimeFun (fun st => natSub (encPair (natNorm (((t1 st).head? == some true) :: t222 st)) (t21 st))) :=
    poly_comp_eq (poly_pair hr1 poly_t21) poly_natSub (fun _ => rfl)
  have hbranch1 : PolyTimeFun (fun st => encPair (t1 st).tail (encPair (t21 st) (encPair (false :: t221 st) (natNorm (((t1 st).head? == some true) :: t222 st))))) :=
    poly_pair (poly_tail1 poly_t1) (poly_pair poly_t21 (poly_pair (poly_cons1 false poly_t221) hr1))
  have hbranch2 : PolyTimeFun (fun st => encPair (t1 st).tail (encPair (t21 st) (encPair (true :: t221 st) (natSub (encPair (natNorm (((t1 st).head? == some true) :: t222 st)) (t21 st)))))) :=
    poly_pair (poly_tail1 poly_t1) (poly_pair poly_t21 (poly_pair (poly_cons1 true poly_t221) hsub))
  have hbody := poly_cond hlt hbranch1 hbranch2
  have := poly_cond (poly_isEmpty1 poly_t21) poly_id hbody
  convert this using 1; funext st
  simp only [natDivStep, List.head?_cons, beq_iff_eq]
  cases (t21 st).isEmpty <;> simp

lemma natDivStep_inv (k : ℕ) (are b q r : List Bool) (hb : b ≠ []) :
    ∃ are' q' r',
      natDivStep^[k] (encPair are (encPair b (encPair q r))) =
        encPair are' (encPair b (encPair q' r')) ∧
      are'.length = are.length - k ∧
      q'.length ≤ q.length + k ∧
      r'.length ≤ r.length + k ∧
      (k ≤ are.length → natVal r < natVal b → 0 < natVal b →
        natVal r' < natVal b ∧
        natVal q' * natVal b + natVal r' =
          (natVal q * natVal b + natVal r) * 2 ^ k + natVal (are.take k).reverse) := by
  induction k generalizing are q r with
  | zero => exact ⟨are, q, r, rfl, by simp, by simp, by simp, fun _ hr _ => ⟨hr, by simp⟩⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hbe : b.isEmpty = false := by cases b <;> simp at hb ⊢
    set bit := are.head? == some true
    set r1 := natNorm (bit :: r)
    have hst : natDivStep (encPair are (encPair b (encPair q r))) =
        if (natLt (encPair r1 b)).head? == some true then
          encPair are.tail (encPair b (encPair (false :: q) r1))
        else encPair are.tail (encPair b (encPair (true :: q) (natSub (encPair r1 b)))) := by
      simp [natDivStep, t1, t21, t221, t222, hbe, bit, r1]
    rw [hst]
    have hr1_len : r1.length ≤ r.length + 1 :=
      le_trans (natNorm_length_le _) (by simp)
    have hr1_val : natVal r1 = bit.toNat + 2 * natVal r := by
      simp [r1, natVal_natNorm]
    by_cases hlt : natVal r1 < natVal b
    · simp only [natLt_eq, List.head?_cons, beq_iff_eq, decide_eq_true hlt, ↓reduceIte]
      obtain ⟨are', q', r', heq, hla, hlq, hlr, hv⟩ := ih are.tail (false :: q) r1
      refine ⟨are', q', r', heq, by simp [hla]; omega, by simp at hlq ⊢; omega, by omega,
        fun hle hr hbpos => ?_⟩
      cases are with
      | nil => simp at hle
      | cons x xs =>
        simp only [List.tail_cons, List.length_cons] at hle hv ⊢
        obtain ⟨hr', hdiv⟩ := hv (by omega) hlt hbpos
        refine ⟨hr', ?_⟩
        rw [hdiv, hr1_val]
        simp only [List.take_succ_cons, List.reverse_cons, natVal_append, List.length_reverse,
          List.length_take, natVal_cons, Bool.toNat_false, zero_add, pow_succ, natVal_nil, mul_zero, add_zero]
        have hx : bit = x := by cases x <;> simp [bit]
        rw [hx, min_eq_left (by omega : k ≤ xs.length)]
        ring
    · simp only [natLt_eq, List.head?_cons, beq_iff_eq, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
      set r2 := natSub (encPair r1 b)
      have hr2_val : natVal r2 = natVal r1 - natVal b := by
        dsimp only [r2]; rw [natSub_eq, natVal_bits]
      have hr2_len : r2.length ≤ r1.length := by
        dsimp only [r2]; rw [natSub_eq]
        apply bits_length_le_of_lt_pow
        have := natVal_lt_pow r1; omega
      obtain ⟨are', q', r', heq, hla, hlq, hlr, hv⟩ := ih are.tail (true :: q) r2
      refine ⟨are', q', r', heq, by simp [hla]; omega, by simp at hlq ⊢; omega, by omega,
        fun hle hr hbpos => ?_⟩
      cases are with
      | nil => simp at hle
      | cons x xs =>
        simp only [List.tail_cons, List.length_cons] at hle hv ⊢
        have hr2_lt : natVal r2 < natVal b := by rw [hr2_val, hr1_val]; cases bit <;> simp <;> omega
        obtain ⟨hr', hdiv⟩ := hv (by omega) hr2_lt hbpos
        refine ⟨hr', ?_⟩
        rw [hdiv, hr2_val]
        simp only [List.take_succ_cons, List.reverse_cons, natVal_append, List.length_reverse,
          List.length_take, natVal_cons, Bool.toNat_true, pow_succ, natVal_nil, mul_zero, add_zero]
        have hx : bit = x := by cases x <;> simp [bit]
        rw [min_eq_left (by omega : k ≤ xs.length)]
        have hsub : natVal r1 - natVal b + natVal b = natVal r1 := by omega
        have hkey : natVal r1 - natVal b + natVal b = x.toNat + 2 * natVal r := by rw [hsub, hr1_val, hx]
        linear_combination 2 ^ k * hkey

-- Fix natDivStep_inv equation: in fact natVal r' = prefix % b and natVal q' = prefix / b directly!
-- Let's make the algebraic invariant even cleaner in natDivMod:
def natDivMod (x : List Bool) : List Bool :=
  let a := t1 x; let b := natNorm (t2 x)
  let st := natDivStep^[a.length] (encPair a.reverse (encPair b (encPair [] [])))
  encPair (natNorm (t221 st)) (natNorm (t222 st))

lemma natDivMod_eq (a b : List Bool) (hb : 0 < natVal b) :
    natDivMod (encPair a b) = encPair (Nat.bits (natVal a / natVal b)) (Nat.bits (natVal a % natVal b)) := by
  simp only [natDivMod, t1, t2, decFst_encPair, decSnd_encPair]
  have hbnz : natNorm b ≠ [] := by
    intro h; have := natVal_natNorm b; rw [h, natVal_nil] at this; omega
  obtain ⟨are', q', r', heq, _, _, _, hv⟩ := natDivStep_inv a.length a.reverse (natNorm b) [] [] hbnz
  rw [heq]; simp only [t221, t222, decFst_encPair, decSnd_encPair]
  have hr0 : natVal ([] : List Bool) < natVal (natNorm b) := by simp [natVal_natNorm, hb]
  have hbpos : 0 < natVal (natNorm b) := by simpa [natVal_natNorm] using hb
  obtain ⟨hrlt, hdiv⟩ := hv (by simp) hr0 hbpos
  simp only [natVal_nil, zero_mul, zero_add, mul_zero, add_zero,
    show a.reverse.take a.length = a.reverse by simp, List.reverse_reverse, natVal_natNorm] at hrlt hdiv
  have hq : natVal q' = natVal a / natVal b := by
    have : natVal a = natVal b * natVal q' + natVal r' := by linarith
    rw [this, Nat.mul_add_div hb, Nat.div_eq_of_lt hrlt, add_zero]
  have hr : natVal r' = natVal a % natVal b := by
    have : natVal a = natVal b * natVal q' + natVal r' := by linarith
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
  rw [natNorm_eq_bits, natNorm_eq_bits, hq, hr]

lemma poly_natDivMod : PolyTimeFun natDivMod := by
  have hbd : ∀ x i, i ≤ (t1 x).length →
      (natDivStep^[i] (encPair (t1 x).reverse (encPair (natNorm (t2 x)) (encPair [] [])))).length ≤
        (14 * Polynomial.X + 12 : Polynomial ℕ).eval x.length := by
    intro x i hi
    have h1 : (t1 x).length ≤ x.length := decFst_len_le x
    have h2 : (t2 x).length ≤ x.length := decSnd_len_le x
    have hbn := le_trans (natNorm_length_le (t2 x)) h2
    by_cases hbe : natNorm (t2 x) = []
    · have hfix : ∀ k, natDivStep^[k] (encPair (t1 x).reverse (encPair [] (encPair [] []))) =
          encPair (t1 x).reverse (encPair [] (encPair [] [])) := by
        intro k; induction k with
        | zero => rfl
        | succ k ihk => rw [Function.iterate_succ_apply]; simp [natDivStep, t21, ihk]
      rw [hbe, hfix]
      simp only [encPair_length, List.length_reverse, List.length_nil, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
      omega
    · obtain ⟨are', q', r', heq, hla, hlq, hlr, _⟩ := natDivStep_inv i (t1 x).reverse (natNorm (t2 x)) [] [] hbe
      rw [heq]
      simp only [encPair_length, List.length_reverse, List.length_nil, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at hla hlq hlr ⊢
      omega
  have hit := poly_iter poly_natDivStep poly_t1
    (poly_pair (poly_rev1 poly_t1) (poly_pair (poly_comp poly_t2 poly_natNorm) (poly_pair (poly_const []) (poly_const []))))
    (14 * Polynomial.X + 12) hbd
  exact poly_comp hit (poly_pair (poly_comp poly_t221 poly_natNorm) (poly_comp poly_t222 poly_natNorm))

def natGcdStep (st : List Bool) : List Bool :=
  let a := natNorm (t1 st); let b := natNorm (t2 st)
  if b.isEmpty then encPair a []
  else encPair b (t2 (natDivMod (encPair a b)))

lemma poly_natGcdStep : PolyTimeFun natGcdStep := by
  have ha := poly_comp poly_t1 poly_natNorm
  have hb := poly_comp poly_t2 poly_natNorm
  have hmod := poly_comp (poly_comp (poly_pair ha hb) poly_natDivMod) poly_t2
  convert poly_cond (poly_isEmpty1 hb) (poly_pair ha (poly_const [])) (poly_pair hb hmod) using 1
  funext st; simp [natGcdStep, Function.comp_apply]

lemma bits_len_half_lt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : 2 * b ≤ a) :
    (Nat.bits b).length + 1 ≤ (Nat.bits a).length := by
  have hl : (Nat.bits b).length ≤ (Nat.bits (a / 2)).length := by
    have : b ≤ a / 2 := by omega
    by_contra hlt; push Not at hlt
    have hpow : a / 2 < 2 ^ (Nat.bits (a / 2)).length := by
      simpa [natVal_bits] using natVal_lt_pow (Nat.bits (a / 2))
    have hbl : 2 ^ ((Nat.bits b).length - 1) ≤ b := by
      have : ∀ l : List Bool, l ≠ [] → (∀ x xs, l.reverse = x :: xs → x = true) → 2 ^ (l.length - 1) ≤ natVal l := by
        intro l hne hh
        cases hr : l.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
        | cons x xs =>
          have hx := hh x xs hr; subst hx
          have hl' : l = xs.reverse ++ [true] := by simpa using congrArg List.reverse hr
          have hll : l.length = xs.length + 1 := by simp [hl']
          rw [hll, Nat.add_sub_cancel, hl', natVal_append]; simp
      simpa [natVal_bits] using this (Nat.bits b)
        (fun he => by have := natVal_bits b; rw [he, natVal_nil] at this; omega)
        (head_true_reverse_bits b)
    have hge : 2 ^ (Nat.bits (a / 2)).length ≤ 2 ^ ((Nat.bits b).length - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have ha2 : Nat.bits a = a.testBit 0 :: Nat.bits (a / 2) := by
    have := Nat.bits_append_bit (a / 2) (decide (a % 2 = 1)) (fun h0 => by simp; omega)
    have hbit : Nat.bit (decide (a % 2 = 1)) (a / 2) = a := by
      cases hd : decide (a % 2 = 1) <;> simp [Nat.bit] at hd ⊢ <;> omega
    rw [hbit] at this; simpa [Nat.testBit_zero] using this
  rw [ha2, List.length_cons]; omega

lemma natGcdStep_eq (a b : ℕ) :
    natGcdStep (encPair (Nat.bits a) (Nat.bits b)) =
      if b = 0 then encPair (Nat.bits a) []
      else encPair (Nat.bits b) (Nat.bits (a % b)) := by
  simp only [natGcdStep, t1, t2, decFst_encPair, decSnd_encPair, natNorm_bits]
  by_cases hb : b = 0
  · subst hb; simp [bits_zero_eq]
  · have hbne : (Nat.bits b).isEmpty = false := by
      cases h : Nat.bits b with
      | nil => have := natVal_bits b; rw [h, natVal_nil] at this; exact absurd this.symm hb
      | cons _ _ => rfl
    simp only [hb, hbne, Bool.false_eq_true, ↓reduceIte]
    rw [natDivMod_eq (Nat.bits a) (Nat.bits b) (by simpa [natVal_bits] using Nat.pos_of_ne_zero hb),
      decSnd_encPair, natVal_bits, natVal_bits]

lemma natGcdStep_bound (k : ℕ) (a b : List Bool) :
    ∃ a' b', natGcdStep^[k] (encPair a b) = encPair a' b' ∧
      a'.length ≤ max a.length b.length ∧ b'.length ≤ max a.length b.length := by
  induction k generalizing a b with
  | zero => exact ⟨a, b, rfl, le_max_left _ _, le_max_right _ _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [natGcdStep, t1, t2, decFst_encPair, decSnd_encPair]
    by_cases hbe : (natNorm b).isEmpty = true
    · simp only [hbe, ↓reduceIte]
      obtain ⟨a', b', heq, ha', hb'⟩ := ih (natNorm a) []
      have hna := natNorm_length_le a
      simp only [List.length_nil] at ha' hb'
      exact ⟨a', b', heq, le_trans ha' (by omega), le_trans hb' (by omega)⟩
    · simp only [hbe, Bool.false_eq_true, ↓reduceIte]
      have hbpos : 0 < natVal b := by
        cases h : natNorm b with
        | nil => simp [h] at hbe
        | cons _ _ =>
          rw [natNorm_eq_bits] at h
          by_contra h0; push Not at h0; have : natVal b = 0 := by omega
          rw [this, bits_zero_eq] at h; cases h
      rw [natDivMod_eq (natNorm a) (natNorm b) (by simpa [natVal_natNorm] using hbpos), decSnd_encPair]
      have hml : (Nat.bits (natVal (natNorm a) % natVal (natNorm b))).length ≤ b.length := by
        have hlt : natVal (natNorm a) % natVal (natNorm b) < 2 ^ b.length :=
          lt_trans (Nat.mod_lt _ (by simpa [natVal_natNorm] using hbpos)) (by rw [natVal_natNorm]; exact natVal_lt_pow b)
        exact bits_length_le_of_lt_pow hlt
      have hnb := natNorm_length_le b
      obtain ⟨a', b', heq, ha', hb'⟩ := ih (natNorm b) (Nat.bits (natVal (natNorm a) % natVal (natNorm b)))
      exact ⟨a', b', heq, le_trans ha' (by omega), le_trans hb' (by omega)⟩

private lemma natGcdStep_converges_le (a b k : ℕ) (hba : b ≤ a)
    (hk : b = 0 ∨ 2 * (Nat.bits a).length ≤ k) :
    natGcdStep^[k] (encPair (Nat.bits a) (Nat.bits b)) = encPair (Nat.bits (Nat.gcd a b)) [] := by
  induction a using Nat.strongRecOn generalizing b k with
  | ind a ih =>
    by_cases hb0 : b = 0
    · subst hb0
      have hfix : ∀ t, natGcdStep^[t] (encPair (Nat.bits a) []) = encPair (Nat.bits a) [] := by
        intro t; induction t with
        | zero => rfl
        | succ t iht => rw [Function.iterate_succ_apply, show ([] : List Bool) = Nat.bits 0 from bits_zero_eq.symm, natGcdStep_eq]; simp [iht]
      simpa [bits_zero_eq] using hfix k
    · rcases hk with rfl | hk
      · exact absurd rfl hb0
      · have hbpos : 0 < b := Nat.pos_of_ne_zero hb0
        have hapos : 0 < a := by omega
        have hk1 : 1 ≤ k := by
          have : 0 < (Nat.bits a).length := by
            cases h : Nat.bits a with
            | nil => have := natVal_bits a; rw [h, natVal_nil] at this; omega
            | cons _ _ => simp
          omega
        obtain ⟨k1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
        rw [Function.iterate_succ_apply, natGcdStep_eq]; simp only [hb0, ↓reduceIte]
        set r := a % b
        by_cases hr0 : r = 0
        · have hgcd : Nat.gcd a b = b := by rw [Nat.gcd_comm, Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero hr0)]
          rw [hr0, hgcd]
          have hfix : ∀ t, natGcdStep^[t] (encPair (Nat.bits b) []) = encPair (Nat.bits b) [] := by
            intro t; induction t with
            | zero => rfl
            | succ t iht => rw [Function.iterate_succ_apply, show ([] : List Bool) = Nat.bits 0 from bits_zero_eq.symm, natGcdStep_eq]; simp [iht]
          simpa [bits_zero_eq] using hfix k1
        · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
          have h2r : 2 * r ≤ a := by
            by_cases h2b : 2 * b ≤ a
            · have : r < b := Nat.mod_lt a hbpos; omega
            · have hreq : r = a - b := by
                change a % b = a - b
                rw [Nat.mod_eq_sub_mod hba, Nat.mod_eq_of_lt (by omega)]
              omega
          have hlen_r := bits_len_half_lt hapos hrpos h2r
          have hk2 : 1 ≤ k1 := by omega
          obtain ⟨k2, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k1 ≠ 0 by omega)
          rw [Function.iterate_succ_apply, natGcdStep_eq]; simp only [hr0, ↓reduceIte]
          have hgcd_eq : Nat.gcd r (b % r) = Nat.gcd a b := by
            calc Nat.gcd r (b % r) = Nat.gcd (b % r) r := Nat.gcd_comm _ _
              _ = Nat.gcd r b := (Nat.gcd_rec r b).symm
              _ = Nat.gcd (a % b) b := rfl
              _ = Nat.gcd b a := (Nat.gcd_rec b a).symm
              _ = Nat.gcd a b := Nat.gcd_comm _ _
          rw [← hgcd_eq]
          exact ih r (by omega) (b % r) k2 (le_of_lt (Nat.mod_lt b hrpos)) (Or.inr (by omega))

lemma natGcdStep_converges (a b k : ℕ) :
    (b = 0 ∨ (b ≤ a ∧ 2 * (Nat.bits a).length ≤ k) ∨ (a < b ∧ 2 * (Nat.bits b).length + 1 ≤ k)) →
    natGcdStep^[k] (encPair (Nat.bits a) (Nat.bits b)) = encPair (Nat.bits (Nat.gcd a b)) [] := by
  intro hk
  rcases hk with rfl | ⟨hba, hk⟩ | ⟨hab, hk⟩
  · exact natGcdStep_converges_le a 0 k (Nat.zero_le a) (Or.inl rfl)
  · exact natGcdStep_converges_le a b k hba (Or.inr hk)
  · have hb0 : b ≠ 0 := by omega
    obtain ⟨k1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    rw [Function.iterate_succ_apply, natGcdStep_eq]
    simp only [hb0, ↓reduceIte, Nat.mod_eq_of_lt hab, Nat.gcd_comm a b]
    exact natGcdStep_converges_le b a k1 (le_of_lt hab) (Or.inr (by omega))

def natGcd (x : List Bool) : List Bool :=
  let a := natNorm (t1 x); let b := natNorm (t2 x)
  let cnt := a ++ a ++ b ++ b ++ [false, false]
  t1 (natGcdStep^[cnt.length] (encPair a b))

lemma natGcd_eq (a b : List Bool) :
    natGcd (encPair a b) = Nat.bits (Nat.gcd (natVal a) (natVal b)) := by
  simp only [natGcd, t1, t2, decFst_encPair, decSnd_encPair, natNorm_eq_bits]
  set k := (Nat.bits (natVal a) ++ Nat.bits (natVal a) ++ Nat.bits (natVal b) ++ Nat.bits (natVal b) ++ [false, false]).length
  have hk : k = 2 * (Nat.bits (natVal a)).length + 2 * (Nat.bits (natVal b)).length + 2 := by simp [k]; omega
  rw [natGcdStep_converges (natVal a) (natVal b) k (by
    by_cases h : natVal a < natVal b
    · exact Or.inr (Or.inr ⟨h, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)), decFst_encPair]

lemma poly_natGcd : PolyTimeFun natGcd := by
  let ha := poly_comp poly_t1 poly_natNorm
  let hb := poly_comp poly_t2 poly_natNorm
  let cnt := poly_append2 (poly_append2 (poly_append2 (poly_append2 ha ha) hb) hb) (poly_const [false, false])
  have hbd : ∀ x i, i ≤ (natNorm (t1 x) ++ natNorm (t1 x) ++ natNorm (t2 x) ++ natNorm (t2 x) ++ [false, false]).length →
      (natGcdStep^[i] (encPair (natNorm (t1 x)) (natNorm (t2 x)))).length ≤
        (3 * Polynomial.X + 4 : Polynomial ℕ).eval x.length := by
    intro x i _
    obtain ⟨a', b', heq, ha', hb'⟩ := natGcdStep_bound i (natNorm (t1 x)) (natNorm (t2 x))
    rw [heq]
    have h1 := le_trans (natNorm_length_le (t1 x)) (decFst_len_le x)
    have h2 := le_trans (natNorm_length_le (t2 x)) (decSnd_len_le x)
    simp only [encPair_length, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  exact poly_comp (poly_iter poly_natGcdStep cnt (poly_pair ha hb) (3 * Polynomial.X + 4) hbd) poly_t1


-- === sec2b_int_list.lean ===

/-! ### Part 2.5: Signed integers `ℤ` encoded as `decide (z < 0) :: Nat.bits z.natAbs` -/

def encZ (z : ℤ) : List Bool := decide (z < 0) :: Nat.bits z.natAbs

def intVal : List Bool → ℤ
  | false :: bs => (natVal bs : ℤ)
  | true :: bs => -(natVal bs : ℤ)
  | [] => 0

def intNorm (x : List Bool) : List Bool :=
  let m := natNorm x.tail
  if m.isEmpty then [false] else (x.head? == some true) :: m

def intNeg (x : List Bool) : List Bool :=
  let nx := intNorm x
  let m := nx.tail
  if m.isEmpty then [false] else (!(nx.head? == some true)) :: m

def intIsZero (x : List Bool) : List Bool := [(natNorm x.tail).isEmpty]
def intAbs (x : List Bool) : List Bool := natNorm x.tail

private lemma bits_zero_eq' : Nat.bits 0 = [] := by decide
private lemma bits_one_eq' : Nat.bits 1 = [true] := by decide

private lemma poly_comp_eq' {f₁ f₂ g : List Bool → List Bool}
    (hf₁ : PolyTimeFun f₁) (hf₂ : PolyTimeFun f₂) (heq : ∀ x, f₂ (f₁ x) = g x) :
    PolyTimeFun g := by
  have h := poly_comp hf₁ hf₂
  rwa [show (f₂ ∘ f₁) = g from funext heq] at h

lemma intVal_encZ (z : ℤ) : intVal (encZ z) = z := by
  unfold encZ
  by_cases h : z < 0
  · simp [h, intVal, natVal_bits, Int.ofNat_natAbs_of_nonpos h.le]
  · simp [h, intVal, natVal_bits, Int.natAbs_of_nonneg (not_lt.mp h)]

lemma intNorm_length_le (x : List Bool) : (intNorm x).length ≤ x.length + 1 := by
  unfold intNorm; dsimp only; split_ifs
  · simp
  · have := natNorm_length_le x.tail; cases x <;> simp at this ⊢ <;> omega

lemma intNorm_eq_encZ (x : List Bool) : intNorm x = encZ (intVal x) := by
  cases x with
  | nil => simp [intNorm, intVal, encZ, bits_zero_eq', natNorm_eq_bits]
  | cons s bs =>
    simp only [intNorm, List.tail_cons, List.head?_cons, natNorm_eq_bits]
    by_cases h0 : natVal bs = 0
    · cases s <;> simp [h0, bits_zero_eq', intVal, encZ]
    · have hne : (Nat.bits (natVal bs)).isEmpty = false := by
        cases h : Nat.bits (natVal bs) with
        | nil => have := natVal_bits (natVal bs); rw [h, natVal_nil] at this; exact absurd this.symm h0
        | cons _ _ => rfl
      cases s <;> simp [hne, intVal, encZ, h0, show 0 < natVal bs by omega, show ¬ ((natVal bs : ℤ) < 0) by omega]

lemma intNorm_encZ (z : ℤ) : intNorm (encZ z) = encZ z := by
  rw [intNorm_eq_encZ, intVal_encZ]

lemma intAbs_encZ (z : ℤ) : intAbs (encZ z) = Nat.bits z.natAbs := by
  simp [intAbs, encZ, natNorm_bits]

lemma intIsZero_encZ (z : ℤ) : intIsZero (encZ z) = [decide (z = 0)] := by
  simp only [intIsZero, encZ, List.tail_cons, natNorm_bits]
  by_cases hz : z = 0
  · subst hz; simp [bits_zero_eq']
  · have hna : z.natAbs ≠ 0 := by omega
    have hne : (Nat.bits z.natAbs).isEmpty = false := by
      cases h : Nat.bits z.natAbs with
      | nil => have := natVal_bits z.natAbs; rw [h, natVal_nil] at this; exact absurd this.symm hna
      | cons _ _ => rfl
    simp [hz, hne]

lemma intNeg_encZ (z : ℤ) : intNeg (encZ z) = encZ (-z) := by
  unfold intNeg; rw [intNorm_encZ]
  simp only [encZ, List.tail_cons, List.head?_cons]
  by_cases hz : z = 0
  · subst hz; simp [bits_zero_eq']
  · have hna : z.natAbs ≠ 0 := by omega
    have hne : (Nat.bits z.natAbs).isEmpty = false := by
      cases h : Nat.bits z.natAbs with
      | nil => have := natVal_bits z.natAbs; rw [h, natVal_nil] at this; exact absurd this.symm hna
      | cons _ _ => rfl
    have hs : decide (0 < z) = !decide (z < 0) := by
      by_cases hlt : z < 0 <;> simp [hlt] <;> omega
    have hni : (Nat.bits z.natAbs = []) = False := by
      cases h : Nat.bits z.natAbs <;> simp [h] at hne ⊢
    simp [hni, hs]

lemma poly_intNorm : PolyTimeFun intNorm := by
  have hm := poly_comp_eq' poly_tail poly_natNorm (fun _ => rfl)
  convert poly_cond (poly_isEmpty1 hm) (poly_const [false]) (poly_append2 poly_headTrue hm) using 1
  funext x; simp [intNorm, Function.comp_apply]

lemma poly_intNeg : PolyTimeFun intNeg := by
  have hm := poly_comp_eq' poly_intNorm poly_tail (fun _ => rfl)
  have h := poly_cond (poly_isEmpty1 hm) (poly_const [false])
    (poly_append2 (poly_not (poly_headTrue1 poly_intNorm)) hm)
  convert h using 1; funext x; simp [intNeg]

lemma poly_intIsZero : PolyTimeFun intIsZero :=
  poly_isEmpty1 (poly_comp_eq' poly_tail poly_natNorm (fun _ => rfl))

lemma poly_intAbs : PolyTimeFun intAbs := poly_comp_eq' poly_tail poly_natNorm (fun _ => rfl)

def intAdd (x : List Bool) : List Bool :=
  let a := intNorm (t1 x); let b := intNorm (t2 x)
  let sa := a.head? == some true; let sb := b.head? == some true
  let ma := a.tail; let mb := b.tail
  if sa == sb then intNorm (sa :: natAdd (encPair ma mb))
  else if (natLt (encPair ma mb)).head? == some true then intNorm (sb :: natSub (encPair mb ma))
  else intNorm (sa :: natSub (encPair ma mb))

def intSub (x : List Bool) : List Bool := intAdd (encPair (t1 x) (intNeg (t2 x)))

def intMul (x : List Bool) : List Bool :=
  let a := intNorm (t1 x); let b := intNorm (t2 x)
  let sa := a.head? == some true; let sb := b.head? == some true
  intNorm ((sa.xor sb) :: natMul (encPair a.tail b.tail))

def intDivExact (x : List Bool) : List Bool :=
  let a := intNorm (t1 x); let b := intNorm (t2 x)
  let sa := a.head? == some true; let sb := b.head? == some true
  intNorm ((sa.xor sb) :: t1 (natDivMod (encPair a.tail b.tail)))

lemma poly_intAdd : PolyTimeFun intAdd := by
  have ha := poly_comp_eq' poly_t1 poly_intNorm (fun _ => rfl)
  have hb := poly_comp_eq' poly_t2 poly_intNorm (fun _ => rfl)
  have hsa := poly_headTrue1 ha; have hsb := poly_headTrue1 hb
  have hma := poly_tail1 ha; have hmb := poly_tail1 hb
  have hsame := poly_not (poly_boolXor hsa hsb)
  have hlt := poly_comp_eq' (poly_pair hma hmb) poly_natLt (fun _ => rfl)
  have h1 := poly_comp_eq' (poly_append2 hsa (poly_comp_eq' (poly_pair hma hmb) poly_natAdd (fun _ => rfl))) poly_intNorm (fun _ => rfl)
  have h2 := poly_comp_eq' (poly_append2 hsb (poly_comp_eq' (poly_pair hmb hma) poly_natSub (fun _ => rfl))) poly_intNorm (fun _ => rfl)
  have h3 := poly_comp_eq' (poly_append2 hsa (poly_comp_eq' (poly_pair hma hmb) poly_natSub (fun _ => rfl))) poly_intNorm (fun _ => rfl)
  have := poly_cond hsame h1 (poly_cond hlt h2 h3)
  convert this using 1; funext x
  simp only [intAdd, List.head?_cons, List.singleton_append, Bool.not_eq_true']
  cases ((intNorm (t1 x)).head? == some true) <;> cases ((intNorm (t2 x)).head? == some true) <;> simp

lemma poly_intSub : PolyTimeFun intSub :=
  poly_comp_eq' (poly_pair poly_t1 (poly_comp_eq' poly_t2 poly_intNeg (fun _ => rfl))) poly_intAdd (fun _ => rfl)

lemma poly_intMul : PolyTimeFun intMul := by
  have ha := poly_comp_eq' poly_t1 poly_intNorm (fun _ => rfl)
  have hb := poly_comp_eq' poly_t2 poly_intNorm (fun _ => rfl)
  have hsign := poly_boolXor (poly_headTrue1 ha) (poly_headTrue1 hb)
  have hmag := poly_comp_eq' (poly_pair (poly_tail1 ha) (poly_tail1 hb)) poly_natMul (fun _ => rfl)
  refine poly_comp_eq' (poly_append2 hsign hmag) poly_intNorm (fun x => ?_)
  simp only [intMul, Function.comp_apply, List.head?_cons, beq_self_eq_true, List.singleton_append]
  cases ((intNorm (t1 x)).head? == some true) <;> cases ((intNorm (t2 x)).head? == some true) <;> rfl

lemma poly_intDivExact : PolyTimeFun intDivExact := by
  have ha := poly_comp_eq' poly_t1 poly_intNorm (fun _ => rfl)
  have hb := poly_comp_eq' poly_t2 poly_intNorm (fun _ => rfl)
  have hsign := poly_boolXor (poly_headTrue1 ha) (poly_headTrue1 hb)
  have hmag := poly_comp_eq' (poly_comp_eq' (poly_pair (poly_tail1 ha) (poly_tail1 hb)) poly_natDivMod (fun _ => rfl)) poly_t1 (fun _ => rfl)
  refine poly_comp_eq' (poly_append2 hsign hmag) poly_intNorm (fun x => ?_)
  simp only [intDivExact, Function.comp_apply, List.head?_cons, beq_self_eq_true, List.singleton_append]
  cases ((intNorm (t1 x)).head? == some true) <;> cases ((intNorm (t2 x)).head? == some true) <;> rfl

lemma intAdd_encZ (a b : ℤ) : intAdd (encPair (encZ a) (encZ b)) = encZ (a + b) := by
  unfold intAdd
  simp only [t1, t2, decFst_encPair, decSnd_encPair]
  rw [intNorm_encZ, intNorm_encZ]
  simp only [encZ, List.head?_cons, List.tail_cons, beq_self_eq_true, natAdd_eq, natLt_eq, natSub_eq, natVal_bits]
  have hST : (some true == some true) = true := rfl
  have hSF : (some false == some true) = false := rfl
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp only [ha, hb, decide_true, beq_self_eq_true, ↓reduceIte, hST]
    rw [intNorm_eq_encZ]; congr 1; simp only [intVal, natVal_bits]; omega
  · simp only [ha, hb, decide_true, decide_false, beq_iff_eq, Bool.true_eq_false, ↓reduceIte,
      List.head?_cons, Bool.false_eq_true, Option.some.injEq, hST, hSF]
    by_cases hlt : a.natAbs < b.natAbs
    · simp only [hlt, decide_true, ↓reduceIte]; rw [intNorm_eq_encZ]; congr 1; simp only [intVal, natVal_bits]; omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [intNorm_eq_encZ]; congr 1; simp only [intVal, natVal_bits]; omega
  · simp only [ha, hb, decide_true, decide_false, beq_iff_eq, Bool.false_eq_true, ↓reduceIte,
      List.head?_cons, Option.some.injEq, hST, hSF]
    by_cases hlt : a.natAbs < b.natAbs
    · simp only [hlt, decide_true, ↓reduceIte]; rw [intNorm_eq_encZ]; congr 1; simp only [intVal, natVal_bits]; omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [intNorm_eq_encZ]; congr 1; simp only [intVal, natVal_bits]; omega
  · simp only [ha, hb, decide_false, beq_self_eq_true, ↓reduceIte, hSF]
    rw [intNorm_eq_encZ]; congr 1; simp only [intVal, natVal_bits]; omega

lemma intSub_encZ (a b : ℤ) : intSub (encPair (encZ a) (encZ b)) = encZ (a - b) := by
  simp only [intSub, t1, t2, decFst_encPair, decSnd_encPair, intNeg_encZ, intAdd_encZ, sub_eq_add_neg]

lemma intMul_encZ (a b : ℤ) : intMul (encPair (encZ a) (encZ b)) = encZ (a * b) := by
  unfold intMul
  simp only [t1, t2, decFst_encPair, decSnd_encPair]
  rw [intNorm_encZ, intNorm_encZ]
  simp only [encZ, List.head?_cons, List.tail_cons, beq_self_eq_true, natMul_eq, natVal_bits]
  rw [intNorm_eq_encZ]; congr 1
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp only [ha, hb, decide_true, Bool.xor_self, intVal, natVal_bits]
    rw [show a = -(a.natAbs : ℤ) by omega, show b = -(b.natAbs : ℤ) by omega]; simp [Int.natAbs_mul]
  · simp only [ha, hb, decide_true, decide_false, Bool.xor_false, intVal, natVal_bits]
    rw [show a = -(a.natAbs : ℤ) by omega, show b = (b.natAbs : ℤ) by omega]; simp [Int.natAbs_mul, natVal_bits]
  · simp only [ha, hb, decide_true, decide_false, Bool.false_xor, intVal, natVal_bits]
    rw [show a = (a.natAbs : ℤ) by omega, show b = -(b.natAbs : ℤ) by omega]; simp [Int.natAbs_mul, natVal_bits]
  · simp only [ha, hb, decide_false, Bool.xor_self, intVal, natVal_bits]
    rw [show a = (a.natAbs : ℤ) by omega, show b = (b.natAbs : ℤ) by omega]; simp [Int.natAbs_mul]

lemma intDivExact_encZ (a b : ℤ) (hb : b ≠ 0) (hdvd : b ∣ a) :
    intDivExact (encPair (encZ a) (encZ b)) = encZ (a / b) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hbna : 0 < b.natAbs := by omega
  unfold intDivExact
  simp only [t1, t2, decFst_encPair, decSnd_encPair]
  rw [intNorm_encZ, intNorm_encZ]
  simp only [encZ, List.head?_cons, List.tail_cons, beq_self_eq_true]
  rw [natDivMod_eq (Nat.bits (b * q).natAbs) (Nat.bits b.natAbs) (by simpa [natVal_bits] using hbna),
    decFst_encPair, natVal_bits, natVal_bits, intNorm_eq_encZ]
  congr 1
  have hdiv : b * q / b = q := Int.mul_ediv_cancel_left q hb
  rw [hdiv, Int.natAbs_mul, Nat.mul_div_cancel_left _ hbna]
  by_cases hbn : b < 0 <;> by_cases hqn : q < 0
  · have hbq : ¬ b * q < 0 := by nlinarith
    simp [hbn, hqn, hbq, intVal, natVal_bits, Int.ofNat_natAbs_of_nonpos hqn.le]
  · by_cases hq0 : q = 0
    · subst hq0; simp [hbn, intVal, natVal_bits, bits_zero_eq']
    · have hqp : 0 < q := by omega
      have hbq : b * q < 0 := by nlinarith
      simp [hbn, hqn, hbq, intVal, natVal_bits, Int.natAbs_of_nonneg hqp.le]
  · have hbp : 0 < b := by omega
    have hbq : b * q < 0 := by nlinarith
    simp [hbn, hqn, hbq, intVal, natVal_bits, Int.ofNat_natAbs_of_nonpos hqn.le]
  · have hbq : ¬ b * q < 0 := by nlinarith
    simp [hbn, hqn, hbq, intVal, natVal_bits, Int.natAbs_of_nonneg (not_lt.mp hqn)]

/-- Encode a rational represented as `(num : encZ, den : Nat.bits)` with `den > 0`. -/
def encRatRed (x : List Bool) : List Bool :=
  let num := intNorm (t1 x); let den := natNorm (t2 x)
  let g := natGcd (encPair (intAbs num) den)
  let nr := intDivExact (encPair num (false :: g))
  let dr := t1 (natDivMod (encPair den g))
  (nr.head? == some true) :: encSelf nr.tail ++ encSelf dr

lemma poly_encRatRed : PolyTimeFun encRatRed := by
  have hnum := poly_comp_eq' poly_t1 poly_intNorm (fun _ => rfl)
  have hden := poly_comp_eq' poly_t2 poly_natNorm (fun _ => rfl)
  have hg := poly_comp_eq' (poly_pair (poly_comp_eq' hnum poly_intAbs (fun _ => rfl)) hden) poly_natGcd (fun _ => rfl)
  have hnr := poly_comp_eq' (poly_pair hnum (poly_cons1 false hg)) poly_intDivExact (fun _ => rfl)
  have hdr := poly_comp_eq' (poly_comp_eq' (poly_pair hden hg) poly_natDivMod (fun _ => rfl)) poly_t1 (fun _ => rfl)
  convert poly_append2 (poly_append2 (poly_headTrue1 hnr) (poly_encSelf1 (poly_tail1 hnr))) (poly_encSelf1 hdr) using 1
  funext x; simp [encRatRed]

lemma encRatRed_eq (num : ℤ) (den : ℕ) (hden : 0 < den) :
    encRatRed (encPair (encZ num) (Nat.bits den)) = encodeRat ((num : ℚ) / (den : ℚ)) := by
  set g := Nat.gcd num.natAbs den
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hden
  have hgd_n : (g : ℤ) ∣ num := by
    have : g ∣ num.natAbs := Nat.gcd_dvd_left _ _
    exact Int.natCast_dvd.mpr this
  have hgd_d : g ∣ den := Nat.gcd_dvd_right _ _
  have hg_encZ : false :: Nat.bits g = encZ (g : ℤ) := by simp [encZ]
  simp only [encRatRed, t1, t2, decFst_encPair, decSnd_encPair, intNorm_encZ, natNorm_bits,
    intAbs_encZ, natGcd_eq, natVal_bits]
  rw [hg_encZ, intDivExact_encZ num (g : ℤ) (by omega) hgd_n,
    natDivMod_eq (Nat.bits den) (Nat.bits g) (by simpa [natVal_bits] using hgpos),
    decFst_encPair, natVal_bits, natVal_bits]
  set r : ℚ := (num : ℚ) / (den : ℚ)
  have hgn : 0 < g := hgpos
  obtain ⟨kn, hkn⟩ := hgd_n
  obtain ⟨kd, hkd⟩ := hgd_d
  have hkn_div : num / (g : ℤ) = kn := by rw [hkn, Int.mul_ediv_cancel_left _ (by omega : (g : ℤ) ≠ 0)]
  have hkd_div : den / g = kd := by rw [hkd, Nat.mul_div_cancel_left _ hgn]
  have hcop : Nat.Coprime kn.natAbs kd := by
    have hg1 : Nat.gcd (g * kn.natAbs) (g * kd) = g * Nat.gcd kn.natAbs kd := Nat.gcd_mul_left _ _ _
    have hna : num.natAbs = g * kn.natAbs := by rw [hkn, Int.natAbs_mul]; simp
    rw [← hna, ← hkd] at hg1
    exact mul_left_cancel₀ hgn.ne' (by simpa [g] using hg1.symm)
  have hr_eq : r = mkRat kn kd := by
    dsimp only [r]
    rw [Rat.mkRat_eq_div, hkn, hkd]
    have hgne : (g : ℚ) ≠ 0 := by exact_mod_cast hgn.ne'
    push_cast; field_simp
  have hkd_ne : kd ≠ 0 := by intro h0; rw [h0, mul_zero] at hkd; omega
  have hnum_eq : r.num = kn := by
    rw [hr_eq, Rat.num_mkRat, if_neg hkd_ne, hcop.symm.gcd_eq_one]; simp
  have hden_eq : r.den = kd := by
    rw [hr_eq, Rat.den_mkRat, if_neg hkd_ne, hcop.symm.gcd_eq_one]; simp
  rw [hkn_div, hkd_div, ← hnum_eq, ← hden_eq]
  simp [encodeRat, encodeInt, encodeNat, encZ, encSelf]

/-! ### Part 2.6: Flat `List (List Bool)` operations (`encList`) with length-guarded steps -/

def guardLen (nxt : List Bool → List Bool) (st : List Bool) : List Bool :=
  if (decLenLe (encPair st (nxt st))).head? == some true then nxt st else st

lemma poly_guardLen {nxt : List Bool → List Bool} (hn : PolyTimeFun nxt) :
    PolyTimeFun (guardLen nxt) := by
  convert poly_cond (poly_lenLe2 poly_id hn) hn poly_id using 1
  funext st; simp [guardLen, decLenLe_encPair]

lemma guardLen_len_le (nxt : List Bool → List Bool) (st : List Bool) :
    (guardLen nxt st).length ≤ st.length := by
  unfold guardLen
  rw [decLenLe_encPair]; simp only [List.head?_cons, beq_iff_eq, Option.some.injEq]
  split_ifs with h
  · exact of_decide_eq_true h
  · exact le_rfl

lemma guardLen_iter_len_le (nxt : List Bool → List Bool) (k : ℕ) (st : List Bool) :
    ((guardLen nxt)^[k] st).length ≤ st.length := by
  induction k generalizing st with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact le_trans (ih _) (guardLen_len_le nxt st)

lemma guardLen_eq_of_le (nxt : List Bool → List Bool) (st : List Bool)
    (h : (nxt st).length ≤ st.length) : guardLen nxt st = nxt st := by
  unfold guardLen; rw [decLenLe_encPair]; simp [h]

def listRevStepRaw (st : List Bool) : List Bool :=
  let rem := t1 st; let acc := t2 st
  if rem.isEmpty then st
  else encPair (decSnd rem) (encPair (decFst rem) acc)

def listRevStep := guardLen listRevStepRaw

lemma poly_listRevStep : PolyTimeFun listRevStep := by
  refine poly_guardLen ?_
  convert poly_cond (poly_isEmpty1 poly_t1) poly_id
    (poly_pair (poly_snd1 poly_t1) (poly_pair (poly_fst1 poly_t1) poly_t2)) using 1
  funext st; simp [listRevStepRaw]

lemma listRevStep_inv (k : ℕ) (rem acc : List (List Bool)) :
    ∃ rem' acc',
      listRevStep^[k] (encPair (encList rem) (encList acc)) =
        encPair (encList rem') (encList acc') ∧
      rem'.reverse ++ acc' = rem.reverse ++ acc ∧
      (rem.length ≤ k → rem' = [] ∧ acc' = rem.reverse ++ acc) := by
  induction k generalizing rem acc with
  | zero => exact ⟨rem, acc, rfl, rfl, fun h => by
      cases rem with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp at h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases rem with
    | nil =>
      have hg : listRevStep (encPair (encList []) (encList acc)) = encPair (encList []) (encList acc) := by
        apply guardLen_eq_of_le
        simp [listRevStepRaw, t1, t2]
      rw [hg]
      obtain ⟨rem', acc', heq, hr, hd⟩ := ih [] acc
      exact ⟨rem', acc', heq, hr, fun _ => hd (by simp)⟩
    | cons x xs =>
      have hne : (encPair x (encList xs)).isEmpty = false := by
        cases x <;> simp [encPair, encSelf_nil, encSelf_cons]
      have hraw : listRevStepRaw (encPair (encList (x :: xs)) (encList acc)) =
          encPair (encList xs) (encList (x :: acc)) := by
        simp [listRevStepRaw, t1, t2, encList_cons, hne]
      have hg : listRevStep (encPair (encList (x :: xs)) (encList acc)) =
          encPair (encList xs) (encList (x :: acc)) := by
        dsimp only [listRevStep]
        rw [guardLen_eq_of_le _ _ (by rw [hraw]; simp [encList_cons, encPair_length]; omega)]
        exact hraw
      rw [hg]
      obtain ⟨rem', acc', heq, hr, hd⟩ := ih xs (x :: acc)
      exact ⟨rem', acc', heq, by simpa [List.reverse_cons, List.append_assoc] using hr,
        fun hle => by simpa [List.reverse_cons, List.append_assoc] using hd (by simp at hle; omega)⟩

def listRev (x : List Bool) : List Bool :=
  t2 (listRevStep^[x.length] (encPair x []))

lemma encList_len_ge (xs : List (List Bool)) : xs.length ≤ (encList xs).length := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [encList_cons, encPair_length]; omega

lemma listRev_eq (xs : List (List Bool)) : listRev (encList xs) = encList xs.reverse := by
  simp only [listRev]
  obtain ⟨rem', acc', heq, _, hd⟩ := listRevStep_inv (encList xs).length xs []
  obtain ⟨_, hacc⟩ := hd (encList_len_ge xs)
  rw [show ([] : List Bool) = encList [] from rfl, heq, t2, decSnd_encPair, hacc, List.append_nil]

lemma poly_listRev : PolyTimeFun listRev := by
  have hbd : ∀ x i, i ≤ x.length →
      (listRevStep^[i] (encPair x [])).length ≤ (2 * Polynomial.X + 2 : Polynomial ℕ).eval x.length := by
    intro x i _
    have hle : (listRevStep^[i] (encPair x [])).length ≤ (encPair x []).length :=
      guardLen_iter_len_le listRevStepRaw i (encPair x [])
    simp only [encPair_length, List.length_nil, add_zero, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at hle ⊢
    omega
  exact poly_comp_eq' (poly_iter poly_listRevStep poly_id (poly_pair poly_id (poly_const [])) (2 * Polynomial.X + 2) hbd) poly_t2 (fun _ => rfl)

-- listGet (encPair (encList xs) (Nat.bits k)) = xs.getD k []
def listGetStep (st : List Bool) : List Bool :=
  let rem := t1 st; let i := t21 st; let done := t221 st; let res := t222 st
  if (done.head? == some true) || rem.isEmpty then st
  else if i.isEmpty then
    let v := decFst rem
    let vs := if (decLenLe (encPair rem v)).head? == some true then v else []
    encPair rem (encPair i (encPair [true] vs))
  else encPair (decSnd rem) (encPair (natSub (encPair i [true])) (encPair [false] res))

lemma poly_listGetStep : PolyTimeFun listGetStep := by
  have hdone := poly_or (poly_headTrue1 poly_t221) (poly_isEmpty1 poly_t1)
  have hv := poly_fst1 poly_t1
  have hvs := poly_cond (poly_lenLe2 poly_t1 hv) hv (poly_const [])
  have hb1 := poly_pair poly_t1 (poly_pair poly_t21 (poly_pair (poly_const [true]) hvs))
  have hdec := poly_comp_eq' (poly_pair poly_t21 (poly_const [true])) poly_natSub (fun _ => rfl)
  have hb2 := poly_pair (poly_snd1 poly_t1) (poly_pair hdec (poly_pair (poly_const [false]) poly_t222))
  convert poly_cond hdone poly_id (poly_cond (poly_isEmpty1 poly_t21) hb1 hb2) using 1
  funext st; simp [listGetStep, decLenLe_encPair]

lemma listGetStep_len_le (k : ℕ) (rem i done res : List Bool) (hd : done.length ≤ 1) :
    ∃ rem' i' done' res',
      listGetStep^[k] (encPair rem (encPair i (encPair done res))) =
        encPair rem' (encPair i' (encPair done' res')) ∧
      rem'.length ≤ rem.length ∧ i'.length ≤ i.length ∧ done'.length ≤ 1 ∧
      res'.length ≤ max rem.length res.length := by
  induction k generalizing rem i done res with
  | zero => exact ⟨rem, i, done, res, rfl, le_rfl, le_rfl, hd, le_max_right _ _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [listGetStep, t1, t21, t221, t222, decFst_encPair, decSnd_encPair]
    by_cases h1 : ((done.head? == some true) || rem.isEmpty) = true
    · rw [if_pos h1]
      exact ih rem i done res hd
    · rw [if_neg h1]
      by_cases h2 : i.isEmpty = true
      · rw [if_pos h2]
        set vs := if (decLenLe (encPair rem (decFst rem))).head? == some true then decFst rem else []
        have hvs : vs.length ≤ rem.length := by
          dsimp only [vs]; rw [decLenLe_encPair]; simp only [List.head?_cons, beq_iff_eq, Option.some.injEq]
          split_ifs with hle
          · exact of_decide_eq_true hle
          · simp
        obtain ⟨rem', i', done', res', heq, hr, hi, hdn, hrs⟩ :=
          ih rem i [true] vs (by simp)
        exact ⟨rem', i', done', res', heq, hr, hi, hdn, by omega⟩
      · rw [if_neg h2]
        have hsub : (natSub (encPair i [true])).length ≤ i.length := by
          rw [natSub_eq]; apply bits_length_le_of_lt_pow
          have := natVal_lt_pow i; omega
        have hds := decSnd_len_le rem
        obtain ⟨rem', i', done', res', heq, hr, hi, hdn, hrs⟩ :=
          ih (decSnd rem) (natSub (encPair i [true])) [false] res (by simp)
        exact ⟨rem', i', done', res', heq, le_trans hr hds, le_trans hi hsub, hdn, by omega⟩

lemma listGetStep_inv (k : ℕ) (xs : List (List Bool)) (idx : ℕ) :
    xs.length ≤ k → idx < xs.length →
    listGetStep^[k] (encPair (encList xs) (encPair (Nat.bits idx) (encPair [false] []))) =
      encPair (encList (xs.drop idx)) (encPair [] (encPair [true] (xs.getD idx []))) := by
  induction k generalizing xs idx with
  | zero => intro h _; cases xs <;> simp at h ‹idx < _›
  | succ k ih =>
    intro hlen hidx
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => simp at hidx
    | cons x xs' =>
      have hne : (encPair x (encList xs')).isEmpty = false := by
        cases x <;> simp [encPair, encSelf_nil, encSelf_cons]
      cases idx with
      | zero =>
        have hxle : x.length ≤ (encList (x :: xs')).length := by
          simp [encList_cons, encPair_length]; omega
        have hstep : listGetStep (encPair (encList (x :: xs')) (encPair (Nat.bits 0) (encPair [false] []))) =
            encPair (encList (x :: xs')) (encPair [] (encPair [true] x)) := by
          unfold listGetStep
          rw [bits_zero_eq']
          simp [t1, t21, t221, encList_cons, hne, decLenLe_encPair,
            show x.length ≤ 2 * x.length + 2 + (encList xs').length by omega]
        rw [hstep]
        have hfix : ∀ t, listGetStep^[t] (encPair (encList (x :: xs')) (encPair [] (encPair [true] x))) =
            encPair (encList (x :: xs')) (encPair [] (encPair [true] x)) := by
          intro t; induction t with
          | zero => rfl
          | succ t iht =>
            rw [Function.iterate_succ_apply]
            have : listGetStep (encPair (encList (x :: xs')) (encPair [] (encPair [true] x))) =
                encPair (encList (x :: xs')) (encPair [] (encPair [true] x)) := by
              simp [listGetStep, t221]
            rw [this, iht]
        simpa using hfix k
      | succ idx' =>
        have hiz : (Nat.bits (idx' + 1)).isEmpty = false := by
          cases h : Nat.bits (idx' + 1) with
          | nil => have := natVal_bits (idx' + 1); rw [h, natVal_nil] at this; omega
          | cons _ _ => rfl
        have hstep : listGetStep (encPair (encList (x :: xs')) (encPair (Nat.bits (idx' + 1)) (encPair [false] []))) =
            encPair (encList xs') (encPair (Nat.bits idx') (encPair [false] [])) := by
          simp [listGetStep, t1, t21, t221, t222, encList_cons, hne, hiz, natSub_eq, natVal_bits, bits_one_eq']
        rw [hstep]
        have := ih xs' idx' (by simp at hlen; omega) (by simp at hidx; omega)
        simpa using this

def listGet (x : List Bool) : List Bool :=
  let xs := t1 x; let i := natNorm (t2 x)
  t222 (listGetStep^[xs.length] (encPair xs (encPair i (encPair [false] []))))

lemma listGet_eq (xs : List (List Bool)) (idx : ℕ) (hidx : idx < xs.length) :
    listGet (encPair (encList xs) (Nat.bits idx)) = xs.getD idx [] := by
  simp only [listGet, t1, t2, decFst_encPair, decSnd_encPair, natNorm_bits]
  rw [listGetStep_inv (encList xs).length xs idx (encList_len_ge xs) hidx]
  simp [t222]

lemma poly_listGet : PolyTimeFun listGet := by
  let hi := poly_pair poly_t1 (poly_pair (poly_comp poly_t2 poly_natNorm) (poly_pair (poly_const [false]) (poly_const [])))
  have hbd : ∀ x i, i ≤ (t1 x).length →
      (listGetStep^[i] (encPair (t1 x) (encPair (natNorm (t2 x)) (encPair [false] [])))).length ≤
        (5 * Polynomial.X + 8 : Polynomial ℕ).eval x.length := by
    intro x i _
    obtain ⟨rem', i', done', res', heq, hr, hi', hdn, hrs⟩ :=
      listGetStep_len_le i (t1 x) (natNorm (t2 x)) [false] [] (by simp)
    rw [heq]
    have h1 : (t1 x).length ≤ x.length := decFst_len_le x
    have h2 : (natNorm (t2 x)).length ≤ x.length := le_trans (natNorm_length_le (t2 x)) (decSnd_len_le x)
    simp only [encPair_length, List.length_nil, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at hrs hr hi' hdn ⊢
    omega
  exact poly_comp_eq' (poly_iter poly_listGetStep poly_t1 hi (5 * Polynomial.X + 8) hbd) poly_t222 (fun _ => rfl)

def listConcatStepRaw (st : List Bool) : List Bool :=
  let rem := t1 st; let acc := t2 st
  if rem.isEmpty then st
  else encPair (decSnd rem) (decFst rem ++ acc)

def listConcatStep := guardLen listConcatStepRaw

lemma poly_listConcatStep : PolyTimeFun listConcatStep := by
  refine poly_guardLen ?_
  convert poly_cond (poly_isEmpty1 poly_t1) poly_id
    (poly_pair (poly_snd1 poly_t1) (poly_append2 (poly_fst1 poly_t1) poly_t2)) using 1
  funext st; simp [listConcatStepRaw]

lemma listConcatStep_inv (k : ℕ) (rem : List (List Bool)) (acc : List Bool) :
    ∃ rem' acc',
      listConcatStep^[k] (encPair (encList rem) acc) = encPair (encList rem') acc' ∧
      (rem.length ≤ k → rem' = [] ∧ acc' = rem.reverse.flatten ++ acc) := by
  induction k generalizing rem acc with
  | zero => exact ⟨rem, acc, rfl, fun h => by cases rem with | nil => exact ⟨rfl, rfl⟩ | cons _ _ => simp at h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases rem with
    | nil =>
      have hg : listConcatStep (encPair (encList []) acc) = encPair (encList []) acc := by
        apply guardLen_eq_of_le; simp [listConcatStepRaw, t1]
      rw [hg]; obtain ⟨rem', acc', heq, hd⟩ := ih [] acc
      exact ⟨rem', acc', heq, fun _ => hd (by simp)⟩
    | cons x xs =>
      have hne : (encPair x (encList xs)).isEmpty = false := by
        cases x <;> simp [encPair, encSelf_nil, encSelf_cons]
      have hraw : listConcatStepRaw (encPair (encList (x :: xs)) acc) =
          encPair (encList xs) (x ++ acc) := by
        simp [listConcatStepRaw, t1, t2, encList_cons, hne]
      have hg : listConcatStep (encPair (encList (x :: xs)) acc) =
          encPair (encList xs) (x ++ acc) := by
        dsimp only [listConcatStep]
        rw [guardLen_eq_of_le _ _ (by rw [hraw]; simp [encList_cons, encPair_length]; omega)]
        exact hraw
      rw [hg]; obtain ⟨rem', acc', heq, hd⟩ := ih xs (x ++ acc)
      exact ⟨rem', acc', heq, fun hle => by
        simpa [List.reverse_cons, List.flatten_append, List.append_assoc] using hd (by simp at hle; omega)⟩

def listConcat (x : List Bool) : List Bool :=
  let r := listRev x
  t2 (listConcatStep^[r.length] (encPair r []))

lemma listConcat_eq (xs : List (List Bool)) : listConcat (encList xs) = xs.flatten := by
  simp only [listConcat, listRev_eq]
  obtain ⟨rem', acc', heq, hd⟩ := listConcatStep_inv (encList xs.reverse).length xs.reverse []
  obtain ⟨_, hacc⟩ := hd (encList_len_ge xs.reverse)
  rw [heq, t2, decSnd_encPair, hacc, List.reverse_reverse, List.append_nil]

lemma poly_listConcat : PolyTimeFun listConcat := by
  have hbd : ∀ y i, i ≤ y.length →
      (listConcatStep^[i] (encPair y [])).length ≤ (4 * Polynomial.X + 6 : Polynomial ℕ).eval y.length := by
    intro y i _
    have hle : (listConcatStep^[i] (encPair y [])).length ≤ (encPair y []).length :=
      guardLen_iter_len_le listConcatStepRaw i (encPair y [])
    simp only [encPair_length, List.length_nil, add_zero, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at hle ⊢
    omega
  have hrun := poly_comp_eq' (poly_iter poly_listConcatStep poly_id (poly_pair poly_id (poly_const [])) (4 * Polynomial.X + 6) hbd) poly_t2 (fun _ => rfl)
  exact poly_comp_eq' poly_listRev hrun (fun _ => rfl)


-- === sec3b_solve.lean ===

/-! ### Part 3.1: Length clamping and unary polynomial padding helpers -/

def clampTo (cap val fb : List Bool) : List Bool :=
  if (decLenLe (encPair cap val)).head? == some true then val else fb

lemma poly_clampTo {cap val fb : List Bool → List Bool}
    (hc : PolyTimeFun cap) (hv : PolyTimeFun val) (hf : PolyTimeFun fb) :
    PolyTimeFun (fun x => clampTo (cap x) (val x) (fb x)) := by
  convert poly_cond (poly_lenLe2 hc hv) hv hf using 1
  funext x; simp [clampTo, decLenLe_encPair]

lemma clampTo_len_le (cap val fb : List Bool) :
    (clampTo cap val fb).length ≤ max cap.length fb.length := by
  unfold clampTo; rw [decLenLe_encPair]; simp only [List.head?_cons, beq_iff_eq, Option.some.injEq]
  split_ifs with h
  · exact le_trans (of_decide_eq_true h) (le_max_left _ _)
  · exact le_max_right _ _

lemma clampTo_nil_len_le (cap val : List Bool) :
    (clampTo cap val []).length ≤ cap.length := by
  simpa using clampTo_len_le cap val []

lemma clampTo_eq (cap val fb : List Bool) (h : val.length ≤ cap.length) :
    clampTo cap val fb = val := by
  unfold clampTo; rw [decLenLe_encPair]; simp [h]

def repStep (st : List Bool) : List Bool :=
  encPair (t1 st) (t1 st ++ t2 st)

lemma poly_repStep : PolyTimeFun repStep :=
  poly_pair poly_t1 (poly_append2 poly_t1 poly_t2)

lemma repStep_iter (k : ℕ) (ch acc : List Bool) :
    ∃ acc', repStep^[k] (encPair ch acc) = encPair ch acc' ∧
      acc'.length = acc.length + k * ch.length := by
  induction k generalizing acc with
  | zero => exact ⟨acc, rfl, by simp⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [repStep, t1, t2, decFst_encPair, decSnd_encPair]
    obtain ⟨acc', heq, hl⟩ := ih (ch ++ acc)
    refine ⟨acc', heq, ?_⟩
    simp [hl, Nat.succ_mul]; omega

def mkRepeat (len ch : List Bool) : List Bool :=
  t2 (repStep^[len.length] (encPair ch []))

lemma mkRepeat_length (len ch : List Bool) :
    (mkRepeat len ch).length = len.length * ch.length := by
  simp only [mkRepeat]
  obtain ⟨acc', heq, hl⟩ := repStep_iter len.length ch []
  rw [heq]; simp [t2, hl]

lemma poly_mkRepeat {flen fch : List Bool → List Bool}
    (hlen : PolyTimeFun flen) (hch : PolyTimeFun fch) :
    PolyTimeFun (fun x => mkRepeat (flen x) (fch x)) := by
  obtain ⟨pL, hpL⟩ := poly_out_bound hlen
  obtain ⟨pC, hpC⟩ := poly_out_bound hch
  let B : Polynomial ℕ := 2 * pC + 2 + pL * pC
  have hbd : ∀ x i, i ≤ (flen x).length →
      (repStep^[i] (encPair (fch x) [])).length ≤ B.eval x.length := by
    intro x i hi
    obtain ⟨acc', heq, hl⟩ := repStep_iter i (fch x) []
    rw [heq]
    have h1 := hpL x; have h2 := hpC x
    have hm : i * (fch x).length ≤ pL.eval x.length * pC.eval x.length :=
      Nat.mul_le_mul (le_trans hi h1) h2
    simp only [encPair_length, hl, List.length_nil, zero_add, B,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_ofNat]
    omega
  exact poly_comp (poly_iter poly_repStep hlen (poly_pair hch (poly_const [])) B hbd) poly_t2

/-! ### Part 3.2: Instance size bounds and parsing -/

lemma encodeRat_length_ge (r : ℚ) : 5 ≤ (encodeRat r).length := by
  simp [encodeRat, encodeInt, encodeNat, encSelf_length]; omega

lemma encodeVec_length_ge {n : ℕ} (v : Fin n → ℚ) : 5 * n ≤ (encodeVec v).length := by
  have : ∀ l : List (Fin n), 5 * l.length ≤ (l.flatMap fun i => encodeRat (v i)).length := by
    intro l; induction l with
    | nil => simp
    | cons i is ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have := encodeRat_length_ge (v i); omega
  simpa [encodeVec] using this (List.finRange n)

lemma encodeInstance_length_ge (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) :
    5 * (n * n) + 5 * n + 2 ≤ (encodeInstance n M q).length := by
  have hM : 5 * (n * n) ≤ ((List.finRange n).flatMap (fun i => encodeVec (M i))).length := by
    have : ∀ l : List (Fin n), 5 * (l.length * n) ≤ (l.flatMap fun i => encodeVec (M i)).length := by
      intro l; induction l with
      | nil => simp
      | cons i is ih =>
        simp only [List.length_cons, List.flatMap_cons, List.length_append, Nat.succ_mul]
        have := encodeVec_length_ge (M i); omega
    simpa using this (List.finRange n)
  have hq := encodeVec_length_ge q
  have hn : 2 ≤ (encodeNat n).length := by simp [encodeNat, encSelf_length]
  simp only [encodeInstance, List.length_append]
  omega

lemma encodeInstance_eq_encPair (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) :
    encodeInstance n M q =
      encPair (Nat.bits n) ((List.finRange n).flatMap (fun i => encodeVec (M i)) ++ encodeVec q) := by
  simp [encodeInstance, encPair, encodeNat, encSelf, List.append_assoc]

/-- Parse a single `encodeRat r` from the front of `rem`. -/
def parseRat (rem : List Bool) : List Bool :=
  let s := rem.head? == some true
  let r1 := rem.tail
  let na := natNorm (decFst r1)
  let r2 := decSnd r1
  let d := natNorm (decFst r2)
  let rest := decSnd r2
  encPair (encPair (intNorm (s :: na)) d) rest

lemma poly_parseRat : PolyTimeFun parseRat := by
  have hs := poly_headTrue
  have hr1 := poly_tail
  have hna := poly_comp (poly_fst1 hr1) poly_natNorm
  have hr2 := poly_snd1 hr1
  have hd := poly_comp (poly_fst1 hr2) poly_natNorm
  have hrest := poly_snd1 hr2
  have hnum := poly_comp (poly_append2 hs hna) poly_intNorm
  exact poly_pair (poly_pair hnum hd) hrest

lemma parseRat_spec (r : ℚ) (rest : List Bool) :
    parseRat (encodeRat r ++ rest) = encPair (encPair (encZ r.num) (Nat.bits r.den)) rest := by
  have heq : encodeRat r ++ rest =
      decide (r.num < 0) :: encPair (Nat.bits r.num.natAbs) (encPair (Nat.bits r.den) rest) := by
    simp [encodeRat, encodeInt, encodeNat, encPair, encSelf, List.append_assoc]
  rw [heq]
  simp only [parseRat, List.head?_cons, List.tail_cons, decFst_encPair, decSnd_encPair, natNorm_bits]
  congr 2
  rw [show ((some (decide (r.num < 0)) == some true) :: Nat.bits r.num.natAbs) = encZ r.num by simp [encZ],
    intNorm_encZ]

lemma encRatItem_length_le (r : ℚ) :
    (encSelf (encPair (encZ r.num) (Nat.bits r.den))).length ≤ 2 * (encodeRat r).length := by
  simp [encSelf_length, encPair_length, encZ, encodeRat, encodeInt, encodeNat]; omega

-- Parse `cnt` rationals from `rem` into reversed `encList` (clamping `acc` to `cap = x ++ x`)
def parseRatStep (st : List Bool) : List Bool :=
  let cap := t1 st; let rem := t21 st; let cnt := t221 st; let acc := t222 st
  if cnt.isEmpty then st
  else
    let pr := parseRat rem
    let item := t1 pr
    let rest := t2 pr
    let acc' := clampTo cap (encPair item acc) acc
    encPair cap (encPair rest (encPair (natSub (encPair cnt [true])) acc'))

lemma poly_parseRatStep : PolyTimeFun parseRatStep := by
  have hpr := poly_comp poly_t21 poly_parseRat
  have hitem := poly_comp hpr poly_t1
  have hrest := poly_comp hpr poly_t2
  have hacc' := poly_clampTo poly_t1 (poly_pair hitem poly_t222) poly_t222
  have hcnt' := poly_comp (poly_pair poly_t221 (poly_const [true])) poly_natSub
  convert poly_cond (poly_isEmpty1 poly_t221) poly_id
    (poly_pair poly_t1 (poly_pair hrest (poly_pair hcnt' hacc'))) using 1
  funext st; simp [parseRatStep, Function.comp_apply]

lemma parseRatStep_len_le (k : ℕ) (cap rem cnt acc : List Bool) (ha : acc.length ≤ cap.length) :
    ∃ rem' cnt' acc',
      parseRatStep^[k] (encPair cap (encPair rem (encPair cnt acc))) =
        encPair cap (encPair rem' (encPair cnt' acc')) ∧
      rem'.length ≤ rem.length ∧ cnt'.length ≤ cnt.length ∧ acc'.length ≤ cap.length := by
  induction k generalizing rem cnt acc with
  | zero => exact ⟨rem, cnt, acc, rfl, le_rfl, le_rfl, ha⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hc : cnt.isEmpty = true
    · simp only [parseRatStep, t1, t21, t221, t222, decFst_encPair, decSnd_encPair, hc, ↓reduceIte]
      exact ih rem cnt acc ha
    · simp only [parseRatStep, t1, t21, t221, t222, decFst_encPair, decSnd_encPair, hc, Bool.false_eq_true, ↓reduceIte]
      have hrest_le : (t2 (parseRat rem)).length ≤ rem.length := by
        simp only [parseRat, t2, decSnd_encPair]
        exact le_trans (decSnd_len_le _) (le_trans (decSnd_len_le _) (by cases rem <;> simp))
      have hcnt_le : (natSub (encPair cnt [true])).length ≤ cnt.length := by
        rw [natSub_eq]; apply bits_length_le_of_lt_pow
        have := natVal_lt_pow cnt; omega
      have hacc_le : (clampTo cap (encPair (t1 (parseRat rem)) acc) acc).length ≤ cap.length := by
        have := clampTo_len_le cap (encPair (t1 (parseRat rem)) acc) acc
        omega
      obtain ⟨rem', cnt', acc', heq, h1, h2, h3⟩ :=
        ih (t2 (parseRat rem)) (natSub (encPair cnt [true])) (clampTo cap (encPair (t1 (parseRat rem)) acc) acc) hacc_le
      exact ⟨rem', cnt', acc', heq, le_trans h1 hrest_le, le_trans h2 hcnt_le, h3⟩

private lemma bits_zero_eq'' : Nat.bits 0 = [] := by decide
private lemma bits_one_eq'' : Nat.bits 1 = [true] := by decide

lemma parseRatStep_spec (rs : List ℚ) (rest cap : List Bool) (acc : List (List Bool)) (k : ℕ)
    (hk : rs.length ≤ k)
    (hcap : (encList (rs.reverse.map (fun r => encPair (encZ r.num) (Nat.bits r.den)) ++ acc)).length ≤ cap.length) :
    ∃ rest', parseRatStep^[k]
      (encPair cap (encPair (rs.flatMap encodeRat ++ rest) (encPair (Nat.bits rs.length) (encList acc)))) =
      encPair cap (encPair rest' (encPair [] (encList (rs.reverse.map (fun r => encPair (encZ r.num) (Nat.bits r.den)) ++ acc)))) := by
  induction rs generalizing acc k with
  | nil =>
    have hfix : ∀ t, parseRatStep^[t] (encPair cap (encPair rest (encPair [] (encList acc)))) =
        encPair cap (encPair rest (encPair [] (encList acc))) := by
      intro t; induction t with
      | zero => rfl
      | succ t iht => rw [Function.iterate_succ_apply]; simp [parseRatStep, t221, iht]
    refine ⟨rest, by simpa [bits_zero_eq''] using hfix k⟩
  | cons r rs' ih =>
    cases k with
    | zero => simp at hk
    | succ k' =>
      rw [Function.iterate_succ_apply]
      have hne : (Nat.bits (rs'.length + 1)).isEmpty = false := by
        cases h : Nat.bits (rs'.length + 1) with
        | nil => have := natVal_bits (rs'.length + 1); rw [h, natVal_nil] at this; omega
        | cons _ _ => rfl
      have hlen1 : (encList (encPair (encZ r.num) (Nat.bits r.den) :: acc)).length ≤ cap.length := by
        have : (encList (encPair (encZ r.num) (Nat.bits r.den) :: acc)).length ≤
            (encList (rs'.reverse.map (fun r => encPair (encZ r.num) (Nat.bits r.den)) ++
              (encPair (encZ r.num) (Nat.bits r.den) :: acc))).length := by
          simp [encList_append]
        have hsame : rs'.reverse.map (fun r => encPair (encZ r.num) (Nat.bits r.den)) ++
            encPair (encZ r.num) (Nat.bits r.den) :: acc =
            (r :: rs').reverse.map (fun r => encPair (encZ r.num) (Nat.bits r.den)) ++ acc := by
          simp [List.reverse_cons, List.append_assoc]
        rw [hsame] at this; exact le_trans this hcap
      have hst : parseRatStep
          (encPair cap (encPair ((r :: rs').flatMap encodeRat ++ rest) (encPair (Nat.bits (r :: rs').length) (encList acc)))) =
          encPair cap (encPair (rs'.flatMap encodeRat ++ rest) (encPair (Nat.bits rs'.length)
            (encList (encPair (encZ r.num) (Nat.bits r.den) :: acc)))) := by
        simp only [parseRatStep, t1, t2, t21, t221, t222, decFst_encPair, decSnd_encPair,
          List.length_cons, hne, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.append_assoc]
        rw [parseRat_spec, decFst_encPair, decSnd_encPair, natSub_eq, natVal_bits,
          show natVal [true] = 1 from rfl]
        simp only [Nat.add_sub_cancel]
        rw [show encPair (encPair (encZ r.num) (Nat.bits r.den)) (encList acc) =
          encList (encPair (encZ r.num) (Nat.bits r.den) :: acc) from rfl, clampTo_eq _ _ _ hlen1]
      rw [hst]
      obtain ⟨rest', hrest'⟩ := ih (encPair (encZ r.num) (Nat.bits r.den) :: acc) k' (by simp at hk; omega)
        (by simpa [List.reverse_cons, List.append_assoc] using hcap)
      exact ⟨rest', by simpa [List.reverse_cons, List.append_assoc] using hrest'⟩

/-- Parse `M ++ q` from `x` into flat `encList` of `n^2 + n` encoded rationals. -/
def parseMQ (x : List Bool) : List Bool :=
  let n := natNorm (decFst x)
  let rem := decSnd x
  let cap := x ++ x
  let cnt := natAdd (encPair (natMul (encPair n n)) n)
  let st := parseRatStep^[x.length] (encPair cap (encPair rem (encPair cnt [])))
  listRev (t222 st)

private lemma poly_comp_eq3b {f₁ f₂ g : List Bool → List Bool}
    (hf₁ : PolyTimeFun f₁) (hf₂ : PolyTimeFun f₂) (heq : ∀ x, f₂ (f₁ x) = g x) :
    PolyTimeFun g := by
  have h := poly_comp hf₁ hf₂
  rwa [show (f₂ ∘ f₁) = g from funext heq] at h

lemma poly_parseMQ : PolyTimeFun parseMQ := by
  have hn := poly_comp_eq3b poly_fst poly_natNorm (fun _ => rfl)
  have hcap := poly_append2 poly_id poly_id
  have hmul := poly_comp_eq3b (poly_pair hn hn) poly_natMul (fun _ => rfl)
  have hcnt := poly_comp_eq3b (poly_pair hmul hn) poly_natAdd (fun _ => rfl)
  have hinit := poly_pair hcap (poly_pair poly_snd (poly_pair hcnt (poly_const [])))
  have hbd : ∀ x i, i ≤ x.length →
      (parseRatStep^[i] (encPair (x ++ x) (encPair (decSnd x) (encPair (natAdd (encPair (natMul (encPair (natNorm (decFst x)) (natNorm (decFst x)))) (natNorm (decFst x)))) [])))).length ≤
        (16 * Polynomial.X + 16 : Polynomial ℕ).eval x.length := by
    intro x i _
    obtain ⟨rem', cnt', acc', heq, h1, h2, h3⟩ := parseRatStep_len_le i (x ++ x) (decSnd x)
      (natAdd (encPair (natMul (encPair (natNorm (decFst x)) (natNorm (decFst x)))) (natNorm (decFst x)))) [] (by simp)
    rw [heq]
    have hrem := decSnd_len_le x
    have hnl := le_trans (natNorm_length_le (decFst x)) (decFst_len_le x)
    have hcnt_le : (natAdd (encPair (natMul (encPair (natNorm (decFst x)) (natNorm (decFst x)))) (natNorm (decFst x)))).length ≤ 3 * x.length := by
      rw [natAdd_eq, natMul_eq, natVal_bits]
      apply bits_length_le_of_lt_pow
      have hnv := natVal_lt_pow (natNorm (decFst x))
      have hp : 2 ^ (natNorm (decFst x)).length ≤ 2 ^ x.length := Nat.pow_le_pow_right (by omega) hnl
      have h2x : 2 ^ (x.length + x.length + x.length) = 2 ^ x.length * 2 ^ x.length * 2 ^ x.length := by
        rw [pow_add, pow_add]
      rw [show 3 * x.length = x.length + x.length + x.length by omega, h2x]
      nlinarith [Nat.two_pow_pos x.length]
    simp only [encPair_length, List.length_append, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at *
    omega
  have hrun := poly_iter poly_parseRatStep poly_id hinit (16 * Polynomial.X + 16) hbd
  have hget := poly_comp_eq3b hrun poly_t222 (fun _ => rfl)
  exact poly_comp_eq3b hget poly_listRev (fun _ => rfl)

lemma parseMQ_eq (n : ℕ) (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) :
    let allRs : List ℚ := (List.finRange n).flatMap (fun i => (List.finRange n).map (M i)) ++ (List.finRange n).map q
    parseMQ (encodeInstance n M q) =
      encList (allRs.map (fun r => encPair (encZ r.num) (Nat.bits r.den))) := by
  intro allRs
  set x := encodeInstance n M q
  have hx_len := encodeInstance_length_ge n M q
  have hflat : allRs.flatMap encodeRat =
      (List.finRange n).flatMap (fun i => encodeVec (M i)) ++ encodeVec q := by
    simp only [allRs, List.flatMap_append, List.flatMap_map, encodeVec]
    congr 1
    have haux : ∀ ls : List (Fin n),
        (ls.flatMap fun i => (List.finRange n).map (M i)).flatMap encodeRat =
        ls.flatMap fun i => (List.finRange n).flatMap fun j => encodeRat (M i j) := by
      intro ls; induction ls with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, List.flatMap_append, List.flatMap_map, Function.comp_def, ih]
    exact haux (List.finRange n)
  have hall_len : allRs.length = n * n + n := by
    simp [allRs, List.length_flatMap]
  have hcnt_le : allRs.length ≤ x.length := by rw [hall_len]; dsimp only [x]; omega
  have hcap_le : (encList (allRs.reverse.map (fun r => encPair (encZ r.num) (Nat.bits r.den)) ++ [])).length ≤
      (x ++ x).length := by
    rw [List.append_nil, List.length_append]
    have hsum : ∀ l : List ℚ,
        (encList (l.map (fun r => encPair (encZ r.num) (Nat.bits r.den)))).length ≤
          2 * (l.flatMap encodeRat).length := by
      intro l; induction l with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, encList_cons, List.flatMap_cons, List.length_append]
        have hlen_p : (encPair (encPair (encZ r.num) (Nat.bits r.den))
            (encList (rs.map fun r => encPair (encZ r.num) (Nat.bits r.den)))).length =
            (encSelf (encPair (encZ r.num) (Nat.bits r.den))).length +
            (encList (rs.map fun r => encPair (encZ r.num) (Nat.bits r.den))).length := by
          simp [encPair]
        have := encRatItem_length_le r
        rw [hlen_p]; omega
    have hrev_len : (encList (allRs.reverse.map (fun r => encPair (encZ r.num) (Nat.bits r.den)))).length =
        (encList (allRs.map (fun r => encPair (encZ r.num) (Nat.bits r.den)))).length := by
      have : ∀ l : List (List Bool), (encList l.reverse).length = (encList l).length := by
        intro l; induction l with
        | nil => simp
        | cons y ys ih => simp [List.reverse_cons, encList_append, encList_cons, encPair_length, ih]; omega
      simpa [List.map_reverse] using this (allRs.map (fun r => encPair (encZ r.num) (Nat.bits r.den)))
    have hle_x : (allRs.flatMap encodeRat).length ≤ x.length := by
      rw [hflat]; simp [x, encodeInstance]
    rw [hrev_len]; exact le_trans (hsum allRs) (by omega)
  simp only [parseMQ, show x = encodeInstance n M q from rfl]
  rw [encodeInstance_eq_encPair, decFst_encPair, decSnd_encPair, natNorm_bits,
    natMul_eq, natAdd_eq, natVal_bits, natVal_bits, ← hall_len, ← hflat]
  have hsp := parseRatStep_spec allRs [] (x ++ x) [] x.length hcnt_le hcap_le
  rw [List.append_nil] at hsp
  obtain ⟨rest', hrest'⟩ := hsp
  have hsp' : parseRatStep^[x.length]
      (encPair (x ++ x) (encPair (allRs.flatMap encodeRat) (encPair (Nat.bits allRs.length) []))) =
      encPair (x ++ x) (encPair rest' (encPair [] (encList (allRs.reverse.map (fun r => encPair (encZ r.num) (Nat.bits r.den)))))) := by
    simpa [encList_nil, List.append_nil] using hrest'
  have hx_eq : encPair (Nat.bits n) (allRs.flatMap encodeRat) = x := by
    rw [hflat, ← encodeInstance_eq_encPair]
  rw [hx_eq, hsp']
  simp only [t222, decSnd_encPair, listRev_eq, ← List.map_reverse, List.reverse_reverse]


-- === sec3c_main.lean ===

/-! ### Part 3.3: Universal capped iteration (`poly_iter_cap`) -/

def capStep (step : List Bool → List Bool) (st : List Bool) : List Bool :=
  let cap := t1 st; let cur := t2 st
  encPair cap (clampTo cap (step cur) cur)

lemma poly_capStep {step : List Bool → List Bool} (hs : PolyTimeFun step) :
    PolyTimeFun (capStep step) :=
  poly_pair poly_t1 (poly_clampTo poly_t1 (poly_comp poly_t2 hs) poly_t2)

lemma capStep_len_le (step : List Bool → List Bool) (k : ℕ) (cap cur : List Bool) :
    ∃ cur', (capStep step)^[k] (encPair cap cur) = encPair cap cur' ∧
      cur'.length ≤ max cap.length cur.length := by
  induction k generalizing cur with
  | zero => exact ⟨cur, rfl, le_max_right _ _⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    simp only [capStep, t1, t2, decFst_encPair, decSnd_encPair]
    obtain ⟨cur', heq, hl⟩ := ih (clampTo cap (step cur) cur)
    have hc := clampTo_len_le cap (step cur) cur
    exact ⟨cur', heq, by omega⟩

lemma capStep_iter_eq (step : List Bool → List Bool) (k : ℕ) (cap cur : List Bool)
    (hb : ∀ i ≤ k, (step^[i] cur).length ≤ cap.length) :
    (capStep step)^[k] (encPair cap cur) = encPair cap (step^[k] cur) := by
  induction k generalizing cur with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [capStep, t1, t2, decFst_encPair, decSnd_encPair]
    rw [clampTo_eq cap (step cur) cur (hb 1 (by omega))]
    exact ih (step cur) (fun i hi => by
      have := hb (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)

def iterCap (step : List Bool → List Bool) (cap cList init : List Bool) : List Bool :=
  t2 ((capStep step)^[cList.length] (encPair cap init))

lemma poly_iterCap {step cList init cap : List Bool → List Bool}
    (hs : PolyTimeFun step) (hc : PolyTimeFun cList) (hi : PolyTimeFun init) (hcap : PolyTimeFun cap) :
    PolyTimeFun (fun x => iterCap step (cap x) (cList x) (init x)) := by
  obtain ⟨pC, hpC⟩ := poly_out_bound hcap
  obtain ⟨pI, hpI⟩ := poly_out_bound hi
  let B : Polynomial ℕ := 2 * pC + 2 + pC + pI
  have hbd : ∀ x i, i ≤ (cList x).length →
      ((capStep step)^[i] (encPair (cap x) (init x))).length ≤ B.eval x.length := by
    intro x i _
    obtain ⟨cur', heq, hl⟩ := capStep_len_le step i (cap x) (init x)
    rw [heq]
    have h1 := hpC x; have h2 := hpI x
    simp only [encPair_length, B, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_ofNat]
    omega
  exact poly_comp (poly_iter (poly_capStep hs) hc (poly_pair hcap hi) B hbd) poly_t2

lemma iterCap_eq (step : List Bool → List Bool) (cap cList init : List Bool)
    (hb : ∀ i ≤ cList.length, (step^[i] init).length ≤ cap.length) :
    iterCap step cap cList init = step^[cList.length] init := by
  simp [iterCap, capStep_iter_eq step cList.length cap init hb, t2, decSnd_encPair]

/-! ### Part 3.4: Useful `Nat` / `encList` arithmetic helpers -/

private lemma bits_zero_eq3 : Nat.bits 0 = [] := by decide

lemma bits_len_le_nat (n : ℕ) : (Nat.bits n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [bits_zero_eq3]
    · have hb : Nat.bits n = n.testBit 0 :: Nat.bits (n / 2) := by
        have := Nat.bits_append_bit (n / 2) (decide (n % 2 = 1)) (fun h0' => by simp; omega)
        have hbit : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
          cases hd : decide (n % 2 = 1) <;> simp [Nat.bit] at hd ⊢ <;> omega
        rw [hbit] at this; simpa [Nat.testBit_zero] using this
      rw [hb, List.length_cons]
      have := ih (n / 2) (by omega); omega

lemma encZ_len_le_of_natAbs_lt {z : ℤ} {k : ℕ} (h : z.natAbs < 2 ^ k) :
    (encZ z).length ≤ k + 1 := by
  simp [encZ]; have := bits_length_le_of_lt_pow h; omega

lemma encZ_len_le_of_natAbs_le {z : ℤ} {k : ℕ} (h : z.natAbs ≤ k) :
    (encZ z).length ≤ k + 1 := by
  simp [encZ]; have := le_trans (bits_len_le_nat z.natAbs) h; omega

lemma nat_prod_lt_pow_sum {α : Type} (l : List α) (f : α → ℕ) :
    (l.map f).prod ≤ 2 ^ (l.map (fun a => (Nat.bits (f a)).length)).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    have h1 : f a < 2 ^ (Nat.bits (f a)).length := by simpa [natVal_bits] using natVal_lt_pow (Nat.bits (f a))
    exact Nat.mul_le_mul (le_of_lt h1) ih

lemma fact_le_pow (m : ℕ) : m.factorial ≤ m ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ (le_trans ih (Nat.pow_le_pow_left (by omega) m))

/-! ### Part 3.5: Concrete polynomial caps `envBE` and `envBM` -/

def envBE (x : List Bool) : List Bool :=
  [false, false, false, false] ++ mkRepeat x (x ++ x)

def envBM (x : List Bool) : List Bool :=
  mkRepeat x (envBE x ++ envBE x ++ [false, false, false, false, false, false])

def envBCap (x : List Bool) : List Bool :=
  mkRepeat (List.replicate 16 false) (envBM x ++ x ++ [false, false, false, false])

lemma envBE_length (x : List Bool) : (envBE x).length = 2 * x.length * x.length + 4 := by
  simp [envBE, mkRepeat_length]; ring

lemma envBM_length (x : List Bool) :
    (envBM x).length = x.length * (2 * (envBE x).length + 6) := by
  simp only [envBM, mkRepeat_length, List.length_append, List.length_cons, List.length_nil]; ring

lemma envBCap_length (x : List Bool) :
    (envBCap x).length = 16 * ((envBM x).length + x.length + 4) := by
  simp [envBCap, mkRepeat_length]; ring

lemma poly_envBE : PolyTimeFun envBE :=
  poly_append2 (poly_const [false, false, false, false]) (poly_mkRepeat poly_id (poly_append2 poly_id poly_id))

lemma poly_envBM : PolyTimeFun envBM :=
  poly_mkRepeat poly_id (poly_append2 (poly_append2 poly_envBE poly_envBE) (poly_const [false, false, false, false, false, false]))

lemma poly_envBCap : PolyTimeFun envBCap :=
  poly_mkRepeat (poly_const (List.replicate 16 false))
    (poly_append2 (poly_append2 poly_envBM poly_id) (poly_const [false, false, false, false]))

/-! ### Part 3.6: Helper tuple builders and `natInc` / `natAddMul` -/

def natInc (a : List Bool) : List Bool := natAdd (encPair a [true])
def natDec (a : List Bool) : List Bool := natSub (encPair a [true])
def natAddMul (a b c : List Bool) : List Bool := natAdd (encPair (natMul (encPair a b)) c)

private lemma poly_comp_eq3c {f₁ f₂ g : List Bool → List Bool}
    (hf₁ : PolyTimeFun f₁) (hf₂ : PolyTimeFun f₂) (heq : ∀ x, f₂ (f₁ x) = g x) :
    PolyTimeFun g := by
  have h := poly_comp hf₁ hf₂
  rwa [show (f₂ ∘ f₁) = g from funext heq] at h

lemma poly_natInc : PolyTimeFun natInc := poly_comp_eq3c (poly_pair poly_id (poly_const [true])) poly_natAdd (fun _ => rfl)
lemma poly_natDec : PolyTimeFun natDec := poly_comp_eq3c (poly_pair poly_id (poly_const [true])) poly_natSub (fun _ => rfl)
lemma poly_natAddMul {fa fb fc : List Bool → List Bool}
    (ha : PolyTimeFun fa) (hb : PolyTimeFun fb) (hc : PolyTimeFun fc) :
    PolyTimeFun (fun x => natAddMul (fa x) (fb x) (fc x)) :=
  poly_comp_eq3c (poly_pair (poly_comp_eq3c (poly_pair ha hb) poly_natMul (fun _ => rfl)) hc) poly_natAdd (fun _ => rfl)

@[simp] lemma natInc_bits (n : ℕ) : natInc (Nat.bits n) = Nat.bits (n + 1) := by
  simp [natInc, natAdd_eq, natVal_bits]
@[simp] lemma natDec_bits (n : ℕ) : natDec (Nat.bits n) = Nat.bits (n - 1) := by
  simp [natDec, natSub_eq, natVal_bits]
@[simp] lemma natAddMul_bits (a b c : ℕ) :
    natAddMul (Nat.bits a) (Nat.bits b) (Nat.bits c) = Nat.bits (a * b + c) := by
  simp [natAddMul, natAdd_eq, natMul_eq, natVal_bits]

/-- List of indices of `true` bits in a mask of length `n`. -/
def maskIndices {n : ℕ} (S : Finset (Fin n)) : List (List Bool) :=
  ((List.finRange n).filter (fun i => decide (i ∈ S))).map (fun i => Nat.bits i.val)

lemma maskIndices_length {n : ℕ} (S : Finset (Fin n)) : (maskIndices S).length = S.card := by
  simp only [maskIndices, List.length_map]
  have hnodup : ((List.finRange n).filter (fun i => decide (i ∈ S))).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext i; simp [List.mem_filter]

lemma maskIndices_getD {n : ℕ} (S : Finset (Fin n)) (p : ℕ) (hp : p < S.card) :
    ∃ idx : Fin n, idx ∈ S ∧ (maskIndices S).getD p [] = Nat.bits idx.val := by
  have hl : p < ((List.finRange n).filter (fun i => decide (i ∈ S))).length := by
    have := maskIndices_length S; simp [maskIndices] at this; omega
  let idx := ((List.finRange n).filter (fun i => decide (i ∈ S)))[p]'hl
  have hmem : idx ∈ (List.finRange n).filter (fun i => decide (i ∈ S)) := List.getElem_mem hl
  refine ⟨idx, by simpa [List.mem_filter] using hmem, ?_⟩
  simp [maskIndices, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, idx]

lemma maskIndices_strictMono {n : ℕ} (S : Finset (Fin n)) :
    (((List.finRange n).filter (fun i => decide (i ∈ S))).map Fin.val).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  have hfr : (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) :=
    List.pairwise_iff_getElem.mpr (fun i j hi hj hij => by simpa using hij)
  exact hfr.filter _

/-- Canonical `e : Fin S.card ≃ S` given by the increasing order of `maskIndices S`. -/
noncomputable def maskEquiv {n : ℕ} (S : Finset (Fin n)) : Fin S.card ≃ S :=
  let l := (List.finRange n).filter (fun i => decide (i ∈ S))
  have hl : l.length = S.card := by
    have := maskIndices_length S; simp [maskIndices, l] at this ⊢; exact this
  have hnd : l.Nodup := (List.nodup_finRange n).filter _
  Equiv.ofBijective
    (fun p : Fin S.card => ⟨l[p.val]'(by omega), by
      have hm := List.getElem_mem (l := l) (by omega : p.val < l.length)
      exact (List.mem_filter.mp hm).2 |> of_decide_eq_true⟩)
    (by
      constructor
      · intro p q h
        have he := congrArg Subtype.val h
        have hidx := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨p.val, by omega⟩) (a₂ := ⟨q.val, by omega⟩) he
        exact Fin.ext (by injection hidx)
      · intro ⟨x, hx⟩
        have hm : x ∈ l := by simp [l, List.mem_filter, hx]
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
        exact ⟨⟨i, by omega⟩, rfl⟩)

lemma maskEquiv_getD {n : ℕ} (S : Finset (Fin n)) (p : Fin S.card) :
    (maskIndices S).getD p.val [] = Nat.bits (maskEquiv S p).val.val := by
  have hl : p.val < ((List.finRange n).filter (fun i => decide (i ∈ S))).length := by
    have := maskIndices_length S; simp [maskIndices] at this; omega
  simp only [maskIndices, maskEquiv, Equiv.ofBijective_apply, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
  rfl

/-- Flat integer matrix list in row-major order. -/
def matToList {m : ℕ} (T : Matrix (Fin m) (Fin (m + 1)) ℤ) : List (List Bool) :=
  (List.finRange m).flatMap fun i => (List.finRange (m + 1)).map fun j => encZ (T i j)

lemma matToList_length {m : ℕ} (T : Matrix (Fin m) (Fin (m + 1)) ℤ) :
    (matToList T).length = m * (m + 1) := by
  simp [matToList, List.length_flatMap]

lemma matToList_getD {m : ℕ} (T : Matrix (Fin m) (Fin (m + 1)) ℤ) (i : Fin m) (j : Fin (m + 1)) :
    (matToList T).getD (i.val * (m + 1) + j.val) [] = encZ (T i j) := by
  have h1 : ∀ (ls : List (Fin m)) (k : Fin m), k ∈ ls → ls.Nodup →
      ∀ (f : Fin m → List (List Bool)), (∀ r, (f r).length = m + 1) →
      (ls.flatMap f).getD (ls.idxOf k * (m + 1) + j.val) [] = (f k).getD j.val [] := by
    intro ls k hk hnd f hlen
    induction ls with
    | nil => cases hk
    | cons a as ih =>
      simp only [List.nodup_cons] at hnd
      by_cases hka : k = a
      · subst hka
        simp only [List.idxOf_cons_self, zero_mul, zero_add, List.flatMap_cons, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by rw [hlen k]; exact j.isLt)]
      · have hmem : k ∈ as := by cases hk with | head => exact absurd rfl hka | tail _ h => exact h
        simp only [List.idxOf_cons_ne as (Ne.symm hka), Nat.succ_mul, List.flatMap_cons,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [hlen a]; omega)]
        have hsub : as.idxOf k * (m + 1) + (m + 1) + j.val - (f a).length = as.idxOf k * (m + 1) + j.val := by
          rw [hlen a]; omega
        rw [hsub]
        simpa [List.getD_eq_getElem?_getD] using ih hmem hnd.2
  have hidx : (List.finRange m).idxOf i = i.val := by
    simpa using List.Nodup.idxOf_getElem (List.nodup_finRange m) i.val (by simpa using i.isLt)
  have h := h1 (List.finRange m) i (List.mem_finRange i) (List.nodup_finRange m)
    (fun r => (List.finRange (m + 1)).map fun c => encZ (T r c)) (fun _ => by simp)
  rw [hidx] at h
  have h2 := List.getElem_finRange (n := m + 1) (i := j.val) (by rw [List.length_finRange]; exact j.isLt)
  simp only [matToList, h, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by rw [List.length_finRange]; exact j.isLt : j.val < (List.finRange (m + 1)).length),
    Option.map_some, Option.getD_some]
  exact congrArg (fun c => encZ (T i c)) h2

lemma encList_matToList_len_le {m : ℕ} (T : Matrix (Fin m) (Fin (m + 1)) ℤ) (E : ℕ)
    (hE : ∀ i j, (encZ (T i j)).length ≤ E) :
    (encList (matToList T)).length ≤ m * (m + 1) * (2 * E + 2) := by
  have h := encList_length_le_mul (matToList T) E (fun item hitem => by
    simp only [matToList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hitem
    obtain ⟨i, j, rfl⟩ := hitem; exact hE i j)
  rwa [matToList_length] at h

/-! ### Part 3.7: Step-by-step `PolyTimeFun` pipeline (`extractS`, `rowProd`, `clearDenom`, `bareiss`, `encodeOut`) -/

-- Fix typo in poly_natAddMul signature (`hb : PolyTimeFun fb`).
-- Note: we simply inline `natMul`/`natAdd` where needed.

-- Step 1: extractS
-- State: encPair (encPair n mask_rem) (encPair i (encPair m S_rev))
def extStep (st : List Bool) : List Bool :=
  let n := t1 (t1 st); let mrem := t2 (t1 st)
  let i := t1 (t2 st); let m := t1 (t2 (t2 st)); let srev := t2 (t2 (t2 st))
  if (natLt (encPair i n)).head? == some true then
    let i1 := natInc i
    if mrem.head? == some true then
      encPair (encPair n mrem.tail) (encPair i1 (encPair (natInc m) (encPair i srev)))
    else
      encPair (encPair n mrem.tail) (encPair i1 (encPair m srev))
  else st

lemma poly_extStep : PolyTimeFun extStep := by
  have hn := poly_comp_eq3c poly_t1 poly_t1 (fun _ => rfl)
  have hmrem := poly_comp_eq3c poly_t1 poly_t2 (fun _ => rfl)
  have hi := poly_comp_eq3c poly_t2 poly_t1 (fun _ => rfl)
  have hm := poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hsrev := poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hi1 := poly_comp_eq3c hi poly_natInc (fun _ => rfl)
  have hbt := poly_pair (poly_pair hn (poly_tail1 hmrem)) (poly_pair hi1 (poly_pair (poly_comp_eq3c hm poly_natInc (fun _ => rfl)) (poly_pair hi hsrev)))
  have hbf := poly_pair (poly_pair hn (poly_tail1 hmrem)) (poly_pair hi1 (poly_pair hm hsrev))
  convert poly_cond (poly_comp_eq3c (poly_pair hi hn) poly_natLt (fun _ => rfl)) (poly_cond (poly_headTrue1 hmrem) hbt hbf) poly_id using 1
  funext st; simp [extStep]

def extractS (inp : List Bool) : List Bool :=
  let x := t1 inp; let mask := t21 inp; let n := natNorm (t22 inp)
  let st := iterCap extStep (envBCap x) x (encPair (encPair n mask) (encPair [] (encPair [] [])))
  encPair (t1 (t2 (t2 st))) (listRev (t2 (t2 (t2 st))))

lemma poly_extractS : PolyTimeFun extractS := by
  have hcap := poly_comp_eq3c poly_t1 poly_envBCap (fun _ => rfl)
  have hinit := poly_pair (poly_pair (poly_comp_eq3c poly_t22 poly_natNorm (fun _ => rfl)) poly_t21)
    (poly_pair (poly_const []) (poly_pair (poly_const []) (poly_const [])))
  have hst := poly_iterCap poly_extStep poly_t1 hinit hcap
  have ht2 := poly_comp_eq3c (poly_comp_eq3c hst poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  exact poly_pair (poly_comp_eq3c ht2 poly_t1 (fun _ => rfl))
    (poly_comp_eq3c (poly_comp_eq3c ht2 poly_t2 (fun _ => rfl)) poly_listRev (fun _ => rfl))

lemma extStep_spec {n : ℕ} (S : Finset (Fin n)) (x : List Bool)
    (hn : n ≤ x.length) (hcap_le : ∀ i m : ℕ, i ≤ n → m ≤ n →
      (encPair (encPair (Nat.bits n) ((List.finRange n).drop i |>.map fun j => decide (j ∈ S)))
        (encPair (Nat.bits i) (encPair (Nat.bits m)
          (encList (((List.finRange n).take i).filter (fun j => decide (j ∈ S)) |>.reverse.map (fun j => Nat.bits j.val)))))).length ≤
        (envBCap x).length) :
    extractS (encPair x (encPair ((List.finRange n).map fun j => decide (j ∈ S)) (Nat.bits n))) =
      encPair (Nat.bits S.card) (encList (maskIndices S)) := by
  simp only [extractS, t1, t21, t22, decFst_encPair, decSnd_encPair, natNorm_bits]
  let stOf : ℕ → List Bool := fun i =>
    let pref := (List.finRange n).take i |>.filter (fun j => decide (j ∈ S))
    encPair (encPair (Nat.bits n) ((List.finRange n).drop i |>.map fun j => decide (j ∈ S)))
      (encPair (Nat.bits i) (encPair (Nat.bits pref.length)
        (encList (pref.reverse.map (fun j => Nat.bits j.val)))))
  have hiter : ∀ k ≤ n, extStep^[k] (stOf 0) = stOf k := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [stOf, extStep, t1, t2, decFst_encPair, decSnd_encPair, natLt_eq, natVal_bits,
        show k < n by omega, decide_true, List.head?_cons, beq_self_eq_true, ↓reduceIte, natInc_bits]
      have hdrop : (List.finRange n).drop k = (⟨k, by omega⟩ : Fin n) :: (List.finRange n).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
      have htake : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
      rw [hdrop, htake, List.map_cons, List.head?_cons, List.tail_cons, List.filter_append, List.filter_singleton]
      by_cases hmem : (⟨k, by omega⟩ : Fin n) ∈ S
      · simp [hmem, List.reverse_append, encList_cons]
      · simp [hmem]
  have hfix : ∀ t, extStep^[t] (stOf n) = stOf n := by
    intro t; induction t with
    | zero => rfl
    | succ t iht =>
      rw [Function.iterate_succ_apply, show extStep (stOf n) = stOf n by
        simp [stOf, extStep, t1, t2, natLt_eq, natVal_bits]]
      exact iht
  have htot : ∀ i ≤ x.length, extStep^[i] (stOf 0) = stOf (min i n) := by
    intro i _
    by_cases h : i ≤ n
    · rw [min_eq_left h]; exact hiter i h
    · rw [min_eq_right (by omega), show i = (i - n) + n by omega,
        Function.iterate_add_apply, hiter n le_rfl, hfix]
  have hbd : ∀ i ≤ x.length, (extStep^[i] (stOf 0)).length ≤ (envBCap x).length := by
    intro i hi; rw [htot i hi]
    exact hcap_le (min i n) _ (Nat.min_le_right _ _) (by
      have := List.length_filter_le (fun j : Fin n => decide (j ∈ S)) ((List.finRange n).take (min i n))
      have htk := List.length_take_le (min i n) (List.finRange n)
      omega)
  have hinit_eq : encPair (encPair (Nat.bits n) ((List.finRange n).map fun j => decide (j ∈ S)))
      (encPair [] (encPair [] [])) = stOf 0 := by
    simp [stOf, bits_zero_eq3, encList_nil]
  rw [hinit_eq, iterCap_eq _ _ _ _ hbd, htot x.length le_rfl, min_eq_right hn]
  simp only [stOf, List.take_of_length_le (by simp : (List.finRange n).length ≤ n),
    t1, t2, decFst_encPair, decSnd_encPair, listRev_eq, ← List.map_reverse, List.reverse_reverse]
  have hl : ((List.finRange n).filter (fun j => decide (j ∈ S))).length = S.card := by
    have := maskIndices_length S; simp [maskIndices] at this; exact this
  rw [hl]; rfl

-- Helper: get entry of matrix T (flat encList) at (i, j) with width m+1
def matGet (T m i j : List Bool) : List Bool :=
  listGet (encPair T (natAdd (encPair (natMul (encPair i (natInc m))) j)))

lemma poly_matGet {fT fm fi fj : List Bool → List Bool}
    (hT : PolyTimeFun fT) (hm : PolyTimeFun fm) (hi : PolyTimeFun fi) (hj : PolyTimeFun fj) :
    PolyTimeFun (fun x => matGet (fT x) (fm x) (fi x) (fj x)) := by
  have hm1 := poly_comp_eq3c hm poly_natInc (fun _ => rfl)
  have hmul := poly_comp_eq3c (poly_pair hi hm1) poly_natMul (fun _ => rfl)
  have hadd := poly_comp_eq3c (poly_pair hmul hj) poly_natAdd (fun _ => rfl)
  exact poly_comp_eq3c (poly_pair hT hadd) poly_listGet (fun _ => rfl)

lemma matGet_eq {m : ℕ} (T : Matrix (Fin m) (Fin (m + 1)) ℤ) (i : Fin m) (j : Fin (m + 1)) :
    matGet (encList (matToList T)) (Nat.bits m) (Nat.bits i.val) (Nat.bits j.val) = encZ (T i j) := by
  simp only [matGet, natInc_bits, natMul_eq, natAdd_eq, natVal_bits]
  rw [listGet_eq _ _ (by rw [matToList_length]; nlinarith [i.isLt, j.isLt])]
  exact matToList_getD T i j

-- Step 2: rowProd (computes q[S_i].den * ∏_{j<m} M[S_i, S_j].den)
-- env = encPair MQ (encPair n (encPair m (encPair S_idx rowIdx)))
-- cur = encPair env (encPair j P)
def rowProdStep (st : List Bool) : List Bool :=
  let env := t1 st; let MQ := t1 env; let n := t1 (t2 env)
  let m := t1 (t2 (t2 env)); let S_idx := t1 (t2 (t2 (t2 env))); let rowIdx := t2 (t2 (t2 (t2 env)))
  let j := t1 (t2 st); let P := t2 (t2 st)
  if (natLt (encPair j m)).head? == some true then
    let colIdx := listGet (encPair S_idx j)
    let d := t2 (listGet (encPair MQ (natAdd (encPair (natMul (encPair rowIdx n)) colIdx))))
    encPair env (encPair (natInc j) (natMul (encPair P d)))
  else st

lemma poly_rowProdStep : PolyTimeFun rowProdStep := by
  have henv := poly_t1
  have hMQ := poly_comp_eq3c henv poly_t1 (fun _ => rfl)
  have hn := poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hm := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hS := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hrow := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hj := poly_comp_eq3c poly_t2 poly_t1 (fun _ => rfl)
  have hP := poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)
  have hcol := poly_comp_eq3c (poly_pair hS hj) poly_listGet (fun _ => rfl)
  have hidx := poly_comp_eq3c (poly_pair (poly_comp_eq3c (poly_pair hrow hn) poly_natMul (fun _ => rfl)) hcol) poly_natAdd (fun _ => rfl)
  have hd := poly_comp_eq3c (poly_comp_eq3c (poly_pair hMQ hidx) poly_listGet (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hnxt := poly_pair henv (poly_pair (poly_comp_eq3c hj poly_natInc (fun _ => rfl)) (poly_comp_eq3c (poly_pair hP hd) poly_natMul (fun _ => rfl)))
  convert poly_cond (poly_comp_eq3c (poly_pair hj hm) poly_natLt (fun _ => rfl)) hnxt poly_id using 1
  funext st; simp [rowProdStep]

def rowProd (x cap MQ n m S_idx rowIdx : List Bool) : List Bool :=
  let env := encPair MQ (encPair n (encPair m (encPair S_idx rowIdx)))
  let P0 := t2 (listGet (encPair MQ (natAdd (encPair (natMul (encPair n n)) rowIdx))))
  t2 (t2 (iterCap rowProdStep cap x (encPair env (encPair [] P0))))

lemma poly_rowProd {fx fcap fMQ fn fm fS frow : List Bool → List Bool}
    (hx : PolyTimeFun fx) (hcap : PolyTimeFun fcap) (hMQ : PolyTimeFun fMQ)
    (hn : PolyTimeFun fn) (hm : PolyTimeFun fm) (hS : PolyTimeFun fS) (frow' : PolyTimeFun frow) :
    PolyTimeFun (fun x => rowProd (fx x) (fcap x) (fMQ x) (fn x) (fm x) (fS x) (frow x)) := by
  have henv := poly_pair hMQ (poly_pair hn (poly_pair hm (poly_pair hS frow')))
  have hnn := poly_comp_eq3c (poly_pair hn hn) poly_natMul (fun _ => rfl)
  have hqidx := poly_comp_eq3c (poly_pair hnn frow') poly_natAdd (fun _ => rfl)
  have hP0 := poly_comp_eq3c (poly_comp_eq3c (poly_pair hMQ hqidx) poly_listGet (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hinit := poly_pair henv (poly_pair (poly_const []) hP0)
  have hrun := poly_iterCap poly_rowProdStep hx hinit hcap
  exact poly_comp_eq3c (poly_comp_eq3c hrun poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)

-- Step 3: clearDenom (builds flat encList T0 of size m*(m+1))
-- env = encPair x (encPair MQ (encPair n (encPair m S_idx)))
-- cur = encPair env (encPair i (encPair j acc_rev))
def clearStep (st : List Bool) : List Bool :=
  let env := t1 st; let x := t1 env; let cap := envBCap x
  let MQ := t1 (t2 env); let n := t1 (t2 (t2 env))
  let m := t1 (t2 (t2 (t2 env))); let S_idx := t2 (t2 (t2 (t2 env)))
  let i := t1 (t2 st); let j := t1 (t2 (t2 st)); let acc := t2 (t2 (t2 st))
  if (natLt (encPair i m)).head? == some true then
    let rowIdx := listGet (encPair S_idx i)
    let P := rowProd x cap MQ n m S_idx rowIdx
    let entry :=
      if (natLt (encPair j m)).head? == some true then
        let colIdx := listGet (encPair S_idx j)
        let r := listGet (encPair MQ (natAdd (encPair (natMul (encPair rowIdx n)) colIdx)))
        intMul (encPair (t1 r) (false :: t1 (natDivMod (encPair P (t2 r)))))
      else
        let r := listGet (encPair MQ (natAdd (encPair (natMul (encPair n n)) rowIdx)))
        intMul (encPair (intNeg (t1 r)) (false :: t1 (natDivMod (encPair P (t2 r)))))
    let i' := if (natLt (encPair j m)).head? == some true then i else natInc i
    let j' := if (natLt (encPair j m)).head? == some true then natInc j else []
    encPair env (encPair i' (encPair j' (encPair entry acc)))
  else st

lemma poly_clearStep : PolyTimeFun clearStep := by
  have henv := poly_t1
  have hx := poly_comp_eq3c henv poly_t1 (fun _ => rfl)
  have hcap := poly_comp_eq3c hx poly_envBCap (fun _ => rfl)
  have hMQ := poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hn := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hm := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hS := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hi := poly_comp_eq3c poly_t2 poly_t1 (fun _ => rfl)
  have hj := poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hacc := poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hrow := poly_comp_eq3c (poly_pair hS hi) poly_listGet (fun _ => rfl)
  have hP := poly_rowProd hx hcap hMQ hn hm hS hrow
  have hcol := poly_comp_eq3c (poly_pair hS hj) poly_listGet (fun _ => rfl)
  have hrM := poly_comp_eq3c (poly_pair hMQ (poly_comp_eq3c (poly_pair (poly_comp_eq3c (poly_pair hrow hn) poly_natMul (fun _ => rfl)) hcol) poly_natAdd (fun _ => rfl))) poly_listGet (fun _ => rfl)
  have hrq := poly_comp_eq3c (poly_pair hMQ (poly_comp_eq3c (poly_pair (poly_comp_eq3c (poly_pair hn hn) poly_natMul (fun _ => rfl)) hrow) poly_natAdd (fun _ => rfl))) poly_listGet (fun _ => rfl)
  have heM := poly_comp_eq3c (poly_pair (poly_comp_eq3c hrM poly_t1 (fun _ => rfl)) (poly_cons1 false (poly_comp_eq3c (poly_comp_eq3c (poly_pair hP (poly_comp_eq3c hrM poly_t2 (fun _ => rfl))) poly_natDivMod (fun _ => rfl)) poly_t1 (fun _ => rfl)))) poly_intMul (fun _ => rfl)
  have heq := poly_comp_eq3c (poly_pair (poly_comp_eq3c (poly_comp_eq3c hrq poly_t1 (fun _ => rfl)) poly_intNeg (fun _ => rfl)) (poly_cons1 false (poly_comp_eq3c (poly_comp_eq3c (poly_pair hP (poly_comp_eq3c hrq poly_t2 (fun _ => rfl))) poly_natDivMod (fun _ => rfl)) poly_t1 (fun _ => rfl)))) poly_intMul (fun _ => rfl)
  have hjlt := poly_comp_eq3c (poly_pair hj hm) poly_natLt (fun _ => rfl)
  have hentry := poly_cond hjlt heM heq
  have hi' := poly_cond hjlt hi (poly_comp_eq3c hi poly_natInc (fun _ => rfl))
  have hj' := poly_cond hjlt (poly_comp_eq3c hj poly_natInc (fun _ => rfl)) (poly_const [])
  have hnxt := poly_pair henv (poly_pair hi' (poly_pair hj' (poly_pair hentry hacc)))
  have := poly_cond (poly_comp_eq3c (poly_pair hi hm) poly_natLt (fun _ => rfl)) hnxt poly_id
  convert this using 1; funext st; simp [clearStep]

def clearDenom (x cap MQ n m S_idx : List Bool) : List Bool :=
  let env := encPair x (encPair MQ (encPair n (encPair m S_idx)))
  listRev (t2 (t2 (t2 (iterCap clearStep cap x (encPair env (encPair [] (encPair [] [])))))))

lemma poly_clearDenom {fx fcap fMQ fn fm fS : List Bool → List Bool}
    (hx : PolyTimeFun fx) (hcap : PolyTimeFun fcap) (hMQ : PolyTimeFun fMQ)
    (hn : PolyTimeFun fn) (hm : PolyTimeFun fm) (hS : PolyTimeFun fS) :
    PolyTimeFun (fun x => clearDenom (fx x) (fcap x) (fMQ x) (fn x) (fm x) (fS x)) := by
  have henv := poly_pair hx (poly_pair hMQ (poly_pair hn (poly_pair hm hS)))
  have hrun := poly_iterCap poly_clearStep hx (poly_pair henv (poly_pair (poly_const []) (poly_pair (poly_const []) (poly_const [])))) hcap
  have ht := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c hrun poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  exact poly_comp_eq3c ht poly_listRev (fun _ => rfl)

-- Step 4a: findPivot
-- env = encPair m (encPair k T); cur = encPair env (encPair r (encPair found pivR))
def findPivStep (st : List Bool) : List Bool :=
  let env := t1 st; let m := t1 env; let k := t1 (t2 env); let T := t2 (t2 env)
  let r := t1 (t2 st); let found := t1 (t2 (t2 st)); let pivR := t2 (t2 (t2 st))
  if (found.head? == some true) || !((natLt (encPair r m)).head? == some true) then st
  else if !((intIsZero (matGet T m r k)).head? == some true) then
    encPair env (encPair (natInc r) (encPair [true] r))
  else encPair env (encPair (natInc r) (encPair [false] pivR))

lemma poly_findPivStep : PolyTimeFun findPivStep := by
  have henv := poly_t1
  have hm := poly_comp_eq3c henv poly_t1 (fun _ => rfl)
  have hk := poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hT := poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hr := poly_comp_eq3c poly_t2 poly_t1 (fun _ => rfl)
  have hfound := poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hpivR := poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hstop := poly_or (poly_headTrue1 hfound) (poly_not (poly_comp_eq3c (poly_pair hr hm) poly_natLt (fun _ => rfl)))
  have hnz := poly_not (poly_comp_eq3c (poly_matGet hT hm hr hk) poly_intIsZero (fun _ => rfl))
  have hbt := poly_pair henv (poly_pair (poly_comp_eq3c hr poly_natInc (fun _ => rfl)) (poly_pair (poly_const [true]) hr))
  have hbf := poly_pair henv (poly_pair (poly_comp_eq3c hr poly_natInc (fun _ => rfl)) (poly_pair (poly_const [false]) hpivR))
  convert poly_cond hstop poly_id (poly_cond hnz hbt hbf) using 1
  funext st; simp [findPivStep]

def findPivot (x cap m k T : List Bool) : List Bool :=
  let env := encPair m (encPair k T)
  t2 (t2 (t2 (iterCap findPivStep cap x (encPair env (encPair k (encPair [false] k))))))

lemma poly_findPivot {fx fcap fm fk fT : List Bool → List Bool}
    (hx : PolyTimeFun fx) (hcap : PolyTimeFun fcap) (hm : PolyTimeFun fm) (fk' : PolyTimeFun fk) (hT : PolyTimeFun fT) :
    PolyTimeFun (fun x => findPivot (fx x) (fcap x) (fm x) (fk x) (fT x)) := by
  have henv := poly_pair hm (poly_pair fk' hT)
  have hrun := poly_iterCap poly_findPivStep hx (poly_pair henv (poly_pair fk' (poly_pair (poly_const [false]) fk'))) hcap
  exact poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c hrun poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)

-- Step 4b: swapRows (build T_sw of size m*(m+1))
-- env = encPair m (encPair k (encPair pivR T)); cur = encPair env (encPair i (encPair j acc))
def swapStep (st : List Bool) : List Bool :=
  let env := t1 st; let m := t1 env; let k := t1 (t2 env); let pivR := t1 (t2 (t2 env)); let T := t2 (t2 (t2 env))
  let i := t1 (t2 st); let j := t1 (t2 (t2 st)); let acc := t2 (t2 (t2 st))
  if (natLt (encPair i m)).head? == some true then
    let src := if (natEq (encPair i k)).head? == some true then pivR
               else if (natEq (encPair i pivR)).head? == some true then k else i
    let val := matGet T m src j
    let i' := if (natLt (encPair j m)).head? == some true then i else natInc i
    let j' := if (natLt (encPair j m)).head? == some true then natInc j else []
    encPair env (encPair i' (encPair j' (encPair val acc)))
  else st

lemma poly_swapStep : PolyTimeFun swapStep := by
  have henv := poly_t1
  have hm := poly_comp_eq3c henv poly_t1 (fun _ => rfl)
  have hk := poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hpivR := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hT := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hi := poly_comp_eq3c poly_t2 poly_t1 (fun _ => rfl)
  have hj := poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hacc := poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hsrc := poly_cond (poly_comp_eq3c (poly_pair hi hk) poly_natEq (fun _ => rfl)) hpivR
    (poly_cond (poly_comp_eq3c (poly_pair hi hpivR) poly_natEq (fun _ => rfl)) hk hi)
  have hval := poly_matGet hT hm hsrc hj
  have hjlt := poly_comp_eq3c (poly_pair hj hm) poly_natLt (fun _ => rfl)
  have hi' := poly_cond hjlt hi (poly_comp_eq3c hi poly_natInc (fun _ => rfl))
  have hj' := poly_cond hjlt (poly_comp_eq3c hj poly_natInc (fun _ => rfl)) (poly_const [])
  have := poly_cond (poly_comp_eq3c (poly_pair hi hm) poly_natLt (fun _ => rfl))
    (poly_pair henv (poly_pair hi' (poly_pair hj' (poly_pair hval hacc)))) poly_id
  convert this using 1; funext st; simp [swapStep]

def swapRows (x cap m k pivR T : List Bool) : List Bool :=
  let env := encPair m (encPair k (encPair pivR T))
  listRev (t2 (t2 (t2 (iterCap swapStep cap x (encPair env (encPair [] (encPair [] [])))))))

lemma poly_swapRows {fx fcap fm fk fpiv fT : List Bool → List Bool}
    (hx : PolyTimeFun fx) (hcap : PolyTimeFun fcap) (hm : PolyTimeFun fm)
    (hk : PolyTimeFun fk) (hpiv : PolyTimeFun fpiv) (hT : PolyTimeFun fT) :
    PolyTimeFun (fun x => swapRows (fx x) (fcap x) (fm x) (fk x) (fpiv x) (fT x)) := by
  have henv := poly_pair hm (poly_pair hk (poly_pair hpiv hT))
  have hrun := poly_iterCap poly_swapStep hx (poly_pair henv (poly_pair (poly_const []) (poly_pair (poly_const []) (poly_const [])))) hcap
  have ht := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c hrun poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  exact poly_comp_eq3c ht poly_listRev (fun _ => rfl)

-- Step 4c: elimStep (Bareiss elimination at stage k)
-- env = encPair m (encPair k (encPair prev (encPair pivot Tsw))); cur = encPair env (encPair i (encPair j acc))
def elimCellStep (st : List Bool) : List Bool :=
  let env := t1 st; let m := t1 env; let k := t1 (t2 env)
  let prev := t1 (t2 (t2 env)); let piv := t1 (t2 (t2 (t2 env))); let T := t2 (t2 (t2 (t2 env)))
  let i := t1 (t2 st); let j := t1 (t2 (t2 st)); let acc := t2 (t2 (t2 st))
  if (natLt (encPair i m)).head? == some true then
    let val :=
      if (natEq (encPair i k)).head? == some true then matGet T m k j
      else
        let a := intMul (encPair piv (matGet T m i j))
        let b := intMul (encPair (matGet T m i k) (matGet T m k j))
        intDivExact (encPair (intSub (encPair a b)) prev)
    let i' := if (natLt (encPair j m)).head? == some true then i else natInc i
    let j' := if (natLt (encPair j m)).head? == some true then natInc j else []
    encPair env (encPair i' (encPair j' (encPair val acc)))
  else st

lemma poly_elimCellStep : PolyTimeFun elimCellStep := by
  have henv := poly_t1
  have hm := poly_comp_eq3c henv poly_t1 (fun _ => rfl)
  have hk := poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hprev := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hpiv := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hT := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hi := poly_comp_eq3c poly_t2 poly_t1 (fun _ => rfl)
  have hj := poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hacc := poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have htij := poly_matGet hT hm hi hj
  have htik := poly_matGet hT hm hi hk
  have htkj := poly_matGet hT hm hk hj
  have ha := poly_comp_eq3c (poly_pair hpiv htij) poly_intMul (fun _ => rfl)
  have hb := poly_comp_eq3c (poly_pair htik htkj) poly_intMul (fun _ => rfl)
  have hdiv := poly_comp_eq3c (poly_pair (poly_comp_eq3c (poly_pair ha hb) poly_intSub (fun _ => rfl)) hprev) poly_intDivExact (fun _ => rfl)
  have hval := poly_cond (poly_comp_eq3c (poly_pair hi hk) poly_natEq (fun _ => rfl)) htkj hdiv
  have hjlt := poly_comp_eq3c (poly_pair hj hm) poly_natLt (fun _ => rfl)
  have hi' := poly_cond hjlt hi (poly_comp_eq3c hi poly_natInc (fun _ => rfl))
  have hj' := poly_cond hjlt (poly_comp_eq3c hj poly_natInc (fun _ => rfl)) (poly_const [])
  have := poly_cond (poly_comp_eq3c (poly_pair hi hm) poly_natLt (fun _ => rfl))
    (poly_pair henv (poly_pair hi' (poly_pair hj' (poly_pair hval hacc)))) poly_id
  convert this using 1; funext st; simp [elimCellStep]

def bareissOuterStep (st : List Bool) : List Bool :=
  let env := t1 st; let x := t1 env; let cap := envBCap x; let m := t2 env
  let k := t1 (t2 st); let prev := t1 (t2 (t2 st)); let T := t2 (t2 (t2 st))
  if (natLt (encPair k m)).head? == some true then
    let pivR := findPivot x cap m k T
    let Tsw := swapRows x cap m k pivR T
    let piv := matGet Tsw m k k
    if (intIsZero prev).head? == some true || (intIsZero piv).head? == some true then st
    else
      let eenv := encPair m (encPair k (encPair prev (encPair piv Tsw)))
      let Tnxt := listRev (t2 (t2 (t2 (iterCap elimCellStep cap x (encPair eenv (encPair [] (encPair [] [])))))))
      encPair env (encPair (natInc k) (encPair piv Tnxt))
  else st

lemma poly_bareissOuterStep : PolyTimeFun bareissOuterStep := by
  have henv := poly_t1
  have hx := poly_comp_eq3c henv poly_t1 (fun _ => rfl)
  have hcap := poly_comp_eq3c hx poly_envBCap (fun _ => rfl)
  have hm := poly_comp_eq3c henv poly_t2 (fun _ => rfl)
  have hk := poly_comp_eq3c poly_t2 poly_t1 (fun _ => rfl)
  have hprev := poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hT := poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hpivR := poly_findPivot hx hcap hm hk hT
  have hTsw := poly_swapRows hx hcap hm hk hpivR hT
  have hpiv := poly_matGet hTsw hm hk hk
  have hbad := poly_or (poly_comp_eq3c hprev poly_intIsZero (fun _ => rfl)) (poly_comp_eq3c hpiv poly_intIsZero (fun _ => rfl))
  have heenv := poly_pair hm (poly_pair hk (poly_pair hprev (poly_pair hpiv hTsw)))
  have hrun := poly_iterCap poly_elimCellStep hx (poly_pair heenv (poly_pair (poly_const []) (poly_pair (poly_const []) (poly_const [])))) hcap
  have hTnxt := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c hrun poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_listRev (fun _ => rfl)
  have hnxt := poly_pair henv (poly_pair (poly_comp_eq3c hk poly_natInc (fun _ => rfl)) (poly_pair hpiv hTnxt))
  convert poly_cond (poly_comp_eq3c (poly_pair hk hm) poly_natLt (fun _ => rfl)) (poly_cond hbad poly_id hnxt) poly_id using 1
  funext st; simp [bareissOuterStep]

def bareissRun (x cap m T0 : List Bool) : List Bool :=
  let env := encPair x m
  t2 (t2 (t2 (iterCap bareissOuterStep cap x (encPair env (encPair [] (encPair [false, true] T0))))))

lemma poly_bareissRun {fx fcap fm fT0 : List Bool → List Bool}
    (hx : PolyTimeFun fx) (hcap : PolyTimeFun fcap) (hm : PolyTimeFun fm) (hT0 : PolyTimeFun fT0) :
    PolyTimeFun (fun x => bareissRun (fx x) (fcap x) (fm x) (fT0 x)) := by
  have henv := poly_pair hx hm
  have hrun := poly_iterCap poly_bareissOuterStep hx
    (poly_pair henv (poly_pair (poly_const []) (poly_pair (poly_const [false, true]) hT0))) hcap
  exact poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c hrun poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)

-- Step 5: encodeOutput
-- env = encPair n (encPair m T); cur = encPair env (encPair mrem (encPair i (encPair pos acc)))
def outStep (st : List Bool) : List Bool :=
  let env := t1 st; let n := t1 env; let m := t1 (t2 env); let T := t2 (t2 env)
  let mrem := t1 (t2 st); let i := t1 (t2 (t2 st))
  let pos := t1 (t2 (t2 (t2 st))); let acc := t2 (t2 (t2 (t2 st)))
  if (natLt (encPair i n)).head? == some true then
    if mrem.head? == some true then
      let num0 := matGet T m pos m
      let den0 := matGet T m pos pos
      let num := if den0.head? == some true then intNeg num0 else num0
      let den := intAbs den0
      let item := encRatRed (encPair num den)
      encPair env (encPair mrem.tail (encPair (natInc i) (encPair (natInc pos) (encPair item acc))))
    else
      let z := [false, false, false, true, true, false, false]
      encPair env (encPair mrem.tail (encPair (natInc i) (encPair pos (encPair z acc))))
  else st

lemma poly_outStep : PolyTimeFun outStep := by
  have henv := poly_t1
  have hn := poly_comp_eq3c henv poly_t1 (fun _ => rfl)
  have hm := poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hT := poly_comp_eq3c (poly_comp_eq3c henv poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hmrem := poly_comp_eq3c poly_t2 poly_t1 (fun _ => rfl)
  have hi := poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hpos := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t1 (fun _ => rfl)
  have hacc := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c poly_t2 poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  have hnum0 := poly_matGet hT hm hpos hm
  have hden0 := poly_matGet hT hm hpos hpos
  have hnum := poly_cond (poly_headTrue1 hden0) (poly_comp_eq3c hnum0 poly_intNeg (fun _ => rfl)) hnum0
  have hden := poly_comp_eq3c hden0 poly_intAbs (fun _ => rfl)
  have hitem := poly_comp_eq3c (poly_pair hnum hden) poly_encRatRed (fun _ => rfl)
  have hbt := poly_pair henv (poly_pair (poly_tail1 hmrem) (poly_pair (poly_comp_eq3c hi poly_natInc (fun _ => rfl))
    (poly_pair (poly_comp_eq3c hpos poly_natInc (fun _ => rfl)) (poly_pair hitem hacc))))
  have hbf := poly_pair henv (poly_pair (poly_tail1 hmrem) (poly_pair (poly_comp_eq3c hi poly_natInc (fun _ => rfl))
    (poly_pair hpos (poly_pair (poly_const [false, false, false, true, true, false, false]) hacc))))
  convert poly_cond (poly_comp_eq3c (poly_pair hi hn) poly_natLt (fun _ => rfl)) (poly_cond (poly_headTrue1 hmrem) hbt hbf) poly_id using 1
  funext st; simp [outStep]

def solveFromMask (inp : List Bool) : List Bool :=
  let mask := t1 inp; let x := t2 inp
  let n := natNorm (t1 x)
  let cap := envBCap x
  let MQ := parseMQ x
  let mS := extractS (encPair x (encPair mask n))
  let m := t1 mS; let S_idx := t2 mS
  let T0 := clearDenom x cap MQ n m S_idx
  let Tm := bareissRun x cap m T0
  let oenv := encPair n (encPair m Tm)
  listConcat (listRev (t2 (t2 (t2 (t2 (iterCap outStep cap x (encPair oenv (encPair mask (encPair [] (encPair [] []))))))))))

lemma poly_solveFromMask : PolyTimeFun solveFromMask := by
  have hmask := poly_t1; have hx := poly_t2
  have hn := poly_comp_eq3c (poly_comp_eq3c hx poly_t1 (fun _ => rfl)) poly_natNorm (fun _ => rfl)
  have hcap := poly_comp_eq3c hx poly_envBCap (fun _ => rfl)
  have hMQ := poly_comp_eq3c hx poly_parseMQ (fun _ => rfl)
  have hmS := poly_comp_eq3c (poly_pair hx (poly_pair hmask hn)) poly_extractS (fun _ => rfl)
  have hm := poly_comp_eq3c hmS poly_t1 (fun _ => rfl)
  have hS := poly_comp_eq3c hmS poly_t2 (fun _ => rfl)
  have hT0 := poly_clearDenom hx hcap hMQ hn hm hS
  have hTm := poly_bareissRun hx hcap hm hT0
  have hoenv := poly_pair hn (poly_pair hm hTm)
  have hinit := poly_pair hoenv (poly_pair hmask (poly_pair (poly_const []) (poly_pair (poly_const []) (poly_const []))))
  have hrun := poly_iterCap poly_outStep hx hinit hcap
  have ht := poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c (poly_comp_eq3c hrun poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)) poly_t2 (fun _ => rfl)
  exact poly_comp_eq3c (poly_comp_eq3c ht poly_listRev (fun _ => rfl)) poly_listConcat (fun _ => rfl)


-- === sec3d_final.lean ===

/-! ### Helper: `envBCap` numeric lower bounds for `x = encodeInstance n M q` -/

private lemma bits_zero_eq4 : Nat.bits 0 = [] := by decide

lemma envBCap_ge {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) :
    let x := encodeInstance n M q
    let L := x.length
    2 ≤ L ∧ n ≤ L ∧ n * (n + 1) ≤ L ∧
    16 * (envBM x).length + 16 * L + 64 = (envBCap x).length ∧
    L * (4 * L + 16) ≤ (envBM x).length := by
  intro x L
  have hx := encodeInstance_length_ge n M q
  change 5 * (n * n) + 5 * n + 2 ≤ L at hx
  have hL2 : 2 ≤ L := by omega
  have hnn : n * (n + 1) ≤ L := by nlinarith
  have hnL : n ≤ L := by nlinarith
  have hBM := envBM_length x
  have hBE := envBE_length x
  have hBC := envBCap_length x
  refine ⟨hL2, hnL, hnn, by rw [hBC]; ring, ?_⟩
  rw [hBM, hBE]; nlinarith

lemma allRs_getD_M {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) (i j : Fin n) :
    let allRs : List ℚ := (List.finRange n).flatMap (fun r => (List.finRange n).map (M r)) ++ (List.finRange n).map q
    (allRs.map (fun r => encPair (encZ r.num) (Nat.bits r.den))).getD (i.val * n + j.val) [] =
      encPair (encZ (M i j).num) (Nat.bits (M i j).den) := by
  intro allRs
  have hMlen : ((List.finRange n).flatMap (fun r => (List.finRange n).map (M r))).length = n * n := by
    simp [List.length_flatMap]
  have hlt : i.val * n + j.val < n * n := by nlinarith [i.isLt, j.isLt]
  rw [List.map_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hMlen, hlt])]
  have hflat : ∀ (ls : List (Fin n)) (k : Fin n), k ∈ ls → ls.Nodup →
      ∀ (f : Fin n → List (List Bool)), (∀ r, (f r).length = n) →
      (ls.flatMap f).getD (ls.idxOf k * n + j.val) [] = (f k).getD j.val [] := by
    intro ls k hk hnd f hlen
    induction ls with
    | nil => cases hk
    | cons a as ih =>
      simp only [List.nodup_cons] at hnd
      by_cases hka : k = a
      · subst hka
        simp only [List.idxOf_cons_self, zero_mul, zero_add, List.flatMap_cons, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by rw [hlen k]; exact j.isLt)]
      · have hmem : k ∈ as := by cases hk with | head => exact absurd rfl hka | tail _ h => exact h
        simp only [List.idxOf_cons_ne as (Ne.symm hka), Nat.succ_mul, List.flatMap_cons,
          List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [hlen a]; omega)]
        rw [show as.idxOf k * n + n + j.val - (f a).length = as.idxOf k * n + j.val by rw [hlen a]; omega]
        simpa [List.getD_eq_getElem?_getD] using ih hmem hnd.2
  have hidx : (List.finRange n).idxOf i = i.val := by
    simpa using (List.Nodup.idxOf_getElem (List.nodup_finRange n) i.val (by simpa using i.isLt)).symm
  have h := hflat (List.finRange n) i (List.mem_finRange i) (List.nodup_finRange n)
    (fun r => (List.finRange n).map (fun c => encPair (encZ (M r c).num) (Nat.bits (M r c).den)))
    (fun _ => by simp)
  rw [hidx] at h
  simp only [List.map_flatMap, List.map_map, Function.comp_def, ← List.getD_eq_getElem?_getD] at h ⊢
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]; simp

lemma allRs_getD_q {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) (i : Fin n) :
    let allRs : List ℚ := (List.finRange n).flatMap (fun r => (List.finRange n).map (M r)) ++ (List.finRange n).map q
    (allRs.map (fun r => encPair (encZ r.num) (Nat.bits r.den))).getD (n * n + i.val) [] =
      encPair (encZ (q i).num) (Nat.bits (q i).den) := by
  intro allRs
  have hMlen : (((List.finRange n).flatMap (fun r => (List.finRange n).map (M r))).map
      (fun r => encPair (encZ r.num) (Nat.bits r.den))).length = n * n := by
    simp [List.length_flatMap]
  rw [List.map_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [hMlen]; omega)]
  rw [hMlen, show n * n + i.val - n * n = i.val by omega, List.map_map,
    List.getElem?_eq_getElem (by simp)]
  simp

private lemma list_sum_map_eq_finset_sum {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup) (g : α → ℕ) :
    (l.map g).sum = ∑ a ∈ l.toFinset, g a := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.nodup_cons] at hnd
    have hnot : a ∉ as.toFinset := by rw [List.mem_toFinset]; exact hnd.1
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot, ih hnd.2]

private lemma list_prod_map_eq_finset_prod {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup) (g : α → ℕ) :
    (l.map g).prod = ∏ a ∈ l.toFinset, g a := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.nodup_cons] at hnd
    have hnot : a ∉ as.toFinset := by rw [List.mem_toFinset]; exact hnd.1
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert hnot, ih hnd.2]

lemma list_prod_den_lt_encodeVec {n : ℕ} (v : Fin n → ℚ) (l : List (Fin n)) (hnd : l.Nodup) :
    (l.map (fun j => (Nat.bits (v j).den).length)).sum ≤ (encodeVec v).length := by
  have hsub : ∀ (s : List (Fin n)), s.Nodup → (∀ j ∈ s, j ∈ List.finRange n) →
      (s.map (fun j => (Nat.bits (v j).den).length)).sum ≤
      ((List.finRange n).map (fun j => (encodeRat (v j)).length)).sum := by
    intro s hs _
    have h1 : (s.map (fun j => (Nat.bits (v j).den).length)).sum ≤
        (s.map (fun j => (encodeRat (v j)).length)).sum :=
      List.sum_le_sum (fun j _ => by simp [encodeRat, encodeInt, encodeNat]; omega)
    have h2 : (s.map (fun j => (encodeRat (v j)).length)).sum ≤
        ((List.finRange n).map (fun j => (encodeRat (v j)).length)).sum := by
      have : s.toFinset ⊆ (List.finRange n).toFinset := by intro j _; simp
      rw [list_sum_map_eq_finset_sum s hs, list_sum_map_eq_finset_sum _ (List.nodup_finRange n)]
      exact Finset.sum_le_sum_of_subset this
    exact le_trans h1 h2
  have heq : (encodeVec v).length = ((List.finRange n).map (fun j => (encodeRat (v j)).length)).sum := by
    simp [encodeVec, List.length_flatMap]
  rw [heq]; exact hsub l hnd (fun _ _ => List.mem_finRange _)

lemma list_flat_row_len_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) (r : Fin n) :
    (encodeVec (M r)).length + (encodeRat (q r)).length ≤ (encodeInstance n M q).length := by
  have hMr : (encodeVec (M r)).length ≤ ((List.finRange n).flatMap (fun i => encodeVec (M i))).length := by
    have : ∀ l : List (Fin n), r ∈ l → (encodeVec (M r)).length ≤ (l.flatMap (fun i => encodeVec (M i))).length := by
      intro l hr; induction l with
      | nil => cases hr
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append]
        cases hr with
        | head => omega
        | tail _ h => have := ih h; omega
    exact this (List.finRange n) (List.mem_finRange r)
  have hqr : (encodeRat (q r)).length ≤ (encodeVec q).length := by
    have : ∀ l : List (Fin n), r ∈ l → (encodeRat (q r)).length ≤ (l.flatMap (fun i => encodeRat (q i))).length := by
      intro l hr; induction l with
      | nil => cases hr
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append]
        cases hr with
        | head => omega
        | tail _ h => have := ih h; omega
    exact this (List.finRange n) (List.mem_finRange r)
  simp only [encodeInstance, List.length_append]; omega

/-- Canonical denominator-cleared matrix `T0` for the positive support `S`. -/
noncomputable def rowDenProd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n)) (i : Fin S.card) : ℕ :=
  let r := (maskEquiv S i).val
  (q r).den * ((List.finRange S.card).map fun j => (M r (maskEquiv S j).val).den).prod

lemma rowDenProd_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n)) (i : Fin S.card) : 0 < rowDenProd M q S i := by
  apply Nat.mul_pos (Rat.den_pos _)
  apply List.prod_pos
  intro x hx
  simp only [List.mem_map, List.mem_finRange, true_and] at hx
  obtain ⟨j, rfl⟩ := hx; exact Rat.den_pos _

lemma rowDenProd_bits_len_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n)) (i : Fin S.card) :
    (Nat.bits (rowDenProd M q S i)).length ≤ (encodeInstance n M q).length := by
  set r := (maskEquiv S i).val
  have hlt1 := nat_prod_lt_pow_sum (List.finRange S.card) (fun j => (M r (maskEquiv S j).val).den)
  have hsum_le : ((List.finRange S.card).map fun j => (Nat.bits (M r (maskEquiv S j).val).den).length).sum ≤
      (encodeVec (M r)).length := by
    have hnd : ((List.finRange S.card).map fun j => (maskEquiv S j).val).Nodup :=
      (List.nodup_finRange S.card).map (fun _ _ h => (maskEquiv S).injective (Subtype.ext h))
    simpa [List.map_map, Function.comp_def] using list_prod_den_lt_encodeVec (M r) _ hnd
  have hlt_q : (q r).den < 2 ^ (Nat.bits (q r).den).length := by
    simpa [natVal_bits] using natVal_lt_pow (Nat.bits (q r).den)
  have hq_le : (Nat.bits (q r).den).length ≤ (encodeRat (q r)).length := by
    simp [encodeRat, encodeInt, encodeNat]; omega
  have htot : rowDenProd M q S i < 2 ^ ((Nat.bits (q r).den).length +
      ((List.finRange S.card).map fun j => (Nat.bits (M r (maskEquiv S j).val).den).length).sum) := by
    rw [pow_add]; dsimp only [rowDenProd]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hlt1) (Nat.mul_lt_mul_of_pos_right hlt_q (Nat.two_pow_pos _))
  have hle := bits_length_le_of_lt_pow htot
  have hrow := list_flat_row_len_le M q r
  omega

noncomputable def clearMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n)) : Matrix (Fin S.card) (Fin (S.card + 1)) ℤ :=
  fun i j =>
    let r := (maskEquiv S i).val
    let P := rowDenProd M q S i
    Fin.lastCases
      (-(q r).num * ((P / (q r).den : ℕ) : ℤ))
      (fun j' => (M r (maskEquiv S j').val).num * ((P / (M r (maskEquiv S j').val).den : ℕ) : ℤ))
      j

lemma clearMat_entry_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n)) (i : Fin S.card) (j : Fin (S.card + 1)) :
    (clearMat M q S i j).natAbs < 2 ^ (encodeInstance n M q).length := by
  set r := (maskEquiv S i).val
  set P := rowDenProd M q S i
  have hsum_M : ((List.finRange S.card).map fun c => (Nat.bits (M r (maskEquiv S c).val).den).length).sum ≤
      (encodeVec (M r)).length := by
    have hnd : ((List.finRange S.card).map fun c => (maskEquiv S c).val).Nodup :=
      (List.nodup_finRange S.card).map (fun _ _ h => (maskEquiv S).injective (Subtype.ext h))
    simpa [List.map_map, Function.comp_def] using list_prod_den_lt_encodeVec (M r) _ hnd
  have hrow := list_flat_row_len_le M q r
  have hP_lt : P < 2 ^ ((Nat.bits (q r).den).length +
      ((List.finRange S.card).map fun c => (Nat.bits (M r (maskEquiv S c).val).den).length).sum) := by
    rw [pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (nat_prod_lt_pow_sum (List.finRange S.card) (fun c => (M r (maskEquiv S c).val).den)))
      (Nat.mul_lt_mul_of_pos_right (by simpa [natVal_bits] using natVal_lt_pow (Nat.bits (q r).den)) (Nat.two_pow_pos _))
  have hnum_lt : ∀ z : ℚ, z.num.natAbs < 2 ^ (Nat.bits z.num.natAbs).length := fun z => by
    simpa [natVal_bits] using natVal_lt_pow (Nat.bits z.num.natAbs)
  cases j using Fin.lastCases with
  | last =>
    simp only [clearMat, Fin.lastCases_last, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
    have h1 : P / (q r).den = ((List.finRange S.card).map fun c => (M r (maskEquiv S c).val).den).prod := by
      dsimp only [P, rowDenProd]; exact Nat.mul_div_cancel_left _ (Rat.den_pos _)
    rw [h1]
    have hprod_lt := nat_prod_lt_pow_sum (List.finRange S.card) (fun c => (M r (maskEquiv S c).val).den)
    have hql : (Nat.bits (q r).num.natAbs).length ≤ (encodeRat (q r)).length := by
      simp [encodeRat, encodeInt, encodeNat]; omega
    calc (q r).num.natAbs * _ < 2 ^ ((Nat.bits (q r).num.natAbs).length +
            ((List.finRange S.card).map fun c => (Nat.bits (M r (maskEquiv S c).val).den).length).sum) := by
          rw [pow_add]
          exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hprod_lt) (Nat.mul_lt_mul_of_pos_right (hnum_lt (q r)) (Nat.two_pow_pos _))
      _ ≤ 2 ^ (encodeInstance n M q).length := Nat.pow_le_pow_right (by omega) (by omega)
  | cast j' =>
    simp only [clearMat, Fin.lastCases_castSucc, Int.natAbs_mul, Int.natAbs_natCast]
    set c := (maskEquiv S j').val
    have h1 : P / (M r c).den = (q r).den *
        (((List.finRange S.card).erase j').map fun t => (M r (maskEquiv S t).val).den).prod := by
      have hsplit : ((List.finRange S.card).map fun t => (M r (maskEquiv S t).val).den).prod =
          (M r c).den * (((List.finRange S.card).erase j').map fun t => (M r (maskEquiv S t).val).den).prod := by
        rw [list_prod_map_eq_finset_prod _ (List.nodup_finRange S.card),
          list_prod_map_eq_finset_prod _ ((List.nodup_finRange S.card).erase j')]
        have ht1 : (List.finRange S.card).toFinset = Finset.univ := by ext t; simp
        have ht2 : ((List.finRange S.card).erase j').toFinset = Finset.univ.erase j' := by
          ext t; simp [List.Nodup.mem_erase_iff (List.nodup_finRange S.card)]
        rw [ht1, ht2]
        exact (Finset.mul_prod_erase Finset.univ (fun t : Fin S.card => (M r (maskEquiv S t).val).den) (Finset.mem_univ j')).symm
      dsimp only [P, rowDenProd]; rw [hsplit]
      rw [show (q r).den * ((M r c).den * (((List.finRange S.card).erase j').map fun t => (M r (maskEquiv S t).val).den).prod) =
        (M r c).den * ((q r).den * (((List.finRange S.card).erase j').map fun t => (M r (maskEquiv S t).val).den).prod) by ring]
      exact Nat.mul_div_cancel_left _ (Rat.den_pos _)
    rw [h1]
    have hsum_erase : (((List.finRange S.card).erase j').map fun t => (Nat.bits (M r (maskEquiv S t).val).den).length).sum +
        (Nat.bits (M r c).num.natAbs).length ≤ (encodeVec (M r)).length := by
      -- Bound directly via Finset.sum_erase_add on List.finRange n!
      have hsub := Finset.sum_le_sum_of_subset (s := (Finset.univ.erase j').image (fun t => (maskEquiv S t).val))
        (t := Finset.univ.erase c) (f := fun col : Fin n => (encodeRat (M r col)).length)
        (by intro col hcol; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hcol ⊢
            obtain ⟨t, htj, rfl⟩ := hcol
            intro heq; exact htj ((maskEquiv S).injective (Subtype.ext heq)))
      have hvec : (encodeVec (M r)).length = ∑ col : Fin n, (encodeRat (M r col)).length := by
        simp only [encodeVec, List.length_flatMap]
        rw [list_sum_map_eq_finset_sum _ (List.nodup_finRange n)]
        congr 1; ext col; simp
      have hsum1 : (((List.finRange S.card).erase j').map fun t => (Nat.bits (M r (maskEquiv S t).val).den).length).sum ≤
          ∑ col ∈ (Finset.univ.erase j').image (fun t => (maskEquiv S t).val), (encodeRat (M r col)).length := by
        rw [Finset.sum_image (fun _ _ _ _ h => (maskEquiv S).injective (Subtype.ext h))]
        have hl1 : (((List.finRange S.card).erase j').map fun t => (Nat.bits (M r (maskEquiv S t).val).den).length).sum =
            ∑ t ∈ Finset.univ.erase j', (Nat.bits (M r (maskEquiv S t).val).den).length := by
          rw [list_sum_map_eq_finset_sum _ ((List.nodup_finRange S.card).erase j')]
          congr 1; ext t; simp [List.Nodup.mem_erase_iff (List.nodup_finRange S.card)]
        rw [hl1]
        exact Finset.sum_le_sum fun t _ => by simp [encodeRat, encodeInt, encodeNat]; omega
      have hsplit_c : ∑ col ∈ Finset.univ.erase c, (encodeRat (M r col)).length + (encodeRat (M r c)).length =
          ∑ col : Fin n, (encodeRat (M r col)).length :=
        Finset.sum_erase_add _ _ (Finset.mem_univ c)
      have hnc : (Nat.bits (M r c).num.natAbs).length ≤ (encodeRat (M r c)).length := by
        simp [encodeRat, encodeInt, encodeNat]; omega
      omega
    have hq_le : (Nat.bits (q r).den).length ≤ (encodeRat (q r)).length := by
      simp [encodeRat, encodeInt, encodeNat]; omega
    have hlt_q : (q r).den < 2 ^ (Nat.bits (q r).den).length := by
      simpa [natVal_bits] using natVal_lt_pow (Nat.bits (q r).den)
    have hlt_er := nat_prod_lt_pow_sum ((List.finRange S.card).erase j') (fun t => (M r (maskEquiv S t).val).den)
    calc (M r c).num.natAbs * ((q r).den * _)
        < 2 ^ ((Nat.bits (M r c).num.natAbs).length + ((Nat.bits (q r).den).length + _)) := by
          rw [pow_add, pow_add]
          have hm1 := lt_of_le_of_lt (Nat.mul_le_mul_left _ hlt_er) (Nat.mul_lt_mul_of_pos_right hlt_q (Nat.two_pow_pos _))
          exact Nat.mul_lt_mul'' (hnum_lt (M r c)) hm1
      _ ≤ 2 ^ (encodeInstance n M q).length := Nat.pow_le_pow_right (by omega) (by omega)

lemma clearMat_eq_rat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n)) (i : Fin S.card) (j : Fin (S.card + 1)) :
    let r := (maskEquiv S i).val
    let P : ℚ := (rowDenProd M q S i : ℚ)
    (clearMat M q S i j : ℚ) =
      Fin.lastCases (P * (-q r)) (fun j' => P * M r (maskEquiv S j').val) j := by
  intro r P
  have hdvd_q : (q r).den ∣ rowDenProd M q S i := dvd_mul_right _ _
  have hdvd_M : ∀ j' : Fin S.card, (M r (maskEquiv S j').val).den ∣ rowDenProd M q S i := fun j' =>
    dvd_mul_of_dvd_right (List.dvd_prod (List.mem_map_of_mem (List.mem_finRange j'))) _
  have hcast_div : ∀ (z : ℚ), z.den ∣ rowDenProd M q S i →
      ((z.num * ((rowDenProd M q S i / z.den : ℕ) : ℤ) : ℤ) : ℚ) = P * z := by
    intro z hdv
    have hz : z = (z.num : ℚ) / (z.den : ℚ) := (Rat.num_div_den z).symm
    have hmul : ((rowDenProd M q S i / z.den : ℕ) : ℚ) * (z.den : ℚ) = P := by
      dsimp only [P]; rw [← Nat.cast_mul, Nat.div_mul_cancel hdv]
    have hden : (z.den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos z).ne'
    conv_rhs => rw [hz]
    rw [Int.cast_mul, Int.cast_natCast, ← hmul]; field_simp
  cases j using Fin.lastCases with
  | last =>
    simp only [clearMat, Fin.lastCases_last]
    have h1 := hcast_div (q r) hdvd_q
    push_cast at h1 ⊢; linarith
  | cast j' =>
    simp only [clearMat, Fin.lastCases_castSucc]
    exact hcast_div (M r (maskEquiv S j').val) (hdvd_M j')

/-- `bareissMat` entry length fits comfortably inside `envBE x` for all `k ≤ S.card`. -/
lemma bareissMat_encZ_len_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin S.card)) (k : ℕ) (hk : k ≤ S.card)
    (i : Fin S.card) (j : Fin (S.card + 1)) :
    (encZ (bareissMat ((clearMat M q S).submatrix σ id) k hk i j)).length ≤
      (envBE (encodeInstance n M q)).length := by
  let L := (encodeInstance n M q).length
  let m := S.card
  have hm_le : m ≤ n := by simpa [m] using Finset.card_le_univ S
  have ⟨_, hnL, _, _, _⟩ := envBCap_ge M q
  have hB0 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hbd := bareissMat_bound ((clearMat M q S).submatrix σ id) k hk (2 ^ L) hB0
    (fun r c => le_of_lt (clearMat_entry_bound M q S (σ r) c)) i j
  have hfact : m.factorial ≤ 2 ^ (m * L) := by
    calc m.factorial ≤ m ^ m := fact_le_pow m
      _ ≤ (2 ^ L) ^ m := Nat.pow_le_pow_left (le_trans (le_trans hm_le hnL) (le_of_lt Nat.lt_two_pow_self)) m
      _ = 2 ^ (m * L) := by rw [← pow_mul, mul_comm]
  have hpow : (2 ^ L) ^ m = 2 ^ (m * L) := by rw [← pow_mul, mul_comm]
  have hlt : (bareissMat ((clearMat M q S).submatrix σ id) k hk i j).natAbs < 2 ^ (2 * L * L + 1) := by
    calc _ ≤ m.factorial * (2 ^ L) ^ m := hbd
      _ ≤ 2 ^ (m * L) * 2 ^ (m * L) := Nat.mul_le_mul hfact (le_of_eq hpow)
      _ = 2 ^ (2 * m * L) := by rw [← pow_add]; congr 1; ring
      _ < 2 ^ (2 * L * L + 1) := Nat.pow_lt_pow_right (by omega) (by nlinarith)
  have h1 := encZ_len_le_of_natAbs_lt hlt
  refine le_trans h1 ?_
  rw [envBE_length]
  change 2 * L * L + 1 + 1 ≤ 2 * L * L + 4
  simp only [add_assoc]
  exact Nat.add_le_add_left (by norm_num) _

lemma bareissMat_encList_len_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin S.card)) (k : ℕ) (hk : k ≤ S.card) :
    (encList (matToList (bareissMat ((clearMat M q S).submatrix σ id) k hk))).length ≤
      (envBM (encodeInstance n M q)).length := by
  set x := encodeInstance n M q
  have ⟨_, _, hnn, _, _⟩ := envBCap_ge M q
  have hm_le : S.card ≤ n := by simpa using Finset.card_le_univ S
  have h1 := encList_matToList_len_le (bareissMat ((clearMat M q S).submatrix σ id) k hk) (envBE x).length
    (bareissMat_encZ_len_le M q S σ k hk)
  rw [envBM_length]
  have hmul : S.card * (S.card + 1) ≤ x.length := by nlinarith
  nlinarith

/-- Solution of `clearMat M q S` matches Cramer's rule on `A = M[S, S]`, `b = -q[S]`. -/
lemma clearMat_cramer_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n))
    (hdet : (M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).det ≠ 0) :
    let e := maskEquiv S
    let A0 : Matrix (Fin S.card) (Fin S.card) ℚ := fun i j => M (e i).val (e j).val
    let b0 : Fin S.card → ℚ := fun i => -q (e i).val
    A0.det ≠ 0 ∧
    (Matrix.submatrix (clearMat M q S) id Fin.castSucc).det ≠ 0 ∧
    ∀ p : Fin S.card,
      A0.cramer b0 p / A0.det =
        (M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).cramer (fun i : S => -q i) (e p) /
          (M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).det := by
  intro e A0 b0
  set A : Matrix S S ℚ := M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))
  have hA0 : A0 = Matrix.reindex e.symm e.symm A := by
    ext i j; simp [A0, A, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hA0det : A0.det = A.det := by rw [hA0, Matrix.det_reindex_self]
  have hA0ne : A0.det ≠ 0 := by rwa [hA0det]
  have hcm_eq : (Int.castRingHom ℚ).mapMatrix (Matrix.submatrix (clearMat M q S) id Fin.castSucc) =
      Matrix.diagonal (fun i => (rowDenProd M q S i : ℚ)) * A0 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      Int.coe_castRingHom, Matrix.diagonal_mul]
    have hc := clearMat_eq_rat M q S i j.castSucc
    simp only [Fin.lastCases_castSucc] at hc
    exact hc
  have hcmdet : (Matrix.submatrix (clearMat M q S) id Fin.castSucc).det ≠ 0 := by
    intro h0
    have hq : ((Int.castRingHom ℚ).mapMatrix (Matrix.submatrix (clearMat M q S) id Fin.castSucc)).det = 0 := by
      have := (Int.castRingHom ℚ).map_det (Matrix.submatrix (clearMat M q S) id Fin.castSucc)
      rw [h0, map_zero] at this; exact this.symm
    rw [hcm_eq, Matrix.det_mul, Matrix.det_diagonal] at hq
    have hdne : ∏ i : Fin S.card, (rowDenProd M q S i : ℚ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (rowDenProd_pos M q S i).ne'
    exact absurd hq (mul_ne_zero hdne hA0ne)
  refine ⟨hA0ne, hcmdet, fun p => ?_⟩
  have hmul : A0.mulVec (fun c => A.cramer (fun i : S => -q i) (e c)) = fun r => A0.det * b0 r := by
    ext r
    have hcr := congrFun (Matrix.mulVec_cramer A (fun i : S => -q i)) (e r)
    rw [hA0det]
    change ∑ c : Fin S.card, A0 r c * A.cramer (fun i : S => -q i) (e c) = A.det * (-q (e r).val)
    rw [show (∑ c : Fin S.card, A0 r c * A.cramer (fun i : S => -q i) (e c)) =
      ∑ s : S, A (e r) s * A.cramer (fun i : S => -q i) s from
        Equiv.sum_comp e (fun s : S => A (e r) s * A.cramer (fun i : S => -q i) s)]
    exact hcr
  have hmul0 := Matrix.mulVec_cramer A0 b0
  have huniq : (fun c => A0.cramer b0 c) = (fun c => A.cramer (fun i : S => -q i) (e c)) := by
    have heq : A0.mulVec (A0.cramer b0) = A0.mulVec (fun c => A.cramer (fun i : S => -q i) (e c)) := by
      rw [hmul0, hmul]; rfl
    have := congrArg A0⁻¹.mulVec heq
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A0 (isUnit_iff_ne_zero.mpr hA0ne),
      Matrix.one_mulVec, Matrix.one_mulVec] at this
    exact this
  rw [congrFun huniq p, hA0det]

/-! ### Part 3.8: Exact correctness of `rowProd`, `clearDenom`, `findPivot`, `swapRows`, `bareissRun`, `solveFromMask`, and `OMA.solution` -/

lemma maskIndices_encList_len_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n)) :
    (encList (maskIndices S)).length ≤ (envBM (encodeInstance n M q)).length := by
  set x := encodeInstance n M q
  have ⟨_, hnL, hnn, _, hBMge⟩ := envBCap_ge M q
  have hm_le : S.card ≤ n := by simpa using Finset.card_le_univ S
  have h1 := encList_length_le_mul (maskIndices S) x.length (fun item hitem => by
    simp only [maskIndices, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hitem
    obtain ⟨idx, _, rfl⟩ := hitem
    exact le_trans (bits_len_le_nat idx.val) (by have := idx.isLt; change n ≤ x.length at hnL; omega))
  rw [maskIndices_length] at h1
  nlinarith

lemma parseMQ_len_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ) :
    (parseMQ (encodeInstance n M q)).length ≤ 2 * (encodeInstance n M q).length := by
  set x := encodeInstance n M q
  set allRs : List ℚ := (List.finRange n).flatMap (fun i => (List.finRange n).map (M i)) ++ (List.finRange n).map q
  rw [parseMQ_eq]
  have hsum : ∀ l : List ℚ,
      (encList (l.map (fun r => encPair (encZ r.num) (Nat.bits r.den)))).length ≤
        2 * (l.flatMap encodeRat).length := by
    intro l; induction l with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, encList_cons, List.flatMap_cons, List.length_append]
      have hlen_p : (encPair (encPair (encZ r.num) (Nat.bits r.den))
          (encList (rs.map fun r => encPair (encZ r.num) (Nat.bits r.den)))).length =
          (encSelf (encPair (encZ r.num) (Nat.bits r.den))).length +
          (encList (rs.map fun r => encPair (encZ r.num) (Nat.bits r.den))).length := by
        simp [encPair]
      have := encRatItem_length_le r
      rw [hlen_p]; omega
  have hflat : allRs.flatMap encodeRat =
      (List.finRange n).flatMap (fun i => encodeVec (M i)) ++ encodeVec q := by
    simp only [allRs, List.flatMap_append, List.flatMap_map, encodeVec]
    congr 1
    have haux : ∀ ls : List (Fin n),
        (ls.flatMap fun i => (List.finRange n).map (M i)).flatMap encodeRat =
        ls.flatMap fun i => (List.finRange n).flatMap fun j => encodeRat (M i j) := by
      intro ls; induction ls with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, List.flatMap_append, List.flatMap_map, Function.comp_def, ih]
    exact haux (List.finRange n)
  have hle_x : (allRs.flatMap encodeRat).length ≤ x.length := by
    rw [hflat]; simp [x, encodeInstance]
  exact le_trans (hsum allRs) (by omega)

lemma rowProd_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n)) (i : Fin S.card) :
    let x := encodeInstance n M q
    rowProd x (envBCap x) (parseMQ x) (Nat.bits n) (Nat.bits S.card)
      (encList (maskIndices S)) (Nat.bits (maskEquiv S i).val.val) =
      Nat.bits (rowDenProd M q S i) := by
  intro x
  let L := x.length
  let m := S.card
  let MQ := parseMQ x
  let S_idx := encList (maskIndices S)
  let r := (maskEquiv S i).val
  let rowIdx := Nat.bits r.val
  let env := encPair MQ (encPair (Nat.bits n) (encPair (Nat.bits m) (encPair S_idx rowIdx)))
  obtain ⟨hL2, hnL, _, hBCeq, hBMge⟩ := envBCap_ge M q
  have hL2' : 2 ≤ L := hL2
  have hnL' : n ≤ L := hnL
  have hBCeq' : 16 * (envBM x).length + 16 * L + 64 = (envBCap x).length := hBCeq
  have hBMge' : L * (4 * L + 16) ≤ (envBM x).length := hBMge
  have hm_le : m ≤ n := by simpa [m] using Finset.card_le_univ S
  have hMQ_len : MQ.length ≤ 2 * L := parseMQ_len_le M q
  have hS_len : S_idx.length ≤ (envBM x).length := maskIndices_encList_len_le M q S
  have hn_len : (Nat.bits n).length ≤ L := le_trans (bits_len_le_nat n) hnL'
  have hm_len : (Nat.bits m).length ≤ L := le_trans (bits_len_le_nat m) (le_trans hm_le hnL')
  have hr_len : rowIdx.length ≤ L := le_trans (bits_len_le_nat r.val) (le_trans (le_of_lt r.isLt) hnL')
  have hP_len_tot : (Nat.bits (rowDenProd M q S i)).length ≤ L := rowDenProd_bits_len_le M q S i
  have henv_len : env.length ≤ 2 * (envBM x).length + 9 * L + 8 := by
    simp only [env, encPair_length]; omega
  let pOf : ℕ → ℕ := fun j =>
    (q r).den * (((List.finRange m).take j).map fun t => (M r (maskEquiv S t).val).den).prod
  have hp_dvd : ∀ j, pOf j ∣ rowDenProd M q S i := by
    intro j
    dsimp only [pOf, rowDenProd]
    apply Nat.mul_dvd_mul_left
    have hsp := (List.take_append_drop j (List.finRange m)).symm
    have hmap : ((List.finRange m).map fun t => (M r (maskEquiv S t).val).den) =
        (((List.finRange m).take j).map fun t => (M r (maskEquiv S t).val).den) ++
        (((List.finRange m).drop j).map fun t => (M r (maskEquiv S t).val).den) := by
      rw [← List.map_append, ← hsp]
    rw [hmap, List.prod_append]
    exact dvd_mul_right _ _
  have hp_len : ∀ j, (Nat.bits (pOf j)).length ≤ L := by
    intro j
    have hle : pOf j ≤ rowDenProd M q S i := Nat.le_of_dvd (rowDenProd_pos M q S i) (hp_dvd j)
    have := bits_length_le_of_lt_pow (lt_of_le_of_lt hle (by simpa [natVal_bits] using natVal_lt_pow (Nat.bits (rowDenProd M q S i))))
    omega
  let stOf : ℕ → List Bool := fun j => encPair env (encPair (Nat.bits j) (Nat.bits (pOf j)))
  have hiter : ∀ k ≤ m, rowProdStep^[k] (stOf 0) = stOf k := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [stOf, rowProdStep, env, t1, t2, decFst_encPair, decSnd_encPair,
        natLt_eq, natVal_bits, show k < m by omega, decide_true, List.head?_cons,
        beq_self_eq_true, ↓reduceIte, natInc_bits]
      have hcol : listGet (encPair S_idx (Nat.bits k)) = Nat.bits (maskEquiv S ⟨k, by omega⟩).val.val := by
        rw [listGet_eq _ _ (by rw [maskIndices_length]; omega)]
        exact maskEquiv_getD S ⟨k, by omega⟩
      have hMQ_get : listGet (encPair MQ (natAdd (encPair (natMul (encPair rowIdx (Nat.bits n)))
            (Nat.bits (maskEquiv S ⟨k, by omega⟩).val.val)))) =
          encPair (encZ (M r (maskEquiv S ⟨k, by omega⟩).val).num) (Nat.bits (M r (maskEquiv S ⟨k, by omega⟩).val).den) := by
        have hpmq : MQ = encList (((List.finRange n).flatMap (fun a => (List.finRange n).map (M a)) ++ (List.finRange n).map q).map
            (fun z => encPair (encZ z.num) (Nat.bits z.den))) := parseMQ_eq n M q
        rw [hpmq]
        simp only [rowIdx, natMul_eq, natAdd_eq, natVal_bits]
        rw [listGet_eq _ _ (by
          simp only [List.length_map, List.length_append, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]
          calc r.val * n + (maskEquiv S ⟨k, by omega⟩).val.val
              < r.val * n + n := Nat.add_lt_add_left (maskEquiv S ⟨k, by omega⟩).val.isLt _
            _ = (r.val + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n r.isLt
            _ ≤ n * n + n := Nat.le_add_right _ _)]
        exact allRs_getD_M M q r (maskEquiv S ⟨k, by omega⟩).val
      rw [hcol, hMQ_get, decSnd_encPair, natMul_eq, natVal_bits]
      refine congrArg (fun p => encPair env (encPair (Nat.bits (k + 1)) (Nat.bits p))) ?_
      dsimp only [pOf]
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
      simp only [Option.toList_some, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, List.getElem_finRange, natVal_bits, Fin.cast_mk]
      ring
  have hfix : ∀ t, rowProdStep^[t] (stOf m) = stOf m := by
    intro t; induction t with
    | zero => rfl
    | succ t iht =>
      rw [Function.iterate_succ_apply, show rowProdStep (stOf m) = stOf m by
        simp [stOf, rowProdStep, env, t1, t2, natLt_eq, natVal_bits]]
      exact iht
  have htot : ∀ k ≤ L, rowProdStep^[k] (stOf 0) = stOf (min k m) := by
    intro k _
    by_cases h : k ≤ m
    · rw [min_eq_left h]; exact hiter k h
    · rw [min_eq_right (by omega), show k = (k - m) + m by omega,
        Function.iterate_add_apply, hiter m le_rfl, hfix]
  have hbd : ∀ k ≤ L, (rowProdStep^[k] (stOf 0)).length ≤ (envBCap x).length := by
    intro k hk; rw [htot k hk]
    have hjl : (Nat.bits (min k m)).length ≤ L := le_trans (bits_len_le_nat _) (by omega)
    have hpl := hp_len (min k m)
    have hL_BM : L ≤ (envBM x).length := by
      have h1 : L * 1 ≤ L * (4 * L + 16) := Nat.mul_le_mul_left L (by omega)
      have h2 : L * 1 = L := mul_one L
      exact le_trans (le_of_eq h2.symm) (le_trans h1 hBMge')
    simp only [stOf, encPair_length]
    omega
  have hinit_eq : encPair env (encPair [] (t2 (listGet (encPair MQ (natAdd (encPair (natMul (encPair (Nat.bits n) (Nat.bits n))) rowIdx)))))) = stOf 0 := by
    have hq_get : listGet (encPair MQ (natAdd (encPair (natMul (encPair (Nat.bits n) (Nat.bits n))) rowIdx))) =
        encPair (encZ (q r).num) (Nat.bits (q r).den) := by
      have hpmq : MQ = encList (((List.finRange n).flatMap (fun a => (List.finRange n).map (M a)) ++ (List.finRange n).map q).map
          (fun z => encPair (encZ z.num) (Nat.bits z.den))) := parseMQ_eq n M q
      rw [hpmq]
      simp only [rowIdx, natMul_eq, natAdd_eq, natVal_bits]
      rw [listGet_eq _ _ (by simp [List.length_flatMap])]
      exact allRs_getD_q M q r
    simp only [hq_get, t2, decSnd_encPair, stOf, pOf, bits_zero_eq4, List.take_zero, List.map_nil, List.prod_nil, mul_one]
  rw [rowProd, show encPair MQ (encPair (Nat.bits n) (encPair (Nat.bits m) (encPair S_idx rowIdx))) = env from rfl,
    hinit_eq, iterCap_eq _ _ _ _ hbd, htot L le_rfl, min_eq_right (le_trans hm_le hnL')]
  simp only [stOf, t2, decSnd_encPair]
  refine congrArg Nat.bits ?_
  dsimp only [pOf, rowDenProd]
  rw [List.take_of_length_le (by simp : (List.finRange m).length ≤ m)]

lemma clearDenom_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n)) :
    let x := encodeInstance n M q
    clearDenom x (envBCap x) (parseMQ x) (Nat.bits n) (Nat.bits S.card) (encList (maskIndices S)) =
      encList (matToList (clearMat M q S)) := by
  intro x
  set L := x.length
  set m := S.card
  set MQ := parseMQ x
  set S_idx := encList (maskIndices S)
  set env := encPair x (encPair MQ (encPair (Nat.bits n) (encPair (Nat.bits m) S_idx)))
  set allRs : List ℚ := (List.finRange n).flatMap (fun a => (List.finRange n).map (M a)) ++ (List.finRange n).map q
  set T0 := clearMat M q S
  have hBC := envBCap_ge M q
  change 2 ≤ L ∧ n ≤ L ∧ n * (n + 1) ≤ L ∧
    16 * (envBM x).length + 16 * L + 64 = (envBCap x).length ∧
    L * (4 * L + 16) ≤ (envBM x).length at hBC
  obtain ⟨hL2, hnL, hnn, hBCeq, hBMge⟩ := hBC
  have hm_le : m ≤ n := by simpa [m] using Finset.card_le_univ S
  have hm_mul : m * (m + 1) ≤ L := by nlinarith
  have hMQ_len : MQ.length ≤ 2 * L := parseMQ_len_le M q
  have hS_len : S_idx.length ≤ (envBM x).length := maskIndices_encList_len_le M q S
  have hn_len : (Nat.bits n).length ≤ L := le_trans (bits_len_le_nat n) hnL
  have hm_len : (Nat.bits m).length ≤ L := le_trans (bits_len_le_nat m) (le_trans hm_le hnL)
  have henv_len : env.length ≤ 2 * (envBM x).length + 10 * L + 8 := by
    simp only [env, encPair_length]; omega
  have hT0_entry : ∀ i j, (encZ (T0 i j)).length ≤ (envBE x).length := by
    intro i j; rw [envBE_length]
    have := encZ_len_le_of_natAbs_lt (clearMat_entry_bound M q S i j)
    nlinarith
  have hT0_len : (encList (matToList T0)).length ≤ (envBM x).length := by
    have := encList_matToList_len_le T0 (envBE x).length hT0_entry
    rw [envBM_length]; nlinarith
  let stOf : ℕ → List Bool := fun t =>
    let i := t / (m + 1); let j := t % (m + 1)
    encPair env (encPair (Nat.bits i) (encPair (Nat.bits j) (encList (((matToList T0).take t).reverse))))
  have htake_len : ∀ t, (encList (((matToList T0).take t).reverse)).length ≤ (envBM x).length := by
    intro t
    have hrev : ∀ l : List (List Bool), (encList l.reverse).length = (encList l).length := by
      intro l; induction l with
      | nil => simp
      | cons a as ih => simp [List.reverse_cons, encList_append, encList_cons, encPair_length, ih]; omega
    rw [hrev]
    have hsp := (List.take_append_drop t (matToList T0)).symm
    have : (encList ((matToList T0).take t)).length ≤ (encList (matToList T0)).length := by
      conv_rhs => rw [hsp, encList_append, List.length_append]
      omega
    exact le_trans this hT0_len
  have hiter : ∀ t ≤ m * (m + 1), clearStep^[t] (stOf 0) = stOf t := by
    intro t ht; induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have ht_lt : t < m * (m + 1) := by omega
      set i := t / (m + 1); set j := t % (m + 1)
      have hi_lt : i < m := Nat.div_lt_of_lt_mul (by linarith)
      have hj_lt : j < m + 1 := Nat.mod_lt t (Nat.succ_pos m)
      have ht_eq : t = i * (m + 1) + j := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod t (m + 1)).symm
      have hrow_get : listGet (encPair S_idx (Nat.bits i)) = Nat.bits (maskEquiv S ⟨i, hi_lt⟩).val.val := by
        rw [listGet_eq _ _ (by rw [maskIndices_length]; exact hi_lt)]
        exact maskEquiv_getD S ⟨i, hi_lt⟩
      have hP_get := rowProd_eq M q S ⟨i, hi_lt⟩
      have hT0_get : (matToList T0)[t]'(by rw [matToList_length]; exact ht_lt) = encZ (T0 ⟨i, hi_lt⟩ ⟨j, hj_lt⟩) := by
        have := matToList_getD T0 ⟨i, hi_lt⟩ ⟨j, hj_lt⟩
        rw [← ht_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [matToList_length]; exact ht_lt)] at this
        simpa using this
      have htake_succ : ((matToList T0).take (t + 1)).reverse =
          encZ (T0 ⟨i, hi_lt⟩ ⟨j, hj_lt⟩) :: ((matToList T0).take t).reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by rw [matToList_length]; exact ht_lt)]
        simp [hT0_get]
      have hST : (some true == some true) = true := rfl
      have hSF : (some false == some true) = false := rfl
      have hlt_i : decide (i < m) = true := decide_eq_true hi_lt
      have ht_div : t / (m + 1) = i := rfl
      have ht_mod : t % (m + 1) = j := rfl
      simp only [stOf, clearStep, env, t1, t2, decFst_encPair, decSnd_encPair, ht_div, ht_mod,
        natLt_eq, natVal_bits, hlt_i, List.head?_cons, hST, ↓reduceIte,
        hrow_get, hP_get]
      rw [htake_succ]
      by_cases hjm : j < m
      · have hcol_get : listGet (encPair S_idx (Nat.bits j)) = Nat.bits (maskEquiv S ⟨j, hjm⟩).val.val := by
          rw [listGet_eq _ _ (by rw [maskIndices_length]; exact hjm)]
          exact maskEquiv_getD S ⟨j, hjm⟩
        have hr_get : listGet (encPair MQ (natAdd (encPair (natMul (encPair (Nat.bits (maskEquiv S ⟨i, hi_lt⟩).val.val) (Nat.bits n)))
              (Nat.bits (maskEquiv S ⟨j, hjm⟩).val.val)))) =
            encPair (encZ (M (maskEquiv S ⟨i, hi_lt⟩).val (maskEquiv S ⟨j, hjm⟩).val).num)
              (Nat.bits (M (maskEquiv S ⟨i, hi_lt⟩).val (maskEquiv S ⟨j, hjm⟩).val).den) := by
          simp only [MQ, show x = encodeInstance n M q from rfl, parseMQ_eq, natMul_eq, natAdd_eq, natVal_bits]
          rw [listGet_eq _ _ (by
            simp only [allRs, List.length_map, List.length_append, List.length_flatMap, List.map_const', List.sum_replicate, smul_eq_mul, List.length_finRange]
            calc (maskEquiv S ⟨i, hi_lt⟩).val.val * n + (maskEquiv S ⟨j, hjm⟩).val.val
                < (maskEquiv S ⟨i, hi_lt⟩).val.val * n + n := Nat.add_lt_add_left (maskEquiv S ⟨j, hjm⟩).val.isLt _
              _ = ((maskEquiv S ⟨i, hi_lt⟩).val.val + 1) * n := by ring
              _ ≤ n * n := Nat.mul_le_mul_right n (maskEquiv S ⟨i, hi_lt⟩).val.isLt
              _ ≤ n * n + n := Nat.le_add_right _ _)]
          exact allRs_getD_M M q (maskEquiv S ⟨i, hi_lt⟩).val (maskEquiv S ⟨j, hjm⟩).val
        have hdiv : (t + 1) / (m + 1) = i := by
          rw [show t + 1 = (m + 1) * i + (j + 1) by rw [ht_eq]; ring, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), add_zero]
        have hmod : (t + 1) % (m + 1) = j + 1 := by
          rw [show t + 1 = (m + 1) * i + (j + 1) by rw [ht_eq]; ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hlt_j : decide (j < m) = true := decide_eq_true hjm
        have hentry_M : intMul (encPair (encZ (M (maskEquiv S ⟨i, hi_lt⟩).val (maskEquiv S ⟨j, hjm⟩).val).num)
            (false :: t1 (natDivMod (encPair (Nat.bits (rowDenProd M q S ⟨i, hi_lt⟩))
              (Nat.bits (M (maskEquiv S ⟨i, hi_lt⟩).val (maskEquiv S ⟨j, hjm⟩).val).den))))) =
            encZ (T0 ⟨i, hi_lt⟩ ⟨j, hj_lt⟩) := by
          rw [natDivMod_eq (Nat.bits (rowDenProd M q S ⟨i, hi_lt⟩))
              (Nat.bits (M (maskEquiv S ⟨i, hi_lt⟩).val (maskEquiv S ⟨j, hjm⟩).val).den)
              (by simpa [natVal_bits] using Rat.den_pos _)]
          simp only [t1, decFst_encPair, natVal_bits]
          have henc_nat : false :: Nat.bits (rowDenProd M q S ⟨i, hi_lt⟩ /
              (M (maskEquiv S ⟨i, hi_lt⟩).val (maskEquiv S ⟨j, hjm⟩).val).den) =
              encZ ((rowDenProd M q S ⟨i, hi_lt⟩ / (M (maskEquiv S ⟨i, hi_lt⟩).val (maskEquiv S ⟨j, hjm⟩).val).den : ℕ) : ℤ) := by
            simp only [encZ, Int.natAbs_natCast,
              show ¬(((rowDenProd M q S ⟨i, hi_lt⟩ / (M (maskEquiv S ⟨i, hi_lt⟩).val (maskEquiv S ⟨j, hjm⟩).val).den : ℕ) : ℤ) < 0)
                from not_lt.mpr (Int.natCast_nonneg _), decide_false]
          rw [henc_nat, intMul_encZ]
          have hj_eq : (⟨j, hj_lt⟩ : Fin (m + 1)) = (⟨j, hjm⟩ : Fin m).castSucc := rfl
          simp only [T0, clearMat, hj_eq, Fin.lastCases_castSucc]
        simp only [hlt_j, List.head?_cons, hST, ↓reduceIte, hcol_get, hr_get, t1, t2, decFst_encPair, decSnd_encPair]
        rw [hP_get]
        change encPair _ (encPair _ (encPair _ (encPair (intMul (encPair (encZ (M (maskEquiv S ⟨i, hi_lt⟩).val (maskEquiv S ⟨j, hjm⟩).val).num)
            (false :: t1 (natDivMod (encPair (Nat.bits (rowDenProd M q S ⟨i, hi_lt⟩))
              (Nat.bits (M (maskEquiv S ⟨i, hi_lt⟩).val (maskEquiv S ⟨j, hjm⟩).val).den)))))) _))) = _
        rw [hentry_M]
        simp only [natInc_bits, hdiv, hmod, encList_cons]
      · have hj_m : j = m := by omega
        have hq_get : listGet (encPair MQ (natAdd (encPair (natMul (encPair (Nat.bits n) (Nat.bits n)))
              (Nat.bits (maskEquiv S ⟨i, hi_lt⟩).val.val)))) =
            encPair (encZ (q (maskEquiv S ⟨i, hi_lt⟩).val).num) (Nat.bits (q (maskEquiv S ⟨i, hi_lt⟩).val).den) := by
          simp only [MQ, show x = encodeInstance n M q from rfl, parseMQ_eq, natMul_eq, natAdd_eq, natVal_bits]
          rw [listGet_eq _ _ (by simp [allRs, List.length_flatMap])]
          exact allRs_getD_q M q (maskEquiv S ⟨i, hi_lt⟩).val
        have ht1_eq : t + 1 = (i + 1) * (m + 1) := by rw [ht_eq, hj_m, Nat.add_one_mul]; ring
        have hdiv : (t + 1) / (m + 1) = i + 1 := by
          rw [ht1_eq, Nat.mul_div_cancel _ (Nat.succ_pos m)]
        have hmod : (t + 1) % (m + 1) = 0 := by
          rw [ht1_eq, Nat.mul_mod_left]
        have hlt_j : decide (j < m) = false := decide_eq_false hjm
        have hentry_q : intMul (encPair (encZ (-(q (maskEquiv S ⟨i, hi_lt⟩).val).num))
            (false :: t1 (natDivMod (encPair (Nat.bits (rowDenProd M q S ⟨i, hi_lt⟩))
              (Nat.bits (q (maskEquiv S ⟨i, hi_lt⟩).val).den))))) =
            encZ (T0 ⟨i, hi_lt⟩ ⟨j, hj_lt⟩) := by
          rw [natDivMod_eq (Nat.bits (rowDenProd M q S ⟨i, hi_lt⟩))
              (Nat.bits (q (maskEquiv S ⟨i, hi_lt⟩).val).den)
              (by simpa [natVal_bits] using Rat.den_pos _)]
          simp only [t1, decFst_encPair, natVal_bits]
          have henc_nat : false :: Nat.bits (rowDenProd M q S ⟨i, hi_lt⟩ /
              (q (maskEquiv S ⟨i, hi_lt⟩).val).den) =
              encZ ((rowDenProd M q S ⟨i, hi_lt⟩ / (q (maskEquiv S ⟨i, hi_lt⟩).val).den : ℕ) : ℤ) := by
            simp only [encZ, Int.natAbs_natCast,
              show ¬(((rowDenProd M q S ⟨i, hi_lt⟩ / (q (maskEquiv S ⟨i, hi_lt⟩).val).den : ℕ) : ℤ) < 0)
                from not_lt.mpr (Int.natCast_nonneg _), decide_false]
          rw [henc_nat, intMul_encZ]
          have hj_eq : (⟨j, hj_lt⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hj_m
          dsimp only [T0, clearMat]
          rw [hj_eq, Fin.lastCases_last]
        simp only [hlt_j, List.head?_cons, hSF, Bool.false_eq_true, ↓reduceIte, hq_get, t1, t2, decFst_encPair, decSnd_encPair, intNeg_encZ]
        rw [hP_get]
        change encPair _ (encPair _ (encPair _ (encPair (intMul (encPair (encZ (-(q (maskEquiv S ⟨i, hi_lt⟩).val).num))
            (false :: t1 (natDivMod (encPair (Nat.bits (rowDenProd M q S ⟨i, hi_lt⟩))
              (Nat.bits (q (maskEquiv S ⟨i, hi_lt⟩).val).den)))))) _))) = _
        rw [hentry_q]
        simp only [natInc_bits, hdiv, hmod, bits_zero_eq4, encList_cons]
  have hfix : ∀ s, clearStep^[s] (stOf (m * (m + 1))) = stOf (m * (m + 1)) := by
    intro s; induction s with
    | zero => rfl
    | succ s ihs =>
      rw [Function.iterate_succ_apply, show clearStep (stOf (m * (m + 1))) = stOf (m * (m + 1)) by
        simp [stOf, clearStep, env, t1, t2, natLt_eq, natVal_bits, Nat.mul_div_cancel _ (Nat.succ_pos m)]]
      exact ihs
  have htot : ∀ k ≤ L, clearStep^[k] (stOf 0) = stOf (min k (m * (m + 1))) := by
    intro k _
    by_cases h : k ≤ m * (m + 1)
    · rw [min_eq_left h]; exact hiter k h
    · rw [min_eq_right (by omega), show k = (k - m * (m + 1)) + m * (m + 1) by omega,
        Function.iterate_add_apply, hiter _ le_rfl, hfix]
  have hbd : ∀ k ≤ L, (clearStep^[k] (stOf 0)).length ≤ (envBCap x).length := by
    intro k hk; rw [htot k hk]
    have hi_le : (min k (m * (m + 1))) / (m + 1) ≤ L := le_trans (Nat.div_le_self _ _) (by omega)
    have hj_le : (min k (m * (m + 1))) % (m + 1) ≤ L := le_trans (Nat.mod_le _ _) (by omega)
    have hil := le_trans (bits_len_le_nat _) hi_le
    have hjl := le_trans (bits_len_le_nat _) hj_le
    have hal := htake_len (min k (m * (m + 1)))
    simp only [stOf, encPair_length]; nlinarith
  have hinit_eq : encPair env (encPair [] (encPair [] [])) = stOf 0 := by
    simp [stOf, bits_zero_eq4, encList_nil]
  simp only [clearDenom, show env = encPair x (encPair MQ (encPair (Nat.bits n) (encPair (Nat.bits m) S_idx))) from rfl]
  rw [hinit_eq, iterCap_eq _ _ _ _ hbd, htot L le_rfl, min_eq_right hm_mul]
  simp only [stOf, t2, decSnd_encPair, listRev_eq, List.reverse_reverse,
    List.take_of_length_le (by rw [matToList_length] : (matToList T0).length ≤ m * (m + 1))]

lemma findPivot_spec {n m : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (hm : m ≤ n) (Tmat : Matrix (Fin m) (Fin (m + 1)) ℤ) (k : ℕ) (hk : k < m)
    (hTlen : (encList (matToList Tmat)).length ≤ (envBM (encodeInstance n M q)).length)
    (hex : ∃ r : Fin m, k ≤ r.val ∧ Tmat r ⟨k, by omega⟩ ≠ 0) :
    let x := encodeInstance n M q
    ∃ pivR : Fin m, k ≤ pivR.val ∧ Tmat pivR ⟨k, by omega⟩ ≠ 0 ∧
      findPivot x (envBCap x) (Nat.bits m) (Nat.bits k) (encList (matToList Tmat)) = Nat.bits pivR.val := by
  intro x
  set L := x.length
  set T := encList (matToList Tmat)
  set env := encPair (Nat.bits m) (encPair (Nat.bits k) T)
  have hBC := envBCap_ge M q
  change 2 ≤ L ∧ n ≤ L ∧ n * (n + 1) ≤ L ∧
    16 * (envBM x).length + 16 * L + 64 = (envBCap x).length ∧
    L * (4 * L + 16) ≤ (envBM x).length at hBC
  obtain ⟨hL2, hnL, _, hBCeq, hBMge⟩ := hBC
  have hm_len : (Nat.bits m).length ≤ L := le_trans (bits_len_le_nat m) (by omega)
  have hk_len : (Nat.bits k).length ≤ L := le_trans (bits_len_le_nat k) (by omega)
  have henv_len : env.length ≤ (envBM x).length + 4 * L + 4 := by
    have hTl : T.length ≤ (envBM x).length := hTlen
    simp only [env, encPair_length]; omega
  let stInit := encPair env (encPair (Nat.bits k) (encPair [false] (Nat.bits k)))
  have hst_len : ∀ r p : ℕ, r ≤ m → p ≤ m → ∀ f : Bool,
      (encPair env (encPair (Nat.bits r) (encPair [f] (Nat.bits p)))).length ≤ (envBCap x).length := by
    intro r p hr hp f
    have h1 : (Nat.bits r).length ≤ L := le_trans (bits_len_le_nat r) (by omega)
    have h2 : (Nat.bits p).length ≤ L := le_trans (bits_len_le_nat p) (by omega)
    simp only [encPair_length, List.length_singleton]; nlinarith
  have hrun : ∀ (t r : ℕ) (f : Bool) (p : Fin m), k ≤ r → r ≤ m →
      (f = true → k ≤ p.val ∧ Tmat p ⟨k, by omega⟩ ≠ 0) →
      (f = false → ∃ r' : Fin m, r ≤ r'.val ∧ Tmat r' ⟨k, by omega⟩ ≠ 0) →
      ∃ r' p' f', k ≤ r' ∧ r' ≤ m ∧
        findPivStep^[t] (encPair env (encPair (Nat.bits r) (encPair [f] (Nat.bits p.val)))) =
          encPair env (encPair (Nat.bits r') (encPair [f'] (Nat.bits p'.val))) ∧
        (f' = true → k ≤ p'.val ∧ Tmat p' ⟨k, by omega⟩ ≠ 0) ∧
        (f' = false → ∃ q' : Fin m, r' ≤ q'.val ∧ Tmat q' ⟨k, by omega⟩ ≠ 0) ∧
        (m - r ≤ t → f' = true) := by
    intro t; induction t with
    | zero =>
      intro r f p hkr hr ht hf
      refine ⟨r, p, f, hkr, hr, rfl, ht, hf, fun h0 => ?_⟩
      cases f with
      | true => rfl
      | false => obtain ⟨q', hq', _⟩ := hf rfl; exact absurd q'.isLt (by omega)
    | succ t ih =>
      intro r f p hkr hr ht hf
      rw [Function.iterate_succ_apply]
      cases f with
      | true =>
        have hfix1 : findPivStep (encPair env (encPair (Nat.bits r) (encPair [true] (Nat.bits p.val)))) =
            encPair env (encPair (Nat.bits r) (encPair [true] (Nat.bits p.val))) := by
          simp [findPivStep, t2]
        have hfix_true : ∀ s, findPivStep^[s] (encPair env (encPair (Nat.bits r) (encPair [true] (Nat.bits p.val)))) =
            encPair env (encPair (Nat.bits r) (encPair [true] (Nat.bits p.val))) := by
          intro s; induction s with
          | zero => rfl
          | succ s ihs => rw [Function.iterate_succ_apply, hfix1, ihs]
        rw [hfix1]
        exact ⟨r, p, true, hkr, hr, hfix_true t, ht, (fun h => by cases h), (fun _ => rfl)⟩
      | false =>
        obtain ⟨q', hq'ge, hq'nz⟩ := hf rfl
        have hr_lt : r < m := by omega
        have hmg : matGet T (Nat.bits m) (Nat.bits r) (Nat.bits k) = encZ (Tmat ⟨r, hr_lt⟩ ⟨k, by omega⟩) :=
          matGet_eq Tmat ⟨r, hr_lt⟩ ⟨k, by omega⟩
        by_cases hnz : Tmat ⟨r, hr_lt⟩ ⟨k, by omega⟩ ≠ 0
        · rw [show findPivStep (encPair env (encPair (Nat.bits r) (encPair [false] (Nat.bits p.val)))) =
            encPair env (encPair (Nat.bits (r + 1)) (encPair [true] (Nat.bits r))) by
              simp [findPivStep, env, t1, t2, natLt_eq, natVal_bits, hr_lt, hmg, intIsZero_encZ, hnz, natInc_bits]]
          exact ih (r + 1) true ⟨r, hr_lt⟩ (by omega) (by omega) (fun _ => ⟨hkr, hnz⟩) (fun h => by cases h) |>
            fun ⟨r', p', f', h1, h2, h3, h4, h5, h6⟩ =>
              ⟨r', p', f', h1, h2, h3, h4, h5, fun hle => h6 (by omega)⟩
        · push Not at hnz
          rw [show findPivStep (encPair env (encPair (Nat.bits r) (encPair [false] (Nat.bits p.val)))) =
            encPair env (encPair (Nat.bits (r + 1)) (encPair [false] (Nat.bits p.val))) by
              simp [findPivStep, env, t1, t2, natLt_eq, natVal_bits, hr_lt, hmg, intIsZero_encZ, hnz, natInc_bits]]
          have hq'_ne : q'.val ≠ r := fun h => hq'nz (by
            have hq_eq : q' = ⟨r, hr_lt⟩ := Fin.ext h
            rw [hq_eq]; exact hnz)
          exact ih (r + 1) false p (by omega) (by omega) ht (fun _ => ⟨q', by omega, hq'nz⟩) |>
            fun ⟨r', p', f', h1, h2, h3, h4, h5, h6⟩ =>
              ⟨r', p', f', h1, h2, h3, h4, h5, fun hle => h6 (by omega)⟩
  have hbd : ∀ t ≤ L, (findPivStep^[t] stInit).length ≤ (envBCap x).length := by
    intro t _
    obtain ⟨r', p', f', _, hr', heq, _, _, _⟩ := hrun t k false ⟨k, hk⟩ le_rfl (le_of_lt hk) (fun h => by cases h) (fun _ => hex)
    change (findPivStep^[t] (encPair env (encPair (Nat.bits k) (encPair [false] (Nat.bits k))))).length ≤ _
    rw [heq]; exact hst_len r' p'.val hr' (le_of_lt p'.isLt) f'
  obtain ⟨r', p', f', _, _, heq, ht, _, hfT⟩ := hrun L k false ⟨k, hk⟩ le_rfl (le_of_lt hk) (fun h => by cases h) (fun _ => hex)
  have hf_true : f' = true := hfT (by omega)
  obtain ⟨hp1, hp2⟩ := ht hf_true
  refine ⟨p', hp1, hp2, ?_⟩
  simp only [findPivot, show env = encPair (Nat.bits m) (encPair (Nat.bits k) T) from rfl]
  rw [iterCap_eq _ _ _ _ hbd, heq]; simp [t2]

lemma swapRows_spec {n m : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (hm : m ≤ n) (Tmat : Matrix (Fin m) (Fin (m + 1)) ℤ) (k pivR : Fin m)
    (hT_ent : ∀ i j, (encZ (Tmat i j)).length ≤ (envBE (encodeInstance n M q)).length) :
    let x := encodeInstance n M q
    swapRows x (envBCap x) (Nat.bits m) (Nat.bits k.val) (Nat.bits pivR.val) (encList (matToList Tmat)) =
      encList (matToList (Tmat.submatrix (Equiv.swap k pivR) id)) := by
  intro x
  set L := x.length
  set T := encList (matToList Tmat)
  set Tsw := Tmat.submatrix (Equiv.swap k pivR) id
  set env := encPair (Nat.bits m) (encPair (Nat.bits k.val) (encPair (Nat.bits pivR.val) T))
  have hBC := envBCap_ge M q
  change 2 ≤ L ∧ n ≤ L ∧ n * (n + 1) ≤ L ∧
    16 * (envBM x).length + 16 * L + 64 = (envBCap x).length ∧
    L * (4 * L + 16) ≤ (envBM x).length at hBC
  obtain ⟨hL2, hnL, hnn, hBCeq, hBMge⟩ := hBC
  have hm_mul : m * (m + 1) ≤ L := by nlinarith
  have hm_len : (Nat.bits m).length ≤ L := le_trans (bits_len_le_nat m) (by omega)
  have hk_len : (Nat.bits k.val).length ≤ L := le_trans (bits_len_le_nat k.val) (by omega)
  have hp_len : (Nat.bits pivR.val).length ≤ L := le_trans (bits_len_le_nat pivR.val) (by omega)
  have hT_len : T.length ≤ (envBM x).length := by
    have := encList_matToList_len_le Tmat (envBE x).length hT_ent
    rw [envBM_length]; nlinarith
  have hTsw_len : (encList (matToList Tsw)).length ≤ (envBM x).length := by
    have := encList_matToList_len_le Tsw (envBE x).length (fun i j => hT_ent (Equiv.swap k pivR i) j)
    rw [envBM_length]; nlinarith
  have henv_len : env.length ≤ (envBM x).length + 6 * L + 6 := by
    simp only [env, encPair_length]; omega
  let stOf : ℕ → List Bool := fun t =>
    encPair env (encPair (Nat.bits (t / (m + 1))) (encPair (Nat.bits (t % (m + 1)))
      (encList (((matToList Tsw).take t).reverse))))
  have hrev_len : ∀ l : List (List Bool), (encList l.reverse).length = (encList l).length := by
    intro l; induction l with
    | nil => simp
    | cons a as ih => simp [List.reverse_cons, encList_append, encList_cons, encPair_length, ih]; omega
  have htake_len : ∀ t, (encList (((matToList Tsw).take t).reverse)).length ≤ (envBM x).length := by
    intro t; rw [hrev_len]
    have hsp := (List.take_append_drop t (matToList Tsw)).symm
    have : (encList ((matToList Tsw).take t)).length ≤ (encList (matToList Tsw)).length := by
      conv_rhs => rw [hsp, encList_append, List.length_append]
      omega
    exact le_trans this hTsw_len
  have hiter : ∀ t ≤ m * (m + 1), swapStep^[t] (stOf 0) = stOf t := by
    intro t ht; induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have ht_lt : t < m * (m + 1) := by omega
      set i := t / (m + 1); set j := t % (m + 1)
      have hi_lt : i < m := Nat.div_lt_of_lt_mul (by linarith)
      have hj_lt : j < m + 1 := Nat.mod_lt t (Nat.succ_pos m)
      have ht_eq : t = i * (m + 1) + j := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t (m + 1)).symm
      have hTsw_get : (matToList Tsw)[t]'(by rw [matToList_length]; exact ht_lt) = encZ (Tsw ⟨i, hi_lt⟩ ⟨j, hj_lt⟩) := by
        have := matToList_getD Tsw ⟨i, hi_lt⟩ ⟨j, hj_lt⟩
        rw [← ht_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [matToList_length]; exact ht_lt)] at this
        simpa using this
      have hsrc : (if (natEq (encPair (Nat.bits i) (Nat.bits k.val))).head? == some true then Nat.bits pivR.val
          else if (natEq (encPair (Nat.bits i) (Nat.bits pivR.val))).head? == some true then Nat.bits k.val
          else Nat.bits i) = Nat.bits (Equiv.swap k pivR ⟨i, hi_lt⟩).val := by
        by_cases h1 : (⟨i, hi_lt⟩ : Fin m) = k
        · have hik : i = k.val := congrArg Fin.val h1
          rw [h1, Equiv.swap_apply_left]; simp [hik, natEq_eq, natVal_bits]
        · have hik : i ≠ k.val := fun h => h1 (Fin.ext h)
          by_cases h2 : (⟨i, hi_lt⟩ : Fin m) = pivR
          · have hip : i = pivR.val := congrArg Fin.val h2
            rw [h2, Equiv.swap_apply_right]; simp [hik, hip, natEq_eq, natVal_bits]
            intro hpk; exact absurd (h2.trans (Fin.ext hpk)) h1
          · have hip : i ≠ pivR.val := fun h => h2 (Fin.ext h)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [hik, hip, natEq_eq, natVal_bits]
      have hmg : matGet T (Nat.bits m) (Nat.bits (Equiv.swap k pivR ⟨i, hi_lt⟩).val) (Nat.bits j) =
          encZ (Tsw ⟨i, hi_lt⟩ ⟨j, hj_lt⟩) := matGet_eq Tmat (Equiv.swap k pivR ⟨i, hi_lt⟩) ⟨j, hj_lt⟩
      have htake_succ : ((matToList Tsw).take (t + 1)).reverse =
          encZ (Tsw ⟨i, hi_lt⟩ ⟨j, hj_lt⟩) :: ((matToList Tsw).take t).reverse := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by rw [matToList_length]; exact ht_lt)]
        simp [hTsw_get]
      have hST : (some true == some true) = true := rfl
      have hSF : (some false == some true) = false := rfl
      have hlt_i : decide (i < m) = true := decide_eq_true hi_lt
      have ht_div : t / (m + 1) = i := rfl
      have ht_mod : t % (m + 1) = j := rfl
      simp only [stOf, swapStep, env, t1, t2, decFst_encPair, decSnd_encPair, ht_div, ht_mod,
        natLt_eq, natVal_bits, hlt_i, List.head?_cons, hST, ↓reduceIte,
        hsrc, hmg]
      rw [htake_succ]
      by_cases hjm : j < m
      · have hdiv : (t + 1) / (m + 1) = i := by
          rw [show t + 1 = (m + 1) * i + (j + 1) by rw [ht_eq]; ring, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), add_zero]
        have hmod : (t + 1) % (m + 1) = j + 1 := by
          rw [show t + 1 = (m + 1) * i + (j + 1) by rw [ht_eq]; ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hlt_j : decide (j < m) = true := decide_eq_true hjm
        simp only [hlt_j, List.head?_cons, hST, ↓reduceIte, natInc_bits, hdiv, hmod, encList_cons]
      · have hj_m : j = m := by omega
        have ht1_eq : t + 1 = (i + 1) * (m + 1) := by rw [ht_eq, hj_m, Nat.add_one_mul]; ring
        have hdiv : (t + 1) / (m + 1) = i + 1 := by
          rw [ht1_eq, Nat.mul_div_cancel _ (Nat.succ_pos m)]
        have hmod : (t + 1) % (m + 1) = 0 := by
          rw [ht1_eq, Nat.mul_mod_left]
        have hlt_j : decide (j < m) = false := decide_eq_false hjm
        simp only [hlt_j, List.head?_cons, hSF, Bool.false_eq_true, ↓reduceIte, natInc_bits, hdiv, hmod, bits_zero_eq4, encList_cons]
  have hfix : ∀ s, swapStep^[s] (stOf (m * (m + 1))) = stOf (m * (m + 1)) := by
    intro s; induction s with
    | zero => rfl
    | succ s ihs =>
      rw [Function.iterate_succ_apply, show swapStep (stOf (m * (m + 1))) = stOf (m * (m + 1)) by
        simp [stOf, swapStep, env, t1, t2, natLt_eq, natVal_bits, Nat.mul_div_cancel _ (Nat.succ_pos m)]]
      exact ihs
  have htot : ∀ t ≤ L, swapStep^[t] (stOf 0) = stOf (min t (m * (m + 1))) := by
    intro t _
    by_cases h : t ≤ m * (m + 1)
    · rw [min_eq_left h]; exact hiter t h
    · rw [min_eq_right (by omega), show t = (t - m * (m + 1)) + m * (m + 1) by omega,
        Function.iterate_add_apply, hiter _ le_rfl, hfix]
  have hbd : ∀ t ≤ L, (swapStep^[t] (stOf 0)).length ≤ (envBCap x).length := by
    intro t ht; rw [htot t ht]
    have h1 := le_trans (bits_len_le_nat _) (le_trans (Nat.div_le_self (min t (m * (m + 1))) (m + 1)) (le_trans (Nat.min_le_left t _) ht))
    have h2 := le_trans (bits_len_le_nat _) (le_trans (Nat.mod_le (min t (m * (m + 1))) (m + 1)) (le_trans (Nat.min_le_left t _) ht))
    have h3 := htake_len (min t (m * (m + 1)))
    simp only [stOf, encPair_length]; omega
  have hinit_eq : encPair env (encPair [] (encPair [] [])) = stOf 0 := by
    simp [stOf, bits_zero_eq4, encList_nil]
  simp only [swapRows, show env = encPair (Nat.bits m) (encPair (Nat.bits k.val) (encPair (Nat.bits pivR.val) T)) from rfl]
  rw [hinit_eq, iterCap_eq _ _ _ _ hbd, htot L le_rfl, min_eq_right hm_mul]
  simp only [stOf, t2, decSnd_encPair, listRev_eq, List.reverse_reverse,
    List.take_of_length_le (by rw [matToList_length] : (matToList Tsw).length ≤ m * (m + 1))]

lemma bareissRun_spec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n))
    (hdet : (M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).det ≠ 0) :
    let x := encodeInstance n M q
    let m := S.card
    ∃ σ : Equiv.Perm (Fin m),
      let Mσ := (clearMat M q S).submatrix σ id
      leadDet Mσ m le_rfl ≠ 0 ∧
      bareissRun x (envBCap x) (Nat.bits m) (encList (matToList (clearMat M q S))) =
        encList (matToList (bareissMat Mσ m le_rfl)) := by
  intro x m
  set L := x.length
  set T0 := clearMat M q S
  set env := encPair x (Nat.bits m)
  have hBC := envBCap_ge M q
  change 2 ≤ L ∧ n ≤ L ∧ n * (n + 1) ≤ L ∧
    16 * (envBM x).length + 16 * L + 64 = (envBCap x).length ∧
    L * (4 * L + 16) ≤ (envBM x).length at hBC
  obtain ⟨hL2, hnL, hnn, hBCeq, hBMge⟩ := hBC
  have hm_le : m ≤ n := by simpa [m] using Finset.card_le_univ S
  have hm_mul : m * (m + 1) ≤ L := by nlinarith
  have hm_len : (Nat.bits m).length ≤ L := le_trans (bits_len_le_nat m) (by omega)
  have hBE_ge : 4 ≤ (envBE x).length := by rw [envBE_length]; omega
  obtain ⟨_, hcmdet, _⟩ := clearMat_cramer_eq M q S hdet
  have hT_ent : ∀ (σ : Equiv.Perm (Fin m)) (k : ℕ) (hk : k ≤ m) (i j),
      (encZ (bareissMat (T0.submatrix σ id) k hk i j)).length ≤ (envBE x).length :=
    bareissMat_encZ_len_le M q S
  have hT_len : ∀ (σ : Equiv.Perm (Fin m)) (k : ℕ) (hk : k ≤ m),
      (encList (matToList (bareissMat (T0.submatrix σ id) k hk))).length ≤ (envBM x).length :=
    bareissMat_encList_len_le M q S
  have hrev_len : ∀ l : List (List Bool), (encList l.reverse).length = (encList l).length := by
    intro l; induction l with
    | nil => simp
    | cons a as ih => simp [List.reverse_cons, encList_append, encList_cons, encPair_length, ih]; omega
  -- One step of bareissOuterStep!
  have hstep : ∀ (k : ℕ) (hk : k < m) (σ : Equiv.Perm (Fin m)),
      let Mσ := T0.submatrix σ id
      leadDet Mσ k (le_of_lt hk) ≠ 0 →
      (encZ (leadDet Mσ k (le_of_lt hk))).length ≤ (envBE x).length →
      ∃ σ' : Equiv.Perm (Fin m),
        let Mσ' := T0.submatrix σ' id
        leadDet Mσ' (k + 1) (by omega) ≠ 0 ∧
        (encZ (leadDet Mσ' (k + 1) (by omega))).length ≤ (envBE x).length ∧
        bareissOuterStep (encPair env (encPair (Nat.bits k)
          (encPair (encZ (leadDet Mσ k (le_of_lt hk))) (encList (matToList (bareissMat Mσ k (le_of_lt hk))))))) =
        encPair env (encPair (Nat.bits (k + 1))
          (encPair (encZ (leadDet Mσ' (k + 1) (by omega))) (encList (matToList (bareissMat Mσ' (k + 1) (by omega)))))) := by
    intro k hk σ Mσ hprev hprev_len
    have hdetσ : (Matrix.submatrix Mσ id Fin.castSucc).det ≠ 0 := by
      have : Matrix.submatrix Mσ id Fin.castSucc = (Matrix.submatrix T0 id Fin.castSucc).submatrix σ id := rfl
      rw [this, Matrix.det_permute]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs, T0] using hcmdet
    obtain ⟨r_ex, hr_ex_ge, hr_ex_nz⟩ := bareiss_pivot_exists Mσ k hk hdetσ hprev
    obtain ⟨pivR, hpiv_ge, hpiv_nz, hfind⟩ := findPivot_spec M q hm_le (bareissMat Mσ k (le_of_lt hk)) k hk
      (hT_len σ k (le_of_lt hk)) ⟨r_ex, hr_ex_ge, hr_ex_nz⟩
    let σ' : Equiv.Perm (Fin m) := (Equiv.swap ⟨k, hk⟩ pivR).trans σ
    have hMσ'_eq : T0.submatrix σ' id = Mσ.submatrix (Equiv.swap ⟨k, hk⟩ pivR) id := by
      ext i j; simp [σ', Mσ, Matrix.submatrix_apply]
    obtain ⟨hld_sw, hbar_sw⟩ := bareiss_swap_eq Mσ k hk pivR hpiv_ge
    have hsw_mat : (bareissMat Mσ k (le_of_lt hk)).submatrix (Equiv.swap ⟨k, hk⟩ pivR) id =
        bareissMat (T0.submatrix σ' id) k (le_of_lt hk) := by
      ext i j; rw [hMσ'_eq, hbar_sw]; rfl
    have hsw_eq := swapRows_spec M q hm_le (bareissMat Mσ k (le_of_lt hk)) ⟨k, hk⟩ pivR
      (hT_ent σ k (le_of_lt hk))
    rw [hsw_mat] at hsw_eq
    have hprev' : leadDet (T0.submatrix σ' id) k (le_of_lt hk) ≠ 0 := by
      rw [hMσ'_eq, hld_sw]; exact hprev
    have hpiv' : bareissMat (T0.submatrix σ' id) k (le_of_lt hk) ⟨k, hk⟩ ⟨k, by omega⟩ ≠ 0 := by
      rw [hMσ'_eq, hbar_sw]; simpa using hpiv_nz
    obtain ⟨hdet_succ, hTk_eq, hrec⟩ := bareiss_step_rec (T0.submatrix σ' id) k hk hprev' hpiv'
    have hprev'_eq : leadDet (T0.submatrix σ' id) k (le_of_lt hk) = leadDet Mσ k (le_of_lt hk) := by
      rw [hMσ'_eq, hld_sw]
    set prevVal := leadDet Mσ k (le_of_lt hk)
    set pivVal := bareissMat (T0.submatrix σ' id) k (le_of_lt hk) ⟨k, hk⟩ ⟨k, by omega⟩
    set Tsw := encList (matToList (bareissMat (T0.submatrix σ' id) k (le_of_lt hk)))
    set TnxtMat := bareissMat (T0.submatrix σ' id) (k + 1) (by omega)
    set eenv := encPair (Nat.bits m) (encPair (Nat.bits k) (encPair (encZ prevVal) (encPair (encZ pivVal) Tsw)))
    have hTsw_len : Tsw.length ≤ (envBM x).length := hT_len σ' k (le_of_lt hk)
    have hTnxt_len : (encList (matToList TnxtMat)).length ≤ (envBM x).length := hT_len σ' (k + 1) (by omega)
    have hpiv_len : (encZ pivVal).length ≤ (envBE x).length := hT_ent σ' k (le_of_lt hk) ⟨k, hk⟩ ⟨k, by omega⟩
    have hk_len : (Nat.bits k).length ≤ L := le_trans (bits_len_le_nat k) (by omega)
    have heenv_len : eenv.length ≤ (envBM x).length + 4 * (envBE x).length + 4 * L + 8 := by
      simp only [eenv, encPair_length]; omega
    let eSt : ℕ → List Bool := fun t =>
      encPair eenv (encPair (Nat.bits (t / (m + 1))) (encPair (Nat.bits (t % (m + 1)))
        (encList (((matToList TnxtMat).take t).reverse))))
    have he_take_len : ∀ t, (encList (((matToList TnxtMat).take t).reverse)).length ≤ (envBM x).length := by
      intro t; rw [hrev_len]
      have hsp := (List.take_append_drop t (matToList TnxtMat)).symm
      have : (encList ((matToList TnxtMat).take t)).length ≤ (encList (matToList TnxtMat)).length := by
        conv_rhs => rw [hsp, encList_append, List.length_append]
        omega
      exact le_trans this hTnxt_len
    have he_iter : ∀ t ≤ m * (m + 1), elimCellStep^[t] (eSt 0) = eSt t := by
      intro t ht; induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        have ht_lt : t < m * (m + 1) := by omega
        set i := t / (m + 1); set j := t % (m + 1)
        have hi_lt : i < m := Nat.div_lt_of_lt_mul (by linarith)
        have hj_lt : j < m + 1 := Nat.mod_lt t (Nat.succ_pos m)
        have ht_eq : t = i * (m + 1) + j := by rw [Nat.mul_comm]; exact (Nat.div_add_mod t (m + 1)).symm
        have hTn_get : (matToList TnxtMat)[t]'(by rw [matToList_length]; exact ht_lt) = encZ (TnxtMat ⟨i, hi_lt⟩ ⟨j, hj_lt⟩) := by
          have := matToList_getD TnxtMat ⟨i, hi_lt⟩ ⟨j, hj_lt⟩
          rw [← ht_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [matToList_length]; exact ht_lt)] at this
          simpa using this
        have htake_succ : ((matToList TnxtMat).take (t + 1)).reverse =
            encZ (TnxtMat ⟨i, hi_lt⟩ ⟨j, hj_lt⟩) :: ((matToList TnxtMat).take t).reverse := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by rw [matToList_length]; exact ht_lt)]
          simp [hTn_get]
        have hST : (some true == some true) = true := rfl
        have hSF : (some false == some true) = false := rfl
        have hval_eq : (if (natEq (encPair (Nat.bits i) (Nat.bits k))).head? == some true then
              matGet Tsw (Nat.bits m) (Nat.bits k) (Nat.bits j)
            else intDivExact (encPair (intSub (encPair (intMul (encPair (encZ pivVal) (matGet Tsw (Nat.bits m) (Nat.bits i) (Nat.bits j))))
              (intMul (encPair (matGet Tsw (Nat.bits m) (Nat.bits i) (Nat.bits k)) (matGet Tsw (Nat.bits m) (Nat.bits k) (Nat.bits j)))))) (encZ prevVal))) =
            encZ (TnxtMat ⟨i, hi_lt⟩ ⟨j, hj_lt⟩) := by
          by_cases hik : i = k
          · simp only [hik, natEq_eq, natVal_bits, decide_true, List.head?_cons, hST, ↓reduceIte]
            rw [matGet_eq (bareissMat (T0.submatrix σ' id) k (le_of_lt hk)) ⟨k, hk⟩ ⟨j, hj_lt⟩]
            exact congrArg encZ (hTk_eq ⟨j, hj_lt⟩).symm
          · simp only [natEq_eq, natVal_bits, hik, decide_false, List.head?_cons, hSF, Bool.false_eq_true, ↓reduceIte]
            rw [matGet_eq _ ⟨i, hi_lt⟩ ⟨j, hj_lt⟩, matGet_eq _ ⟨i, hi_lt⟩ ⟨k, by omega⟩,
              matGet_eq _ ⟨k, hk⟩ ⟨j, hj_lt⟩, intMul_encZ, intMul_encZ, intSub_encZ]
            have hne : (⟨i, hi_lt⟩ : Fin m) ≠ ⟨k, hk⟩ := fun h => hik (congrArg Fin.val h)
            have hr := hrec ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hne
            rw [hprev'_eq] at hr
            rw [intDivExact_encZ _ prevVal hprev ⟨TnxtMat ⟨i, hi_lt⟩ ⟨j, hj_lt⟩, hr⟩, hr,
              Int.mul_ediv_cancel_left _ hprev]
        have hlt_i : decide (i < m) = true := decide_eq_true hi_lt
        have ht_div : t / (m + 1) = i := rfl
        have ht_mod : t % (m + 1) = j := rfl
        simp only [eSt, elimCellStep, eenv, t1, t2, decFst_encPair, decSnd_encPair, ht_div, ht_mod,
          natLt_eq, natVal_bits, hlt_i, List.head?_cons, hST, ↓reduceIte,
          hval_eq]
        rw [htake_succ]
        by_cases hjm : j < m
        · have hdiv : (t + 1) / (m + 1) = i := by
            rw [show t + 1 = (m + 1) * i + (j + 1) by rw [ht_eq]; ring, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt (by omega), add_zero]
          have hmod : (t + 1) % (m + 1) = j + 1 := by
            rw [show t + 1 = (m + 1) * i + (j + 1) by rw [ht_eq]; ring, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hlt_j : decide (j < m) = true := decide_eq_true hjm
          simp only [hlt_j, List.head?_cons, hST, ↓reduceIte, natInc_bits, hdiv, hmod, encList_cons]
        · have hj_m : j = m := by omega
          have ht1_eq : t + 1 = (i + 1) * (m + 1) := by rw [ht_eq, hj_m, Nat.add_one_mul]; ring
          have hdiv : (t + 1) / (m + 1) = i + 1 := by
            rw [ht1_eq, Nat.mul_div_cancel _ (Nat.succ_pos m)]
          have hmod : (t + 1) % (m + 1) = 0 := by
            rw [ht1_eq, Nat.mul_mod_left]
          have hlt_j : decide (j < m) = false := decide_eq_false hjm
          simp only [hlt_j, List.head?_cons, hSF, Bool.false_eq_true, ↓reduceIte, natInc_bits, hdiv, hmod, bits_zero_eq4, encList_cons]
    have he_fix : ∀ s, elimCellStep^[s] (eSt (m * (m + 1))) = eSt (m * (m + 1)) := by
      intro s; induction s with
      | zero => rfl
      | succ s ihs =>
        rw [Function.iterate_succ_apply, show elimCellStep (eSt (m * (m + 1))) = eSt (m * (m + 1)) by
          simp [eSt, elimCellStep, eenv, t1, t2, natLt_eq, natVal_bits, Nat.mul_div_cancel _ (Nat.succ_pos m)]]
        exact ihs
    have he_tot : ∀ t ≤ L, elimCellStep^[t] (eSt 0) = eSt (min t (m * (m + 1))) := by
      intro t _
      by_cases h : t ≤ m * (m + 1)
      · rw [min_eq_left h]; exact he_iter t h
      · rw [min_eq_right (by omega), show t = (t - m * (m + 1)) + m * (m + 1) by omega,
          Function.iterate_add_apply, he_iter _ le_rfl, he_fix]
    have he_bd : ∀ t ≤ L, (elimCellStep^[t] (eSt 0)).length ≤ (envBCap x).length := by
      intro t ht; rw [he_tot t ht]
      have h1 := le_trans (bits_len_le_nat _) (le_trans (Nat.div_le_self (min t (m * (m + 1))) (m + 1)) (le_trans (Nat.min_le_left t _) ht))
      have h2 := le_trans (bits_len_le_nat _) (le_trans (Nat.mod_le (min t (m * (m + 1))) (m + 1)) (le_trans (Nat.min_le_left t _) ht))
      have h3 := he_take_len (min t (m * (m + 1)))
      have hBE_le : (envBE x).length ≤ (envBM x).length := by
        have hx1 : 1 ≤ x.length := by change 2 ≤ x.length at hL2; omega
        rw [envBM_length, envBE_length]
        have hE := Nat.le_mul_of_pos_left (2 * (2 * x.length * x.length + 4) + 6) hx1
        omega
      simp only [eSt, encPair_length]; nlinarith
    have hpiv_kk : matGet Tsw (Nat.bits m) (Nat.bits k) (Nat.bits k) = encZ pivVal :=
      matGet_eq (bareissMat (T0.submatrix σ' id) k (le_of_lt hk)) ⟨k, hk⟩ ⟨k, by omega⟩
    refine ⟨σ', by rw [hdet_succ]; exact hpiv', by rw [hdet_succ]; exact hpiv_len, ?_⟩
    have hST : (some true == some true) = true := rfl
    have hSF : (some false == some true) = false := rfl
    have hlt_k : decide (k < m) = true := decide_eq_true hk
    have hzp : decide (prevVal = 0) = false := decide_eq_false hprev
    have hzq : decide (pivVal = 0) = false := decide_eq_false hpiv'
    have he_init : encPair eenv (encPair [] (encPair [] [])) = eSt 0 := by simp [eSt, bits_zero_eq4, encList_nil]
    have he_out : listRev (t2 (t2 (t2 (iterCap elimCellStep (envBCap x) x (encPair eenv (encPair [] (encPair [] []))))))) =
        encList (matToList TnxtMat) := by
      rw [he_init, iterCap_eq _ _ _ _ he_bd, he_tot L le_rfl, min_eq_right hm_mul]
      simp only [eSt, t2, decSnd_encPair, listRev_eq, List.reverse_reverse,
        List.take_of_length_le (by rw [matToList_length] : (matToList TnxtMat).length ≤ m * (m + 1))]
    dsimp only [bareissOuterStep]
    simp only [env, t1, t2, decFst_encPair, decSnd_encPair,
      natLt_eq, natVal_bits, hlt_k, List.head?_cons, hST, ↓reduceIte]
    rw [hfind, hsw_eq, hpiv_kk, intIsZero_encZ, intIsZero_encZ, hzp, hzq]
    simp only [List.head?_cons, hSF, Bool.or_self, Bool.false_eq_true, ↓reduceIte, natInc_bits]
    rw [he_out, hdet_succ]
  -- Now iterate outer loop `k = 0 .. m`!
  let st0 := encPair env (encPair (Nat.bits 0) (encPair (encZ (leadDet (T0.submatrix (1 : Equiv.Perm (Fin m)) id) 0 (Nat.zero_le _)))
    (encList (matToList (bareissMat (T0.submatrix (1 : Equiv.Perm (Fin m)) id) 0 (Nat.zero_le _))))))
  have houter : ∀ k (hk : k ≤ m),
      ∃ σ : Equiv.Perm (Fin m),
        let Mσ := T0.submatrix σ id
        leadDet Mσ k hk ≠ 0 ∧
        (encZ (leadDet Mσ k hk)).length ≤ (envBE x).length ∧
        bareissOuterStep^[k] st0 =
          encPair env (encPair (Nat.bits k) (encPair (encZ (leadDet Mσ k hk)) (encList (matToList (bareissMat Mσ k hk))))) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨1, by rw [leadDet_zero]; norm_num, by rw [leadDet_zero]; simp [encZ]; omega, rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨σ, hprev, hprev_len, heq⟩ := ih (by omega)
      obtain ⟨σ', hne', hlen', hst⟩ := hstep k (by omega) σ hprev hprev_len
      refine ⟨σ', hne', hlen', ?_⟩
      rw [Function.iterate_succ_apply', heq, hst]
  obtain ⟨σf, hdetf, hlenf, heqf⟩ := houter m le_rfl
  have hfix : ∀ s, bareissOuterStep^[s] (bareissOuterStep^[m] st0) = bareissOuterStep^[m] st0 := by
    intro s; induction s with
    | zero => rfl
    | succ s ihs =>
      rw [Function.iterate_succ_apply]
      have hfix1 : bareissOuterStep (encPair env (encPair (Nat.bits m)
          (encPair (encZ (leadDet (T0.submatrix σf id) m le_rfl))
            (encList (matToList (bareissMat (T0.submatrix σf id) m le_rfl)))))) =
          encPair env (encPair (Nat.bits m)
            (encPair (encZ (leadDet (T0.submatrix σf id) m le_rfl))
              (encList (matToList (bareissMat (T0.submatrix σf id) m le_rfl))))) := by
        simp [bareissOuterStep, env, t1, t2, natLt_eq, natVal_bits]
      rw [heqf, hfix1, ← heqf, ihs]
  have htot : ∀ t ≤ L, bareissOuterStep^[t] st0 = bareissOuterStep^[min t m] st0 := by
    intro t _
    by_cases h : t ≤ m
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega), show t = (t - m) + m by omega, Function.iterate_add_apply, hfix]
  have hbd : ∀ t ≤ L, (bareissOuterStep^[t] st0).length ≤ (envBCap x).length := by
    intro t ht; rw [htot t ht]
    obtain ⟨σ, _, hpl, heq⟩ := houter (min t m) (Nat.min_le_right _ _)
    rw [heq]
    have hkl : (Nat.bits (min t m)).length ≤ L :=
      le_trans (bits_len_le_nat (min t m)) (le_trans (Nat.min_le_right t m) (le_trans hm_le hnL))
    have htl := hT_len σ (min t m) (Nat.min_le_right _ _)
    have hBE_le : (envBE x).length ≤ (envBM x).length := by
      have hx1 : 1 ≤ x.length := by change 2 ≤ x.length at hL2; omega
      rw [envBM_length, envBE_length]
      have hE := Nat.le_mul_of_pos_left (2 * (2 * x.length * x.length + 4) + 6) hx1
      omega
    simp only [encPair_length, env]; omega
  have hinit_eq : encPair env (encPair [] (encPair [false, true] (encList (matToList T0)))) = st0 := by
    simp only [st0, bits_zero_eq4, leadDet_zero, bareissMat_zero]
    rfl
  refine ⟨σf, hdetf, ?_⟩
  simp only [bareissRun, show encPair x (Nat.bits m) = env from rfl, hinit_eq]
  rw [iterCap_eq _ _ _ _ hbd, htot L le_rfl, min_eq_right (le_trans hm_le hnL), heqf]
  simp [t2]

lemma bareiss_row_cancel {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n)) (σ : Equiv.Perm (Fin S.card))
    (hdet : (M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).det ≠ 0) :
    let e := maskEquiv S
    let A := M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))
    let Mσ := (clearMat M q S).submatrix σ id
    ∀ p : Fin S.card,
      bareissMat Mσ S.card le_rfl p p.castSucc = leadDet Mσ S.card le_rfl ∧
      leadDet Mσ S.card le_rfl ≠ 0 ∧
      (bareissMat Mσ S.card le_rfl p (Fin.last S.card) : ℚ) /
        (bareissMat Mσ S.card le_rfl p p.castSucc : ℚ) =
        A.cramer (fun i : S => -q i) (e p) / A.det := by
  intro e A Mσ
  let A0 : Matrix (Fin S.card) (Fin S.card) ℚ := fun i j => M (e i).val (e j).val
  let b0 : Fin S.card → ℚ := fun i => -q (e i).val
  let D : Fin S.card → ℚ := fun i => (rowDenProd M q S i : ℚ)
  let Ascl : Matrix (Fin S.card) (Fin S.card) ℚ := Matrix.diagonal D * A0
  let bscl : Fin S.card → ℚ := fun i => D i * b0 i
  obtain ⟨hA0ne, _, hcram_eq⟩ := clearMat_cramer_eq M q S hdet
  have hDne : ∀ i, D i ≠ 0 := fun i => by dsimp only [D]; exact_mod_cast (rowDenProd_pos M q S i).ne'
  have hAscl_det : Ascl.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hDne i) hA0ne
  have hA_eq : ∀ i j, (Mσ i j.castSucc : ℚ) = Ascl (σ i) j := by
    intro i j
    simp only [Mσ, Matrix.submatrix_apply, id_eq, Ascl, Matrix.diagonal_mul]
    have hc := clearMat_eq_rat M q S (σ i) j.castSucc
    simp only [Fin.lastCases_castSucc] at hc
    exact hc
  have hb_eq : ∀ i, (Mσ i (Fin.last S.card) : ℚ) = bscl (σ i) := by
    intro i
    simp only [Mσ, Matrix.submatrix_apply, id_eq, bscl, D, b0]
    simpa [Fin.lastCases_last] using clearMat_eq_rat M q S (σ i) (Fin.last S.card)
  have hsol_scl := bareiss_final_sol Mσ Ascl bscl σ hA_eq hb_eq hAscl_det
  have hcancel : ∀ p, Ascl.cramer bscl p / Ascl.det = A0.cramer b0 p / A0.det := by
    have h1 : Ascl.mulVec (fun c => Ascl.cramer bscl c / Ascl.det) = bscl := by
      ext r; have hr := congrFun (Matrix.mulVec_cramer Ascl bscl) r
      change ∑ c, Ascl r c * (Ascl.cramer bscl c / Ascl.det) = bscl r
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
      change (Ascl.mulVec (Ascl.cramer bscl) r) / Ascl.det = bscl r
      rw [hr]; exact mul_div_cancel_left₀ _ hAscl_det
    have h2 : Ascl.mulVec (fun c => A0.cramer b0 c / A0.det) = bscl := by
      ext r; have hr := congrFun (Matrix.mulVec_cramer A0 b0) r
      have hA0r : A0.mulVec (fun c => A0.cramer b0 c / A0.det) r = b0 r := by
        change ∑ c, A0 r c * (A0.cramer b0 c / A0.det) = b0 r
        simp_rw [← mul_div_assoc, ← Finset.sum_div]
        change (A0.mulVec (A0.cramer b0) r) / A0.det = b0 r
        rw [hr]; exact mul_div_cancel_left₀ _ hA0ne
      simp only [Ascl, Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, Matrix.mulVec, dotProduct] at hA0r ⊢
      have : ∑ c, (D r * A0 r c) * (A0.cramer b0 c / A0.det) = D r * ∑ c, A0 r c * (A0.cramer b0 c / A0.det) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; ring
      simpa [Matrix.diagonal_mul, bscl, this] using congrArg (D r * ·) hA0r
    have hu := congrArg Ascl⁻¹.mulVec (h1.trans h2.symm)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Ascl (isUnit_iff_ne_zero.mpr hAscl_det)] using congrFun hu
  intro p
  obtain ⟨hd, hne, heq⟩ := hsol_scl p
  exact ⟨hd, hne, heq.trans ((hcancel p).trans (hcram_eq p))⟩

lemma encodeRat_div_len_le (num : ℤ) (den : ℕ) (hden : 0 < den) (k : ℕ)
    (hn : num.natAbs < 2 ^ k) (hd : den < 2 ^ k) :
    (encodeRat ((num : ℚ) / (den : ℚ))).length ≤ 4 * k + 9 := by
  set r : ℚ := (num : ℚ) / (den : ℚ)
  set g := Nat.gcd num.natAbs den
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right _ hden
  obtain ⟨kn, hkn⟩ : (g : ℤ) ∣ num := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨kd, hkd⟩ : g ∣ den := Nat.gcd_dvd_right _ _
  have hkd_pos : 0 < kd := by
    by_contra h0; push Not at h0
    have hz : kd = 0 := by omega
    rw [hz, mul_zero] at hkd; omega
  have hcop : Nat.Coprime kn.natAbs kd := by
    have hna : num.natAbs = g * kn.natAbs := by rw [hkn, Int.natAbs_mul]; simp
    have hg1 : Nat.gcd (g * kn.natAbs) (g * kd) = g * Nat.gcd kn.natAbs kd := Nat.gcd_mul_left _ _ _
    rw [← hna, ← hkd] at hg1
    exact mul_left_cancel₀ hgpos.ne' (by simpa [g] using hg1.symm)
  have hr_eq : r = mkRat kn kd := by
    dsimp only [r]; rw [Rat.mkRat_eq_div, hkn, hkd]
    have hgne : (g : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
    push_cast; field_simp
  have hnum_le : r.num.natAbs ≤ num.natAbs := by
    have : r.num = kn := by rw [hr_eq, Rat.num_mkRat, if_neg hkd_pos.ne', hcop.symm.gcd_eq_one]; simp
    rw [this, hkn, Int.natAbs_mul]; exact Nat.le_mul_of_pos_left _ hgpos
  have hden_le : r.den ≤ den := by
    have : r.den = kd := by rw [hr_eq, Rat.den_mkRat, if_neg hkd_pos.ne', hcop.symm.gcd_eq_one]; simp
    rw [this, hkd]; exact Nat.le_mul_of_pos_left _ hgpos
  have hbl1 := bits_length_le_of_lt_pow (lt_of_le_of_lt hnum_le hn)
  have hbl2 := bits_length_le_of_lt_pow (lt_of_le_of_lt hden_le hd)
  simp [encodeRat, encodeInt, encodeNat, encSelf_length]; omega

private lemma fact_mul_pow_lt_two_pow {m L : ℕ} (hm : m ≤ L) :
    m.factorial * (2 ^ L) ^ m < 2 ^ (2 * L * L + 1) := by
  have hfact : m.factorial ≤ 2 ^ (m * L) := by
    calc m.factorial ≤ m ^ m := fact_le_pow m
      _ ≤ (2 ^ L) ^ m := Nat.pow_le_pow_left (le_trans hm (le_of_lt Nat.lt_two_pow_self)) m
      _ = 2 ^ (m * L) := by rw [← pow_mul, mul_comm]
  have hpow : (2 ^ L) ^ m = 2 ^ (m * L) := by rw [← pow_mul, mul_comm]
  calc m.factorial * (2 ^ L) ^ m
      ≤ 2 ^ (m * L) * 2 ^ (m * L) := Nat.mul_le_mul hfact (le_of_eq hpow)
    _ = 2 ^ (2 * m * L) := by rw [← pow_add]; congr 1; ring
    _ < 2 ^ (2 * L * L + 1) := Nat.pow_lt_pow_right (by omega) (by nlinarith)

lemma solveFromMask_spec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (q : Fin n → ℚ)
    (S : Finset (Fin n))
    (hdet : (M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))).det ≠ 0) :
    let A := M.submatrix (fun i : S => (i : Fin n)) (fun i : S => (i : Fin n))
    let c := A.cramer (fun i : S => -q i)
    solveFromMask (encPair ((List.finRange n).map fun i => decide (i ∈ S)) (encodeInstance n M q)) =
      encodeVec (fun i : Fin n => if h : i ∈ S then c ⟨i, h⟩ / A.det else 0) := by
  intro A c
  let x := encodeInstance n M q
  let L := x.length
  let m := S.card
  let mask := (List.finRange n).map fun i => decide (i ∈ S)
  let z : Fin n → ℚ := fun i => if h : i ∈ S then c ⟨i, h⟩ / A.det else 0
  obtain ⟨hL2, hnL, hnn, hBCeq, hBMge⟩ := envBCap_ge M q
  have hL2' : 2 ≤ L := hL2
  have hnL' : n ≤ L := hnL
  have hnn' : n * (n + 1) ≤ L := hnn
  have hBCeq' : 16 * (envBM x).length + 16 * L + 64 = (envBCap x).length := hBCeq
  have hBMge' : L * (4 * L + 16) ≤ (envBM x).length := hBMge
  have hm_le : m ≤ n := by simpa [m] using Finset.card_le_univ S
  have hn_len : (Nat.bits n).length ≤ L := le_trans (bits_len_le_nat n) hnL
  have hm_len : (Nat.bits m).length ≤ L := le_trans (bits_len_le_nat m) (le_trans hm_le hnL)
  have hext_cap : ∀ i m' : ℕ, i ≤ n → m' ≤ n →
      (encPair (encPair (Nat.bits n) ((List.finRange n).drop i |>.map fun j => decide (j ∈ S)))
        (encPair (Nat.bits i) (encPair (Nat.bits m')
          (encList (((List.finRange n).take i).filter (fun j => decide (j ∈ S)) |>.reverse.map (fun j => Nat.bits j.val)))))).length ≤
        (envBCap x).length := by
    intro i m' hi hm'
    have h1 : ((List.finRange n).drop i |>.map fun j => decide (j ∈ S)).length ≤ L := by simp; omega
    have h2 : (Nat.bits i).length ≤ L := le_trans (bits_len_le_nat i) (by omega)
    have h3 : (Nat.bits m').length ≤ L := le_trans (bits_len_le_nat m') (by omega)
    have h4 := encList_length_le_mul (((List.finRange n).take i).filter (fun j => decide (j ∈ S)) |>.reverse.map (fun j => Nat.bits j.val))
      L (fun item hitem => by
        simp only [List.mem_map, List.mem_reverse, List.mem_filter] at hitem
        obtain ⟨idx, _, rfl⟩ := hitem
        exact le_trans (bits_len_le_nat idx.val) (le_trans (le_of_lt idx.isLt) hnL'))
    have h5 : (((List.finRange n).take i).filter (fun j => decide (j ∈ S)) |>.reverse.map (fun j => Nat.bits j.val)).length ≤ n := by
      simp only [List.length_map, List.length_reverse]
      have := List.length_filter_le (fun j : Fin n => decide (j ∈ S)) ((List.finRange n).take i)
      have htk : ((List.finRange n).take i).length ≤ n := by rw [List.length_take, List.length_finRange]; omega
      omega
    simp only [encPair_length]; nlinarith
  have hext := extStep_spec S x hnL hext_cap
  have hclr := clearDenom_eq M q S
  obtain ⟨σf, hdetf, hbar⟩ := bareissRun_spec M q S hdet
  let Mσ := (clearMat M q S).submatrix σf id
  let Tmat := bareissMat Mσ m le_rfl
  let Tm := encList (matToList Tmat)
  have hsol_row := bareiss_row_cancel M q S σf hdet
  have hTm_len : Tm.length ≤ (envBM x).length := bareissMat_encList_len_le M q S σf m le_rfl
  let oenv := encPair (Nat.bits n) (encPair (Nat.bits m) Tm)
  have hoenv_len : oenv.length ≤ (envBM x).length + 4 * L + 4 := by
    simp only [oenv, encPair_length]; omega
  -- Entry length bound for every `encodeRat (z j)`
  have hz_len : ∀ j : Fin n, (encodeRat (z j)).length ≤ 8 * L * L + 13 := by
    intro j
    by_cases hj : j ∈ S
    · let p : Fin m := (maskEquiv S).symm ⟨j, hj⟩
      have hjp : (maskEquiv S p).val = j := by simp [p]
      obtain ⟨_, hne, heq⟩ := hsol_row p
      have hz_eq : z j = (Tmat p (Fin.last m) : ℚ) / (Tmat p p.castSucc : ℚ) := by
        simp only [z, hj, ↓reduceDIte]
        have h' : (Tmat p (Fin.last m) : ℚ) / (Tmat p p.castSucc : ℚ) =
            A.cramer (fun i : S => -q i) (maskEquiv S p) / A.det := heq
        rw [h']; simp [p, c]
      have hden_ne : Tmat p p.castSucc ≠ 0 := by dsimp only [Tmat, Mσ, m]; rw [(hsol_row p).1]; exact hne
      have hbd_num := bareissMat_bound Mσ m le_rfl (2 ^ L) Nat.one_le_two_pow
        (fun r c' => le_of_lt (clearMat_entry_bound M q S (σf r) c')) p (Fin.last m)
      have hbd_den := bareissMat_bound Mσ m le_rfl (2 ^ L) Nat.one_le_two_pow
        (fun r c' => le_of_lt (clearMat_entry_bound M q S (σf r) c')) p p.castSucc
      have hfact : m.factorial * (2 ^ L) ^ m < 2 ^ (2 * L * L + 1) :=
        fact_mul_pow_lt_two_pow (le_trans hm_le hnL)
      have hnum_lt : (Tmat p (Fin.last m)).natAbs < 2 ^ (2 * L * L + 1) := lt_of_le_of_lt hbd_num hfact
      have hden_lt : (Tmat p p.castSucc).natAbs < 2 ^ (2 * L * L + 1) := lt_of_le_of_lt hbd_den hfact
      have hfrac : z j = ((if Tmat p p.castSucc < 0 then -Tmat p (Fin.last m) else Tmat p (Fin.last m) : ℤ) : ℚ) /
          ((Tmat p p.castSucc).natAbs : ℚ) := by
        rw [hz_eq]
        by_cases hneg : Tmat p p.castSucc < 0
        · simp only [hneg, ↓reduceIte, Int.cast_neg]
          rw [show ((Tmat p p.castSucc).natAbs : ℚ) = -(Tmat p p.castSucc : ℚ) by
            rw [← Int.cast_natCast, show ((Tmat p p.castSucc).natAbs : ℤ) = -Tmat p p.castSucc by omega, Int.cast_neg]]
          field_simp
        · simp only [hneg, ↓reduceIte]
          rw [show ((Tmat p p.castSucc).natAbs : ℚ) = (Tmat p p.castSucc : ℚ) by
            rw [← Int.cast_natCast, show ((Tmat p p.castSucc).natAbs : ℤ) = Tmat p p.castSucc by omega]]
      rw [hfrac]
      have hna : (if Tmat p p.castSucc < 0 then -Tmat p (Fin.last m) else Tmat p (Fin.last m)).natAbs < 2 ^ (2 * L * L + 1) := by
        split_ifs <;> simpa using hnum_lt
      have hden_pos : 0 < (Tmat p p.castSucc).natAbs := Int.natAbs_pos.mpr hden_ne
      have hlen_rat := encodeRat_div_len_le
        (if Tmat p p.castSucc < 0 then -Tmat p (Fin.last m) else Tmat p (Fin.last m))
        (Tmat p p.castSucc).natAbs hden_pos (2 * L * L + 1) hna hden_lt
      linarith
    · simp only [z, hj, ↓reduceDIte]
      have h0 : (encodeRat 0).length = 7 := by decide
      rw [h0]; nlinarith
  have hrev_len : ∀ l : List (List Bool), (encList l.reverse).length = (encList l).length := by
    intro l; induction l with
    | nil => simp
    | cons a as ih => simp [List.reverse_cons, encList_append, encList_cons, encPair_length, ih]; omega
  let stOf : ℕ → List Bool := fun i =>
    let pref := (List.finRange n).take i
    let pos := (pref.filter (fun j => decide (j ∈ S))).length
    encPair oenv (encPair ((List.finRange n).drop i |>.map fun j => decide (j ∈ S))
      (encPair (Nat.bits i) (encPair (Nat.bits pos) (encList (pref.reverse.map fun j => encodeRat (z j))))))
  have hiter : ∀ i ≤ n, outStep^[i] (stOf 0) = stOf i := by
    intro i hi; induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      set pref := (List.finRange n).take i
      set pos := (pref.filter (fun j => decide (j ∈ S))).length
      have hfl_len : ((List.finRange n).filter (fun j => decide (j ∈ S))).length = m := by
        have := maskIndices_length S; simpa [maskIndices, m] using this
      have hpos_le : pos ≤ m := by
        have h1 : (pref.filter (fun j => decide (j ∈ S))).length ≤
            ((List.finRange n).filter (fun j => decide (j ∈ S))).length := by
          have hsp := (List.take_append_drop i (List.finRange n)).symm
          conv_rhs => rw [hsp, List.filter_append, List.length_append]
          exact Nat.le_add_right _ _
        exact le_trans h1 (le_of_eq hfl_len)
      have hdrop : (List.finRange n).drop i = (⟨i, by omega⟩ : Fin n) :: (List.finRange n).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
      have htake : (List.finRange n).take (i + 1) = pref ++ [⟨i, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp [pref]
      simp only [stOf, outStep, oenv, t1, t2, decFst_encPair, decSnd_encPair,
        natLt_eq, natVal_bits, show i < n by omega, decide_true, List.head?_cons, beq_self_eq_true, ↓reduceIte,
        hdrop, htake, List.map_cons, List.tail_cons, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.filter_append, List.filter_singleton, natInc_bits]
      by_cases hmem : (⟨i, by omega⟩ : Fin n) ∈ S
      · have hpos_lt : pos < m := by
          have h1 : (pref.filter (fun j => decide (j ∈ S))).length + 1 ≤
              ((List.finRange n).filter (fun j => decide (j ∈ S))).length := by
            have hsp := (List.take_append_drop (i + 1) (List.finRange n)).symm
            rw [htake] at hsp
            conv_rhs => rw [hsp, List.filter_append, List.length_append]
            simp [List.filter_append, List.filter_singleton, hmem, pref]
          exact Nat.lt_of_succ_le (le_trans h1 (le_of_eq hfl_len))
        have he_pos : (maskEquiv S ⟨pos, hpos_lt⟩).val = ⟨i, by omega⟩ := by
          have hsp : (List.finRange n).filter (fun j => decide (j ∈ S)) =
              pref.filter (fun j => decide (j ∈ S)) ++ (⟨i, by omega⟩ : Fin n) ::
                (((List.finRange n).drop (i + 1)).filter (fun j => decide (j ∈ S))) := by
            have hs := (List.take_append_drop i (List.finRange n)).symm
            rw [hdrop] at hs
            conv_lhs => rw [hs, List.filter_append, List.filter_cons]
            simp [hmem, pref]
          change ((List.finRange n).filter (fun j => decide (j ∈ S)))[pos]'(by rw [hfl_len]; exact hpos_lt) = ⟨i, by omega⟩
          simp only [hsp]
          rw [List.getElem_append_right (by exact le_rfl)]
          simp [pos]
        have hnum_get := matGet_eq Tmat ⟨pos, hpos_lt⟩ (Fin.last m)
        have hden_get := matGet_eq Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc
        have hden_ne : Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc ≠ 0 := by
          dsimp only [Tmat, Mσ, m]; rw [(hsol_row ⟨pos, hpos_lt⟩).1]; exact (hsol_row ⟨pos, hpos_lt⟩).2.1
        have hrat_eq : encRatRed (encPair (if Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc < 0
              then intNeg (encZ (Tmat ⟨pos, hpos_lt⟩ (Fin.last m)))
              else encZ (Tmat ⟨pos, hpos_lt⟩ (Fin.last m)))
            (intAbs (encZ (Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc)))) =
            encodeRat (z ⟨i, by omega⟩) := by
          rw [intAbs_encZ]
          have hz_i : z ⟨i, by omega⟩ = (Tmat ⟨pos, hpos_lt⟩ (Fin.last m) : ℚ) /
              (Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc : ℚ) := by
            simp only [z, hmem, ↓reduceDIte]
            have hsub_eq : (⟨⟨i, by omega⟩, hmem⟩ : S) = maskEquiv S ⟨pos, hpos_lt⟩ := Subtype.ext he_pos.symm
            rw [hsub_eq]
            exact (hsol_row ⟨pos, hpos_lt⟩).2.2.symm
          have hdp_pos : 0 < (Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc).natAbs :=
            Int.natAbs_pos.mpr hden_ne
          by_cases hneg : Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc < 0
          · simp only [hneg, ↓reduceIte, intNeg_encZ]
            rw [encRatRed_eq _ _ hdp_pos, hz_i]
            refine congrArg encodeRat ?_
            rw [show ((Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc).natAbs : ℚ) =
              -(Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc : ℚ) by
                rw [← Int.cast_natCast, show ((Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc).natAbs : ℤ) =
                  -Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc by omega, Int.cast_neg]]
            push_cast; field_simp
          · simp only [hneg, ↓reduceIte]
            rw [encRatRed_eq _ _ hdp_pos, hz_i]
            refine congrArg encodeRat ?_
            rw [show ((Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc).natAbs : ℚ) =
              (Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc : ℚ) by
                rw [← Int.cast_natCast, show ((Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc).natAbs : ℤ) =
                  Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc by omega]]
        have hST : (some true == some true) = true := rfl
        simp only [hmem, decide_true, List.head?_cons, hST, ↓reduceIte,
          List.length_append, List.length_singleton, hnum_get, hden_get, encList_cons]
        have hhd : ((encZ (Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc)).head? == some true) =
            decide (Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc < 0) := by
          by_cases hneg : Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc < 0 <;> simp [encZ, hneg]
        have hif : (if ((encZ (Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc)).head? == some true) = true
              then intNeg (encZ (Tmat ⟨pos, hpos_lt⟩ (Fin.last m)))
              else encZ (Tmat ⟨pos, hpos_lt⟩ (Fin.last m))) =
            (if Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc < 0
              then intNeg (encZ (Tmat ⟨pos, hpos_lt⟩ (Fin.last m)))
              else encZ (Tmat ⟨pos, hpos_lt⟩ (Fin.last m))) := by
          rw [hhd]; simp only [decide_eq_true_eq]
        have hpos_eq : ((List.finRange n).take i |>.filter fun j => decide (j ∈ S)).length = pos := rfl
        rw [show matGet Tm (Nat.bits m) (Nat.bits (((List.finRange n).take i |>.filter fun j => decide (j ∈ S)).length)) (Nat.bits m) = encZ (Tmat ⟨pos, hpos_lt⟩ (Fin.last m)) from by rw [hpos_eq]; exact hnum_get,
          show matGet Tm (Nat.bits m) (Nat.bits (((List.finRange n).take i |>.filter fun j => decide (j ∈ S)).length)) (Nat.bits (((List.finRange n).take i |>.filter fun j => decide (j ∈ S)).length)) = encZ (Tmat ⟨pos, hpos_lt⟩ (⟨pos, hpos_lt⟩ : Fin m).castSucc) from by rw [hpos_eq]; exact hden_get]
        rw [hif, hrat_eq]
        rfl
      · have hz0 : encodeRat (z ⟨i, by omega⟩) = [false, false, false, true, true, false, false] := by
          simp only [z, hmem, ↓reduceDIte]; rfl
        simp [hmem, hz0, encList_cons, pref, List.map_take]
  have hfix : ∀ s, outStep^[s] (stOf n) = stOf n := by
    intro s; induction s with
    | zero => rfl
    | succ s ihs =>
      rw [Function.iterate_succ_apply, show outStep (stOf n) = stOf n by
        simp [stOf, outStep, oenv, t1, t2, natLt_eq, natVal_bits]]
      exact ihs
  have htot : ∀ t ≤ L, outStep^[t] (stOf 0) = stOf (min t n) := by
    intro t _
    by_cases h : t ≤ n
    · rw [min_eq_left h]; exact hiter t h
    · rw [min_eq_right (by omega), show t = (t - n) + n by omega,
        Function.iterate_add_apply, hiter n le_rfl, hfix]
  have hbd : ∀ t ≤ L, (outStep^[t] (stOf 0)).length ≤ (envBCap x).length := by
    intro t ht; rw [htot t ht]
    set k := min t n
    have hk_le : k ≤ n := Nat.min_le_right _ _
    have hrem_len : ((List.finRange n).drop k |>.map fun j => decide (j ∈ S)).length ≤ L := by simp; omega
    have hkl : (Nat.bits k).length ≤ L := le_trans (bits_len_le_nat k) (by omega)
    have hpos_len : (Nat.bits (((List.finRange n).take k).filter (fun j => decide (j ∈ S))).length).length ≤ L := by
      apply le_trans (bits_len_le_nat _)
      have := List.length_filter_le (fun j : Fin n => decide (j ∈ S)) ((List.finRange n).take k)
      have htk : ((List.finRange n).take k).length ≤ n := by rw [List.length_take, List.length_finRange]; omega
      omega
    have hacc_len : (encList (((List.finRange n).take k).reverse.map fun j => encodeRat (z j))).length ≤
        L * (16 * L * L + 28) := by
      have h1 := encList_length_le_mul (((List.finRange n).take k).reverse.map fun j => encodeRat (z j))
        (8 * L * L + 13) (fun item hitem => by
          simp only [List.mem_map, List.mem_reverse] at hitem
          obtain ⟨j, _, rfl⟩ := hitem; exact hz_len j)
      have h2 : (((List.finRange n).take k).reverse.map fun j => encodeRat (z j)).length ≤ L := by
        simp only [List.length_map, List.length_reverse]
        have htk : ((List.finRange n).take k).length ≤ n := by rw [List.length_take, List.length_finRange]; omega
        exact le_trans htk hnL
      exact le_trans h1 (by
        rw [show 2 * (8 * L * L + 13) + 2 = 16 * L * L + 28 by ring]
        exact Nat.mul_le_mul_right (16 * L * L + 28) h2)
    have hBM_eq : (envBM x).length = L * (4 * L * L + 14) := by
      rw [envBM_length, envBE_length]; ring
    have hacc_le_BM : L * (16 * L * L + 28) ≤ 4 * (envBM x).length := by
      rw [hBM_eq]
      calc L * (16 * L * L + 28) = 4 * (L * (4 * L * L + 7)) := by ring
        _ ≤ 4 * (L * (4 * L * L + 14)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left L (by omega))
    simp only [stOf, encPair_length]
    omega
  have hinit_eq : encPair oenv (encPair mask (encPair [] (encPair [] []))) = stOf 0 := by
    simp [stOf, mask, bits_zero_eq4, encList_nil]
  have hn_x : natNorm (decFst x) = Nat.bits n := by
    simp only [x, encodeInstance_eq_encPair, decFst_encPair, natNorm_bits]
  have hclr' : clearDenom x (envBCap x) (parseMQ x) (Nat.bits n) (Nat.bits S.card) (encList (maskIndices S)) =
      encList (matToList (clearMat M q S)) := hclr
  have hbar' : bareissRun x (envBCap x) (Nat.bits S.card) (encList (matToList (clearMat M q S))) = Tm := hbar
  simp only [solveFromMask, t1, t2, decFst_encPair, decSnd_encPair, hn_x,
    show encodeInstance n M q = x from rfl,
    show mask = (List.finRange n).map fun i => decide (i ∈ S) from rfl,
    hext]
  rw [hclr', hbar',
    show encPair (Nat.bits n) (encPair (Nat.bits S.card) Tm) = oenv from rfl,
    show ((List.finRange n).map fun i => decide (i ∈ S)) = mask from rfl,
    hinit_eq, iterCap_eq _ _ _ _ hbd, htot L le_rfl, min_eq_right hnL']
  simp only [stOf, decSnd_encPair, listRev_eq, ← List.map_reverse, List.reverse_reverse,
    List.take_of_length_le (by simp : (List.finRange n).length ≤ n), listConcat_eq,
    encodeVec, List.flatMap_def]
  rfl

end OMA.P_g_p_matrix_lcp_poly_R1_H3

private lemma poly_comp_eq4 {f₁ f₂ g : List Bool → List Bool}
    (hf₁ : PolyTimeFun f₁)
    (hf₂ : PolyTimeFun f₂)
    (heq : ∀ x, f₂ (f₁ x) = g x) :
    PolyTimeFun g := by
  have h := OMA.P_g_p_matrix_lcp_poly_R1_H3.poly_comp hf₁ hf₂
  rwa [show (f₂ ∘ f₁) = g from funext heq] at h

/-- Proof of `OMA.R_g_p_matrix_lcp_poly_R1.H3`: given any polynomial-time support-mask
producer `f`, `fun x => solveFromMask (encPair (f x) x)` parses `(n, M, q)`, clears row
denominators, solves the `|S| × |S|` linear system via fraction-free Gauss-Jordan (Bareiss)
elimination over `ℤ` with row pivoting, reduces each coordinate by its `gcd`, and outputs
`encodeVec` padded with zeros outside `S`. -/
theorem OMA.solution : OMA.R_g_p_matrix_lcp_poly_R1.H3 := by
  intro f hf
  refine ⟨fun x => OMA.P_g_p_matrix_lcp_poly_R1_H3.solveFromMask
    (OMA.P_g_p_matrix_lcp_poly_R1_H3.encPair (f x) x),
    poly_comp_eq4
      (OMA.P_g_p_matrix_lcp_poly_R1_H3.poly_pair hf OMA.P_g_p_matrix_lcp_poly_R1_H3.poly_id)
      OMA.P_g_p_matrix_lcp_poly_R1_H3.poly_solveFromMask
      (fun _ => rfl),
    fun n M q S hmask hdet => ?_⟩
  dsimp only
  rw [hmask]
  exact OMA.P_g_p_matrix_lcp_poly_R1_H3.solveFromMask_spec M q S hdet
