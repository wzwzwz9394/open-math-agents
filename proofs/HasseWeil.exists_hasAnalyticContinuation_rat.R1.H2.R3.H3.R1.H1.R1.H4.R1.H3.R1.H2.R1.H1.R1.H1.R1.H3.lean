import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1

-- Step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1.R1.H1.R1
-- Credit: @seionwon
-- H3 := ∀ (p l : ℕ) [Fact l.Prime], p.Prime → p ≠ l →   ∀ (I : Type) [Group I] (σ : I →* Matrix (Fin 2) (Fin 2) ℤ_[l]) (W : Subgroup I) (F : MulAut I),     (∀ i, (σ i).det = 1) →     (∀ w ∈ W, ∀ n, ∃ k : ℕ, (σ w ^ (p^k)).map (PadicInt.toZModPow n) = 1) →     (∀ i, (σ (F i)).trace = (σ i).trace ∧ F i * (i^p)⁻¹ ∈ W) →     (∀ w, F w ∈ W → w ∈ W) →     ((∀ w ∈ W, σ w = 1) → ¬∃ x : Fin 2 → ℤ_[l], x ≠ 0 ∧ ∀ i, (σ i).mulVec x = x) →     ∃ i, (σ i).trace ≠ 2 ∧ ∃ n : ℕ, 0 < n ∧ (σ i ^ n).trace = 2

/-!
Proof of H3 for the Hasse-Weil analytic continuation reduction.
-/

namespace HasseWeilH3Aux

private lemma matrix_map_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix (Fin 2) (Fin 2) R) (k : ℕ) : (A ^ k).map φ = (A.map φ) ^ k := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma sq_eq_trace_smul_sub_one {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) :
    A ^ 2 = A.trace • A - 1 := by
  rw [sq]
  simp only [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Matrix.trace_fin_two, Fin.isValue, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
  · linear_combination -hdet
  · ring
  · ring
  · linear_combination -hdet

private lemma pow_add_two_eq {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) (k : ℕ) :
    A ^ (k + 2) = A.trace • A ^ (k + 1) - A ^ k := by
  calc
    A ^ (k + 2) = A ^ 2 * A ^ k := by rw [← pow_add, add_comm]
    _ = (A.trace • A - 1) * A ^ k := by rw [sq_eq_trace_smul_sub_one A hdet]
    _ = A.trace • (A * A ^ k) - A ^ k := by rw [sub_mul, smul_mul_assoc, one_mul]
    _ = A.trace • A ^ (k + 1) - A ^ k := by rw [← pow_succ']

private lemma trace_pow_add_two {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) (k : ℕ) :
    (A ^ (k + 2)).trace = A.trace * (A ^ (k + 1)).trace - (A ^ k).trace := by
  rw [pow_add_two_eq A hdet k, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

private lemma trace_pow_sub_two_expand {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) (k : ℕ) :
    ∃ r : R, (A ^ k).trace - 2 = (k : R) ^ 2 * (A.trace - 2) + (A.trace - 2) ^ 2 * r := by
  suffices h : ∀ n : ℕ,
      (∃ r0 : R, (A ^ n).trace - 2 = (n : R) ^ 2 * (A.trace - 2) + (A.trace - 2) ^ 2 * r0) ∧
      (∃ r1 : R, (A ^ (n + 1)).trace - 2 =
        ((n + 1 : ℕ) : R) ^ 2 * (A.trace - 2) + (A.trace - 2) ^ 2 * r1) from
    (h k).1
  intro n
  induction n with
  | zero =>
    refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
    · simp [Matrix.trace_fin_two]
    · simp
  | succ n ih =>
    rcases ih with ⟨⟨r0, hr0⟩, ⟨r1, hr1⟩⟩
    refine ⟨⟨r1, hr1⟩, ⟨2 * r1 - r0 + ((n + 1 : ℕ) : R) ^ 2 + (A.trace - 2) * r1, ?_⟩⟩
    have hrec := trace_pow_add_two A hdet n
    push_cast at hr1 ⊢
    linear_combination hrec + A.trace * hr1 - hr0

private lemma padicInt_isUnit_of_toZMod_ne_zero {l : ℕ} [Fact l.Prime]
    {z : ℤ_[l]} (hz : PadicInt.toZMod z ≠ 0) : IsUnit z := by
  have h : z ∉ IsLocalRing.maximalIdeal ℤ_[l] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact hz
  rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at h

private lemma padicInt_eq_zero_of_forall_toZModPow {l : ℕ} [Fact l.Prime]
    {x : ℤ_[l]} (hx : ∀ n : ℕ, PadicInt.toZModPow n x = 0) : x = 0 := by
  by_contra hne
  have hmem : x ∈ Ideal.span {(l : ℤ_[l]) ^ (x.valuation + 1)} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact hx (x.valuation + 1)
  have hle : x.valuation + 1 ≤ x.valuation :=
    (PadicInt.mem_span_pow_iff_le_valuation x hne (x.valuation + 1)).mp hmem
  omega

private lemma padicInt_toZMod_eq_zero_of_toZModPow_one {l : ℕ} [Fact l.Prime]
    {x : ℤ_[l]} (hx : PadicInt.toZModPow 1 x = 0) : PadicInt.toZMod x = 0 := by
  have h1 : x ∈ RingHom.ker (PadicInt.toZModPow 1 : ℤ_[l] →+* ZMod (l ^ 1)) := hx
  rw [PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker] at h1
  exact h1

private lemma padicInt_isUnit_natCast_prime {p l : ℕ} [Fact l.Prime]
    (hp : p.Prime) (hpl : p ≠ l) : IsUnit (p : ℤ_[l]) := by
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes Fact.out hp).mpr hpl.symm

private lemma trace_pow_prime_sub_two_eq_mul_unit {p l : ℕ} [Fact l.Prime]
    (hp : p.Prime) (hpl : p ≠ l)
    (B : Matrix (Fin 2) (Fin 2) ℤ_[l]) (hdet : B.det = 1)
    (hmod : PadicInt.toZMod (B.trace - 2) = 0) :
    ∃ u : ℤ_[l], IsUnit u ∧ (B ^ p).trace - 2 = (B.trace - 2) * u := by
  obtain ⟨r, hr⟩ := trace_pow_sub_two_expand B hdet p
  refine ⟨(p : ℤ_[l]) ^ 2 + (B.trace - 2) * r, ?_, ?_⟩
  · apply padicInt_isUnit_of_toZMod_ne_zero
    rw [map_add, map_mul, hmod, zero_mul, add_zero, map_pow]
    have hpu : IsUnit (PadicInt.toZMod (p : ℤ_[l])) :=
      (padicInt_isUnit_natCast_prime hp hpl).map PadicInt.toZMod
    exact (hpu.pow 2).ne_zero
  · linear_combination hr

private lemma trace_pow_prime_pow_sub_two_eq_mul_unit {p l : ℕ} [Fact l.Prime]
    (hp : p.Prime) (hpl : p ≠ l)
    (B : Matrix (Fin 2) (Fin 2) ℤ_[l]) (hdet : B.det = 1)
    (hmod : PadicInt.toZMod (B.trace - 2) = 0) (m : ℕ) :
    ∃ u : ℤ_[l], IsUnit u ∧ (B ^ (p ^ m)).trace - 2 = (B.trace - 2) * u := by
  induction m with
  | zero =>
    exact ⟨1, isUnit_one, by simp⟩
  | succ m ih =>
    obtain ⟨u, hu, heq⟩ := ih
    have hdetC : (B ^ (p ^ m)).det = 1 := by
      rw [Matrix.det_pow, hdet, one_pow]
    have hmodC : PadicInt.toZMod ((B ^ (p ^ m)).trace - 2) = 0 := by
      rw [heq, map_mul, hmod, zero_mul]
    obtain ⟨v, hv, heq2⟩ := trace_pow_prime_sub_two_eq_mul_unit hp hpl (B ^ (p ^ m)) hdetC hmodC
    refine ⟨u * v, hu.mul hv, ?_⟩
    rw [pow_succ, pow_mul, heq2, heq, mul_assoc]

private lemma pow_eq_one_add_smul_sub_one {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (hdet : A.det = 1) (htr : A.trace = 2) (m : ℕ) :
    A ^ m = 1 + (m : R) • (A - 1) := by
  have hnil : (A - 1) ^ 2 = 0 := by
    have hsq := sq_eq_trace_smul_sub_one A hdet
    rw [htr] at hsq
    calc
      (A - 1) ^ 2 = (A - 1) * (A - 1) := sq _
      _ = A ^ 2 - (2 : R) • A + 1 := by
        simp only [sub_mul, mul_sub, mul_one, one_mul, two_smul]
        rw [← sq]
        abel
      _ = 0 := by rw [hsq]; abel
  induction m with
  | zero => simp
  | succ m ih =>
    have hA : A = 1 + (A - 1) := by abel
    calc
      A ^ (m + 1) = A ^ m * A := pow_succ _ _
      _ = (1 + (m : R) • (A - 1)) * (1 + (A - 1)) := by rw [ih]; nth_rw 2 [hA]
      _ = 1 + (A - 1) + (m : R) • (A - 1) + (m : R) • (A - 1) ^ 2 := by
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, sq]
        abel
      _ = 1 + ((m + 1 : ℕ) : R) • (A - 1) := by
        rw [hnil, smul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel

private lemma exists_pow_trace_eq_two_of_trace_pow_prime {p l : ℕ} [Fact l.Prime]
    (hp : p.Prime) (A : Matrix (Fin 2) (Fin 2) ℤ_[l])
    (hdet : A.det = 1) (hfix : (A ^ p).trace = A.trace) :
    ∃ n : ℕ, 0 < n ∧ (A ^ n).trace = 2 := by
  let K := AlgebraicClosure ℚ_[l]
  let φ : ℤ_[l] →+* K := (algebraMap ℚ_[l] K).comp PadicInt.Coe.ringHom
  have hφ_inj : Function.Injective φ :=
    (RingHom.injective (algebraMap ℚ_[l] K)).comp Subtype.val_injective
  let t : K := φ A.trace
  let P : Polynomial K := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1
  have hP_deg : P.degree ≠ 0 := by
    have hnat : P.natDegree = 2 := by
      dsimp only [P]
      compute_degree!
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hnat; simp at hnat), hnat]
    decide
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root P hP_deg
  have hα_eq : α ^ 2 - t * α + 1 = 0 := by
    simpa [P, Polynomial.IsRoot] using hα_root
  have hα_ne : α ≠ 0 := by
    rintro rfl
    simp at hα_eq
  have hα_sum : α + α⁻¹ = t := by
    apply mul_right_cancel₀ hα_ne
    rw [add_mul, inv_mul_cancel₀ hα_ne]
    linear_combination hα_eq
  have htr_pow : ∀ m : ℕ, φ (A ^ m).trace = α ^ m + α⁻¹ ^ m := by
    suffices h : ∀ m : ℕ,
        φ (A ^ m).trace = α ^ m + α⁻¹ ^ m ∧
        φ (A ^ (m + 1)).trace = α ^ (m + 1) + α⁻¹ ^ (m + 1) from fun m => (h m).1
    intro m
    induction m with
    | zero =>
      constructor
      · simp [one_add_one_eq_two, map_ofNat]
      · simpa [t] using hα_sum.symm
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := congrArg φ (trace_pow_add_two A hdet m)
      rw [map_sub, map_mul] at hrec
      rw [hrec, ih.1, ih.2]
      change t * (α ^ (m + 1) + α⁻¹ ^ (m + 1)) - (α ^ m + α⁻¹ ^ m) =
        α ^ (m + 2) + α⁻¹ ^ (m + 2)
      rw [← hα_sum]
      have hinv : α * α⁻¹ = 1 := mul_inv_cancel₀ hα_ne
      calc
        (α + α⁻¹) * (α ^ (m + 1) + α⁻¹ ^ (m + 1)) - (α ^ m + α⁻¹ ^ m)
            = α ^ (m + 2) + α⁻¹ ^ (m + 2) + (α * α⁻¹) * α⁻¹ ^ m + (α * α⁻¹) * α ^ m -
                (α ^ m + α⁻¹ ^ m) := by
              rw [pow_succ, pow_succ, pow_succ, pow_succ]
              ring
        _ = α ^ (m + 2) + α⁻¹ ^ (m + 2) := by rw [hinv]; ring
  have hpeq : α ^ p + α⁻¹ ^ p = α + α⁻¹ := by
    rw [← htr_pow p, hfix, hα_sum]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have hmul : (α ^ (p - 1) - 1) * (α ^ (p + 1) - 1) = 0 := by
    have h1 : α ^ p * (α ^ p + α⁻¹ ^ p - (α + α⁻¹)) = 0 := by
      rw [hpeq, sub_self, mul_zero]
    have h2 : α ^ p * α⁻¹ ^ p = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hα_ne, one_pow]
    have h3 : α ^ p * α⁻¹ = α ^ (p - 1) := by
      nth_rw 1 [← hp1]
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hα_ne, mul_one]
    have h4 : α ^ p * α = α ^ (p + 1) := (pow_succ α p).symm
    have h5 : α ^ (p - 1) * α ^ (p + 1) = α ^ p * α ^ p := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    linear_combination h1 - h2 + h3 + h4 + h5
  rcases mul_eq_zero.mp hmul with hL | hR
  · refine ⟨p - 1, Nat.sub_pos_of_lt hp.one_lt, ?_⟩
    have hαp : α ^ (p - 1) = 1 := sub_eq_zero.mp hL
    apply hφ_inj
    rw [htr_pow (p - 1), hαp, inv_pow, hαp, inv_one, map_ofNat]
    norm_num
  · refine ⟨p + 1, Nat.succ_pos p, ?_⟩
    have hαp : α ^ (p + 1) = 1 := sub_eq_zero.mp hR
    apply hφ_inj
    rw [htr_pow (p + 1), hαp, inv_pow, hαp, inv_one, map_ofNat]
    norm_num

private lemma unipotent_mul_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    (A B : Matrix (Fin 2) (Fin 2) R)
    (hdetA : A.det = 1) (htrA : A.trace = 2)
    (hdetB : B.det = 1) (htrB : B.trace = 2)
    (htrAB : (A * B).trace = 2) :
    (B - 1) * (A - 1) = 0 := by
  let N := A - 1
  let M := B - 1
  change M * N = 0
  have hA : A = N + 1 := by simp [N]
  have hB : B = M + 1 := by simp [M]
  set a := N 0 0
  set b := N 0 1
  set c := N 1 0
  set d := N 1 1
  set a' := M 0 0
  set b' := M 0 1
  set c' := M 1 0
  set d' := M 1 1
  have hd : d = -a := by
    have : N 0 0 + N 1 1 = 0 := by
      simp only [N, Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte]
      simp only [Matrix.trace_fin_two] at htrA
      linear_combination htrA
    linear_combination this
  have hd' : d' = -a' := by
    have : M 0 0 + M 1 1 = 0 := by
      simp only [M, Matrix.sub_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte]
      simp only [Matrix.trace_fin_two] at htrB
      linear_combination htrB
    linear_combination this
  have hN : a ^ 2 + b * c = 0 := by
    rw [hA, Matrix.det_fin_two] at hdetA
    simp only [Matrix.add_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      add_zero] at hdetA
    change (a + 1) * (d + 1) - b * c = 1 at hdetA
    linear_combination -hdetA + (a + 1) * hd
  have hM : a' ^ 2 + b' * c' = 0 := by
    rw [hB, Matrix.det_fin_two] at hdetB
    simp only [Matrix.add_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      add_zero] at hdetB
    change (a' + 1) * (d' + 1) - b' * c' = 1 at hdetB
    linear_combination -hdetB + (a' + 1) * hd'
  have hT : 2 * a * a' + b * c' + c * b' = 0 := by
    rw [hA, hB] at htrAB
    have htr' : (N * M).trace + N.trace + M.trace + (1 : Matrix (Fin 2) (Fin 2) R).trace = 2 := by
      have hmul : (N + 1) * (M + 1) = N * M + N + M + 1 := by noncomm_ring
      rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add] at htrAB
      exact htrAB
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Fin.isValue, ↓reduceIte] at htr'
    change (a * a' + b * c' + (c * b' + d * d')) + (a + d) + (a' + d') + (1 + 1) = 2 at htr'
    linear_combination htr' + (a' - 1) * hd + (-d - 1) * hd'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply, Fin.isValue, Fin.zero_eta,
      Fin.mk_one]
  · change a' * a + b' * c = 0
    apply sq_eq_zero_iff.mp
    linear_combination a ^ 2 * hM - b' * c' * hN + b' * c * hT
  · change a' * b + b' * d = 0
    apply sq_eq_zero_iff.mp
    linear_combination b ^ 2 * hM + b' ^ 2 * hN - b * b' * hT +
      b' * (2 * a' * b + b' * (d - a)) * hd
  · change c' * a + d' * c = 0
    apply sq_eq_zero_iff.mp
    linear_combination c' ^ 2 * hN + c ^ 2 * hM - c * c' * hT +
      c * (2 * c' * a + c * (d' - a')) * hd'
  · change c' * b + d' * d = 0
    apply sq_eq_zero_iff.mp
    linear_combination a' ^ 2 * hN - b * c * hM + b * c' * hT +
      (2 * c' * b + d' * d + a' * a) * (d' * hd + (-a) * hd')

end HasseWeilH3Aux

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro p l _ hp hpl I _ σ W F hdet hW hF _ htame
  by_cases hWtr : ∃ w ∈ W, (σ w).trace ≠ 2
  · obtain ⟨w, hwW, hwtr⟩ := hWtr
    obtain ⟨k0, hk0⟩ := hW w hwW 1
    let B : Matrix (Fin 2) (Fin 2) ℤ_[l] := σ w ^ (p ^ k0)
    have hBdet : B.det = 1 := by
      simp [B, Matrix.det_pow, hdet]
    have hBmod1 : PadicInt.toZModPow 1 (B.trace - 2) = 0 := by
      have htr1 := congrArg Matrix.trace hk0
      simp only [Matrix.trace_fin_two, Matrix.map_apply, Matrix.one_apply, Fin.isValue,
        ↓reduceIte, one_add_one_eq_two] at htr1
      rw [map_sub, Matrix.trace_fin_two, map_add, map_ofNat]
      simpa [B] using sub_eq_zero.mpr htr1
    have hBmod : PadicInt.toZMod (B.trace - 2) = 0 :=
      HasseWeilH3Aux.padicInt_toZMod_eq_zero_of_toZModPow_one hBmod1
    have hBtr : B.trace = 2 := by
      apply sub_eq_zero.mp
      apply HasseWeilH3Aux.padicInt_eq_zero_of_forall_toZModPow
      intro n
      obtain ⟨k1, hk1⟩ := hW w hwW n
      let m := max k0 k1
      have hmk0 : k0 + (m - k0) = m := Nat.add_sub_of_le (le_max_left k0 k1)
      have hmk1 : k1 + (m - k1) = m := Nat.add_sub_of_le (le_max_right k0 k1)
      have hmap_m : (σ w ^ (p ^ m)).map (PadicInt.toZModPow n) = 1 := by
        have hpow : σ w ^ (p ^ m) = (σ w ^ (p ^ k1)) ^ (p ^ (m - k1)) := by
          rw [← pow_mul, ← pow_add, hmk1]
        rw [hpow, HasseWeilH3Aux.matrix_map_pow, hk1, one_pow]
      have htr_m : PadicInt.toZModPow n ((σ w ^ (p ^ m)).trace - 2) = 0 := by
        have htr' := congrArg Matrix.trace hmap_m
        simp only [Matrix.trace_fin_two, Matrix.map_apply, Matrix.one_apply, Fin.isValue,
          ↓reduceIte, one_add_one_eq_two] at htr'
        rw [map_sub, Matrix.trace_fin_two, map_add, map_ofNat]
        exact sub_eq_zero.mpr htr'
      have hBpow : B ^ (p ^ (m - k0)) = σ w ^ (p ^ m) := by
        dsimp only [B]
        rw [← pow_mul, ← pow_add, hmk0]
      obtain ⟨u, hu, hu_eq⟩ :=
        HasseWeilH3Aux.trace_pow_prime_pow_sub_two_eq_mul_unit hp hpl B hBdet hBmod (m - k0)
      rw [hBpow] at hu_eq
      rw [hu_eq, map_mul] at htr_m
      have hu_n : IsUnit (PadicInt.toZModPow n u) := hu.map (PadicInt.toZModPow n)
      exact hu_n.mul_left_eq_zero.mp htr_m
    exact ⟨w, hwtr, p ^ k0, pow_pos hp.pos k0, hBtr⟩
  · push Not at hWtr
    have hW1 : ∀ w ∈ W, σ w = 1 := by
      intro w hwW
      have htrw : (σ w).trace = 2 := hWtr w hwW
      have hdetw : (σ w).det = 1 := hdet w
      apply sub_eq_zero.mp
      ext i j
      apply HasseWeilH3Aux.padicInt_eq_zero_of_forall_toZModPow
      intro n
      obtain ⟨k, hk⟩ := hW w hwW n
      have hpow := HasseWeilH3Aux.pow_eq_one_add_smul_sub_one (σ w) hdetw htrw (p ^ k)
      have hij := congrFun (congrFun hk i) j
      rw [hpow] at hij
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        map_add, map_mul] at hij
      have h1ij : PadicInt.toZModPow n ((1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) i j) =
          (1 : Matrix (Fin 2) (Fin 2) (ZMod (l ^ n))) i j := by
        fin_cases i <;> fin_cases j <;> simp
      rw [h1ij] at hij
      have hmul0 : PadicInt.toZModPow n (((p ^ k : ℕ) : ℤ_[l])) *
          PadicInt.toZModPow n ((σ w - 1) i j) = 0 := by
        linear_combination hij
      have hpu : IsUnit (PadicInt.toZModPow n (((p ^ k : ℕ) : ℤ_[l]))) := by
        rw [Nat.cast_pow]
        exact ((HasseWeilH3Aux.padicInt_isUnit_natCast_prime hp hpl).pow k).map
          (PadicInt.toZModPow n)
      exact hpu.mul_right_eq_zero.mp hmul0
    have hpow_tr : ∀ i : I, (σ i ^ p).trace = (σ i).trace := by
      intro i
      have hmem : F i * (i ^ p)⁻¹ ∈ W := (hF i).2
      have hFi : F i = (F i * (i ^ p)⁻¹) * i ^ p := by group
      have hσFi : σ (F i) = σ i ^ p := by
        rw [hFi, map_mul, hW1 _ hmem, one_mul, map_pow]
      rw [← hσFi, (hF i).1]
    by_cases hex : ∃ i : I, (σ i).trace ≠ 2
    · obtain ⟨i, hitr⟩ := hex
      exact ⟨i, hitr, HasseWeilH3Aux.exists_pow_trace_eq_two_of_trace_pow_prime hp
        (σ i) (hdet i) (hpow_tr i)⟩
    · push Not at hex
      exfalso
      apply htame hW1
      by_cases hall1 : ∀ i : I, σ i = 1
      · refine ⟨![1, 0], ?_, ?_⟩
        · intro h0
          have := congrFun h0 0
          simp at this
        · intro i
          rw [hall1 i, Matrix.one_mulVec]
      · push Not at hall1
        obtain ⟨g, hg⟩ := hall1
        have hNne : σ g - 1 ≠ 0 := sub_ne_zero.mpr hg
        have hexrc : ∃ r c : Fin 2, (σ g - 1) r c ≠ 0 := by
          by_contra h
          push Not at h
          apply hNne
          ext r c
          exact h r c
        obtain ⟨r, c, hrc⟩ := hexrc
        let v : Fin 2 → ℤ_[l] := fun k => (σ g - 1) k c
        refine ⟨v, ?_, ?_⟩
        · intro hv0
          exact hrc (congrFun hv0 r)
        · intro i
          have hMN : (σ i - 1) * (σ g - 1) = 0 := by
            apply HasseWeilH3Aux.unipotent_mul_eq_zero (σ g) (σ i) (hdet g) (hex g) (hdet i) (hex i)
            rw [← map_mul]
            exact hex (g * i)
          have hsub0 : (σ i - 1).mulVec v = 0 := by
            ext k
            change ∑ j : Fin 2, (σ i - 1) k j * (σ g - 1) j c = 0
            have hk := congrFun (congrFun hMN k) c
            simpa [Matrix.mul_apply] using hk
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub0
          exact hsub0
