import OMAReductions.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from:
- Evan Sinclair Smith, buchi-palomar, https://github.com/evnsnclr/buchi-palomar,
  commit 32287af3914d1b86cea20df814524c116d8d915a (Apache-2.0)
- OpenAI, openai/math (Apache-2.0)
- The Formal Conjectures Authors, google-deepmind/formal-conjectures (Apache-2.0)
Statement R2 of Buchi.buchi_problem credited to @bigdegenenergy.
This closed atomic reduction tree partitions the 637-module proof of Büchi's problem
into self-contained reductions and leaf proofs (each <= 524,288 B), replacing `diag_bound`
with explicit `BoundCore` proof terms, `scl` with elementary proofs, `opaque` with
`Classical.choose`, and `local notation`/disallowed attributes with plain Lean 4.
-/

-- === MOD 202: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Denominators ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open NumberField Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {s : ℕ}
section
variable {ι κ : Type*} {R S : Type*} [CommRing R] [CommRing S]
lemma trunc_rename_map (f : R →+* S) (g : ι → κ) {p q : MvPolynomial ι R}
    (h : trunc s p = trunc s q) :
    trunc s (rename g (map f p)) = trunc s (rename g (map f q)) := by
  let φ := (rename g).toRingHom.comp (map f)
  have hφ : idealOfVars ι R ^ s ≤ (idealOfVars κ S ^ s).comap φ := by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    refine Ideal.pow_right_mono ?_ s
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change rename g (map f (X i)) ∈ idealOfVars κ S
    rw [map_X, rename_X]
    exact Ideal.subset_span (Set.mem_range_self _)
  change trunc s (φ p) = trunc s (φ q)
  rw [Ideal.Quotient.eq, ← map_sub]
  exact Ideal.mem_comap.mp (hφ (Ideal.Quotient.eq.mp h))
lemma expandAt_rename (f : R →+* S) (g : ι → κ) {b : ι → R} {a : κ → S}
    (ha : ∀ i, a (g i) = f (b i)) (p : MvPolynomial ι ℤ) :
    expandAt a (rename g p) = rename g (map f (expandAt b p)) := by
  rw [map_expandAt]
  have h : (expandAt a).comp (rename g).toRingHom =
      (rename g).toRingHom.comp (expandAt (f ∘ b)) := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int ..) fun i => ?_
    simp [expandAt_apply, ha]
  exact DFunLike.congr_fun h p
lemma trunc_of_jetAt (f : R →+* S) (g : ι → κ) {b : ι → R} {a : κ → S}
    (ha : ∀ i, a (g i) = f (b i)) (hs : 0 < s) {p q : MvPolynomial ι ℤ} {y : R}
    (h : jetAt s b q = y • jetAt s b p) :
    trunc s (expandAt a (rename g q)) = trunc s (C (f y) * expandAt a (rename g p)) := by
  have ht : trunc s (expandAt b q) = trunc s (C y * expandAt b p) := by
    rw [trunc_eq_iff hs]
    rw [← smul_eq_C_mul, map_smul]
    exact h
  rw [expandAt_rename f g ha, expandAt_rename f g ha]
  simpa only [map_mul, map_C, rename_C] using trunc_rename_map f g ht
end
variable {κ : Type*}
public def clearDen (s : ℕ) (t : κ) (p q : MvPolynomial κ ℤ) : MvPolynomial κ ℤ :=
  q * X t * ∑ i ∈ Finset.range s, (1 - p * X t) ^ i
lemma geom {R : Type*} [CommRing R] {p q t y : R}
    (hz : (1 - p * t) ^ s = 0) (hq : q = y * p) :
    q * t * (∑ i ∈ Finset.range s, (1 - p * t) ^ i) = y := by
  have h := mul_neg_geom_sum (1 - p * t) s
  rw [sub_sub_cancel, hz, sub_zero] at h
  rw [hq, mul_assoc y, mul_assoc y, h, mul_one]
lemma clearDen_jet {R : Type*} [CommRing R] {t : κ} {a : κ → R} {y : R}
    {p q : MvPolynomial κ ℤ} (ht : constantCoeff (expandAt a p) * a t = 1)
    (hq : trunc s (expandAt a q) = trunc s (C y * expandAt a p)) :
    trunc s (expandAt a (clearDen s t p q)) = trunc s (C y) := by
  have hh : constantCoeff (1 - expandAt a p * expandAt a (X t)) = 0 := by
    have : constantCoeff (expandAt a (X t)) = a t := by simp [expandAt_apply]
    rw [map_sub, map_one, map_mul, this, ht, sub_self]
  have hz := trunc_pow hh s
  rw [map_pow, map_sub, map_one, map_mul] at hz
  rw [map_mul] at hq
  simp only [clearDen, map_mul, map_sum, map_pow, map_sub, map_one]
  exact geom hz hq
variable {M : ℕ}
lemma clearDen_deg (s : ℕ) (t : κ) {p q : MvPolynomial κ ℤ}
    (hp : p.totalDegree ≤ M) (hq : q.totalDegree ≤ M) :
    (clearDen s t p q).totalDegree ≤ (M + 1) + s * (M + 1) := by
  have h {p : MvPolynomial κ ℤ} (hp : p.totalDegree ≤ M) :
      (p * X t).totalDegree ≤ M + 1 :=
    (totalDegree_mul ..).trans (add_le_add hp (by simp))
  refine (totalDegree_mul ..).trans (add_le_add (h hq)
    (totalDegree_finsetSum_le fun i hi => ?_))
  exact (totalDegree_pow ..).trans (Nat.mul_le_mul (Finset.mem_range.mp hi).le
    ((totalDegree_sub ..).trans (max_le (by simp) (h hp))))
variable {R J : ℝ}
lemma mul_X_bound (t : κ) (p : MvPolynomial κ ℤ) : ‖p * X t‖ ≤ ‖p‖ :=
  (norm_mul_le ..).trans (by simp)
lemma clearDen_norm (hs : 0 < s) (t : κ) {p q : MvPolynomial κ ℤ}
    (hR : 1 ≤ R) (hp : ‖p‖ ≤ exp (2 * R)) (hq : ‖q‖ ≤ exp (J + 2 * R)) :
    ‖clearDen s t p q‖ ≤ exp (J + 32 * s * R) := by
  have h : ‖1 - p * X t‖ ≤ exp (4 * R) := by
    refine (norm_sub_le ..).trans ((add_le_add norm_one.le ((mul_X_bound ..).trans hp)).trans ?_)
    calc 1 + exp (2 * R) ≤ exp (2 * R) + exp (2 * R) := by
            have := one_le_exp (show 0 ≤ 2 * R by linarith); linarith
      _ = 2 * exp (2 * R) := by ring
      _ ≤ exp (2 * R) * exp (2 * R) := by
            gcongr; have := add_one_le_exp (2 * R); linarith
      _ = exp (4 * R) := by rw [← exp_add]; ring_nf
  have hi (i : ℕ) (hi : i ∈ Finset.range s) : ‖(1 - p * X t) ^ i‖ ≤ exp (4 * R) ^ s := by
    refine (norm_pow_le ..).trans ((pow_le_pow_left₀ (norm_nonneg _) h _).trans ?_)
    exact pow_le_pow_right₀ (one_le_exp_iff.mpr (by positivity)) (Finset.mem_range.mp hi).le
  refine (norm_mul_le ..).trans ((mul_le_mul ((mul_X_bound ..).trans hq)
    (norm_sum_le_of_le _ hi) (norm_nonneg _) (exp_pos _).le).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  rw [← exp_nat_mul]
  calc exp (J + 2 * R) * ((s : ℝ) * exp ((s : ℝ) * (4 * R)))
      = ((s : ℝ) * exp (J + 2 * R + 4 * (s : ℝ) * R)) := by rw [mul_left_comm, ← exp_add]; ring_nf
    _ ≤ exp (s : ℝ) * exp (J + 2 * R + 4 * (s : ℝ) * R) := by
          gcongr; linarith [add_one_le_exp (s : ℝ)]
    _ = exp ((s : ℝ) + J + 2 * R + 4 * (s : ℝ) * R) := by rw [← exp_add]; ring_nf
    _ ≤ exp (J + 32 * (s : ℝ) * R) := by exact exp_le_exp.mpr (by nlinarith)
lemma hasse_of_trunc [DecidableEq κ] {K : Type*} [CommRing K] {a : κ → K} {y : K}
    {p : MvPolynomial κ ℤ} (hs : 0 < s) (h : trunc s (expandAt a p) = trunc s (C y))
    (α : κ →₀ ℕ) (hα : α.degree < s) :
    eval₂Hom (Int.castRingHom K) a (hasse α p) = if α = 0 then y else 0 := by
  rw [trunc_eq_iff hs] at h
  have hh : coeff α (expandAt a p) = coeff α (C y) := congrFun h ⟨α, by omega⟩
  rw [expandAt_apply, coeff_translate, hasse_map, eval_map, coeff_C_apply] at hh
  simpa only [eq_comm (a := 0) (b := α)] using! hh
lemma encoded_of_quotient {ℓ : ℕ} {L : Type} [Field L] [NumberField L]
    {b : Fin ℓ → 𝓞 L} {y : 𝓞 L} {P Q : MvPolynomial (Fin ℓ) ℤ}
    (hs : 0 < s) (hM : 1 ≤ M) (hR : M ≤ R)
    (hb : ∀ i (v : InfinitePlace L), v (b i : L) ≤ exp R)
    (hP : Modest b M (2 * R) P) (hQ : Modest b M (J + 2 * R) Q)
    (hne : constantCoeff (expandAt b P) ≠ 0)
    (hj : jetAt s b Q = y • jetAt s b P)
    {B : ℝ} (hB : (1024 : ℝ) * (s : ℝ) ^ 2 * M * R ≤ B) :
    Encoded s (ℓ + 1) y J B := by
  let d := constantCoeff (expandAt b P)
  let f := algebraMap (𝓞 L) L
  have hd : f d ≠ 0 := by
    intro h
    exact hne (Subtype.ext h)
  let a : Fin (ℓ + 1) → L := Fin.cons (f d)⁻¹ (f ∘ b)
  have ha i : a (Fin.succ i) = f (b i) := by simp [a]
  have ha0 : a 0 = (f d)⁻¹ := by simp [a]
  let P' := rename Fin.succ P
  let Q' := rename Fin.succ Q
  let D := (M + 1) + s * (M + 1)
  let H := 32 * s * R
  have hD : s ≤ D := Nat.le_add_left_of_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hs' : 1 + (D : ℝ) ≤ H := by
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    dsimp [D, H]; push_cast; nlinarith
  have hc : D * H ≤ B := by
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hD_le : (D : ℝ) ≤ 4 * (s : ℝ) * (M : ℝ) := by dsimp [D]; push_cast; nlinarith
    have hH_nn : 0 ≤ H := by dsimp [H]; nlinarith
    calc (D : ℝ) * H ≤ (4 * (s : ℝ) * (M : ℝ)) * H := by gcongr
      _ = 128 * (s : ℝ) ^ 2 * M * R := by dsimp [H]; ring
      _ ≤ B := by nlinarith
  have hR' : 1 ≤ R := (Nat.one_le_cast.mpr hM).trans hR
  have hH : 2 * R ≤ H := by
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    dsimp [H]; nlinarith
  refine ⟨D, hD, H, hs', hc, clearDen s 0 P' Q', ?_, ?_, a, ?_, ?_⟩
  · exact clearDen_deg s 0 ((totalDegree_rename_le ..).trans hP.deg)
      ((totalDegree_rename_le ..).trans hQ.deg)
  · refine (clearDen_norm hs 0 hR' ((norm_rename_le ..).trans hP.norm_le)
      ((norm_rename_le ..).trans hQ.norm_le)).trans ?_
    have h : H ≤ B := by
      have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (le_trans hs hD)
      have hH_nn : 0 ≤ H := by nlinarith
      nlinarith
    exact exp_le_exp.mpr (by gcongr)
  · have h1 (v : InfinitePlace L) : v (f 1) ≤ exp H := by
      rw [map_one, map_one, one_le_exp_iff]
      linarith only [hR', hH]
    intro i
    refine Fin.cases ?_ (fun t => ?_) i
    · refine ⟨1, d, hne, ?_, fun v =>
        ⟨h1 v, (hP.coeff_le 0 v).trans (exp_le_exp.mpr hH)⟩⟩
      change a 0 * f d = f 1
      rw [ha0, inv_mul_cancel₀ hd, map_one]
    · have h : R ≤ H := by linarith only [hR', hH]
      refine ⟨b t, 1, one_ne_zero, ?_, fun v =>
        ⟨(hb t v).trans (exp_le_exp.mpr h), h1 v⟩⟩
      change a _ * f 1 = f (b t)
      rw [ha, map_one, mul_one]
  · refine hasse_of_trunc hs (clearDen_jet ?_ (trunc_of_jetAt f Fin.succ ha hs hj))
    rw [expandAt_rename f Fin.succ ha, constantCoeff_rename, constantCoeff_map, ha0]
    exact mul_inv_cancel₀ hd
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

-- === MOD 203: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Existence ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
open NumberField Real OAI.NumberTheory.Transcendence.PolyAction
lemma mon_count (ℓ n : ℕ) :
    n ^ ℓ ≤ Fintype.card (Mon (Fin ℓ) (ℓ * n)) := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos ℓ)
  rw [Mon.card, Fintype.card_fin, ← Nat.descFactorial_eq_factorial_mul_choose]
  refine (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)).trans ?_
  rw [← mul_pow]
  exact le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_sub_le_descFactorial _ _)
variable {ℓ s : ℕ}
lemma of_params {L : Type} [Field L] [NumberField L] (y : 𝓞 L) (J : ℝ)
    (hJ : 0 ≤ J) (hy : ∀ v : InfinitePlace L, v (y : L) ≤ exp J)
    (hs : 0 < s) (m : ℕ) (U B : ℝ) :
    let d := Module.finrank ℚ L
    let j := Fintype.card (Mon (Fin ℓ) (s - 1))
    let M := s * (s * m) + s
    let R := (64 : ℝ) * j * (M * U)
    d ≤ Fintype.card (Mon (Fin ℓ) m) →
    1 ≤ U →
    d * (64 * rootDiscr L * (d * (m : ℝ))) ≤ exp U →
    (d : ℝ) * j ≤ exp U →
    1024 * (s : ℝ) ^ 2 * M * R ≤ B →
    Encoded s (ℓ + 1) y J B := by
  intro d j M R hd hU hg hc hB
  have hj : 1 ≤ j := Fintype.card_pos
  have hM : 1 ≤ M := by unfold M; omega
  obtain ⟨b, hb, σ, idx, hz⟩ := generators L hd
  have hb' i v := (hb i v).trans hg
  obtain ⟨P, Q, hP, hQ, hne, he⟩ :=
    quotient hs (σ := σ) hz hU hb' hc (M := M) le_rfl (R := R) le_rfl y hJ hy
  have h : M ≤ R ∧ U ≤ R := by
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hMU : (M : ℝ) ≤ M * U := le_mul_of_one_le_right (by linarith) hU
    have hUM : U ≤ (M : ℝ) * U := le_mul_of_one_le_left (by linarith) hM1
    have h1 : (M : ℝ) * U ≤ (j : ℝ) * ((M : ℝ) * U) := le_mul_of_one_le_left (by positivity) hj1
    dsimp [R]; constructor <;> linarith
  exact encoded_of_quotient hs hM h.1 (fun i v => (hb' i v).trans (by gcongr; exact h.2))
    hP hQ hne he hB
open OAI.NumberTheory.Transcendence.Exponential.RR.K.SpanCost
lemma encode (hs : 0 < s) (hℓ : 0 < ℓ) (u : ℝ) (hu : 3 / ℓ ≤ u)
    (k : ℝ) (hk : 100 ≤ k) (hℓk : ℓ ≤ k) (hsk : s ≤ k)
    (hjk : Fintype.card (Mon (Fin ℓ) (s - 1)) ≤ k)
    (L : Type) [Field L] [NumberField L] (y : 𝓞 L) (J : ℝ)
    (hJ : 0 ≤ J) (hy : ∀ v : InfinitePlace L, v (y : L) ≤ exp J) :
    Encoded s (ℓ + 1) y J (k ^ 100 * cost u L) := by
  let d := Module.finrank ℚ L
  let j := Fintype.card (Mon (Fin ℓ) (s - 1))
  have hd : 1 ≤ (d : ℝ) := by exact_mod_cast Module.finrank_pos
  have hj : 1 ≤ j := Fintype.card_pos
  change j ≤ k at hjk
  have he : log (rootDiscr L) = normalizedLogDiscriminant L := by
    simp [normalizedLogDiscriminant, log_rootDiscr]
  have hr := root_one_le L
  have hδ : 0 ≤ normalizedLogDiscriminant L := he ▸ Real.log_nonneg hr
  let X := (d : ℝ) ^ (ℓ : ℝ)⁻¹
  have hX : 1 ≤ X := one_le_rpow hd (by positivity)
  have heq : X ^ ℓ = (d : ℝ) := rpow_inv_natCast_pow (by positivity) hℓ.ne'
  have hcub : X ^ 3 ≤ (d : ℝ) ^ u := by
    unfold X
    rw [← rpow_mul_natCast (by positivity : (0 : ℝ) ≤ d)]
    refine rpow_le_rpow_of_exponent_le hd ?_
    simpa [div_eq_mul_inv, mul_comm] using hu
  let m := ℓ * ⌈X⌉₊
  have hm : 1 ≤ m ∧ m ≤ k ^ 2 * X := by
    have hceil_pos : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by intro h0; have := Nat.le_ceil X; rw [h0] at this; norm_num at this; linarith)
    have hceil_le : (⌈X⌉₊ : ℝ) ≤ 2 * X := by linarith [Nat.ceil_lt_add_one (show 0 ≤ X by linarith)]
    constructor
    · exact Nat.mul_pos hℓ hceil_pos
    · dsimp [m]; push_cast
      calc (ℓ : ℝ) * (⌈X⌉₊ : ℝ) ≤ k * (2 * X) := by gcongr
        _ = (2 * k) * X := by ring
        _ ≤ k ^ 2 * X := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  let U := k ^ 4 * X * (1 + normalizedLogDiscriminant L)
  apply of_params y J hJ hy hs m U
  · refine le_trans ?_ (mon_count ℓ _)
    exact_mod_cast show (d : ℝ) ≤ (⌈X⌉₊ : ℝ) ^ ℓ by
      rw [← heq]
      exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  · dsimp [U]; have h1 : (1 : ℝ) ≤ k ^ 4 := one_le_pow₀ (by linarith); have h2 : 1 ≤ k ^ 4 * X := le_trans h1 (le_mul_of_one_le_right (by linarith) hX); exact le_trans h2 (le_mul_of_one_le_right (by linarith) (by linarith))
  · change d * (64 * rootDiscr L * (d * (m : ℝ))) ≤ exp U
    have hroot : rootDiscr L = exp (normalizedLogDiscriminant L) := by rw [← he, exp_log (by linarith)]
    have hlogd : (d : ℝ) ≤ exp (ℓ * X) := by
      rw [← heq]
      calc X ^ ℓ ≤ (exp X) ^ ℓ := by gcongr; linarith [add_one_le_exp X]
        _ = exp ((ℓ : ℝ) * X) := by rw [← exp_nat_mul]
    have hm_le : (m : ℝ) ≤ exp (k ^ 2 * X) := by linarith [hm.2, add_one_le_exp (k ^ 2 * X)]
    have h64 : (64 : ℝ) ≤ exp 64 := by linarith [add_one_le_exp (64 : ℝ)]
    rw [hroot]
    calc (d : ℝ) * (64 * exp (normalizedLogDiscriminant L) * ((d : ℝ) * (m : ℝ)))
        = 64 * exp (normalizedLogDiscriminant L) * (d : ℝ) * (d : ℝ) * (m : ℝ) := by ring
      _ ≤ exp 64 * exp (normalizedLogDiscriminant L) * exp ((ℓ : ℝ) * X) * exp ((ℓ : ℝ) * X) * exp (k ^ 2 * X) := by gcongr
      _ = exp (64 + normalizedLogDiscriminant L + 2 * (ℓ : ℝ) * X + k ^ 2 * X) := by simp only [← exp_add]; ring_nf
      _ ≤ exp U := by
            dsimp [U]
            refine exp_le_exp.mpr ?_
            have hk1 : (1 : ℝ) ≤ k := by linarith
            have hk2 : 100 * k ^ 2 ≤ k ^ 4 := by
              calc 100 * k ^ 2 ≤ k * k ^ 2 := by gcongr
                _ = k ^ 3 := by ring
                _ ≤ k ^ 4 := by nlinarith [pow_nonneg (show 0 ≤ k by linarith) 3]
            have hk64 : (64 : ℝ) ≤ k ^ 2 := by nlinarith
            have h64 : (64 : ℝ) ≤ k ^ 2 * X := le_trans hk64 (le_mul_of_one_le_right (by positivity) hX)
            have h2ℓ : 2 * (ℓ : ℝ) * X ≤ 2 * k ^ 2 * X := by
              have : (ℓ : ℝ) ≤ k ^ 2 := by nlinarith
              gcongr
            have hsum : 64 + 2 * (ℓ : ℝ) * X + k ^ 2 * X ≤ 4 * k ^ 2 * X := by linarith
            have h4 : 4 * k ^ 2 * X ≤ k ^ 4 * X := mul_le_mul_of_nonneg_right (by linarith [pow_nonneg (show 0 ≤ k by linarith) 2]) (by linarith)
            have hk4X : 1 ≤ k ^ 4 * X := le_trans (one_le_pow₀ (by linarith)) (le_mul_of_one_le_right (by positivity) hX)
            nlinarith [mul_nonneg (show 0 ≤ k ^ 4 * X - 1 by linarith) hδ]
  · change (d : ℝ) * j ≤ exp U
    have hlogd : (d : ℝ) ≤ exp ((ℓ : ℝ) * X) := by
      rw [← heq]
      calc X ^ ℓ ≤ (exp X) ^ ℓ := by gcongr; linarith [add_one_le_exp X]
        _ = exp ((ℓ : ℝ) * X) := by rw [← exp_nat_mul]
    have hj_le : (j : ℝ) ≤ exp k := by linarith [hjk, add_one_le_exp k]
    calc (d : ℝ) * (j : ℝ) ≤ exp ((ℓ : ℝ) * X) * exp k := by gcongr
      _ = exp ((ℓ : ℝ) * X + k) := by rw [← exp_add]
      _ ≤ exp U := by
            dsimp [U]
            refine exp_le_exp.mpr ?_
            have hk2 : 2 * k ≤ k ^ 4 := by
              have h1 : 2 * k ≤ k ^ 2 := by nlinarith
              have h2 : k ^ 2 ≤ k ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
              linarith
            have h1 : (ℓ : ℝ) * X ≤ k * X := mul_le_mul_of_nonneg_right hℓk (by linarith)
            have h2 : k ≤ k * X := le_mul_of_one_le_right (by linarith) hX
            have h3 : 2 * k * X ≤ k ^ 4 * X := mul_le_mul_of_nonneg_right hk2 (by linarith)
            nlinarith [mul_nonneg (show 0 ≤ k ^ 4 * X by positivity) hδ]
  · let M := s * (s * m) + s
    change 1024 * (s : ℝ) ^ 2 * M * (64 * j * (M * U)) ≤
      k ^ 100 * ((d : ℝ) ^ u * (1 + normalizedLogDiscriminant L))
    have hM_le : (M : ℝ) ≤ 2 * k ^ 4 * X := by
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      dsimp [M]; push_cast
      have h1 : (s : ℝ) * ((s : ℝ) * (m : ℝ)) ≤ k * (k * (k ^ 2 * X)) := by gcongr; exact hm.2
      have h2 : (s : ℝ) ≤ k ^ 4 * X := by
        have hk4 : k ≤ k ^ 4 := by have := pow_le_pow_right₀ (show 1 ≤ k by linarith) (show 1 ≤ 4 by norm_num); simpa using this
        nlinarith
      linarith
    have hM_nn : (0 : ℝ) ≤ M := by positivity
    have hU_nn : (0 : ℝ) ≤ U := by dsimp [U]; positivity
    have hδ1 : (1 : ℝ) ≤ 1 + normalizedLogDiscriminant L := by linarith
    calc (1024 : ℝ) * (s : ℝ) ^ 2 * M * (64 * (j : ℝ) * (M * U))
        = 65536 * (s : ℝ) ^ 2 * (j : ℝ) * (M : ℝ) ^ 2 * U := by ring
      _ ≤ 65536 * k ^ 2 * k * (2 * k ^ 4 * X) ^ 2 * (k ^ 4 * X * (1 + normalizedLogDiscriminant L)) := by gcongr
      _ = 262144 * k ^ 15 * X ^ 3 * (1 + normalizedLogDiscriminant L) := by ring
      _ ≤ k ^ 100 * X ^ 3 * (1 + normalizedLogDiscriminant L) := by
            have hk3 : (262144 : ℝ) ≤ k ^ 3 := by
              have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hk 3; norm_num at this; linarith
            have hk18 : k ^ 18 ≤ k ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
            have hcoef : 262144 * k ^ 15 ≤ k ^ 100 := by
              calc 262144 * k ^ 15 ≤ k ^ 3 * k ^ 15 := by gcongr
                _ = k ^ 18 := by ring
                _ ≤ k ^ 100 := hk18
            gcongr
      _ ≤ k ^ 100 * ((d : ℝ) ^ u * (1 + normalizedLogDiscriminant L)) := by
            calc k ^ 100 * X ^ 3 * (1 + normalizedLogDiscriminant L)
                = k ^ 100 * (X ^ 3 * (1 + normalizedLogDiscriminant L)) := by ring
              _ ≤ k ^ 100 * ((d : ℝ) ^ u * (1 + normalizedLogDiscriminant L)) := by gcongr
theorem constantJetBound : ConstantJetBound := by
  intro s hs u hu
  obtain ⟨ℓ, h⟩ := exists_nat_gt (3 / u)
  have hℓ : 0 < (ℓ : ℝ) := lt_trans (by positivity) h
  have hℓu : 3 / ℓ ≤ u := by
    rw [div_le_iff₀ hℓ, mul_comm, ← div_le_iff₀ hu]
    exact h.le
  let j := Fintype.card (Mon (Fin ℓ) (s - 1))
  let k := max (max (100 : ℝ) ℓ) (max (s : ℝ) j)
  have hk : 100 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨ℓ + 1, Nat.succ_pos _, k ^ 100, one_le_pow₀ (by linarith only [hk]), ?_⟩
  exact encode (by omega) (by exact_mod_cast hℓ) u hℓu k hk
    (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

-- === MOD 204: OAI.NumberTheory.ABC.Decoder.Packet ===
section
namespace OAI.NumberTheory.ABC.Decoder
public structure Packet (G : Type) (p : ℕ) [Fact p.Prime] where
  V : Type
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  π : Matrix B V (ZMod p)
  F : G → Matrix V B (ZMod p)
  left_inv (g : G) : π * F g = 1
public instance {G : Type} {p : ℕ} [Fact p.Prime] (P : Packet G p) : Fintype P.V := P.finV
public instance {G : Type} {p : ℕ} [Fact p.Prime] (P : Packet G p) : Fintype P.B := P.finB
public instance {G : Type} {p : ℕ} [Fact p.Prime] (P : Packet G p) : Nonempty P.V := P.inhV
public instance {G : Type} {p : ℕ} [Fact p.Prime] (P : Packet G p) : Nonempty P.B := P.inhB
public instance {G : Type} {p : ℕ} [Fact p.Prime] (P : Packet G p) : DecidableEq P.V := P.decV
public instance {G : Type} {p : ℕ} [Fact p.Prime] (P : Packet G p) : DecidableEq P.B := P.decB
public abbrev PacketSys (G : Type) := ∀ (p : ℕ) [Fact p.Prime], Packet G p
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD 205: OAI.LinearAlgebra.Unitriangular.Basic ===
section
noncomputable section
namespace OAI.LinearAlgebra
public structure Unitriangular (n : ℕ) (R : Type*) [CommRing R] where
  toMatrix : Matrix (Fin n) (Fin n) R
  diag_one : ∀ i, toMatrix i i = 1
  below_diag_zero : ∀ {i j}, j < i → toMatrix i j = 0
namespace Unitriangular
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] {m n k : ℕ}
public instance : CoeFun (Unitriangular n R) (fun _ => Fin n → Fin n → R) := ⟨toMatrix⟩
theorem toMatrix_injective : Function.Injective (toMatrix : Unitriangular n R → _) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl
  rfl
theorem ext {x y : Unitriangular n R} (h : ∀ i j, x i j = y i j) : x = y :=
  toMatrix_injective (Matrix.ext h)
theorem ext_lt {x y : Unitriangular n R} (h : ∀ i j, i < j → x i j = y i j) : x = y := by
  refine ext fun i j => ?_
  rcases lt_trichotomy i j with h' | h' | h'
  · exact h i j h'
  · rw [h', diag_one, diag_one]
  · rw [x.below_diag_zero h', y.below_diag_zero h']
public abbrev UpperIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}
public def ofUpper (f : UpperIndex n → R) : Unitriangular n R where
  toMatrix := Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
  diag_one i := by simp
  below_diag_zero h := by simp [h.not_gt, h.ne']
theorem ofUpper_apply (f : UpperIndex n → R) {i j} (h : i < j) : ofUpper f i j = f ⟨(i, j), h⟩ :=
  dif_pos h
public def upperEquiv : Unitriangular n R ≃ (UpperIndex n → R) where
  toFun x ij := x ij.val.1 ij.val.2
  invFun := ofUpper
  left_inv _ := ext_lt (fun _ _ h => ofUpper_apply _ h)
  right_inv _ := funext (fun ij => ofUpper_apply _ ij.property)
@[simp]  theorem upperEquiv_apply (x : Unitriangular n R) (ij) :
    upperEquiv x ij = x ij.val.1 ij.val.2 := rfl
public instance : One (Unitriangular n R) where
  one := ⟨1, fun _ => Matrix.one_apply_eq _, fun h => Matrix.one_apply_ne h.ne'⟩
theorem one_apply (i j) : (1 : Unitriangular n R) i j = if i = j then 1 else 0 :=
  Matrix.one_apply
theorem one_apply_ne {i j} (h : i ≠ j) : (1 : Unitriangular n R) i j = 0 :=
  Matrix.one_apply_ne h
theorem toMatrix_one : (1 : Unitriangular n R).toMatrix = 1 := rfl
public instance : Mul (Unitriangular n R) where
  mul x y := {
    toMatrix := x.toMatrix * y.toMatrix
    diag_one i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [diag_one, diag_one, one_mul]
      · intro j _ h
        rcases h.lt_or_gt with h|h
        · rw [x.below_diag_zero h, zero_mul]
        · rw [y.below_diag_zero h, mul_zero]
    below_diag_zero {i j} h := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      rcases lt_or_ge k i with h'|h'
      · rw [x.below_diag_zero h', zero_mul]
      · rw [y.below_diag_zero (h.trans_le h'), mul_zero] }
theorem toMatrix_mul (x y : Unitriangular n R) : (x * y).toMatrix = x.toMatrix * y.toMatrix := rfl
theorem mul_apply (x y : Unitriangular n R) (i j) :
    (x * y) i j = ∑ k, x i k * y k j := rfl
public instance : Monoid (Unitriangular n R) where
  mul_assoc x y z := toMatrix_injective (mul_assoc x.toMatrix y.toMatrix z.toMatrix)
  one_mul x := toMatrix_injective (one_mul x.toMatrix)
  mul_one x := toMatrix_injective (mul_one x.toMatrix)
public instance : Subsingleton (Unitriangular 0 R) :=
  ⟨fun _ _ => ext fun i => i.elim0⟩
public instance : Subsingleton (Unitriangular 1 R) :=
  ⟨fun _ _ => ext_lt fun _ _ h => (h.ne (Subsingleton.elim ..)).elim⟩
public def actVec (x : Unitriangular n R) := x.toMatrix.mulVecLin
theorem actVec_apply (x : Unitriangular n R) (v) (i) :
    x.actVec v i = ∑ j, x i j * v j := rfl
@[simp]  theorem actVec_one (v) : (1 : Unitriangular n R).actVec v = v := by
  simp [actVec, toMatrix_one]
@[simp]  theorem actVec_mul (x y : Unitriangular n R) (v) :
    (x * y).actVec v = x.actVec (y.actVec v) := by
  simp only [actVec, toMatrix_mul, Matrix.mulVecLin_mul, LinearMap.comp_apply]
public def leadingBlock (h : m ≤ n) : Unitriangular n R →* Unitriangular m R where
  toFun x := {
    toMatrix := x.toMatrix.submatrix (Fin.castLE h) (Fin.castLE h)
    diag_one _ := x.diag_one _
    below_diag_zero h := x.below_diag_zero h }
  map_one' := ext_lt fun i j hij => by
    change (1 : Unitriangular n R) (i.castLE h) (j.castLE h) = _
    rw [one_apply_ne hij.ne, one_apply_ne ((Fin.castLE_injective h).ne hij.ne)]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    change (x * y) (i.castLE h) (j.castLE h) = _
    rw [mul_apply]
    refine (Fintype.sum_of_injective _ (Fin.castLE_injective h) _ _ ?_ (fun _ => rfl)).symm
    intro k hk
    rw [Fin.range_castLE] at hk
    have : j.castLE h < k := show j.val < k.val from j.isLt.trans_le (le_of_not_gt hk)
    rw [y.below_diag_zero this, mul_zero]
theorem leadingBlock_apply (h : m ≤ n) (x : Unitriangular n R) (i j) :
    leadingBlock h x i j = x (i.castLE h) (j.castLE h) := rfl
@[simp]  theorem leadingBlock_self (x : Unitriangular n R) : leadingBlock (Nat.le_refl n) x = x := rfl
@[simp]  theorem leadingBlock_leadingBlock (h : k ≤ m) (h' : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (leadingBlock h' x) = leadingBlock (h.trans h') x := rfl
theorem leadingBlock_succ_apply (x : Unitriangular (n + 1) R) (i j) :
    leadingBlock (Nat.le_succ n) x i j = x i.castSucc j.castSucc := rfl
section Column
public def lastCol (x : Unitriangular (n + 1) R) : Fin n → R :=
  fun i => x i.castSucc (Fin.last n)
theorem lastCol_apply (x : Unitriangular (n + 1) R) (i) :
    x.lastCol i = x i.castSucc (Fin.last n) := rfl
@[simp]  theorem lastCol_one : (1 : Unitriangular (n + 1) R).lastCol = 0 :=
  funext fun _ => one_apply_ne (Fin.castSucc_lt_last _).ne
theorem lastCol_mul (x y : Unitriangular (n + 1) R) :
    (x * y).lastCol = (leadingBlock (Nat.le_succ n) x).actVec y.lastCol + x.lastCol := by
  funext i
  rw [lastCol_apply, mul_apply, Fin.sum_univ_castSucc, diag_one, mul_one]
  rfl
theorem ext_lastCol {x y : Unitriangular (n + 1) R}
    (h : leadingBlock (Nat.le_succ n) x = leadingBlock (Nat.le_succ n) y) (hc : x.lastCol = y.lastCol) :
    x = y := by
  apply ext_lt
  intro i j hij
  induction i using Fin.lastCases with
  | last => exact ((Fin.le_last _).not_gt hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact congrFun hc i
    | cast j => exact congrArg (fun z : Unitriangular n R => z i j) h
public def snoc (x : Unitriangular n R) (v : Fin n → R) : Unitriangular (n + 1) R where
  toMatrix := Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i =>
      Fin.lastCases (v i) (x i) j) i
  diag_one i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [x.diag_one]
  below_diag_zero {i j} hij := by
    induction j using Fin.lastCases with
    | last => exact ((Fin.le_last _).not_gt hij).elim
    | cast j =>
      induction i using Fin.lastCases with
      | last => simp
      | cast i =>
        simp only [Matrix.of_apply, Fin.lastCases_castSucc]
        exact x.below_diag_zero (Fin.castSucc_lt_castSucc_iff.mp hij)
@[simp]  theorem snoc_cast (x : Unitriangular n R) (v) (i j : Fin n) :
    x.snoc v i.castSucc j.castSucc = x i j := by simp [snoc]
@[simp]  theorem snoc_last (x : Unitriangular n R) (v) (i : Fin n) :
    x.snoc v i.castSucc (Fin.last n) = v i := by simp [snoc]
@[simp]  theorem leadingBlock_snoc (x : Unitriangular n R) (v) :
    leadingBlock (Nat.le_succ n) (x.snoc v) = x :=
  ext fun _ _ => snoc_cast ..
@[simp]  theorem lastCol_snoc (x : Unitriangular n R) (v) : (x.snoc v).lastCol = v :=
  funext fun _ => snoc_last ..
@[simp]  theorem snoc_lastCol (x : Unitriangular (n + 1) R) :
    (leadingBlock (Nat.le_succ n) x).snoc x.lastCol = x :=
  ext_lastCol (leadingBlock_snoc ..) (lastCol_snoc ..)
theorem snoc_mul_snoc (x y : Unitriangular n R) (v w) :
    x.snoc v * y.snoc w = (x * y).snoc (x.actVec w + v) := by
  apply ext_lastCol <;> simp [lastCol_mul]
@[simp]  theorem snoc_zero : (1 : Unitriangular n R).snoc 0 = 1 := by
  apply ext_lastCol <;> simp
theorem leadingBlock_surjective (h : m ≤ n) :
    Function.Surjective (leadingBlock h : Unitriangular n R → Unitriangular m R) := by
  induction n, h using Nat.le_induction with
  | base => exact fun x => ⟨x, rfl⟩
  | succ n h ih =>
    intro x
    obtain ⟨x, rfl⟩ := ih x
    exact ⟨x.snoc 0, by rw [← leadingBlock_leadingBlock h (Nat.le_succ n), leadingBlock_snoc]⟩
end Column
theorem exists_inv (x : Unitriangular n R) : ∃ y, y * x = 1 := by
  induction n with
  | zero => exact ⟨1, Subsingleton.elim ..⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih (leadingBlock (Nat.le_succ n) x)
    exact ⟨y.snoc (-y.actVec x.lastCol), by apply ext_lastCol <;> simp [lastCol_mul, hy]⟩
public instance : Group (Unitriangular n R) where
  inv x := (exists_inv x).choose
  inv_mul_cancel x := (exists_inv x).choose_spec
theorem lastCol_inv (x : Unitriangular (n + 1) R) :
    x⁻¹.lastCol = -(leadingBlock (Nat.le_succ n) x)⁻¹.actVec x.lastCol := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← map_inv, ← lastCol_mul, inv_mul_cancel, lastCol_one]
theorem snoc_inv (x : Unitriangular n R) (v) :
    (x.snoc v)⁻¹ = x⁻¹.snoc (-x⁻¹.actVec v) := by
  apply ext_lastCol <;> simp [lastCol_inv]
public def lastColumnHom : Multiplicative (Fin n → R) →* Unitriangular (n + 1) R where
  toFun v := (1 : Unitriangular n R).snoc v.toAdd
  map_one' := snoc_zero
  map_mul' v w := by rw [snoc_mul_snoc, one_mul, actVec_one, add_comm w.toAdd]; rfl
theorem lastColumnHom_apply (v : Multiplicative (Fin n → R)) :
    lastColumnHom v = (1 : Unitriangular n R).snoc v.toAdd := rfl
theorem lastColumnHom_mul (v) (x : Unitriangular (n + 1) R) :
    lastColumnHom v * x = (leadingBlock (Nat.le_succ n) x).snoc (x.lastCol + v.toAdd) := by
  apply ext_lastCol <;> simp [lastColumnHom_apply, lastCol_mul]
theorem lastColumnHom_injective : Function.Injective (lastColumnHom (n := n) (R := R)) := by
  intro v w e
  have := congrArg lastCol e
  rw [lastColumnHom_apply, lastColumnHom_apply, lastCol_snoc, lastCol_snoc] at this
  exact Multiplicative.toAdd.injective this
theorem lastColumnHom_range (x : Unitriangular (n + 1) R) :
    (∃ v, lastColumnHom v = x) ↔ leadingBlock (Nat.le_succ n) x = 1 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact leadingBlock_snoc ..
  · intro h
    exact ⟨Multiplicative.ofAdd x.lastCol,
      (show (1 : Unitriangular n R).snoc x.lastCol = x by rw [← h, snoc_lastCol])⟩
theorem mul_lastColumnHom (x : Unitriangular (n + 1) R) (v) :
    x * lastColumnHom v = lastColumnHom
      (Multiplicative.ofAdd ((leadingBlock (Nat.le_succ n) x).actVec v.toAdd)) * x := by
  rw [lastColumnHom_mul]
  apply ext_lastCol
  · simp [lastColumnHom_apply]
  · rw [lastCol_mul, lastColumnHom_apply, lastCol_snoc, lastCol_snoc]
    exact add_comm _ _
section Map
public def map (f : R →+* S) : Unitriangular n R →* Unitriangular n S where
  toFun x := {
    toMatrix := x.toMatrix.map f
    diag_one i := by rw [Matrix.map_apply, diag_one, map_one]
    below_diag_zero h := by rw [Matrix.map_apply, x.below_diag_zero h, map_zero] }
  map_one' := ext_lt fun _ _ hij => by
    dsimp only
    rw [Matrix.map_apply, one_apply_ne hij.ne, one_apply_ne hij.ne, map_zero]
  map_mul' x y := ext fun i j => by
    rw [mul_apply]
    simp only [Matrix.map_apply, mul_apply, map_sum, map_mul]
@[simp]  theorem map_apply (f : R →+* S) (x : Unitriangular n R) (i j) :
    map f x i j = f (x i j) := rfl
@[simp]  theorem map_id (x : Unitriangular n R) : map (RingHom.id R) x = x := rfl
theorem map_comp (g : S →+* T) (f : R →+* S) (x : Unitriangular n R) :
    map (g.comp f) x = map g (map f x) := rfl
theorem map_injective {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map (n := n) f) :=
  fun _ _ e => ext fun i j => hf (congrArg (fun z : Unitriangular n S => z i j) e)
theorem map_surjective {f : R →+* S} (hf : Function.Surjective f) :
    Function.Surjective (map (n := n) f) := by
  intro y
  choose u hu using fun ij => hf (upperEquiv y ij)
  refine ⟨ofUpper u, ext_lt fun i j h => ?_⟩
  rw [map_apply, ofUpper_apply u h, hu, upperEquiv_apply]
@[simp]  theorem leadingBlock_map (f : R →+* S) (h : m ≤ n) (x : Unitriangular n R) :
    leadingBlock h (map f x) = map f (leadingBlock h x) := rfl
@[simp]  theorem lastCol_map (f : R →+* S) (x : Unitriangular (n + 1) R) :
    (map f x).lastCol = f ∘ x.lastCol := rfl
@[simp]  theorem map_snoc (f : R →+* S) (x : Unitriangular n R) (v) :
    map f (x.snoc v) = (map f x).snoc (f ∘ v) := by
  apply ext_lastCol <;> simp
theorem actVec_map (f : R →+* S) (x : Unitriangular n R) (v) :
    (map f x).actVec (f ∘ v) = f ∘ x.actVec v := by
  funext i
  simp [actVec_apply]
theorem upperEquiv_one : upperEquiv (1 : Unitriangular n R) = 0 :=
  _root_.funext fun i => one_apply_ne i.property.ne
theorem ofUpper_upperEquiv (g : Unitriangular n R) : ofUpper (upperEquiv g) = g :=
  upperEquiv.symm_apply_apply g
theorem ofUpper_zero : ofUpper (0 : UpperIndex n → R) = 1 := by
  rw [← upperEquiv_one, ofUpper_upperEquiv]
theorem map_ofUpper (φ : R →+* S) (x : UpperIndex n → R) :
    map φ (ofUpper x) = ofUpper (φ ∘ x) :=
  ext_lt fun _ _ hij => by simp [ofUpper_apply _ hij]
theorem upperEquiv_map (φ : R →+* S) (g : Unitriangular n R) :
    upperEquiv (map φ g) = φ ∘ upperEquiv g := rfl
theorem exists_map (f : R →+* S) {g : Unitriangular n S} (hg : ∀ i j, g i j ∈ Set.range f) :
    ∃ g₀ : Unitriangular n R, map f g₀ = g := by
  choose a ha using hg
  refine ⟨ofUpper (fun i => a i.val.1 i.val.2), ext_lt fun i j h => ?_⟩
  rw [map_apply, ofUpper_apply _ h]
  exact ha i j
variable {σ : Type*} [SetLike σ R] [SubringClass σ R]
theorem exists_subtype (s : σ) {g : Unitriangular n R} (hg : ∀ i j, g i j ∈ s) :
    ∃ g₀ : Unitriangular n s, map (SubringClass.subtype s) g₀ = g :=
  exists_map _ fun i j => ⟨⟨_, hg i j⟩, rfl⟩
end Map
section Scale
public def scale (a : R) : Unitriangular n R →* Unitriangular n R where
  toFun x := {
    toMatrix := Matrix.of fun i j => a ^ (j.val - i.val) * x i j
    diag_one i := by simp [x.diag_one]
    below_diag_zero h := by rw [Matrix.of_apply, x.below_diag_zero h, mul_zero] }
  map_one' := ext_lt fun i j h => by
    change _ * (1 : Unitriangular n R) i j = (1 : Unitriangular n R) i j
    rw [one_apply_ne h.ne, mul_zero]
  map_mul' x y := ext_lt fun i j hij => by
    rw [mul_apply]
    simp only [Matrix.of_apply, mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rcases lt_or_ge k i with h|h
    · simp only [x.below_diag_zero h, zero_mul, mul_zero]
    rcases lt_or_ge j k with h'|h'
    · simp only [y.below_diag_zero h', mul_zero]
    rw [show j.val - i.val = (k.val - i.val) + (j.val - k.val) by omega, pow_add,
      mul_mul_mul_comm]
theorem scale_apply (a : R) (x : Unitriangular n R) (i j) :
    scale a x i j = a ^ (j.val - i.val) * x i j := rfl
theorem scale_mul (a b : R) (x : Unitriangular n R) : scale (a * b) x = scale a (scale b x) :=
  ext fun i j => by rw [scale_apply, scale_apply, scale_apply, mul_pow, mul_assoc]
@[simp]  theorem scale_one (x : Unitriangular n R) : scale 1 x = x :=
  ext fun i j => by rw [scale_apply, one_pow, one_mul]
@[simp]  theorem scale_zero (x : Unitriangular n R) : scale 0 x = 1 :=
  ext_lt fun i j h => by
    rw [scale_apply, zero_pow (by omega : j.val - i.val ≠ 0), zero_mul, one_apply_ne h.ne]
theorem leadingBlock_scale (h : m ≤ n) (a : R) (x : Unitriangular n R) :
    leadingBlock h (scale a x) = scale a (leadingBlock h x) := rfl
theorem map_scale (f : R →+* S) (a : R) (x : Unitriangular n R) :
    map f (scale a x) = scale (f a) (map f x) :=
  ext fun i j => by simp only [map_apply, scale_apply, map_mul, map_pow]
end Scale
section Block
public def blockDiagonal (x : Unitriangular m R) (y : Unitriangular n R) : Unitriangular (m + n) R where
  toMatrix := Matrix.of fun i j =>
    Fin.addCases
      (fun i => Fin.addCases (x i) (fun _ => 0) j)
      (fun i => Fin.addCases (fun _ => 0) (y i) j) i
  diag_one i := by induction i using Fin.addCases <;> simp [x.diag_one, y.diag_one]
  below_diag_zero {i j} hij := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
    all_goals first
      | exact x.below_diag_zero hij
      | exact y.below_diag_zero (Nat.lt_of_add_lt_add_left hij)
      | (exfalso; simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hij; omega)
variable (x : Unitriangular m R) (y : Unitriangular n R)
@[simp]  theorem blockDiagonal_left_left (i j : Fin m) :
    blockDiagonal x y (i.castAdd n) (j.castAdd n) = x i j := by simp [blockDiagonal]
@[simp]  theorem blockDiagonal_left_right (i : Fin m) (j : Fin n) :
    blockDiagonal x y (i.castAdd n) (j.natAdd m) = 0 := by simp [blockDiagonal]
@[simp]  theorem blockDiagonal_right_left (i : Fin n) (j : Fin m) :
    blockDiagonal x y (i.natAdd m) (j.castAdd n) = 0 := by simp [blockDiagonal]
@[simp]  theorem blockDiagonal_right_right (i j : Fin n) :
    blockDiagonal x y (i.natAdd m) (j.natAdd m) = y i j := by simp [blockDiagonal]
theorem blockDiagonal_mul (x' : Unitriangular m R) (y' : Unitriangular n R) :
    blockDiagonal (x * x') (y * y') = blockDiagonal x y * blockDiagonal x' y' := by
  refine ext fun i j => ?_
  rw [mul_apply, Fin.sum_univ_add]
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [mul_apply]
@[simp]  theorem blockDiagonal_one : blockDiagonal (1 : Unitriangular m R) (1 : Unitriangular n R) = 1 := by
  apply mul_left_cancel (a := blockDiagonal (1 : Unitriangular m R) (1 : Unitriangular n R))
  rw [← blockDiagonal_mul, mul_one, mul_one, mul_one]
theorem map_blockDiagonal (f : R →+* S) : map f (blockDiagonal x y) = blockDiagonal (map f x) (map f y) := by
  refine ext fun i j => ?_
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
theorem blockDiagonal_inj {x x' : Unitriangular m R} {y y' : Unitriangular n R} :
    blockDiagonal x y = blockDiagonal x' y' ↔ x = x' ∧ y = y' := by
  refine ⟨fun h => ⟨ext fun i j => ?_, ext fun i j => ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · rw [← blockDiagonal_left_left x y i j, h, blockDiagonal_left_left]
  · rw [← blockDiagonal_right_right x y i j, h, blockDiagonal_right_right]
theorem leadingBlock_blockDiagonal : leadingBlock (Nat.le_add_right m n) (blockDiagonal x y) = x :=
  ext fun i j => blockDiagonal_left_left x y i j
theorem leadingBlock_blockDiagonal_add (h : k ≤ n) :
    leadingBlock (Nat.add_le_add_left h m) (blockDiagonal x y) = blockDiagonal x (leadingBlock h y) := by
  have hl (i : Fin m) :
      (i.castAdd k).castLE (Nat.add_le_add_left h m) = i.castAdd n := rfl
  have hr (i : Fin k) :
      (i.natAdd m).castLE (Nat.add_le_add_left h m) = (i.castLE h).natAdd m := rfl
  refine ext fun i j => ?_
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [leadingBlock_apply, hl, hr, blockDiagonal_left_left, blockDiagonal_left_right,
      blockDiagonal_right_left, blockDiagonal_right_right]
end Block
end Unitriangular
end OAI.LinearAlgebra
end
end

-- === MOD 206: OAI.NumberTheory.ABC.Decoder.GroupDefs ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.LinearAlgebra
variable {s : ℕ} {R : Type*} [CommRing R]
public abbrev G (s : ℕ) (R : Type*) [CommRing R] := Unitriangular (s+1) R
public structure Root (s : ℕ) where
  i : Fin (s+1)
  j : Fin (s+1)
  lt : i < j
  deriving DecidableEq
theorem Root.ext {s : ℕ} {r₁ r₂ : Root s} (hi : r₁.i = r₂.i) (hj : r₁.j = r₂.j) : r₁ = r₂ := by cases r₁; cases r₂; simp_all
theorem Root.ext_iff {s : ℕ} {r₁ r₂ : Root s} : r₁ = r₂ ↔ r₁.i = r₂.i ∧ r₁.j = r₂.j := ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => Root.ext h1 h2⟩
public instance : Fintype (Root s) := Fintype.ofInjective
  (fun r => (r.i, r.j)) (fun _ _ h => Root.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
public def Root.simple (i : Fin s) : Root s :=
  ⟨i.castSucc, i.succ, Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)⟩
public def Root.top (s : ℕ) [NeZero s] : Root s :=
  ⟨0, Fin.last _, Fin.mk_lt_mk.mpr (NeZero.pos _)⟩
public def Root.step (r : Root s) : ℕ := r.j.val - r.i.val
public def entry (g : G s R) (r : Root s) : R :=
  g r.i r.j
public def G.ofEntry (f : Root s → R) : G s R :=
  Unitriangular.ofUpper fun ij => f ⟨ij.val.1, ij.val.2, ij.property⟩
public def Root.elem (r : Root s) (x : R) : G s R where
  toMatrix := Matrix.transvection r.i r.j x
  diag_one i := by
    have h : ¬ (r.i = i ∧ r.j = i) := fun h => r.lt.ne (h.1.trans h.2.symm)
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.single_apply, if_neg h, add_zero]
  below_diag_zero {i j} l := by
    have h : ¬ (r.i = i ∧ r.j = j) := by
      rintro ⟨rfl, rfl⟩
      exact r.lt.not_gt l
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne l.ne',
      Matrix.single_apply, if_neg h, add_zero]
public def simple (i : Fin s) (x : R) : G s R := (Root.simple i).elem x
public def central (s : ℕ) [NeZero s] (x : R) : G s R := (Root.top s).elem x
end OAI.NumberTheory.ABC.Decoder
end
end

-- === MOD 207: OAI.NumberTheory.ABC.Transport.Core ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
variable {ι κ τ G V B K : Type}
public def discrepancy [Ring K] (x y : ι → Matrix V B K) (R : Matrix ι ι K) :
    Matrix (ι × V) (ι × B) K :=
  Matrix.of fun (i, v) (j, b) => R i j * (x j v b - y i v b)
public def red (p : ℕ) (R : Matrix ι κ ℤ) : Matrix ι κ (ZMod p) :=
  R.map (Int.castRingHom (ZMod p))
public def RowCost [Fintype κ] (R : Matrix ι κ ℤ) (h : ℝ) : Prop :=
  ∀ i, ∑ j, |(R i j : ℝ)| ≤ Real.exp h
public def Match [Fintype ι] (x y : ι → G) (ℓ : ℝ) : Prop :=
  ∃ e : Equiv.Perm ι, (Nat.card {i // x i ≠ y (e i)} : ℝ) ≤ ℓ * Fintype.card ι
public def EvenFibers (f : κ → ι) : Prop :=
  ∀ a b, Nat.card {j // f j = a} = Nat.card {j // f j = b}
end OAI.NumberTheory.ABC.Transport
end
end

-- === MOD 208: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Basic ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt Filter NumberField OAI.LinearAlgebra OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport (EvenFibers discrepancy)
variable {d s : ℕ} {ι κ : Type}
public abbrev Family (d s : ℕ) := ∀ (p : ℕ) [Fact p.Prime], Packet (G d (W p s (ZMod p))) p
public def Leaks [Fintype ι] {p : ℕ} [Fact p.Prime] {V : Type} (P : Packet V p)
    (x y : ι → V) (M : Matrix ι ι (ZMod p)) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) M)
variable (K : Type) [Field K] [NumberField K]
public def RowCost [Fintype κ] (M : Matrix ι κ (𝓞 K)) (h : ℝ) : Prop :=
  ∀ (v : InfinitePlace K) (i : ι), ∑ j, v (M i j) ≤ Real.exp h
variable [NeZero s] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable [Fintype ι] [Fintype κ]
public abbrev residue {p : ℕ} [Fact p.Prime] (φ : R →+* W p s (ZMod p)) :=
  (W.base.comp φ).comp (algebraMap (𝓞 K) R)
public structure Good (P : Family d s) (x y : ι → G d R)
    (M : Matrix ι ι (𝓞 K)) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : M.det ≠ 0
  row : RowCost K M h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : R →+* W p s (ZMod p))
    (g : G d (W p s (ZMod p))),
    Leaks (P p) (fun i => g * Unitriangular.map φ (x i)) (fun i => g * Unitriangular.map φ (y i))
      (M.map (residue K φ)) ℓ
public def Trip (P : Family d s) (x y : ι → G d R) (h ℓ : ℝ) : Prop :=
  ∃ M, Good K P x y M h ℓ
public structure Ride (P : Family d s) (x y : ι → G d R) (h ℓ : ℝ) : Prop where
  forward : Trip K P x y h ℓ
  backward : Trip K P y x h ℓ
public structure Shuttle (P : Family d s) (x : ι → G d R) (y : κ → G d R) (h ℓ : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride K P (x ∘ f) (y ∘ g) h ℓ
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end
end

-- === MOD 209: OAI.NumberTheory.ABC.Decoder.PacketStrong ===
section
namespace OAI.NumberTheory.ABC.Decoder
open Polynomial
public structure Packet.Strong {s p : ℕ} [Fact p.Prime] (P : Packet (G s ℤ) p)
    (a : ℝ) (q : ℕ) : Prop where
  dim : (Fintype.card P.V : ℝ) ≤ (8 * (s : ℝ)^2 / a)^(s^3 : ℕ) * Fintype.card P.B
  pop : Fintype.card P.V ≤ (4 * s^2 * q * p^s + 1)^(s^3)
  line : ∀ (σ : ℝ), 0 < σ → σ ≤ a / (2 * (s : ℝ)^3) → (s : ℝ)^3 ≤ σ * q →
    ∃ B : G s ℤ → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g, LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1 + 4 * (s : ℝ)^3 * σ / a) * Fintype.card P.B) ∧
      ∀ (g : G s ℤ) (i : Fin s) (t : ℤ) (b : P.B),
        ∃ w : P.V → Polynomial (ZMod p),
          (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
          (∀ v, (w v).eval (t : ZMod p) = P.F (g * simple i t) v b) ∧
          ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
            (fun v => (taylor (x : ZMod p) (w v)).coeff h) ∈ B (g * simple i x)
public def PacketSys.Strong {s : ℕ} (P : PacketSys (G s ℤ))
    (a : ℝ) (q : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], (P p).Strong a q
end OAI.NumberTheory.ABC.Decoder
end

-- === MOD 210: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder
public structure Shape (d s : ℕ) where
  wt : Fin (d+1) → Fin (s+1)
  mono : Monotone wt
  onto : Function.Surjective wt
variable {d s : ℕ}
public def Shape.jump (S : Shape d s) (r : Root d) : ℕ :=
  (S.wt r.j).val - (S.wt r.i).val
public structure Horizontal {R : Type} [CommRing R] (S : Shape d s)
    (g : G d (Polynomial R)) (D : ℕ) : Prop where
  pos : 0 < D
  deg (r : Root d) : (entry g r).natDegree ≤ D
  dvd {A : Type} [CommRing A] (f : R →+* A) (x z : A) (r : Root d) :
    z ^ S.jump r ∣
      entry ((Unitriangular.map (eval₂RingHom f x) g)⁻¹ * Unitriangular.map (eval₂RingHom f (x+z)) g) r
public abbrev Reduct (d s p : ℕ) [Fact p.Prime] :=
  G d (W p s (ZMod p))
public abbrev Families (d s : ℕ) :=
  ∀ (p : ℕ) [Fact p.Prime], Packet (Reduct d s p) p
public def Families.onInt (P : Families d s) : PacketSys (G d ℤ) :=
  fun p _ => { P p with
    F := fun g => (P p).F (Unitriangular.map (Int.castRingHom _) g)
    left_inv := fun _ => (P p).left_inv _ }
variable [NeZero s]
public structure Supports {p : ℕ} [Fact p.Prime] (S : Shape d s)
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop where
  dim : (Fintype.card P.V : ℝ) ≤ (8 * (d : ℝ)^2 / a)^(d^3 : ℕ) * Fintype.card P.B
  pop : Fintype.card P.V ≤ (4 * d^2 * q * p^d + 1)^(d^3)
  curve : ∀ (σ : ℝ), 0 < σ → σ ≤ a / (2 * (d : ℝ)^3) → (d : ℝ)^3 ≤ σ * q →
    ∃ B : Reduct d s p → Submodule (ZMod p) (P.V → ZMod p),
      (∀ g, LinearMap.range (P.F g).mulVecLin ≤ B g) ∧
      (∀ g, (Module.finrank (ZMod p) (B g) : ℝ) ≤
        (1 + 4 * (d : ℝ)^3 * σ / a) * Fintype.card P.B) ∧
      ∀ g D, Horizontal S g D → ∀ (t : W p s (ZMod p)) (b : P.B),
        ∃ w : P.V → Polynomial (ZMod p),
          (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
          (∀ v, (w v).eval (W.base t) = P.F (Unitriangular.map (evalRingHom t) g) v b) ∧
          ∀ x (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
            (fun v => (taylor (W.base x) (w v)).coeff h) ∈ B (Unitriangular.map (evalRingHom x) g)
public def Families.Strong (S : Shape d s) (P : Families d s) (a : ℝ) (q : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Supports S (P p) a q
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end
end

-- === MOD 211: OAI.NumberTheory.ABC.Transport.BoxSpec ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
open Decoder Real
public def boxWidth (L : ℝ) {s : ℕ} (r : Root s) : ℕ :=
  ⌈exp (r.step * L)⌉₊
public structure Box (s : ℕ) (L : ℝ) where
  coord : (r : Root s) → Fin (boxWidth L r)
namespace Box
variable {s : ℕ} {L : ℝ}
public def equivCoord : Box s L ≃ ((r : Root s) → Fin (boxWidth L r)) :=
  ⟨coord, Box.mk, fun _ => rfl, fun _ => rfl⟩
public instance : Fintype (Box s L) :=
  Fintype.ofEquiv _ equivCoord.symm
public instance : Nonempty (Box s L) :=
  ⟨⟨fun _ => ⟨0, Nat.ceil_pos.mpr (exp_pos _)⟩⟩⟩
public def val (g : Box s L) : G s ℤ :=
  G.ofEntry fun r => (g.coord r).val
end Box
public def wordLength (s : ℕ) : ℕ := (s + 1) ^ 2 * 8 ^ s
public structure BoxTheorems : Prop where
  wordLength_le {s : ℕ} (hs : 1000 ≤ s) :
    (wordLength s : ℝ) ≤ exp ((s : ℝ) ^ 2)
  log_card {s : ℕ} {L : ℝ} (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) :
    Real.log (Fintype.card (Box s L)) ≤ 4 * (s : ℝ) ^ 3 * L
  match_central {s : ℕ} [NeZero s] {L : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) (y : ℤ) (hy : |(y : ℝ)| ≤ exp (L / 2)) :
    Match (fun g : Box s L => g.val) (fun g => central s y * g.val)
      (exp (-L / (16 * s)))
  match_mul {s : ℕ} {L L' : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L)
      (hL' : L' = (1 + 1 / (8 * (s : ℝ))) * L) (g : Box s L) :
    Match (fun u : Box s L' => g.val * u.val) (fun u => u.val)
      (exp (-L / (16 * s)))
  exists_word {s : ℕ} {L L' : ℝ}
      (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L)
      (hL' : L' = (1 + 1 / (8 * (s : ℝ))) * L) (u : Box s L') :
    ∃ F : ℕ → G s ℤ, F 0 = 1 ∧ F (wordLength s) = u.val ∧
      (∀ k, ∃ (i : Fin s) (t : ℤ), |(t : ℝ)| ≤ exp (2 * L) ∧
        F (k + 1) = F k * simple i t) ∧
      ∀ k (i : Fin s) (j : ℤ), |(j : ℝ)| ≤ exp (L / 4) →
        Match (fun g : Box s L => g.val * F k)
          (fun g => g.val * F k * simple i j)
          (exp (-L / (16 * s)))
end OAI.NumberTheory.ABC.Transport
end
end

-- === MOD 212: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CentralShift ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra Filter Real NumberField HorizontalPacket
open OAI.NumberTheory.ABC.Transport (Box)
public def box (R : Type) [CommRing R] (d : ℕ) (L : ℝ) : Box d L → G d R :=
  fun x ↦ Unitriangular.map (Int.castRingHom R) x.val
public def ShiftBound : Prop :=
  ∀ (s r : ℕ) [NeZero s], 10^6 ≤ s → 0 < r →
    ∃ d ≥ s, ∃ S : Shape d s, ∀ [NeZero d],
      ∀ {a R L : ℝ}, 0 < a → a ≤ 1 / 4 → (d : ℝ) ≤ R → 1 / a ≤ R → R^8 ≤ L →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ {K : Type} [Field K] [NumberField K]
          {y : 𝓞 K} {J budget : ℝ},
        0 ≤ J → 1 ≤ budget → Encoding.Encoded s r y J budget →
        ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
          ∃ D : ℕ, D ≤ q^e ∧
            AlgebraicTransport.Shuttle K P (box (𝓞 K) d L) (fun x ↦ box _ d L x * central d y)
              ((q : ℝ) * C * (J + budget)) (8 * exp (-L / (64 * (d : ℝ)))) D
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- === MOD 213: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
open Polynomial Filter NumberField OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder HorizontalPacket
public def nodes (σ : ℝ) (D : ℕ) : ℕ := ⌈2 * D / σ ^ 2⌉₊
public def copies (σ : ℝ) (q : ℕ) : ℕ := ⌊σ * q⌋₊
public def InterpolationBound : Prop :=
  ∀ {d s : ℕ} [NeZero s] (S : Shape d s) {a σ : ℝ}, 2 ≤ d → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (d : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong S a q →
      ∀ (K : Type) [Field K] [NumberField K]
        {R : Type} [CommRing R] [Algebra (𝓞 K) R]
        {D : ℕ} {g : G d (Polynomial R)},
        Horizontal S g D →
        ∀ (t : R) (H : ℝ), 0 ≤ H →
          (∃ x y : 𝓞 K, y ≠ 0 ∧
            algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x ∧
            ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) →
          let m := nodes σ D
          let ν := copies σ q
          Ride K P (fun j : Fin m × Fin ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
            (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g)
            (10 * m * ν * (Real.log (2 + m) + H))
            (10 * (d : ℝ)^3 * σ / a)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end
end

-- === MOD 214: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.JetIndex ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
public abbrev Multi (r : ℕ) := Fin r →₀ ℕ
public structure JetIndex (s r d : ℕ) where
  power : Fin d → Multi r
  lt (j) : (power j).degree < s
  anti : Antitone (fun j ↦ (power j).degree)
  inj : Function.Injective power
  cover (u : Multi r) : u.degree < s → ∃ j, power j = u
theorem jetIndex_exists (s r : ℕ) : ∃ d, Nonempty (JetIndex s r d) := by
  let T : Set (Multi r) := {u | u.degree < s}
  let : Fintype T := (Finsupp.finite_of_degree_lt s).fintype
  let e := (Fintype.equivFin T).symm
  let f i := OrderDual.toDual (e i).val.degree
  let p := (Tuple.sort f).trans e
  refine ⟨_, ⟨⟨fun i ↦ (p i).val, fun i ↦ (p i).property, ?_, ?_, ?_⟩⟩⟩
  · exact Tuple.monotone_sort f
  · exact Subtype.val_injective.comp p.injective
  · intro u hu
    exact ⟨p.symm ⟨u, hu⟩, congrArg Subtype.val (p.apply_symm_apply _)⟩
namespace JetIndex
variable {s r d : ℕ} (J : JetIndex s r d)
public def wt : Fin (d + 1) → Fin (s + 1) :=
  Fin.cases 0 (fun j ↦ ⟨s - (J.power j).degree, by omega⟩)
@[simp]  theorem wt_zero : J.wt 0 = 0 := rfl
@[simp]  theorem val_wt_succ (j : Fin d) :
    (J.wt j.succ).val = s - (J.power j).degree := by simp [wt]
theorem monotone_wt : Monotone J.wt := by
  refine Fin.cases (fun i _ ↦ by simp) (fun i ↦ ?_)
  refine Fin.cases ?_ (fun j hij ↦ ?_)
  · simp
  rw [Fin.le_def, J.val_wt_succ, J.val_wt_succ]
  exact Nat.sub_le_sub_left (J.anti (Fin.succ_le_succ_iff.mp hij)) s
theorem wt_onto [NeZero r] : Function.Surjective J.wt := by
  refine Fin.cases ⟨0, rfl⟩ fun i ↦ ?_
  let u : Multi r := Finsupp.single 0 (s - i.val - 1)
  have deg : u.degree = s - i.val - 1 := Finsupp.degree_single ..
  obtain ⟨j, hj⟩ := J.cover u (by omega)
  refine ⟨j.succ, Fin.ext ?_⟩
  rw [J.val_wt_succ, hj, deg, Fin.val_succ]
  omega
include J in
theorem le [NeZero r] : s ≤ d := by
  simpa using Fintype.card_le_of_surjective _ J.wt_onto
theorem power_eq_zero_iff (j : Fin d) :
    J.power j = 0 ↔ j.succ = Fin.last d := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    have hs := J.lt j
    obtain ⟨k, hk⟩ := J.cover 0 (by simp; omega)
    have hl : J.power (Fin.last d) = 0 := by
      simpa [hk, Finsupp.degree_eq_zero_iff] using J.anti (Fin.le_last k)
    rw [← hl, J.inj.eq_iff, ← Fin.succ_inj]
    rfl
theorem not_power_le {i j : Fin d} (h : i < j) : ¬ J.power i ≤ J.power j := by
  intro hij
  obtain ⟨u, hu⟩ := exists_add_of_le hij
  have deg : u.degree = 0 := by
    simpa [hu] using J.anti h.le
  rw [Finsupp.degree_eq_zero_iff] at deg
  rw [deg, add_zero] at hu
  exact h.ne' (J.inj hu)
end JetIndex
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end

-- === MOD 215: OAI.NumberTheory.ABC.Decoder.Root ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
namespace Root
variable {s : ℕ}
@[simp]  theorem simple_i (i : Fin s) : (simple i).i = i.castSucc := rfl
@[simp]  theorem simple_j (i : Fin s) : (simple i).j = i.succ := rfl
@[simp]  theorem step_simple (i : Fin s) : (simple i).step = 1 := by
  simp [step]
@[simp]  theorem top_i [NeZero s] : (top s).i = 0 := rfl
@[simp]  theorem top_j [NeZero s] : (top s).j = Fin.last s := rfl
@[simp]  theorem step_top [NeZero s] : (top s).step = s := by
  simp [step]
theorem step_pos (r : Root s) : 0 < r.step := Nat.sub_pos_of_lt r.lt
theorem step_le (r : Root s) : r.step ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ r.j.isLt)
theorem card_le (s : ℕ) : Fintype.card (Root s) ≤ s^2 := by
  let f (r : Root s) : Fin s × Fin s :=
    (⟨r.i, by have := r.lt; omega⟩, ⟨r.j.val - 1, by have := r.lt; omega⟩)
  have hf : Function.Injective f := by
    intro r t h
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at h
    exact Root.ext (Fin.ext h.1) (Fin.ext (by have := r.lt; have := t.lt; omega))
  simpa [pow_two] using Fintype.card_le_of_injective _ hf
public abbrev Mid (r : Root s) := {k // r.i < k ∧ k < r.j}
public def left (r : Root s) (k : r.Mid) : Root s := ⟨r.i, k, k.property.1⟩
public def right (r : Root s) (k : r.Mid) : Root s := ⟨k, r.j, k.property.2⟩
theorem card_mid_le (r : Root s) : Fintype.card r.Mid ≤ s + 1 := by
  simpa using Fintype.card_le_of_injective (fun k : r.Mid => k.val) Subtype.val_injective
@[simp]  theorem left_i (r : Root s) (k : r.Mid) : (r.left k).i = r.i := rfl
@[simp]  theorem left_j (r : Root s) (k : r.Mid) : (r.left k).j = k.val := rfl
@[simp]  theorem right_i (r : Root s) (k : r.Mid) : (r.right k).i = k.val := rfl
@[simp]  theorem right_j (r : Root s) (k : r.Mid) : (r.right k).j = r.j := rfl
theorem step_add (r : Root s) (k : r.Mid) :
    (r.left k).step + (r.right k).step = r.step := by
  simp only [step, left_i, left_j, right_i, right_j]
  have := k.property
  omega
theorem step_left_lt (r : Root s) (k : r.Mid) : (r.left k).step < r.step := by
  have := r.step_add k
  have := (r.right k).step_pos
  omega
theorem step_right_lt (r : Root s) (k : r.Mid) : (r.right k).step < r.step := by
  have := r.step_add k
  have := (r.left k).step_pos
  omega
end Root
end OAI.NumberTheory.ABC.Decoder
end
end

-- === MOD 216: OAI.NumberTheory.ABC.Decoder.Group ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.LinearAlgebra
variable {s : ℕ} {R S : Type*} [CommRing R] [CommRing S]
theorem entry_ext {g h : G s R} (hgh : ∀ r, entry g r = entry h r) : g = h :=
  Unitriangular.ext_lt fun i j hij => hgh ⟨i,j,hij⟩
@[simp]  theorem entry_ofEntry (f : Root s → R) (r : Root s) :
    entry (G.ofEntry f) r = f r :=
  Unitriangular.ofUpper_apply _ r.lt
@[simp]  theorem ofEntry_entry (g : G s R) : G.ofEntry (entry g) = g :=
  entry_ext fun _ => entry_ofEntry ..
@[simp]  theorem entry_map (f : R →+* S) (g : G s R) (r : Root s) :
    entry (Unitriangular.map f g) r = f (entry g r) := rfl
@[simp]  theorem entry_one (r : Root s) : entry (1 : G s R) r = 0 :=
  Unitriangular.one_apply_ne r.lt.ne
theorem entry_mul (g h : G s R) (r : Root s) :
    entry (g * h) r = entry g r + entry h r +
      ∑ k, entry g (r.left k) * entry h (r.right k) := by
  let f (k : Fin (s+1)) := g r.i k * h k r.j
  change ∑ k, f k = g r.i r.j + h r.i r.j + ∑ k : r.Mid, f k.val
  have heq (k) : f k =
      (if r.j = k then g r.i r.j else 0) + (if r.i = k then h r.i r.j else 0) +
      (if r.i < k ∧ k < r.j then f k else 0) := by
    by_cases hkj : r.j = k
    · subst k
      simp [f, r.lt.ne, r.lt.ne', h.diag_one]
    by_cases hik : r.i = k
    · subst k
      simp [f, r.lt.ne', g.diag_one]
    rw [if_neg hkj, if_neg hik, add_zero, zero_add]
    split
    · rfl
    · rcases lt_or_gt_of_ne hik with hi|hi
      · have hj : r.j < k := by omega
        simp only [f, h.below_diag_zero hj, mul_zero]
      · simp only [f, g.below_diag_zero hi, zero_mul]
  rw [Fintype.sum_congr _ _ heq, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _
namespace Root
theorem mat_elem (r : Root s) (x : R) :
    (r.elem x).toMatrix = Matrix.transvection r.i r.j x := rfl
theorem entry_elem (r : Root s) (x : R) (t : Root s) :
    entry (r.elem x) t = if r = t then x else 0 := by
  rw [entry, mat_elem, Matrix.transvection, Matrix.add_apply,
    Matrix.one_apply_ne t.lt.ne, zero_add, Matrix.single_apply]
  simp only [Root.ext_iff]
@[simp]  theorem elem_zero (r : Root s) : r.elem (0:R) = 1 := by
  apply Unitriangular.toMatrix_injective
  rw [mat_elem, Unitriangular.toMatrix_one, Matrix.transvection_zero]
theorem elem_add (r : Root s) (x y : R) : r.elem (x+y) = r.elem x * r.elem y :=
  Unitriangular.toMatrix_injective (Matrix.transvection_mul_transvection_same _ _ r.lt.ne x y).symm
@[simp]  theorem elem_neg (r : Root s) (x : R) : r.elem (-x) = (r.elem x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← elem_add, neg_add_cancel, elem_zero]
@[simp]  theorem map_elem (f : R →+* S) (r : Root s) (x : R) :
    Unitriangular.map f (r.elem x) = r.elem (f x) :=
  entry_ext fun t => by simp [entry_elem, apply_ite f]
end Root
theorem entry_simple (i : Fin s) (x : R) (r : Root s) :
    entry (simple i x) r = if Root.simple i = r then x else 0 :=
  Root.entry_elem ..
@[simp]  theorem simple_zero (i : Fin s) : simple i (0:R) = 1 := Root.elem_zero ..
theorem simple_add (i : Fin s) (x y : R) :
    simple i (x+y) = simple i x * simple i y :=
  Root.elem_add ..
@[simp]  theorem simple_neg (i : Fin s) (x : R) : simple i (-x) = (simple i x)⁻¹ :=
  Root.elem_neg ..
@[simp]  theorem map_simple (f : R →+* S) (i : Fin s) (x : R) :
    Unitriangular.map f (simple i x) = simple i (f x) :=
  Root.map_elem ..
variable (s) [NeZero s]
theorem entry_central (x : R) (r : Root s) :
    entry (central s x) r = if Root.top s = r then x else 0 :=
  Root.entry_elem ..
@[simp]  theorem central_zero : central s (0:R) = 1 := Root.elem_zero ..
theorem central_add (x y : R) : central s (x+y) = central s x * central s y :=
  Root.elem_add ..
@[simp]  theorem central_neg (x : R) : central s (-x) = (central s x)⁻¹ := Root.elem_neg ..
@[simp]  theorem map_central (f : R →+* S) (x : R) :
    Unitriangular.map f (central s x) = central s (f x) :=
  Root.map_elem ..
theorem entry_central_mul (x : R) (g : G s R) (r : Root s) :
    entry (central s x * g) r = (if Root.top s = r then x else 0) + entry g r := by
  rw [entry_mul, entry_central, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : Root.top s ≠ r.left k := by
    have hlt : (r.left k).step < (Root.top s).step := by
      rw [Root.step_top]
      exact (r.step_left_lt k).trans_le r.step_le
    exact ne_of_apply_ne _ hlt.ne'
  rw [entry_central, if_neg h, zero_mul]
theorem entry_mul_central (g : G s R) (x : R) (r : Root s) :
    entry (g * central s x) r = entry g r + if Root.top s = r then x else 0 := by
  rw [entry_mul, entry_central, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h : Root.top s ≠ r.right k := by
    have hlt : (r.right k).step < (Root.top s).step := by
      rw [Root.step_top]
      exact (r.step_right_lt k).trans_le r.step_le
    exact ne_of_apply_ne _ hlt.ne'
  rw [entry_central, if_neg h, mul_zero]
theorem central_comm (x : R) (g : G s R) :
    central s x * g = g * central s x :=
  entry_ext fun r => by rw [entry_central_mul, entry_mul_central, add_comm]
end OAI.NumberTheory.ABC.Decoder
end
end

-- === MOD 217: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.TaylorMatrix ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra MvPolynomial
namespace JetIndex
variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R A : Type*} [CommRing R] [CommRing A]
public def row : Fin (d + 1) → MvPolynomial (Fin r) ℤ :=
  Fin.cases F fun i ↦ monomial (J.power i) 1
@[simp]  theorem row_zero : J.row F 0 = F := rfl
@[simp]  theorem row_succ (i : Fin d) :
    J.row F i.succ = monomial (J.power i) 1 := by simp [row]
public def motion (t : Fin r → R) : G d R where
  toMatrix := Matrix.of fun i ↦ Fin.cases (if i = 0 then 1 else 0) fun j ↦
    eval₂Hom (Int.castRingHom R) t (hasse (J.power j) (J.row F i))
  diag_one := by
    refine Fin.cases (by simp) fun i ↦ ?_
    simp [hasse_monomial]
  below_diag_zero := by
    intro i j
    cases i using Fin.cases
    · simp
    cases j using Fin.cases
    · simp
    intro h
    simp [hasse_monomial_eq_zero (J.not_power_le (Fin.succ_lt_succ_iff.mp h))]
theorem motion_succ (t : Fin r → R) (i) (j : Fin d) :
    J.motion F t i j.succ =
      eval₂Hom (Int.castRingHom R) t (hasse (J.power j) (J.row F i)) := by
  simp [motion]
theorem map_motion (f : R →+* A) (t : Fin r → R) :
    Unitriangular.map f (J.motion F t) = J.motion F (f ∘ t) := by
  refine Unitriangular.ext_lt fun i ↦ Fin.cases (by simp) fun j _ ↦ ?_
  rw [Unitriangular.map_apply, motion_succ, motion_succ, ← RingHom.comp_apply, comp_eval₂Hom]
  rw [Subsingleton.elim (f.comp (Int.castRingHom R)) (Int.castRingHom A)]
  rfl
private theorem linear_combination (g : G d R) (i : Fin (d + 1)) :
    ∃ P : MvPolynomial (Fin r) R, ∀ t (j : Fin d),
      coeff (J.power j) (translate t P) = (g * J.motion F t) i j.succ := by
  refine ⟨∑ k, g i k • map (Int.castRingHom R) (J.row F k), fun t j ↦ ?_⟩
  rw [Unitriangular.mul_apply, map_sum, coeff_sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, coeff_smul_apply, coeff_translate, hasse_map, eval_map, motion_succ]
  rfl
private theorem dvd_coeff_translate {n : ℕ} {P : MvPolynomial (Fin r) R}
    (ord : ∀ u ∈ P.support, n ≤ u.degree)
    {v : Fin r → R} {z : R} (hv : ∀ i, z ∣ v i) (u : Multi r) :
    z ^ (n - u.degree) ∣ coeff u (translate v P) := by
  rw [coeff_translate, (hasse u P).as_sum, map_sum]
  refine Finset.dvd_sum fun m hm ↦ ?_
  have hdeg : n - u.degree ≤ m.degree := by
    rw [Nat.sub_le_iff_le_add, ← map_add]
    exact ord _ (mem_support_of_mem_support_hasse hm)
  rw [eval_monomial]
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow z hdeg).trans
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ pow_dvd_pow_of_dvd (hv i) _
theorem dvd_motion {t t' : Fin r → R} {z : R} (ht : ∀ k, z ∣ t' k - t k)
    (i j : Fin (d + 1)) :
    z ^ ((J.wt j).val - (J.wt i).val) ∣ ((J.motion F t)⁻¹ * J.motion F t') i j := by
  obtain ⟨P, hP⟩ := J.linear_combination F (J.motion F t)⁻¹ i
  have ord : ∀ u ∈ (translate t P).support, s - (J.wt i).val ≤ u.degree := by
    intro u hu
    by_contra! hsmall
    obtain ⟨k, rfl⟩ := J.cover u (by omega)
    have hne : i ≠ k.succ := by
      rintro rfl
      rw [J.val_wt_succ] at hsmall
      omega
    rw [mem_support_iff] at hu
    change coeff (J.power k) (translate t P) ≠ 0 at hu
    rw [hP, inv_mul_cancel, Unitriangular.one_apply_ne hne] at hu
    exact hu rfl
  cases j using Fin.cases with
  | zero => simp
  | succ j =>
    rw [← hP, J.val_wt_succ, Nat.sub_right_comm]
    have step := dvd_coeff_translate (v := t' - t) ord ht (J.power j)
    rwa [MvPolynomial.translate_translate, sub_add_cancel] at step
theorem motion_add [NeZero d] (t : Fin r → R)
    {f : MvPolynomial (Fin r) ℤ} {y : R}
    (h : ∀ u : Multi r, u.degree < s →
      eval₂Hom (Int.castRingHom R) t (hasse u f) = if u = 0 then y else 0) :
    J.motion (F + f) t = J.motion F t * central d y := by
  apply entry_ext
  rintro ⟨i, j, hij⟩
  cases j using Fin.cases with
  | zero => simp at hij
  | succ j =>
    rw [entry_mul_central]
    simp only [entry, motion_succ]
    cases i using Fin.cases with
    | zero =>
      rw [row_zero, row_zero, map_add, map_add, h _ (J.lt _)]
      simp [J.power_eq_zero_iff, Root.ext_iff, eq_comm (a := j.succ)]
    | succ i =>
      simp [Root.ext_iff, Ne.symm (Fin.succ_ne_zero i)]
theorem degree_row (i) {D : ℕ} (hD : s ≤ D) (hF : totalDegree F ≤ D) :
    (J.row F i).totalDegree ≤ D := by
  cases i using Fin.cases with
  | zero => exact hF
  | succ i =>
    rw [row_succ]
    exact (totalDegree_monomial_le ..).trans ((J.lt _).le.trans hD)
end JetIndex
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end

-- === MOD 218: OAI.NumberTheory.Transcendence.Shared.LinearNormalization ===
section
namespace OAI.NumberTheory.Transcendence.Shared.LinearNormalization
section
variable {I E A : Type*} [CommSemiring E] [CommSemiring A] [Algebra E A]
public noncomputable def line (p : MvPolynomial I E) (h : I → A) (v : I → E) : Polynomial A :=
  MvPolynomial.aeval (fun i => Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X) p
private theorem top_product (s : Finset I) (f : I → Polynomial A) (d : I → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hds, hcs⟩ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
    have hdi := hd i (Finset.mem_insert_self i s)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hdi hds),
      (Polynomial.coeff_mul_add_eq_of_natDegree_le hdi hds).trans (congrArg (_ * ·) hcs)⟩
private theorem line_monomial (e : I →₀ ℕ) (r : E) (h : I → A) (v : I → E) :
    (line (MvPolynomial.monomial e r) h v).natDegree ≤ e.degree ∧
    (line (MvPolynomial.monomial e r) h v).coeff e.degree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.monomial e r)) := by
  let f (i : I) := Polynomial.C (h i) + Polynomial.C (algebraMap E A (v i)) * Polynomial.X
  have hf (i : I) : (f i).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hc (i : I) : (f i).coeff 1 = algebraMap E A (v i) := by simp [f]
  have hfd (i : I) : (f i ^ e i).natDegree ≤ e i := by
    simpa using Polynomial.natDegree_pow_le_of_le (e i) (hf i)
  have hfc (i : I) : (f i ^ e i).coeff (e i) = algebraMap E A (v i) ^ e i := by
    simpa [hc] using Polynomial.coeff_pow_of_natDegree_le (m := e i) (hf i)
  obtain ⟨hdeg, hcoeff⟩ := top_product e.support (fun i => f i ^ e i) e (fun i _ => hfd i)
  simp only [line, MvPolynomial.aeval_monomial, Polynomial.algebraMap_apply, Finsupp.prod,
    Finsupp.degree_apply, MvPolynomial.eval_monomial, map_mul, map_prod, map_pow]
  exact ⟨(Polynomial.natDegree_C_mul_le _ _).trans hdeg,
    by rw [Polynomial.coeff_C_mul, hcoeff]; simp_rw [hfc]⟩
private theorem line_eq_sum (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    line p h v = ∑ e ∈ p.support, line (MvPolynomial.monomial e (p.coeff e)) h v := by
  unfold line
  conv_lhs => rw [p.as_sum, map_sum]
theorem natDegree_line_le (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).natDegree ≤ p.totalDegree := by
  rw [line_eq_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun e he =>
    (line_monomial e _ h v).1.trans (MvPolynomial.le_totalDegree he)
theorem coeff_line_totalDegree (p : MvPolynomial I E) (h : I → A) (v : I → E) :
    (line p h v).coeff p.totalDegree =
      algebraMap E A (MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p)) := by
  classical
  rw [line_eq_sum, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e he => ?_
  by_cases hd : e.degree = p.totalDegree
  · simpa only [hd, ite_true] using (line_monomial e (p.coeff e) h v).2
  · rw [if_neg hd]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((line_monomial e _ h v).1.trans_lt
      (lt_of_le_of_ne (MvPolynomial.le_totalDegree he) hd))
end
section
variable {K B A I : Type*} [Field K] [CommRing B] [Nontrivial B] [Algebra K B]
    [CommRing A] [Algebra B A]
theorem isIntegral_of_line_root (p : MvPolynomial I K) (h : I → B) (v : I → K) (x : A)
    (ht : MvPolynomial.eval v (MvPolynomial.homogeneousComponent p.totalDegree p) ≠ 0)
    (hx : Polynomial.aeval x (line p h v) = 0) : IsIntegral B x := by
  have htop : IsUnit ((line p h v).coeff p.totalDegree) := by
    rw [coeff_line_totalDegree]
    exact ht.isUnit.map (algebraMap K B)
  have hdegree := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_line_le p h v) htop.ne_zero
  have hu : IsUnit (line p h v).leadingCoeff := by simpa [Polynomial.leadingCoeff, hdegree] using htop
  refine ⟨hu.unit⁻¹.val • line p h v, Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu, ?_⟩
  change Polynomial.aeval x (hu.unit⁻¹.val • line p h v) = 0
  rw [map_smul, hx, smul_zero]
end
section
variable {K A I : Type*} [CommRing K] [CommRing A] [Algebra K A]
theorem integral_over_new_generators (B : Subalgebra K A) (g : I → A)
    (hgen : ∀ i, IsIntegral B (g i)) (a : A)
    (ha : IsIntegral (Algebra.adjoin K (Set.range g)) a) : IsIntegral B a := by
  let T := integralClosure B A
  have hle : Algebra.adjoin K (Set.range g) ≤ T.restrictScalars K :=
    Algebra.adjoin_le (by rintro x ⟨i, rfl⟩; exact hgen i)
  let f := Subalgebra.inclusion hle
  have h : IsIntegral T a :=
    RingHom.IsIntegralElem.of_comp (f := f.toRingHom) (g := algebraMap T A) ha
  exact isIntegral_trans (A := T) a h
end
section
open MvPolynomial
theorem topComponent_ne_zero {σ R : Type*} [CommSemiring R] {p : MvPolynomial σ R}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  obtain ⟨d, hd, hdeg⟩ :=
    p.support.exists_mem_eq_sup (support_nonempty.mpr hp) (fun d => d.degree)
  change p.totalDegree = d.degree at hdeg
  intro h
  apply mem_support_iff.mp hd
  simpa [coeff_homogeneousComponent, hdeg.symm] using
    congrArg (fun q : MvPolynomial σ R => q.coeff d) h
end
section
open MvPolynomial
theorem exists_base_nonzero (K : Type*) [Field K] [Infinite K] {E ι : Type*} [Field E]
    [Algebra K E] {p : MvPolynomial ι E} (hp : p ≠ 0) :
    ∃ a : ι → K, eval (algebraMap K E ∘ a) p ≠ 0 := by
  by_contra! he
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap K E))
    (fun _ => Set.infinite_range_of_injective (algebraMap K E).injective)
  intro x hx
  choose a ha using fun i => hx i (Set.mem_univ i)
  have h : x = algebraMap K E ∘ a := by
    funext i
    exact (ha i).symm
  simp [h, he]
variable {K E A : Type*} [Field K] [Infinite K] [Field E] [Algebra K E]
  [CommRing A] [Nontrivial A] [Algebra E A] [Algebra K A] [IsScalarTower K E A]
private theorem base_shear {n : ℕ} (g : Fin (n+1) → A)
    (dep : ¬ Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)) :
    ∃ v : Fin n → K, ∀ i : Fin (n+1),
      IsIntegral (Algebra.adjoin E (Set.range (fun j : Fin n => g j.succ - v j • g 0))) (g i) := by
  classical
  rw [injective_iff_map_eq_zero] at dep
  push_neg at dep
  obtain ⟨p, hp, hne⟩ := dep
  obtain ⟨w, hw⟩ := exists_base_nonzero K (mul_ne_zero (X_ne_zero (R := E) (0 : Fin (n+1)))
    (topComponent_ne_zero hne))
  rw [map_mul, mul_ne_zero_iff, eval_X] at hw
  let v := algebraMap K E ∘ w
  let slopes (j : Fin n) := w j.succ * (w 0)⁻¹
  let sh (j : Fin n) := g j.succ - slopes j • g 0
  let B := Algebra.adjoin E (Set.range sh)
  let h : Fin (n+1) → B := Fin.cons 0 (fun j => ⟨sh j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  let x := (v 0)⁻¹ • g 0
  have coords (i : Fin (n+1)) : algebraMap B A (h i) + v i • x = g i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : A) + v 0 • ((v 0)⁻¹ • g 0) = _
      simp [smul_smul, show v 0 ≠ 0 from hw.1]
    · change (g j.succ - slopes j • g 0) + v j.succ • ((v 0)⁻¹ • g 0) = _
      rw [smul_smul, ← algebraMap_smul E (slopes j) (g 0)]
      simp [v, slopes]
  have root : Polynomial.aeval x (line p h v) = 0 := by
    let f : Polynomial B →ₐ[E] A := (Polynomial.aeval x).restrictScalars E
    change f (aeval _ p) = 0
    rw [MvPolynomial.comp_aeval_apply]
    have hsub : (fun i => f (Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
        Polynomial.X)) = g := by
      funext i
      simpa [f, Algebra.smul_def, ← IsScalarTower.algebraMap_apply E B A] using coords i
    change aeval _ p = 0
    rw [show (fun i => f ((Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
      Polynomial.X))) = g from hsub]
    exact hp
  have hx := isIntegral_of_line_root p h v x hw.2 root
  refine ⟨slopes, fun i => ?_⟩
  change IsIntegral B (g i)
  rw [← coords i]
  exact isIntegral_algebraMap.add (hx.smul (v i))
theorem normalize_over_base {n : ℕ} (g : Fin n → A)
    (hg : ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range g)) a) :
    ∃ r ≤ n, ∃ Q : Fin r → A,
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin r) E →ₐ[E] A) ∧
      ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range Q)) a := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, g, fun j => j.elim0, ?_, hg⟩
    intro p q eq
    rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q] at eq ⊢
    exact congrArg C ((algebraMap E A).injective (by simpa only [aeval_C] using eq))
  | succ n ih =>
    by_cases hi : Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)
    · exact ⟨_, le_rfl, g, fun j => Submodule.subset_span ⟨j, rfl⟩, hi, hg⟩
    obtain ⟨v, hv⟩ := base_shear (K := K) g hi
    let g' (j : Fin n) := g j.succ - v j • g 0
    obtain ⟨r, hr, Q, hQ, hinj, hint⟩ := ih g' (fun a =>
      integral_over_new_generators (Algebra.adjoin E (Set.range g')) g hv a (hg a))
    have hs : Submodule.span K (Set.range g') ≤ Submodule.span K (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    exact ⟨r, hr.trans (Nat.le_succ _), Q, fun j => hs (hQ j), hinj, hint⟩
end
end OAI.NumberTheory.Transcendence.Shared.LinearNormalization
end

-- === MOD 219: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoordinateRestriction ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra MvPolynomial HorizontalPacket
namespace JetIndex
variable {s r d : ℕ} (J : JetIndex s r d)
variable (F : MvPolynomial (Fin r) ℤ)
variable {R : Type} [CommRing R] (base : Fin r → R) (i : Fin r)
public def shape [NeZero r] : Shape d s where
  wt := J.wt
  mono := J.monotone_wt
  onto := J.wt_onto
public def axis : Fin r → Polynomial R :=
  Function.update (Polynomial.C ∘ base) i Polynomial.X
open OAI.NumberTheory.Transcendence.Shared.LinearNormalization in
private theorem degree_axis :
    (eval₂Hom (Int.castRingHom (Polynomial R)) (axis base i) F).natDegree ≤
      F.totalDegree := by
  let b := Function.update base i 0
  let v := fun k ↦ if k = i then (1 : ℤ) else 0
  have heq : axis base i = fun k ↦
      Polynomial.C (b k) + Polynomial.C (algebraMap ℤ R (v k)) * Polynomial.X := by
    ext1 k
    by_cases h : k = i <;> simp [axis, b, v, h]
  rw [heq]
  exact natDegree_line_le F b v
public def wire : G d (Polynomial R) :=
  J.motion F (axis base i)
theorem eval_wire (t : R) :
    Unitriangular.map (Polynomial.evalRingHom t) (J.wire F base i) =
      J.motion F (Function.update base i t) := by
  unfold wire
  rw [map_motion]
  congr 1
  funext k
  by_cases h : k = i <;> simp [axis, h]
theorem horizontal_wire [NeZero r] {D : ℕ} (hs : 0 < s) (hD : s ≤ D)
    (hF : F.totalDegree ≤ D) :
    Horizontal J.shape (J.wire F base i) D where
  pos := hs.trans_le hD
  deg := by
    rintro ⟨j, k, hjk⟩
    cases k using Fin.cases with
    | zero => simp at hjk
    | succ k =>
      simp only [entry, wire, motion_succ]
      exact (degree_axis ..).trans <| (totalDegree_hasse_le ..).trans <|
        (Nat.sub_le ..).trans <| J.degree_row F j hD hF
  dvd := by
    intro A _ f x z root
    rw [wire, map_motion, map_motion]
    refine J.dvd_motion F ?_ root.i root.j
    intro k
    by_cases h : k = i <;> simp [axis, h]
end JetIndex
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end

-- === MOD 220: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Parameters ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open Real Filter AlgebraicTransport.Hermite
public def wireCost (m ν : ℕ) (H : ℝ) : ℝ :=
  10 * m * ν * (Real.log (2 + m) + H)
public def wireLeak (d : ℕ) (a σ : ℝ) : ℝ :=
  10 * (d : ℝ)^3 * σ / a
public def slack (d : ℕ) (L : ℝ) : ℝ :=
  exp (-L / (64 * (d : ℝ)))
theorem slack_pos (d : ℕ) (L : ℝ) : 0 < slack d L :=
  exp_pos _
public structure Parameters (r d : ℕ) (a L : ℝ) where
  σ : ℝ
  pos : 0 < σ
  small : σ ≤ a / (2 * (d : ℝ)^3)
  one : σ ≤ 1
  leak : (r : ℝ) * wireLeak d a σ ≤ slack d L
  M : ℕ
  wrap : 1 ≤ slack d L * (M + 1 : ℝ)
namespace Parameters
variable {r d : ℕ} {a L : ℝ}
theorem exists_parameters (hr : 0 < r) (hd : 0 < d) (ha : 0 < a) (L : ℝ) :
    Nonempty (Parameters r d a L) := by
  have hp := slack_pos d L
  let σ := min (slack d L * a / (r * (10 * (d : ℝ)^3))) (min (a / (2 * (d : ℝ)^3)) 1)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / slack d L)
  refine ⟨⟨σ, by unfold σ; positivity, min_le_of_right_le (min_le_left ..),
    min_le_of_right_le (min_le_right ..), ?_, M, ?_⟩⟩
  · rw [wireLeak, ← mul_div_assoc, div_le_iff₀ ha, ← mul_assoc,
      ← le_div_iff₀' (by positivity)]
    exact min_le_left ..
  · rw [← div_le_iff₀' hp]
    exact hM.le.trans (le_add_of_nonneg_right zero_le_one)
variable (p : Parameters r d a L)
public def slope : ℝ := 2 / p.σ ^ 2 + 1
theorem slope_nonneg : 0 ≤ p.slope := by unfold slope; positivity
public def radius : ℝ := 1 + (r + 2) * p.slope + p.M
theorem nodes_pos {D : ℕ} (hD : 1 ≤ D) : 0 < nodes p.σ D := by
  have := p.pos
  unfold nodes
  positivity
theorem nodes_le {D : ℕ} (hD : 1 ≤ D) :
    (nodes p.σ D : ℝ) ≤ p.slope * D := by
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [mul_comm 2, mul_div_assoc, slope, add_mul, one_mul, mul_comm (D : ℝ)]
  exact add_le_add_right (by exact_mod_cast hD) _
theorem copies_pos : ∀ᶠ q : ℕ in atTop, 0 < copies p.σ q := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop p.pos
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with q hq
  exact Nat.floor_pos.mpr hq
theorem copies_le (q : ℕ) : copies p.σ q ≤ q := by
  have := p.pos
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) p.one)
private def factor : ℝ := 10 * p.slope * (p.slope + 2)
private theorem wire_bound {D : ℕ} (hD : 1 ≤ D) {H W : ℝ} (hH : 1 + D ≤ H)
    (budget : D * H ≤ W) (q : ℕ) :
    wireCost (nodes p.σ D) (copies p.σ q) H ≤ q * p.factor * W := by
  have hB := p.slope_nonneg
  have hf : 0 ≤ p.factor := by unfold factor; positivity
  have hH0 : 0 ≤ H := (by positivity : (0 : ℝ) ≤ 1 + D).trans hH
  have hl : Real.log (2 + nodes p.σ D) + H ≤ (p.slope + 2) * H := by
    have log := Real.log_le_sub_one_of_pos
      (by positivity : 0 < (2 : ℝ) + nodes p.σ D)
    linear_combination log + p.nodes_le hD + (p.slope + 1) * hH + hB +
      (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  unfold wireCost
  calc
    _ ≤ 10 * (p.slope * D) * q * ((p.slope + 2) * H) :=
      mul_le_mul_of_nonneg_left hl (by positivity) |>.trans (by
        gcongr
        · exact p.nodes_le hD
        · exact p.copies_le q)
    _ = q * p.factor * (D * H) := by unfold factor; ring
    _ ≤ _ := by gcongr
private theorem grid {u x s : ℝ} (hs : 1 ≤ s) (hu : 0 < u) (hx : u ≤ x) :
    ∃ v, (∃ t : ℕ, v = (1 + 1 / (8 * s)) ^ t * u) ∧ x ≤ v ∧ v ≤ 2 * x := by
  let r := 1 + 1 / (8 * s)
  have hs' : 0 < 8 * s := by positivity
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hr' : r ≤ 2 :=
    (add_le_add_right ((div_le_one hs').mpr (by linarith)) 1).trans (by norm_num)
  obtain ⟨t, h, h'⟩ := exists_nat_pow_near ((one_le_div hu).mpr hx) hr
  refine ⟨_, ⟨t+1, rfl⟩, ((div_lt_iff₀ hu).mp h').le, ?_⟩
  change r ^ _ * _ ≤ _
  rw [pow_succ', mul_assoc]
  have hr0 : 0 ≤ r := by positivity
  exact mul_le_mul hr' ((le_div_iff₀ hu).mp h) (by positivity) (by norm_num)
theorem budgets (hd : (1 : ℝ) ≤ d) (hL : 0 < L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {D : ℕ} {H W : ℝ},
      1 ≤ D → 1 + D ≤ H → D * H ≤ W → 1 ≤ W →
      ∃ T ≥ L, (∃ t : ℕ, T = (1 + 1 / (8 * (d : ℝ))) ^ t * L) ∧
        p.radius * W ≤ T / 2 ∧
        ∀ q : ℕ,
          2 * (q * T * exp L + r * wireCost (nodes p.σ D) (copies p.σ q) H) ≤
            q * C * W := by
  let b := max L (2 * p.radius)
  let c := 2 * (2 * b * exp L + r * p.factor)
  refine ⟨max 1 c, le_max_left .., ?_⟩
  intro D H W hD hH budget hW
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have lo : L ≤ b * W := (le_mul_of_one_le_right hL.le hW).trans (by gcongr; exact le_max_left ..)
  obtain ⟨T, heq, lower, upper⟩ := grid hd hL lo
  refine ⟨T, lo.trans lower, heq, ?_, fun q ↦ ?_⟩
  · rw [le_div_iff₀' (by norm_num), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) hW0).trans lower
  · calc
      _ ≤ 2 * (q * (2 * (b * W)) * exp L + r * (q * p.factor * W)) := by
        gcongr
        exact p.wire_bound hD hH budget q
      _ = q * c * W := by unfold c; ring
      _ ≤ _ := by gcongr; exact le_max_right ..
end Parameters
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end

-- === MOD 221: OAI.NumberTheory.ABC.Transport.Match ===
section
namespace OAI.NumberTheory.ABC.Transport
variable {ι α β : Type} [Fintype ι]
namespace Match
open Function
variable {x y : ι → α} {a : ℝ}
theorem symm (h : Match x y a) : Match y x a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  let E : {i // y i ≠ x (e.symm i)} ≃ {i // x i ≠ y (e i)} :=
    e.symm.subtypeEquiv fun _ => by rw [e.apply_symm_apply]; exact ne_comm
  simpa only [Nat.card_congr E] using he
theorem map (h : Match x y a) (f : α → β) :
    Match (fun i => f (x i)) (fun i => f (y i)) a := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, le_trans (Nat.cast_le.mpr ?_) he⟩
  exact Nat.card_le_card_of_injective _
    (Subtype.impEmbedding _ _ (fun _ => mt (congrArg f))).injective
theorem of_partial (hx : Injective x) (bad : ι → Prop)
    (hbad : (Nat.card {i // bad i} : ℝ) ≤ a * Fintype.card ι)
    (h : ∀ i, ¬ bad i → ∃ j, y j = x i) : Match x y a := by
  choose f hf using fun i : {i // ¬ bad i} => h i.val i.property
  have inj : Injective f := by
    intro i j he
    apply Subtype.ext
    apply hx
    rw [← hf i, ← hf j, he]
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair _ _ Subtype.val_injective inj
  refine ⟨e, le_trans (Nat.cast_le.mpr ?_) hbad⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro i hne
  by_contra hb
  let j : {i // ¬ bad i} := ⟨i, hb⟩
  apply hne
  change x j.val = y (e j.val)
  rw [he, hf]
end Match
end OAI.NumberTheory.ABC.Transport
end

-- === MOD 222: OAI.NumberTheory.ABC.Transport.EvenFibers ===
section
namespace OAI.NumberTheory.ABC.Transport
open Fintype
namespace EvenFibers
variable {ι κ τ : Type}
theorem of_prod {f : κ → ι} (e : κ ≃ ι × τ) (hef : ∀ j, (e j).1 = f j) :
    EvenFibers f := by
  have h (i : ι) : Nat.card {j // f j = i} = Nat.card τ := by
    let e' : {j // f j = i} ≃ {x : ι × τ // x.1 = i} :=
      e.subtypeEquiv (by intro j; simp only [hef])
    exact Nat.card_congr <| e'.trans <|
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := fun a => a = i)).trans <|
        Equiv.uniqueProd _ _
  exact fun a b => (h a).trans (h b).symm
theorem equiv (e : κ ≃ ι) : EvenFibers (e : κ → ι) :=
  of_prod (e.trans (Equiv.prodUnique ι Unit).symm) fun _ => rfl
theorem id : EvenFibers (id : ι → ι) := equiv (Equiv.refl _)
theorem fst : EvenFibers (Prod.fst : ι × κ → ι) :=
  of_prod (Equiv.refl _) fun _ => rfl
theorem snd : EvenFibers (Prod.snd : ι × κ → κ) :=
  of_prod (Equiv.prodComm _ _) fun _ => rfl
variable [Fintype ι] [Fintype κ] {f : κ → ι}
theorem card_mul (hf : EvenFibers f) (i : ι) :
    card ι * Nat.card {j // f j = i} = card κ := by
  classical
  rw [← card_congr (Equiv.sigmaFiberEquiv f), card_sigma]
  have h (a : ι) : card {j // f j = a} = Nat.card {j // f j = i} := by
    rw [← Nat.card_eq_fintype_card]
    exact hf a i
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul]
theorem card_fiber (hf : EvenFibers f) (i : ι) :
    Nat.card {j // f j = i} = card κ / card ι := by
  have : Nonempty ι := ⟨i⟩
  exact Nat.eq_div_of_mul_eq_right card_ne_zero (hf.card_mul i)
theorem exists_prod (hf : EvenFibers f) :
    ∃ e : κ ≃ ι × Fin (card κ / card ι), ∀ j, (e j).1 = f j := by
  classical
  let e (i : ι) : {j // f j = i} ≃ Fin (card κ / card ι) :=
    equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hf.card_fiber])
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e), fun _ => rfl⟩
theorem dvd (hf : EvenFibers f) : card ι ∣ card κ := by
  obtain ⟨e, -⟩ := hf.exists_prod
  rw [card_congr e, card_prod]
  exact dvd_mul_right _ _
theorem exists_of_dvd (h : card ι ∣ card κ) :
    ∃ f : κ → ι, EvenFibers f := by
  obtain ⟨d, hd⟩ := h
  let e : κ ≃ ι × Fin d := equivOfCardEq (by simpa only [card_prod, card_fin] using hd)
  exact ⟨fun j => (e j).1, of_prod e fun _ => rfl⟩
theorem comp [Fintype τ] {g : τ → κ} (hf : EvenFibers f) (hg : EvenFibers g) :
    EvenFibers (f ∘ g) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  apply of_prod (d.trans ((e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
  intro t
  change (e (d t).1).1 = f (g t)
  rw [he, hd]
theorem exists_perm {g : κ → ι} (hf : EvenFibers f) (hg : EvenFibers g) :
    ∃ e : Equiv.Perm κ, ∀ j, f j = g (e j) := by
  obtain ⟨e, he⟩ := hf.exists_prod
  obtain ⟨d, hd⟩ := hg.exists_prod
  refine ⟨e.trans d.symm, fun j => ?_⟩
  rw [← he, ← hd, Equiv.trans_apply, Equiv.apply_symm_apply]
end EvenFibers
end OAI.NumberTheory.ABC.Transport
end

-- === MOD 223: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Grid ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open MvPolynomial OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport
variable {s r d m M : ℕ}
public abbrev Node (r m : ℕ) := Fin r → Fin m
public def point (R : Type) [CommRing R] (j : Node r m) : Fin r → R :=
  fun i ↦ (j i).val
public abbrev Color (r m M : ℕ) := Node r m → Fin (M+1)
public def Jet (s : ℕ) (f : MvPolynomial (Fin r) ℤ) {R : Type} [CommRing R]
    (a : Fin r → R) (y : R) : Prop :=
  ∀ u : Multi r, u.degree < s →
    eval₂Hom (Int.castRingHom R) a (hasse u f) = if u = 0 then y else 0
public def paint (f : MvPolynomial (Fin r) ℤ) (c : Color r m M) : MvPolynomial (Fin r) ℤ :=
  ∑ j : Node r m, (c j).val • translate (- point ℤ j) f
theorem degree_paint (f : MvPolynomial (Fin r) ℤ) (c : Color r m M) :
    (paint f c).totalDegree ≤ f.totalDegree :=
  totalDegree_finsetSum_le fun _ _ ↦
    (totalDegree_smul_le ..).trans (totalDegree_translate_le ..)
private theorem exists_turn (f : MvPolynomial (Fin r) ℤ) (j : Node r m) :
    ∃ e : Equiv.Perm (Color r m M), ∀ c, c j ≠ Fin.last M →
      paint f (e c) = paint f c + translate (- point ℤ j) f := by
  let e : Equiv.Perm (Color r m M) :=
    Equiv.piCongrRight fun k ↦ if k = j then finRotate _ else Equiv.refl _
  refine ⟨e, fun c h ↦ ?_⟩
  have val (k) : (e c k).val = (c k).val + if k = j then 1 else 0 := by
    by_cases hk : k = j <;> simp only [e, Equiv.piCongrRight_apply, Pi.map]
    · subst k
      rw [if_pos rfl, if_pos rfl]
      exact coe_finRotate_of_ne_last h
    · simp [hk]
  simp only [paint, val, add_smul, Finset.sum_add_distrib]
  simp [ite_smul]
variable {f : MvPolynomial (Fin r) ℤ}
variable {R : Type} [CommRing R] {a : Fin r → R} {y : R}
theorem Jet.translate (jet : Jet s f a y) (j : Node r m) :
    Jet s (translate (- point ℤ j) f) (a + point R j) y := by
  intro u hu
  have eq : Int.castRingHom R ∘ (- point ℤ j) + (a + point R j) = a := by
    ext; simp [point]
  rw [hasse_translate, eval₂Hom_translate, eq, jet _ hu]
private theorem wraparound (j : Node r m) {δ : ℝ} (h : 1 ≤ δ * (M+1 : ℝ)) :
    (Nat.card {c : Color r m M // c j = Fin.last M} : ℝ) ≤
      δ * Fintype.card (Color r m M) := by
  have even : EvenFibers (fun c : Color r m M ↦ c j) :=
    EvenFibers.of_prod (Equiv.piSplitAt j _) fun _ ↦ rfl
  rw [← even.card_mul (Fin.last M), Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, ← mul_assoc]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) h
theorem JetIndex.motion_match [NeZero d] (J : JetIndex s r d) (jet : Jet s f a y)
    (j : Node r m) {δ : ℝ} (h : 1 ≤ δ * (M+1 : ℝ)) :
    Match (fun c : Color r m M ↦ J.motion (paint f c) (a + point R j))
      (fun c ↦ central d y * J.motion (paint f c) (a + point R j)) δ := by
  obtain ⟨e, he⟩ := exists_turn (M := M) f j
  refine Match.symm ⟨e, le_trans (Nat.cast_le.mpr ?_) (wraparound j h)⟩
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro c hne
  by_contra hc
  dsimp only at hne
  rw [he c hc, J.motion_add _ _ (jet.translate j), central_comm] at hne
  exact hne rfl
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end

-- === MOD 224: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Localization ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {K : Type} [Field K]
public structure Code (s r : ℕ) (y : 𝓞 K) (W : ℝ)
    (R : Type) [CommRing R] [Algebra (𝓞 K) R] where
  D : ℕ
  s_le : s ≤ D
  H : ℝ
  D_le : 1 + D ≤ H
  budget : D * H ≤ W
  f : MvPolynomial (Fin r) ℤ
  deg : f.totalDegree ≤ D
  size : ‖f‖ ≤ Real.exp W
  t : Fin r → R
  shift (i) : ∃ b c : 𝓞 K, c ≠ 0 ∧
    algebraMap (𝓞 K) R c * t i = algebraMap (𝓞 K) R b ∧
    ∀ v : InfinitePlace K, v b ≤ Real.exp H ∧ v c ≤ Real.exp H
  jet : Jet s f t (algebraMap (𝓞 K) R y)
variable {s r : ℕ} {y : 𝓞 K}
namespace Code
variable {W : ℝ} {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable (C : Code s r y W R)
theorem positive [NeZero s] : 1 ≤ C.D :=
  (NeZero.one_le (n := s)).trans C.s_le
theorem nonneg : 0 ≤ C.H :=
  le_trans (by positivity) C.D_le
theorem square : (C.D : ℝ)^2 ≤ W := by
  rw [pow_two]
  apply le_trans _ C.budget
  gcongr
  exact (le_add_of_nonneg_left zero_le_one).trans C.D_le
end Code
variable [NumberField K]
open scoped nonZeroDivisors in
private theorem away (a : Fin r → K) :
    ∃ (u : 𝓞 K) (R : Subalgebra (𝓞 K) K), u ≠ 0 ∧
      IsLocalization.Away u R ∧ ∀ i, a i ∈ R := by
  obtain ⟨⟨u, hu⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ a
  refine ⟨u, Localization.subalgebra K _ (Submonoid.powers_le.mpr hu),
    nonZeroDivisors.ne_zero hu, inferInstance, fun i ↦ ?_⟩
  obtain ⟨b, hb⟩ := h i
  refine ⟨b, u, Submonoid.mem_powers _, (IsLocalization.mk'_eq_iff_eq_mul.mpr ?_).symm⟩
  rw [hb, Algebra.smul_def, mul_comm]
theorem exists_code {J cost : ℝ} (hJ : 0 ≤ J) (enc : Encoding.Encoded s r y J cost) :
    ∃ (u : 𝓞 K) (R : Subalgebra (𝓞 K) K), u ≠ 0 ∧ IsLocalization.Away u R ∧
      Nonempty (Code s r y (J + cost) R) := by
  obtain ⟨D, hs, H, hD, budget, f, deg, size, a, shift, jet⟩ := enc
  obtain ⟨u, R, hu, loc, mem⟩ := away a
  let t : Fin r → R := fun i ↦ ⟨a i, mem i⟩
  refine ⟨u, R, hu, loc, ⟨⟨D, hs, H, hD, budget.trans (le_add_of_nonneg_left hJ),
    f, deg, size, t, ?_, ?_⟩⟩⟩
  · intro i
    obtain ⟨b, c, hc, ha, bounds⟩ := shift i
    refine ⟨b, c, hc, ?_, bounds⟩
    rw [mul_comm]
    exact Subtype.ext ha
  · intro v hv
    let φ : R →+* K := R.val.toRingHom
    have inj : Function.Injective φ := Subtype.val_injective
    apply inj
    rw [← RingHom.comp_apply, comp_eval₂Hom,
      Subsingleton.elim (φ.comp (Int.castRingHom R)) (Int.castRingHom K),
      apply_ite φ, map_zero]
    exact jet _ hv
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end

-- === MOD 225: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CoefficientBounds ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open Real MvPolynomial OAI.NumberTheory.ABC.Decoder
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
variable {s r d m M D : ℕ}
private theorem point_norm (j : Node r m) (i : Fin r) :
    ‖point ℤ j i‖ ≤ (m : ℝ) := by
  simp [point, (j i).isLt.le]
private theorem shifted {t : Fin r → ℤ}
    (ht : ∀ i, ‖t i‖ ≤ (m : ℝ)) {b : ℝ} {f : MvPolynomial (Fin r) ℤ}
    (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp b) :
    ‖translate t f‖ ≤ exp (b + D * m) := by
  have one : 1 ≤ exp (m : ℝ) := one_le_exp (by positivity)
  rw [exp_add, exp_nat_mul]
  refine (norm_bind₁_le_pow one ?_ f).trans ?_
  · intro i
    refine (norm_add_le ..).trans (le_trans ?_ (add_one_le_exp _))
    rw [norm_C, norm_X]
    gcongr
    exact ht i
  · exact mul_le_mul size (pow_le_pow_right₀ one deg) (by positivity) (by positivity)
private theorem paint_norm {b : ℝ} {f : MvPolynomial (Fin r) ℤ}
    (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp b)
    (c : Color r m M) :
    ‖paint f c‖ ≤ exp (r * m + (M + (b + D * m))) := by
  have card : (Fintype.card (Node r m) : ℝ) ≤ exp (r * (m : ℝ)) := by
    simp only [Node, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (add_one_le_exp (m : ℝ) |>.trans' (by linarith)) r
  rw [exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right card (exp_pos _).le)
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  unfold paint
  apply norm_sum_le_of_le
  intro j _
  rw [exp_add]
  refine (norm_nsmul_le ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (exp_pos _).le)
  · refine le_trans ?_ (add_one_le_exp M)
    exact_mod_cast (c j).isLt.le
  · exact shifted (by simpa using point_norm j) deg size
private theorem motion_size (J : JetIndex s r d) {b : ℝ} (hb : 0 ≤ b)
    {f : MvPolynomial (Fin r) ℤ} (hD : s ≤ D) (deg : f.totalDegree ≤ D)
    (size : ‖f‖ ≤ exp b) (j : Node r m) (root : Root d) :
    |(entry (R := ℤ) (J.motion f (point ℤ j)) root : ℝ)| ≤ exp (b + D * m) := by
  rw [← Int.norm_eq_abs]
  rcases root with ⟨i, k, lt⟩
  cases k using Fin.cases with
  | zero => simp at lt
  | succ k =>
    have coef :
        (J.motion f (point ℤ j)) i k.succ =
          coeff (J.power k) (translate (point ℤ j) (J.row f i)) := by
      rw [J.motion_succ, Subsingleton.elim (Int.castRingHom ℤ) (RingHom.id ℤ),
        coeff_translate]
      rfl
    change ‖(J.motion f (point ℤ j)) i k.succ‖ ≤ _
    rw [coef]
    refine (norm_coeff_le ..).trans <|
      shifted (point_norm _) (J.degree_row f _ hD deg) ?_
    cases i using Fin.cases with
    | zero => exact size
    | succ i => simpa using one_le_exp hb
theorem JetIndex.palette_bound (J : JetIndex s r d)
    {B W : ℝ} (hB : 0 ≤ B) (hm : (m : ℝ) ≤ B * D)
    (hW : 1 ≤ W) (hs : s ≤ D) (hd : 1 ≤ D) (hD : (D : ℝ)^2 ≤ W)
    {f : MvPolynomial (Fin r) ℤ} (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp W)
    (c : Color r m M) (j : Node r m) (root : Root d) :
    |(entry (R := ℤ) (J.motion (paint f c) (point ℤ j)) root : ℝ)| ≤
      exp ((1 + (r + 2) * B + M) * W) := by
  have nW : 0 ≤ W := zero_le_one.trans hW
  refine (motion_size J (by positivity) hs ((degree_paint ..).trans deg)
    (paint_norm deg size c) j root).trans ?_
  rw [exp_le_exp]
  have hd' : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have v : (D : ℝ) * m ≤ B * W :=
    calc
      _ ≤ (D : ℝ) * (B * D) := by gcongr
      _ = B * D^2 := by ring
      _ ≤ _ := by gcongr
  have u : (m : ℝ) ≤ B * W := (le_mul_of_one_le_left (by positivity) hd').trans v
  linear_combination (r : ℝ) * u + 2 * v + (M : ℝ) * hW
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- === MOD 226: OAI.NumberTheory.ABC.Transport.BoxArithmetic ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux
open Real
theorem one_plus_exp_le {x : ℝ} (hx : 0 ≤ x) : 1 + exp x ≤ exp (1 + x) :=
  calc
    _ ≤ (1 + 1) * exp x := by linarith only [one_le_exp hx]
    _ ≤ _ := by rw [exp_add]; gcongr; exact add_one_le_exp 1
theorem ceil_exp_le {x : ℝ} (hx : 0 ≤ x) : (⌈exp x⌉₊ : ℝ) ≤ exp (1 + x) :=
  calc
    _ ≤ 1 + exp x := by rw [add_comm]; exact (Nat.ceil_lt_add_one (exp_pos x).le).le
    _ ≤ _ := one_plus_exp_le hx
theorem budget_length {s : ℕ} (hs : (1000 : ℝ) ≤ s) :
    ((s : ℝ) + 1) ^ 2 * 8 ^ s ≤ exp ((s : ℝ) ^ 2) := by
  calc
    _ ≤ (exp s) ^ 2 * (exp 7) ^ s := by
      gcongr
      · exact add_one_le_exp s
      · simpa only [show (7 : ℝ) + 1 = 8 from by norm_num] using add_one_le_exp 7
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
      gcongr
      push_cast
      nlinarith
theorem budget_card {s L : ℝ} (hs : 1000 ≤ s) (hL : 1 ≤ L) :
    (s + 1) ^ 2 * (1 + s * L) ≤ 4 * s ^ 3 * L := by
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hs
  obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le hL
  rw [← sub_nonneg]
  ring_nf
  positivity
public structure Scales (s : ℕ) (L d : ℝ) : Prop where
  s_ge : (1000 : ℝ) ≤ s
  L_eq : L = 8 * s * d
  d_ge : 100 * (s : ℝ) ^ 2 ≤ d
namespace Scales
variable {s : ℕ} {L d : ℝ}
theorem of_ge (hs : 1000 ≤ s) (hL : (s : ℝ) ^ 4 ≤ L) :
    Scales s L (L / (8 * s)) := by
  have h : (1000 : ℝ) ≤ s := by exact_mod_cast hs
  have hs' : (0 : ℝ) < s := by linarith only [h]
  refine ⟨h, by field_simp, ?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 800 * (s : ℝ) ^ 3 := by ring
    _ ≤ s * (s : ℝ) ^ 3 := by gcongr; linarith only [h]
    _ = (s : ℝ) ^ 4 := by ring
    _ ≤ L := hL
variable (h : Scales s L d)
include h
theorem d_ge' : 100 * (s : ℝ) ≤ d :=
  le_trans (by nlinarith only [h.s_ge]) h.d_ge
theorem d_nonneg : 0 ≤ d :=
  le_trans (by positivity) h.d_ge'
theorem large_gap : 8000 * d ≤ L := by
  rw [h.L_eq]
  exact mul_le_mul_of_nonneg_right (by linarith only [h.s_ge]) h.d_nonneg
theorem L_one : 1 ≤ L := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]
theorem L_nonneg : 0 ≤ L := zero_le_one.trans h.L_one
theorem gap_size : 1 + (L + d) ≤ 2 * L := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]
theorem conj_budget :
    (s : ℝ) + ((s : ℝ) + L / 4 + (-L + L / 4)) + L / 4 ≤ -d := by
  linarith only [h.large_gap, h.d_ge', h.s_ge]
theorem boundary_budget (w : ℝ) :
    (⌈exp (d / 2)⌉₊ : ℝ) * ((s : ℝ) + 1) ^ 2 * 2 *
      exp ((s : ℝ) - d + w) ≤ exp w := by
  calc
    _ ≤ exp (1 + d / 2) * exp s ^ 2 * exp 1 * exp ((s : ℝ) - d + w) := by
      gcongr
      · exact ceil_exp_le (by linarith only [h.d_nonneg])
      · exact add_one_le_exp s
      · linarith only [add_one_le_exp 1]
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
      gcongr
      push_cast
      linarith only [h.d_ge', h.s_ge]
theorem prefix_budget {n : ℕ} (hn : (n : ℝ) ≤ exp ((s : ℝ) ^ 2)) :
    (1 + n * (((s : ℝ) + 1) * exp (1 + d))) ^ (s + 1) ≤ exp (L / 4) := by
  calc
    _ ≤ (1 + exp ((s : ℝ) ^ 2) * (exp s * exp (1 + d))) ^ (s + 1) := by
      gcongr
      exact add_one_le_exp s
    _ ≤ exp (1 + ((s : ℝ) ^ 2 + ((s : ℝ) + (1 + d)))) ^ (s + 1) := by
      rw [← exp_add, ← exp_add]
      gcongr
      have := h.d_nonneg
      apply one_plus_exp_le
      positivity
    _ ≤ _ := by
      rw [← exp_nat_mul]
      gcongr
      rw [h.L_eq]
      push_cast
      obtain ⟨y, hy, rfl⟩ := exists_nonneg_add_of_le h.d_ge
      obtain ⟨x, hx, he⟩ := exists_nonneg_add_of_le h.s_ge
      rw [← he, ← sub_nonneg]
      ring_nf
      positivity
end Scales
end OAI.NumberTheory.ABC.Transport.BoxAux
end
end

-- === MOD 227: OAI.NumberTheory.Transcendence.Shared.Matrix.BlockUnitriangular ===
section
namespace Matrix
variable {m n α β R S : Type*}
public def BlockStrictTriangular [Zero R] [Preorder α] (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = 0
public def BlockUnitriangular [DecidableEq m] [Zero R] [One R] [Preorder α]
    (M : Matrix m m R) (b : m → α) : Prop :=
  ∀ ⦃i j⦄, ¬ b i < b j → M i j = (1 : Matrix m m R) i j
section Depth
variable [Preorder α]
open scoped Classical in
public noncomputable def blockDepth [Fintype m] (b : m → α) (i : m) : ℕ :=
  Finset.card {j | b j < b i}
theorem blockDepth_lt_card [Fintype m] (b : m → α) (i : m) : blockDepth b i < Fintype.card m := by
  classical
  refine Finset.card_lt_card ⟨Finset.subset_univ _, fun h => ?_⟩
  exact lt_irrefl _ (Finset.mem_filter.mp (h (Finset.mem_univ i))).2
theorem blockDepth_lt [Fintype m] {b : m → α} {i j : m} (h : b i < b j) :
    blockDepth b i < blockDepth b j := by
  classical
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun hc => ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans h⟩
  · exact lt_irrefl _ (Finset.mem_filter.mp (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))).2
end Depth
section Strict
variable {b : m → α} {M N : Matrix m m R} {i j : m}
theorem blockStrictTriangular_zero [Preorder α] [Zero R] :
    BlockStrictTriangular (0 : Matrix m m R) b := fun _ _ _ => rfl
namespace BlockStrictTriangular
section
variable [Preorder α] [Zero R]
theorem lt (h : M.BlockStrictTriangular b) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h hb)
theorem blockTriangular (h : M.BlockStrictTriangular b) : M.BlockTriangular b :=
  fun _ _ hij => h hij.not_gt
theorem mono [Preorder β] {c : m → β} (h : M.BlockStrictTriangular b)
    (hc : ∀ ⦃i j⦄, b i < b j → c i < c j) : M.BlockStrictTriangular c :=
  fun _ _ hij => h fun h' => hij (hc h')
protected theorem transpose (h : M.BlockStrictTriangular b) :
    M.transpose.BlockStrictTriangular (OrderDual.toDual ∘ b) := fun _ _ hij => h hij
protected theorem submatrix (h : M.BlockStrictTriangular b) (f : n → m) :
    (M.submatrix f f).BlockStrictTriangular (b ∘ f) := fun _ _ hij => h hij
protected theorem map [Zero S] {F : Type*} [FunLike F R S] [ZeroHomClass F R S]
    (h : M.BlockStrictTriangular b) (f : F) : (M.map f).BlockStrictTriangular b :=
  fun _ _ hij => by rw [map_apply, h hij, map_zero]
protected theorem smul [SMulZeroClass S R] (h : M.BlockStrictTriangular b) (a : S) :
    (a • M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [smul_apply, h hij, smul_zero]
end
protected theorem add [Preorder α] [AddZeroClass R] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M + N).BlockStrictTriangular b :=
  fun _ _ hij => by rw [add_apply, h hij, k hij, add_zero]
protected theorem neg [Preorder α] [NegZeroClass R] (h : M.BlockStrictTriangular b) :
    (-M).BlockStrictTriangular b :=
  fun _ _ hij => by rw [neg_apply, h hij, neg_zero]
protected theorem sub [Preorder α] [SubNegZeroMonoid R] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M - N).BlockStrictTriangular b :=
  fun _ _ hij => by rw [sub_apply, h hij, k hij, sub_eq_add_neg, neg_zero, add_zero]
protected theorem sum {ι : Type*} [Preorder α] [AddCommMonoid R] {s : Finset ι}
    {f : ι → Matrix m m R} (h : ∀ i ∈ s, (f i).BlockStrictTriangular b) :
    (∑ i ∈ s, f i).BlockStrictTriangular b := by
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk hij
section
variable [Fintype m] [NonUnitalNonAssocSemiring R]
theorem mul_of_le [Preorder α] (h : M.BlockStrictTriangular b)
    (k : ∀ ⦃i j⦄, N i j ≠ 0 → b i ≤ b j) :
    (M * N).BlockStrictTriangular b := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  exact hij ((h.lt (left_ne_zero_of_mul hne)).trans_le (k (right_ne_zero_of_mul hne)))
protected theorem mul [Preorder α] (h : M.BlockStrictTriangular b)
    (k : N.BlockStrictTriangular b) : (M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => (k.lt hn).le
theorem mul_blockTriangular [LinearOrder α] (h : M.BlockStrictTriangular b)
    (k : N.BlockTriangular b) : (M * N).BlockStrictTriangular b :=
  h.mul_of_le fun _ _ hn => le_of_not_gt fun hij => hn (k hij)
theorem blockTriangular_mul [LinearOrder α] (h : N.BlockStrictTriangular b)
    (k : M.BlockTriangular b) : (M * N).BlockStrictTriangular b := by
  intro i j hij
  rw [mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_contra hne
  have hm : b i ≤ b l := le_of_not_gt fun hi => left_ne_zero_of_mul hne (k hi)
  exact hij (hm.trans_lt (h.lt (right_ne_zero_of_mul hne)))
end
variable [DecidableEq m] [Preorder α] [Fintype m] [Semiring R]
protected theorem pow (h : M.BlockStrictTriangular b) (k : ℕ) :
    (M ^ (k+1)).BlockStrictTriangular b := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ]; exact ih.mul h
theorem depth_add_length_le {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hne : l.prod i j ≠ 0) :
    blockDepth b i + l.length ≤ blockDepth b j := by
  induction l generalizing i with
  | nil =>
    simp [one_apply] at hne
    obtain ⟨rfl, _⟩ := hne
    simp
  | cons M l ih =>
    rw [List.prod_cons, mul_apply] at hne
    obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hi := blockDepth_lt ((h M List.mem_cons_self).lt (left_ne_zero_of_mul hk))
    have hj := ih (fun N hn => h _ (List.mem_cons_of_mem _ hn)) (right_ne_zero_of_mul hk)
    rw [List.length_cons]
    omega
theorem prod_eq_zero {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockStrictTriangular b) (hlen : Fintype.card m ≤ l.length) : l.prod = 0 := by
  ext i j
  rw [zero_apply]
  by_contra hne
  exact (blockDepth_lt_card b j).not_ge
    (hlen.trans (le_add_self.trans (depth_add_length_le h hne)))
theorem pow_card_eq_zero (h : M.BlockStrictTriangular b) :
    M ^ Fintype.card m = 0 := by
  rw [← List.prod_replicate]
  exact prod_eq_zero (b := b) (by simpa using fun _ => h) (by simp)
theorem isNilpotent (h : M.BlockStrictTriangular b) : IsNilpotent M :=
  ⟨_, h.pow_card_eq_zero⟩
end BlockStrictTriangular
end Strict
section Unit
variable [DecidableEq m] [Preorder α] {b : m → α} {M N : Matrix m m R} {i j : m}
theorem blockUnitriangular_one [Zero R] [One R] :
    BlockUnitriangular (1 : Matrix m m R) b := fun _ _ _ => rfl
theorem blockUnitriangular_iff [AddGroup R] [One R] :
    M.BlockUnitriangular b ↔ (M - 1).BlockStrictTriangular b := by
  simp only [BlockUnitriangular, BlockStrictTriangular, sub_apply, sub_eq_zero]
namespace BlockUnitriangular
theorem sub_one [AddGroup R] [One R] (h : M.BlockUnitriangular b) :
    (M - 1).BlockStrictTriangular b := blockUnitriangular_iff.mp h
section
variable [Zero R] [One R]
protected theorem diag (h : M.BlockUnitriangular b) (i : m) : M i i = 1 := by
  rw [h (lt_irrefl _), one_apply_eq]
theorem eq_zero (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : ¬ b i < b j) : M i j = 0 := by
  rw [h hij, one_apply_ne hne]
theorem lt (h : M.BlockUnitriangular b) (hne : i ≠ j) (hij : M i j ≠ 0) : b i < b j :=
  of_not_not fun hb => hij (h.eq_zero hne hb)
theorem le (h : M.BlockUnitriangular b) (hij : M i j ≠ 0) : b i ≤ b j := by
  rcases eq_or_ne i j with rfl|hne
  · exact le_rfl
  exact (h.lt hne hij).le
theorem mk (hd : ∀ i, M i i = 1) (hlt : ∀ ⦃i j⦄, i ≠ j → M i j ≠ 0 → b i < b j) :
    M.BlockUnitriangular b := by
  intro i j hij
  rw [one_apply]
  split_ifs with hij'
  · subst j; exact hd _
  · exact of_not_not fun h => hij (hlt hij' h)
theorem blockTriangular (h : M.BlockUnitriangular b) : M.BlockTriangular b :=
  fun _ _ hij => h.eq_zero (fun e => hij.ne' (congrArg b e)) hij.not_gt
theorem mono [Preorder β] {c : m → β} (h : M.BlockUnitriangular b)
    (hc : ∀ ⦃i j⦄, b i < b j → c i < c j) : M.BlockUnitriangular c :=
  fun _ _ hij => h fun h' => hij (hc h')
protected theorem transpose (h : M.BlockUnitriangular b) :
    M.transpose.BlockUnitriangular (OrderDual.toDual ∘ b) :=
  mk h.diag fun _ _ hne hij => h.lt hne.symm hij
protected theorem submatrix [DecidableEq n] (h : M.BlockUnitriangular b)
    {f : n → m} (hf : Function.Injective f) :
    (M.submatrix f f).BlockUnitriangular (b ∘ f) :=
  mk (fun _ => h.diag _) fun _ _ hne hij => h.lt (hf.ne hne) hij
protected theorem map [Zero S] [One S] {F : Type*} [FunLike F R S]
    [ZeroHomClass F R S] [OneHomClass F R S]
    (h : M.BlockUnitriangular b) (f : F) : (M.map f).BlockUnitriangular b := by
  intro i j hij
  rw [map_apply, h hij, one_apply, one_apply]
  split <;> simp
protected theorem fromBlocks [DecidableEq n] {c : n → α} {P : Matrix n n R}
    (h : M.BlockUnitriangular b) (k : P.BlockUnitriangular c) :
    (M.fromBlocks 0 0 P).BlockUnitriangular (Sum.elim b c) := by
  rintro (i|i) (j|j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
  · simp [h hij, one_apply]
  · simp
  · simp
  · simp [k hij, one_apply]
end
open scoped Kronecker in
protected theorem kronecker [DecidableEq n] [Preorder β] [MulZeroOneClass R]
    {c : n → β} {P : Matrix n n R}
    (h : M.BlockUnitriangular b) (k : P.BlockUnitriangular c) :
    (M ⊗ₖ P).BlockUnitriangular (Prod.map b c) := by
  refine mk (by simp [kroneckerMap_apply, h.diag, k.diag]) ?_
  rintro ⟨i,j⟩ ⟨l,p⟩ hne hij
  have hM : M i l ≠ 0 := left_ne_zero_of_mul hij
  have hP : P j p ≠ 0 := right_ne_zero_of_mul hij
  refine lt_of_le_not_ge ⟨h.le hM, k.le hP⟩ fun hle => hne (Prod.ext ?_ ?_)
  · exact of_not_not fun hn => (h.lt hn hM).not_ge hle.1
  · exact of_not_not fun hn => (k.lt hn hP).not_ge hle.2
theorem add [AddZeroClass R] [One R] (h : M.BlockUnitriangular b)
    (k : N.BlockStrictTriangular b) : (M + N).BlockUnitriangular b :=
  fun _ _ hij => by rw [add_apply, h hij, k hij, add_zero]
variable [Fintype m]
protected theorem mul [NonAssocSemiring R] (h : M.BlockUnitriangular b)
    (k : N.BlockUnitriangular b) : (M * N).BlockUnitriangular b := by
  intro i j hij
  rw [mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [h.diag, k hij, one_mul]
  intro l _ hne
  by_contra hn
  exact hij ((h.lt hne.symm (left_ne_zero_of_mul hn)).trans_le (k.le (right_ne_zero_of_mul hn)))
protected theorem pow [Semiring R] (h : M.BlockUnitriangular b) (k : ℕ) :
    (M ^ k).BlockUnitriangular b := by
  induction k with
  | zero => rw [pow_zero]; exact blockUnitriangular_one
  | succ k ih => rw [pow_succ]; exact ih.mul h
protected theorem list_prod [Semiring R] {l : List (Matrix m m R)}
    (h : ∀ M ∈ l, M.BlockUnitriangular b) : l.prod.BlockUnitriangular b := by
  induction l with
  | nil => exact blockUnitriangular_one
  | cons M l ih =>
    simp only [List.forall_mem_cons] at h
    exact h.1.mul (ih h.2)
section
variable [Ring R]
theorem isUnit (h : M.BlockUnitriangular b) : IsUnit M := by
  simpa using h.sub_one.isNilpotent.isUnit_one_add
theorem left_inverse_eq (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N = ∑ i ∈ Finset.range (Fintype.card m + 1), (1 - M) ^ i := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  have he := mul_neg_geom_sum (1 - M) (Fintype.card m + 1)
  rw [sub_sub_cancel, pow_succ, hw.pow_card_eq_zero, zero_mul, sub_zero] at he
  exact left_inv_eq_right_inv k he
theorem left_inverse (h : M.BlockUnitriangular b) (k : N * M = 1) :
    N.BlockUnitriangular b := by
  have hw : (1 - M).BlockStrictTriangular b := by simpa using h.sub_one.neg
  rw [h.left_inverse_eq k, Finset.sum_range_succ', pow_zero, add_comm]
  exact blockUnitriangular_one.add (.sum fun i _ => hw.pow i)
end
variable [CommRing R]
protected theorem det (h : M.BlockUnitriangular b) : M.det = 1 := by
  have h' := h.mono (@blockDepth_lt _ _ _ _ b)
  rw [h'.blockTriangular.det]
  apply Finset.prod_eq_one
  intro a _
  have he : M.toSquareBlock (blockDepth b) a = 1 := by
    ext i j
    have hb : blockDepth b i = blockDepth b j := i.prop.trans j.prop.symm
    change M i j = _
    simp only [h' (not_lt_of_ge hb.ge), one_apply, Subtype.val_inj]
  rw [he, det_one]
theorem inv_mul (h : M.BlockUnitriangular b) : M⁻¹ * M = 1 := nonsing_inv_mul _ (by simp [h.det])
theorem mul_inv (h : M.BlockUnitriangular b) : M * M⁻¹ = 1 := mul_nonsing_inv _ (by simp [h.det])
protected theorem inv (h : M.BlockUnitriangular b) : M⁻¹.BlockUnitriangular b :=
  h.left_inverse h.inv_mul
protected theorem conj [LinearOrder β] {c : m → β} (h : M.BlockUnitriangular c)
    (k : N.BlockTriangular c) (hu : IsUnit N) :
    (N * M * N⁻¹).BlockUnitriangular c := by
  let := hu.invertible
  have hinv := blockTriangular_inv_of_blockTriangular k
  rw [blockUnitriangular_iff]
  simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, mul_inv_of_invertible] using
    (h.sub_one.blockTriangular_mul k).mul_blockTriangular hinv
end BlockUnitriangular
end Unit
end Matrix
end

-- === MOD 228: OAI.NumberTheory.Transcendence.Shared.Matrix.UnitriangularGrowth ===
section
namespace Matrix
variable {R α ι : Type*} [SeminormedRing R] [NormOneClass R]
    [Preorder α] [Fintype ι] [DecidableEq ι]
theorem entry_norm_prod_le (l : List (Matrix ι ι R)) {B : ℝ} (hB : 0 ≤ B)
    {grade : ι → α} (ht : ∀ A ∈ l, BlockUnitriangular A grade)
    (h : ∀ A ∈ l, ∀ i j, ‖A i j‖ ≤ B) (i j : ι) :
    ‖l.prod i j‖ ≤ (1 + l.length * (Fintype.card ι * B)) ^ Fintype.card ι := by
  let D i := blockDepth (OrderDual.toDual ∘ grade) i
  let C := Fintype.card ι * B
  have hC : 0 ≤ C := by unfold C; positivity
  suffices ‖l.prod i j‖ ≤ (1 + l.length * C)^(D i+1) from
    this.trans (pow_le_pow_right₀ (by simp; positivity)
      (blockDepth_lt_card _ i))
  induction l generalizing i with
  | nil =>
    rw [List.prod_nil, one_apply]
    split <;> simp
  | cons A l ih =>
    specialize ih (fun a ha => ht _ (.tail _ ha)) (fun a ha => h _ (.tail _ ha))
    have hA := ht A (.head ..)
    let x := 1 + l.length * C
    have hx : 1 ≤ x := by simp [x]; positivity
    rw [List.prod_cons, show A * l.prod = l.prod + (A - 1) * l.prod by
      rw [Matrix.sub_mul, Matrix.one_mul, add_sub_cancel],
      Matrix.add_apply, List.length_cons, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have hh : ‖((A - 1) * l.prod) i j‖ ≤ C * x^(D i) := by
      have hw (k : ι) : ‖(A - 1) i k * l.prod k j‖ ≤ B * x^(D i) := by
        by_cases he : (A - 1) i k = 0
        · rw [he, zero_mul, norm_zero]
          positivity
        have hlt := hA.sub_one.lt he
        have hd : D k < D i := blockDepth_lt hlt
        rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hlt.ne), sub_zero]
        exact (norm_mul_le ..).trans <|
          mul_le_mul (h A (.head ..) i k)
            ((ih k).trans (pow_le_pow_right₀ hx hd)) (norm_nonneg _) hB
      rw [Matrix.mul_apply]
      simpa [C, mul_assoc] using norm_sum_le_of_le Finset.univ (fun k _ => hw k)
    refine (norm_add_le ..).trans ((add_le_add (ih _) hh).trans ?_)
    rw [pow_succ', pow_succ', ← add_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right hC) _) (by positivity)
end Matrix
end

-- === MOD 229: OAI.NumberTheory.ABC.Transport.BoxDilation ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux
open Matrix (BlockUnitriangular entry_norm_prod_le)
open Decoder OAI.LinearAlgebra Real
public abbrev RM (s : ℕ) := Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ
variable {s : ℕ}
public def dilUT (L : ℝ) : G s ℤ →* G s ℝ :=
  (Unitriangular.scale (exp (-L))).comp (Unitriangular.map (Int.castRingHom ℝ))
public def dil (L : ℝ) : G s ℤ →* RM s where
  toFun g := (dilUT L g).toMatrix
  map_one' := by rw [map_one, Unitriangular.toMatrix_one]
  map_mul' _ _ := by rw [map_mul, Unitriangular.toMatrix_mul]
theorem dil_root (g : G s ℤ) (r : Root s) (L : ℝ) :
    dil L g r.i r.j = exp (-(r.step * L)) * ((Decoder.entry g r : ℤ) : ℝ) := by
  rw [← mul_neg, exp_nat_mul]
  rfl
private theorem dil_tri (g : G s ℤ) (L : ℝ) :
    BlockUnitriangular (dil L g) id := by
  intro i j h
  have h' : j ≤ i := le_of_not_gt h
  rcases h'.eq_or_lt with rfl | hlt
  · rw [Matrix.one_apply_eq]
    exact (dilUT L g).diag_one _
  · rw [Matrix.one_apply_ne hlt.ne']
    exact (dilUT L g).below_diag_zero hlt
public def Bound (A : RM s) (E : ℝ) : Prop :=
  ∀ i j, |A i j| ≤ exp E
variable {A B : RM s} {E F : ℝ}
theorem Bound.mono (h : Bound A E) (hef : E ≤ F) : Bound A F :=
  fun i j => (h i j).trans (exp_le_exp.mpr hef)
theorem Bound.mul (h : Bound A E) (h' : Bound B F) :
    Bound (A * B) (s + E + F) := by
  intro i j
  calc
    _ ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (s + 1), exp E * exp F :=
      Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (h _ _) (h' _ _) (abs_nonneg _) (exp_pos _).le
    _ ≤ exp _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Nat.cast_add, Nat.cast_one, add_assoc, exp_add, exp_add]
      exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)
variable {g : G s ℤ} {L : ℝ}
theorem bound_dil_sub
    (h : ∀ r : Root s, |((Decoder.entry g r : ℤ) : ℝ)| ≤ exp (E + r.step * L)) :
    Bound (dil L g - 1) E := by
  intro i j
  rw [Matrix.sub_apply]
  by_cases hij : i < j
  · rw [Matrix.one_apply_ne hij.ne, sub_zero]
    let r : Root s := ⟨i, j, hij⟩
    change |dil L g r.i r.j| ≤ _
    rw [dil_root, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (h r) (exp_pos _).le).trans ?_
    rw [← exp_add, neg_add_eq_sub, add_sub_cancel_right]
  · rw [dil_tri g L hij, sub_self, abs_zero]
    exact (exp_pos _).le
theorem Bound.of_sub (h : Bound (dil L g - 1) E) (hE : 0 ≤ E) :
    Bound (dil L g) E := by
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · have hd : dil L g i i = 1 := (dilUT L g).diag_one _
    rw [hd, abs_one]
    exact one_le_exp hE
  · simpa only [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero] using h i j
theorem Bound.root_sub {g' : G s ℤ}
    (h : Bound (dil L g - dil L g') E) (r : Root s) :
    |((Decoder.entry g r - Decoder.entry g' r : ℤ) : ℝ)| ≤ exp (E + r.step * L) := by
  rw [Int.cast_sub]
  apply le_of_mul_le_mul_left _ (exp_pos (-(r.step * L)))
  rw [← exp_add, neg_add_eq_sub, add_sub_cancel_right]
  specialize h r.i r.j
  rwa [Matrix.sub_apply, dil_root, dil_root, ← mul_sub, abs_mul, abs_of_pos (exp_pos _)] at h
theorem bound_conj {d : ℝ} (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil L z - 1) (-L + L / 4))
    (hg : Bound (dil L g) (L / 4)) (hi : Bound (dil L g⁻¹) (L / 4)) :
    Bound (dil L (g * z * g⁻¹) - 1) (-d) := by
  have h := ((hg.mul hz).mul hi).mono sc.conj_budget
  rwa [mul_sub, mul_one, sub_mul, ← map_mul, ← map_mul, ← map_mul,
    mul_inv_cancel, map_one] at h
theorem bound_prod {d : ℝ} (sc : Scales s L d)
    (l : List (G s ℤ))
    (hlen : (l.length : ℝ) ≤ exp ((s : ℝ) ^ 2))
    (hh : ∀ x ∈ l, Bound (dil L x) (1 + d)) :
    Bound (dil L l.prod) (L / 4) := by
  let l' := l.map (dil L)
  have tri : ∀ A ∈ l', BlockUnitriangular A id := by
    intro A hA
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hA
    exact dil_tri x L
  have small : ∀ A ∈ l', ∀ i j, ‖A i j‖ ≤ exp (1 + d) := by
    intro A hA
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hA
    exact hh x hx
  rw [map_list_prod]
  intro i j
  refine (entry_norm_prod_le l' (exp_pos _).le tri small i j).trans ?_
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  apply sc.prefix_budget
  simpa only [l', List.length_map] using hlen
open scoped Pointwise
theorem bound_pow {d : ℝ} (sc : Scales s L d)
    {S : Set (G s ℤ)} (hh : ∀ x ∈ S, Bound (dil L x) (1 + d))
    {n : ℕ} (hn : (n : ℝ) ≤ exp ((s : ℝ) ^ 2))
    (hg : g ∈ S ^ n) : Bound (dil L g) (L / 4) := by
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp hg
  apply bound_prod sc _ (by simpa using hn)
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact hh _ (f i).property
end OAI.NumberTheory.ABC.Transport.BoxAux
end
end

-- === MOD 230: OAI.NumberTheory.Transcendence.AGL.Basic ===
section

end

-- === MOD 231: OAI.NumberTheory.Transcendence.AGL.Tile ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
open Matrix
open Function
section Orbit
variable {G X : Type*} [Group G] [MulAction G X]
public def freeOrbitEquiv (h : ∀ x : X, Injective fun g : G => g • x) :
    X ≃ (MulAction.orbitRel.Quotient G X) × G :=
  (Equiv.ofBijective (fun p : (MulAction.orbitRel.Quotient G X) × G => p.2 • p.1.out) (by
    let q := Quotient.mk (MulAction.orbitRel G X)
    have hq (ω : (MulAction.orbitRel.Quotient G X)) (g : G) : q (g • ω.out) = ω :=
      (Quotient.sound (s := MulAction.orbitRel G X) ⟨g, rfl⟩).trans ω.out_eq
    constructor
    · rintro ⟨ω, g⟩ ⟨ω', g'⟩ he
      change g • ω.out = g' • ω'.out at he
      have : ω = ω' := by simpa only [hq] using congrArg q he
      subst ω'
      exact Prod.ext rfl (h ω.out he)
    · intro x
      obtain ⟨g, hg⟩ := Quotient.exact (q x).out_eq.symm
      exact ⟨(q x, g), hg⟩)).symm
variable (h : ∀ x : X, Injective fun g : G => g • x)
theorem freeOrbitEquiv_symm_apply (p : (MulAction.orbitRel.Quotient G X) × G) :
    (freeOrbitEquiv h).symm p = p.2 • p.1.out := rfl
theorem freeOrbitEquiv_smul (g : G) (x : X) :
    freeOrbitEquiv h (g • x) = ((freeOrbitEquiv h x).1, g * (freeOrbitEquiv h x).2) := by
  apply (freeOrbitEquiv h).symm.injective
  rw [Equiv.symm_apply_apply, freeOrbitEquiv_symm_apply, mul_smul, ← freeOrbitEquiv_symm_apply h]
  rw [Equiv.symm_apply_apply]
end Orbit
namespace AGL
open Matrix
variable {ι α R S : Type*}
section Slot
variable [Preorder α]
public def isSlot (b : ι → α) (i : ι) : Option ι → Prop
  | some j => b i < b j
  | none => True
public structure Slot (b : ι → α) where
  i : ι
  j : Option ι
  h : isSlot b i j
variable {b : ι → α}
theorem Slot.ext {r₁ r₂ : Slot b} (hi : r₁.i = r₂.i) (hj : r₁.j = r₂.j) : r₁ = r₂ := by cases r₁; cases r₂; simp_all
theorem Slot.injective : Injective fun r : Slot b => (r.i, r.j) :=
  fun _ _ e => Slot.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
public instance [Finite ι] : Finite (Slot b) := .of_injective _ Slot.injective
public instance [Finite ι] : Fintype (Slot b) := .ofFinite _
theorem Slot.card_le [Fintype ι] (b : ι → α) :
    Fintype.card (Slot b) ≤ Fintype.card ι * (Fintype.card ι + 1) := by
  simpa using Fintype.card_le_of_injective _ (Slot.injective (b := b))
end Slot
variable [Fintype ι] [DecidableEq ι] [Preorder α] [CommRing R] [CommRing S]
public def entry (g : AGL ι R) (i : ι) : Option ι → R
  | some j => g.lin.val i j
  | none => g.offset i
@[simp]  theorem entry_some (g : AGL ι R) (i j : ι) : g.entry i (some j) = g.lin.val i j := rfl
@[simp]  theorem entry_none (g : AGL ι R) (i : ι) : g.entry i none = g.offset i := rfl
theorem ext_entry {f g : AGL ι R} (h : ∀ i j, f.entry i j = g.entry i j) : f = g :=
  AGL.ext (Units.ext (Matrix.ext fun i j => h i j)) (funext fun i => h i none)
theorem entry_map (f : R →+* S) (g : AGL ι R) (i : ι) (j : Option ι) :
    (map f g).entry i j = f (g.entry i j) := by cases j <;> rfl
theorem entry_mul (f g : AGL ι R) (i : ι) (j : Option ι) :
    (f * g).entry i j = (∑ k, f.lin.val i k * g.entry k j) +
      (if j = none then f.offset i else 0) := by
  cases j with
  | none => rw [if_pos rfl]; rfl
  | some _ => rw [if_neg (by simp), add_zero]; exact mul_apply ..
theorem entry_mul_sub (f g : AGL ι R) (i : ι) (j : Option ι) :
    (f * g).entry i j - g.entry i j = (∑ k, (f.lin.val - 1) i k * g.entry k j) +
      (if j = none then f.offset i else 0) := by
  simp [sub_mul, Matrix.one_apply, Finset.sum_sub_distrib, entry_mul, add_sub_right_comm]
variable {b : ι → α}
public def upper (b : ι → α) (R : Type*) [CommRing R] : Subgroup (AGL ι R) where
  carrier := {g | BlockUnitriangular g.lin.val b}
  one_mem' := blockUnitriangular_one
  mul_mem' := BlockUnitriangular.mul
  inv_mem' := fun {g} hg => BlockUnitriangular.left_inverse hg g.lin.inv_mul
theorem mem_upper {g : AGL ι R} : g ∈ upper b R ↔ BlockUnitriangular g.lin.val b := Iff.rfl
theorem shift_mem_upper (b : ι → α) (x : ι → R) : shift x ∈ upper b R := blockUnitriangular_one
theorem map_mem_upper {g : AGL ι R} (f : R →+* S) (hg : g ∈ upper b R) :
    map f g ∈ upper b S := (mem_upper.mp hg).map f
public def mapUpper (b : ι → α) (f : R →+* S) : upper b R →* upper b S :=
  ((map f).comp (upper b R).subtype).codRestrict _ fun g => map_mem_upper f g.2
@[simp]  theorem coe_mapUpper (f : R →+* S) (g : upper b R) :
    (mapUpper b f g : AGL ι S) = map f g := rfl
theorem entry_of_not_isSlot {g : AGL ι R} (hg : g ∈ upper b R) {i : ι} {j : Option ι}
    (h : ¬ isSlot b i j) : g.entry i j = (1 : AGL ι R).entry i j := by
  cases j with
  | some _ => exact mem_upper.mp hg h
  | none => exact (h trivial).elim
theorem bijective_slots :
    Bijective fun g : upper b R => fun s : Slot b => g.val.entry s.i s.j := by
  classical
  constructor
  · intro f g e
    refine Subtype.ext (ext_entry fun i j => ?_)
    by_cases h : isSlot b i j
    · exact congrFun e ⟨i, j, h⟩
    · rw [entry_of_not_isSlot f.2 h, entry_of_not_isSlot g.2 h]
  · intro v
    let M := Matrix.of fun i j : ι =>
      if h : b i < b j then v ⟨i, some j, h⟩ else (1 : Matrix ι ι R) i j
    have hM : BlockUnitriangular M b := fun _ _ h => dif_neg h
    refine ⟨⟨⟨hM.isUnit.unit, fun i => v ⟨i, none, trivial⟩⟩, hM⟩, funext ?_⟩
    rintro ⟨i, _ | j, h⟩
    · rfl
    · exact dif_pos h
public def upperEquiv (b : ι → α) (R : Type*) [CommRing R] :
    upper b R ≃ (Slot b → R) :=
  Equiv.ofBijective _ bijective_slots
theorem upperEquiv_symm_entry (v : Slot b → R) {i : ι} {j : Option ι} (h : isSlot b i j) :
    ((upperEquiv b R).symm v).val.entry i j = v ⟨i, j, h⟩ :=
  congrFun ((upperEquiv b R).apply_symm_apply v) ⟨i, j, h⟩
public structure Tiling (b : ι → α) (V : ℕ) where
  w : ι → ℕ
  dvd (i : ι) : w i ∣ V
namespace Tiling
variable {V : ℕ} (T : Tiling b V)
omit [Fintype ι] [DecidableEq ι] [Preorder α] in
theorem pos [NeZero V] (i : ι) : 0 < T.w i :=
  Nat.pos_of_dvd_of_pos (T.dvd i) (NeZero.pos V)
public def Box (m : ι → ℕ) (g : AGL ι ℤ) : Prop :=
  ∀ ⦃i : ι⦄ ⦃j : Option ι⦄, isSlot b i j →
    m i ≤ g.entry i j ∧ g.entry i j + m i < T.w i
theorem box_zero {g : AGL ι ℤ} : T.Box 0 g ↔
    ∀ ⦃i : ι⦄ ⦃j : Option ι⦄, isSlot b i j → 0 ≤ g.entry i j ∧ g.entry i j < T.w i := by
  simp [Box]
theorem box_mono {g : AGL ι ℤ} {m m' : ι → ℕ} (h : m ≤ m') (hg : T.Box m' g) :
    T.Box m g := by
  intro i j hij
  have := hg hij
  have hm : m i ≤ m' i := h i
  omega
public abbrev Fine := (s : Slot b) → Fin (T.w s.i)
public abbrev Coarse := (s : Slot b) → Fin (V / T.w s.i)
public def fine (x : T.Fine) : upper b ℤ :=
  (upperEquiv b ℤ).symm fun s => (x s).val
theorem fine_entry (x : T.Fine) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.fine x).val.entry i j = (x ⟨i, j, h⟩).val :=
  upperEquiv_symm_entry _ h
theorem fine_box (x : T.Fine) : T.Box 0 (T.fine x) := by
  rw [T.box_zero]
  intro i j h
  rw [T.fine_entry _ h]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (x ⟨i, j, h⟩).isLt⟩
theorem exists_fine (g : upper b ℤ) (hg : T.Box 0 g) : ∃ x, T.fine x = g := by
  rw [T.box_zero] at hg
  let x : T.Fine := fun s => ⟨(g.val.entry s.i s.j).toNat, by have := hg s.h; omega⟩
  refine ⟨x, bijective_slots.1 (funext fun s => ?_)⟩
  exact (T.fine_entry x s.h).trans (Int.toNat_of_nonneg (hg s.h).1)
public def coarse (y : T.Coarse) : upper b (ZMod V) :=
  (upperEquiv b _).symm fun s => (y s).val * (T.w s.i : ZMod V)
theorem coarse_entry (y : T.Coarse) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.coarse y).val.entry i j = (y ⟨i, j, h⟩).val * (T.w i : ZMod V) :=
  upperEquiv_symm_entry _ h
public def combine (p : T.Fine × T.Coarse) : upper b (ZMod V) :=
  mapUpper b (Int.castRingHom _) (T.fine p.1) * (T.coarse p.2)⁻¹
theorem combine_mul_coarse (p : T.Fine × T.Coarse) :
    (T.combine p).val * (T.coarse p.2).val =
      map (Int.castRingHom _) (T.fine p.1) := by
  simp [combine]
theorem digits_unique {w : ℕ} (hw : w ∣ V) {x x' : Fin w} {y y' : Fin (V/w)}
    (h : (x.val : ZMod V) - y.val * w = x'.val - y'.val * w) :
    x = x' ∧ y = y' := by
  have hx : (x.val : ZMod w) = x'.val := by
    simpa only [map_sub, map_mul, map_natCast, ZMod.natCast_self, mul_zero, sub_zero] using
      congrArg (ZMod.castHom hw (ZMod w)) h
  have he : x = x' := Fin.ext (by
    simpa only [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt x'.isLt] using
      congrArg ZMod.val hx)
  subst x'
  rw [sub_right_inj, ← Nat.cast_mul, ← Nat.cast_mul] at h
  have hw0 := x.pos
  have hy (y : Fin (V/w)) : y.val * w < V :=
    ((Nat.mul_lt_mul_right hw0).mpr y.isLt).trans_eq (Nat.div_mul_cancel hw)
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (hy _), ZMod.val_natCast_of_lt (hy _)] at e
  exact ⟨rfl, Fin.ext (Nat.eq_of_mul_eq_mul_right hw0 e)⟩
theorem combine_inj_slot (p p' : T.Fine × T.Coarse)
    (hl : (T.combine p).val.lin = (T.combine p').val.lin)
    (j : Option ι)
    (ho : j = none → (T.combine p).val.offset = (T.combine p').val.offset)
    {i : ι} (hs : isSlot b i j) :
    p.1 ⟨i, j, hs⟩ = p'.1 ⟨i, j, hs⟩ ∧ p.2 ⟨i, j, hs⟩ = p'.2 ⟨i, j, hs⟩ := by
  have wf : WellFounded fun i j => b j < b i := by
    let := Preorder.lift b
    exact wellFounded_gt (α := ι)
  induction i using wf.induction with
  | h i ih =>
    have he : ((T.combine p).val * (T.coarse p.2).val).entry i j - (T.coarse p.2).val.entry i j =
        ((T.combine p').val * (T.coarse p'.2).val).entry i j - (T.coarse p'.2).val.entry i j := by
      rw [entry_mul_sub, entry_mul_sub, hl]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
      · by_cases hk : b i < b k
        · by_cases hkj : isSlot b k j
          · rw [coarse_entry _ _ hkj, coarse_entry _ _ hkj, (ih k hk hkj).2]
          · rw [entry_of_not_isSlot (T.coarse p.2).2 hkj,
              entry_of_not_isSlot (T.coarse p'.2).2 hkj]
        · rw [(mem_upper.mp (T.combine p').2).sub_one hk, zero_mul, zero_mul]
      · split_ifs with hj
        · rw [ho hj]
        · rfl
    apply digits_unique (T.dvd i)
    simpa only [combine_mul_coarse, entry_map, fine_entry _ _ hs,
      coarse_entry _ _ hs, map_natCast] using he
variable [NeZero V]
theorem bijective_combine : Bijective T.combine := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro p p' e
    have h (s : Slot b) : p.1 s = p'.1 s ∧ p.2 s = p'.2 s :=
      T.combine_inj_slot p p' (by rw [e]) s.j (fun _ => by rw [e]) s.h
    exact Prod.ext (funext fun s => (h s).1) (funext fun s => (h s).2)
  · rw [Fintype.card_congr (upperEquiv b (ZMod V)), Fintype.card_prod]
    simp only [Fine, Coarse, Fintype.card_pi, Fintype.card_fin, ← Finset.prod_mul_distrib, ZMod.card]
    exact Finset.prod_congr rfl fun s _ => Nat.mul_div_cancel' (T.dvd _)
public def pairEquiv : upper b (ZMod V) ≃ T.Fine × T.Coarse :=
  (Equiv.ofBijective _ T.bijective_combine).symm
public def parts : AGL ι (ZMod V) ≃ (MulAction.orbitRel.Quotient (upper b (ZMod V)) (AGL ι (ZMod V))) × T.Fine × T.Coarse :=
  (freeOrbitEquiv fun _ _ _ h => Subtype.ext (mul_right_cancel h)).trans
    (Equiv.prodCongr (Equiv.refl _) T.pairEquiv)
theorem parts_symm (t : (MulAction.orbitRel.Quotient (upper b (ZMod V)) (AGL ι (ZMod V))) × T.Fine × T.Coarse) :
    T.parts.symm t = (T.combine t.2).val * t.1.out := rfl
theorem combine_parts_mul {u : AGL ι (ZMod V)} (hu : u ∈ upper b (ZMod V))
    (a : AGL ι (ZMod V)) :
    (T.combine (T.parts (u*a)).2).val = u * (T.combine (T.parts a).2).val := by
  let g : upper b (ZMod V) := ⟨u, hu⟩
  change (T.pairEquiv.symm (T.parts (g • a)).2).val = u * (T.pairEquiv.symm (T.parts a).2).val
  simp only [parts, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
    Equiv.symm_apply_apply]
  exact congrArg (fun p => p.2.val) (freeOrbitEquiv_smul _ g a)
public def tile (a : AGL ι (ZMod V)) : AGL ι ℤ :=
  T.fine (T.parts a).2.1
theorem tile_mem_upper (a : AGL ι (ZMod V)) : T.tile a ∈ upper b ℤ :=
  (T.fine _).2
theorem tile_box (a : AGL ι (ZMod V)) : T.Box 0 (T.tile a) :=
  T.fine_box _
theorem tile_entry (a : AGL ι (ZMod V)) {i : ι} {j : Option ι} (h : isSlot b i j) :
    (T.tile a).entry i j = ((T.parts a).2.1 ⟨i, j, h⟩).val := T.fine_entry _ h
theorem lin_tile_eq {a a' : AGL ι (ZMod V)} (h : a.lin = a'.lin) :
    (T.tile a).lin = (T.tile a').lin := by
  have hl : (T.combine (T.parts a).2).val.lin = (T.combine (T.parts a').2).val.lin := by
    have he : a = shift (a.offset - a'.offset) * a' := AGL.ext (by simp [h]) (by simp)
    rw [he, T.combine_parts_mul (shift_mem_upper ..)]
    simp
  refine Units.ext (Matrix.ext fun i j => ?_)
  change (T.tile a).entry i (some j) = (T.tile a').entry i (some j)
  by_cases hij : isSlot b i (some j)
  · rw [tile_entry _ _ hij, tile_entry _ _ hij, (T.combine_inj_slot _ _ hl _ (by simp) hij).1]
  · rw [entry_of_not_isSlot (T.tile_mem_upper a) hij,
      entry_of_not_isSlot (T.tile_mem_upper a') hij]
theorem tile_mul {a : AGL ι (ZMod V)} {g : AGL ι ℤ}
    (hg : g ∈ upper b ℤ) (hm : T.Box 0 (g * T.tile a)) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a := by
  let p := (T.parts a).2
  let g' : upper b ℤ := ⟨g, hg⟩
  obtain ⟨x, hx⟩ := T.exists_fine (g' * T.fine p.1) hm
  have he : (T.parts (map (Int.castRingHom _) g * a)).2 = (x, p.2) := by
    apply T.bijective_combine.1
    apply Subtype.ext
    rw [T.combine_parts_mul (map_mem_upper _ hg)]
    simp only [combine, hx, map_mul, Subgroup.coe_mul, mul_assoc]
    rfl
  simp only [tile, he, hx]
  rfl
theorem entry_natAbs_tile (a : AGL ι (ZMod V)) (i : ι) (j : Option ι) :
    ((T.tile a).entry i j).natAbs ≤ T.w i := by
  by_cases h : isSlot b i j
  · have := T.box_zero.mp (T.tile_box a) h
    omega
  rw [entry_of_not_isSlot (T.tile_mem_upper a) h]
  apply le_trans (b := 1) _ (T.pos i)
  cases j <;> simp [Matrix.one_apply]
  split <;> simp
public def cost (g : AGL ι ℤ) (i : ι) : ℕ :=
  (∑ k, ((g.lin.val - 1) i k).natAbs * T.w k) + (g.offset i).natAbs
theorem entry_sub_natAbs_le (a : AGL ι (ZMod V)) (g : AGL ι ℤ) (i : ι) (j : Option ι) :
    ((g * T.tile a).entry i j - (T.tile a).entry i j).natAbs ≤ T.cost g i := by
  rw [entry_mul_sub]
  refine (Int.natAbs_add_le ..).trans (add_le_add ?_ ?_)
  · refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (T.entry_natAbs_tile ..)
  · split <;> simp
public def Interior (m : ι → ℕ) (t : ℕ) (a : AGL ι (ZMod V)) : Prop :=
  T.Box (fun i => t * m i) (T.tile a)
theorem interior_mono {m : ι → ℕ} {t t' : ℕ} (ht : t ≤ t') {a : AGL ι (ZMod V)}
    (ha : T.Interior m t' a) : T.Interior m t a :=
  T.box_mono (fun _ => Nat.mul_le_mul_right _ ht) ha
theorem interior_zero (m : ι → ℕ) (a : AGL ι (ZMod V)) : T.Interior m 0 a := by
  simpa only [Interior, zero_mul] using! T.tile_box a
theorem step {g : AGL ι ℤ} {m : ι → ℕ} (hg : g ∈ upper b ℤ) (hm : T.cost g ≤ m)
    {t : ℕ} {a : AGL ι (ZMod V)} (ha : T.Interior m (t+1) a) :
    T.tile (map (Int.castRingHom _) g * a) = g * T.tile a ∧
      T.Interior m t (map (Int.castRingHom _) g * a) := by
  have h : T.Box (fun i => t * m i) (g * T.tile a) := by
    intro i j hij
    have hbound := (T.entry_sub_natAbs_le a g i j).trans (hm i)
    have := ha hij
    simp only [add_mul, one_mul] at this ⊢
    omega
  have he := T.tile_mul hg (T.box_mono (fun _ => Nat.zero_le _) h)
  exact ⟨he, by simpa only [Interior, he]⟩
end Tiling
end AGL
public def Rare {X : Type*} (A : ℕ) (p : X → Prop) : Prop :=
  A * Nat.card (Subtype p) ≤ Nat.card X
namespace Rare
variable {X Y : Type*} {A B : ℕ} {p q : X → Prop}
theorem mono [Finite X] (h : Rare A p) (hq : ∀ x, q x → p x) : Rare A q :=
  (Nat.mul_le_mul_left _ (Nat.card_mono (s := q) (t := p) (Set.toFinite _) (fun _ => hq _))).trans h
theorem weaken (h : Rare A p) (hB : B ≤ A) : Rare B p :=
  (Nat.mul_le_mul_right _ hB).trans h
protected theorem equiv (h : Rare A p) (e : Y ≃ X) : Rare A (fun y => p (e y)) := by
  let e' : {y // p (e y)} ≃ Subtype p := e.subtypeEquiv fun _ => Iff.rfl
  unfold Rare
  rw [Nat.card_congr e', Nat.card_congr e]
  exact h
theorem fst (h : Rare A p) (Y : Type*) : Rare A (fun z : X × Y => p z.1) := by
  let e : {z : X × Y // p z.1} ≃ Subtype p × Y :=
    ⟨fun z => (⟨z.1.1, z.2⟩, z.1.2), fun z => ⟨(z.1.1, z.2), z.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Rare, Nat.card_congr e, Nat.card_prod, Nat.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul_right _ h
theorem snd (h : Rare A p) (Y : Type*) : Rare A (fun z : Y × X => p z.2) :=
  (h.fst Y).equiv (Equiv.prodComm ..)
theorem eval {Z : Y → Type*} {y : Y} {r : Z y → Prop} (h : Rare A r) :
    Rare A (fun f : (y' : Y) → Z y' => r (f y)) := by
  classical
  exact (h.fst _).equiv (Equiv.piSplitAt y Z)
protected theorem «exists» [Finite X] [Fintype Y] {r : Y → X → Prop}
    (h : ∀ y, Rare (A * Fintype.card Y) (r y)) :
    Rare A (fun x => ∃ y, r y x) := by
  let f : (Σ y, Subtype (r y)) → {x // ∃ y, r y x} := fun z => ⟨z.2.1, z.1, z.2.2⟩
  have hf : Surjective f := by rintro ⟨x, y, hy⟩; exact ⟨⟨y, x, hy⟩, rfl⟩
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_surjective f hf)).trans ?_
  rw [Nat.card_sigma]
  cases isEmpty_or_nonempty Y
  · simp
  rw [← mul_le_mul_iff_right₀ (Fintype.card_pos (α := Y)), ← mul_assoc, mul_comm _ A,
    Finset.mul_sum]
  exact Finset.sum_le_card_nsmul _ _ _ (fun y _ => h y)
protected theorem or [Finite X] (hp : Rare (A * 2) p) (hq : Rare (A * 2) q) :
    Rare A (fun x => p x ∨ q x) := by
  simpa using Rare.exists (A := A) (r := fun b : Bool => if b then q else p) (by
    rintro (_ | _) <;> simpa)
theorem fin_lt {n t : ℕ} (h : A * t ≤ n) : Rare A (fun x : Fin n => x.val < t) := by
  let f : {x : Fin n // x.val < t} → Fin t := fun x => ⟨x.1.1, x.2⟩
  have hf : Injective f := fun _ _ e => Subtype.ext (Fin.ext (congrArg (@Fin.val t) e))
  refine (Nat.mul_le_mul_left A (Nat.card_le_card_of_injective f hf)).trans ?_
  simpa
theorem fin_boundary {n t : ℕ} (h : A * 2 * t ≤ n) :
    Rare A (fun x : Fin n => x.val < t ∨ n ≤ x.val + t) :=
  (fin_lt h).or (((fin_lt h).equiv Fin.revPerm).mono fun x hx => by
    change n ≤ x.val + t at hx
    change n - (x.val + 1) < t
    omega)
end Rare
namespace AGL.Tiling
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Preorder α]
  {b : ι → α} {V : ℕ} [NeZero V] (T : Tiling b V)
theorem rare_not_interior {m : ι → ℕ} {t A : ℕ}
    (hm : ∀ i, A * Fintype.card (Slot b) * 2 * (t * m i) ≤ T.w i) :
    Rare A (fun a => ¬ T.Interior m t a) := by
  have h : Rare A (fun f : T.Fine => ∃ s : Slot b,
      (f s).val < t * m s.i ∨ T.w s.i ≤ (f s).val + t * m s.i) :=
    Rare.exists fun s => Rare.eval (Z := fun s : Slot b => Fin (T.w s.i))
      (y := s) (Rare.fin_boundary (hm s.i))
  refine (((h.fst _).snd _).equiv T.parts).mono fun a ha => ?_
  unfold Interior Box at ha
  push_neg at ha
  obtain ⟨i, j, hij, hbad⟩ := ha
  refine ⟨⟨i, j, hij⟩, ?_⟩
  rw [T.tile_entry _ hij] at hbad
  dsimp at *
  omega
open Matrix
public structure Adequate (U H : ℕ) (m : ι → ℕ) : Prop where
  rare : Rare H (fun a => ¬ T.Interior m H a)
  cost_le : ∀ g : AGL ι ℤ, g ∈ upper b ℤ →
    (∀ i j, (g.lin.val i j).natAbs ≤ H) → (∀ i, (g.offset i).natAbs ≤ U * H) → T.cost g ≤ m
public def stride (d C : ℕ) : ℕ :=
  C + C + C + d * (d+1) * 2 * (d+1)
public def exponent (d C : ℕ) : ℕ :=
  stride d C * d
theorem exists_adequate (b : ι → α) (C U : ℕ) {A : ℕ} (hA : 2 ≤ A)
    (hV : U * A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T : Tiling b V, ∃ m, T.Adequate U (A ^ C) m ∧
      (∀ i, T.w i ≤ U * A ^ exponent (Fintype.card ι) C) ∧
      (∀ i, (∀ j, ¬ b j < b i) → T.w i = U * A ^ exponent (Fintype.card ι) C) := by
  let d := Fintype.card ι
  let H := A ^ C
  let B := A ^ stride d C
  have hB : 0 < B := Nat.pow_pos (by omega)
  have he : A ^ exponent (Fintype.card ι) C = B ^ d := pow_mul ..
  rw [he] at hV ⊢
  let k i := d - blockDepth b i
  have hk i : k i ≤ d := Nat.sub_le ..
  let T : Tiling b V := {
    w := fun i => U * B ^ k i
    dvd := fun i => (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (hk i))).trans hV }
  let v i := U * B ^ (k i - 1)
  have hw i : T.w i = v i * B := by
    have hk1 : 1 ≤ k i := Nat.succ_le_of_lt (Nat.sub_pos_of_lt (blockDepth_lt_card b i))
    simp only [T, v, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1]
  let m i := (d+1) * (H * v i)
  refine ⟨T, m, ⟨?_, ?_⟩, fun i => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (hk i)), ?_⟩
  · apply T.rare_not_interior
    intro i
    rw [hw]
    calc
      _ = v i * (H * H * H * (Fintype.card (Slot b) * 2 * (d+1))) := by
        unfold m H
        ac_rfl
      _ ≤ v i * B := by
        simp only [B, stride, pow_add]
        refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Slot.card_le b))).trans
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
  · intro g hg hl ho i
    change T.cost g i ≤ (d+1) * (H * v i)
    rw [add_mul, one_mul]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_card_nsmul _ _ (H * v i) fun j _ => ?_
      by_cases hij : b i < b j
      · rw [Matrix.sub_apply, one_apply_ne (ne_of_apply_ne _ hij.ne), sub_zero]
        have hkij : k j ≤ k i - 1 := by
          have := blockDepth_lt hij
          unfold k
          omega
        exact Nat.mul_le_mul (hl i j) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hkij))
      · rw [(mem_upper.mp hg).sub_one hij]
        simp
    · rw [mul_comm H]
      have hvi : U ≤ v i := Nat.le_mul_of_pos_right _ (Nat.pow_pos hB)
      exact (ho i).trans (Nat.mul_le_mul_right _ hvi)
  · intro i hi
    have he' : blockDepth b i = 0 := by simp [blockDepth, hi]
    simp [T, k, he']
theorem shift_tile (z : ι → ZMod V) (hw : ∀ i, z i ≠ 0 → T.w i = V)
    (a : AGL ι (ZMod V)) :
    ∃ y : ι → ℤ, (∀ i, z i = 0 → y i = 0) ∧ (∀ i, (y i).natAbs ≤ V) ∧
      T.tile (shift z * a) = shift y * T.tile a := by
  let o := (T.tile a).offset
  let y i := if z i = 0 then 0 else ((z i + (o i : ZMod V)).val : ℤ) - o i
  have hm : map (Int.castRingHom _) (shift y) = shift z := by
    rw [map_shift]; congr 1; funext i
    by_cases h : z i = 0 <;> simp [y, h]
  have ho (i : ι) : 0 ≤ o i ∧ o i < T.w i :=
    T.box_zero.mp (T.tile_box a) (j := none) trivial
  have hy (i : ι) : 0 ≤ o i + y i ∧ o i + y i < T.w i := by
    by_cases h : z i = 0
    · simpa [y, h] using ho i
    have := (z i + (o i : ZMod V)).val_lt
    simp only [y, if_neg h, hw i h]
    omega
  refine ⟨y, fun _ h => if_pos h, fun i => ?_, ?_⟩
  · have := Nat.le_of_dvd (NeZero.pos V) (T.dvd i)
    have := ho i; have := hy i; omega
  · rw [← hm]
    apply T.tile_mul (shift_mem_upper ..)
    rw [T.box_zero]
    rintro i (_ | j) hij
    · simpa using hy i
    · simpa using T.box_zero.mp (T.tile_box a) hij
end AGL.Tiling
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ℕ}
theorem int_natAbs_det_bound (M : Matrix ι ι ℤ) (h : ∀ i j, (M i j).natAbs ≤ W) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  rw [det_apply', ← Fintype.card_perm]
  refine (Int.natAbs_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_)
  rw [Int.natAbs_mul, Int.cast_id, Int.units_natAbs, one_mul]
  let f : ℤ →* ℕ := ⟨⟨Int.natAbs, rfl⟩, Int.natAbs_mul⟩
  change f _ ≤ _
  rw [map_prod]
  exact Finset.prod_le_pow_card _ _ _ fun _ _ => h _ _
theorem int_natAbs_inv_mulVec_bound (g : GL ι ℤ) (hg : ∀ i j, (g.val i j).natAbs ≤ W)
    (b : ι → ℤ) (hb : ∀ i, (b i).natAbs ≤ W) (i : ι) :
    ((g⁻¹.val *ᵥ b) i).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  have he : g.val.adjugate = g.val.det • g⁻¹.val := by
    simpa [Matrix.mul_assoc] using congrArg (· * g⁻¹.val) (adjugate_mul g.val)
  have hd : g.val.det.natAbs = 1 := Int.units_natAbs (GeneralLinearGroup.det g)
  have h : ∀ j k, ((g.val.updateCol i b) j k).natAbs ≤ W := by
    intro j k; rw [updateCol_apply]; split
    · exact hb _
    · exact hg _ _
  have := int_natAbs_det_bound _ h
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, he, smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Int.natAbs_mul, hd, one_mul] at this
  exact this
theorem AGL.coord_natAbs_le (hW : 1 ≤ W) (g : AGL ι ℤ)
    (hg : ∀ i j, (g.entry i j).natAbs ≤ W) (r : Coord ι) :
    (g.coord r).natAbs ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι := by
  have hd : 0 < Fintype.card ι := by
    cases r <;> exact Fintype.card_pos_iff.mpr ⟨by assumption⟩
  have h : W ≤ (Fintype.card ι).factorial * W ^ Fintype.card ι :=
    (Nat.le_self_pow hd.ne' _).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  cases r with
  | lin i j => exact (hg i (some j)).trans h
  | offset i => exact (hg i none).trans h
  | linInv i j =>
    simpa [mulVec_single_one] using int_natAbs_inv_mulVec_bound g.lin
      (fun i j => hg i (some j)) (Pi.single j 1) (by
        intro k; by_cases h : k = j <;> simp [h, hW]) i
  | offsetInv i =>
    rw [coord, offset_inv, Pi.neg_apply, Int.natAbs_neg]
    exact int_natAbs_inv_mulVec_bound _ (fun i j => hg i (some j)) _ (fun i => hg i none) i
namespace AGL.Tiling
public def coordExponent (d C : ℕ) : ℕ :=
  d.factorial + exponent d C * d
theorem turnkey {α : Type*} [Preorder α] (b : ι → α) (C : ℕ) {A V : ℕ} [NeZero V]
    (hA : 2 ≤ A) (hV : A ^ exponent (Fintype.card ι) C ∣ V) :
    ∃ T : Tiling b V, ∃ m, T.Adequate 1 (A ^ C) m ∧
      ∀ a r, ((T.tile a).coord r).natAbs ≤ A ^ coordExponent (Fintype.card ι) C := by
  obtain ⟨T, m, hm, hw, _⟩ := exists_adequate b C 1 (V := V) hA (by simpa)
  simp only [one_mul] at hw
  refine ⟨T, m, hm, fun a r =>
    (coord_natAbs_le ?_ (T.tile a) (fun i j => (T.entry_natAbs_tile a i j).trans (hw i)) r).trans ?_⟩
  · exact Nat.one_le_pow _ _ (by omega)
  · rw [coordExponent, pow_add, pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA _))
end AGL.Tiling
end OAI.NumberTheory.Transcendence
end
end

-- === MOD 232: OAI.NumberTheory.ABC.Transport.BoxBoundary ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Box
open Real Decoder BoxAux
variable {s : ℕ} {L d B : ℝ}
theorem root_card_aux (s : ℕ) :
    Fintype.card (Root s) ≤ (s + 1) ^ 2 :=
  (Root.card_le s).trans (by gcongr; omega)
private theorem width_le (hB : 0 ≤ B) (r : Root s) :
    (boxWidth B r : ℝ) ≤ exp (1 + s * B) :=
  (ceil_exp_le (mul_nonneg (Nat.cast_nonneg _) hB)).trans (by
    gcongr
    exact r.step_le)
theorem card_bound (sc : Scales s L d) :
    Real.log (Fintype.card (Box s L)) ≤ 4 * (s : ℝ) ^ 3 * L := by
  have hc : 0 < (Fintype.card (Box s L) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (Real.log_le_iff_le_exp hc).mpr
  rw [Fintype.card_congr equivCoord, Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin]
  have hL := sc.L_nonneg
  calc
    _ ≤ ∏ _r : Root s, exp (1 + s * L) :=
      Finset.prod_le_prod (by intros; positivity) (fun r _ => width_le hL r)
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_univ, ← exp_nat_mul, exp_le_exp]
      exact le_trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast root_card_aux s) (by positivity))
        (budget_card sc.s_ge sc.L_one)
theorem entry_val (g : Box s B) (r : Root s) :
    Decoder.entry g.val r = (g.coord r).val := by
  rw [val, entry_ofEntry]
private theorem val_injective : Function.Injective (val : Box s B → _) := by
  intro x y h
  apply equivCoord.injective
  change x.coord = y.coord
  funext r
  apply Fin.ext
  have he := congrArg (fun g : G s ℤ => Decoder.entry g r) h
  simpa [entry_val] using he
theorem coord_lt (g : Box s B) (r : Root s) :
    ((g.coord r).val : ℝ) < exp (r.step * B) :=
  Nat.lt_ceil.mp (g.coord r).isLt
private theorem val_exists (g : G s ℤ)
    (h : ∀ r, 0 ≤ Decoder.entry g r ∧ Decoder.entry g r < boxWidth B r) :
    ∃ x : Box s B, x.val = g := by
  let x : Box s B := ⟨fun r => ⟨(Decoder.entry g r).toNat, by have := h r; omega⟩⟩
  refine ⟨x, entry_ext ?_⟩
  intro r
  rw [entry_val]
  exact Int.toNat_of_nonneg (h r).1
theorem bound_box_sub (x : Box s L) (h : L ≤ B) :
    Bound (dil B x.val - 1) (L - B) := by
  apply bound_dil_sub
  intro r
  rw [entry_val, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  apply (coord_lt x r).le.trans
  have hr : (1 : ℝ) ≤ r.step := by exact_mod_cast r.step_pos
  apply exp_le_exp.mpr
  nlinarith only [hr, h]
private theorem bound_box (x : Box s B) :
    Bound (dil B x.val) 0 := by
  have h := bound_box_sub x le_rfl
  rw [sub_self] at h
  exact h.of_sub le_rfl
private def margin (B d : ℝ) (r : Root s) : ℕ :=
  ⌊exp (s - d + r.step * B)⌋₊
private def boundary (d : ℝ) (x : Box s B) : Prop :=
  ∃ r, (x.coord r).val < margin B d r ∨
    boxWidth B r ≤ (x.coord r).val + margin B d r
open OAI.NumberTheory.Transcendence in
private theorem rare_boundary (sc : Scales s L d) :
    Rare ⌈exp (d / 2)⌉₊ (fun x : Box s B => boundary d x) := by
  let A := ⌈exp (d / 2)⌉₊
  have h (r : Root s) :
      A * Fintype.card (Root s) * 2 * margin B d r ≤ boxWidth B r := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ ≤ A * ((s : ℝ) + 1) ^ 2 * 2 * exp (s - d + r.step * B) := by
        gcongr
        · exact_mod_cast root_card_aux s
        · exact Nat.floor_le (exp_pos _).le
      _ ≤ _ := le_trans (sc.boundary_budget _) (Nat.le_ceil _)
  have hall : Rare A (fun f : (r : Root s) → Fin (boxWidth B r) =>
      ∃ r, (f r).val < margin B d r ∨ boxWidth B r ≤ (f r).val + margin B d r) :=
    Rare.exists fun r => Rare.eval (Z := fun r => Fin (boxWidth B r)) (y := r)
      (Rare.fin_boundary (h r))
  exact hall.equiv equivCoord
private theorem boundary_card (sc : Scales s L d) :
    (Nat.card {x : Box s B // boundary d x} : ℝ) ≤
      exp (-(d / 2)) * Fintype.card (Box s B) := by
  apply le_of_mul_le_mul_left _ (exp_pos (d / 2))
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul,
    ← Nat.card_eq_fintype_card]
  exact le_trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    (by rw [← Nat.cast_mul, Nat.cast_le]; exact rare_boundary sc)
private theorem match_of_displacement (sc : Scales s L d)
    {f : Box s B → G s ℤ}
    (hi : Function.Injective f)
    (hf : ∀ x, Bound (dil B (f x) - dil B x.val) (s - d)) :
    Match f val (exp (-(d / 2))) := by
  apply Match.of_partial hi _ (boundary_card sc)
  intro x hx
  apply val_exists
  intro r
  have near : (Decoder.entry (f x) r - Decoder.entry x.val r).natAbs ≤ margin B d r := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact (hf x).root_sub r
  rw [entry_val] at near
  unfold boundary at hx
  push_neg at hx
  specialize hx r
  omega
theorem match_left (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil B z - 1) (-d)) :
    Match (fun x : Box s B => z * x.val) val (exp (-(d / 2))) := by
  apply match_of_displacement sc
  · exact (mul_right_injective z).comp val_injective
  intro x
  rw [map_mul, ← sub_one_mul, sub_eq_add_neg (s : ℝ)]
  simpa only [add_zero] using hz.mul (bound_box x)
theorem match_right (sc : Scales s L d) {z : G s ℤ}
    (hz : Bound (dil B z - 1) (-d)) :
    Match (fun x : Box s B => x.val * z) val (exp (-(d / 2))) := by
  apply match_of_displacement sc
  · exact (mul_left_injective z).comp val_injective
  intro x
  rw [map_mul, ← mul_sub_one, sub_eq_add_neg (s : ℝ)]
  simpa only [add_zero] using (bound_box x).mul hz
end OAI.NumberTheory.ABC.Transport.Box
end
end

-- === MOD 233: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.GridEnvelope ===
section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open Real OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport BoxAux OAI.LinearAlgebra
variable {d : ℕ} {L T : ℝ}
private theorem envelope (hd : 1000 ≤ d) (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    {z : G d ℤ} (hz : ∀ e : Root d, |(entry (R := ℤ) z e : ℝ)| ≤ exp (T/2)) :
    Match (fun x : Box d T ↦ x.val) (fun x ↦ x.val * z) (slack d L) := by
  have sc := Scales.of_ge hd hL
  have hT0 : 0 ≤ T := sc.L_nonneg.trans hT
  have small : Bound (dil T z - 1) (-(L / (8 * d))) := by
    refine bound_dil_sub fun e ↦ (hz e).trans <| exp_le_exp.mpr ?_
    have hw : (1 : ℝ) ≤ e.step := by exact_mod_cast e.step_pos
    linarith only [le_mul_of_one_le_left hT0 hw, hT, sc.large_gap, sc.d_nonneg]
  obtain ⟨p, hp⟩ := (Box.match_right sc small).symm
  refine ⟨p, hp.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))⟩
  linear_combination (3 / 8) * sc.d_nonneg
open MvPolynomial AlgebraicTransport.Hermite
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
theorem Parameters.absorb {r s D : ℕ} {a W : ℝ} (p : Parameters r d a L)
    (J : JetIndex s r d) (hd : 1000 ≤ d) (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    (hW : 1 ≤ W) (range : p.radius * W ≤ T / 2)
    (hs : s ≤ D) (pos : 1 ≤ D) (sq : (D : ℝ)^2 ≤ W)
    {f : MvPolynomial (Fin r) ℤ} (deg : f.totalDegree ≤ D) (size : ‖f‖ ≤ exp W)
    (R : Type) [CommRing R]
    (c : Color r (nodes p.σ D) p.M) (j : Node r (nodes p.σ D)) :
    Match (box R d T) (fun x ↦ box R d T x * J.motion (paint f c) (point R j)) (slack d L) := by
  have small := J.palette_bound p.slope_nonneg (p.nodes_le pos) hW hs pos sq deg size c j
  have source := envelope hd hL hT fun e ↦ (small e).trans (exp_le_exp.mpr range)
  have cast : Int.castRingHom R ∘ point ℤ j = point R j := by
    ext; simp [point]
  unfold box
  simpa only [map_mul, J.map_motion, cast]
    using source.map (Unitriangular.map (Int.castRingHom R))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end
end
end

-- === MOD 234: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
open Matrix NumberField
variable {ι κ τ K : Type} [Field K]
variable [Fintype κ] {R : Matrix ι κ (𝓞 K)} {h k : ℝ}
theorem mono (hR : RowCost K R h) (hh : h ≤ k) : RowCost K R k :=
  fun v i => (hR v i).trans (Real.exp_le_exp.mpr hh)
theorem entry_le (hR : RowCost K R h) (v : InfinitePlace K) (i : ι) (j : κ) :
    v (R i j) ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => apply_nonneg v (R i x : K))
    (Finset.mem_univ j)).trans (hR v i)
theorem one [DecidableEq κ] : RowCost K (1 : Matrix κ κ (𝓞 K)) 0 := by
  intro v i
  simp [one_apply, apply_ite]
theorem submatrix {σ : Type} [Fintype σ] (hR : RowCost K R h)
    (f : τ → ι) (g : σ ≃ κ) : RowCost K (R.submatrix f g) h := by
  intro v t
  exact le_trans (g.sum_comp (fun j => v (R (f t) j))).le (hR v (f t))
theorem blockDiagonal [Fintype τ] [DecidableEq τ] {Q : τ → Matrix ι κ (𝓞 K)}
    (hQ : ∀ t, RowCost K (Q t) h) : RowCost K (blockDiagonal Q) h := by
  rintro v ⟨i, t⟩
  simpa [Fintype.sum_prod_type, blockDiagonal_apply, apply_ite] using hQ t v i
theorem mul [Fintype τ] {S : Matrix κ τ (𝓞 K)}
    (hR : RowCost K R h) (hS : RowCost K S k) : RowCost K (R * S) (h + k) := by
  intro v i
  calc
    _ ≤ ∑ t, ∑ j, v (R i j) * v (S j t) := by
      simp only [mul_apply, map_sum, _root_.map_mul (algebraMap (𝓞 K) K), ← _root_.map_mul v]
      exact Finset.sum_le_sum fun _ _ => v.1.sum_le _ _
    _ ≤ ∑ j, v (R i j) * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS v j) (apply_nonneg _ _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR v i) (Real.exp_pos _).le
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
end

-- === MOD 235: OAI.NumberTheory.ABC.Transport.Matrix ===
section
namespace OAI.NumberTheory.ABC.Transport
open Matrix
open scoped Kronecker
variable {ι κ τ V B K : Type}
section Discrepancy
variable [CommRing K]
theorem discrepancy_apply (x y : ι → Matrix V B K) (R : Matrix ι ι K)
    (i : ι × V) (j : ι × B) :
    discrepancy x y R i j =
      R i.1 j.1 * (x j.1 i.2 j.2 - y i.1 i.2 j.2) := rfl
theorem discrepancy_mul [Fintype ι] [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B]
    (x y z : ι → Matrix V B K) (R S : Matrix ι ι K) :
    discrepancy x z (S * R) =
      (S ⊗ₖ (1 : Matrix V V K)) * discrepancy x y R +
      discrepancy y z S * (R ⊗ₖ (1 : Matrix B B K)) := by
  ext ⟨i, v⟩ ⟨j, b⟩
  simp only [discrepancy_apply, mul_apply, Matrix.add_apply, Fintype.sum_prod_type,
    Finset.sum_mul, kroneckerMap_apply, one_apply, mul_ite, ite_mul, zero_mul,
    mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem discrepancy_blockDiagonal [DecidableEq κ]
    (x y : ι × κ → Matrix V B K) (R : κ → Matrix ι ι K) :
    discrepancy x y (blockDiagonal R) =
      (blockDiagonal fun k =>
        discrepancy (fun i => x (i, k)) (fun i => y (i, k)) (R k)).submatrix
          (fun u => ((u.1.1, u.2), u.1.2)) (fun u => ((u.1.1, u.2), u.1.2)) := by
  ext ⟨⟨i, k⟩, v⟩ ⟨⟨j, l⟩, b⟩
  simp only [submatrix_apply, blockDiagonal_apply, discrepancy_apply]
  by_cases h : k = l
  · subst l
    simp only [ite_true]
  · rw [if_neg h, if_neg h, zero_mul]
end Discrepancy
section Reduction
variable (p : ℕ)
theorem red_apply (R : Matrix ι κ ℤ) (i : ι) (k : κ) :
    red p R i k = R i k := rfl
theorem red_one [DecidableEq ι] : red p (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)
theorem red_mul [Fintype κ] (R : Matrix ι κ ℤ) (S : Matrix κ τ ℤ) :
    red p (R * S) = red p R * red p S :=
  Matrix.map_mul
theorem red_blockDiagonal [DecidableEq κ] (R : κ → Matrix ι τ ℤ) :
    red p (blockDiagonal R) = blockDiagonal (fun k => red p (R k)) :=
  blockDiagonal_map _ _ (_root_.map_zero _)
end Reduction
namespace RowCost
variable [Fintype κ] {R : Matrix ι κ ℤ} {h k : ℝ}
theorem mono (hR : RowCost R h) (hh : h ≤ k) : RowCost R k :=
  fun i => (hR i).trans (Real.exp_le_exp.mpr hh)
theorem entry_le (hR : RowCost R h) (i : ι) (j : κ) :
    |(R i j : ℝ)| ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => abs_nonneg (R i x : ℝ)) (Finset.mem_univ j)).trans (hR i)
theorem one [DecidableEq κ] : RowCost (1 : Matrix κ κ ℤ) 0 := by
  intro i
  simp [one_apply, apply_ite]
theorem submatrix {σ : Type} [Fintype σ] (hR : RowCost R h)
    (f : τ → ι) (g : σ ≃ κ) : RowCost (R.submatrix f g) h := by
  intro t
  exact le_trans (g.sum_comp (fun j => |(R (f t) j : ℝ)|)).le (hR (f t))
theorem blockDiagonal [Fintype τ] [DecidableEq τ] {Q : τ → Matrix ι κ ℤ}
    (hQ : ∀ t, RowCost (Q t) h) : RowCost (blockDiagonal Q) h := by
  rintro ⟨i, t⟩
  simpa [Fintype.sum_prod_type, blockDiagonal_apply, apply_ite] using hQ t i
theorem mul [Fintype τ] {S : Matrix κ τ ℤ}
    (hR : RowCost R h) (hS : RowCost S k) : RowCost (R * S) (h + k) := by
  intro i
  calc
    _ ≤ ∑ t, ∑ j, |(R i j : ℝ)| * |(S j t : ℝ)| := by
      simp only [mul_apply, Int.cast_sum, Int.cast_mul, ← abs_mul]
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(R i j : ℝ)| * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR i) (Real.exp_pos _).le
end RowCost
end OAI.NumberTheory.ABC.Transport
end

-- === MOD 236: OAI.NumberTheory.Transcendence.MatrixApprox.Basic ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}
section rank
variable [Field K] [Fintype n]
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
namespace LowRank
theorem mono (h : LowRank r A) (hrs : r ≤ s) : LowRank s A := le_trans h hrs
theorem nonneg (h : LowRank r A) : 0 ≤ r := le_trans (Nat.cast_nonneg _) h
theorem zero : LowRank 0 (0 : Matrix m n K) := by simp [LowRank]
theorem eq_zero (h : LowRank 0 A) : A = 0 := by
  classical
  have he : A.rank = 0 := by simpa [LowRank] using h
  have hf : A.mulVecLin = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp he)
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  exact DFunLike.congr_fun hf _
theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width
theorem height [Fintype m] (A : Matrix m n K) : LowRank (Fintype.card m) A :=
  Nat.cast_le.mpr A.rank_le_card_height
theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')
theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h
theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h
theorem mul [Fintype p] (A : Matrix m p K) (B : Matrix p n K) :
    LowRank (Fintype.card p) (A * B) :=
  (width A).mul_right B
theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))
theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)
theorem sub (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A-B) := by
  rw [sub_eq_add_neg]; exact h.add h'.neg
theorem transpose [Fintype m] (h : LowRank r A) : LowRank r Aᵀ := by
  simpa only [LowRank, rank_transpose] using h
theorem submatrix [Fintype q] (h : LowRank r A) (f : p → m) (g : q → n) :
    LowRank r (A.submatrix f g) :=
  (Nat.cast_le.mpr (A.rank_submatrix_le f g)).trans h
theorem reindex [Fintype q] (h : LowRank r A) (f : m ≃ p) (g : n ≃ q) :
    LowRank r (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, LowRank (r i) (A i)) :
    LowRank (∑ i ∈ T, r i) (∑ i ∈ T, A i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem sum [Fintype ι] {A : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, LowRank (r i) (A i)) :
    LowRank (∑ i, r i) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem vecMulVec (u : m → K) (v : n → K) : LowRank 1 (vecMulVec u v) := by
  simpa only [LowRank, Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr (rank_vecMulVec_le u v)
theorem mul_sub_mul [Fintype p] {B B' : Matrix n p K}
    (h : LowRank r (A-A')) (h' : LowRank s (B-B')) :
    LowRank (r+s) (A*B - A'*B') := by
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    (h.mul_right B).add (h'.mul_left A')
theorem of_cols (P : n → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P j → A i j = 0) :
    LowRank (Fintype.card {j // P j}) A := by
  classical
  let V : Matrix {j // P j} n K := Matrix.of fun j k => if j.val = k then 1 else 0
  suffices A.submatrix id Subtype.val * V = A from this ▸ mul _ V
  ext i k
  erw [Matrix.mul_apply]
  simp only [V, submatrix_apply, id_eq, of_apply]
  by_cases hk : P k
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : {j // P j})]
    · simp
    · intro j _ hj
      rw [if_neg (fun he => hj (Subtype.ext he)), mul_zero]
    · simp
  · rw [h i k hk, Finset.sum_eq_zero]
    intro j _
    rw [if_neg (fun he : j.val = k => hk (he ▸ j.2)), mul_zero]
theorem of_rows [Fintype m] (P : m → Prop) [DecidablePred P]
    (h : ∀ i j, ¬P i → A i j = 0) :
    LowRank (Fintype.card {i // P i}) A := by
  simpa using (of_cols (A:=Aᵀ) P (fun i j => h j i)).transpose
end LowRank
end rank
section small
variable [NormedField K]
theorem norm_mul_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x*y‖ ≤ exp (a+b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le
theorem norm_add_le_exp {x y : K} (hx : ‖x‖ ≤ exp a) (hy : ‖y‖ ≤ exp b) :
    ‖x+y‖ ≤ exp (max a b + 1) := by
  rw [Real.exp_add]
  calc
    _ ≤ ‖x‖ + ‖y‖ := norm_add_le _ _
    _ ≤ exp (max a b) + exp (max a b) :=
      add_le_add (hx.trans (Real.exp_le_exp.mpr (le_max_left ..)))
        (hy.trans (Real.exp_le_exp.mpr (le_max_right ..)))
    _ ≤ _ := by
      simpa only [mul_add, mul_one] using
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos (max a b)).le
theorem norm_finset_sum_le_exp {T : Finset ι} {f : ι → K}
    (h : ∀ i ∈ T, ‖f i‖ ≤ exp a) :
    ‖∑ i ∈ T, f i‖ ≤ exp (a + log T.card) := by
  refine (norm_sum_le_of_le T h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases (Nat.cast_nonneg (α:=ℝ) T.card).eq_or_lt with he|hp
  · rw [← he, zero_mul]
    exact (Real.exp_pos _).le
  · rw [Real.exp_add, Real.exp_log hp, mul_comm]
theorem norm_sum_le_exp [Fintype ι] {f : ι → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    ‖∑ i, f i‖ ≤ exp (a + log (Fintype.card ι)) :=
  norm_finset_sum_le_exp (fun i _ => h i)
namespace MatSmall
theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)
theorem zero : MatSmall a (0 : Matrix m n K) := by
  intro i j; simpa using (Real.exp_pos a).le
theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j
theorem add (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)
theorem sub (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A-B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem smul (h : MatSmall a A) {c : K} (h' : ‖c‖ ≤ exp b) :
    MatSmall (b+a) (c • A) :=
  fun i j => norm_mul_le_exp h' (h i j)
theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; erw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))
theorem transpose (h : MatSmall a A) : MatSmall a Aᵀ := fun i j => h j i
theorem submatrix (h : MatSmall a A) (f : p → m) (g : q → n) :
    MatSmall a (A.submatrix f g) :=
  fun i j => h (f i) (g j)
theorem reindex (h : MatSmall a A) (f : m ≃ p) (g : n ≃ q) :
    MatSmall a (reindex f g A) := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A : ι → Matrix m n K}
    (h : ∀ i ∈ T, MatSmall a (A i)) :
    MatSmall (a + log T.card) (∑ i ∈ T, A i) := by
  intro i j; rw [Matrix.sum_apply]
  exact norm_finset_sum_le_exp (fun k hk => h k hk i j)
theorem sum [Fintype ι] {A : ι → Matrix m n K} (h : ∀ i, MatSmall a (A i)) :
    MatSmall (a + log (Fintype.card ι)) (∑ i, A i) :=
  finset_sum (fun i _ => h i)
theorem diagonal [DecidableEq m] {f : m → K} (h : ∀ i, ‖f i‖ ≤ exp a) :
    MatSmall a (diagonal f) := by
  intro i j
  rw [diagonal_apply]
  split
  · exact h _
  · simpa using (Real.exp_pos a).le
theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp
end MatSmall
end small
section near
variable [NormedField K] [Fintype n]
theorem MatSmall.near (h : MatSmall a (A-B)) : Near 0 a A B :=
  ⟨0, LowRank.zero, by simpa⟩
theorem LowRank.near (h : LowRank r (A-B)) (a : ℝ) : Near r a A B :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩
namespace Near
theorem mono (h : Near r a A B) (hrs : r ≤ s) (hab : a ≤ b) : Near s b A B := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨X, hX.mono hrs, e.mono hab⟩
theorem nonneg (h : Near r a A B) : 0 ≤ r := by
  obtain ⟨_, hX, _⟩ := h
  exact hX.nonneg
theorem refl (a : ℝ) (A : Matrix m n K) : Near 0 a A A :=
  MatSmall.near (by rw [sub_self]; exact MatSmall.zero)
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩
theorem small (h : Near 0 a A B) : MatSmall a (A-B) := by
  obtain ⟨X, hX, e⟩ := h
  simpa [hX.eq_zero] using e
theorem of_corrected {C : Matrix m n K} (e : MatSmall a (A-C)) (h : LowRank r (C-B)) :
    Near r a A B := ⟨_, h, by simpa⟩
theorem corrected (h : Near r a A B) :
    ∃ C, MatSmall a (A-C) ∧ LowRank r (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨B+X, by rwa [← sub_sub], by simpa⟩
theorem corrected' (h : Near r a A B) :
    ∃ C, LowRank r (A-C) ∧ MatSmall a (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨A-X, by simpa, by rwa [sub_right_comm]⟩
theorem trans (h : Near r a A B) (h' : Near s b B B') :
    Near (r+s) (max a b + 1) A B' := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A-B'-(X+Y) = (A-B-X)+(B-B'-Y) by abel]
  exact e.add f
theorem trans_lowRank (h : Near r a A B) (h' : LowRank s (B-B')) :
    Near (r+s) a A B' := by
  obtain ⟨C, e, hC⟩ := h.corrected
  exact of_corrected e (by simpa using hC.add h')
theorem neg (h : Near r a A A') : Near r a (-A) (-A') := by
  obtain ⟨X, hX, e⟩ := h.symm
  exact ⟨X, hX, by rw [show -A - -A' = A'-A by abel]; exact e⟩
theorem add (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A+B) (A'+B') := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A+B-(A'+B')-(X+Y) = (A-A'-X)+(B-B'-Y) by abel]
  exact e.add f
theorem sub (h : Near r a A A') (h' : Near s b B B') :
    Near (r+s) (max a b + 1) (A-B) (A'-B') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg
theorem smul (h : Near r a A A') {c : K} (h' : ‖c‖ ≤ exp b) :
    Near r (b+a) (c • A) (c • A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.smul c, by simpa only [smul_sub] using e.smul h'⟩
theorem transpose [Fintype m] (h : Near r a A A') : Near r a Aᵀ A'ᵀ := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.transpose, by simpa using e.transpose⟩
theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩
theorem reindex [Fintype q] (h : Near r a A A') (f : m ≃ p) (g : n ≃ q) :
    Near r a (reindex f g A) (reindex f g A') := h.submatrix _ _
theorem finset_sum {T : Finset ι} {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i ∈ T, Near (r i) a (A i) (B i)) :
    Near (∑ i ∈ T, r i) (a + log T.card) (∑ i ∈ T, A i) (∑ i ∈ T, B i) := by
  unfold Near at h
  choose! X hX e using h
  exact ⟨_, LowRank.finset_sum hX, by
    simpa only [Finset.sum_sub_distrib] using MatSmall.finset_sum e⟩
theorem sum [Fintype ι] {A B : ι → Matrix m n K} {r : ι → ℝ}
    (h : ∀ i, Near (r i) a (A i) (B i)) :
    Near (∑ i, r i) (a + log (Fintype.card ι)) (∑ i, A i) (∑ i, B i) :=
  finset_sum (fun i _ => h i)
theorem mul_right [Fintype p] {B : Matrix n p K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (a+b + log (Fintype.card n)) (A*B) (A'*B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right B, by simpa only [Matrix.sub_mul] using e.mul hB⟩
theorem mul_left [Fintype m] {B : Matrix p m K} (h : Near r a A A') (hB : MatSmall b B) :
    Near r (b+a + log (Fintype.card m)) (B*A) (B*A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left B, by simpa only [Matrix.mul_sub] using hB.mul e⟩
variable [Fintype p] {B B' : Matrix n p K} {e f : ℝ}
theorem mul_cross (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A') (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (a+f) + log (Fintype.card n) + 1) (A*B) (A'*B') := by
  rw [← max_add_add_right]
  exact (h.mul_right hB).trans (h'.mul_left hA)
theorem error_arithmetic (a b e f d : ℝ) :
    max (e+b+d) (max a e + 1 + f + d) + 1 ≤
      max (e+b) (max (a+f) (e+f)) + d + 2 := by
  rw [max_add_add_right a e f]
  rw [← max_add_add_right _ _ 1]
  exact max_le (by linarith [le_max_left (e+b) (max a e + f)])
    (by linarith [le_max_right (e+b) (max a e + f)])
theorem mul (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (max (a+f) (e+f)) + log (Fintype.card n) + 2) (A*B) (A'*B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.mul_sub_mul rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.mul hB).add (hCs.mul hD)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (error_arithmetic ..)
theorem mul_precision {c : ℝ} (h : Near r (a-c) A A') (h' : Near s (b-c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near (r+s) (a+b + log (Fintype.card n) + 2 - c) (A*B) (A'*B') := by
  refine (h.mul h' hA hB).mono le_rfl ?_
  rw [max_eq_left (show a-c+(b-c) ≤ a+(b-c) by linarith),
      max_eq_left (show a+(b-c) ≤ a-c+b by linarith)]
  linarith
end Near
end near
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end

-- === MOD 237: OAI.NumberTheory.Transcendence.MatrixApprox.Factor ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open Real (exp log)
variable {m n p q K : Type*} {A : Matrix m n K}
section basisMap
section
variable (K) [Zero K] [One K]
open Classical in
public def basisMap (f : n → m) : Matrix m n K := (1 : Matrix m m K).submatrix id f
theorem basisMap_apply [DecidableEq m] (f : n → m) (i j) :
    basisMap K f i j = if i = f j then 1 else 0 := by
  simp only [basisMap, submatrix_apply, one_apply, id_eq]
  congr
@[simp]
theorem basisMap_id [DecidableEq m] :
    basisMap K (id : m → m) = 1 := by
  ext; rw [basisMap_apply, one_apply]; rfl
theorem basisMap_transpose (e : m ≃ n) :
    (basisMap K e)ᵀ = basisMap K e.symm := by
  classical
  ext i j
  rw [transpose_apply, basisMap_apply, basisMap_apply]
  simp only [eq_comm (a := j), e.eq_symm_apply]
theorem basisMap_map {L : Type*} [Zero L] [One L]
    {F : Type*} [FunLike F K L] [ZeroHomClass F K L] [OneHomClass F K L]
    (f : n → m) (σ : F) :
    (basisMap K f).map σ = basisMap L f := by
  classical
  ext
  rw [map_apply, basisMap_apply, basisMap_apply, apply_ite σ, map_one, map_zero]
end
section
variable [Semiring K]
theorem mul_basisMap [Fintype n] (A : Matrix m n K) (f : p → n) :
    A * basisMap K f = A.submatrix id f := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem basisMap_transpose_mul [Fintype m] (f : p → m) (A : Matrix m n K) :
    (basisMap K f)ᵀ * A = A.submatrix f id := by
  classical
  ext
  simp [mul_apply, basisMap_apply]
theorem submatrix_eq [Fintype m] [Fintype n] (A : Matrix m n K) (f : p → m) (g : q → n) :
    A.submatrix f g = (basisMap K f)ᵀ * A * basisMap K g := by
  rw [mul_basisMap, basisMap_transpose_mul]; rfl
theorem basisMap_mul [Fintype m] (e : m ≃ p) (A : Matrix m n K) :
    basisMap K e * A = A.submatrix e.symm id := by
  simpa [basisMap_transpose] using basisMap_transpose_mul e.symm A
theorem basisMap_comp (K : Type*) [Semiring K] [Fintype n] (f : n → m) (g : p → n) :
    basisMap K (f ∘ g) = basisMap K f * basisMap K g := by
  rw [mul_basisMap]
  rfl
variable {f : m → p}
theorem basisMap_left_inv [Fintype p] [DecidableEq m] (hf : Function.Injective f) :
    (basisMap K f)ᵀ * basisMap K f = 1 := by
  classical
  rw [basisMap_transpose_mul]
  ext i j
  simp only [submatrix_apply, id_eq, basisMap_apply, one_apply, hf.eq_iff]
variable [Fintype m]
theorem basisMap_mul_apply (hf : Function.Injective f) (A : Matrix m n K) (i j) :
    (basisMap K f * A) (f i) j = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem basisMap_mul_apply_of_notMem {i} (hi : i ∉ Set.range f)
    (A : Matrix m n K) (j) :
    (basisMap K f * A) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [basisMap_apply, if_neg (fun e => hi ⟨k, e.symm⟩), zero_mul]
theorem mul_basisMap_transpose_apply (hf : Function.Injective f) (A : Matrix n m K) (i j) :
    (A * (basisMap K f)ᵀ) i (f j) = A i j := by
  classical
  simp [mul_apply, basisMap_apply, hf.eq_iff]
theorem mul_basisMap_transpose_apply_of_notMem {j} (hj : j ∉ Set.range f)
    (A : Matrix n m K) (i) :
    (A * (basisMap K f)ᵀ) i j = 0 := by
  classical
  rw [mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  rw [transpose_apply, basisMap_apply, if_neg (fun e => hj ⟨k, e.symm⟩), mul_zero]
theorem extend_mul_extend [Fintype p] (hf : Function.Injective f)
    (X : Matrix n m K) (Y : Matrix m q K) :
    X * (basisMap K f)ᵀ * (basisMap K f * Y) = X * Y := by
  classical
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y, basisMap_left_inv hf, Matrix.one_mul]
end
section
variable [NormedField K] {a r : ℝ}
theorem basisMap_small (f : n → m) : MatSmall 0 (basisMap K f) := by
  classical
  intro i j; rw [basisMap_apply]; split <;> simp
theorem MatSmall.extend_rows [Fintype m] {f : m → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (basisMap K f * A) := by
  intro i j
  by_cases hi : i ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hi
    rw [basisMap_mul_apply hf]; exact h i j
  · rw [basisMap_mul_apply_of_notMem hi, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.extend_cols [Fintype n] {f : n → p} (h : MatSmall a A)
    (hf : Function.Injective f) :
    MatSmall a (A * (basisMap K f)ᵀ) := by
  simpa only [transpose_mul, transpose_transpose] using (h.transpose.extend_rows hf).transpose
variable [Fintype n] {A' : Matrix m n K}
theorem Near.extend_rows [Fintype m] {f : m → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (basisMap K f * A) (basisMap K f * A') := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_left (basisMap K f), by
    simpa only [Matrix.mul_sub] using e.extend_rows hf⟩
theorem Near.extend_cols [Fintype p] {f : n → p} (h : Near r a A A')
    (hf : Function.Injective f) :
    Near r a (A * (basisMap K f)ᵀ) (A' * (basisMap K f)ᵀ) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.mul_right (basisMap K f)ᵀ, by
    simpa only [Matrix.sub_mul] using e.extend_cols hf⟩
end
end basisMap
theorem range_le_iff_exists_mul [CommSemiring K] [Fintype n] [Fintype p]
    (A : Matrix m n K) (B : Matrix m p K) :
    A.mulVecLin.range ≤ B.mulVecLin.range ↔ ∃ X : Matrix p n K, B * X = A := by
  constructor
  · intro h
    rw [range_mulVecLin, Submodule.span_le, Set.range_subset_iff] at h
    change ∀ i, ∃ x, B *ᵥ x = A.col i at h
    choose x hx using h
    exact ⟨(Matrix.of x)ᵀ, Matrix.ext fun i j => congrFun (hx j) i⟩
  · rintro ⟨X, rfl⟩
    rw [mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
section rank
variable [Field K] [Fintype n] [Fintype p]
theorem exists_factor_cols (g : p → n) (h : A.rank ≤ (A.submatrix id g).rank) :
    ∃ Y : Matrix p n K, A.submatrix id g * Y = A := by
  rw [← range_le_iff_exists_mul]
  refine ge_of_eq (Submodule.eq_of_le_of_finrank_le ?_ h)
  exact (range_le_iff_exists_mul ..).mpr ⟨_, mul_basisMap A g⟩
section
variable [DecidableEq p]
theorem skeleton (hr : A.rank ≤ Fintype.card p) {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) :
    A.submatrix id g * (A.submatrix f g)⁻¹ * A.submatrix f id = A := by
  obtain ⟨Y, hY⟩ := exists_factor_cols g
    (hr.trans (le_rank_of_submatrix_det_ne_zero (f := f) (g := id) h))
  have e : A.submatrix f id = A.submatrix f g * Y :=
    congrArg (fun M => M.submatrix f id) hY.symm
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Y,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.one_mul, hY]
variable [Fintype m]
theorem le_rank_iff_op (A : Matrix m n K) :
    Fintype.card p ≤ A.rank ↔
      ∃ L : Matrix p m K, ∃ R : Matrix n p K, L * A * R = 1 := by
  constructor
  · intro h
    obtain ⟨f, g, hfg⟩ := A.exists_submatrix_det_ne_zero h
    refine ⟨(A.submatrix f g)⁻¹ * (basisMap K f)ᵀ, basisMap K g, ?_⟩
    rw [Matrix.mul_assoc _ _ A, Matrix.mul_assoc, ← submatrix_eq]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hfg)
  · rintro ⟨L, R, e⟩
    simpa only [e, rank_one] using ((L*A).rank_mul_le_left R).trans (L.rank_mul_le_right A)
end
variable [Fintype m]
theorem op_to_rank (A : Matrix m n K) :
    ∃ L : Matrix (Fin A.rank) m K, ∃ R : Matrix n (Fin A.rank) K, L * A * R = 1 :=
  (le_rank_iff_op A).mp (Fintype.card_fin _).le
theorem factor_rank (A : Matrix m n K) :
    ∃ X : Matrix m (Fin A.rank) K, ∃ Y : Matrix (Fin A.rank) n K, X * Y = A := by
  obtain ⟨f, g, h⟩ := (A.le_rank_iff_minor _).mp le_rfl
  exact ⟨_, _, skeleton (Fintype.card_fin _).ge h⟩
theorem rank_le_iff_factor (A : Matrix m n K) :
    A.rank ≤ Fintype.card p ↔
      ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A := by
  constructor
  · intro h
    obtain ⟨X, Y, e⟩ := factor_rank A
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le h)
    exact ⟨_, _, (extend_mul_extend f.injective X Y).trans e⟩
  · rintro ⟨X, Y, rfl⟩
    exact (X.rank_mul_le_left Y).trans X.rank_le_card_width
variable {r : ℝ}
omit [Fintype m] in
theorem LowRank.le_floor (h : LowRank r A) : A.rank ≤ ⌊r⌋₊ :=
  Nat.le_floor h
theorem LowRank.factor (h : LowRank r A) (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K, X * Y = A :=
  (rank_le_iff_factor A).mp (h.le_floor.trans hp)
theorem LowRank.factor_fin (h : LowRank r A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K, X * Y = A :=
  h.factor (Fintype.card_fin _).ge
theorem LowRank.map (h : LowRank r A) {L : Type*} [Field L] (σ : K →+* L) :
    LowRank r (A.map σ) := by
  simpa only [LowRank, rank_map]
end rank
section minor
variable [Fintype p] [DecidableEq p]
theorem det_minor_update_col [Field K] {f : p → m} {g : p → n}
    (h : (A.submatrix f g).det ≠ 0) (j : p) (k : n) :
    (A.submatrix f (Function.update g j k)).det =
      ((A.submatrix f g)⁻¹ * A.submatrix f id) j k * (A.submatrix f g).det := by
  let M := A.submatrix f g
  let Y := M⁻¹ * A.submatrix f id
  have e : M * Y = A.submatrix f id := by
    unfold Y
    rw [← Matrix.mul_assoc, mul_nonsing_inv M (isUnit_iff_ne_zero.mpr h), Matrix.one_mul]
  refine Eq.trans ?_ (det_updateCol_sum M j (fun i => Y i k))
  congr 1
  ext x y
  rw [updateCol_apply]
  split
  next hy =>
    subst y
    rw [submatrix_apply, Function.update_self]
    simpa only [mul_apply, mul_comm, smul_eq_mul, submatrix_apply, id_eq] using
      (Matrix.ext_iff.mpr e x k).symm
  next hy =>
    rw [submatrix_apply, Function.update_of_ne hy]; rfl
variable [NormedField K]
public structure MaxMinor (A : Matrix m n K) (f : p → m) (g : p → n) : Prop where
  ne_zero : (A.submatrix f g).det ≠ 0
  le (u : p → m) (v : p → n) : ‖(A.submatrix u v).det‖ ≤ ‖(A.submatrix f g).det‖
variable {f : p → m} {g : p → n}
namespace MaxMinor
theorem transpose (h : MaxMinor A f g) : MaxMinor Aᵀ g f := by
  constructor
  · rw [← transpose_submatrix, det_transpose]
    exact h.ne_zero
  · intro v u
    rw [← transpose_submatrix, ← transpose_submatrix, det_transpose, det_transpose]
    exact h.le u v
theorem inj_rows (h : MaxMinor A f g) : Function.Injective f := by
  intro i j e
  by_contra ne
  exact h.ne_zero (det_zero_of_row_eq ne (by ext; simp only [submatrix_apply, e]))
theorem inj_cols (h : MaxMinor A f g) : Function.Injective g :=
  h.transpose.inj_rows
theorem small_right (h : MaxMinor A f g) :
    MatSmall 0 ((A.submatrix f g)⁻¹ * A.submatrix f id) := by
  intro j k
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h.ne_zero)
  rw [Real.exp_zero, one_mul, ← norm_mul, ← det_minor_update_col h.ne_zero j k]
  exact h.le ..
theorem small_left (h : MaxMinor A f g) :
    MatSmall 0 (A.submatrix id g * (A.submatrix f g)⁻¹) := by
  have := h.transpose.small_right.transpose
  rwa [transpose_mul, transpose_nonsing_inv, transpose_submatrix, transpose_submatrix,
       transpose_transpose] at this
end MaxMinor
theorem exists_maxMinor [Fintype m] [Fintype n] (hp : Fintype.card p ≤ A.rank) :
    ∃ f : p ↪ m, ∃ g : p ↪ n, MaxMinor A f g := by
  obtain ⟨u, v, h⟩ := A.exists_submatrix_det_ne_zero hp
  have : Nonempty ((p → m) × (p → n)) := ⟨(u, v)⟩
  obtain ⟨⟨f, g⟩, hfg⟩ := Finite.exists_max
    (fun t : (p → m) × (p → n) => ‖(A.submatrix t.1 t.2).det‖)
  have mm : MaxMinor A f g :=
    ⟨norm_pos_iff.mp ((norm_pos_iff.mpr h).trans_le (hfg (u, v))), fun a b => hfg (a, b)⟩
  exact ⟨⟨f, mm.inj_rows⟩, ⟨g, mm.inj_cols⟩, mm⟩
end minor
section
variable [NormedField K] [Fintype m] [Fintype n] [Fintype p] {a r : ℝ}
theorem exists_interpolation [DecidableEq p] (hp : Fintype.card p = A.rank) :
    ∃ g : p ↪ n, ∃ Y : Matrix p n K,
      A.submatrix id g * Y = A ∧ MatSmall 0 Y ∧ Y.submatrix id g = 1 := by
  obtain ⟨f, g, mm⟩ := exists_maxMinor hp.le
  refine ⟨g, _, ?_, mm.small_right, ?_⟩
  · rw [← Matrix.mul_assoc, skeleton hp.ge mm.ne_zero]
  · exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr mm.ne_zero)
theorem factor_small (hs : MatSmall a A) (hp : A.rank ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y := by
  obtain ⟨g, Y, e, hY, _⟩ := exists_interpolation (A := A) (Fintype.card_fin _)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le hp)
  exact ⟨_, _, (extend_mul_extend f.injective _ _).trans e,
    (hs.submatrix _ _).extend_cols f.injective, hY.extend_rows f.injective⟩
theorem LowRank.factor_small (h : LowRank r A) (hs : MatSmall a A)
    (hp : ⌊r⌋₊ ≤ Fintype.card p) :
    ∃ X : Matrix m p K, ∃ Y : Matrix p n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  MatrixApprox.factor_small hs (h.le_floor.trans hp)
theorem LowRank.factor_small_fin (h : LowRank r A) (hs : MatSmall a A) :
    ∃ X : Matrix m (Fin ⌊r⌋₊) K, ∃ Y : Matrix (Fin ⌊r⌋₊) n K,
      X * Y = A ∧ MatSmall a X ∧ MatSmall 0 Y :=
  h.factor_small hs (Fintype.card_fin _).ge
end
section block
variable {ι : Type*} [DecidableEq ι]
variable {μ ν : ι → Type*} {M N : ∀ i, Matrix (μ i) (ν i) K}
variable {P Q : ι → Matrix m n K} {r : ι → ℝ} {a : ℝ}
theorem MatSmall.blockDiagonal' [NormedField K] (h : ∀ i, MatSmall a (M i)) :
    MatSmall a (blockDiagonal' M) := by
  rintro ⟨i, x⟩ ⟨j, y⟩
  by_cases e : i = j
  · subst j; rw [blockDiagonal'_apply_eq]
    exact h i x y
  · rw [blockDiagonal'_apply_ne _ _ _ e, norm_zero]
    exact (Real.exp_pos _).le
theorem MatSmall.blockDiagonal [NormedField K] (h : ∀ i, MatSmall a (P i)) :
    MatSmall a (blockDiagonal P) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (MatSmall.blockDiagonal' h).submatrix _ _
variable [Fintype ι] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [Fintype m] [Fintype n]
theorem rank_blockDiagonal' [Field K] (M : ∀ i, Matrix (μ i) (ν i) K) :
    (blockDiagonal' M).rank = ∑ i, (M i).rank := by
  calc
    _ = Fintype.card (Σ i, Fin (M i).rank) := ?_
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_fin]
  apply le_antisymm
  · choose X Y e using (fun i => factor_rank (M i))
    exact (rank_le_iff_factor _).mpr
      ⟨_, _, (blockDiagonal'_mul X Y).symm.trans (congrArg _ (funext e))⟩
  · choose L R e using (fun i => op_to_rank (M i))
    refine (le_rank_iff_op _).mpr ⟨blockDiagonal' L, blockDiagonal' R, ?_⟩
    rw [← blockDiagonal'_mul, ← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext e)
theorem rank_blockDiagonal [Field K] (P : ι → Matrix m n K) :
    (blockDiagonal P).rank = ∑ i, (P i).rank := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← rank_blockDiagonal' P]
  exact rank_submatrix _
    ((Equiv.prodComm m ι).trans (Equiv.sigmaEquivProd ι m).symm)
    ((Equiv.prodComm n ι).trans (Equiv.sigmaEquivProd ι n).symm)
theorem LowRank.blockDiagonal' [Field K] (h : ∀ i, LowRank (r i) (M i)) :
    LowRank (∑ i, r i) (blockDiagonal' M) := by
  rw [LowRank, rank_blockDiagonal', Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem LowRank.blockDiagonal [Field K] (h : ∀ i, LowRank (r i) (P i)) :
    LowRank (∑ i, r i) (blockDiagonal P) := by
  rw [LowRank, rank_blockDiagonal, Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => h i)
theorem Near.blockDiagonal' [NormedField K] (h : ∀ i, Near (r i) a (M i) (N i)) :
    Near (∑ i, r i) a (blockDiagonal' M) (blockDiagonal' N) := by
  unfold Near at h
  choose X hX e using h
  refine ⟨_, LowRank.blockDiagonal' hX, ?_⟩
  rw [← blockDiagonal'_sub, ← blockDiagonal'_sub]
  exact MatSmall.blockDiagonal' e
theorem Near.blockDiagonal [NormedField K] (h : ∀ i, Near (r i) a (P i) (Q i)) :
    Near (∑ i, r i) a (blockDiagonal P) (blockDiagonal Q) := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal, ← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (Near.blockDiagonal' h).submatrix _ _
end block
end OAI.NumberTheory.Transcendence.MatrixApprox
end
end

-- === MOD 238: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Transport (discrepancy discrepancy_apply discrepancy_mul discrepancy_blockDiagonal)
open OAI.NumberTheory.ABC.Decoder NumberField Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter
variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ]
theorem Leaks.reindex {p : ℕ} [Fact p.Prime] {V : Type} {P : Packet V p}
    {x y : ι → V} {M : Matrix ι ι (ZMod p)} {ℓ : ℝ} (t : Leaks P x y M ℓ)
    (e f : κ ≃ ι) :
    Leaks P (x ∘ e) (y ∘ f) (M.submatrix f e) ℓ := by
  have eq :
      discrepancy (P.F ∘ (x ∘ e)) (P.F ∘ (y ∘ f)) (M.submatrix f e) =
        (discrepancy (P.F ∘ x) (P.F ∘ y) M).submatrix
          (fun i => (f i.1, i.2)) (fun j => (e j.1, j.2)) := by
    ext
    rfl
  rw [Leaks, Fintype.card_congr e, eq]
  exact LowRank.submatrix t _ _
namespace Good
section
variable {P : Family d s} {x y z : ι → G d A}
  {R S : Matrix ι ι (𝓞 K)} {h h' ℓ ℓ' : ℝ}
theorem mk' [i : DecidableEq ι]
    (hd : R.det ≠ 0) (hr : RowCost K R h)
    (hl : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : A →+* W p s (ZMod p))
      (g : G d (W p s (ZMod p))),
      Leaks (P p) (fun i => g * Unitriangular.map φ (x i)) (fun i => g * Unitriangular.map φ (y i))
        (R.map (residue K φ)) ℓ) :
    Good K P x y R h ℓ := by
  refine ⟨?_, hr, hl⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact hd
theorem mono (t : Good K P x y R h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Good K P x y R h' ℓ' := by
  refine ⟨t.det_ne, t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ φ g
  apply LowRank.mono (hp φ g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
theorem trans (t : Good K P x y R h ℓ) (u : Good K P y z S h' ℓ') :
    Good K P x z (S * R) (h + h') (ℓ + ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks, u.leaks] with p ht hu
  intro _ φ g
  unfold Leaks
  rw [Matrix.map_mul, discrepancy_mul _ ((P p).F ∘ (fun i => g * Unitriangular.map φ (y i))),
    add_mul, add_mul]
  exact (LowRank.mul_left (ht φ g) _).add (LowRank.mul_right (hu φ g) _)
theorem reindex (t : Good K P x y R h ℓ) (e f : κ ≃ ι) :
    Good K P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · change (Matrix.reindex f.symm e.symm R).det ≠ 0
    rw [det_reindex]
    apply mul_ne_zero _ t.det_ne
    exact ((Units.isUnit _).map (Int.castRingHom _)).ne_zero
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ φ g
  exact (ht φ g).reindex e f
theorem blockDiagonal [DecidableEq κ] {B : κ → Matrix ι ι (𝓞 K)}
    {x y : ι × κ → G d A}
    (t : ∀ k, Good K P (fun i => x (i, k)) (fun i => y (i, k)) (B k) h ℓ) :
    Good K P x y (blockDiagonal B) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ φ g
  unfold Leaks
  rw [blockDiagonal_map _ _ (_root_.map_zero _), discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k φ g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)
theorem one [DecidableEq ι] (P : Family d s)
    (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ * Fintype.card ι) :
    Good K P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ φ g
  unfold Leaks
  rw [Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i, v⟩ ⟨j, b⟩ h
    have hj : x j = y j := not_not.mp h
    by_cases hij : i = j
    · subst j
      simp only [discrepancy_apply, Function.comp_apply, hj, sub_self, mul_zero]
    · simp only [discrepancy_apply, one_apply_ne hij, zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)), Fintype.card_prod, Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)
end
theorem leftTranslate {P : Family d s} {x y : ι → G d A}
    {R : Matrix ι ι (𝓞 K)} {h ℓ : ℝ} (t : Good K P x y R h ℓ) (g : G d A) :
    Good K P (g * x ·) (g * y ·) R h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ φ a
  simpa only [mul_assoc, _root_.map_mul] using ht φ (a * Unitriangular.map φ g)
theorem eventually_leaks {P : Family d s} {x y : ι → G d A}
    {R : Matrix ι ι (𝓞 K)} {h ℓ : ℝ} (t : Good K P x y R h ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : A →+* W p s (ZMod p)),
      Leaks (P p) (Unitriangular.map φ ∘ x) (Unitriangular.map φ ∘ y) (R.map (residue K φ)) ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _ φ
  simpa only [one_mul, Function.comp_def] using ht φ 1
end Good
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- === MOD 239: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.List ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (Match)
open OAI.NumberTheory.ABC.Decoder NumberField
variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G d A} {h h' ℓ ℓ' : ℝ}
section
variable {P : Family d s}
namespace Trip
theorem mono (t : Trip K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip K P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩
theorem trans (t : Trip K P x y h ℓ) (u : Trip K P y z h' ℓ') :
    Trip K P x z (h + h') (ℓ + ℓ') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, u⟩ := u
  exact ⟨_, t.trans u⟩
theorem reindex (t : Trip K P x y h ℓ) (e f : κ ≃ ι) :
    Trip K P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.reindex e f⟩
theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Trip K P x y 0 ℓ := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : Trip K P x (y ∘ e) 0 ℓ := ⟨_, Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm
theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Trip K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Trip K P x y h ℓ := by
  classical
  choose R ht using t
  have u : Trip K P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_, Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)
end Trip
namespace Ride
theorem mono (t : Ride K P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride K P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩
theorem symm (t : Ride K P x y h ℓ) : Ride K P y x h ℓ :=
  ⟨t.backward, t.forward⟩
theorem trans (t : Ride K P x y h ℓ) (u : Ride K P y z h' ℓ') :
    Ride K P x z (h + h') (ℓ + ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h, add_comm ℓ]
  exact u.backward.trans t.backward
theorem reindex₂ (t : Ride K P x y h ℓ) (e f : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f, t.backward.reindex f e⟩
theorem reindex (t : Ride K P x y h ℓ) (e : κ ≃ ι) :
    Ride K P (x ∘ e) (y ∘ e) h ℓ :=
  t.reindex₂ e e
theorem of_match (P : Family d s) (hm : Match x y ℓ) :
    Ride K P x y 0 ℓ :=
  ⟨Trip.of_match P hm, Trip.of_match P hm.symm⟩
theorem refl (P : Family d s) (x : ι → G d A) : Ride K P x x 0 0 := by
  apply of_match
  exact ⟨.refl _, by simp⟩
theorem batch {x y : ι × κ → G d A}
    (t : ∀ i, Ride K P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward, Trip.batch fun i => (t i).backward⟩
end Ride
end
section Translation
variable {P : Family d s}
theorem Trip.leftTranslate (t : Trip K P x y h ℓ) (g : G d A) :
    Trip K P (g * x ·) (g * y ·) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.leftTranslate g⟩
theorem Ride.leftTranslate (t : Ride K P x y h ℓ) (g : G d A) :
    Ride K P (g * x ·) (g * y ·) h ℓ :=
  ⟨t.forward.leftTranslate g, t.backward.leftTranslate g⟩
end Translation
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end

-- === MOD 240: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.AxisTranslation ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open OAI.NumberTheory.ABC.Decoder AlgebraicTransport NumberField
variable {s d : ℕ} [NeZero s] {P : Family d s}
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable {r m ν : ℕ} {h ℓ : ℝ}
theorem shift_grid (g : (Fin r → R) → G d R) (t : Fin r → R)
    (lines : ∀ i base, Ride K P
      (fun j : Fin m × Fin ν ↦ g (Function.update base i (j.1.val : R)))
      (fun j ↦ g (Function.update base i (t i + j.1.val))) h ℓ) :
    Ride K P (fun j : Node r m × Fin ν ↦ g (point R j.1))
      (fun j ↦ g (t + point R j.1)) (r * h) (r * ℓ) := by
  let offset (S : Finset (Fin r)) (k) := if k ∈ S then t k else 0
  let path S (j : Node r m × Fin ν) := g (offset S + point R j.1)
  suffices ∀ S, Ride K P (path ∅) (path S) (S.card * h) (S.card * ℓ) by
    have beg : offset ∅ = 0 := funext fun _ ↦ by simp [offset]
    have last : offset Finset.univ = t := funext fun _ ↦ by simp [offset]
    simpa [path, beg, last] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
    exact Ride.refl _ _
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, add_mul,
      one_mul, one_mul]
    refine ih.trans ?_
    let Rest := {k // k ≠ i} → Fin m
    let A := Rest × Fin m × Fin ν
    let base (f : Rest) (k) :=
      if hk : k ≠ i then offset S k + (f ⟨k, hk⟩).val else 0
    have block : Ride K P
        (fun a : A ↦ g (Function.update (base a.1) i (a.2.1.val : R)))
        (fun a ↦ g (Function.update (base a.1) i (t i + a.2.1.val))) h ℓ :=
      Ride.batch fun f ↦ lines i (base f)
    let split : Node r m ≃ Rest × Fin m :=
      (Equiv.piSplitAt i _).trans (Equiv.prodComm _ _)
    let e : Node r m × Fin ν ≃ A :=
      (Equiv.prodCongr split (.refl _)).trans (Equiv.prodAssoc _ _ _)
    have fst (j) : (e j).1 = (fun k ↦ j.1 k.val) := rfl
    have snd (j) : (e j).2.1 = j.1 i := rfl
    convert block.reindex e using 1 <;>
      funext j <;>
      simp only [path, Function.comp_apply, fst, snd] <;>
      congr 1 <;>
      funext k <;>
      by_cases hk : k = i <;>
      simp [base, offset, point, hk, hi]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- === MOD 241: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Reindexing ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)
open OAI.NumberTheory.ABC.Decoder NumberField
variable {d s : ℕ} [NeZero s] {K A : Type} [Field K] [CommRing A] [Algebra (𝓞 K) A]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ' : ℝ} {D E : ℕ}
section
variable {P : Family d s}
theorem Ride.pullback {x y : ι → G d A} (t : Ride K P x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    Ride K P (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : Ride K P (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    Ride.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact u.reindex (e.trans (.prodComm _ _))
namespace Shuttle
variable {x : ι → G d A} {y : κ → G d A}
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : Ride K P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle K P x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he, funext hd]
  exact (t.pullback ha).reindex₂ e d
theorem of_ride_self [Nonempty ι] {w : ι → G d A} (t : Ride K P x w h ℓ) :
    Shuttle K P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t
theorem of_match [Nonempty ι] (P : Family d s) {w : ι → G d A}
    (hm : Match x w ℓ) :
    Shuttle K P x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (Ride.of_match P hm)
theorem refl [Nonempty ι] (P : Family d s) (x : ι → G d A) :
    Shuttle K P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)
theorem symm (t : Shuttle K P x y h ℓ D) : Shuttle K P y x h ℓ D :=
  ⟨t.pos, t.right, t.left, fun hd hf hg => (t.ride hd hg hf).symm⟩
theorem mono (t : Shuttle K P x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Shuttle K P x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => (t.ride hd hf hg).mono hh hl⟩
theorem enlarge (t : Shuttle K P x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Shuttle K P x y h ℓ E :=
  ⟨hE, t.left.trans hd, t.right.trans hd, fun he => t.ride (hd.trans he)⟩
theorem trans_same {z : τ → G d A} (t : Shuttle K P x y h ℓ D)
    (u : Shuttle K P y z h' ℓ' D) :
    Shuttle K P x z (h + h') (ℓ + ℓ') D := by
  refine ⟨t.pos, t.left, u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact (t.ride hd hf ha).trans (u.ride hd ha hg)
theorem trans {z : τ → G d A} (t : Shuttle K P x y h ℓ D)
    (u : Shuttle K P y z h' ℓ' E) :
    Shuttle K P x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))
end Shuttle
end
theorem Shuttle.leftTranslate {P : Family d s} {x : ι → G d A} {y : κ → G d A}
    (t : Shuttle K P x y h ℓ D) (a : G d A) :
    Shuttle K P (a * x ·) (a * y ·) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => (t.ride hd hf hg).leftTranslate a⟩
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end
end

-- === MOD 242: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Translation ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField AlgebraicTransport OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Transport (Match EvenFibers)
variable {s d : ℕ} [NeZero s] {P : Family d s}
variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra (𝓞 K) R]
variable {ι C N : Type} [Fintype ι] [Fintype C] [Fintype N]
variable {h δ : ℝ}
private theorem columns {u v : C × N → G d R}
    (r : ∀ n, Ride K P (fun c ↦ u (c, n)) (fun c ↦ v (c, n)) h δ) :
    Ride K P u v h δ :=
  have swapped : Ride K P (u ∘ Prod.swap) (v ∘ Prod.swap) h δ := Ride.batch r
  swapped.reindex (.prodComm C N)
theorem diagram [Nonempty ι] [Nonempty C] [Nonempty N]
    {x : ι → G d R} {z : G d R} (comm : ∀ g, z * g = g * z)
    (u v : C × N → G d R)
    (stable : ∀ a, Match x (fun i ↦ x i * u a) δ)
    (move : ∀ c, Ride K P (fun n ↦ u (c, n)) (fun n ↦ v (c, n)) h δ)
    (turn : ∀ n, Match (fun c ↦ v (c, n)) (fun c ↦ z * v (c, n)) δ) :
    Shuttle K P x (fun i ↦ z * x i) (2 * h) (5 * δ) (Fintype.card (ι × C × N)) := by
  let X (a : ι × C × N) := x a.1
  let U a := X a * u a.2
  let V a := X a * v a.2
  have insert : Ride K P X U 0 δ :=
    columns fun a ↦ Ride.of_match P (stable a)
  have along : Ride K P U V h δ :=
    Ride.batch fun i ↦ (Ride.batch move).leftTranslate (x i)
  have vertical : Ride K P V (fun a ↦ z * V a) 0 δ := by
    have r : Ride K P v (fun b ↦ z * v b) 0 δ :=
      columns fun n ↦ Ride.of_match P (turn n)
    refine Ride.batch fun i ↦ ?_
    simpa only [V, X, ← mul_assoc, comm] using r.leftTranslate (x i)
  have top := insert.trans along
  have bottom := top.symm.leftTranslate z
  exact Shuttle.of_ride EvenFibers.fst EvenFibers.fst
    (((top.trans vertical).trans bottom).mono (le_of_eq (by ring)) (le_of_eq (by ring)))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- === MOD 243: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.LargeBox ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open NumberField Filter HorizontalPacket AlgebraicTransport OAI.NumberTheory.ABC.Decoder
open Hermite (nodes copies)
open OAI.NumberTheory.ABC.Transport (Box)
variable {s r d : ℕ} [NeZero s] [NeZero r] [NeZero d] {a L T W : ℝ}
variable {K : Type} [Field K] [NumberField K] {y : 𝓞 K}
variable {R : Type} [CommRing R] [Algebra (𝓞 K) R]
theorem far (interpolate : Hermite.InterpolationBound) (J : JetIndex s r d)
    (p : Parameters r d a L) (C : Code s r y W R)
    (hd : 1000 ≤ d) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hL : (d : ℝ)^4 ≤ L) (hT : L ≤ T)
    (hW : 1 ≤ W) (range : p.radius * W ≤ T / 2) :
    ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong J.shape a q →
      ∃ D : ℕ, D ≤ q^2 ∧
        Shuttle K P (box R d T)
          (fun x ↦ central d (algebraMap (𝓞 K) R y) * box R d T x)
          (2 * (r * wireCost (nodes p.σ C.D) (copies p.σ q) C.H)) (5 * slack d L) D := by
  let m := nodes p.σ C.D
  have mn : NeZero m := ⟨(p.nodes_pos C.positive).ne'⟩
  let A := Color r m p.M
  let B := Node r m
  filter_upwards [
      interpolate J.shape (by omega) ha ha' p.pos p.small, p.copies_pos,
      eventually_ge_atTop (Fintype.card (Box d T) * Fintype.card A * Fintype.card B)]
    with q interp νpos large
  intro P str
  let ν := copies p.σ q
  have νn : NeZero ν := ⟨νpos.ne'⟩
  refine ⟨Fintype.card (Box d T × A × B × Fin ν), ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      ← mul_assoc, ← mul_assoc, sq]
    exact Nat.mul_le_mul large (p.copies_le q)
  let u (k : A × B × Fin ν) := J.motion (paint C.f k.1) (point R k.2.1)
  let v (k : A × B × Fin ν) := J.motion (paint C.f k.1) (C.t + point R k.2.1)
  refine diagram (fun _ ↦ central_comm ..) u v ?_ ?_ ?_
  · intro k
    exact p.absorb J hd hL hT hW range C.s_le C.positive C.square C.deg C.size R k.1 k.2.1
  · intro c
    refine Ride.mono (shift_grid (J.motion (paint C.f c)) C.t ?_) le_rfl p.leak
    intro i base
    have hor := J.horizontal_wire (paint C.f c) base i (NeZero.pos s) C.s_le
      ((degree_paint ..).trans C.deg)
    have along := interp P str K hor (C.t i) C.H C.nonneg (C.shift i)
    simp only [J.eval_wire] at along
    exact along
  · intro j
    exact J.motion_match C.jet j.1 p.wrap
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- === MOD 244: OAI.NumberTheory.ABC.Transport.Defs ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
open Decoder OAI.NumberTheory.Transcendence.MatrixApprox Filter
variable {G ι κ : Type} [Mul G] [Fintype ι] [Fintype κ]
public def Leaks {p : ℕ} [Fact p.Prime] (P : Packet G p) (x y : ι → G)
    (R : Matrix ι ι ℤ) (ℓ : ℝ) : Prop :=
  LowRank (ℓ * Fintype.card ι * Fintype.card P.B)
    (discrepancy (P.F ∘ x) (P.F ∘ y) (red p R))
public structure Good (P : PacketSys G) (x y : ι → G)
    (R : Matrix ι ι ℤ) (h ℓ : ℝ) : Prop where
  det_ne [DecidableEq ι] : R.det ≠ 0
  row : RowCost R h
  leaks : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G), Leaks (P p) (g * x ·) (g * y ·) R ℓ
public def Trip (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop :=
  ∃ R, Good P x y R h ℓ
public structure Ride (P : PacketSys G) (x y : ι → G) (h ℓ : ℝ) : Prop where
  forward : Trip P x y h ℓ
  backward : Trip P y x h ℓ
public structure Shuttle (P : PacketSys G) (x : ι → G) (y : κ → G) (h ℓ : ℝ) (D : ℕ) : Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      Ride P (x ∘ f) (y ∘ g) h ℓ
end OAI.NumberTheory.ABC.Transport
end
end

-- === MOD 245: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Coefficients ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open OAI.NumberTheory.ABC.Witt Filter NumberField
theorem cast_surjective (p s : ℕ) [Fact p.Prime] :
    Function.Surjective (Int.castRingHom (W p s (ZMod p))) := by
  intro y
  let e := (TruncatedWittVector.zmodEquivTrunc p s).trans W.mathRingEquiv.symm
  obtain ⟨z, rfl⟩ := e.surjective y
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨n, (map_intCast e n).symm⟩
variable {K : Type*} [Field K]
theorem eventually_ne_zero {x : 𝓞 K} (hx : x ≠ 0) :
    ∀ᶠ p : ℕ in atTop, ∀ φ : 𝓞 K →+* ZMod p, φ x ≠ 0 := by
  obtain ⟨n, hn, hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx)
  filter_upwards [eventually_gt_atTop n.natAbs] with p hp φ h0
  have hz : (n : ZMod p) = 0 := by simpa [h0] using map_dvd φ hd
  have hdiv : (p : ℤ) ∣ n := (CharP.intCast_eq_zero_iff _ p n).mp hz
  exact hp.not_ge <| Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)
theorem eventually_witt_isUnit {x : 𝓞 K} (hx : x ≠ 0) (s : ℕ) [NeZero s] :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (φ : 𝓞 K →+* W p s (ZMod p)), IsUnit (φ x) := by
  filter_upwards [eventually_ne_zero hx] with p hp _ φ
  exact (W.isUnit_iff _).mpr (isUnit_iff_ne_zero.mpr <| hp (W.base.comp φ))
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- === MOD 246: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.ChangeOfRings ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
open NumberField Filter HorizontalPacket OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra
variable {d s : ℕ} [NeZero s] {ι κ : Type} [Fintype ι] [Fintype κ]
variable {P : Families d s} {h ℓ : ℝ} {D : ℕ}
section Integer
variable (K R : Type) [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d ℤ}
theorem Good.of_int {M : Matrix ι ι ℤ} (t : OAI.NumberTheory.ABC.Transport.Good P.onInt x y M h ℓ) :
    Good K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y)
      (M.map (Int.castRingHom _)) h ℓ := by
  constructor
  · intro _
    change ((Int.castRingHom (𝓞 K)).mapMatrix _).det ≠ 0
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr t.det_ne
  · intro v i
    simpa [InfinitePlace.map_intCast, Int.norm_eq_abs] using t.row i
  filter_upwards [t.leaks] with p hp _ φ g
  have he : (M.map (Int.castRingHom _)).map (residue K φ) = OAI.NumberTheory.ABC.Transport.red p M := by
    ext i j
    simp [OAI.NumberTheory.ABC.Transport.red]
  obtain ⟨z, rfl⟩ := Unitriangular.map_surjective (cast_surjective p s) g
  have hc : φ.comp (Int.castRingHom R) = Int.castRingHom _ := Subsingleton.elim _ _
  rw [he]
  simp only [Function.comp_apply, ← Unitriangular.map_comp, hc, ← map_mul]
  exact hp z
theorem Trip.of_int (t : OAI.NumberTheory.ABC.Transport.Trip P.onInt x y h ℓ) :
    Trip K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.of_int K R t⟩
theorem Ride.of_int (t : OAI.NumberTheory.ABC.Transport.Ride P.onInt x y h ℓ) :
    Ride K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ :=
  ⟨Trip.of_int K R t.forward, Trip.of_int K R t.backward⟩
theorem Shuttle.of_int {y : κ → G d ℤ} (t : OAI.NumberTheory.ABC.Transport.Shuttle P.onInt x y h ℓ D) :
    Shuttle K P (Unitriangular.map (Int.castRingHom R) ∘ x)
      (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.of_int K R (t.ride hd hf hg)⟩
end Integer
section Localization
variable {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d (𝓞 K)}
  (u : 𝓞 K) (hu : u ≠ 0) [IsLocalization.Away u R]
include hu
theorem Good.delocalize {M : Matrix ι ι (𝓞 K)}
    (t : Good K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) M h ℓ) :
    Good K P x y M h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks, eventually_witt_isUnit hu s] with p hp hp' _ φ g
  obtain ⟨ψ, rfl⟩ : ∃ ψ : R →+* W p s (ZMod p), ψ.comp (algebraMap (𝓞 K) R) = φ :=
    ⟨_, IsLocalization.Away.lift_comp u (hp' φ)⟩
  exact hp ψ g
theorem Trip.delocalize
    (t : Trip K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Trip K P x y h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.delocalize u hu t⟩
theorem Ride.delocalize
    (t : Ride K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.delocalize u hu t.forward, Trip.delocalize u hu t.backward⟩
theorem Shuttle.delocalize {y : κ → G d (𝓞 K)}
    (t : Shuttle K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ D) :
    Shuttle K P x y h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.delocalize u hu (t.ride hd hf hg)⟩
end Localization
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
end

-- === MOD 247: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
variable {d s : ℕ}
namespace Shape
variable (S : Shape d s)
include S in
lemma le : s ≤ d :=
  Nat.le_of_succ_le_succ (by simpa using Fintype.card_le_of_surjective _ S.onto)
lemma jump_le (r : Root d) : S.jump r ≤ s :=
  (Nat.sub_le ..).trans (Nat.le_of_lt_succ (S.wt r.j).isLt)
lemma jump_add (r : Root d) (k : r.Mid) :
    S.jump (r.left k) + S.jump (r.right k) = S.jump r := by
  have := S.mono k.property.1.le
  have := S.mono k.property.2.le
  simp only [jump, Root.left_i, Root.left_j, Root.right_i, Root.right_j]
  omega
@[simp]  lemma jump_top [NeZero d] : S.jump (Root.top d) = s := by
  obtain ⟨i, hi⟩ := S.onto 0
  obtain ⟨j, hj⟩ := S.onto (Fin.last s)
  have := S.mono (Fin.zero_le i)
  have := S.mono (Fin.le_last j)
  simp only [jump, Root.top_i, Root.top_j]
  have : (S.wt i).val = 0 := congrArg Fin.val hi
  have : (S.wt j).val = s := congrArg Fin.val hj
  omega
lemma jump_simple (i : Fin d) : S.jump (Root.simple i) ≤ 1 := by
  simp only [jump, Root.simple_i, Root.simple_j]
  by_contra! h
  obtain ⟨j, hj⟩ := S.onto ⟨(S.wt i.castSucc).val + 1, by omega⟩
  have : (S.wt j).val = (S.wt i.castSucc).val + 1 := congrArg Fin.val hj
  rcases le_or_gt j i.castSucc with h₀|h₀
  · have := S.mono h₀
    omega
  · have := S.mono (show i.succ ≤ j from h₀)
    omega
end Shape
variable {R A T : Type} [CommRing R] [CommRing A] [CommRing T]
  {S : Shape d s} {g : G d (Polynomial R)} {D : ℕ}
lemma eval₂_map_curve (g : G d (Polynomial R)) (f : R →+* T) (h : T →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom h x) (Unitriangular.map (mapRingHom f) g) =
      Unitriangular.map (eval₂RingHom (h.comp f) x) g :=
  entry_ext fun _ => eval₂_map f h x
lemma eval_map_curve (g : G d (Polynomial R)) (f : R →+* T) (x : R) :
    Unitriangular.map (evalRingHom (f x)) (Unitriangular.map (mapRingHom f) g) =
      Unitriangular.map f (Unitriangular.map (evalRingHom x) g) :=
  entry_ext fun r => by simp
lemma Horizontal.map (hg : Horizontal S g D) (f : R →+* T) :
    Horizontal S (Unitriangular.map (mapRingHom f) g) D where
  pos := hg.pos
  deg r := natDegree_map_le.trans (hg.deg r)
  dvd h x z r := by
    rw [eval₂_map_curve, eval₂_map_curve]
    exact hg.dvd _ _ _ _
lemma eval₂_taylor_curve (g : G d (Polynomial R)) (f : R →+* A) (t : R) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (Unitriangular.map (taylorAlgHom t).toRingHom g) =
      Unitriangular.map (eval₂RingHom f (x + f t)) g :=
  entry_ext fun _ => by simp [taylor_apply, eval₂_comp]
lemma eval_taylor_curve (g : G d (Polynomial R)) (t x : R) :
    Unitriangular.map (evalRingHom x) (Unitriangular.map (taylorAlgHom t).toRingHom g) =
      Unitriangular.map (evalRingHom (x + t)) g :=
  eval₂_taylor_curve _ _ _ _
lemma Horizontal.translate (hg : Horizontal S g D) (t : R) :
    Horizontal S (Unitriangular.map (taylorAlgHom t).toRingHom g) D where
  pos := hg.pos
  deg r := (natDegree_taylor _ t).trans_le (hg.deg r)
  dvd f x z r := by
    rw [eval₂_taylor_curve, eval₂_taylor_curve, add_right_comm x z]
    exact hg.dvd _ _ _ _
lemma eval₂_C_matrix (h : G d R) (f : R →+* A) (x : A) :
    Unitriangular.map (eval₂RingHom f x) (Unitriangular.map C h) = Unitriangular.map f h :=
  entry_ext fun _ => by simp
lemma eval_C_matrix (h : G d R) (x : R) :
    Unitriangular.map (evalRingHom x) (Unitriangular.map C h) = h :=
  eval₂_C_matrix h (RingHom.id _) x
lemma Horizontal.left (hg : Horizontal S g D) (h : G d R) :
    Horizontal S (Unitriangular.map C h * g) D where
  pos := hg.pos
  deg r := by
    rw [entry_mul]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact natDegree_add_le_of_degree_le (by simp) (hg.deg _)
    · exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
        (natDegree_C_mul_le ..).trans (hg.deg _)
  dvd f x z r := by
    rw [map_mul, map_mul, eval₂_C_matrix, eval₂_C_matrix, mul_inv_rev,
      mul_assoc, inv_mul_cancel_left]
    exact hg.dvd _ _ _ _
lemma horizontal_simple (S : Shape d s) (i : Fin d) :
    Horizontal S (simple i (X : Polynomial R)) 1 where
  pos := Nat.one_pos
  deg r := by rw [entry_simple]; split; exact natDegree_X_le; simp
  dvd f x z r := by
    rw [map_simple, map_simple]
    simp only [coe_eval₂RingHom, eval₂_X]
    rw [simple_add, inv_mul_cancel_left, entry_simple]
    split
    · subst r
      simpa using (pow_dvd_pow z (S.jump_simple i))
    · exact dvd_zero _
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD 248: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Lines ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Polynomial OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt
theorem Families.Strong.onInt {d s : ℕ} [NeZero s] {S : Shape d s}
    {P : Families d s} {a : ℝ} {q : ℕ} (h : P.Strong S a q) :
    P.onInt.Strong a q := by
  intro p _
  refine ⟨(h p).dim, (h p).pop, ?_⟩
  intro σ hσ hσ' hq
  obtain ⟨B, hsub, hsize, hw⟩ := (h p).curve σ hσ hσ' hq
  let f := Unitriangular.map (Int.castRingHom (W p s (ZMod p))) (n := d+1)
  refine ⟨fun g => B (f g), fun g => hsub _, fun g => hsize _, fun g i t b => ?_⟩
  obtain ⟨w, wd, we, ws⟩ := hw _ _ ((horizontal_simple S i).left (f g)) (t : W p s (ZMod p)) b
  have eval_line (x : ℤ) :
      Unitriangular.map (evalRingHom (x : W p s (ZMod p))) (Unitriangular.map C (f g) * simple i X) =
        f (g * simple i x) := by simp [eval_C_matrix, f]
  exact ⟨w, by simpa only [one_mul] using! wd,
    by simpa only [map_intCast, eval_line] using! we,
    fun x h' hh => by simpa only [map_intCast, eval_line] using! ws x h' hh⟩
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD 249: OAI.NumberTheory.ABC.Transport.ExpansionSpec ===
section
section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Decoder Filter
public def Spec : Prop :=
  ∀ {s : ℕ} {a R L : ℝ}, 10^6 ≤ s → 0 < a → a ≤ 1 / 4 →
    (s : ℝ) ≤ R → 1 / a ≤ R → R^8 ≤ L →
    ∀ (j : ℕ) {L' : ℝ}, L' = (1 + 1 / (8 * (s : ℝ))) ^ j * L →
      ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
        ∃ D : ℕ, D ≤ q ^ e ∧
          Shuttle P (fun g : Box s L => g.val) (fun g : Box s L' => g.val)
            ((q : ℝ) * L' * Real.exp L) (Real.exp (-L / (64 * (s : ℝ)))) D
end OAI.NumberTheory.ABC.Transport.Expansion
end
end

-- === MOD 250: OAI.NumberTheory.ABC.Transport.HermiteSpec ===
section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Decoder Filter
public def Spec : Prop :=
  ∀ {s : ℕ} {a σ : ℝ}, 2 ≤ s → 0 < a → a ≤ 1 / 4 →
    0 < σ → σ ≤ a / (2 * (s : ℝ)^3) →
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
        (m : ℝ) ≤ 12 * (s : ℝ)^2 / σ^2 ∧ (ν : ℝ) ≤ σ * q ∧
        ∀ (i : Fin s) (g : G s ℤ) (t : ℤ),
          Ride P (fun j : Fin m × Fin ν => g * simple i (j.1.val : ℤ))
            (fun j => g * simple i (t + j.1.val))
            (10 * m * ν * Real.log (2 + m + |(t : ℝ)|))
            (10 * (s : ℝ)^3 * σ / a)
end OAI.NumberTheory.ABC.Transport.Hermite
end

-- === MOD 251: OAI.NumberTheory.ABC.Transport.ExpansionSchedule ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Real (exp log)
public def level (s L : ℝ) (i : ℕ) : ℝ := (1 + 1 / (8*s)) ^ i * L
public def strip (s X : ℝ) : ℝ := exp (-X / (16*s))
public def fee (s a X σ : ℝ) : ℝ :=
  strip s X + 10 * s^3 * σ / a + strip s X
public def charge (X m ν : ℝ) : ℝ :=
  10 * m * ν * log (2 + m + exp (2 * X))
public structure Funded (s a X σ h ℓ : ℝ) : Prop where
  scale : s^4 ≤ X
  pos : 0 < σ
  small : σ ≤ a / (2 * s^3)
  tiny : σ ≤ 1
  offsets : 12 * s^2 / σ^2 ≤ exp (X/4)
  height {N q m ν : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) (hq : 0 ≤ q)
      (hm : 0 ≤ m) (hν : 0 ≤ ν) (hnodes : m ≤ 12 * s^2 / σ^2)
      (hsamples : ν ≤ σ * q) : N * charge X m ν ≤ q * h
  leakage {N : ℝ} (hN : 0 ≤ N) (hcap : N ≤ exp (s^2)) :
    N * fee s a X σ + strip s X ≤ ℓ
public def PathBudgets (s a L : ℝ) (j : ℕ) (σ h ℓ : ℕ → ℝ) : Prop :=
  (∀ i < j, Funded s a (level s L i) (σ i) (h i) (ℓ i)) ∧
  (∑ i ∈ Finset.range j, h i) ≤ level s L j * exp L ∧
  (∑ i ∈ Finset.range j, ℓ i) ≤ exp (-L / (64*s))
public def Scheduled (s a L : ℝ) (j : ℕ) : Prop :=
  ∃ σ h ℓ : ℕ → ℝ, PathBudgets s a L j σ h ℓ
public def ScheduledWithLowerBound (s a L : ℝ) (j : ℕ) : Prop :=
  ∃ σ h ℓ : ℕ → ℝ,
    (∀ i < j, strip s L * Real.sqrt (level s L i / level s L j) ≤ σ i) ∧
    PathBudgets s a L j σ h ℓ
end OAI.NumberTheory.ABC.Transport.Expansion
end
end

-- === MOD 252: OAI.NumberTheory.ABC.Transport.Good ===
section
namespace OAI.NumberTheory.ABC.Transport
open Decoder Matrix OAI.NumberTheory.Transcendence.MatrixApprox Filter
variable {G ι κ : Type} [Fintype ι] [Fintype κ]
namespace Good
section
variable [Mul G] {P : PacketSys G} {x y z : ι → G}
  {R S : Matrix ι ι ℤ} {h h' ℓ ℓ' : ℝ}
theorem mk' [i : DecidableEq ι]
    (hd : R.det ≠ 0) (hr : RowCost R h)
    (hl : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (g : G),
      Leaks (P p) (g * x ·) (g * y ·) R ℓ) :
    Good P x y R h ℓ := by
  refine ⟨?_, hr, hl⟩
  intro i'
  obtain rfl : i' = i := Subsingleton.elim _ _
  exact hd
theorem mono (t : Good P x y R h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Good P x y R h' ℓ' := by
  refine ⟨t.det_ne, t.row.mono hh, ?_⟩
  filter_upwards [t.leaks] with p hp
  intro _ g
  apply LowRank.mono (hp g)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
theorem trans (t : Good P x y R h ℓ) (u : Good P y z S h' ℓ') :
    Good P x z (S * R) (h + h') (ℓ + ℓ') := by
  constructor
  · intro _
    rw [det_mul]
    exact mul_ne_zero u.det_ne t.det_ne
  · rw [add_comm]; exact u.row.mul t.row
  filter_upwards [t.leaks, u.leaks] with p ht hu
  intro _ g
  unfold Leaks
  rw [red_mul, discrepancy_mul _ ((P p).F ∘ (g * y ·)), add_mul, add_mul]
  exact (LowRank.mul_left (ht g) _).add (LowRank.mul_right (hu g) _)
theorem reindex (t : Good P x y R h ℓ) (e f : κ ≃ ι) :
    Good P (x ∘ e) (y ∘ f) (R.submatrix f e) h ℓ := by
  classical
  apply mk'
  · rw [← abs_ne_zero, abs_det_submatrix_equiv_equiv, abs_ne_zero]
    exact t.det_ne
  · exact t.row.submatrix f e
  filter_upwards [t.leaks] with p ht
  intro _ g
  unfold Leaks
  rw [Fintype.card_congr e]
  have eq :
      discrepancy ((P p).F ∘ (g * (x ∘ e) ·)) ((P p).F ∘ (g * (y ∘ f) ·))
          (red p (R.submatrix f e)) =
        (discrepancy ((P p).F ∘ (g * x ·)) ((P p).F ∘ (g * y ·)) (red p R)).submatrix
          (fun i => (f i.1, i.2)) (fun j => (e j.1, j.2)) := by
    ext
    rfl
  rw [eq]
  exact LowRank.submatrix (ht g) _ _
theorem blockDiagonal [DecidableEq κ] {A : κ → Matrix ι ι ℤ}
    {x y : ι × κ → G}
    (t : ∀ k, Good P (fun i => x (i, k)) (fun i => y (i, k)) (A k) h ℓ) :
    Good P x y (blockDiagonal A) h ℓ := by
  classical
  apply mk'
  · rw [det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => (t k).det_ne
  · exact RowCost.blockDiagonal (fun k => (t k).row)
  filter_upwards [eventually_all.mpr fun k => (t k).leaks] with p ht
  intro _ g
  unfold Leaks
  rw [red_blockDiagonal, discrepancy_blockDiagonal]
  refine ((LowRank.blockDiagonal (fun k => ht k g)).submatrix _ _).mono ?_
  rw [Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)
theorem one [DecidableEq ι] (P : PacketSys G)
    (hxy : (Nat.card {i // x i ≠ y i} : ℝ) ≤ ℓ * Fintype.card ι) :
    Good P x y 1 0 ℓ := by
  classical
  refine mk' (by rw [det_one]; exact one_ne_zero) RowCost.one ?_
  apply Eventually.of_forall
  intro p _ g
  unfold Leaks
  rw [red_one]
  refine (LowRank.of_cols (fun j => x j.1 ≠ y j.1) ?_).mono ?_
  · rintro ⟨i, v⟩ ⟨j, b⟩ h
    have hj : x j = y j := not_not.mp h
    by_cases hij : i = j
    · subst j
      simp only [discrepancy_apply, Function.comp_apply, hj, sub_self, mul_zero]
    · simp only [discrepancy_apply, one_apply_ne hij, zero_mul]
  · rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun i => x i ≠ y i)), Fintype.card_prod, Nat.cast_mul,
          ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg _)
end
theorem leftTranslate [Semigroup G] {P : PacketSys G} {x y : ι → G}
    {R : Matrix ι ι ℤ} {h ℓ : ℝ} (t : Good P x y R h ℓ) (g : G) :
    Good P (g * x ·) (g * y ·) R h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks] with p ht
  intro _ a
  simpa only [mul_assoc] using ht (a * g)
theorem eventually_leaks [Monoid G] {P : PacketSys G} {x y : ι → G}
    {R : Matrix ι ι ℤ} {h ℓ : ℝ} (t : Good P x y R h ℓ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Leaks (P p) x y R ℓ := by
  filter_upwards [t.leaks] with p ht
  intro _
  simpa only [one_mul] using ht 1
end Good
end OAI.NumberTheory.ABC.Transport
end

-- === MOD 253: OAI.NumberTheory.ABC.Transport.Ride ===
section
namespace OAI.NumberTheory.ABC.Transport
open Decoder
variable {G ι κ : Type} [Fintype ι] [Fintype κ] {x y z : ι → G} {h h' ℓ ℓ' : ℝ}
section
variable [Mul G] {P : PacketSys G}
namespace Trip
theorem mono (t : Trip P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Trip P x y h' ℓ' := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.mono hh hl⟩
theorem trans (t : Trip P x y h ℓ) (u : Trip P y z h' ℓ') :
    Trip P x z (h + h') (ℓ + ℓ') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, u⟩ := u
  exact ⟨_, t.trans u⟩
theorem reindex (t : Trip P x y h ℓ) (e f : κ ≃ ι) :
    Trip P (x ∘ e) (y ∘ f) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.reindex e f⟩
theorem of_match (P : PacketSys G) (hm : Match x y ℓ) :
    Trip P x y 0 ℓ := by
  classical
  obtain ⟨e, he⟩ := hm
  have t : Trip P x (y ∘ e) 0 ℓ := ⟨_, Good.one P he⟩
  simpa [Function.comp_assoc] using t.reindex (.refl _) e.symm
theorem batch {x y : ι × κ → G}
    (t : ∀ i, Trip P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Trip P x y h ℓ := by
  classical
  choose R ht using t
  have u : Trip P (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    ⟨_, Good.blockDiagonal ht⟩
  exact u.reindex (.prodComm ι κ) (.prodComm ι κ)
end Trip
namespace Ride
theorem mono (t : Ride P x y h ℓ) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Ride P x y h' ℓ' :=
  ⟨t.forward.mono hh hl, t.backward.mono hh hl⟩
theorem symm (t : Ride P x y h ℓ) : Ride P y x h ℓ :=
  ⟨t.backward, t.forward⟩
theorem trans (t : Ride P x y h ℓ) (u : Ride P y z h' ℓ') :
    Ride P x z (h + h') (ℓ + ℓ') := by
  refine ⟨t.forward.trans u.forward, ?_⟩
  rw [add_comm h, add_comm ℓ]
  exact u.backward.trans t.backward
theorem reindex₂ (t : Ride P x y h ℓ) (e f : κ ≃ ι) :
    Ride P (x ∘ e) (y ∘ f) h ℓ :=
  ⟨t.forward.reindex e f, t.backward.reindex f e⟩
theorem reindex (t : Ride P x y h ℓ) (e : κ ≃ ι) :
    Ride P (x ∘ e) (y ∘ e) h ℓ :=
  t.reindex₂ e e
theorem of_match (P : PacketSys G) (hm : Match x y ℓ) :
    Ride P x y 0 ℓ :=
  ⟨Trip.of_match P hm, Trip.of_match P hm.symm⟩
theorem refl (P : PacketSys G) (x : ι → G) : Ride P x x 0 0 := by
  apply of_match
  exact ⟨.refl _, by simp⟩
theorem batch {x y : ι × κ → G}
    (t : ∀ i, Ride P (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) :
    Ride P x y h ℓ :=
  ⟨Trip.batch fun i => (t i).forward, Trip.batch fun i => (t i).backward⟩
end Ride
end
section Translation
variable [Semigroup G] {P : PacketSys G}
theorem Trip.leftTranslate (t : Trip P x y h ℓ) (g : G) :
    Trip P (g * x ·) (g * y ·) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, t.leftTranslate g⟩
theorem Ride.leftTranslate (t : Ride P x y h ℓ) (g : G) :
    Ride P (g * x ·) (g * y ·) h ℓ :=
  ⟨t.forward.leftTranslate g, t.backward.leftTranslate g⟩
end Translation
end OAI.NumberTheory.ABC.Transport
end

-- === MOD 254: OAI.NumberTheory.ABC.Transport.Shuttle ===
section
namespace OAI.NumberTheory.ABC.Transport
open Decoder
public structure Routing (G H : Type) [Mul G] [AddCommMonoid H] [Preorder H] where
  ride {ι : Type} [Fintype ι] (x y : ι → G) (h : H) (ℓ : ℝ) : Prop
  mono {ι : Type} [Fintype ι] {x y : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → h ≤ h' → ℓ ≤ ℓ' → ride x y h' ℓ'
  symm {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ride y x h ℓ
  trans {ι : Type} [Fintype ι] {x y z : ι → G} {h h' : H} {ℓ ℓ' : ℝ} :
    ride x y h ℓ → ride y z h' ℓ' → ride x z (h + h') (ℓ + ℓ')
  reindex {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι → G} {h : H} {ℓ : ℝ} :
    ride x y h ℓ → ∀ e f : κ ≃ ι, ride (x ∘ e) (y ∘ f) h ℓ
  of_match {ι : Type} [Fintype ι] {x y : ι → G} {ℓ : ℝ} :
    Match x y ℓ → ride x y 0 ℓ
  batch {ι κ : Type} [Fintype ι] [Fintype κ] {x y : ι × κ → G} {h : H} {ℓ : ℝ} :
    (∀ i, ride (fun k => x (i, k)) (fun k => y (i, k)) h ℓ) → ride x y h ℓ
  leftTranslate {ι : Type} [Fintype ι] {x y : ι → G} {h : H} {ℓ : ℝ} :
    (∀ a b c : G, a * b * c = a * (b * c)) → ride x y h ℓ →
      ∀ g : G, ride (g * x ·) (g * y ·) h ℓ
public def Routing.plain {G : Type} [Mul G] (P : PacketSys G) : Routing G ℝ where
  ride := Ride P
  mono := Ride.mono
  symm := Ride.symm
  trans := Ride.trans
  reindex := Ride.reindex₂
  of_match := Ride.of_match P
  batch := Ride.batch
  leftTranslate assoc := by
    let : Semigroup G := { mul := (· * ·), mul_assoc := assoc }
    exact Ride.leftTranslate
section General
variable {G H ι κ τ : Type} [Mul G] [AddCommMonoid H] [Preorder H]
    [Fintype ι] [Fintype κ] [Fintype τ] {h h' : H} {ℓ ℓ' : ℝ} {D E : ℕ}
public structure Routing.Shuttle (R : Routing G H) (x : ι → G) (y : κ → G) (h : H) (ℓ : ℝ) (D : ℕ) :
    Prop where
  pos : 0 < D
  left : Fintype.card ι ∣ D
  right : Fintype.card κ ∣ D
  ride {τ : Type} [Fintype τ] {f : τ → ι} {g : τ → κ} :
    D ∣ Fintype.card τ → EvenFibers f → EvenFibers g →
      R.ride (x ∘ f) (y ∘ g) h ℓ
variable {R : Routing G H}
theorem Routing.refl (R : Routing G H) (x : ι → G) : R.ride x x 0 0 :=
  R.of_match ⟨.refl _, by simp⟩
theorem Routing.pullback (R : Routing G H) {x y : ι → G} (t : R.ride x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    R.ride (x ∘ f) (y ∘ f) h ℓ := by
  obtain ⟨e, he⟩ := hf.exists_prod
  let d := Fintype.card κ / Fintype.card ι
  have u : R.ride (fun i : Fin d × ι => x i.2) (fun i => y i.2) h ℓ :=
    R.batch fun _ => t
  have : f = fun j => (e j).1 := funext fun j => (he j).symm
  rw [this]
  exact R.reindex u (e.trans (.prodComm _ _)) (e.trans (.prodComm _ _))
namespace Routing.Shuttle
variable {x : ι → G} {y : κ → G}
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : R.ride (x ∘ f) (y ∘ g) h ℓ) :
    Routing.Shuttle R x y h ℓ (Fintype.card τ) := by
  refine ⟨Fintype.card_pos, hf.dvd, hg.dvd, ?_⟩
  intro σ _ f' g' hd hf' hg'
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd hd
  obtain ⟨e, he⟩ := hf'.exists_perm (hf.comp ha)
  obtain ⟨d, hd⟩ := hg'.exists_perm (hg.comp ha)
  rw [funext he, funext hd]
  exact R.reindex (R.pullback t ha) e d
theorem of_ride_self [Nonempty ι] {w : ι → G} (t : R.ride x w h ℓ) :
    Routing.Shuttle R x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t
theorem of_match [Nonempty ι] (R : Routing G H) {w : ι → G}
    (hm : Match x w ℓ) :
    Routing.Shuttle R x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (R.of_match hm)
theorem refl [Nonempty ι] (R : Routing G H) (x : ι → G) :
    Routing.Shuttle R x x 0 0 (Fintype.card ι) :=
  of_ride_self (R.refl x)
theorem symm (t : Routing.Shuttle R x y h ℓ D) : Routing.Shuttle R y x h ℓ D :=
  ⟨t.pos, t.right, t.left, fun hd hf hg => R.symm (t.ride hd hg hf)⟩
theorem mono (t : Routing.Shuttle R x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Routing.Shuttle R x y h' ℓ' D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => R.mono (t.ride hd hf hg) hh hl⟩
theorem enlarge (t : Routing.Shuttle R x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Routing.Shuttle R x y h ℓ E :=
  ⟨hE, t.left.trans hd, t.right.trans hd, fun he => t.ride (hd.trans he)⟩
theorem trans_same {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' D) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') D := by
  refine ⟨t.pos, t.left, u.right, ?_⟩
  intro σ _ f g hd hf hg
  obtain ⟨a, ha⟩ := EvenFibers.exists_of_dvd (t.right.trans hd)
  exact R.trans (t.ride hd hf ha) (u.ride hd ha hg)
theorem trans {z : τ → G} (t : Routing.Shuttle R x y h ℓ D)
    (u : Routing.Shuttle R y z h' ℓ' E) :
    Routing.Shuttle R x z (h + h') (ℓ + ℓ') (D * E) := by
  have hDE := Nat.mul_pos t.pos u.pos
  exact (t.enlarge hDE (dvd_mul_right _ _)).trans_same (u.enlarge hDE (dvd_mul_left _ _))
end Routing.Shuttle
end General
theorem Routing.Shuttle.leftTranslate {G H ι κ : Type} [Semigroup G]
    [AddCommMonoid H] [Preorder H] [Fintype ι] [Fintype κ]
    {R : Routing G H} {x : ι → G} {y : κ → G} {h : H} {ℓ : ℝ} {D : ℕ}
    (t : Routing.Shuttle R x y h ℓ D) (a : G) :
    Routing.Shuttle R (a * x ·) (a * y ·) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => R.leftTranslate mul_assoc (t.ride hd hf hg) a⟩
variable {G ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    {h h' ℓ ℓ' : ℝ} {D E : ℕ}
section
variable [Mul G] {P : PacketSys G}
theorem Shuttle.toRouting {x : ι → G} {y : κ → G} (t : Shuttle P x y h ℓ D) :
    Routing.Shuttle (Routing.plain P) x y h ℓ D :=
  ⟨t.pos, t.left, t.right, t.ride⟩
theorem Routing.Shuttle.toShuttle {x : ι → G} {y : κ → G}
    (t : Routing.Shuttle (Routing.plain P) x y h ℓ D) :
    Transport.Shuttle P x y h ℓ D :=
  ⟨t.pos, t.left, t.right, t.ride⟩
theorem Ride.pullback {x y : ι → G} (t : Ride P x y h ℓ)
    {f : κ → ι} (hf : EvenFibers f) :
    Ride P (x ∘ f) (y ∘ f) h ℓ :=
  (Routing.plain P).pullback t hf
namespace Shuttle
variable {x : ι → G} {y : κ → G}
theorem of_ride [Nonempty τ] {f : τ → ι} {g : τ → κ}
    (hf : EvenFibers f) (hg : EvenFibers g) (t : Ride P (x ∘ f) (y ∘ g) h ℓ) :
    Shuttle P x y h ℓ (Fintype.card τ) :=
  (Routing.Shuttle.of_ride (R := Routing.plain P) hf hg t).toShuttle
theorem of_ride_self [Nonempty ι] {w : ι → G} (t : Ride P x w h ℓ) :
    Shuttle P x w h ℓ (Fintype.card ι) :=
  of_ride EvenFibers.id EvenFibers.id t
theorem of_match [Nonempty ι] (P : PacketSys G) {w : ι → G}
    (hm : Match x w ℓ) :
    Shuttle P x w 0 ℓ (Fintype.card ι) :=
  of_ride_self (Ride.of_match P hm)
theorem refl [Nonempty ι] (P : PacketSys G) (x : ι → G) :
    Shuttle P x x 0 0 (Fintype.card ι) :=
  of_ride_self (Ride.refl P x)
theorem symm (t : Shuttle P x y h ℓ D) : Shuttle P y x h ℓ D :=
  t.toRouting.symm.toShuttle
theorem mono (t : Shuttle P x y h ℓ D) (hh : h ≤ h') (hl : ℓ ≤ ℓ') :
    Shuttle P x y h' ℓ' D :=
  (t.toRouting.mono hh hl).toShuttle
theorem enlarge (t : Shuttle P x y h ℓ D) (hE : 0 < E) (hd : D ∣ E) :
    Shuttle P x y h ℓ E :=
  (t.toRouting.enlarge hE hd).toShuttle
theorem trans_same {z : τ → G} (t : Shuttle P x y h ℓ D)
    (u : Shuttle P y z h' ℓ' D) :
    Shuttle P x z (h + h') (ℓ + ℓ') D :=
  (t.toRouting.trans_same u.toRouting).toShuttle
theorem trans {z : τ → G} (t : Shuttle P x y h ℓ D)
    (u : Shuttle P y z h' ℓ' E) :
    Shuttle P x z (h + h') (ℓ + ℓ') (D * E) :=
  (t.toRouting.trans u.toRouting).toShuttle
end Shuttle
end
theorem Shuttle.leftTranslate [Semigroup G] {P : PacketSys G} {x : ι → G} {y : κ → G}
    (t : Shuttle P x y h ℓ D) (a : G) :
    Shuttle P (a * x ·) (a * y ·) h ℓ D :=
  (t.toRouting.leftTranslate a).toShuttle
end OAI.NumberTheory.ABC.Transport
end

-- === MOD 255: OAI.NumberTheory.ABC.Transport.ExpansionScheduleProof ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Real (exp log sqrt)
lemma level_succ (s L : ℝ) (i : ℕ) :
    level s L (i+1) = (1 + 1 / (8*s)) * level s L i := by
  unfold level
  rw [pow_succ', mul_assoc]
private def overhead (s L : ℝ) : ℝ := exp (L / (128*s))
private structure Large (s R L : ℝ) : Prop where
  s_min : 10^6 ≤ s
  bound : s ≤ R
  initial : R^8 ≤ L
namespace Large
variable {s R L : ℝ} (H : Large s R L)
include H
private lemma s_one : 1 ≤ s := (by norm_num : (1:ℝ) ≤ 10^6).trans H.s_min
private lemma s_pos : 0 < s := zero_lt_one.trans_le H.s_one
private lemma R_one : 1 ≤ R := H.s_one.trans H.bound
private lemma R_pos : 0 < R := H.s_pos.trans_le H.bound
private lemma log_overhead_large :
    1000 * R^4 ≤ L / (128*s) := by
  have hs := H.s_pos
  have hR := H.R_pos
  have h : 128000 ≤ R^3 := calc
    _ ≤ 10^6 := by norm_num
    _ ≤ R := H.s_min.trans H.bound
    _ ≤ R^3 := le_self_pow₀ H.R_one (by decide)
  rw [le_div_iff₀ (by positivity)]
  calc
    1000 * R^4 * (128*s) = 128000 * R^4 * s := by ring
    _ ≤ R^3 * R^4 * R := by gcongr; exact H.bound
    _ = R^8 := by ring
    _ ≤ L := H.initial
private lemma base_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ L / (128*s) := by
  refine le_trans ?_ H.log_overhead_large
  gcongr
  exact (pow_le_pow_right₀ H.s_one hk).trans (pow_le_pow_left₀ H.s_pos.le H.bound _)
private lemma overhead_large :
    1000 * R^4 ≤ overhead s L :=
  H.log_overhead_large.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
private lemma overhead_bound {k : ℕ} (hk : k ≤ 4) :
    1000 * s^k ≤ overhead s L :=
  (H.base_bound hk).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
private lemma overhead_one : 1 ≤ overhead s L := by
  have := H.overhead_bound (show 0 ≤ 4 by decide)
  norm_num at this
  exact (by norm_num : (1:ℝ) ≤ 1000).trans this
private lemma word_bound : exp (s^2) ≤ overhead s L := by
  rw [overhead, Real.exp_le_exp]
  exact (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 1000)).trans
    (H.base_bound (by decide))
private lemma L_min : 2 ≤ L := calc
  (2:ℝ) ≤ s := (by norm_num : (2:ℝ) ≤ 10^6).trans H.s_min
  _ ≤ R := H.bound
  _ ≤ R^8 := le_self_pow₀ H.R_one (by decide)
  _ ≤ L := H.initial
private lemma L_pos : 0 < L := zero_lt_two.trans_le H.L_min
private lemma strip_suppresses :
    strip s L * overhead s L ≤ 1 := by
  rw [strip, overhead, ← Real.exp_add, Real.exp_le_one_iff]
  have hs := H.s_pos
  field_simp
  linarith [H.L_pos]
private lemma leak_budget :
    overhead s L ^ 3 * strip s L ≤ exp (-L / (64*s)) := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  linarith [H.L_pos]
private lemma charge_budget :
    overhead s L ^ 3 / strip s L ≤ exp L := by
  rw [strip, overhead, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
  have hs := H.s_pos
  push_cast
  field_simp
  nlinarith [H.L_pos, H.s_one]
private lemma sigma_small {a σ : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : σ ≤ 2 * strip s L) : σ ≤ a / (2 * s^3) := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have hd : 0 < strip s L := Real.exp_pos _
  rw [le_div_iff₀ (by positivity), ← div_le_one apos]
  calc
    σ * (2 * s^3) / a = σ * (2 * s^3) * (1 / a) := by ring
    _ ≤ 2 * strip s L * (2 * s^3) * (1 / a) := by gcongr
    _ ≤ 2 * strip s L * (2 * R^3) * R := by gcongr
    _ = strip s L * (4 * R^4) := by ring
    _ ≤ strip s L * (1000 * R^4) := by gcongr; norm_num
    _ ≤ strip s L * overhead s L :=
        mul_le_mul_of_nonneg_left H.overhead_large hd.le
    _ ≤ 1 := H.strip_suppresses
private lemma offsets {X σ : ℝ} (hX : L ≤ X) (hσ : strip s X ≤ σ) :
    12 * s^2 / σ^2 ≤ exp (X/4) := by
  have hs := H.s_pos
  have hd : 0 < strip s X := Real.exp_pos _
  calc
    12 * s^2 / σ^2 ≤ 1000 * s^2 / strip s X ^ 2 := by gcongr; norm_num
    _ ≤ overhead s L / strip s X ^ 2 := by
        gcongr
        exact H.overhead_bound (by decide)
    _ ≤ exp (X/4) := by
        rw [overhead, strip, ← Real.exp_nat_mul, ← Real.exp_sub, Real.exp_le_exp]
        push_cast
        field_simp
        nlinarith [H.s_one, H.L_pos.trans_le hX]
private lemma leakage {a X σ N : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R)
    (hσ : strip s X ≤ σ) (hcap : N ≤ exp (s^2)) :
    N * fee s a X σ + strip s X ≤ overhead s L ^ 2 * σ := by
  have hs := H.s_pos
  have hb := H.bound
  have hR := H.R_pos
  have dpos : 0 < strip s X := Real.exp_pos _
  have spos := dpos.trans_le hσ
  have fpos : 0 < fee s a X σ := by unfold fee; positivity
  have opos : 0 < overhead s L := Real.exp_pos _
  have he : 3 + 10 * R^4 ≤ overhead s L := by
    refine le_trans ?_ H.overhead_large
    linarith [one_le_pow₀ H.R_one (n := 4)]
  calc
    _ ≤ overhead s L * fee s a X σ + overhead s L * strip s X :=
      add_le_add (mul_le_mul_of_nonneg_right (hcap.trans H.word_bound) fpos.le)
        (le_mul_of_one_le_left dpos.le H.overhead_one)
    _ = overhead s L * (3 * strip s X + 10 * s^3 * σ * (1 / a)) := by
        unfold fee
        ring
    _ ≤ overhead s L * (3 * σ + 10 * R^3 * σ * R) := by gcongr
    _ = overhead s L * (3 + 10 * R^4) * σ := by ring
    _ ≤ overhead s L * overhead s L * σ := by gcongr
    _ = overhead s L ^ 2 * σ := by rw [sq]
private lemma charge_le {X σ q m ν : ℝ}
    (hX : L ≤ X) (hσ : strip s X ≤ σ) (hq : 0 ≤ q) (hm : 0 ≤ m) (hν : 0 ≤ ν)
    (hnodes : m ≤ 12 * s^2 / σ^2) (hsamples : ν ≤ σ * q) :
    charge X m ν ≤ overhead s L * q * (X / σ) := by
  have hx := H.L_min.trans hX
  have xpos := zero_lt_two.trans_le hx
  have hm' : m ≤ exp (2*X) := by
    refine (hnodes.trans (H.offsets hX hσ)).trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hlog : log (2 + m + exp (2 * X)) ≤ 3 * X := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ 3 * exp (2 * X) := by linarith [Real.add_one_le_exp (2*X)]
      _ ≤ exp X * exp (2 * X) := by
        gcongr
        linarith [Real.add_one_le_exp X]
      _ = exp (3 * X) := by rw [← Real.exp_add]; ring_nf
  have spos : 0 < σ := (show 0 < strip s X from Real.exp_pos _).trans_le hσ
  have bound : 360 * s^2 ≤ overhead s L :=
    (mul_le_mul_of_nonneg_right (by norm_num : (360:ℝ) ≤ 1000) (sq_nonneg _)).trans
      (H.overhead_bound (by decide))
  calc
    charge X m ν ≤ 10 * m * ν * (3 * X) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 10 * (12 * s^2 / σ^2) * (σ * q) * (3 * X) := by gcongr
    _ = 360 * s^2 * q * (X / σ) := by field_simp; ring
    _ ≤ overhead s L * q * (X / σ) := by gcongr
private lemma funded {a X Y w : ℝ}
    (apos : 0 < a) (ha : 1 / a ≤ R)
    (hX : L ≤ X) (hY : X ≤ Y) (hw : w = sqrt (X / Y)) :
    Funded s a X (strip s X + strip s L * w)
      (overhead s L ^ 2 * (Y / strip s L) * w)
      (overhead s L ^ 2 * (strip s X + strip s L * w)) := by
  let σ := strip s X + strip s L * w
  have xs := H.L_pos.trans_le hX
  have ys := xs.trans_le hY
  have ds : 0 < strip s L := Real.exp_pos _
  have dx : 0 < strip s X := Real.exp_pos _
  have wp : 0 < w := hw.symm ▸ Real.sqrt_pos.2 (by positivity)
  have wu : w ≤ 1 := by rw [hw, Real.sqrt_le_one]; exact (div_le_one ys).mpr hY
  have hs := H.s_pos
  have hσ : strip s X ≤ σ := le_add_of_nonneg_right (by positivity)
  have sp := dx.trans_le hσ
  have σu : σ ≤ 2 * strip s L := by
    rw [two_mul]
    refine add_le_add ?_ (mul_le_of_le_one_right ds.le wu)
    unfold strip
    gcongr
  refine ⟨?_, sp, H.sigma_small apos ha σu, ?_, H.offsets hX hσ, ?_, ?_⟩
  · exact (pow_le_pow_left₀ hs.le H.bound 4).trans
      ((pow_le_pow_right₀ H.R_one (show 4 ≤ 8 by decide)).trans (H.initial.trans hX))
  · have ov : 2 ≤ overhead s L := by
      have := H.overhead_bound (show 0 ≤ 4 by decide)
      norm_num at this
      linarith
    refine σu.trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ov ds.le).trans H.strip_suppresses
  · intro N q m ν hN hcap hq hm hν hnodes hsamples
    have rat : X / σ ≤ Y / strip s L * w := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ sp ds]
      have ws : w^2 = X / Y := hw.symm ▸ Real.sq_sqrt (by positivity)
      have eq : Y * w^2 = X := by rw [ws]; field_simp
      calc
        X * strip s L = Y * w * (strip s L * w) := by linear_combination -strip s L * eq
        _ ≤ Y * w * σ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left dx.le) (by positivity)
    have op : 0 < overhead s L := Real.exp_pos _
    have cap := hcap.trans H.word_bound
    calc
      _ ≤ N * (overhead s L * q * (X / σ)) :=
        mul_le_mul_of_nonneg_left (H.charge_le hX hσ hq hm hν hnodes hsamples) hN
      _ ≤ overhead s L * (overhead s L * q * (Y / strip s L * w)) := by gcongr
      _ = _ := by ring
  · intro N _ hcap
    exact H.leakage apos ha hσ hcap
private lemma level_mono : Monotone (level s L) := by
  have hs := H.s_pos
  intro i j hij
  unfold level
  apply mul_le_mul_of_nonneg_right _ H.L_pos.le
  exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hij
private lemma le_level (i : ℕ) : L ≤ level s L i := by
  have := H.level_mono (Nat.zero_le i)
  simpa only [level, pow_zero, one_mul] using this
private lemma strip_step (i : ℕ) :
    2 * strip s (level s L (i+1)) ≤ strip s (level s L i) := by
  have hs := H.s_pos
  have h : 128 * s^2 ≤ level s L i := by
    refine (le_trans ?_ (H.base_bound (show 2 ≤ 4 by decide))).trans ?_
    · gcongr; norm_num
    · exact (div_le_self H.L_pos.le
        (one_le_mul_of_one_le_of_one_le (by norm_num) H.s_one)).trans (H.le_level i)
  rw [level_succ]
  calc
    _ ≤ exp 1 * strip s ((1 + 1 / (8*s)) * level s L i) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [strip, strip, ← Real.exp_add, Real.exp_le_exp]
      field_simp
      linarith
private lemma sum_strip (j : ℕ) :
    (∑ i ∈ Finset.range j, strip s (level s L i)) ≤ 2 * strip s L := by
  let f (i : ℕ) := 2 * strip s (level s L i)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f i - f (i+1)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      unfold f
      linarith [H.strip_step i]
    _ = f 0 - f j := Finset.sum_range_sub' f j
    _ ≤ _ := by
      unfold f
      rw [show level s L 0 = L from by simp [level]]
      exact sub_le_self _ (mul_nonneg (by norm_num) (Real.exp_pos _).le)
private lemma sqrt_step (Y : ℝ) (i : ℕ) :
    sqrt (level s L i / Y) ≤
      32*s * sqrt (level s L (i+1) / Y) - 32*s * sqrt (level s L i / Y) := by
  have hs := H.s_pos
  have a : 1 + 1 / (32*s) ≤ sqrt (1 + 1 / (8*s)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    field_simp
    linarith [H.s_one]
  have b : 1 ≤ 32*s * sqrt (1 + 1 / (8*s)) - 32*s := by
    rw [← le_sub_iff_add_le'] at a
    rw [div_le_iff₀ (by positivity)] at a
    linarith
  rw [level_succ, mul_div_assoc, Real.sqrt_mul (by positivity)]
  rw [← mul_assoc, ← sub_mul]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) b
private lemma sum_sqrt (j : ℕ) :
    (∑ i ∈ Finset.range j, sqrt (level s L i / level s L j)) ≤ 32*s := by
  have hs := H.s_pos
  let f (i : ℕ) := 32*s * sqrt (level s L i / level s L j)
  calc
    _ ≤ ∑ i ∈ Finset.range j, (f (i+1) - f i) :=
      Finset.sum_le_sum (fun i _ => H.sqrt_step _ i)
    _ = f j - f 0 := Finset.sum_range_sub f j
    _ ≤ 32*s := by
      unfold f
      rw [div_self (H.L_pos.trans_le (H.le_level j)).ne', Real.sqrt_one, mul_one]
      exact sub_le_self _ (by positivity)
private lemma schedule {a : ℝ} (apos : 0 < a) (ha : 1 / a ≤ R) (j : ℕ) :
    ScheduledWithLowerBound s a L j := by
  let Y := level s L j
  let w (i : ℕ) := sqrt (level s L i / Y)
  let σ (i : ℕ) := strip s (level s L i) + strip s L * w i
  have yp : 0 < Y := H.L_pos.trans_le (H.le_level j)
  have dp : 0 < strip s L := Real.exp_pos _
  have wo : (∑ i ∈ Finset.range j, w i) + 2 ≤ overhead s L := by
    refine le_trans ?_ (H.overhead_bound (show 1 ≤ 4 by decide))
    rw [pow_one]
    have hw : (∑ i ∈ Finset.range j, w i) ≤ 32*s := H.sum_sqrt j
    linarith [H.s_one]
  refine ⟨σ, fun i => overhead s L ^ 2 * (Y / strip s L) * w i,
    fun i => overhead s L ^ 2 * σ i, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => le_add_of_nonneg_left (Real.exp_pos _).le
  · intro i hi
    exact H.funded apos ha (H.le_level i) (H.level_mono hi.le) rfl
  · rw [← Finset.mul_sum]
    calc
      _ ≤ overhead s L ^ 2 * (Y / strip s L) * overhead s L := by
        gcongr; linarith
      _ = Y * (overhead s L ^ 3 / strip s L) := by ring
      _ ≤ Y * exp L := mul_le_mul_of_nonneg_left H.charge_budget yp.le
  · rw [← Finset.mul_sum]
    have hσ : (∑ i ∈ Finset.range j, σ i) ≤ overhead s L * strip s L := by
      unfold σ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2 * strip s L + strip s L * ∑ i ∈ Finset.range j, w i := by
          gcongr
          exact H.sum_strip j
        _ = ((∑ i ∈ Finset.range j, w i) + 2) * strip s L := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right wo dp.le
    refine le_trans ?_ H.leak_budget
    rw [pow_succ _ 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hσ (sq_nonneg _)
end Large
theorem scheduled_with_lower_bound {s a R L : ℝ} (hs : 10^6 ≤ s) (apos : 0 < a)
    (hsR : s ≤ R) (ha : 1 / a ≤ R) (hL : R^8 ≤ L) (j : ℕ) :
    ScheduledWithLowerBound s a L j :=
  Large.schedule ⟨hs, hsR, hL⟩ apos ha j
theorem scheduled {s a R L : ℝ} (hs : 10^6 ≤ s) (apos : 0 < a)
    (hsR : s ≤ R) (ha : 1 / a ≤ R) (hL : R^8 ≤ L) (j : ℕ) :
    Scheduled s a L j := by
  obtain ⟨σ, h, ℓ, _, budgets⟩ := scheduled_with_lower_bound hs apos hsR ha hL j
  exact ⟨σ, h, ℓ, budgets⟩
end OAI.NumberTheory.ABC.Transport.Expansion
end
end

-- === MOD 256: OAI.NumberTheory.ABC.Transport.ExpansionPath ===
section
namespace OAI.NumberTheory.ABC.Transport.Expansion
open Decoder Filter
open Real (exp log)
section Word
variable {C : Type} [AddCommMonoid C] [Preorder C]
private lemma batch_right {H : Type} [Group H] {R : Routing H C}
    {A B : Type} [Fintype A] [Fintype B]
    {x y : A × B → H} {h : C} {ℓ : ℝ}
    (hb : ∀ b, R.ride (fun a => x (a,b)) (fun a => y (a,b)) h ℓ) :
    R.ride x y h ℓ := by
  have r : R.ride (x ∘ Prod.swap) (y ∘ Prod.swap) h ℓ :=
    R.batch hb
  exact R.reindex r (Equiv.prodComm A B) (Equiv.prodComm A B)
variable (boxes : BoxTheorems)
variable {s : ℕ} {R : Routing (G s ℤ) C}
variable {J : Type} [Fintype J]
public structure Lines (R : Routing (G s ℤ) C) (node : J → ℤ) (X : ℝ)
    (h : C) (ℓ : ℝ) : Prop where
  small (j : J) : |(node j : ℝ)| ≤ exp (X/4)
  ride (i : Fin s) (x : G s ℤ) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * X)) :
    R.ride (fun j => x * simple i (node j))
      (fun j => x * simple i t * simple i (node j)) h ℓ
variable {node : J → ℤ} {X : ℝ} {h : C} {ℓ : ℝ}
private lemma letter
    (lines : Lines R node X h ℓ)
    (i : Fin s) (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * X))
    (x y : Box s X → G s ℤ)
    (hxy : ∀ g, y g = x g * simple i t)
    (hx : ∀ j, Match x (fun g => x g * simple i (node j)) (strip s X))
    (hy : ∀ j, Match y (fun g => y g * simple i (node j)) (strip s X)) :
    R.ride (fun gj : Box s X × J => x gj.1) (fun gj => y gj.1)
      h (strip s X + ℓ + strip s X) := by
  let withOffset (z : Box s X → G s ℤ) (gj : Box s X × J) :=
    z gj.1 * simple i (node gj.2)
  have into : R.ride (fun gj => x gj.1) (withOffset x) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hx j))
  have along : R.ride (withOffset x) (withOffset y) h ℓ := by
    apply R.batch
    intro g
    change R.ride (fun j => x g * simple i (node j)) (fun j => y g * simple i (node j)) h ℓ
    rw [hxy]
    exact lines.ride i (x g) t ht
  have out : R.ride (withOffset y) (fun gj => y gj.1) 0 (strip s X) :=
    batch_right (fun j => R.of_match (hy j).symm)
  simpa only [zero_add, add_zero] using R.trans (R.trans into along) out
include boxes
variable {Y : ℝ}
private lemma word (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ)
    (u : Box s Y) :
    R.ride (fun gj : Box s X × J => gj.1.val)
      (fun gj => gj.1.val * u.val)
      (wordLength s • h)
      (wordLength s * (strip s X + ℓ + strip s X)) := by
  obtain ⟨F, h0, hend, steps, stable⟩ := boxes.exists_word hs hX hY u
  rw [← hend]
  generalize wordLength s = k
  induction k with
  | zero =>
    simp only [h0, mul_one, Nat.cast_zero, zero_mul, zero_smul]
    exact R.refl _
  | succ k ih =>
    obtain ⟨i, t, ht, step⟩ := steps k
    simp only [Nat.cast_succ, add_mul, one_mul, succ_nsmul]
    refine R.trans ih ?_
    exact letter lines i t ht
      (fun g => g.val * F k) (fun g => g.val * F (k+1))
      (fun g => by rw [step, mul_assoc])
      (fun j => stable k i _ (lines.small j))
      (fun j => stable (k+1) i _ (lines.small j))
lemma word_shuttle [Nonempty J] (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X) (lines : Lines R node X h ℓ) :
    Routing.Shuttle R (fun g : Box s X => g.val) (fun u : Box s Y => u.val)
      (wordLength s • h)
      (wordLength s * (strip s X + ℓ + strip s X) + strip s X)
      (Fintype.card (Box s Y × Box s X × J)) := by
  let start (ugj : Box s Y × Box s X × J) := ugj.2.1.val
  let mid (ugj : Box s Y × Box s X × J) := ugj.2.1.val * ugj.1.val
  let stop (ugj : Box s Y × Box s X × J) := ugj.1.val
  have follow : R.ride start mid
      (wordLength s • h) (wordLength s * (strip s X + ℓ + strip s X)) :=
    R.batch (word boxes hs hX hY lines)
  have matchEnd : R.ride mid stop 0 (strip s X) :=
    batch_right (fun gj => R.of_match (boxes.match_mul hs hX hY gj.1))
  apply Routing.Shuttle.of_ride
    (f := Prod.fst ∘ Prod.snd) (g := Prod.fst)
    (EvenFibers.comp EvenFibers.fst EvenFibers.snd) EvenFibers.fst
  simpa only [add_zero] using! R.trans follow matchEnd
end Word
section Path
variable (boxes : BoxTheorems) (lines : Hermite.Spec)
variable {s : ℕ} (hs : 1000 ≤ s) {a : ℝ} (apos : 0 < a) (amax : a ≤ 1 / 4)
include boxes lines hs apos amax
private lemma step {X Y σ h ℓ : ℝ}
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X)
    (budget : Funded s a X σ h ℓ) :
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ D : ℕ, D ≤ q^2 ∧
        Shuttle P (fun g : Box s X => g.val) (fun u : Box s Y => u.val)
          (q * h) ℓ D := by
  have room : ∀ᶠ q : ℕ in atTop,
      (Fintype.card (Box s Y) : ℝ) * (Fintype.card (Box s X) * exp (X/4)) ≤ q :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [lines (by omega : 2 ≤ s) apos amax budget.pos budget.small, room]
    with q hermite hq
  intro P hP
  obtain ⟨m, ν, mp, νp, nodes, samples, moves⟩ := hermite P hP
  have : Nonempty (Fin m) := ⟨⟨0, mp⟩⟩
  have : Nonempty (Fin ν) := ⟨⟨0, νp⟩⟩
  have mb := nodes.trans budget.offsets
  have hlines : Lines (Routing.plain P) (fun j : Fin m × Fin ν => (j.1.val : ℤ))
      X (charge X m ν) (10 * (s : ℝ)^3 * σ / a) := by
    constructor
    · intro j
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact le_trans (Nat.cast_le.mpr j.1.isLt.le) mb
    · intro i x t ht
      have r := moves i x t
      simp only [simple_add, ← mul_assoc] at r
      refine Ride.mono r ?_ le_rfl
      unfold charge
      gcongr
  have ride := word_shuttle boxes hs budget.scale hY hlines
  refine ⟨_, ?_, Shuttle.mono ride.toShuttle ?_ ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have νb : (ν : ℝ) ≤ q :=
      samples.trans (mul_le_of_le_one_left (by positivity) budget.tiny)
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    calc
      _ ≤ Fintype.card (Box s Y) * (Fintype.card (Box s X) * (exp (X/4) * q)) := by
        gcongr
      _ ≤ (q : ℝ)^2 := by
        rw [← mul_assoc (Fintype.card (Box s X) : ℝ), ← mul_assoc, sq]
        gcongr
  · rw [nsmul_eq_mul]
    exact budget.height (by positivity) (boxes.wordLength_le hs)
      (by positivity) (by positivity) (by positivity) nodes samples
  · exact budget.leakage (by positivity) (boxes.wordLength_le hs)
private lemma path {L : ℝ} {σ h ℓ : ℕ → ℝ} (j : ℕ)
    (budget : ∀ i < j, Funded s a (level s L i) (σ i) (h i) (ℓ i)) :
    ∀ᶠ q : ℕ in atTop, ∀ P : PacketSys (G s ℤ), P.Strong a q →
      ∃ D : ℕ, D ≤ q^(1+2*j) ∧
        Shuttle P (fun g : Box s L => g.val) (fun u : Box s (level s L j) => u.val)
          (q * ∑ i ∈ Finset.range j, h i) (∑ i ∈ Finset.range j, ℓ i) D := by
  induction j with
  | zero =>
    rw [show level (s : ℝ) L 0 = L from by simp [level]]
    simp only [Nat.add_zero, pow_one, Finset.range_zero, Finset.sum_empty, mul_zero]
    filter_upwards [eventually_ge_atTop (Fintype.card (Box s L))] with q hq
    exact fun P _ => ⟨_, hq, Shuttle.refl _ _⟩
  | succ j ih =>
    have last := step boxes lines hs apos amax (level_succ (s : ℝ) L j)
      (budget j (Nat.lt_succ_self _))
    filter_upwards [ih (fun i hi => budget i (Nat.lt_succ_of_lt hi)), last] with q pre post
    intro P hP
    obtain ⟨_, size₁, ride₁⟩ := pre P hP
    obtain ⟨_, size₂, ride₂⟩ := post P hP
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add (q : ℝ)]
    refine ⟨_, ?_, Shuttle.trans ride₁ ride₂⟩
    rw [Nat.mul_succ, ← add_assoc, pow_add]
    exact Nat.mul_le_mul size₁ size₂
end Path
theorem of_geometry_hermite (boxes : BoxTheorems) (lines : Hermite.Spec) :
    Spec := by
  intro s a R L hs apos amax hsR ha hL j L' hL'
  change L' = level s L j at hL'
  subst L'
  have hs' : (10:ℝ)^6 ≤ s := by exact_mod_cast hs
  obtain ⟨σ, h, ℓ, pointwise, height, leak⟩ := scheduled hs' apos hsR ha hL j
  refine ⟨1 + 2*j, ?_⟩
  filter_upwards [path boxes lines (by omega) apos amax j pointwise] with q path_q
  intro P hP
  obtain ⟨_, size, ride⟩ := path_q P hP
  refine ⟨_, size, Shuttle.mono ride ?_ leak⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left height (by positivity)
end OAI.NumberTheory.ABC.Transport.Expansion
end

-- === MOD 257: OAI.NumberTheory.ABC.Transport.BoxWord ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.BoxAux
open scoped Pointwise
open Decoder OAI.LinearAlgebra
variable {s : ℕ}
section
variable {R : Type*} [CommRing R]
theorem elem_commutator (r : Root s) (k : r.Mid) (x y : R) :
    (r.left k).elem x * (r.right k).elem y *
      ((r.left k).elem x)⁻¹ * ((r.right k).elem y)⁻¹ =
    r.elem (x * y) := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  apply Unitriangular.toMatrix_injective
  simp only [Unitriangular.toMatrix_mul, Root.mat_elem, Matrix.transvection,
    Root.left_i, Root.left_j,
    Root.right_i, Root.right_j, mul_add, mul_one, add_mul, one_mul,
    Matrix.single_mul_single_same, ne_eq, k.property.2.ne', not_false_eq_true,
    Matrix.single_mul_single_of_ne, add_zero, r.lt.ne']
  ac_rfl
theorem mem_pow_card_root (S : Set (G s R)) (g : G s R)
    (h : ∀ r : Root s, r.elem (Decoder.entry g r) ∈ S) :
    g ∈ S ^ Fintype.card (Root s) := by
  let part (t : Finset (Root s)) : G s R :=
    G.ofEntry fun r => if r ∈ t then Decoder.entry g r else 0
  suffices hall : ∀ t, part t ∈ S ^ t.card by
    simpa [part] using hall Finset.univ
  intro t
  induction t using Finset.induction_on_max_value Root.i with
  | empty =>
    simp only [Finset.card_empty, pow_zero, Set.mem_one]
    apply entry_ext
    intro r
    simp [part]
  | insert r t hr hmax ih =>
    rw [Finset.card_insert_of_notMem hr, pow_succ']
    refine ⟨_, h r, _, ih, entry_ext ?_⟩
    intro q
    rw [entry_mul, Finset.sum_eq_zero, add_zero]
    · by_cases he : r = q
      · subst q; simp [part, Root.entry_elem, hr]
      · simp [part, Root.entry_elem, he, Ne.symm he]
    · intro k _
      rw [Root.entry_elem]
      split
      · subst r
        have hn : q.right k ∉ t := fun ht => k.property.1.not_ge (hmax _ ht)
        simp [part, hn]
      · exact zero_mul _
end
private theorem simple_of_step_one (r : Root s) (h : r.step = 1) :
    ∃ i, r = Root.simple i := by
  unfold Root.step at h
  refine ⟨⟨r.i.val, by omega⟩, Root.ext (Fin.ext rfl) (Fin.ext ?_)⟩
  change _ = r.i.val + 1
  omega
private theorem split_right (r : Root s) (h : 1 < r.step) :
    ∃ k : r.Mid, (r.right k).step = 1 := by
  unfold Root.step at h
  refine ⟨⟨⟨r.j.val - 1, by omega⟩, ?_, ?_⟩, ?_⟩
  · change r.i.val < r.j.val - 1
    omega
  · change r.j.val - 1 < r.j.val
    omega
  · change r.j.val - (r.j.val - 1) = 1
    omega
public def letters (s M : ℕ) : Set (G s ℤ) :=
  {z | ∃ (i : Fin s) (t : ℤ), t.natAbs ≤ M ∧ z = simple i t}
theorem one_letters (s M : ℕ) [NeZero s] : 1 ∈ letters s M :=
  ⟨0, 0, Nat.zero_le _, (simple_zero _).symm⟩
theorem inv_letters_pow {M n : ℕ} {z : G s ℤ} (h : z ∈ letters s M ^ n) :
    z⁻¹ ∈ letters s M ^ n := by
  have hs : (letters s M)⁻¹ ⊆ letters s M := by
    rintro x ⟨i, t, ht, hz⟩
    exact ⟨i, -t, by simpa using ht, by rw [simple_neg, ← hz, inv_inv]⟩
  refine Set.pow_subset_pow_left hs ?_
  simpa only [inv_pow, Set.inv_mem_inv] using h
private theorem comm_cost (r : Root s) (k : r.Mid) {M m : ℕ} {x y : ℤ}
    (hx : (r.left k).elem x ∈ letters s M ^ m)
    (hy : (r.right k).elem y ∈ letters s M ^ m) :
    r.elem (x * y) ∈ letters s M ^ (4 * m) := by
  rw [← elem_commutator r k, show 4 * m = m + m + m + m by omega,
    pow_add, pow_add, pow_add]
  exact Set.mul_mem_mul
    (Set.mul_mem_mul (Set.mul_mem_mul hx hy) (inv_letters_pow hx)) (inv_letters_pow hy)
theorem elem_cost [NeZero s] {M : ℕ} (hM : 0 < M)
    (w : ℕ) (r : Root s) (hw : r.step ≤ w) (n : ℕ) (hn : n ≤ M ^ r.step) :
    r.elem (n : ℤ) ∈ letters s M ^ (8 ^ w : ℕ) := by
  induction w generalizing r n with
  | zero => have := r.step_pos; omega
  | succ w ih =>
    rcases (Nat.succ_le_of_lt r.step_pos).eq_or_lt with he | he
    · obtain ⟨i, rfl⟩ := simple_of_step_one r he.symm
      apply Set.subset_pow (one_letters ..) (pow_ne_zero _ (by decide))
      exact ⟨i, n, by simpa using hn, rfl⟩
    obtain ⟨k, hright⟩ := split_right r he
    have hpair (x y : ℕ) (hx : x ≤ M ^ (r.left k).step) (hy : y ≤ M) :
        r.elem ((x * y : ℕ) : ℤ) ∈ letters s M ^ (4 * 8 ^ w : ℕ) := by
      rw [Nat.cast_mul]
      exact comm_cost r k
        (ih _ (by have := r.step_left_lt k; omega) _ hx)
        (ih _ (by omega) _ (by simpa only [hright, pow_one] using hy))
    have hq : n / M ≤ M ^ (r.left k).step := Nat.div_le_of_le_mul (by
      rw [← pow_succ', ← hright, r.step_add]
      exact hn)
    rw [show n = n / M * M + 1 * (n % M) by rw [one_mul, Nat.div_add_mod'],
      Nat.cast_add, Root.elem_add,
      show (8 : ℕ) ^ (w + 1) = 4 * 8 ^ w + 4 * 8 ^ w by rw [pow_succ]; omega,
      pow_add]
    exact Set.mul_mem_mul (hpair _ _ hq le_rfl)
      (hpair 1 _ (Nat.one_le_pow _ _ hM) (Nat.mod_lt _ hM).le)
theorem prefixes {α : Type*} [Monoid α] (S : Set α) (hone : 1 ∈ S)
    {x : α} {n : ℕ} (h : x ∈ S ^ n) :
    ∃ F : ℕ → α, F 0 = 1 ∧ F n = x ∧
      (∀ k, F k ∈ S ^ n) ∧ ∀ k, ∃ z ∈ S, F (k + 1) = F k * z := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Set.mem_one] at h
    refine ⟨fun _ => 1, rfl, h.symm, fun _ => Set.one_mem_pow hone, fun _ => ?_⟩
    exact ⟨1, hone, (one_mul _).symm⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨F, h0, hn, he, hs⟩ := ih hb
    let F' : ℕ → α
      | 0 => 1
      | k + 1 => a * F k
    refine ⟨F', rfl, congrArg (a * ·) hn, ?_, ?_⟩
    · rintro (_ | k)
      · exact Set.one_mem_pow hone
      rw [pow_succ']
      exact Set.mul_mem_mul ha (he k)
    · rintro (_ | k)
      · exact ⟨a, ha, by simp [F', h0]⟩
      obtain ⟨z, hz, hF⟩ := hs k
      exact ⟨z, hz, by simp [F', hF, mul_assoc]⟩
end OAI.NumberTheory.ABC.Transport.BoxAux
end
end

-- === MOD 258: OAI.NumberTheory.ABC.Transport.BoxMain ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport
open scoped Pointwise
open Real Decoder BoxAux
variable {s : ℕ} {L d : ℝ}
private theorem length_bound (hs : (1000 : ℝ) ≤ s) :
    (wordLength s : ℝ) ≤ exp ((s : ℝ) ^ 2) := by
  simpa [wordLength] using budget_length hs
private theorem mask_cost [NeZero s] (u : Box s L) :
    u.val ∈ letters s ⌈exp L⌉₊ ^ wordLength s := by
  have hm : 0 < ⌈exp L⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
  unfold wordLength
  rw [mul_comm, pow_mul]
  apply Set.pow_subset_pow_right (Set.one_mem_pow (one_letters ..)) (Box.root_card_aux s)
  apply mem_pow_card_root
  intro r
  rw [Box.entry_val]
  apply elem_cost hm s r r.step_le
  rw [← Nat.cast_le (α := ℝ), Nat.cast_pow]
  apply (u.coord_lt r).le.trans
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _
private theorem bound_elem (hL : 0 ≤ L) {t : ℤ} {E : ℝ}
    (h : |(t : ℝ)| ≤ exp (E + L)) (r : Root s) :
    Bound (dil L (r.elem t) - 1) E := by
  apply bound_dil_sub
  intro q
  rw [Root.entry_elem]
  split
  · apply h.trans
    have : (1 : ℝ) ≤ q.step := by exact_mod_cast q.step_pos
    gcongr
    exact le_mul_of_one_le_left hL this
  · simp only [Int.cast_zero, abs_zero]
    positivity
private theorem size_letter (sc : Scales s L d) {t : ℤ}
    (h : t.natAbs ≤ ⌈exp (L + d)⌉₊) :
    |(t : ℝ)| ≤ exp (1 + (L + d)) :=
  le_trans (by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact Nat.cast_le.mpr h)
    (ceil_exp_le (add_nonneg sc.L_nonneg sc.d_nonneg))
private theorem bound_prefix (sc : Scales s L d) {g : G s ℤ}
    (h : g ∈ letters s ⌈exp (L + d)⌉₊ ^ wordLength s) :
    Bound (dil L g) (L / 4) := by
  apply bound_pow sc _ (length_bound sc.s_ge) h
  rintro _ ⟨i, t, ht, rfl⟩
  apply Bound.of_sub _ (add_nonneg zero_le_one sc.d_nonneg)
  apply bound_elem sc.L_nonneg
  rw [add_assoc, add_comm d]
  exact size_letter sc ht
private theorem node_match (sc : Scales s L d) {g : G s ℤ}
    (h : g ∈ letters s ⌈exp (L + d)⌉₊ ^ wordLength s)
    (i : Fin s) (j : ℤ) (hj : |(j : ℝ)| ≤ exp (L / 4)) :
    Match (fun x : Box s L => x.val * g) (fun x => x.val * g * simple i j)
      (exp (-(d / 2))) := by
  have hb : Bound (dil L (g * simple i j * g⁻¹) - 1) (-d) := by
    apply bound_conj sc _ (bound_prefix sc h)
      (bound_prefix sc (inv_letters_pow h))
    apply bound_elem sc.L_nonneg
    rwa [show -L + L / 4 + L = L / 4 by ring]
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using
    ((Box.match_right sc hb).symm.map (· * g))
private theorem leak_eq : -L / (16 * s) = -(L / (8 * s) / 2) := by
  ring
private theorem step_eq :
    (1 + 1 / (8 * (s : ℝ))) * L = L + L / (8 * s) := by ring
theorem boxTheorems : BoxTheorems where
  wordLength_le hs := length_bound (by exact_mod_cast hs)
  log_card hs hL := Box.card_bound (Scales.of_ge hs hL)
  match_central hs hL y hy := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Match.symm
    apply Box.match_left sc
    apply bound_elem sc.L_nonneg
    exact hy.trans (exp_le_exp.mpr (by linarith only [sc.large_gap, sc.d_nonneg]))
  match_mul {s L L'} hs hL hL' g := by
    rw [leak_eq]
    have sc := Scales.of_ge hs hL
    apply Box.match_left sc
    rw [hL', step_eq]
    simpa only [sub_add_eq_sub_sub, sub_self, zero_sub] using
      g.bound_box_sub (le_add_of_nonneg_right sc.d_nonneg)
  exists_word {s L L'} hs hL hL' u := by
    have : NeZero s := ⟨by omega⟩
    have sc := Scales.of_ge hs hL
    rw [step_eq] at hL'
    subst L'
    obtain ⟨F, h0, hend, hmem, hstep⟩ :=
      prefixes _ (one_letters ..) (mask_cost u)
    refine ⟨F, h0, hend, ?_, ?_⟩
    · intro k
      obtain ⟨_, ⟨i, t, ht, rfl⟩, he⟩ := hstep k
      exact ⟨i, t, (size_letter sc ht).trans (exp_le_exp.mpr sc.gap_size), he⟩
    · intro k i j hj
      rw [leak_eq]
      exact node_match sc (hmem k) i j hj
end OAI.NumberTheory.ABC.Transport
end
end

-- === MOD 259: OAI.NumberTheory.Transcendence.Hermite ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Hermite
open Polynomial
variable {K ι : Type*} [Field K] [Fintype ι]
theorem sum_multiplicity_le (p : K[X]) {x : ι → K} (hx : Function.Injective x) :
    ∑ i, p.rootMultiplicity (x i) ≤ p.natDegree := by
  classical
  rw [← Finset.sum_image (f := fun a => p.rootMultiplicity a) hx.injOn]
  let s := Finset.univ.image x
  calc
    _ ≤ ∑ a ∈ s ∪ p.roots.toFinset, p.rootMultiplicity a :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        (fun _ _ _ => Nat.zero_le _)
    _ = Multiset.card p.roots := by
      simp_rw [← count_roots]
      exact Multiset.sum_count_eq_card
        (fun a ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))
    _ ≤ _ := card_roots' _
variable {x : ι → K} {m : ι → ℕ}
theorem zero_of_high_multiplicity [CharZero K] (hx : Function.Injective x)
    (p : K[X]) (hd : p.degree < ↑(∑ i, m i : ℕ))
    (h : ∀ i n, n < m i → (derivative^[n] p).eval (x i) = 0) :
    p = 0 := by
  by_contra hp
  rw [degree_eq_natDegree hp, Nat.cast_lt] at hd
  refine (lt_of_le_of_lt (sum_multiplicity_le p hx) hd).not_ge
    (Finset.sum_le_sum fun i _ => ?_)
  by_contra! hi
  exact (lt_rootMultiplicity_of_isRoot_iterate_derivative hp
    (fun n hn => h i n (hn.trans_lt hi))).false
variable (x m) (N : ℕ)
public def jets : (Fin N → K) →ₗ[K] (i : ι) → Fin (m i) → K where
  toFun a i n := ∑ r : Fin N, a r *
    (r.val.descFactorial n.val * x i ^ (r.val - n.val))
  map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_assoc, Finset.mul_sum]
variable {x m N} [CharZero K]
theorem jets_injective (hx : Function.Injective x) (hm : N ≤ ∑ i, m i) :
    Function.Injective (jets x m N) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h : ∑ r : Fin N, C (a r) * X ^ r.val = 0 := by
    refine zero_of_high_multiplicity (m := m) hx _ ?_ ?_
    · rw [degree_lt_iff_coeff_zero]
      intro n hn
      rw [finsetSum_coeff]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [coeff_C_mul, coeff_X_pow, if_neg (r.isLt.trans_le (hm.trans hn)).ne', mul_zero]
    · intro i n hn
      simp only [iterate_derivative_sum, iterate_derivative_C_mul,
        iterate_derivative_X_pow_eq_C_mul, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      exact congrFun (congrFun ha i) ⟨n, hn⟩
  funext r
  have := congrArg (fun p => coeff p r.val) h
  simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_injective.eq_iff] using this
theorem jets_bijective (hx : Function.Injective x) (hm : N = ∑ i, m i) :
    Function.Bijective (jets x m N) := by
  have h := jets_injective hx hm.le
  exact ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_pi_fintype, hm])).mp h⟩
end OAI.NumberTheory.Transcendence.Hermite
end
end

-- === MOD 260: OAI.NumberTheory.ABC.Transport.HermiteMatrix ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial
public abbrev Slot (m ν : ℕ) := Fin m × Fin ν
variable {R : Type*} [CommRing R] {m ν : ℕ}
public def sample (x : R) : R[X] →ₗ[R] (Slot m ν → R) :=
  LinearMap.pi fun j => (lcoeff R j.2.val).comp (taylor (x + j.1.val))
public def fundamental (R : Type*) [CommRing R] (j : Slot m ν) : R[X] :=
  (X - C (j.1.val : R)) ^ j.2.val *
    ∏ k ∈ Finset.univ.erase j.1, (X - C (k.val : R)) ^ ν
public def matrix (x : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => sample x (fundamental R j) i
lemma sample_apply (x : R) (f : R[X]) (j : Slot m ν) :
    sample x f j = (taylor (x + j.1.val) f).coeff j.2.val := rfl
variable {K : Type*} [Field K]
lemma zero_of_sample_zero
    (hinj : Function.Injective (fun j : Fin m => (j.val : K)))
    (x : K) (f : K[X]) (hd : f.degree < (↑(m * ν) : WithBot ℕ))
    (hf : sample (m := m) (ν := ν) x f = 0) :
    f = 0 := by
  by_contra hn
  rw [degree_eq_natDegree hn, Nat.cast_lt] at hd
  have hinj' : Function.Injective (fun j : Fin m => x + (j.val : K)) :=
    fun _ _ e => hinj (add_left_cancel e)
  have ha := OAI.NumberTheory.Transcendence.Hermite.sum_multiplicity_le f hinj'
  refine (ha.trans_lt hd).not_ge ?_
  calc
    m * ν = ∑ _j : Fin m, ν := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
      rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
      by_contra! hc
      have hz := congrFun hf (j, ⟨_, hc⟩)
      exact hn ((taylor_eq_zero _ _).mp (trailingCoeff_eq_zero.mp hz))
lemma matrix_map {S : Type*} [CommRing S] (x : R) (φ : R →+* S) :
    (matrix (m := m) (ν := ν) x).map φ = matrix (φ x) := by
  ext i j
  simp only [matrix, Matrix.map_apply, Matrix.of_apply, sample_apply, ← coeff_map,
    map_taylor, fundamental, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_prod, map_X, _root_.map_add, map_natCast φ, map_C]
lemma slot_bound (j : Slot m ν) : j.2.val + (m - 1) * ν < m * ν := by
  have hm : 0 < m := j.1.pos
  calc
    _ < ν + (m - 1) * ν := Nat.add_lt_add_right j.2.isLt _
    _ = _ := by rw [← one_add_mul, show 1 + (m - 1) = m by omega]
lemma fundamental_degree (j : Slot m ν) :
    (fundamental R j).degree < ↑(m * ν) := by
  have hx (i h : ℕ) : ((X - C (i : R)) ^ h).natDegree ≤ h :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left h (natDegree_X_sub_C_le (i : R)))
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
  refine lt_of_le_of_lt ?_ (slot_bound j)
  exact natDegree_mul_le.trans (Nat.add_le_add (hx ..)
    ((natDegree_prod_le ..).trans <| (Finset.sum_le_sum fun i _ => hx i.val ν).trans (by simp)))
lemma fundamental_off (i j : Slot m ν) (h : i.1 ≠ j.1) :
    sample (0 : R) (fundamental R j) i = 0 := by
  have hi : i.1 ∈ Finset.univ.erase j.1 := by simpa using h
  obtain ⟨g, hg⟩ : (X - C (i.1.val : R)) ^ ν ∣ fundamental R j :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _
  rw [sample_apply, zero_add, hg, taylor_mul, taylor_pow, map_sub, taylor_X,
    taylor_C, add_sub_cancel_right, coeff_X_pow_mul', if_neg i.2.isLt.not_ge]
lemma independent_triangle {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module K M]
    {v : ι → M} (w : ι → ℕ) (d : ι → M →ₗ[K] K)
    (diag : ∀ i, d i (v i) ≠ 0) (off : ∀ i j, i ≠ j → w i ≤ w j → d i (v j) = 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro g h i
  induction i using (measure w).wf.induction with
  | h i ih =>
    have hi := congrArg (d i) h
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_] at hi
    · exact (mul_eq_zero.mp hi).resolve_right (diag i)
    · intro j _ hj
      rcases lt_or_ge (w j) (w i) with hj' | hj'
      · rw [ih j hj', zero_mul]
      · rw [off i j (Ne.symm hj) hj', mul_zero]
public def sampleLT (x : R) : degreeLT R (m * ν) →ₗ[R] (Slot m ν → R) :=
  (sample x).comp (degreeLT R (m * ν)).subtype
lemma ker_sampleLT (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (sampleLT (ν := ν) (m := m) x).ker = ⊥ :=
  LinearMap.ker_eq_bot'.mpr fun f h =>
    Subtype.ext (zero_of_sample_zero hinj x _ (mem_degreeLT.mp f.2) h)
lemma det_ne_zero (hinj : Function.Injective (fun j : Fin m => (j.val : K))) (x : K) :
    (matrix (m := m) (ν := ν) x).det ≠ 0 := by
  let v : Slot m ν → degreeLT K (m * ν) :=
    fun j => ⟨fundamental K j, mem_degreeLT.mpr (fundamental_degree j)⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff]
  change LinearIndependent K (sampleLT x ∘ v)
  refine LinearIndependent.map' ?_ _ (ker_sampleLT hinj x)
  refine independent_triangle (fun j => j.2.val)
    (fun j => (LinearMap.proj j).comp (sampleLT 0)) ?_ ?_
  · intro j
    change sample (0 : K) (fundamental K j) j ≠ 0
    rw [sample_apply, zero_add, fundamental, taylor_mul, taylor_pow, map_sub, taylor_X,
      taylor_C, add_sub_cancel_right, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      taylor_coeff_zero, eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [eval_pow, eval_sub, eval_X, eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hi).1.symm))
  · intro i j h hj
    change sample (0 : K) (fundamental K j) i = 0
    by_cases hi : i.1 = j.1
    · rw [sample_apply, zero_add, hi, fundamental, taylor_mul, taylor_pow, map_sub,
        taylor_X, taylor_C, add_sub_cancel_right, coeff_X_pow_mul', if_neg]
      exact fun h' => h (Prod.ext hi (Fin.ext (le_antisymm hj h')))
    exact fundamental_off _ _ hi
lemma det_ne_zero_int (t : ℤ) : (matrix (m := m) (ν := ν) t).det ≠ 0 := by
  let φ : ℤ →+* ℚ := Int.castRingHom ℚ
  intro h
  apply det_ne_zero (m := m) (ν := ν)
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) (φ t)
  rw [← matrix_map]
  change (φ.mapMatrix _).det = 0
  rw [← φ.map_det, h, map_zero]
end OAI.NumberTheory.ABC.Transport.Hermite
end
end

-- === MOD 261: OAI.NumberTheory.ABC.Transport.HermiteHeight ===
section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial
variable {m ν : ℕ}
private def Bound (x : ℝ) (p : ℝ[X]) (B : ℝ) : Prop :=
  ∀ k : ℕ, |(taylor x p).coeff k| ≤ B
private lemma factor {x A B k : ℝ} {p : ℝ[X]} (hp : Bound x p B)
    (h : 1 + |x - k| ≤ A) :
    Bound x ((X - C k) * p) (A * B) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  intro d
  rw [taylor_mul, map_sub, taylor_X, taylor_C, add_sub_assoc, ← map_sub,
    add_mul, coeff_add, coeff_C_mul]
  refine (abs_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h hB))
  rw [add_mul, one_mul, abs_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _))
  cases d with
  | zero => simpa using hB
  | succ d => simpa only [coeff_X_mul] using hp d
private lemma factor_pow {x A k : ℝ} {p : ℝ[X]} {b : ℕ} (hp : Bound x p (A ^ b))
    (h : 1 + |x - k| ≤ A) (r : ℕ) :
    Bound x ((X - C k) ^ r * p) (A ^ (r + b)) := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add, pow_succ']
    exact factor ih h
private lemma fundamental_bound {x A : ℝ} (h : ∀ i : Fin m, 1 + |x - i.val| ≤ A)
    (j : Slot m ν) :
    Bound x (fundamental ℝ j) (A ^ (m * ν)) := by
  have prod (s : Finset (Fin m)) :
      Bound x (∏ i ∈ s, (X - C (i.val : ℝ)) ^ ν) (A ^ (s.card * ν)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero]
      intro d
      rw [taylor_one, coeff_C]
      split <;> simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
      exact factor_pow ih (h i) ν
  intro d
  refine (factor_pow (prod _) (h j.1) j.2.val d).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_right₀ ((le_add_of_nonneg_right (abs_nonneg _)).trans (h j.1))
    (slot_bound j).le
lemma matrix_height (t : ℤ) (i : Slot m ν) :
    ∑ j : Slot m ν, |((matrix t i j : ℤ) : ℝ)| ≤
      Real.exp (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) := by
  let A := 2 + (m : ℝ) + |(t : ℝ)|
  have hA : 2 ≤ A :=
    le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (abs_nonneg _)
  have h (k : Fin m) : 1 + |(t : ℝ) + i.1.val - k.val| ≤ A := by
    have bd (j : Fin m) : (j.val : ℝ) < m := Nat.cast_lt.mpr j.isLt
    dsimp [A]
    rw [← le_sub_iff_add_le', abs_le]
    constructor
    · linarith only [bd k, Nat.cast_nonneg (α := ℝ) i.1.val, neg_le_abs (t : ℝ)]
    · linarith only [bd i.1, Nat.cast_nonneg (α := ℝ) k.val, le_abs_self (t : ℝ)]
  have unit (j : Slot m ν) : |((matrix t i j : ℤ) : ℝ)| ≤ A ^ (m * ν) := by
    change |(matrix t).map (Int.castRingHom ℝ) i j| ≤ _
    rw [matrix_map]
    exact fundamental_bound h j _
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m * ν) ≤ A ^ (m * ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) hA _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m * ν)).le
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : 0 < A := lt_of_lt_of_le (by norm_num) hA
  refine (mul_le_mul_of_nonneg_right size (pow_nonneg hpos.le _)).trans ?_
  rw [← pow_add, show (10 : ℝ) * m * ν = ↑(10 * (m * ν)) by push_cast; ring,
    Real.exp_nat_mul, Real.exp_log hpos]
  exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hA) (by omega)
end OAI.NumberTheory.ABC.Transport.Hermite
end

-- === MOD 262: OAI.NumberTheory.ABC.Transport.HermiteLeakage ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Polynomial
open Module (finrank)
public structure Line (K V B : Type) [Field K] [Fintype V]
    [Fintype B] [DecidableEq B] (ν D : ℕ) (η : ℝ) where
  F : ℤ → Matrix V B K
  π : Matrix B V K
  left_inv (z) : π * F z = 1
  plus : ℤ → Submodule K (V → K)
  sub (z) : LinearMap.range (F z).mulVecLin ≤ plus z
  size (z) : (finrank K (plus z) : ℝ) ≤ (1 + η) * Fintype.card B
  w : B → V → K[X]
  degree (b v) : (w b v).natDegree ≤ D
  constantCoeff (b v) : (w b v).coeff 0 = F 0 v b
  samples (b) (z : ℤ) (h : ℕ) : h < ν →
    (fun v => (taylor (z : K) (w b v)).coeff h) ∈ plus z
namespace Line
variable {K V B : Type} [Field K] [Fintype V] [Fintype B] [DecidableEq B]
  {ν D : ℕ} {η : ℝ} (L : Line K V B ν D η)
private lemma col_mem (z : ℤ) (b : B) : (L.F z).col b ∈ L.plus z :=
  L.sub z ⟨_, (L.F z).mulVec_single_one b⟩
private lemma project_col (z : ℤ) (b : B) :
    L.π.mulVecLin ((L.F z).col b) = Pi.single b 1 := by
  rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, L.left_inv,
    Matrix.one_mulVec]
variable (m : ℕ)
private def stack (t : ℤ) :
    (V → degreeLT K (m * ν)) →ₗ[K] (Slot m ν → V → K) :=
  LinearMap.pi fun i => LinearMap.pi fun v =>
    (LinearMap.proj i).comp ((sampleLT (t : K)).comp (LinearMap.proj v))
omit [Fintype V] in
private lemma stack_apply (t : ℤ) (f : V → degreeLT K (m * ν)) (i : Slot m ν) (v : V) :
    stack m t f i v = sample (t : K) (f v) i := rfl
omit [Fintype V] in
private lemma stack_ker (t : ℤ) (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (stack (ν := ν) (K := K) (V := V) m t).ker = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  funext v
  exact LinearMap.ker_eq_bot'.mp (ker_sampleLT hinj (t : K)) (f v)
    (funext fun i => congrFun (congrFun hf i) v)
private def plusSpace (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  Submodule.pi Set.univ fun i => L.plus (t + i.1.val)
private def transported (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  ((L.plusSpace m 0).comap (stack m 0)).map (stack m t)
private lemma plusSpace_size (t : ℤ) :
    (finrank K (L.plusSpace m t) : ℝ) ≤ ↑(m * ν) * ((1 + η) * Fintype.card B) := by
  let f : (L.plusSpace m t) →ₗ[K] ((i : Slot m ν) → L.plus (t + i.1.val)) :=
    LinearMap.pi fun i =>
      ((LinearMap.proj i).comp (L.plusSpace m t).subtype).codRestrict _ fun x =>
        Submodule.mem_pi.mp x.2 i (Set.mem_univ _)
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  refine (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hi)).trans ?_
  rw [Module.finrank_pi_fintype, Nat.cast_sum]
  refine (Finset.sum_le_sum (fun i _ => L.size _)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Slot]
private lemma transported_size (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    finrank K (L.transported m t) ≤ finrank K (L.plusSpace m 0) := by
  have := Module.Finite.equiv (degreeLTEquiv K (m * ν)).symm
  refine (Submodule.finrank_map_le ..).trans (LinearMap.finrank_le_finrank_of_injective
    (f := (stack m 0).restrict (fun _ h => h)) ?_)
  intro _ _ h
  exact Subtype.ext (LinearMap.ker_eq_bot.mp (stack_ker m 0 hinj) (congrArg Subtype.val h))
private def family (j : Fin (m * ν - D) × B) (v : V) : degreeLT K (m * ν) :=
  ⟨X ^ j.1.val * L.w j.2 v, mem_degreeLT.mpr <|
    degree_le_natDegree.trans_lt <| Nat.cast_lt.mpr <| natDegree_mul_le.trans_lt <| by
      rw [natDegree_X_pow]
      exact (Nat.add_le_add_left (L.degree _ _) _).trans_lt (by have := j.1.isLt; omega)⟩
private lemma family_mem (t : ℤ) (j : Fin (m * ν - D) × B) :
    stack m t (L.family m j) ∈ L.plusSpace m t := by
  refine Submodule.mem_pi.mpr fun i _ => ?_
  let z : ℤ := t + i.1.val
  have eq : stack m t (L.family m j) i =
      ∑ d ∈ Finset.HasAntidiagonal.antidiagonal i.2.val, (taylor (z : K) (X ^ j.1.val)).coeff d.1 •
        (fun v => (taylor (z : K) (L.w j.2 v)).coeff d.2) := by
    funext v
    simp only [stack_apply, sample_apply, family, taylor_mul, coeff_mul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, z, Int.cast_add, Int.cast_natCast]
  rw [eq]
  refine Submodule.sum_mem _ fun d hd => Submodule.smul_mem _ _ (L.samples _ _ _ ?_)
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  exact lt_of_le_of_lt ((Nat.le_add_left _ _).trans_eq this) i.2.isLt
private lemma family_independent : LinearIndependent K (L.family m) := by
  let c (h : ℕ) : (V → degreeLT K (m * ν)) →ₗ[K] (V → K) :=
    ((lcoeff K h).comp (degreeLT K _).subtype).compLeft V
  have lead (j : Fin (m * ν - D) × B) : c j.1.val (L.family m j) = (L.F 0).col j.2 := by
    funext v
    change (X ^ _ * L.w _ v).coeff _ = _
    rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, L.constantCoeff]
    rfl
  refine independent_triangle (fun j => j.1.val)
    (fun j => LinearMap.proj j.2 ∘ₗ L.π.mulVecLin ∘ₗ c j.1.val) ?_ ?_
  · intro j
    change L.π.mulVecLin (c _ _) _ ≠ 0
    rw [lead, L.project_col, Pi.single_eq_same]
    exact one_ne_zero
  · intro i j hij h
    change L.π.mulVecLin (c _ _) _ = 0
    rcases h.eq_or_lt with h | h
    · rw [h, lead, L.project_col, Pi.single_eq_of_ne]
      exact fun e => hij (Prod.ext (Fin.ext h) e)
    · have hz : c i.1.val (L.family m j) = 0 := by
        funext v
        exact (coeff_X_pow_mul' _ _ _).trans (if_neg h.not_ge)
      rw [hz, map_zero, Pi.zero_apply]
private lemma intersection_lower (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    (m * ν - D) * Fintype.card B ≤ finrank K ↥(L.transported m t ⊓ L.plusSpace m t) := by
  have h := (L.family_independent m).map' (stack m t) (stack_ker m t hinj)
  have eq := finrank_span_eq_card h
  rw [Fintype.card_prod, Fintype.card_fin] at eq
  rw [← eq]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  exact ⟨⟨_, L.family_mem m 0 j, rfl⟩, L.family_mem m t j⟩
private def joint (t : ℤ) : Submodule K (Slot m ν → V → K) :=
  L.transported m t ⊔ L.plusSpace m t
private def project : (Slot m ν → V → K) →ₗ[K] (Slot m ν → B → K) :=
  L.π.mulVecLin.compLeft _
private lemma project_joint (t : ℤ) : (L.joint m t).map (L.project m) = ⊤ := by
  apply top_unique
  intro y _
  refine ⟨(fun i => (L.F (t + i.1.val)).mulVec (y i)),
    Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ => L.sub _ ⟨_, rfl⟩), ?_⟩
  funext i
  change L.π.mulVec ((L.F _).mulVec (y i)) = y i
  rw [Matrix.mulVec_mulVec, L.left_inv, Matrix.one_mulVec]
private lemma in_transported (t : ℤ) (j : Slot m ν) (b : B) :
    (fun i => matrix (t : K) i j • (L.F j.1.val).col b) ∈ L.transported m t := by
  let f : V → degreeLT K (m * ν) := fun v =>
    ⟨(L.F j.1.val) v b • fundamental K j,
      (degreeLT K _).smul_mem _ (mem_degreeLT.mpr (fundamental_degree _))⟩
  have entry (u : ℤ) (i : Slot m ν) :
      stack m u f i = matrix (u : K) i j • (L.F j.1.val).col b := by
    funext v
    rw [stack_apply]
    change sample _ (L.F _ v b • fundamental K j) i = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  refine ⟨f, Submodule.mem_comap.mpr (Submodule.mem_pi.mpr ?_), funext (entry t)⟩
  intro i _
  rw [entry, Int.cast_zero, zero_add]
  by_cases hi : i.1 = j.1
  · rw [hi]
    exact Submodule.smul_mem _ _ (L.col_mem _ _)
  · have hz : matrix (0 : K) i j = 0 := fundamental_off i j hi
    rw [hz, zero_smul]
    exact Submodule.zero_mem _
private def delta (t : ℤ) : Matrix (Slot m ν × V) (Slot m ν × B) K :=
  discrepancy (fun j => L.F j.1.val) (fun i => L.F (t + i.1.val)) (matrix (t : K))
private lemma col_delta (t : ℤ) (j : Slot m ν) (b : B) :
    LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) ∈
      L.joint m t ⊓ (L.project m).ker := by
  have eq : LinearEquiv.curry K K _ _ ((L.delta m t).col (j, b)) =
      (fun i => matrix (t : K) i j • (L.F j.1.val).col b) -
      (fun i => matrix (t : K) i j • (L.F (t + i.1.val)).col b) := by
    funext i v
    exact mul_sub _ _ _
  rw [eq]
  constructor
  · exact Submodule.sub_mem _ (Submodule.mem_sup_left (L.in_transported m t j b))
      (Submodule.mem_sup_right (Submodule.mem_pi.mpr fun i _ =>
        Submodule.smul_mem _ _ (L.col_mem _ _)))
  · apply LinearMap.mem_ker.mpr
    funext i
    change L.π.mulVecLin (_ • _ - _ • _) = 0
    rw [map_sub, map_smul, map_smul, L.project_col, L.project_col, sub_self]
private lemma rank_joint (t : ℤ) :
    (m * ν) * Fintype.card B + (L.delta m t).rank ≤ finrank K (L.joint m t) := by
  let e := LinearEquiv.curry K K (Slot m ν) V
  have h : (L.delta m t).rank ≤ finrank K ↥(L.joint m t ⊓ (L.project m).ker) := by
    rw [Matrix.rank_eq_finrank_span_cols, ← e.finrank_map_eq]
    refine Submodule.finrank_mono
      (Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_))
    rintro _ ⟨⟨j, b⟩, rfl⟩
    exact L.col_delta m t j b
  have eq := ((L.project m).domRestrict (L.joint m t)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, L.project_joint, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    finrank_top, Module.finrank_pi_fintype] at eq
  simp only [Module.finrank_pi, Finset.sum_const, Finset.card_univ, Slot,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at eq
  exact eq ▸ Nat.add_le_add_left h _
private lemma rank_count (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    m * ν * Fintype.card B + (L.delta m t).rank + m * ν * Fintype.card B ≤
      finrank K (L.plusSpace m 0) + finrank K (L.plusSpace m t) + D * Fintype.card B := by
  have h := L.intersection_lower m t hinj
  rw [Nat.sub_mul] at h
  have h' := L.rank_joint m t
  unfold joint at h'
  have h'' := L.transported_size m t hinj
  have eq := (L.transported m t).finrank_sup_add_finrank_inf_eq (L.plusSpace m t)
  omega
private lemma rank_estimate (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((L.delta m t).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (L.rank_count m t hinj)
  have h₁ := L.plusSpace_size m 0
  have h₂ := L.plusSpace_size m t
  push_cast at h h₁ h₂
  linarith only [h, h₁, h₂]
lemma rank_bound (t : ℤ)
    (hinj : Function.Injective (fun j : Fin m => (j.val : K))) :
    ((discrepancy (fun j : Slot m ν => L.F j.1.val) (fun i => L.F (t + i.1.val))
      (matrix (t : K))).rank : ℝ) ≤ (2 * η * (m * ν) + D) * Fintype.card B :=
  L.rank_estimate m t hinj
end Line
end OAI.NumberTheory.ABC.Transport.Hermite
end
end

-- === MOD 263: OAI.NumberTheory.ABC.Transport.HermiteMain ===
section
namespace OAI.NumberTheory.ABC.Transport.Hermite
open Decoder Filter
variable {s m ν q : ℕ} {a σ : ℝ}
public structure Fits (s : ℕ) (a σ : ℝ) (q m ν : ℕ) : Prop where
  σpos : 0 < σ
  small : σ ≤ a / (2 * (s : ℝ)^3)
  large : (s : ℝ)^3 ≤ σ * q
  many : (ν : ℝ) ≤ σ * q
  loss : 4 * (s : ℝ)^2 * q ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν)
lemma choose_parameters (hs : 2 ≤ s) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (s : ℝ)^3)) (hq' : (s : ℝ)^3 ≤ σ * q) :
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (s : ℝ)^2 / σ^2 ∧ Fits s a σ q m ν := by
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (1 : ℝ) ≤ s := (by norm_num : (1 : ℝ) ≤ 2).trans hs2
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have hσ1 : σ ≤ 1 := hσ'.trans ((div_le_self ha.le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs1))).trans ha1)
  have hq := hs2.trans ((le_self_pow₀ hs1 (by decide)).trans hq')
  let m := ⌈2 / σ^2⌉₊
  let ν := ⌊σ * q⌋₊
  have hm : 2 / σ^2 ≤ (m : ℝ) := Nat.le_ceil _
  have hν : σ * q / 2 ≤ (ν : ℝ) := by
    have hl : σ * q < (ν : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hq, hl]
  refine ⟨m, ν, Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm),
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hq]) hν),
    ?_, hσ, hσ', hq', Nat.floor_le (by positivity), ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [div_add_one (by positivity : σ^2 ≠ 0)]
    exact div_le_div_of_nonneg_right
      (by linarith only [pow_le_one₀ hσ.le hσ1 (n := 2), one_le_pow₀ hs1 (n := 2)])
      (by positivity)
  · calc
      4 * (s : ℝ)^2 * q = 2 * 2 * (s : ℝ)^2 * q := by norm_num
      _ ≤ 2 * s * (s : ℝ)^2 * q := by gcongr
      _ = (2 * (s : ℝ)^3 * σ / 1) * (2 / σ^2 * (σ * q / 2)) := by
        field_simp
      _ ≤ (2 * (s : ℝ)^3 * σ / a) * (m * ν) := by gcongr
private lemma leakage {p : ℕ} [Fact p.Prime] (fit : Fits s a σ q m ν)
    (P : Packet (G s ℤ) p) (str : P.Strong a q) (large : m ≤ p)
    (i : Fin s) (g : G s ℤ) (t : ℤ) :
    Leaks P (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val)) (matrix t)
      (10 * (s : ℝ)^3 * σ / a) := by
  obtain ⟨B, hsub, hsize, hw⟩ := str.line σ fit.σpos fit.small fit.large
  choose w wd we ws using hw g i 0
  let L : Line (ZMod p) P.V P.B ν (4 * s^2 * q) (4 * (s : ℝ)^3 * σ / a) :=
    { F := fun z => P.F (g * simple i z)
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := fun z => B (g * simple i z)
      sub := fun _ => hsub _
      size := fun _ => hsize _
      w := w
      degree := wd
      constantCoeff := fun b v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Int.cast_zero] using we b v
      samples := fun b z h lh => ws b z h
        ((show (h : ℝ) + 1 ≤ ν by exact_mod_cast lh).trans fit.many) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) := by
    intro j k e
    have hv := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (j.isLt.trans_le large),
        ZMod.val_natCast_of_lt (k.isLt.trans_le large)] at hv
    exact Fin.ext hv
  unfold Leaks OAI.NumberTheory.Transcendence.MatrixApprox.LowRank red
  rw [matrix_map]
  refine (L.rank_bound m t hinj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show Fintype.card (Slot m ν) = m * ν by simp [Slot]]
  push_cast
  exact (add_le_add_right fit.loss _).trans (le_of_eq (by ring))
lemma Fits.good (fit : Fits s a σ q m ν) (P : PacketSys (G s ℤ))
    (str : P.Strong a q) (i : Fin s) (g : G s ℤ) (t : ℤ) :
    Good P (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
      (fun j => g * simple i (t + j.1.val)) (matrix t)
      (10 * m * ν * Real.log (2 + m + |(t : ℝ)|)) (10 * (s : ℝ)^3 * σ / a) := by
  refine ⟨?_, matrix_height t, ?_⟩
  · let d₀ : DecidableEq (Slot m ν) := inferInstance
    intro d
    have hd : d = d₀ := Subsingleton.elim _ _
    subst d
    exact det_ne_zero_int t
  · filter_upwards [eventually_ge_atTop m] with p hp
    intro _ k
    simpa only [mul_assoc] using leakage fit (P p) (str p) hp i (k * g) t
theorem established : Spec := by
  intro s a σ hs ha ha' hσ hσ'
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [ht.eventually (eventually_ge_atTop ((s : ℝ)^3))] with q hq
  intro P str
  obtain ⟨m, ν, hm, hν, hcard, fit⟩ := choose_parameters hs ha ha' hσ hσ' hq
  refine ⟨m, ν, hm, hν, hcard, fit.many, fun i g t => ⟨⟨_, fit.good P str i g t⟩,
    ⟨matrix (-t), ?_⟩⟩⟩
  simpa only [mul_assoc, ← simple_add, add_neg_cancel_left, Int.cast_neg, abs_neg]
    using fit.good P str i (g * simple i t) (-t)
end OAI.NumberTheory.ABC.Transport.Hermite
end

-- === MOD 264: OAI.NumberTheory.ABC.Transport.ExpansionMain ===
section
namespace OAI.NumberTheory.ABC.Transport.Expansion
theorem proved : Spec :=
  of_geometry_hermite boxTheorems Hermite.established
end OAI.NumberTheory.ABC.Transport.Expansion
end

-- === MOD 265: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Construction ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
open AlgebraicTransport HorizontalPacket NumberField Filter Real OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder
private theorem descend {d s : ℕ} [NeZero s] [NeZero d] {P : Families d s}
    {K : Type} [Field K] {y : 𝓞 K}
    {R : Type} [CommRing R] [Algebra (𝓞 K) R]
    (u : 𝓞 K) (hu : u ≠ 0) [IsLocalization.Away u R]
    {T h ℓ : ℝ} {D : ℕ}
    (ride : Shuttle K P (box R d T)
      (fun x ↦ central d (algebraMap (𝓞 K) R y) * box R d T x) h ℓ D) :
    Shuttle K P (box (𝓞 K) d T)
      (fun x ↦ central d y * box (𝓞 K) d T x) h ℓ D := by
  refine Shuttle.delocalize (R := R) u hu ?_
  have cast (x) : Unitriangular.map (algebraMap (𝓞 K) R) (box (𝓞 K) d T x) = box R d T x := by
    unfold box
    rw [← Unitriangular.map_comp, Subsingleton.elim ((algebraMap (𝓞 K) R).comp _) (Int.castRingHom R)]
  simpa only [Function.comp_def, map_mul, map_central, cast] using ride
private theorem combine {d s : ℕ} [NeZero s] [NeZero d] {P : Families d s}
    {K : Type} [Field K] {y : 𝓞 K}
    {L T h k δ H : ℝ} {D E : ℕ}
    (expand : Shuttle K P (box (𝓞 K) d L) (box (𝓞 K) d T) h δ D)
    (center : Shuttle K P (box (𝓞 K) d T)
      (fun x ↦ central d y * box (𝓞 K) d T x) (2 * k) (5 * δ) E)
    (cost : 2 * (h + k) ≤ H) (pos : 0 < δ) :
    Shuttle K P (box (𝓞 K) d L)
      (fun x ↦ box (𝓞 K) d L x * central d y) H (8 * δ) (D * E * D) := by
  simp_rw [← central_comm]
  exact ((expand.trans center).trans (expand.symm.leftTranslate (central d y))).mono
    (by linarith only [cost]) (by linarith only [pos])
theorem of_hermite (interpolate : Hermite.InterpolationBound) : ShiftBound := by
  intro s r _ hs hr
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨d, ⟨J⟩⟩ := jetIndex_exists s r
  refine ⟨d, J.le, J.shape, ?_⟩
  intro _ a B L ha ha' hdB haB hL
  have hd := hs.trans J.le
  have one : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.one_le (n := d))
  have hL' : (d : ℝ)^4 ≤ L := calc
    _ ≤ (d : ℝ)^8 := by gcongr; norm_num
    _ ≤ B^8 := by gcongr
    _ ≤ _ := hL
  obtain ⟨p⟩ := Parameters.exists_parameters hr (NeZero.pos d) ha L
  obtain ⟨M, hM, budget⟩ := p.budgets one (lt_of_lt_of_le (by positivity) hL')
  refine ⟨M, hM, ?_⟩
  intro K _ _ y j cost hj hc enc
  have hW : 1 ≤ j + cost := hc.trans (le_add_of_nonneg_left hj)
  obtain ⟨u, R, hu, loc, ⟨C⟩⟩ := exists_code hj enc
  obtain ⟨T, hT, ⟨t, grid⟩, range, bound⟩ := budget C.positive C.D_le C.budget hW
  obtain ⟨e, path⟩ := OAI.NumberTheory.ABC.Transport.Expansion.proved hd ha ha' hdB haB hL t grid
  refine ⟨e + 2 + e, ?_⟩
  filter_upwards [path, far interpolate J p C (by omega) ha ha' hL' hT hW range]
    with q expand center
  intro P str
  obtain ⟨D, hD, step⟩ := expand P.onInt str.onInt
  obtain ⟨E, hE, middle⟩ := center P str
  refine ⟨D * E * D, ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hD hE) hD
  · have first : Shuttle K P (box (𝓞 K) d L) (box (𝓞 K) d T)
        (q * T * exp L) (slack d L) D := Shuttle.of_int K _ step
    exact combine first (descend u hu middle) (bound q) (slack_pos ..)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- === MOD 266: OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPower ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Polynomial Finset
section SplitPower
variable {I R S : Type*} [CommSemiring R] [CommSemiring S]
public def splitPower (n j : ℕ) (a b : I → R) (i : Fin n → I) : R :=
  (∏ k, (C (a (i k)) + X * C (b (i k)))).coeff j
lemma coeff_prod_affine [DecidableEq I] (s : Finset I) (a b : I → R) (j : ℕ) :
    (∏ k ∈ s, (C (a k) + X * C (b k))).coeff j =
      ∑ t ∈ s.powersetCard j, (∏ k ∈ t, b k) * ∏ k ∈ s \ t, a k := by
  have h : s.powersetCard j = s.powerset.filter (fun t ↦ j = t.card) := by
    ext; simp [eq_comm]
  simp_rw [add_comm (C _) (X * _)]
  rw [Finset.prod_add, finsetSum_coeff, h, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.prod_mul_distrib, prod_const, mul_assoc, ← _root_.map_prod C, ← _root_.map_prod C,
    ← _root_.map_mul C, mul_comm, coeff_C_mul_X_pow]
lemma splitPower_sum (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, (∏ k ∈ s, b (i k)) * ∏ k ∈ univ \ s, a (i k) :=
  coeff_prod_affine univ (a ∘ i) (b ∘ i) j
lemma splitPower_sum_ite (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i =
      ∑ s ∈ univ.powersetCard j, ∏ k, if k ∈ s then b (i k) else a (i k) := by
  have h (s : Finset (Fin n)) : univ \ s = univ.filter (· ∉ s) := by ext; simp
  simp [splitPower_sum, Finset.prod_ite, h]
lemma map_splitPower (φ : R →+* S) (n j : ℕ) (a b : I → R) (i : Fin n → I) :
    φ (splitPower n j a b i) = splitPower n j (φ ∘ a) (φ ∘ b) i := by
  unfold splitPower
  rw [← coeff_map, Polynomial.map_prod]
  simp
lemma splitPower_perm (n j : ℕ) (a b : I → R) (i : Fin n → I) (e : Equiv.Perm (Fin n)) :
    splitPower n j a b (i ∘ e) = splitPower n j a b i := by
  unfold splitPower
  rw [← Equiv.prod_comp e (fun k ↦ C (a (i k)) + X * C (b (i k)))]
  rfl
lemma splitPower_zero (n : ℕ) (a b : I → R) (i : Fin n → I) :
    splitPower n 0 a b i = ∏ k, a (i k) := by
  simp [splitPower_sum]
lemma splitPower_of_lt {n j : ℕ} (h : n < j) (a b : I → R) (i : Fin n → I) :
    splitPower n j a b i = 0 := by
  rw [splitPower_sum, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]
lemma splitPower_smul_right (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j a (z • b) i = z ^ j * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, (mem_powersetCard.mp hs).2, mul_assoc]
lemma splitPower_smul_left (n j : ℕ) (a b : I → R) (z : R) (i : Fin n → I) :
    splitPower n j (z • a) b i = z ^ (n - j) * splitPower n j a b i := by
  rw [splitPower_sum, splitPower_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp [Finset.prod_mul_distrib, Finset.card_sdiff_of_subset, (mem_powersetCard.mp hs).2]
  exact mul_left_comm _ _ _
end SplitPower
section SplitDot
variable {I R S : Type*} [Finite I] [CommRing R] [CommRing S] {n : ℕ}
public def splitDot (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) : R :=
  letI := Fintype.ofFinite (Fin n → I)
  ∑ i, (f i : R) * splitPower n j a b i
lemma splitDot_sum [inst : Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b = ∑ i, (f i : R) * splitPower n j a b i := by
  rw [show inst = Fintype.ofFinite _ from Subsingleton.elim _ _]
  rfl
lemma map_splitDot (φ : R →+* S) (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    φ (splitDot f j a b) = splitDot f j (φ ∘ a) (φ ∘ b) := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, map_sum, map_mul, map_intCast, map_splitPower]
lemma splitDot_zero [Fintype (Fin n → I)] (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 a b = ∑ i, (f i : R) * ∏ k, a (i k) := by
  simp [splitDot_sum, splitPower_zero]
lemma splitDot_of_lt (f : (Fin n → I) → ℤ) {j : ℕ} (h : n < j) (a b : I → R) :
    splitDot f j a b = 0 := by
  let := Fintype.ofFinite I
  simp [splitDot_sum, splitPower_of_lt h]
lemma splitDot_smul_left (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j (z • a) b = z ^ (n - j) * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
lemma splitDot_smul_right (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) (z : R) :
    splitDot f j a (z • b) = z ^ j * splitDot f j a b := by
  let := Fintype.ofFinite I
  simp only [splitDot_sum, splitPower_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
public def PairVanishes (f : (Fin n → I) → ℤ) (θ : ℝ) (a b : I → R) : Prop :=
  ∀ j : ℕ, (j : ℝ) ≤ θ * n → splitDot f j a b = 0
namespace PairVanishes
variable {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}
lemma mono (h : PairVanishes f θ a b) {θ' : ℝ} (h' : θ' ≤ θ) :
    PairVanishes f θ' a b :=
  fun j hj ↦ h j (hj.trans <| mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg _))
lemma of_le_degree (h : ∀ j : ℕ, (j : ℝ) ≤ θ * n → j ≤ n → splitDot f j a b = 0) :
    PairVanishes f θ a b := by
  intro j hj
  exact (le_or_gt j n).elim (h j hj) (fun h' ↦ splitDot_of_lt f h' a b)
lemma map (h : PairVanishes f θ a b) (φ : R →+* S) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) := by
  intro j hj
  rw [← map_splitDot, h j hj, map_zero]
lemma map_iff (φ : R →+* S) (hi : Function.Injective φ) :
    PairVanishes f θ (φ ∘ a) (φ ∘ b) ↔ PairVanishes f θ a b := by
  refine ⟨fun h j hj ↦ hi ?_, fun h ↦ h.map _⟩
  rw [map_splitDot, h j hj, map_zero]
lemma smul_left (h : PairVanishes f θ a b) (z : R) :
    PairVanishes f θ (z • a) b := by
  intro j hj
  rw [splitDot_smul_left, h j hj, mul_zero]
lemma smul_right (h : PairVanishes f θ a b) (z : R) :
    PairVanishes f θ a (z • b) := by
  intro j hj
  rw [splitDot_smul_right, h j hj, mul_zero]
end PairVanishes
end SplitDot
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

-- === MOD 267: OAI.NumberTheory.Transcendence.Shared.ZariskiCurve ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence
variable {K ι : Type*} [Field K]
public def zcl (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ p : MvPolynomial ι K, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}
theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx
@[simp]  theorem zcl_idem (S : Set (ι → K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)
theorem mapsTo_zcl_of_polynomial {κ : Type*}
    (f : κ → MvPolynomial ι K) {S : Set (ι → K)} {T : Set (κ → K)}
    (hf : Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) S T) :
    Set.MapsTo (fun x j ↦ MvPolynomial.eval x (f j)) (zcl S)
      (zcl T) := by
  intro x hx p hp
  change MvPolynomial.eval (MvPolynomial.eval x ∘ f) p = 0
  rw [MvPolynomial.eval_assoc]
  apply hx
  intro y hy
  rw [← MvPolynomial.eval_assoc]
  exact hp _ (hf hy)
theorem mapsTo_zcl_of_mul (s : ι → K) {S : Set (ι → K)}
    (hs : Set.MapsTo (fun x i ↦ s i * x i) S S) :
    Set.MapsTo (fun x i ↦ s i * x i) (zcl S) (zcl S) := by
  let f (i : ι) : MvPolynomial ι K := MvPolynomial.C (s i) * MvPolynomial.X i
  have heval (x : ι → K) (i : ι) : MvPolynomial.eval x (f i) = s i * x i := by simp [f]
  simpa only [heval] using mapsTo_zcl_of_polynomial f (S := S) (T := S)
    (by simpa only [heval] using hs)
theorem polynomialCurve_zero_mem_zcl [Infinite K]
    (c : ι → Polynomial K) {S : Set (ι → K)}
    (hc : ∀ t : K, t ≠ 0 → (fun i ↦ (c i).eval t) ∈ S) :
    (fun i ↦ (c i).eval 0) ∈ zcl S := by
  intro p hp
  let f : Polynomial K := p.eval₂ Polynomial.C c
  have heval (t : K) : f.eval t = MvPolynomial.eval (fun i ↦ (c i).eval t) p := by
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [show f = p.eval₂ Polynomial.C c from rfl, MvPolynomial.polynomial_eval_eval₂, hC,
      MvPolynomial.eval₂_id]
  have hf : f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.finite_singleton (0 : K)).infinite_compl.mono
    intro t ht
    exact (heval t).trans (hp _ (hc t ht))
  rw [← heval, hf, Polynomial.eval_zero]
open MvPolynomial
theorem zcl_eq_zeroLocus (S : Set (ι → K)) :
    zcl S = zeroLocus K (vanishingIdeal K S) :=
  rfl
theorem zcl_mono {S T : Set (ι → K)} (h : S ⊆ T) : zcl S ⊆ zcl T :=
  fun _ hx p hp ↦ hx p fun _ hy ↦ hp _ (h hy)
theorem mem_zcl_iff {S : Set (ι → K)} {x : ι → K} :
    x ∈ zcl S ↔ ∀ p : MvPolynomial ι K, (∀ y ∈ S, eval y p = 0) → eval x p = 0 :=
  Iff.rfl
theorem zcl_subset_zcl {S T : Set (ι → K)} (h : S ⊆ zcl T) : zcl S ⊆ zcl T := by
  simpa using zcl_mono h
@[simp]  theorem zcl_univ : zcl (Set.univ : Set (ι → K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)
@[simp]  theorem zcl_empty : zcl (∅ : Set (ι → K)) = ∅ := by
  simp [zcl_eq_zeroLocus, vanishingIdeal_empty]
theorem isClosed_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] (S : Set (ι → K)) :
    IsClosed (zcl S) := by
  simp only [zcl, Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval p)
theorem closure_subset_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (S : Set (ι → K)) : closure S ⊆ zcl S :=
  closure_minimal (subset_zcl _) (isClosed_zcl _)
theorem zcl_pi (s : ι → Set K) (hs : ∀ i, (s i).Infinite) :
    zcl (Set.univ.pi s) = Set.univ := by
  refine Set.eq_univ_of_forall fun x p hp ↦ ?_
  rw [show p = 0 from funext_set s hs (by simpa using hp), map_zero]
theorem mem_zcl_of_grid {σ : Type*} {S : Set (ι → K)} (P : ι → MvPolynomial σ K)
    (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → (eval x ∘ P) ∈ S) (y : σ → K) :
    (eval y ∘ P) ∈ zcl S := by
  apply mapsTo_zcl_of_polynomial P (S := Set.univ.pi s)
  · exact fun x hx ↦ h x (fun i ↦ hx i (Set.mem_univ i))
  · simp [zcl_pi s hs]
public def _milestoneProp_4 : Prop := ∀ {K ι : Type 0} [Field K] {k σ : Type 0} [Field k] {S : Set (ι → K)} (φ : k →+* K)
    (P : ι → MvPolynomial σ k) (s : σ → Set k) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → k, (∀ i, x i ∈ s i) → (φ ∘ eval x ∘ P) ∈ S) (y : σ → K), (eval₂Hom φ y ∘ P) ∈ zcl S
variable (K) in
theorem infinite_roots [CharZero K] [IsAlgClosed K] :
    Set.Infinite {x : K | IsOfFinOrder x} := by
  intro hc
  let := hc.fintype
  let S := {x : K | IsOfFinOrder x}
  let f (x : S) : S := ⟨x.val ^ 2, IsOfFinOrder.pow x.property⟩
  have hf : Function.Injective f := by
    apply Finite.injective_iff_surjective.mpr
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
    exact ⟨⟨x, IsOfFinOrder.of_pow hy (by decide)⟩, rfl⟩
  have hneg : IsOfFinOrder (-1 : K) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by simp⟩
  have h : f ⟨-1, hneg⟩ = f ⟨1, IsOfFinOrder.one⟩ := by simp [f]
  have hn : (-1 : K) = 1 := congrArg Subtype.val (hf h)
  exact (by norm_num : (-1 : K) ≠ 1) hn
lemma isIntegral_root {x : K} (hx : IsOfFinOrder x) : IsIntegral ℤ x := by
  obtain ⟨n, hn, h⟩ := hx.exists_pow_eq_one
  exact IsIntegral.of_pow hn (h.symm ▸ isIntegral_one)
end OAI.NumberTheory.Transcendence
end
end

-- === MOD 268: OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {I : Type*} {n : ℕ}
namespace PairVanishes
variable [Finite I] {f : (Fin n → I) → ℤ} {θ : ℝ} {σ K : Type*} [Field K]
open MvPolynomial
lemma of_zcl (a b : I → MvPolynomial σ K) {S : Set (σ → K)}
    (h : ∀ y ∈ S, PairVanishes f θ (eval y ∘ a) (eval y ∘ b))
    {x : σ → K} (hx : x ∈ zcl S) :
    PairVanishes f θ (eval x ∘ a) (eval x ∘ b) := by
  intro j hj
  rw [← map_splitDot]
  apply hx
  intro y hy
  rw [map_splitDot]
  exact h y hy j hj
lemma of_zcl_left {a b : I → K} {S : Set (I → K)}
    (ha : a ∈ zcl S) (h : ∀ x ∈ S, PairVanishes f θ x b) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) X (C ∘ b)
    (by simpa [Function.comp_def] using h) ha
lemma of_zcl_right {a b : I → K} {S : Set (I → K)}
    (hb : b ∈ zcl S) (h : ∀ y ∈ S, PairVanishes f θ a y) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) (C ∘ a) X
    (by simpa [Function.comp_def] using h) hb
lemma of_grid {a b : I → MvPolynomial σ K} (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b := by
  intro j hj
  apply funext_set s hs
  intro y hy
  rw [map_splitDot, map_zero]
  exact h y (fun i ↦ hy i (Set.mem_univ _)) j hj
lemma of_roots [CharZero K] [IsAlgClosed K] {a b : I → MvPolynomial σ K}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b :=
  of_grid _ (fun _ ↦ infinite_roots K) h
lemma of_roots_map [CharZero K] [IsAlgClosed K] {R : Type*} [CommRing R]
    (φ : R →+* K) (hi : Function.Injective φ) {a b : I → MvPolynomial σ R}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) →
      PairVanishes f θ (eval₂Hom φ x ∘ a) (eval₂Hom φ x ∘ b)) :
    PairVanishes f θ a b := by
  apply (map_iff _ (map_injective φ hi)).mp
  apply of_roots
  intro x hx
  simpa [Function.comp_def, eval_map] using h x hx
end PairVanishes
open Finset
lemma isIntegral_splitPower {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a b : I → A} (ha : ∀ x, IsIntegral R (a x)) (hb : ∀ x, IsIntegral R (b x))
    (j : ℕ) (i : Fin n → I) :
    IsIntegral R (splitPower n j a b i) := by
  rw [splitPower_sum]
  exact IsIntegral.sum _ fun _ _ ↦ (IsIntegral.prod _ fun _ _ ↦ hb _).mul
    (IsIntegral.prod _ fun _ _ ↦ ha _)
lemma norm_splitPower_le_bits {K : Type*} [NormedField K] {a b : I → K} {B : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ (2 : ℝ)^B) (hb : ∀ x, ‖b x‖ ≤ (2 : ℝ)^B)
    (j : ℕ) (i : Fin n → I) :
    ‖splitPower n j a b i‖ ≤ (2 : ℝ)^((B+1)*n) := by
  rw [splitPower_sum_ite, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_add (by norm_num), Real.rpow_one, mul_pow, mul_comm]
  apply (norm_sum_le_of_le _ (n := fun _ ↦ ((2 : ℝ)^B)^n) ?_).trans
  · simpa using mul_le_mul_of_nonneg_right
      (show (n.choose j : ℝ) ≤ 2^n by exact_mod_cast Nat.choose_le_two_pow n j)
      (show 0 ≤ ((2 : ℝ)^B)^n by positivity)
  · intro s _
    rw [norm_prod]
    have h : (∏ _k : Fin n, (2 : ℝ)^B) = ((2 : ℝ)^B)^n := by simp
    rw [← h]
    apply prod_le_prod (fun _ _ ↦ norm_nonneg _)
    intro k _
    split
    · exact hb _
    · exact ha _
open Polynomial
variable [Finite I]
section
variable {R : Type*} [CommRing R]
lemma splitDot_eq_coeff (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b =
      (splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0).coeff j := by
  let := Fintype.ofFinite I
  rw [splitDot_zero, finsetSum_coeff, splitDot_sum]
  simp [splitPower]
lemma splitDot_add (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 (a + b) 0 = ∑ k ∈ range (n+1), splitDot f k a b := by
  let P := splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0
  have hcoeff (j) : P.coeff j = splitDot f j a b := (splitDot_eq_coeff ..).symm
  have hd : P.natDegree < n + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hcoeff, splitDot_of_lt f hj]
  have heval : (evalRingHom 1) P = splitDot f 0 (a + b) 0 := by
    dsimp only [P]
    rw [map_splitDot]
    congr 1 <;> ext <;> simp
  rw [← heval, coe_evalRingHom, eval_eq_sum_range' hd]
  simp [hcoeff]
lemma splitDot_translate (f : (Fin n → I) → ℤ) (j : ℕ) (a e b : I → R) :
    splitDot f j (a + e) b = ∑ k ∈ range (n+1),
      (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j := by
  have h : C ∘ (a + e) = C ∘ a + C ∘ e := by funext; simp
  rw [splitDot_eq_coeff, h, add_assoc, splitDot_add, finsetSum_coeff]
lemma PairVanishes.add_base {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}
    (h : PairVanishes f θ a b) (t : R) :
    PairVanishes f θ a (b + t • a) := by
  intro j hj
  have hf : C ∘ a + (X : R[X]) • (C ∘ (b + t • a)) =
      (1 + X * C t) • (C ∘ a) + (X : R[X]) • (C ∘ b) := by
    funext
    simp
    ring
  rw [splitDot_eq_coeff, hf, splitDot_add, finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [splitDot_smul_right, splitDot_smul_left, ← map_splitDot, coeff_X_pow_mul']
  split_ifs with hk
  · rw [h k ((Nat.cast_le.mpr hk).trans hj)]
    simp
  · rfl
lemma coeff_splitDot (f : (Fin n → I) → ℤ) (k j : ℕ) (a e b : I → R)
    [Fintype (Fin n → I)] :
    (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j =
      ∑ i, (f i : R) * ∑ s ∈ univ.powersetCard k,
        (∑ t ∈ s.powersetCard j, (∏ l ∈ t, b (i l)) * ∏ l ∈ s \ t, e (i l)) *
          ∏ l ∈ univ \ s, a (i l) := by
  simp only [splitDot_sum, splitPower_sum, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    smul_eq_mul, finsetSum_coeff, coeff_intCast_mul, ← _root_.map_prod C, coeff_mul_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((f i : R) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [coeff_prod_affine s (fun l ↦ e (i l)) (fun l ↦ b (i l))]
end
lemma PairVanishes.rev_dir {K : Type*} [Field K] [Infinite K] {f : (Fin n → I) → ℤ}
    {θ : ℝ} {a b e : I → K} (h : ∀ t : K, PairVanishes f θ a (b + t • e)) :
    PairVanishes f θ (C ∘ a) (C ∘ e + (X : K[X]) • (C ∘ b)) := by
  intro j hj
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.finite_singleton (0 : K)).infinite_compl.mono
  intro z hz
  change z ≠ 0 at hz
  have h' : PairVanishes f θ a (e + z • b) := by
    simpa [smul_add, smul_smul, hz, add_comm] using (h z⁻¹).smul_right z
  change (evalRingHom z) _ = 0
  rw [map_splitDot]
  convert h' j hj using 2 <;> funext <;> simp
  exact mul_comm _ _
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

-- === MOD 269: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteMatrix ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
open Polynomial OAI.NumberTheory.ABC.Transport.Hermite OAI.NumberTheory.Transcendence.Tensor.Dual
variable {m ν : ℕ} {R T : Type*} [CommRing R] [CommRing T]
private def baseFactor (R : Type*) [CommRing R] (j k : Slot m ν) : R[X] :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then X - C (k.1.val : R) else 1
private lemma fundamental_eq (j : Slot m ν) :
    fundamental R j = ∏ k, baseFactor R j k := by
  rw [Fintype.prod_prod_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j.1)]
  unfold fundamental
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun k hk => ?_)
  · have h : Finset.univ.filter (· < j.2) = Finset.Iio j.2 := by ext; simp
    simp [baseFactor, ← Finset.prod_filter, h]
  · simp [baseFactor, (Finset.mem_erase.mp hk).1]
private def intercept (x y : R) (i j k : Slot m ν) : R :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then x + y * (i.1.val - (k.1.val : R)) else y
private def slope (y : R) (j k : Slot m ν) : R :=
  if k.1 ≠ j.1 ∨ k.2 < j.2 then y else 0
private lemma factor (i j k : Slot m ν) (y t : R) :
    C (intercept (y * t) y i j k) + X * C (slope y j k) =
      C y * taylorAlgHom (t + i.1.val) (baseFactor R j k) := by
  unfold intercept slope baseFactor
  split
  · rw [taylorAlgHom_apply, _root_.map_sub, taylor_X, taylor_C]
    simp only [_root_.map_add, _root_.map_sub, _root_.map_mul]
    ring
  · simp
public def cleared (x y : R) : Matrix (Slot m ν) (Slot m ν) R :=
  .of fun i j => splitPower (m * ν) i.2.val (intercept x y i j)
    (slope y j) finProdFinEquiv.symm
lemma map_cleared (f : R →+* T) (x y : R) :
    (cleared (m := m) (ν := ν) x y).map f = cleared (f x) (f y) := by
  ext i j
  have hl : f ∘ intercept x y i j = intercept (f x) (f y) i j := by
    funext k
    simp [intercept, apply_ite f]
  have hr : f ∘ slope y j = slope (f y) j := by
    funext k
    simp [slope, apply_ite f]
  rw [Matrix.map_apply, cleared, cleared, Matrix.of_apply, Matrix.of_apply, map_splitPower,
    hl, hr]
lemma cleared_eq {x y t : R} (h : y * t = x) :
    cleared (m := m) (ν := ν) x y = (y ^ (m * ν)) • matrix t := by
  subst x
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, matrix, Matrix.of_apply, sample_apply, cleared,
    Matrix.of_apply, splitPower,
    Equiv.prod_comp _ (fun k => C (intercept (y * t) y i j k) + X * C (slope y j k))]
  simp_rw [factor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← _root_.map_prod, ← fundamental_eq,
    taylorAlgHom_apply, ← _root_.map_pow, coeff_C_mul]
  simp [Slot]
open NumberField
variable {K : Type} [Field K]
lemma det_cleared_ne [CharZero K] (x y : 𝓞 K) (hy : y ≠ 0) :
    (cleared (m := m) (ν := ν) x y).det ≠ 0 := by
  let f := algebraMap (𝓞 K) K
  have hn : f y ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hy
  have h : f y * (f x / f y) = f x := mul_div_cancel₀ _ hn
  intro he
  have hz := congrArg f he
  rw [f.map_det, map_zero] at hz
  change ((cleared (m := m) (ν := ν) x y).map f).det = 0 at hz
  rw [map_cleared, cleared_eq h, Matrix.det_smul] at hz
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hn))
    (det_ne_zero (fun _ _ e => Fin.ext (Nat.cast_injective e)) _) hz
variable {H : ℝ}
private lemma node_bound (i j : Fin m) :
    ‖(i.val : ℂ) - j.val‖ ≤ (m : ℝ) := by
  have b (k : Fin m) : (k.val : ℝ) < m := by exact_mod_cast k.isLt
  have n (k : Fin m) : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [n i, b j], by linarith only [n j, b i]⟩
private lemma entry_bound (x y : ℂ) (hx : ‖x‖ ≤ Real.exp H) (hy : ‖y‖ ≤ Real.exp H)
    (i j : Slot m ν) :
    ‖cleared x y i j‖ ≤ ((2 + m) * Real.exp H * 2) ^ (m * ν) := by
  let A := (2 + m) * Real.exp H
  have ha : 0 < A := by unfold A; positivity
  let B := Real.logb 2 A
  have e : (2 : ℝ)^B = A := Real.rpow_logb (by norm_num) (by norm_num) ha
  have by' : ‖y‖ ≤ A :=
    hy.trans (le_mul_of_one_le_left (by positivity)
      (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  refine (norm_splitPower_le_bits (a := intercept x y i j) (b := slope y j) (B := B)
    ?_ ?_ _ _).trans ?_
  · intro k
    rw [e, intercept]
    split
    · refine (norm_add_le ..).trans ?_
      rw [norm_mul]
      refine (add_le_add hx
        (mul_le_mul hy (node_bound ..) (norm_nonneg _) (by positivity))).trans ?_
      dsimp [A]
      linarith only [Real.exp_pos H]
    · exact by'
  · intro k
    rw [e, slope]
    split
    · exact by'
    · simpa using ha.le
  · rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one, e]
lemma row_cleared (x y : 𝓞 K) (hH : 0 ≤ H)
    (h : ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) :
    RowCost K (cleared (m := m) (ν := ν) x y) (10 * m * ν * (Real.log (2 + m) + H)) := by
  intro v i
  let A := (2 + m) * Real.exp H
  have ha : 2 ≤ A :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hH))
  have unit (j : Slot m ν) : v (cleared x y i j : 𝓞 K) ≤ (A * 2) ^ (m * ν) := by
    let f := v.embedding.comp (algebraMap (𝓞 K) K)
    rw [← v.norm_embedding_eq]
    change ‖(cleared x y).map f i j‖ ≤ _
    rw [map_cleared]
    apply entry_bound
    · exact (v.norm_embedding_eq _).trans_le (h v).1
    · exact (v.norm_embedding_eq _).trans_le (h v).2
  refine (Finset.sum_le_sum fun j _ => unit j).trans ?_
  have size : ↑(m * ν) ≤ A ^ (m * ν) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) ha _)
    exact_mod_cast (Nat.lt_two_pow_self (n := m * ν)).le
  simp only [Finset.sum_const, Finset.card_univ, Slot, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul]
  have hpos : 0 < A := lt_of_lt_of_le (by norm_num) ha
  calc
    _ ≤ A ^ (m * ν) * (A * A) ^ (m * ν) := by gcongr
    _ ≤ _ := by
      rw [mul_pow A A, ← pow_add, ← pow_add,
        show (10 : ℝ) * m * ν = ↑(10 * (m * ν)) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_add, Real.exp_log (by positivity)]
      exact pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans ha) (by omega)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end
end

-- === MOD 270: OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.HermiteBounds ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
open Polynomial OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Witt Filter NumberField OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Transport.Hermite HorizontalPacket OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.ABC.Transport (discrepancy)
variable {d s D m ν q : ℕ} [NeZero s] {a σ : ℝ}
private structure Fits (d : ℕ) (a σ : ℝ) (q D m ν : ℕ) : Prop where
  σpos : 0 < σ
  small : σ ≤ a / (2 * (d : ℝ)^3)
  large : (d : ℝ)^3 ≤ σ * q
  many : (ν : ℝ) ≤ σ * q
  loss : D * (4 * (d : ℝ)^2 * q) ≤ (2 * (d : ℝ)^3 * σ / a) * (m * ν)
private lemma parameters_fit (hd : 2 ≤ d) (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hσ : 0 < σ) (hσ' : σ ≤ a / (2 * (d : ℝ)^3)) :
    ∀ᶠ q : ℕ in atTop, ∀ D : ℕ, Fits d a σ q D (nodes σ D) (copies σ q) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((d : ℝ)^3))] with q hq hq' D
  have hm : 2 * D / σ^2 ≤ nodes σ D := Nat.le_ceil _
  have hν : σ * q / 2 ≤ copies σ q := (Nat.div_two_lt_floor hq).le
  refine ⟨hσ, hσ', hq', Nat.floor_le (by positivity), ?_⟩
  calc
    _ = D * (2 * 2 * (d : ℝ)^2 * q) := by norm_num
    _ ≤ D * (2 * d * (d : ℝ)^2 * q) := by gcongr
    _ = (2 * (d : ℝ)^3 * σ / 1) * (2 * D / σ^2 * (σ * q / 2)) := by field_simp
    _ ≤ _ := by gcongr
variable {p : ℕ} [Fact p.Prime] {S : Shape d s}
private lemma leaks_smul {ι V : Type} [Fintype ι] {P : Packet V p} {x y : ι → V}
    {M : Matrix ι ι (ZMod p)} {ℓ : ℝ} (h : Leaks P x y M ℓ) (c : ZMod p) :
    Leaks P x y (c • M) ℓ := by
  unfold Leaks
  have e : discrepancy (P.F ∘ x) (P.F ∘ y) (c • M) =
      c • discrepancy (P.F ∘ x) (P.F ∘ y) M :=
    Matrix.ext fun _ _ => mul_assoc _ _ _
  rw [e]
  exact LowRank.smul h c
private lemma leakage (fit : Fits d a σ q D m ν)
    (P : Packet (Reduct d s p) p) (str : Supports S P a q) (large : m ≤ p)
    {g : G d (Polynomial (W p s (ZMod p)))} (curve : Horizontal S g D) (t : (W p s (ZMod p))) :
    Leaks P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : (W p s (ZMod p)))) g)
      (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g) (matrix (W.base t))
      (10 * (d : ℝ)^3 * σ / a) := by
  obtain ⟨B, hsub, hsize, hw⟩ := str.curve σ fit.σpos fit.small fit.large
  choose w wd we ws using hw g D curve 0
  let evalAt (z : ℤ) := Unitriangular.map (evalRingHom (z : (W p s (ZMod p)))) g
  let L : Line (ZMod p) P.V P.B ν (D * (4 * d^2 * q)) (4 * (d : ℝ)^3 * σ / a) :=
    { F := P.F ∘ evalAt
      π := P.π
      left_inv := fun _ => P.left_inv _
      plus := B ∘ evalAt
      sub := fun _ => hsub _
      size := fun _ => hsize _
      w := w
      degree := wd
      constantCoeff := fun b v => by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simpa only [Function.comp_apply, evalAt, Int.cast_zero, map_zero] using we b v
      samples := fun b z h lh => by
        simpa only [Function.comp_apply, evalAt, map_intCast] using ws b (z : (W p s (ZMod p))) h
          ((show (h : ℝ) + 1 ≤ ν by exact_mod_cast lh).trans fit.many) }
  have hinj : Function.Injective (fun j : Fin m => (j.val : ZMod p)) :=
    fun j k e => Fin.ext (CharP.natCast_injOn_Iio _ p
      (j.isLt.trans_le large) (k.isLt.trans_le large) e)
  obtain ⟨u, he⟩ := cast_surjective p s t
  change (u : (W p s (ZMod p))) = t at he
  subst t
  rw [map_intCast]
  suffices h : Leaks P (fun j : Slot m ν => evalAt j.1.val)
      (fun j => evalAt (u + j.1.val)) (matrix (u : ZMod p))
      (10 * (d : ℝ)^3 * σ / a) by
    simpa only [evalAt, Int.cast_natCast, Int.cast_add] using h
  refine (L.rank_bound m u hinj).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [show Fintype.card (Slot m ν) = m * ν by simp [Slot]]
  push_cast
  exact (add_le_add_right fit.loss _).trans (le_of_eq (by ring))
variable {K R : Type} [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R] {H : ℝ}
private lemma trip (fit : Fits d a σ q D m ν)
    (P : Families d s) (str : P.Strong S a q)
    {g : G d (Polynomial R)} (curve : Horizontal S g D)
    (t : R) (hH : 0 ≤ H) (x y : 𝓞 K) (hy : y ≠ 0)
    (he : algebraMap (𝓞 K) R y * t = algebraMap (𝓞 K) R x)
    (hxy : ∀ v : InfinitePlace K, v x ≤ Real.exp H ∧ v y ≤ Real.exp H) :
    Trip K P (fun j : Slot m ν => Unitriangular.map (evalRingHom (j.1.val : R)) g)
      (fun j => Unitriangular.map (evalRingHom (t + j.1.val)) g)
      (10 * m * ν * (Real.log (2 + m) + H)) (10 * (d : ℝ)^3 * σ / a) := by
  refine ⟨cleared x y, Good.mk' (det_cleared_ne x y hy) (row_cleared x y hH hxy) ?_⟩
  filter_upwards [eventually_ge_atTop m] with p hp _ φ k
  have hi : residue K φ y * W.base (φ t) = residue K φ x :=
    (_root_.map_mul (W.base.comp φ) _ _).symm.trans (congrArg _ he)
  rw [map_cleared, cleared_eq hi]
  apply leaks_smul
  simpa only [← eval_map_curve, map_natCast, _root_.map_add, _root_.map_mul, eval_C_matrix]
    using leakage fit _ (str p) hp ((curve.map φ).left k) (φ t)
theorem interpolationBound : InterpolationBound := by
  intro d s _ S a σ hd ha ha' hσ hσ'
  filter_upwards [parameters_fit hd ha ha' hσ hσ'] with q hq
  rintro P str K _ _ R _ _ D g curve t H hH ⟨x, y, hy, he, hxy⟩
  refine ⟨trip (hq D) P str curve t hH x y hy he hxy, ?_⟩
  have back := trip (hq D) P str (curve.translate t) (-t) hH (-x) y hy
    (by rw [mul_neg, he, map_neg]) (fun v => by
      simpa [← v.norm_embedding_eq] using hxy v)
  simpa only [eval_taylor_curve, ← add_comm t, add_neg_cancel_left] using back
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
end

-- === MOD 271: OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.Transport ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
theorem shiftBound : ShiftBound :=
  of_hermite AlgebraicTransport.Hermite.interpolationBound
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
end

-- === MOD 272: OAI.NumberTheory.ABC.Decoder.Decode ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker
variable {k : Type*} [CommRing k]
  {n : ℕ} {L A R D B V M : Type*}
  [Fintype R] [DecidableEq D] [Fintype V]
public def HasDecode (β : ℝ) (S : L → A → Matrix R D k) (first : A)
    (proj : Matrix B V k) (F : L → Fin n → M → Matrix V B k) : Prop :=
  ∀ (target : L) (mask : Fin n → M),
    ∃ dec : Matrix ((Fin n → B) × D) ((Fin n → V) × R) k,
      ∀ (i : L) (P : Fin n → Matrix V B k) (J : Finset (Fin n)),
        (J.card : ℝ) ≤ β * n →
        (∀ j ∉ J, P j = F i j (mask j)) →
        (∀ a, dec * (piKronecker P ⊗ₖ (S i first - S i a)) = 0) ∧
        (i = target → dec * (piKronecker P ⊗ₖ S i first)
          = piKronecker (fun j => proj * P j) ⊗ₖ (1 : Matrix D D k))
end OAI.NumberTheory.ABC.Decoder
end
end

-- === MOD 273: OAI.NumberTheory.ABC.Polar.Moments ===
section
namespace OAI.NumberTheory.ABC.Polar
open Fintype
public structure Moments {I J : Type*} [Fintype I] [Fintype J] (A : I → J → ℤ) : Prop where
  second (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 2 = card I * ∑ j, v j ^ 2
  fourth (v : J → ℝ) :
    ∑ i, (∑ j, (A i j : ℝ) * v j) ^ 4 ≤ 3 * (card I : ℝ) * (∑ j, v j ^ 2) ^ 2
public def SignsStatement : Prop :=
  ∀ Q : ℕ, 2 ≤ Q → (∃ b : ℕ, Q = 2 ^ b) → ∀ (J : Type) [Fintype J] (n : ℕ),
    card J ≤ Q → Q ^ 2 ∣ n →
    ∃ A : Fin n → J → ℤ, (∀ i j, |A i j| = 1) ∧ Moments A
end OAI.NumberTheory.ABC.Polar
end

-- === MOD 274: OAI.NumberTheory.ABC.Polar.Statement ===
section
namespace OAI.NumberTheory.ABC.Polar
open OAI.NumberTheory.ABC.Witt Filter
public structure Polarization {I J : Type} [Fintype J] [DecidableEq I]
    (A : I → J → ℤ) (p s : ℕ) [Fact p.Prime] (D d : ℝ) where
  T : WP J s (ZMod p) →ₗ[ZMod p] WP I s (ZMod p)
  one : T 1 = 1
  deg (f) (i : I) : Deg (fun x => if x.1 = i then wt p x else 0) d (T f)
  jet {f g z r} : Deg (wt p) D f → Deg (wt p) D g → Jet z r f g →
    Jet (fun i => ∑ j, (A i j : W p s (ZMod p)) * z j) r (T f) (T g)
public def PolarStatement : Prop :=
  ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [DecidableEq I]
    {A : I → J → ℤ} {s q : ℕ},
    Moments A → 0 < s → 2 ≤ q →
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Nonempty (Polarization A p s
        ((Fintype.card I : ℝ) * q * (p : ℝ) ^ (s - 1) / 10000)
        ((s : ℝ) * q * (p : ℝ) ^ (s - 1)))
end OAI.NumberTheory.ABC.Polar
end

-- === MOD 275: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Robustness ===
section
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Polar OAI.NumberTheory.ABC.Decoder Filter
public def Robust {d s p : ℕ} [NeZero d] [Fact p.Prime]
    (P : Packet (Reduct d s p) p) (a : ℝ) (q : ℕ) : Prop :=
  ∀ {n : ℕ} {σ L Alt Row Col : Type}
    [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ}
    {z : L → σ → W p s (ZMod p)} {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
    {D degree radius β : ℝ},
    Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) →
    (∀ target, HasCert z S first target degree radius) →
    0 ≤ D → degree ≤ D → 0 ≤ β →
    (a + β * (4 * (d : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius →
    HasDecode β S first P.π
      (fun i j mask => P.F (mask * central d (∑ x, (A j x : W p s (ZMod p)) * z i x)))
public def RobustPacketExistence : Prop :=
  ∀ {d s : ℕ} [NeZero d] [NeZero s] (S : Shape d s), 2 ≤ s →
    ∀ (a : ℝ), 0 < a → a ≤ 1/4 →
      ∀ᶠ q : ℕ in atTop, ∃ P : Families d s,
        P.Strong S a q ∧ ∀ (p : ℕ) [Fact p.Prime], Robust (P p) a q
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

-- === MOD 276: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Coordinates ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC.Decoder (Root)
variable {d s : ℕ} {B : Shape d s}
public structure Slot (B : Shape d s) where
  root : Root d
  idx : Fin s
  lt : idx.val < B.jump root
  deriving DecidableEq
theorem Slot.ext {B : Shape d s} {a b : Slot B} (h1 : a.root = b.root) (h2 : a.idx = b.idx) : a = b := by cases a; cases b; simp_all
public instance : Fintype (Slot B) := Fintype.ofInjective
  (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
public def Slot.central (B : Shape d s) [NeZero d] (j : Fin s) : Slot B :=
  ⟨Root.top d, j, by simp⟩
public def smallWt (p : ℕ) (v : Slot B) : ℝ :=
  (p : ℝ)^v.idx.val
public def carnot (p : ℕ) (v : Slot B) : ℝ :=
  v.root.step * smallWt p v
public abbrev Ambient (p : ℕ) (B : Shape d s) (q : ℕ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (d:ℝ)^2 * q * (p:ℝ)^(s-1)}
public abbrev Aperture (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :=
  {m : Slot B →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

-- === MOD 277: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder (G central)
variable {d s : ℕ}
public def centerVar (p : ℕ) (B : Shape d s) [NeZero d] :
    W p s (MvPolynomial (Slot B) (ZMod p)) :=
  W.mk fun j => X (Slot.central B j)
public structure Orbit (p : ℕ) (B : Shape d s) [NeZero d] [Fact p.Prime] [NeZero s] where
  point : Reduct d s p → Slot B → MvPolynomial (Slot B) (ZMod p)
  tri g (n m : Slot B →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0
  center (g : Reduct d s p) : ∃ θ : W p s (MvPolynomial (Slot B) (ZMod p)),
    WDeg (carnot p) d θ ∧ ∀ y : W p s (ZMod p),
      W.map (aeval (point (g * central d y))) θ
        = W.map C y + centerVar p B
  curve (g : G d (Polynomial (W p s (ZMod p)))) (D : ℕ) (hg : Horizontal B g D)
      (t : W p s (ZMod p)) :
    ∃ path : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (D * carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (W.base t)) X) (path v) =
        point (Unitriangular.map (Polynomial.evalRingHom t) g) v) ∧
      ∀ x : W p s (ZMod p), ∃ change : Slot B → MvPolynomial (Option (Slot B)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (W.base x) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (Unitriangular.map (Polynomial.evalRingHom x) g) v)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

-- === MOD 278: OAI.NumberTheory.ABC.Decoder.SlotDefs ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
variable {s : ℕ}
public structure Slot (s : ℕ) where
  root : Root s
  idx : Fin s
  lt : idx.val < root.step
  deriving DecidableEq
theorem Slot.ext {s : ℕ} {a b : Slot s} (h1 : a.root = b.root) (h2 : a.idx = b.idx) : a = b := by cases a; cases b; simp_all
public instance : Fintype (Slot s) := Fintype.ofInjective
  (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
public def Slot.central [NeZero s] (j : Fin s) : Slot s :=
  ⟨Root.top s, j, by simp [Root.step, Root.top]⟩
public def smallWt (p : ℕ) (v : Slot s) : ℝ :=
  (p : ℝ)^v.idx.val
public def carnot (p : ℕ) (v : Slot s) : ℝ :=
  v.root.step * smallWt p v
public abbrev Ambient (p s q : ℕ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (carnot p) m ≤ 4 * (s:ℝ)^2 * q * (p:ℝ)^(s-1)}
public abbrev Aperture (p s q : ℕ) (a : ℝ) :=
  {m : Slot s →₀ ℕ // Finsupp.weight (smallWt p) m ≤ a * q * (p:ℝ)^(s-1)}
end OAI.NumberTheory.ABC.Decoder
end
end

-- === MOD 279: OAI.NumberTheory.ABC.Decoder.OrbitNormal ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.NormalForm
open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
variable {p s : ℕ} [Fact p.Prime]
  {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
variable {l h : G s (W p s R)}
section
public def IsL (l : G s (W p s R)) : Prop :=
  ∀ (r : Root s) (j : Fin s), r.step ≤ j.val → (entry l r).slot j = 0
public def IsH (h : G s (W p s R)) : Prop :=
  ∀ r : Root s, W.Starts r.step (entry h r)
theorem IsL.one : IsL (1 : G s (W p s R)) := by
  intro r j _
  rw [entry_one, W.slot_zero]
theorem IsH.one : IsH (1 : G s (W p s R)) := by
  intro r
  rw [entry_one]
  exact W.Starts.zero
theorem IsL.map (hl : IsL l) (f : F) : IsL (Unitriangular.map (W.map f) l) := by
  intro r j hj
  rw [entry_map, W.slot_map, hl r j hj, map_zero]
theorem IsH.map (hh : IsH h) (f : F) : IsH (Unitriangular.map (W.map f) h) := by
  intro r j hj
  rw [entry_map, W.slot_map, hh r j hj, map_zero]
theorem IsL.central_mul [NeZero s] (hl : IsL l) (y : W p s R) :
    IsL (central s y * l) := by
  intro r j hj
  have h : Root.top s ≠ r := by
    rintro rfl
    rw [Root.step_top] at hj
    exact j.isLt.not_ge hj
  rw [entry_central_mul, if_neg h, zero_add, hl r j hj]
theorem isH_simple [NeZero s] (i : Fin s) {x : W p s R} (hx : W.base x = 0) :
    IsH (simple i x) := by
  intro r
  rw [entry_simple]
  split
  · next e => rw [← e, Root.step_simple, W.starts_one_iff, hx]
  · exact W.Starts.zero
theorem IsH.mul [CharP R p] {h₁ h₂ : G s (W p s R)}
    (hh₁ : IsH h₁) (hh₂ : IsH h₂) : IsH (h₁ * h₂) := by
  intro r
  rw [entry_mul]
  refine ((hh₁ r).add (hh₂ r)).add (W.Starts.sum fun k _ => ?_)
  rw [← r.step_add k]
  exact (hh₁ _).mul (hh₂ _)
public def lo (n : ℕ) (x : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then x.slot j else 0
public def hi (n : ℕ) (x : W p s R) : W p s R :=
  W.mk fun j => if j.val < n then 0 else x.slot j
omit [Fact p.Prime] in
@[simp]  theorem slot_lo (n : ℕ) (x : W p s R) (j : Fin s) :
    (lo n x).slot j = if j.val < n then x.slot j else 0 := rfl
omit [Fact p.Prime] in
@[simp]  theorem slot_hi (n : ℕ) (x : W p s R) (j : Fin s) :
    (hi n x).slot j = if j.val < n then 0 else x.slot j := rfl
theorem lo_add_hi (n : ℕ) (x : W p s R) : lo n x + hi n x = x := by
  refine W.ext fun j => ?_
  rw [W.slot_add_of_disjoint, slot_lo, slot_hi]
  · split
    · exact add_zero _
    · exact zero_add _
  · intro j
    rw [slot_lo, slot_hi]
    split
    · exact .inr rfl
    · exact .inl rfl
theorem lo_hi_add {n : ℕ} {x y : W p s R}
    (hx : ∀ j : Fin s, n ≤ j.val → x.slot j = 0)
    (hy : W.Starts n y) :
    lo n (x + y) = x ∧ hi n (x + y) = y := by
  have hd : ∀ j, x.slot j = 0 ∨ y.slot j = 0 := by
    intro j
    rcases lt_or_ge j.val n with h | h
    · exact .inr (hy j h)
    · exact .inl (hx j h)
  constructor
  · refine W.ext fun j => ?_
    rw [slot_lo, W.slot_add_of_disjoint _ _ hd]
    split
    · next h => rw [hy j h, add_zero]
    · next h => rw [hx j (not_lt.mp h)]
  · refine W.ext fun j => ?_
    rw [slot_hi, W.slot_add_of_disjoint _ _ hd]
    split
    · next h => rw [hy j h]
    · next h => rw [hx j (not_lt.mp h), zero_add]
end
public def splice (g : G s (W p s R)) (r : Root s) : W p s R :=
  entry g r - ∑ k, lo (r.left k).step (splice g (r.left k)) *
    hi (r.right k).step (splice g (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k
theorem splice_eq (g : G s (W p s R)) (r : Root s) :
    splice g r = entry g r - ∑ k, lo (r.left k).step (splice g (r.left k)) *
      hi (r.right k).step (splice g (r.right k)) := by
  rw [splice]
public def N (g : G s (W p s R)) : G s (W p s R) :=
  G.ofEntry fun r => lo r.step (splice g r)
public def tail (g : G s (W p s R)) : G s (W p s R) :=
  G.ofEntry fun r => hi r.step (splice g r)
theorem entry_N (g : G s (W p s R)) (r : Root s) :
    entry (N g) r = lo r.step (splice g r) :=
  entry_ofEntry _ _
theorem entry_tail (g : G s (W p s R)) (r : Root s) :
    entry (tail g) r = hi r.step (splice g r) :=
  entry_ofEntry _ _
theorem isL_N (g : G s (W p s R)) : IsL (N g) := by
  intro r j hj
  rw [entry_N, slot_lo, if_neg hj.not_gt]
theorem isH_tail (g : G s (W p s R)) : IsH (tail g) := by
  intro r j hj
  rw [entry_tail, slot_hi, if_pos hj]
theorem factor (g : G s (W p s R)) : N g * tail g = g := by
  apply entry_ext
  intro r
  rw [entry_mul]
  simp only [entry_N, entry_tail]
  rw [lo_add_hi, splice_eq, sub_add_cancel]
theorem splice_mul (hl : IsL l) (hh : IsH h) (r : Root s) :
    splice (l * h) r = entry l r + entry h r := by
  induction r using (measure Root.step).wf.induction with
  | h r ih =>
    rw [splice_eq, entry_mul, add_sub_assoc, add_eq_left, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih _ (r.step_left_lt k), ih _ (r.step_right_lt k),
      (lo_hi_add (hl _) (hh _)).1, (lo_hi_add (hl _) (hh _)).2]
theorem N_unique (hl : IsL l) (hh : IsH h) : N (l * h) = l := by
  apply entry_ext
  intro r
  rw [entry_N, splice_mul hl hh, (lo_hi_add (hl _) (hh _)).1]
theorem tail_unique (hl : IsL l) (hh : IsH h) : tail (l * h) = h := by
  have hf := factor (l * h)
  rw [N_unique hl hh] at hf
  exact mul_left_cancel hf
theorem map_N (f : F) (g : G s (W p s R)) :
    Unitriangular.map (W.map f) (N g) = N (Unitriangular.map (W.map f) g) := by
  have hf := N_unique ((isL_N g).map f) ((isH_tail g).map f)
  rw [← map_mul, factor] at hf
  exact hf.symm
theorem IsL.N_eq_self (hl : IsL l) : N l = l := by
  simpa only [mul_one] using N_unique hl .one
@[simp]  theorem N_one : N (1 : G s (W p s R)) = 1 :=
  IsL.one.N_eq_self
theorem isH_of_N_eq_one {g : G s (W p s R)} (h : N g = 1) : IsH g := by
  rw [← factor g, h, one_mul]
  exact isH_tail g
section
variable [CharP R p]
theorem N_mul_right (g : G s (W p s R)) (hh : IsH h) : N (g * h) = N g := by
  have hf := N_unique (isL_N g) ((isH_tail g).mul hh)
  rw [← mul_assoc, factor] at hf
  exact hf
@[simp]  theorem N_mul_N (g g' : G s (W p s R)) : N (g * N g') = N (g * g') := by
  rw [← N_mul_right _ (isH_tail g'), mul_assoc, factor]
theorem IsH.inv (hh : IsH h) : IsH h⁻¹ := by
  apply isH_of_N_eq_one
  rw [← N_mul_right _ hh, inv_mul_cancel, N_one]
end
public def coords (g : G s (W p s R)) (v : Slot s) : R :=
  (entry g v.root).slot v.idx
public def cell (p : ℕ) [Fact p.Prime] (x : Slot s → R) : G s (W p s R) :=
  G.ofEntry fun r =>
    W.mk fun j => if h : j.val < r.step then x ⟨r, j, h⟩ else 0
theorem slot_cell (x : Slot s → R) (r : Root s) (j : Fin s) :
    (entry (cell p x) r).slot j = if h : j.val < r.step then x ⟨r, j, h⟩ else 0 := by
  rw [cell, entry_ofEntry]
theorem isL_cell (x : Slot s → R) : IsL (cell p x) := by
  intro r j hj
  rw [slot_cell, dif_neg hj.not_gt]
@[simp]  theorem coords_cell (x : Slot s → R) : coords (cell p x) = x := by
  funext v
  rw [coords, slot_cell, dif_pos v.lt]
theorem IsL.cell_coords (hl : IsL l) : cell p (coords l) = l := by
  apply entry_ext
  intro r
  refine W.ext fun j => ?_
  rw [slot_cell]
  split
  · rfl
  · next h => exact (hl _ _ (not_lt.mp h)).symm
@[simp]  theorem N_cell (x : Slot s → R) : N (cell p x) = cell p x :=
  (isL_cell x).N_eq_self
@[simp]  theorem cell_coords_N (g : G s (W p s R)) :
    cell p (coords (N g)) = N g :=
  (isL_N _).cell_coords
theorem map_coords (f : F) (g : G s (W p s R)) (v : Slot s) :
    f (coords g v) = coords (Unitriangular.map (W.map f) g) v := rfl
theorem map_cell (f : F) (x : Slot s → R) :
    Unitriangular.map (W.map f) (cell p x) = cell p (fun v => f (x v)) := by
  apply entry_ext
  intro r
  refine W.ext fun j => ?_
  rw [entry_map, W.slot_map, slot_cell, slot_cell]
  split
  · rfl
  · rw [map_zero]
end OAI.NumberTheory.ABC.Decoder.NormalForm
end
end

-- === MOD 280: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Cosets ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
open OAI.LinearAlgebra OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot smallWt carnot
open OAI.NumberTheory.ABC.Decoder.NormalForm (lo hi slot_lo slot_hi lo_add_hi lo_hi_add)
variable {p d s : ℕ} [Fact p.Prime]
  {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S]
variable {B : Shape d s} {l h : G d (W p s R)}
section
public def IsL (B : Shape d s) (l : G d (W p s R)) : Prop :=
  ∀ (r : Root d) (j : Fin s), B.jump r ≤ j.val → (entry l r).slot j = 0
public def IsH (B : Shape d s) (h : G d (W p s R)) : Prop :=
  ∀ r : Root d, W.Starts (B.jump r) (entry h r)
theorem IsH.one : IsH B (1 : G d (W p s R)) := by
  intro r
  rw [entry_one]
  exact W.Starts.zero
theorem IsL.map (hl : IsL B l) (f : F) : IsL B (Unitriangular.map (W.map f) l) := by
  intro r j hj
  rw [entry_map, W.slot_map, hl r j hj, map_zero]
theorem IsH.map (hh : IsH B h) (f : F) : IsH B (Unitriangular.map (W.map f) h) := by
  intro r j hj
  rw [entry_map, W.slot_map, hh r j hj, map_zero]
theorem IsL.central_mul [NeZero d] (hl : IsL B l) (y : W p s R) :
    IsL B (central d y * l) := by
  intro r j hj
  have h : Root.top d ≠ r := by
    rintro rfl
    rw [B.jump_top] at hj
    exact j.isLt.not_ge hj
  rw [entry_central_mul, if_neg h, zero_add, hl r j hj]
theorem IsH.mul [CharP R p] {h₁ h₂ : G d (W p s R)}
    (hh₁ : IsH B h₁) (hh₂ : IsH B h₂) : IsH B (h₁ * h₂) := by
  intro r
  rw [entry_mul]
  refine ((hh₁ r).add (hh₂ r)).add (W.Starts.sum fun k _ => ?_)
  rw [← B.jump_add r k]
  exact (hh₁ _).mul (hh₂ _)
end
public def splice (B : Shape d s) (g : G d (W p s R)) (r : Root d) : W p s R :=
  entry g r - ∑ k, lo (B.jump (r.left k)) (splice B g (r.left k)) *
    hi (B.jump (r.right k)) (splice B g (r.right k))
termination_by r.step
decreasing_by
  · exact r.step_left_lt k
  · exact r.step_right_lt k
theorem splice_eq (g : G d (W p s R)) (r : Root d) :
    splice B g r = entry g r - ∑ k, lo (B.jump (r.left k)) (splice B g (r.left k)) *
      hi (B.jump (r.right k)) (splice B g (r.right k)) := by
  rw [splice]
public def N (B : Shape d s) (g : G d (W p s R)) : G d (W p s R) :=
  G.ofEntry fun r => lo (B.jump r) (splice B g r)
public def tail (B : Shape d s) (g : G d (W p s R)) : G d (W p s R) :=
  G.ofEntry fun r => hi (B.jump r) (splice B g r)
theorem entry_N (g : G d (W p s R)) (r : Root d) :
    entry (N B g) r = lo (B.jump r) (splice B g r) :=
  entry_ofEntry _ _
theorem entry_tail (g : G d (W p s R)) (r : Root d) :
    entry (tail B g) r = hi (B.jump r) (splice B g r) :=
  entry_ofEntry _ _
theorem isL_N (B : Shape d s) (g : G d (W p s R)) : IsL B (N B g) := by
  intro r j hj
  rw [entry_N, slot_lo, if_neg hj.not_gt]
theorem isH_tail (B : Shape d s) (g : G d (W p s R)) : IsH B (tail B g) := by
  intro r j hj
  rw [entry_tail, slot_hi, if_pos hj]
theorem factor (B : Shape d s) (g : G d (W p s R)) : N B g * tail B g = g := by
  apply entry_ext
  intro r
  rw [entry_mul]
  simp only [entry_N, entry_tail]
  rw [lo_add_hi, splice_eq, sub_add_cancel]
theorem splice_mul (hl : IsL B l) (hh : IsH B h) (r : Root d) :
    splice B (l * h) r = entry l r + entry h r := by
  induction r using (measure Root.step).wf.induction with
  | h r ih =>
    rw [splice_eq, entry_mul, add_sub_assoc, add_eq_left, sub_eq_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih _ (r.step_left_lt k), ih _ (r.step_right_lt k),
      (lo_hi_add (hl _) (hh _)).1, (lo_hi_add (hl _) (hh _)).2]
theorem N_unique (hl : IsL B l) (hh : IsH B h) : N B (l * h) = l := by
  apply entry_ext
  intro r
  rw [entry_N, splice_mul hl hh, (lo_hi_add (hl _) (hh _)).1]
theorem tail_unique (hl : IsL B l) (hh : IsH B h) : tail B (l * h) = h := by
  have hf := factor B (l * h)
  rw [N_unique hl hh] at hf
  exact mul_left_cancel hf
theorem map_N (f : F) (g : G d (W p s R)) :
    Unitriangular.map (W.map f) (N B g) = N B (Unitriangular.map (W.map f) g) := by
  have hf := N_unique ((isL_N B g).map f) ((isH_tail B g).map f)
  rw [← map_mul, factor] at hf
  exact hf.symm
theorem IsL.N_eq_self (hl : IsL B l) : N B l = l := by
  simpa only [mul_one] using N_unique hl .one
section
variable [CharP R p]
theorem N_mul_right (g : G d (W p s R)) (hh : IsH B h) : N B (g * h) = N B g := by
  have hf := N_unique (isL_N B g) ((isH_tail B g).mul hh)
  rw [← mul_assoc, factor] at hf
  exact hf
@[simp]  theorem N_mul_N (g g' : G d (W p s R)) : N B (g * N B g') = N B (g * g') := by
  rw [← N_mul_right _ (isH_tail B g'), mul_assoc, factor]
end
public def coords (B : Shape d s) (g : G d (W p s R)) (v : Slot B) : R :=
  (entry g v.root).slot v.idx
public def cell (p : ℕ) [Fact p.Prime] (x : Slot B → R) : G d (W p s R) :=
  G.ofEntry fun r =>
    W.mk fun j => if h : j.val < B.jump r then x ⟨r, j, h⟩ else 0
theorem slot_cell (x : Slot B → R) (r : Root d) (j : Fin s) :
    (entry (cell p x) r).slot j = if h : j.val < B.jump r then x ⟨r, j, h⟩ else 0 := by
  rw [cell, entry_ofEntry]
theorem isL_cell (x : Slot B → R) : IsL B (cell p x) := by
  intro r j hj
  rw [slot_cell, dif_neg hj.not_gt]
@[simp]  theorem coords_cell (x : Slot B → R) : coords B (cell p x) = x := by
  funext v
  rw [coords, slot_cell, dif_pos v.lt]
theorem IsL.cell_coords (hl : IsL B l) : cell p (coords B l) = l := by
  apply entry_ext
  intro r
  refine W.ext fun j => ?_
  rw [slot_cell]
  split
  · rfl
  · next h => exact (hl _ _ (not_lt.mp h)).symm
@[simp]  theorem N_cell (x : Slot B → R) : N B (cell p x) = cell p x :=
  (isL_cell x).N_eq_self
@[simp]  theorem cell_coords_N (g : G d (W p s R)) :
    cell p (coords B (N B g)) = N B g :=
  (isL_N B _).cell_coords
theorem map_coords (f : F) (g : G d (W p s R)) (v : Slot B) :
    f (coords B g v) = coords B (Unitriangular.map (W.map f) g) v := rfl
theorem map_cell (f : F) (x : Slot B → R) :
    Unitriangular.map (W.map f) (cell p x) = cell p (fun v => f (x v)) := by
  apply entry_ext
  intro r
  refine W.ext fun j => ?_
  rw [entry_map, W.slot_map, slot_cell, slot_cell]
  split
  · rfl
  · rw [map_zero]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
end
end

-- === MOD 281: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Weights ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot smallWt carnot
open OAI.NumberTheory.ABC.Decoder.NormalForm (lo hi slot_lo slot_hi)
variable {σ R : Type*} [CommRing R]
variable {p d s : ℕ} [Fact p.Prime]
public def HasDegree (w : σ → ℝ) (D : ℝ) (g : G d (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root d, WDeg w (D * r.step) (entry g r)
public def IsSmall (w : σ → ℝ) (g : G d (W p s (MvPolynomial σ R))) : Prop :=
  ∀ r : Root d, WLow w 1 (entry g r)
variable {B : Shape d s} {D : ℝ} {w : σ → ℝ} {g h : G d (W p s (MvPolynomial σ R))}
theorem degree_N {e : Root d → ℝ}
    (hg : ∀ r, WDeg w (e r) (entry g r))
    (hd : ∀ (r : Root d) k, e (r.left k) + e (r.right k) ≤ e r) :
    ∀ r, WDeg w (e r) (entry (N B g) r) := by
  have hlo {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (lo n x) := by
    intro j; rw [slot_lo]
    split
    · exact hx j
    · exact Deg.zero
  have hhi {x : W p s (MvPolynomial σ R)} {e} (hx : WDeg w e x) (n) : WDeg w e (hi n x) := by
    intro j; rw [slot_hi]
    split
    · exact Deg.zero
    · exact hx j
  have bound (r) : WDeg w (e r) (splice B g r) := by
    induction r using (measure Root.step).wf.induction with
    | h r ih =>
      rw [splice_eq]
      refine (hg r).sub (WDeg.sum fun k _ => ?_)
      exact ((hlo (ih _ (r.step_left_lt k)) _).mul
        (hhi (ih _ (r.step_right_lt k)) _)).mono (hd r k)
  intro r
  rw [entry_N]
  exact hlo (bound r) _
theorem HasDegree.normal (hg : HasDegree w D g) : HasDegree w D (N B g) := by
  apply degree_N hg
  intro r k
  rw [← mul_add, ← Nat.cast_add, r.step_add]
theorem IsSmall.normal (hg : IsSmall w g) : IsSmall w (N B g) := by
  simp only [IsSmall, wlow_iff_wdeg_neg] at *
  apply degree_N hg
  intros
  norm_num
variable {x : Slot B → MvPolynomial σ R}
theorem HasDegree.mul (hg : HasDegree w D g) (hh : HasDegree w D h) :
    HasDegree w D (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WDeg.sum fun k _ => ?_)
  rw [← r.step_add k, Nat.cast_add, mul_add]
  exact (hg _).mul (hh _)
theorem HasDegree.onSlot (hg : HasDegree w D g) (v : Slot B) :
    Deg w (D * carnot p v) (coords B g v) := by
  simpa only [mul_assoc, carnot, coords, smallWt] using hg v.root v.idx
theorem hasDegree_cell (hx : ∀ v, Deg w (D * carnot p v) (x v)) :
    HasDegree w D (cell p x) := by
  intro r j
  rw [slot_cell]
  split
  next h => simpa only [mul_assoc, carnot, smallWt] using hx ⟨r, j, h⟩
  · exact Deg.zero
theorem IsSmall.mul (hg : IsSmall w g) (hh : IsSmall w h) :
    IsSmall w (g * h) := by
  intro r
  rw [entry_mul]
  refine ((hg r).add (hh r)).add (WLow.sum fun k _ => ?_)
  exact ((hg _).mul (hh _)).mono (by norm_num)
theorem IsSmall.onSlot (hg : IsSmall w g) (v : Slot B) :
    Low w (smallWt p v) (coords B g v) := by
  simpa only [one_mul, smallWt, coords] using hg v.root v.idx
theorem isSmall_cell (hx : ∀ v, Low w (smallWt p v) (x v)) :
    IsSmall w (cell p x) := by
  intro r j
  rw [slot_cell, one_mul]
  split
  next h => exact hx ⟨r, j, h⟩
  · exact Low.zero
public def smallIdeal (hw : ∀ i, 0 ≤ w i) : Ideal (W p s (MvPolynomial σ R)) where
  carrier := {y | WLow w 1 y}
  add_mem' := WLow.add
  zero_mem' := WLow.zero
  smul_mem' := by
    intro x y hy
    change WLow w 1 (x * y)
    rw [← zero_add (1 : ℝ)]
    exact (WLow.any hw).mul hy
theorem small_iff (hw : ∀ i, 0 ≤ w i) :
    IsSmall w g ↔ Unitriangular.map (Ideal.Quotient.mk (smallIdeal hw)) g = 1 := by
  constructor
  · intro ha
    apply entry_ext
    intro r
    rw [entry_map, entry_one, Ideal.Quotient.eq_zero_iff_mem]
    exact ha r
  · intro ha r
    change entry g r ∈ smallIdeal hw
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← entry_map, ha, entry_one]
theorem IsSmall.conj (hg : IsSmall w g) (hw : ∀ i, 0 ≤ w i)
    (h : G d (W p s (MvPolynomial σ R))) :
    IsSmall w (h * g * h⁻¹) := by
  rw [small_iff hw, map_mul, map_mul, map_inv, (small_iff hw).mp hg, mul_one, mul_inv_cancel]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.NormalForm
end
end

-- === MOD 282: OAI.NumberTheory.ABC.Decoder.Slot ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp
variable {s : ℕ} (p : ℕ)
@[simp]  theorem Slot.central_root [NeZero s] (i : Fin s) :
    (Slot.central i).root = Root.top s := rfl
@[simp]  theorem Slot.central_idx [NeZero s] (i : Fin s) :
    (Slot.central i).idx = i := rfl
theorem Slot.card_le (s : ℕ) : Fintype.card (Slot s) ≤ s^3 := by
  calc
    _ ≤ Fintype.card (Root s × Fin s) := Fintype.card_le_of_injective
      (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    _ ≤ _ := by
      rw [Fintype.card_prod, Fintype.card_fin, pow_succ]
      exact Nat.mul_le_mul_right _ (Root.card_le s)
theorem smallWt_nonneg (v : Slot s) : 0 ≤ smallWt p v := by unfold smallWt; positivity
theorem smallWt_le_carnot (v : Slot s) : smallWt p v ≤ carnot p v :=
  le_mul_of_one_le_left (smallWt_nonneg ..) (by exact_mod_cast show 1 ≤ _ from v.root.step_pos)
theorem carnot_le (v : Slot s) : carnot p v ≤ s * smallWt p v :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast v.root.step_le) (smallWt_nonneg ..)
theorem weight_smallWt_le (m : Slot s →₀ ℕ) :
    weight (smallWt p) m ≤ weight (carnot p) m :=
  Witt.weight_mono (smallWt_le_carnot p) m
theorem weight_carnot_le (m : Slot s →₀ ℕ) :
    weight (carnot p) m ≤ s * weight (smallWt p) m := by
  rw [← Witt.weight_smul]
  exact Witt.weight_mono (fun v => carnot_le p v) m
variable {p} {q : ℕ} {a : ℝ}
theorem Aperture.carnot_le (ha : a ≤ 1) (m : Aperture p s q a) :
    weight (carnot p) m.val ≤ (s:ℝ)^2 * q * (p:ℝ)^(s-1) := by
  refine (weight_carnot_le ..).trans ?_
  refine (mul_le_mul_of_nonneg_left m.property (Nat.cast_nonneg s)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  have hs : (s:ℝ) ≤ s^2 := by exact_mod_cast show s ≤ s^2 by nlinarith
  gcongr
  exact (mul_le_of_le_one_right (by positivity) ha).trans hs
public def Aperture.embed (ha : a ≤ 1) : Aperture p s q a ↪ Ambient p s q where
  toFun m := ⟨m.val, by
    refine (m.carnot_le ha).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by norm_num)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun v : Ambient p s q => v.val) h)
@[simp]  theorem Aperture.val_embed (ha : a ≤ 1) (m : Aperture p s q a) :
    (Aperture.embed ha m).val = m.val := rfl
public instance : Nonempty (Ambient p s q) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
theorem Aperture.nonempty (ha : 0 ≤ a) : Nonempty (Aperture p s q a) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
variable (p) [Fact p.Prime]
theorem one_le_smallWt (v : Slot s) : 1 ≤ smallWt p v :=
  one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
theorem smallWt_le (v : Slot s) : smallWt p v ≤ (p:ℝ)^(s-1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (Nat.le_pred_of_lt v.idx.isLt)
theorem one_le_carnot (v : Slot s) : 1 ≤ carnot p v :=
  (one_le_smallWt ..).trans (smallWt_le_carnot ..)
public noncomputable def degreeBox {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i) (d : ℝ) :
    {m : ι →₀ ℕ // weight w m ≤ d} ↪ (ι → Fin (⌊d⌋₊ + 1)) where
  toFun m i := ⟨m.val i, by
    apply Nat.lt_succ_of_le
    refine (le_degree _ _).trans ?_
    apply Nat.le_floor
    rw [← Witt.weight_one]
    exact (Witt.weight_mono (v := w) hw m.val).trans m.property⟩
  inj' _ _ h := Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
public instance : Fintype (Ambient p s q) :=
  Fintype.ofInjective _ (degreeBox (one_le_carnot p) _).injective
public instance : Fintype (Aperture p s q a) :=
  Fintype.ofInjective _ (degreeBox (one_le_smallWt p) _).injective
theorem Ambient.card_le :
    Fintype.card (Ambient p s q) ≤ (4 * s^2 * q * p^(s-1) + 1)^(s^3) := by
  refine le_trans (Fintype.card_le_of_injective _
    (degreeBox (one_le_carnot p) _).injective) ?_
  rw [Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_pow,
    ← Nat.cast_mul, Nat.floor_natCast]
  exact Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Slot.card_le s)
end OAI.NumberTheory.ABC.Decoder
end
end

-- === MOD 283: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.WeightComparison ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Finsupp OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder (Root degreeBox)
variable {d s : ℕ} {B : Shape d s} (p : ℕ)
theorem Slot.card_le (B : Shape d s) : Fintype.card (Slot B) ≤ d^3 := by
  calc
    _ ≤ Fintype.card (Root d × Fin s) := Fintype.card_le_of_injective
      (fun v => (v.root, v.idx)) (fun _ _ h => Slot.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    _ ≤ _ := by
      rw [Fintype.card_prod, Fintype.card_fin, pow_succ]
      exact Nat.mul_le_mul (Root.card_le d) B.le
theorem smallWt_nonneg (v : Slot B) : 0 ≤ smallWt p v := by unfold smallWt; positivity
theorem smallWt_le_carnot (v : Slot B) : smallWt p v ≤ carnot p v :=
  le_mul_of_one_le_left (smallWt_nonneg ..) (by exact_mod_cast show 1 ≤ _ from v.root.step_pos)
theorem carnot_le (v : Slot B) : carnot p v ≤ d * smallWt p v :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast v.root.step_le) (smallWt_nonneg ..)
theorem weight_smallWt_le (m : Slot B →₀ ℕ) :
    weight (smallWt p) m ≤ weight (carnot p) m :=
  weight_mono (smallWt_le_carnot p) m
theorem weight_carnot_le (m : Slot B →₀ ℕ) :
    weight (carnot p) m ≤ d * weight (smallWt p) m := by
  rw [← weight_smul]
  exact weight_mono (fun v => carnot_le p v) m
variable {p} {q : ℕ} {a : ℝ}
theorem Aperture.carnot_le (ha : a ≤ 1) (m : Aperture p B q a) :
    weight (carnot p) m.val ≤ (d:ℝ)^2 * q * (p:ℝ)^(s-1) := by
  refine (weight_carnot_le ..).trans ?_
  refine (mul_le_mul_of_nonneg_left m.property (Nat.cast_nonneg d)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  have hs : (d:ℝ) ≤ d^2 := by exact_mod_cast show d ≤ d^2 by nlinarith
  gcongr
  exact (mul_le_of_le_one_right (by positivity) ha).trans hs
public def Aperture.embed (ha : a ≤ 1) : Aperture p B q a ↪ Ambient p B q where
  toFun m := ⟨m.val, by
    refine (m.carnot_le ha).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) (by norm_num)⟩
  inj' _ _ h := Subtype.ext (congrArg (fun v : Ambient p B q => v.val) h)
@[simp]  theorem Aperture.val_embed (ha : a ≤ 1) (m : Aperture p B q a) :
    (Aperture.embed ha m).val = m.val := rfl
public instance : Nonempty (Ambient p B q) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
theorem Aperture.nonempty (ha : 0 ≤ a) : Nonempty (Aperture p B q a) :=
  ⟨⟨0, by rw [map_zero]; positivity⟩⟩
variable (p) [Fact p.Prime]
theorem one_le_smallWt (v : Slot B) : 1 ≤ smallWt p v :=
  one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
theorem smallWt_le (v : Slot B) : smallWt p v ≤ (p:ℝ)^(s-1) :=
  pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    (Nat.le_pred_of_lt v.idx.isLt)
theorem one_le_carnot (v : Slot B) : 1 ≤ carnot p v :=
  (one_le_smallWt ..).trans (smallWt_le_carnot ..)
public instance : Fintype (Ambient p B q) :=
  Fintype.ofInjective _ (degreeBox (one_le_carnot p) _).injective
public instance : Fintype (Aperture p B q a) :=
  Fintype.ofInjective _ (degreeBox (one_le_smallWt p) _).injective
theorem Ambient.card_le :
    Fintype.card (Ambient p B q) ≤ (4 * d^2 * q * p^(s-1) + 1)^(d^3) := by
  refine le_trans (Fintype.card_le_of_injective _
    (degreeBox (one_le_carnot p) _).injective) ?_
  rw [Fintype.card_fun, Fintype.card_fin,
    ← Nat.cast_ofNat, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_pow,
    ← Nat.cast_mul, Nat.floor_natCast]
  exact Nat.pow_le_pow_right (Nat.zero_lt_succ _) (Slot.card_le B)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

-- === MOD 284: OAI.NumberTheory.ABC.Decoder.PacketOption ===
section
section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem optionEquivRight_monomial (m : Option σ →₀ ℕ) (a : R) :
    optionEquivRight R σ (monomial m a) =
      monomial m.some (Polynomial.monomial (m none) a) := by
  rw [optionEquivRight_apply, aeval_monomial, Finsupp.prod_option_index]
  · rw [monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Option.elim_none, Option.elim_some, MvPolynomial.algebraMap_apply, Polynomial.algebraMap_eq,
      map_mul, map_pow, mul_assoc]
  · simp
  · intros; rw [pow_add]
theorem optionEquivRight_coeff_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (n : ℕ) :
    ((optionEquivRight R σ f).coeff m).coeff n = f.coeff (Finsupp.optionElim n m) := by
  classical
  rw [← optionEquivLeft_coeff_coeff]
  induction f using MvPolynomial.induction_on' with
  | monomial j a =>
    rw [optionEquivRight_monomial, optionEquivLeft_monomial]
    by_cases h : j.some = m <;> by_cases h' : j none = n <;>
      simp [coeff_monomial, Polynomial.coeff_monomial, h, h']
  | add f g hf hg =>
    simp only [map_add, MvPolynomial.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hf, hg]
theorem optionEquivRight_eval_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (x : R) :
    ((optionEquivRight R σ f).coeff m).eval x =
      (aeval (fun i => Option.elim i (C x) X) f).coeff m := by
  have e : (mapAlgHom (Polynomial.aeval x)).comp (optionEquivRight R σ).toAlgHom =
      aeval (fun i => Option.elim i (C x) X) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply]
  rw [← e, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  simp
theorem optionEquivRight_taylor_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (x : R) :
    Polynomial.taylor x ((optionEquivRight R σ f).coeff m) =
      (optionEquivRight R σ
        (aeval (fun i => Option.elim i (C x + X none) (fun j => X (some j))) f)).coeff m := by
  have e : (mapAlgHom (Polynomial.taylorAlgHom x)).comp (optionEquivRight R σ).toAlgHom =
      (optionEquivRight R σ).toAlgHom.comp
        (aeval (fun i => Option.elim i (C x + X none) (fun j => X (some j)))) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply, add_comm]
  apply_fun fun g => (g f).coeff m at e
  rw [AlgHom.comp_apply, mapAlgHom_apply, coeff_map] at e
  exact e
end OAI.NumberTheory.ABC.Decoder
end
end

-- === MOD 285: OAI.NumberTheory.ABC.Decoder.Parameter ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial OAI.NumberTheory.ABC.Witt
variable {σ R : Type*} [CommSemiring R]
theorem weight_option (w : σ → ℝ) (m : σ →₀ ℕ) (n : ℕ) :
    Finsupp.weight (fun i => Option.elim i 1 w) (Finsupp.optionElim n m) =
      n + Finsupp.weight w m := by
  rw [Finsupp.weight_apply, Finsupp.sum_option_index, Finsupp.weight_apply]
  · simp
  · simp
  · intros; exact add_smul _ _ _
variable {w : σ → ℝ} {f : MvPolynomial (Option σ) R}
theorem option_degree_le {d : ℝ} (hf : Deg (fun i => Option.elim i 1 w) d f)
    {m : σ →₀ ℕ} {k : ℕ} (h : d ≤ k + Finsupp.weight w m) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ k := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [optionEquivRight_coeff_coeff]
  apply hf.coeff_eq_zero
  rw [weight_option]
  refine h.trans_lt ?_
  gcongr
theorem option_degree_coarse {d : ℕ} (hw : ∀ i, 0 ≤ w i)
    (hf : Deg (fun i => Option.elim i 1 w) (d : ℝ) f) (m : σ →₀ ℕ) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ d :=
  option_degree_le hf (le_add_of_nonneg_right (Witt.weight_nonneg hw m))
theorem option_leading {d : ℝ} (hf : Deg (fun i => Option.elim i 1 w) d f)
    {m : σ →₀ ℕ} (hm : d ≤ Finsupp.weight w m) (x y : R) :
    (aeval (fun i => Option.elim i (C x) X) f).coeff m =
      (aeval (fun i => Option.elim i (C y) X) f).coeff m := by
  have h := option_degree_le hf (k := 0) (m := m) (by simpa)
  rw [← optionEquivRight_eval_coeff, ← optionEquivRight_eval_coeff,
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),
    Polynomial.eval_C, Polynomial.eval_C]
theorem option_tri [DecidableEq σ]
    {y : σ → MvPolynomial σ R} (z : σ → MvPolynomial (Option σ) R)
    (hz : ∀ i, Deg (fun j => Option.elim j 1 w) (w i) (z i))
    (h0 : ∀ i, aeval (fun j => Option.elim j (0 : MvPolynomial σ R) X) (z i) = X i)
    (h1 : ∀ i, aeval (fun j => Option.elim j 1 X) (z i) = y i)
    (n m : σ →₀ ℕ) (h : Finsupp.weight w n ≤ Finsupp.weight w m) :
    (aeval y (monomial n (1 : R))).coeff m = if n = m then 1 else 0 := by
  have hf : Deg w (Finsupp.weight w n) (monomial n (1 : R)) := Deg.monomial le_rfl
  have he := option_leading (hf.aeval hz) h 1 0
  simpa only [map_one, map_zero, ← AlgHom.comp_apply, comp_aeval, h1, h0,
    aeval_X_left_apply, coeff_monomial] using he
end OAI.NumberTheory.ABC.Decoder
end
end

-- === MOD 286: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.PolynomialTranslates ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
namespace NormalForm
open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Decoder hiding Slot smallWt carnot
variable {p d s : ℕ} [Fact p.Prime] (B : Shape d s)
variable {σ τ : Type} {w : σ → ℝ}
private theorem aeval_map_C (x : σ → MvPolynomial τ (ZMod p)) (y : W p s (ZMod p)) :
    W.map (aeval x) (W.map C y) = W.map C y := by
  refine W.ext fun j => by simp
private theorem aeval_const (x : σ → MvPolynomial τ (ZMod p)) (g : Reduct d s p) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (Unitriangular.map (W.map C) g) = Unitriangular.map (W.map C) g :=
  entry_ext fun _ => aeval_map_C ..
private theorem hasDegree_const (g : Reduct d s p) :
    HasDegree w 1 (Unitriangular.map (W.map C) g) := by
  intro r
  rw [entry_map, one_mul]
  exact WDeg.map_C.mono (Nat.cast_nonneg _)
private theorem hasDegree_scaled (g : Reduct d s p)
    {z : W p s (MvPolynomial σ (ZMod p))} (hz : WDeg w 1 z) :
    HasDegree w 1 (Unitriangular.scale z (Unitriangular.map (W.map C) g)) := by
  intro r
  change WDeg _ _ (z ^ r.step * W.map C (entry g r))
  refine ((hz.pow r.step).mul WDeg.map_C).mono ?_
  rw [one_mul, mul_one, add_zero]
private def translate (g : Reduct d s p) : G d (W p s (MvPolynomial (Slot B) (ZMod p))) :=
  N B (Unitriangular.map (W.map C) g * cell (B := B) p X)
private def point (g : Reduct d s p) : Slot B → MvPolynomial (Slot B) (ZMod p) :=
  coords B (translate B g)
private theorem hasDegree_translate (g : Reduct d s p) :
    HasDegree (carnot p) 1 (translate B g) :=
  ((hasDegree_const g).mul (hasDegree_cell (fun _ => Deg.X (by simp)))).normal
private theorem aeval_translate
    (g : Reduct d s p) (x : Slot B → MvPolynomial σ (ZMod p)) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (translate B g) =
      N B (Unitriangular.map (W.map C) g * cell p x) := by
  simp only [translate, map_N, map_mul, aeval_const, map_cell, aeval_X]
private theorem center [NeZero d] (g : Reduct d s p) :
    ∃ θ : W p s (MvPolynomial (Slot B) (ZMod p)),
      WDeg (carnot p) d θ ∧ ∀ y : W p s (ZMod p),
        W.map (aeval (point B (g * central d y))) θ = W.map C y + centerVar p B := by
  refine ⟨entry (translate B g⁻¹) (Root.top d), ?_, ?_⟩
  · simpa only [one_mul, Root.step_top] using hasDegree_translate B g⁻¹ (Root.top d)
  intro y
  rw [← entry_map, aeval_translate, point, translate, cell_coords_N, N_mul_N,
    map_inv, map_mul, map_central, mul_assoc, inv_mul_cancel_left,
    ((isL_cell _).central_mul _).N_eq_self, entry_central_mul, if_pos rfl]
  congr 1
  apply W.ext
  intro j
  have hj : j.val < B.jump (Root.top d) := by rw [B.jump_top]; exact j.isLt
  rw [slot_cell, dif_pos hj]
  rfl
private theorem tri (g : Reduct d s p) (n m : Slot B →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point B g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0 := by
  apply option_tri (coords B (N B (Unitriangular.scale (W.teich (X none)) (Unitriangular.map (W.map C) g) *
    cell p (fun v : Slot B => X (some v)))))
  · intro i
    rw [← one_mul (carnot p i)]
    apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · exact hasDegree_scaled g (WDeg.teich (Deg.X le_rfl))
    · exact hasDegree_cell fun _ => Deg.X (by simp)
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_zero, Unitriangular.scale_zero, one_mul,
      map_cell, Option.elim_some, N_cell, coords_cell]
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_one, Unitriangular.scale_one, aeval_const,
      map_cell, Option.elim_some, point, translate]
open Polynomial (eval₂RingHom evalRingHom)
private def run (g : G d (Polynomial (W p s (ZMod p)))) (z : W p s (MvPolynomial σ (ZMod p))) :=
  Unitriangular.map (eval₂RingHom (W.map C) z) g
private theorem run_const (g : G d (Polynomial (W p s (ZMod p)))) (t : W p s (ZMod p)) :
    run g (W.map C t : W p s (MvPolynomial σ (ZMod p))) =
      Unitriangular.map (W.map C) (Unitriangular.map (evalRingHom t) g) :=
  entry_ext fun _ => Polynomial.eval₂_hom ..
private theorem map_run {T : Type} [CommRing T] (f : W p s (MvPolynomial σ (ZMod p)) →+* T)
    (g : G d (Polynomial (W p s (ZMod p)))) (z : W p s (MvPolynomial σ (ZMod p))) :
    Unitriangular.map f (run g z) = Unitriangular.map (eval₂RingHom (f.comp (W.map C)) (f z)) g :=
  entry_ext fun _ => Polynomial.hom_eval₂ ..
private theorem aeval_run (x : σ → MvPolynomial τ (ZMod p))
    (g : G d (Polynomial (W p s (ZMod p)))) (z : W p s (MvPolynomial σ (ZMod p))) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (run g z) = run g (W.map (aeval x) z) := by
  have h : (W.map (aeval (R := ZMod p) x)).comp (W.map C) =
      W.map (p := p) (s := s) C :=
    RingHom.ext (aeval_map_C x)
  rw [map_run, h]
  rfl
private theorem small_run (hw : ∀ i, 0 ≤ w i)
    (g : G d (Polynomial (W p s (ZMod p)))) (x : W p s (MvPolynomial σ (ZMod p)))
    {u : W p s (MvPolynomial σ (ZMod p))} (hu : WLow w 1 u) :
    IsSmall w ((run g x)⁻¹ * run g (x + u)) := by
  have h : (Ideal.Quotient.mk (smallIdeal hw)) u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
  rw [small_iff hw, map_mul, map_inv, map_run, map_run, map_add, h, add_zero, inv_mul_cancel]
variable {B} {g : G d (Polynomial (W p s (ZMod p)))} {D : ℕ}
private theorem degree_run (hg : Horizontal B g D)
    {z : W p s (MvPolynomial σ (ZMod p))} (hz : WDeg w 1 z) : HasDegree w D (run g z) := by
  intro r
  rw [run, entry_map, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
  refine WDeg.sum fun i hi => (WDeg.map_C.mul (hz.pow i)).mono ?_
  rw [zero_add, mul_one]
  exact_mod_cast (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans
    ((hg.deg r).trans (Nat.le_mul_of_pos_right D r.step_pos))
variable [NeZero s]
private theorem hidden_run (hg : Horizontal B g D)
    {x z : W p s (MvPolynomial σ (ZMod p))} (hz : W.base z = W.base x) :
    IsH B ((run g x)⁻¹ * run g z) := by
  intro r
  have hs : W.Starts 1 (z - x) := by rw [W.starts_one_iff, map_sub, hz, sub_self]
  have hd := hg.dvd (W.map C) x (z - x) r
  rw [add_sub_cancel] at hd
  obtain ⟨y, hy⟩ := hd
  rw [run, run, hy]
  simpa only [mul_one] using (hs.pow (B.jump r)).mul_right y
private theorem exists_change (hg : Horizontal B g D) (x : W p s (ZMod p))
    (hw : ∀ i, 0 ≤ w i) {Δ : G d (W p s (MvPolynomial σ (ZMod p)))} (hΔ : IsSmall w Δ)
    {u z : W p s (MvPolynomial σ (ZMod p))} (hu : WLow w 1 u)
    (hz : W.base z = W.base (W.map C x + u)) :
    ∃ change : Slot B → MvPolynomial σ (ZMod p),
      (∀ v, Low w (smallWt p v) (change v)) ∧
      ∀ v, coords B (N B (run g z * Δ)) v =
        aeval change (point B (Unitriangular.map (evalRingHom x) g) v) := by
  let h := (run g (W.map C x + u))⁻¹ * run g z
  have hh : IsH B h := hidden_run hg hz
  let δ := ((run g (W.map C x))⁻¹ * run g (W.map C x + u)) * (h * Δ * h⁻¹)
  have hδ : IsSmall w δ := (small_run hw g _ hu).mul (hΔ.conj hw h)
  have he : run g z * Δ = run g (W.map C x) * δ * h := by
    simp [δ, h, mul_assoc]
  refine ⟨coords B (N B δ), hδ.normal.onSlot, ?_⟩
  intro v
  rw [he, N_mul_right _ hh, run_const, point, map_coords, aeval_translate,
    cell_coords_N, N_mul_N]
theorem nonempty_orbit (p : ℕ) [Fact p.Prime] [NeZero d] (B : Shape d s) :
    Nonempty (Orbit p B) := by
  refine ⟨⟨point B, tri B, center B, ?_⟩⟩
  intro g D hg t
  let z : W p s (MvPolynomial (Option (Slot B)) (ZMod p)) :=
    W.map C t + W.teich (X none - C (W.base t))
  refine ⟨coords B (N B (run g z * cell p (fun v : Slot B => X (some v)))), ?_, ?_, ?_⟩
  · apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · apply degree_run hg
      exact (WDeg.map_C.mono zero_le_one).add
        (WDeg.teich ((Deg.X le_rfl).sub (Deg.C zero_le_one)))
    · exact hasDegree_cell fun _ => Deg.X <| le_mul_of_one_le_left
        (zero_le_one.trans <| one_le_carnot ..) (by exact_mod_cast hg.pos)
  · intro v
    simp only [z, map_coords, map_N, map_mul, aeval_run, map_add, aeval_map_C, W.map_teich,
      map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some, aeval_C, algebraMap_eq,
      sub_self, map_zero, add_zero, run_const, point, translate]
  · intro x
    simp only [z, map_coords, map_N, map_mul, aeval_run, map_add, aeval_map_C, W.map_teich,
      map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some, aeval_C]
    refine exists_change hg x (u := W.teich (X none)) ?_ ?_ ?_ ?_
    · rintro (_ | j)
      · exact zero_le_one
      · exact smallWt_nonneg ..
    · exact isSmall_cell fun _ => Low.X le_rfl
    · exact WLow.teich (Low.X le_rfl)
    · simp
end NormalForm
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

-- === MOD 287: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.OrbitFrame ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open OAI.NumberTheory.ABC MvPolynomial
variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s]
public def Orbit.pointMat (o : Orbit p B) (q : ℕ) (g : Reduct d s p) :
    Matrix (Ambient p B q) (Ambient p B q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val
public def testProj (p : ℕ) (B : Shape d s) (q : ℕ) (a : ℝ) :
    Matrix (Aperture p B q a) (Ambient p B q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0
omit [NeZero d] [NeZero s] in
theorem testProj_apply {q : ℕ} {a : ℝ} (ha : a ≤ 1)
    (b : Aperture p B q a) (v : Ambient p B q) :
    testProj p B q a b v = if Aperture.embed ha b = v then 1 else 0 := by
  rw [testProj, Matrix.of_apply]
  exact if_congr (Subtype.coe_inj (a := Aperture.embed ha b)) rfl rfl
public structure FrameData (o : Orbit p B) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p B q a)
  frame : Reduct d s p → Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)
  left_inv (g : Reduct d s p) : testProj p B q a * frame g = 1
  liftAmbient (g : Reduct d s p)
      (P : Matrix (Ambient p B q) (Aperture p B q a) (ZMod p)) :
    ∃ Q, P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p B q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)
public def FrameData.packet {o : Orbit p B} {q : ℕ} {a : ℝ}
    (fr : FrameData o q a) : Decoder.Packet (Reduct d s p) p where
  V := Ambient p B q
  B := Aperture p B q a
  inhB := fr.nonempty
  π := testProj p B q a
  F := fr.frame
  left_inv := fr.left_inv
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

-- === MOD 288: OAI.NumberTheory.ABC.Decoder.Ratio ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp
variable {ι X : Type*} [Fintype ι] {w : ι → ℝ} {f : X → ι →₀ ℕ} {a : ℝ}
private theorem subdivide
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    {m n : ℕ} [NeZero m] [NeZero n]
    (h : ∀ x, (weight w (f x) + ∑ i, w i) * n ≤ a * m) :
    Nonempty ((X × (ι → Fin n)) ↪ ({t : ι →₀ ℕ // weight w t ≤ a} × (ι → Fin m))) := by
  let e : (ℕ × Fin n) ≃ (ℕ × Fin m) :=
    (Nat.divModEquiv n).symm.trans (Nat.divModEquiv m)
  let g (p : X × (ι → Fin n)) : ι →₀ ℕ :=
    equivFunOnFinite.symm fun i => (e (f p.1 i, p.2 i)).1
  have hval (p : X × (ι → Fin n)) (i) :
      g p i * m ≤ (f p.1 i + 1) * n := by
    exact (Nat.div_mul_le_self (f p.1 i * n + (p.2 i).val) m).trans (by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (p.2 i).isLt.le _)
  have hg (p : X × (ι → Fin n)) : weight w (g p) ≤ a := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (m:ℝ) by exact_mod_cast NeZero.pos m)
    refine le_trans ?_ (h p.1)
    rw [weight_apply, weight_apply, sum_fintype _ _ (by simp), sum_fintype _ _ (by simp),
      ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [nsmul_eq_mul, ← add_one_mul]
    rw [mul_right_comm, mul_right_comm _ (w i) (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hval p i) (hw i)
  refine ⟨⟨fun p => (⟨g p, hg p⟩, fun i => (e (f p.1 i, p.2 i)).2), ?_⟩⟩
  intro p q hpq
  have hp (i) : (f p.1 i, p.2 i) = (f q.1 i, q.2 i) :=
    e.injective (Prod.ext
      (congrArg (fun t => t.1.val i) hpq)
      (congrArg (fun t => t.2 i) hpq))
  exact Prod.ext (hf (Finsupp.ext fun i => congrArg Prod.fst (hp i)))
    (funext fun i => congrArg Prod.snd (hp i))
open Filter in
theorem count_ratio [Fintype X] [Fintype {t : ι →₀ ℕ // weight w t ≤ a}]
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    (ha : 0 ≤ a) {C : ℝ} (hC : 0 < C)
    (h : ∀ x, weight w (f x) + ∑ i, w i ≤ a * C) :
    (Fintype.card X : ℝ) ≤ C ^ Fintype.card ι * Fintype.card {t : ι →₀ ℕ // weight w t ≤ a} := by
  classical
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((((tendsto_nat_ceil_mul_div_atTop hC.le).comp tendsto_natCast_atTop_atTop).pow _).mul_const _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let m := ⌈C * (n:ℝ)⌉₊
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨(Nat.ceil_pos.mpr (by positivity)).ne'⟩
  obtain ⟨e⟩ := subdivide hw hf (a := a) (m := m) (n := n) fun x =>
    (mul_le_mul_of_nonneg_right (h x) (Nat.cast_nonneg n)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) ha)
  simp only [Function.comp_apply]
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ((m:ℝ)^_)]
  norm_cast
  simpa using Fintype.card_le_of_embedding e
end OAI.NumberTheory.ABC.Decoder
end
end

-- === MOD 289: OAI.NumberTheory.ABC.Decoder.Count ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open Finsupp
variable {s q : ℕ} (p : ℕ) [Fact p.Prime] {a : ℝ}
theorem Ambient.pop :
    Fintype.card (Ambient p s q) ≤ (4 * s^2 * q * p^s + 1)^(s^3) := by
  apply (Ambient.card_le _).trans
  have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  gcongr
  omega
theorem ratio
    {I : Type*} [Fintype I]
    (ha : 0 < a) {C : ℝ} (hC : 1 ≤ C)
    {f : I → (Slot s →₀ ℕ)} (hf : Function.Injective f)
    {d : ℝ} (hd : ∀ i, weight (smallWt p) (f i) ≤ d * (p:ℝ)^(s-1))
    (hcost : d + (s:ℝ)^3 ≤ a * q * C) :
    (Fintype.card I : ℝ) ≤ C^(s^3 : ℕ) * Fintype.card (Aperture p s q a) := by
  apply le_trans (b := C^Fintype.card (Slot s) * Fintype.card (Aperture p s q a)) _ (by
    gcongr
    exact Slot.card_le s)
  refine count_ratio (smallWt_nonneg p) hf (by positivity) (zero_lt_one.trans_le hC) ?_
  intro i
  calc
    _ ≤ d * (p:ℝ)^(s-1) + Fintype.card (Slot s) * (p:ℝ)^(s-1) :=
      add_le_add (hd i) (by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun (v : Slot s) _ => smallWt_le p v)
    _ ≤ (a * q * C) * (p:ℝ)^(s-1) := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ((add_le_add le_rfl ?_).trans hcost) (by positivity)
      exact_mod_cast Slot.card_le s
    _ = _ := mul_right_comm _ _ _
variable [NeZero s]
theorem Ambient.dim (ha : 0 < a) (ha' : a ≤ 1) (hq : s^3 ≤ q) :
    (Fintype.card (Ambient p s q) : ℝ) ≤
      (8 * (s:ℝ)^2 / a)^(s^3 : ℕ) * Fintype.card (Aperture p s q a) := by
  have h1 : 1 ≤ (s:ℝ)^2 := one_le_pow₀ (by exact_mod_cast NeZero.pos s)
  refine ratio p ha ((le_div_iff₀ ha).2 (by linarith))
    (f := Subtype.val) Subtype.val_injective (d := 4 * (s:ℝ)^2 * q)
    (fun m => (weight_smallWt_le ..).trans m.property) ?_
  calc
    _ ≤ 4 * (s:ℝ)^2 * q + 4 * s^2 * q :=
      add_le_add le_rfl ((show (s:ℝ)^3 ≤ q by exact_mod_cast hq).trans
        (le_mul_of_one_le_left (by positivity) (by linarith)))
    _ = _ := by field_simp; ring
theorem pow_small {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : n * x ≤ 1) :
    (1+x)^n ≤ 1 + 2 * (n * x) := by
  have h0 : 0 ≤ n * x := by positivity
  calc
    _ ≤ Real.exp x ^ n := pow_le_pow_left₀ (by positivity) (by
      rw [add_comm]
      exact Real.add_one_le_exp x) n
    _ = Real.exp (n * x) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := (Real.exp_le_two_add_div_two_sub h0 (by linarith)).trans (by
      rw [div_le_iff₀ (by linarith)]
      nlinarith)
theorem Aperture.grow {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hσ' : σ ≤ a / (2 * (s:ℝ)^3)) (hq : (s:ℝ)^3 ≤ σ * q) :
    (Fintype.card (Aperture p s q (a + σ)) : ℝ) ≤
      (1 + 4 * (s:ℝ)^3 * σ / a) * Fintype.card (Aperture p s q a) := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  rw [le_div_iff₀ (by positivity)] at hσ'
  have h1 : 1 ≤ 1 + 2 * σ / a := le_add_of_nonneg_right (by positivity)
  have hcost : (a + σ) * q + (s:ℝ)^3 ≤ a * q * (1 + 2 * σ / a) := by
    exact (add_le_add le_rfl hq).trans_eq (by field_simp; ring)
  refine (ratio p ha h1 (f := Subtype.val) Subtype.val_injective
    (fun (m : Aperture p s q (a + σ)) => m.property) hcost).trans ?_
  refine mul_le_mul_of_nonneg_right ((pow_small (by positivity) ?_).trans_eq ?_) (by positivity)
  · push_cast
    rwa [← mul_div_assoc, div_le_one ha, ← mul_assoc,
      mul_comm _ σ, mul_comm _ 2]
  · push_cast
    ring
end OAI.NumberTheory.ABC.Decoder
end
end
end

-- === MOD 290: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Dimensions ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
open Finsupp
variable {d s q : ℕ} {B : Shape d s} (p : ℕ) [Fact p.Prime] {a : ℝ}
theorem Ambient.pop :
    Fintype.card (Ambient p B q) ≤ (4 * d^2 * q * p^d + 1)^(d^3) := by
  apply (Ambient.card_le _).trans
  have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  gcongr
  exact (Nat.sub_le ..).trans B.le
private theorem ratio
    {I : Type*} [Fintype I]
    (ha : 0 < a) {C : ℝ} (hC : 1 ≤ C)
    {f : I → (Slot B →₀ ℕ)} (hf : Function.Injective f)
    {r : ℝ} (hd : ∀ i, weight (smallWt p) (f i) ≤ r * (p:ℝ)^(s-1))
    (hcost : r + (d:ℝ)^3 ≤ a * q * C) :
    (Fintype.card I : ℝ) ≤ C^(d^3 : ℕ) * Fintype.card (Aperture p B q a) := by
  apply le_trans (b := C^Fintype.card (Slot B) * Fintype.card (Aperture p B q a)) _ (by
    gcongr
    exact Slot.card_le B)
  refine OAI.NumberTheory.ABC.Decoder.count_ratio (smallWt_nonneg p) hf (by positivity) (zero_lt_one.trans_le hC) ?_
  intro i
  calc
    _ ≤ r * (p:ℝ)^(s-1) + Fintype.card (Slot B) * (p:ℝ)^(s-1) :=
      add_le_add (hd i) (by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun (v : Slot B) _ => smallWt_le p v)
    _ ≤ (a * q * C) * (p:ℝ)^(s-1) := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ((add_le_add le_rfl ?_).trans hcost) (by positivity)
      exact_mod_cast Slot.card_le B
    _ = _ := mul_right_comm _ _ _
variable [NeZero d]
theorem Ambient.dim (ha : 0 < a) (ha' : a ≤ 1) (hq : d^3 ≤ q) :
    (Fintype.card (Ambient p B q) : ℝ) ≤
      (8 * (d:ℝ)^2 / a)^(d^3 : ℕ) * Fintype.card (Aperture p B q a) := by
  have h1 : 1 ≤ (d:ℝ)^2 := one_le_pow₀ (by exact_mod_cast NeZero.pos d)
  refine ratio p ha ((le_div_iff₀ ha).2 (by linarith))
    (f := Subtype.val) Subtype.val_injective (r := 4 * (d:ℝ)^2 * q)
    (fun m => (weight_smallWt_le ..).trans m.property) ?_
  calc
    _ ≤ 4 * (d:ℝ)^2 * q + 4 * d^2 * q :=
      add_le_add le_rfl ((show (d:ℝ)^3 ≤ q by exact_mod_cast hq).trans
        (le_mul_of_one_le_left (by positivity) (by linarith)))
    _ = _ := by field_simp; ring
theorem Aperture.grow {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hσ' : σ ≤ a / (2 * (d:ℝ)^3)) (hq : (d:ℝ)^3 ≤ σ * q) :
    (Fintype.card (Aperture p B q (a + σ)) : ℝ) ≤
      (1 + 4 * (d:ℝ)^3 * σ / a) * Fintype.card (Aperture p B q a) := by
  have hs : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [le_div_iff₀ (by positivity)] at hσ'
  have h1 : 1 ≤ 1 + 2 * σ / a := le_add_of_nonneg_right (by positivity)
  have hcost : (a + σ) * q + (d:ℝ)^3 ≤ a * q * (1 + 2 * σ / a) := by
    exact (add_le_add le_rfl hq).trans_eq (by field_simp; ring)
  refine (ratio p ha h1 (f := Subtype.val) Subtype.val_injective
    (fun (m : Aperture p B q (a + σ)) => m.property) hcost).trans ?_
  refine mul_le_mul_of_nonneg_right
    ((OAI.NumberTheory.ABC.Decoder.pow_small (by positivity) ?_).trans_eq ?_) (by positivity)
  · push_cast
    rwa [← mul_div_assoc, div_le_one ha, ← mul_assoc,
      mul_comm _ σ, mul_comm _ 2]
  · push_cast
    ring
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end
end

-- === MOD 291: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Frames ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
open MvPolynomial
variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s] (o : Orbit p B)
  (q : ℕ) (a : ℝ) (g : Reduct d s p)
public def gen (m : Slot B →₀ ℕ) (v : Ambient p B q) : ZMod p :=
  (aeval (o.point g) (monomial v.val (1 : ZMod p))).coeff m
public def packetSpan : Submodule (ZMod p) (Ambient p B q → ZMod p) :=
  Submodule.span _ (Set.range fun b : Aperture p B q a => o.gen q g b.val)
theorem finrank_packetSpan_le :
    Module.finrank (ZMod p) (o.packetSpan q a g) ≤ Fintype.card (Aperture p B q a) :=
  finrank_range_le_card (R := ZMod p) _
theorem gen_mem (m : Slot B →₀ ℕ)
    (hm : Finsupp.weight (smallWt p) m ≤ a * q * (p : ℝ)^(s-1)) :
    o.gen q g m ∈ o.packetSpan q a g :=
  Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
theorem packetSpan_mono {a a' : ℝ} (ha : a ≤ a') :
    o.packetSpan q a g ≤ o.packetSpan q a' g := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact o.gen_mem _ _ _ _ (b.property.trans (by gcongr))
theorem frame_col_mem (fr : FrameData o q a) (b : Aperture p B q a) :
    (fr.frame g).col b ∈ o.packetSpan q a g := by
  obtain ⟨Q, hQ, hz⟩ := fr.liftAmbient g (fr.frame g)
  have : (fr.frame g).col b = ∑ v, Q v b • o.gen q g v.val := by
    funext u
    rw [hQ, Matrix.col_apply]; erw [Matrix.mul_apply]; rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun v _ => mul_comm ((o.pointMat q g) u v) _
  rw [this]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases h : Finsupp.weight (smallWt p) v.val ≤ a * q * (p : ℝ)^(s-1)
  · exact Submodule.smul_mem _ _ (o.gen_mem q a g v.val h)
  · rw [hz rfl v (lt_of_not_ge h) b, zero_smul]
    exact Submodule.zero_mem _
private theorem triangular :
    Matrix.BlockUnitriangular (o.pointMat q g)
      (fun v => OrderDual.toDual (Finsupp.weight (carnot p) v.val)) := by
  intro u v h
  have huv : Finsupp.weight (carnot p) u.val ≤ Finsupp.weight (carnot p) v.val :=
    le_of_not_gt h
  rw [pointMat, Matrix.of_apply, o.tri g _ _ huv, Matrix.one_apply]
  exact if_congr Subtype.coe_inj rfl rfl
open Matrix
private theorem compressed_mul_inv (ha : a ≤ 1) :
    let C := testProj p B q a * o.pointMat q g * (testProj p B q a)ᵀ
    C * C⁻¹ = 1 := by
  intro C
  have e : C = (o.pointMat q g).submatrix (Aperture.embed ha) (Aperture.embed ha) := by
    ext
    simp [C, mul_apply, testProj_apply ha]
  rw [e]
  exact ((triangular o q g).submatrix (Aperture.embed ha).injective).mul_inv
theorem exists_frameData (ha₀ : 0 ≤ a) (ha : a ≤ 1) : Nonempty (FrameData o q a) := by
  let M := o.pointMat q
  let S := testProj p B q a
  let C (g : Reduct d s p) := S * M g * Sᵀ
  let L (g : Reduct d s p) := Sᵀ * (C g)⁻¹
  refine ⟨{
    nonempty := Aperture.nonempty ha₀
    frame g := M g * L g
    left_inv := ?_
    liftAmbient := ?_
  }⟩
  · intro g
    rw [← Matrix.mul_assoc]
    unfold L
    rw [← Matrix.mul_assoc]
    exact compressed_mul_inv o q a g ha
  · intro g P
    by_cases h : P = M g * L g
    · refine ⟨L g, h, ?_⟩
      intro _ v hv b
      have z (i : Aperture p B q a) : Sᵀ v i = 0 := by
        have : i.val ≠ v.val := by
          intro e
          rw [← e] at hv
          exact hv.not_ge i.property
        simp only [S, transpose_apply, testProj, of_apply, if_neg this]
      simp only [L, mul_apply, z, zero_mul, Finset.sum_const_zero]
    · refine ⟨(o.pointMat q g)⁻¹ * P, ?_, fun he => (h he).elim⟩
      erw [← Matrix.mul_assoc]; rw [(triangular o q g).mul_inv, Matrix.one_mul]
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
end
end

-- === MOD 292: OAI.NumberTheory.ABC.Decoder.PacketCartier ===
section
namespace OAI.NumberTheory.ABC.Decoder.Cartier
noncomputable section
open Polynomial
section
variable {R : Type*} [CommSemiring R] {P : ℕ}
public def top (P : ℕ) (f : R[X]) : R[X] := (contract P (X * f)).divX
theorem coeff_top (hP : 0 < P) (f : R[X]) (h : ℕ) :
    (top P f).coeff h = f.coeff (h * P + (P - 1)) := by
  rw [top, coeff_divX, coeff_contract hP.ne', Nat.add_mul, Nat.one_mul,
      show h * P + P = h * P + (P - 1) + 1 by omega, coeff_X_mul]
theorem top_add (hP : 0 < P) (f g : R[X]) : top P (f + g) = top P f + top P g := by
  ext
  simp only [coeff_top hP, coeff_add]
theorem top_mul_C (hP : 0 < P) (f : R[X]) (a : R) : top P (f * C a) = top P f * C a := by
  ext
  simp only [coeff_top hP, coeff_mul_C]
theorem top_mul_X_pow (hP : 0 < P) (f : R[X]) :
    top P (f * X ^ P) = top P f * X := by
  ext n
  cases n with
  | zero =>
    rw [coeff_top hP, coeff_mul_X_pow', Nat.zero_mul, Nat.zero_add,
      if_neg (by omega : ¬ P ≤ P - 1)]
    simp
  | succ n =>
    rw [coeff_top hP, coeff_mul_X, coeff_top hP, Nat.succ_mul, Nat.add_right_comm,
      coeff_mul_X_pow]
theorem top_eq_C (hP : 0 < P) {f : R[X]} (hf : f.natDegree < P) :
    top P f = C (f.coeff (P - 1)) := by
  ext n
  rw [coeff_top hP]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_mul, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
private theorem top_taylor_small (hP : 0 < P) {f : R[X]} (hf : f.natDegree < P) (x y : R) :
    top P (taylor x f) = taylor y (top P f) := by
  rw [top_eq_C hP (show (taylor x f).natDegree < P by simpa),
    top_eq_C hP hf, taylor_C]
  rcases (show f.natDegree ≤ P - 1 by omega).eq_or_lt with he | he
  · rw [← he, coeff_taylor_natDegree, coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt he, coeff_eq_zero_of_natDegree_lt (by simpa)]
theorem top_taylor (hP : 0 < P) {x y : R}
    (hxy : (X + C x)^P = X^P + C y) (f : R[X]) :
    top P (taylor x f) = taylor y (top P f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, top_add hP, hf, hg, top_add hP, map_add]
  | monomial n a =>
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases lt_or_ge n P with hn|hn
      · exact top_taylor_small hP ((natDegree_monomial_le a).trans_lt hn) x y
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [← C_mul_X_pow_eq_monomial, pow_add, ← mul_assoc,
        C_mul_X_pow_eq_monomial, taylor_mul, taylor_pow, taylor_X, hxy,
        mul_add, top_add hP, top_mul_X_pow hP, top_mul_C hP,
        ih m (by omega), top_mul_X_pow hP, taylor_mul, taylor_X, mul_add]
end
section
variable {R : Type*} [CommRing R] {P : ℕ}
public def lower (P : ℕ) (t : R) (f : R[X]) : R[X] := top P ((X - C t)^(P - 1) * f)
theorem natDegree_lower_le (hP : 0 < P) (t : R) {f : R[X]} {d : ℕ}
    (hd : f.natDegree ≤ d * P) : (lower P t f).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [lower, coeff_top hP]
  apply coeff_eq_zero_of_natDegree_lt
  have h : ((X - C t)^(P-1)).natDegree ≤ P-1 :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (P-1) (natDegree_X_sub_C_le t))
  have := Nat.mul_lt_mul_of_pos_right hn hP
  exact lt_of_le_of_lt natDegree_mul_le (by omega)
variable (p : ℕ) [Fact p.Prime] [CharP R p]
theorem top_taylor_int (s : ℕ) (x : ℤ) (f : R[X]) :
    top (p^s) (taylor (x : R) f) = taylor (x : R) (top (p^s) f) := by
  apply top_taylor (pow_pos (Fact.out : p.Prime).pos _)
  rw [add_pow_char_pow, ← map_pow]
  have : (x : R)^(p^s) = (x : R) := by
    simpa only [iterateFrobenius_def] using map_intCast (iterateFrobenius R p s) x
  rw [this]
theorem eval_lower (s : ℕ) (t : ℤ) (f : R[X]) :
    (lower (p^s) (t : R) f).eval (t : R) = f.eval (t : R) := by
  rw [← taylor_coeff_zero, lower, ← top_taylor_int,
    coeff_top (pow_pos (Fact.out : p.Prime).pos _), taylor_mul, taylor_pow,
    map_sub, taylor_X, taylor_C, add_sub_cancel_right, Nat.zero_mul,
    mul_comm, coeff_mul_X_pow, taylor_coeff_zero]
theorem taylor_coeff_lower_mem {V : Type*} (s : ℕ) (t : R) (x : ℤ) (h : ℕ)
    (B : Submodule R (V → R)) (f : V → R[X])
    (hf : ∀ d < (h+1) * p^s, (fun v => (taylor (x : R) (f v)).coeff d) ∈ B) :
    (fun v => (taylor (x : R) (lower (p^s) t (f v))).coeff h) ∈ B := by
  have hP := pow_pos (Fact.out : p.Prime).pos s
  suffices (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (h * p^s + (p^s - 1)),
      (taylor (x : R) ((X - C t) ^ (p^s - 1))).coeff ij.1 •
        (fun v => (taylor (x : R) (f v)).coeff ij.2)) ∈ B by
    refine Set.mem_of_eq_of_mem ?_ this
    funext v
    simp only [lower, ← top_taylor_int, coeff_top hP, taylor_mul, coeff_mul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine B.sum_mem fun ij hij => B.smul_mem _ (hf _ ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [Nat.succ_mul]
  omega
end
end
end OAI.NumberTheory.ABC.Decoder.Cartier
end

-- === MOD 293: OAI.NumberTheory.ABC.Decoder.Orbit ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial OAI.NumberTheory.ABC.Witt
public def centerVar (p s : ℕ) [NeZero s] :
    W p s (MvPolynomial (Slot s) (ZMod p)) :=
  W.mk fun j => X (Slot.central j)
public structure Orbit (p s : ℕ) [Fact p.Prime] [NeZero s] where
  point : G s ℤ → Slot s → MvPolynomial (Slot s) (ZMod p)
  deg g v : Deg (carnot p) (carnot p v) (point g v)
  tri g (n m : Slot s →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      coeff m (aeval (point g) (monomial n (1 : ZMod p))) = if n = m then 1 else 0
  center (g : G s ℤ) : ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
    WDeg (carnot p) s θ ∧ ∀ y : ℤ,
      W.map (aeval (point (g * central s y))) θ = y + centerVar p s
  line (g : G s ℤ) (i : Fin s) (t : ℤ) :
    ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
        point (g * simple i t) v) ∧
      ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (g * simple i x) v)
public def OrbitStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s], Nonempty (Orbit p s)
end OAI.NumberTheory.ABC.Decoder
end
end
end

-- === MOD 294: OAI.NumberTheory.ABC.Decoder.PacketFrame ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
open MvPolynomial
variable {p s : ℕ} [Fact p.Prime] [NeZero s]
public def Orbit.pointMat (o : Orbit p s) (q : ℕ) (g : G s ℤ) :
    Matrix (Ambient p s q) (Ambient p s q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val
public def testProj (p s q : ℕ) (a : ℝ) :
    Matrix (Aperture p s q a) (Ambient p s q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0
omit [NeZero s] in
theorem testProj_apply {q : ℕ} {a : ℝ} (ha : a ≤ 1)
    (b : Aperture p s q a) (v : Ambient p s q) :
    testProj p s q a b v = if Aperture.embed ha b = v then 1 else 0 := by
  rw [testProj, Matrix.of_apply]
  exact if_congr (Subtype.coe_inj (a := Aperture.embed ha b)) rfl rfl
public structure FrameData (o : Orbit p s) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p s q a)
  frame : G s ℤ → Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)
  left_inv (g : G s ℤ) : testProj p s q a * frame g = 1
  liftAmbient (g : G s ℤ)
      (P : Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)) :
    ∃ Q, P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p s q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)
public def FrameData.packet {o : Orbit p s} {q : ℕ} {a : ℝ}
    (d : FrameData o q a) : Packet (G s ℤ) p where
  V := Ambient p s q
  B := Aperture p s q a
  inhB := d.nonempty
  π := testProj p s q a
  F := d.frame
  left_inv := d.left_inv
public def FrameStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s] (o : Orbit p s)
    (q : ℕ) (a : ℝ), 2 ≤ s → s^3 ≤ q → 0 < a → a ≤ 1/4 →
    ∃ d : FrameData o q a, d.packet.Strong a q
end OAI.NumberTheory.ABC.Decoder
end
end
end

-- === MOD 295: OAI.NumberTheory.ABC.Decoder.PacketConstruct ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Orbit
open Matrix (BlockUnitriangular)
open MvPolynomial
variable {p s : ℕ} [Fact p.Prime] [NeZero s] (o : Orbit p s)
  (q : ℕ) (a : ℝ) (g : G s ℤ)
public def gen (m : Slot s →₀ ℕ) (v : Ambient p s q) : ZMod p :=
  (aeval (o.point g) (monomial v.val (1 : ZMod p))).coeff m
public def packetSpan : Submodule (ZMod p) (Ambient p s q → ZMod p) :=
  Submodule.span _ (Set.range fun b : Aperture p s q a => o.gen q g b.val)
theorem finrank_packetSpan_le :
    Module.finrank (ZMod p) (o.packetSpan q a g) ≤ Fintype.card (Aperture p s q a) :=
  finrank_range_le_card (R := ZMod p) _
theorem gen_mem (m : Slot s →₀ ℕ)
    (hm : Finsupp.weight (smallWt p) m ≤ a * q * (p : ℝ)^(s-1)) :
    o.gen q g m ∈ o.packetSpan q a g :=
  Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
theorem packetSpan_mono {a a' : ℝ} (ha : a ≤ a') :
    o.packetSpan q a g ≤ o.packetSpan q a' g := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact o.gen_mem _ _ _ _ (b.property.trans (by gcongr))
theorem frame_col_mem (d : FrameData o q a) (b : Aperture p s q a) :
    (d.frame g).col b ∈ o.packetSpan q a g := by
  obtain ⟨Q, hQ, hz⟩ := d.liftAmbient g (d.frame g)
  have : (d.frame g).col b = ∑ v, Q v b • o.gen q g v.val := by
    funext u
    rw [hQ, Matrix.col_apply]; erw [Matrix.mul_apply]; rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun v _ => mul_comm ((o.pointMat q g) u v) _
  rw [this]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases h : Finsupp.weight (smallWt p) v.val ≤ a * q * (p : ℝ)^(s-1)
  · exact Submodule.smul_mem _ _ (o.gen_mem q a g v.val h)
  · rw [hz rfl v (lt_of_not_ge h) b, zero_smul]
    exact Submodule.zero_mem _
private theorem triangular :
    BlockUnitriangular (o.pointMat q g)
      (fun v => OrderDual.toDual (Finsupp.weight (carnot p) v.val)) := by
  intro u v h
  have huv : Finsupp.weight (carnot p) u.val ≤ Finsupp.weight (carnot p) v.val :=
    le_of_not_gt h
  rw [pointMat, Matrix.of_apply, o.tri g _ _ huv, Matrix.one_apply]
  exact if_congr Subtype.coe_inj rfl rfl
open Matrix
private theorem compressed_mul_inv (ha : a ≤ 1) :
    let C := testProj p s q a * o.pointMat q g * (testProj p s q a)ᵀ
    C * C⁻¹ = 1 := by
  intro C
  have e : C = (o.pointMat q g).submatrix (Aperture.embed ha) (Aperture.embed ha) := by
    ext
    simp [C, mul_apply, testProj_apply ha]
  rw [e]
  exact ((triangular o q g).submatrix (Aperture.embed ha).injective).mul_inv
theorem exists_frameData (ha₀ : 0 ≤ a) (ha : a ≤ 1) : Nonempty (FrameData o q a) := by
  let M := o.pointMat q
  let S := testProj p s q a
  let C (g : G s ℤ) := S * M g * Sᵀ
  let L (g : G s ℤ) := Sᵀ * (C g)⁻¹
  refine ⟨{
    nonempty := Aperture.nonempty ha₀
    frame g := M g * L g
    left_inv := ?_
    liftAmbient := ?_
  }⟩
  · intro g
    rw [← Matrix.mul_assoc]
    unfold L
    rw [← Matrix.mul_assoc]
    exact compressed_mul_inv o q a g ha
  · intro g P
    by_cases h : P = M g * L g
    · refine ⟨L g, h, ?_⟩
      intro _ v hv b
      have z (i : Aperture p s q a) : Sᵀ v i = 0 := by
        have : i.val ≠ v.val := by
          intro e
          rw [← e] at hv
          exact hv.not_ge i.property
        simp only [S, transpose_apply, testProj, of_apply, if_neg this]
      simp only [L, mul_apply, z, zero_mul, Finset.sum_const_zero]
    · refine ⟨(o.pointMat q g)⁻¹ * P, ?_, fun he => (h he).elim⟩
      erw [← Matrix.mul_assoc]; rw [(triangular o q g).mul_inv, Matrix.one_mul]
end OAI.NumberTheory.ABC.Decoder.Orbit
end
end
end

-- === MOD 296: OAI.NumberTheory.ABC.Decoder.PacketLine ===
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Orbit
open MvPolynomial OAI.NumberTheory.ABC.Witt
theorem combine_mem {ι σ R : Type*} [Fintype ι] [CommSemiring R]
    (f : ι → MvPolynomial σ R) (ψ : MvPolynomial σ R →ₗ[R] R)
    (B : Submodule R (ι → R))
    (h : ∀ n, ψ (monomial n 1) ≠ 0 → (fun i => (f i).coeff n) ∈ B) :
    (fun i => ψ (f i)) ∈ B := by
  classical
  let S := Finset.univ.biUnion fun i => (f i).support
  have hf i : f i = ∑ n ∈ S, (f i).coeff n • monomial n (1 : R) := by
    simp only [← map_smul, smul_eq_mul, mul_one]
    refine (as_sum (f i)).trans (Finset.sum_subset ?_ ?_)
    · intro n hn
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hn⟩
    · intro n _ hn
      rw [notMem_support_iff.mp hn, map_zero]
  have he : (fun i => ψ (f i)) =
      ∑ n ∈ S, ψ (monomial n 1) • (fun i => (f i).coeff n) := by
    funext i
    calc
      _ = ψ (∑ n ∈ S, (f i).coeff n • monomial n 1) := congrArg ψ (hf i)
      _ = _ := by simp [Finset.sum_apply, mul_comm]
  rw [he]
  refine B.sum_mem fun n _ => ?_
  by_cases hz : ψ (monomial n 1) = 0
  · rw [hz, zero_smul]; exact B.zero_mem
  · exact B.smul_mem _ (h _ hz)
variable {p s : ℕ} [Fact p.Prime] [NeZero s] (o : Orbit p s)
theorem change_mem (q : ℕ) (a : ℝ) (g : G s ℤ)
    (change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p))
    (hc : ∀ v, Low (fun i => Option.elim i 1 (smallWt p)) (smallWt p v) (change v))
    (m : Option (Slot s) →₀ ℕ)
    (hm : Finsupp.weight (fun i => Option.elim i 1 (smallWt p)) m ≤
      a * q * (p : ℝ)^(s-1)) :
    (fun v : Ambient p s q =>
      (aeval change (aeval (o.point g) (monomial v.val (1 : ZMod p)))).coeff m)
      ∈ o.packetSpan q a g := by
  refine combine_mem (fun v : Ambient p s q =>
    aeval (o.point g) (monomial v.val (1 : ZMod p)))
    ((lcoeff (ZMod p) m).comp (aeval change).toLinearMap) (o.packetSpan q a g) ?_
  intro n hn
  have low : Low (smallWt p) (Finsupp.weight (smallWt p) n)
      (monomial n (1 : ZMod p)) := Low.monomial le_rfl
  exact o.gen_mem q a g n (((low.aeval hc) m (mem_support_iff.mpr hn)).trans hm)
variable (q : ℕ) (a σ : ℝ) (g : G s ℤ) (i : Fin s) (t : ℤ)
public def Interpolates (z : Ambient p s q → ZMod p) : Prop :=
  ∃ w : Ambient p s q → Polynomial (ZMod p),
    (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
    (∀ v, (w v).eval (t : ZMod p) = z v) ∧
    ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
      (fun v => (Polynomial.taylor (x : ZMod p) (w v)).coeff h)
      ∈ o.packetSpan q (a + σ) (g * simple i x)
theorem gen_interpolates (m : Aperture p s q a) :
    o.Interpolates q a σ g i t (o.gen q (g * simple i t) m.val) := by
  obtain ⟨path, hd, ht, hx⟩ := o.line g i t
  let M (v : Ambient p s q) := monomial v.val (1 : ZMod p)
  let f (v : Ambient p s q) : Polynomial (ZMod p) :=
    (optionEquivRight _ _ (aeval path (M v))).coeff m.val
  have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨fun v => Cartier.lower (p^(s-1)) (t : ZMod p) (f v), ?_, ?_, ?_⟩
  · intro v
    apply Cartier.natDegree_lower_le hP
    have hMv : Deg (carnot p) ((4*s^2*q*p^(s-1) : ℕ) : ℝ) (M v) := by
      push_cast
      exact Deg.monomial v.property
    exact option_degree_coarse (fun i => zero_le_one.trans (one_le_carnot _ i)) (hMv.aeval hd) _
  · intro v
    rw [Cartier.eval_lower]
    unfold f
    rw [optionEquivRight_eval_coeff, ← AlgHom.comp_apply, comp_aeval,
      show (fun v => aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v)) = _
        from funext ht]
    rfl
  · intro x h hh
    apply Cartier.taylor_coeff_lower_mem
    intro d hd
    obtain ⟨change, hc, he⟩ := hx x
    simp only [f, optionEquivRight_taylor_coeff, optionEquivRight_coeff_coeff]
    have he' (u : MvPolynomial (Slot s) (ZMod p)) :
        aeval (fun j => Option.elim j (C (x : ZMod p) + X none) (fun v => X (some v)))
            (aeval path u) =
          aeval change (aeval (o.point (g * simple i x)) u) := by
      simp only [← AlgHom.comp_apply, comp_aeval, he]
    simp only [he']
    refine o.change_mem q _ _ change hc _ ?_
    rw [weight_option, add_mul, add_mul, add_comm (_ * _ * _)]
    apply add_le_add _ m.property
    calc
      (d : ℝ) ≤ ((h : ℝ) + 1) * (p : ℝ)^(s-1) := by exact_mod_cast hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
theorem packetSpan_interpolate (z : Ambient p s q → ZMod p)
    (hz : z ∈ o.packetSpan q a (g * simple i t)) :
    ∃ w : Ambient p s q → Polynomial (ZMod p),
      (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
      (∀ v, (w v).eval (t : ZMod p) = z v) ∧
      ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
        (fun v => (Polynomial.taylor (x : ZMod p) (w v)).coeff h)
        ∈ o.packetSpan q (a + σ) (g * simple i x) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact o.gen_interpolates q a σ g i t m
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, fun x h _ => ?_⟩
    simp only [map_zero, Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  | add y y' _ _ ih ih' =>
    obtain ⟨w, hd, he, hw⟩ := ih
    obtain ⟨w', hd', he', hw'⟩ := ih'
    refine ⟨fun v => w v + w' v, fun v => ?_, by simp [he, he'], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hd v) (hd' v))
    · simp only [map_add, Polynomial.coeff_add]
      exact Submodule.add_mem _ (hw x h hh) (hw' x h hh)
  | smul r y _ ih =>
    obtain ⟨w, hd, he, hw⟩ := ih
    refine ⟨fun v => r • w v, fun v => ?_, by simp [Polynomial.eval_smul, he], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans (hd v)
    · simp only [map_smul, Polynomial.coeff_smul]
      exact Submodule.smul_mem _ r (hw x h hh)
end OAI.NumberTheory.ABC.Decoder.Orbit
end
end

-- === MOD 297: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Interpolation ===
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
open OAI.NumberTheory.ABC MvPolynomial Witt
open OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Decoder (G weight_option option_degree_coarse)
variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s] (o : Orbit p B)
private theorem change_mem (q : ℕ) (a : ℝ) (g : Reduct d s p)
    (change : Slot B → MvPolynomial (Option (Slot B)) (ZMod p))
    (hc : ∀ v, Low (fun i => Option.elim i 1 (smallWt p)) (smallWt p v) (change v))
    (m : Option (Slot B) →₀ ℕ)
    (hm : Finsupp.weight (fun i => Option.elim i 1 (smallWt p)) m ≤
      a * q * (p : ℝ)^(s-1)) :
    (fun v : Ambient p B q =>
      (aeval change (aeval (o.point g) (monomial v.val (1 : ZMod p)))).coeff m)
      ∈ o.packetSpan q a g := by
  refine Decoder.Orbit.combine_mem (fun v : Ambient p B q =>
    aeval (o.point g) (monomial v.val (1 : ZMod p)))
    ((lcoeff (ZMod p) m).comp (aeval change).toLinearMap) (o.packetSpan q a g) ?_
  intro n hn
  have low : Low (smallWt p) (Finsupp.weight (smallWt p) n)
      (monomial n (1 : ZMod p)) := Low.monomial le_rfl
  exact o.gen_mem q a g n (((low.aeval hc) m (mem_support_iff.mpr hn)).trans hm)
variable (q : ℕ) (a σ : ℝ) (g : G d (Polynomial (OAI.NumberTheory.ABC.Witt.W p s (ZMod p))))
  (D : ℕ) (t : OAI.NumberTheory.ABC.Witt.W p s (ZMod p))
private def Interpolates (z : Ambient p B q → ZMod p) : Prop :=
  ∃ w : Ambient p B q → Polynomial (ZMod p),
    (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
    (∀ v, (w v).eval (W.base t) = z v) ∧
    ∀ (x : OAI.NumberTheory.ABC.Witt.W p s (ZMod p)) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
      (fun v => (Polynomial.taylor (W.base x) (w v)).coeff h)
      ∈ o.packetSpan q (a + σ) (Unitriangular.map (Polynomial.evalRingHom x) g)
private theorem gen_interpolates (hg : Horizontal B g D) (m : Aperture p B q a) :
    o.Interpolates q a σ g D t (o.gen q (Unitriangular.map (Polynomial.evalRingHom t) g) m.val) := by
  obtain ⟨path, hd, ht, hx⟩ := o.curve g D hg t
  let M (v : Ambient p B q) := monomial v.val (1 : ZMod p)
  let f (v : Ambient p B q) : Polynomial (ZMod p) :=
    (optionEquivRight _ _ (aeval path (M v))).coeff m.val
  have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨fun v => Decoder.Cartier.lower (p^(s-1)) (W.base t) (f v), ?_, ?_, ?_⟩
  · intro v
    apply Decoder.Cartier.natDegree_lower_le hP
    have hMv : Deg (carnot p) ((4*d^2*q*p^(s-1) : ℕ) : ℝ) (M v) := by
      push_cast
      exact Deg.monomial v.property
    refine option_degree_coarse (fun i => zero_le_one.trans (one_le_carnot p i)) ?_ _
    exact ((hMv.scaled (Nat.cast_nonneg D)).aeval hd).mono (by push_cast; exact le_of_eq (by ring))
  · intro v
    obtain ⟨t0, ht0⟩ := ZMod.intCast_surjective (W.base t)
    rw [← ht0, Decoder.Cartier.eval_lower, ht0]
    unfold f
    rw [Decoder.optionEquivRight_eval_coeff, ← AlgHom.comp_apply, comp_aeval,
      show (fun v => aeval (fun j => Option.elim j (C (W.base t)) X) (path v)) = _
        from funext ht]
    rfl
  · intro x h hh
    obtain ⟨x0, hx0⟩ := ZMod.intCast_surjective (W.base x)
    rw [← hx0]
    apply Decoder.Cartier.taylor_coeff_lower_mem
    intro e0 hd
    rw [hx0]
    obtain ⟨change, hc, he⟩ := hx x
    simp only [f, Decoder.optionEquivRight_taylor_coeff, Decoder.optionEquivRight_coeff_coeff]
    have he' (u : MvPolynomial (Slot B) (ZMod p)) :
        aeval (fun j => Option.elim j (C (W.base x) + X none) (fun v => X (some v)))
            (aeval path u) =
          aeval change (aeval (o.point (Unitriangular.map (Polynomial.evalRingHom x) g)) u) := by
      simp only [← AlgHom.comp_apply, comp_aeval, he]
    simp only [he']
    refine o.change_mem q _ _ change hc _ ?_
    rw [weight_option, add_mul, add_mul, add_comm (_ * _ * _)]
    apply add_le_add _ m.property
    calc
      (e0 : ℝ) ≤ ((h : ℝ) + 1) * (p : ℝ)^(s-1) := by exact_mod_cast hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
theorem packetSpan_interpolate (hg : Horizontal B g D) (z : Ambient p B q → ZMod p)
    (hz : z ∈ o.packetSpan q a (Unitriangular.map (Polynomial.evalRingHom t) g)) :
    ∃ w : Ambient p B q → Polynomial (ZMod p),
      (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
      (∀ v, (w v).eval (W.base t) = z v) ∧
      ∀ (x : OAI.NumberTheory.ABC.Witt.W p s (ZMod p)) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
        (fun v => (Polynomial.taylor (W.base x) (w v)).coeff h)
        ∈ o.packetSpan q (a + σ) (Unitriangular.map (Polynomial.evalRingHom x) g) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact o.gen_interpolates q a σ g D t hg m
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, fun x h _ => ?_⟩
    simp only [map_zero, Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  | add y y' _ _ ih ih' =>
    obtain ⟨w, hd, he, hw⟩ := ih
    obtain ⟨w', hd', he', hw'⟩ := ih'
    refine ⟨fun v => w v + w' v, fun v => ?_, by simp [he, he'], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hd v) (hd' v))
    · simp only [map_add, Polynomial.coeff_add]
      exact Submodule.add_mem _ (hw x h hh) (hw' x h hh)
  | smul r y _ ih =>
    obtain ⟨w, hd, he, hw⟩ := ih
    refine ⟨fun v => r • w v, fun v => ?_, by simp [Polynomial.eval_smul, he], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans (hd v)
    · simp only [map_smul, Polynomial.coeff_smul]
      exact Submodule.smul_mem _ r (hw x h hh)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
end
end

-- === MOD 298: OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Realization ===
section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
theorem frame_realize {d s p : ℕ} [Fact p.Prime] [NeZero d] [NeZero s]
    {B : Shape d s} (o : Orbit p B) (q : ℕ) (a : ℝ) (hq : d^3 ≤ q)
    (ha : 0 < a) (ha' : a ≤ 1/4) :
    ∃ fr : FrameData o q a, Supports B fr.packet a q := by
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  obtain ⟨fr⟩ := o.exists_frameData q a ha.le ha1
  refine ⟨fr, {
    dim := Ambient.dim p ha ha1 hq
    pop := Ambient.pop p
    curve := ?_
  }⟩
  intro σ hσ hσ' hq'
  refine ⟨o.packetSpan q (a + σ), ?_, ?_, ?_⟩
  · intro g
    change LinearMap.range (fr.frame g).mulVecLin ≤ _
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact o.packetSpan_mono q g (le_add_of_nonneg_right hσ.le)
      (o.frame_col_mem q a g fr b)
  · intro g
    exact (Nat.cast_le.mpr (o.finrank_packetSpan_le q (a + σ) g)).trans
      (Aperture.grow p ha hσ hσ' hq')
  · intro g D hg t b
    exact o.packetSpan_interpolate q a σ g D t hg _ (o.frame_col_mem q a _ fr b)
end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket
end

-- === MOD 299: OAI.NumberTheory.ABC.Decoder.Block ===
section
section
noncomputable section
namespace OAI.NumberTheory.ABC.Decoder
section
open Finsupp
variable {ι σ M N : Type*}
section
variable [Finite ι] [AddCommMonoid M]
public def joinAddEquiv : (ι → σ →₀ M) ≃+ ((ι × σ) →₀ M) :=
  addEquivFunOnFinite.symm.trans curryAddEquiv.symm
@[simp]  theorem joinAddEquiv_apply (f : ι → σ →₀ M) (x : ι × σ) :
    joinAddEquiv f x = f x.1 x.2 := rfl
@[simp]  theorem curry_joinAddEquiv (f : ι → σ →₀ M) (i : ι) :
    (joinAddEquiv f).curry i = f i := by
  ext; rfl
@[simp]  theorem joinAddEquiv_curry (f : (ι × σ) →₀ M) :
    joinAddEquiv f.curry = f := by
  ext; rfl
end
variable [Fintype ι]
theorem sum_mapDomain_mk [AddCommMonoid M] (f : ι → σ →₀ M) :
    ∑ i, mapDomain (Prod.mk i) (f i) = joinAddEquiv f := by
  ext ⟨i, j⟩
  rw [finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact mapDomain_apply (Prod.mk_right_injective i) _ _
  · rintro k _ h
    apply mapDomain_of_notMem_range
    rintro ⟨_, he⟩
    exact h (congrArg Prod.fst he)
theorem weight_eq_sum_curry [Semiring M] [AddCommMonoid N] [Module M N]
    (w : ι × σ → N) (f : (ι × σ) →₀ M) :
    weight w f = ∑ i, weight (fun x => w (i, x)) (f.curry i) := by
  have h := f.sum_curry_index (fun i x c => c • w (i, x))
  rw [sum_fintype _ _ (by simp)] at h
  simpa only [Prod.mk.eta, weight_apply] using h.symm
theorem weight_joinAddEquiv [Semiring M] [AddCommMonoid N] [Module M N]
    (w : ι × σ → N) (f : ι → σ →₀ M) :
    weight w (joinAddEquiv f) = ∑ i, weight (fun x => w (i, x)) (f i) := by
  rw [weight_eq_sum_curry]
  simp
end
open MvPolynomial
variable {ι σ R : Type*} [CommSemiring R]
variable [Fintype ι]
theorem prod_rename_monomial (d : ι → σ →₀ ℕ) (a : ι → R) :
    ∏ i, rename (Prod.mk i) (monomial (d i) (a i)) =
      monomial (joinAddEquiv d) (∏ i, a i) := by
  simp only [rename_monomial, ← monomial_sum_prod, sum_mapDomain_mk]
theorem coeff_prod_rename (f : ι → MvPolynomial σ R) (d : ι → σ →₀ ℕ) :
    (∏ i, rename (Prod.mk i) (f i)).coeff (joinAddEquiv d) = ∏ i, (f i).coeff (d i) := by
  classical
  have expand (i : ι) : rename (Prod.mk i) (f i) =
      ∑ m ∈ (f i).support, rename (Prod.mk i) (monomial m ((f i).coeff m)) := by
    conv_lhs => rw [(f i).as_sum, map_sum]
  simp only [expand, Finset.prod_univ_sum, prod_rename_monomial, coeff_sum,
    coeff_monomial, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Fintype.mem_piFinset, mem_support_iff, not_forall, not_not] at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm
end OAI.NumberTheory.ABC.Decoder
end
end
end

namespace OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop := OAI.NumberTheory.Transcendence._milestoneProp_4

def H2 : Prop := OAI.NumberTheory.Transcendence._milestoneProp_4 → ∃ M : ℕ, 1 ≤ M ∧ ∀ x a : ℤ, (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a)) → a = 0

theorem main : H1 → H2 → OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _
  exact h2 h1

end OMA.R_Buchi_buchi_problem_R2_H2_R1_H2_R1_H2_R1_H2_R1
