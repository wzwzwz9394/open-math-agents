import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Weak operator ultralimit lemmas adapted from OpenAI Math, Apache-2.0.
section

open scoped InnerProductSpace ComplexOrder Topology
open Filter Matrix

private theorem matrix_extension {n : ℕ} (hn : 0 < n)
    (τ : Matrix (Fin n) (Fin n) ℂ → ℂ)
    (hτ : ∀ A B, τ (A * B) = τ (B * A)) (hadd : ∀ A B, τ (A + B) = τ A + τ B)
    (hone : τ 1 = 1)
    (e : Matrix (Fin n) (Fin n) ℂ) (he : IsStarProjection e)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hte : (τ e).re ≤ t) :
    ∃ f, IsStarProjection f ∧ e * f = e ∧ (τ f).re ≤ t ∧ t - 1 / (n : ℝ) ≤ (τ f).re := by
  classical
  have hsum (s : Finset (Fin n)) (g : Fin n → Matrix (Fin n) (Fin n) ℂ) :
      τ (∑ i ∈ s, g i) = ∑ i ∈ s, τ (g i) := map_sum (AddMonoidHom.mk' τ hadd) g s
  have hη : ∀ i j : Fin n, τ (single i i 1) = τ (single j j 1) := by
    intro i j
    simpa only [single_mul_single_same, one_mul] using hτ (single i j 1) (single j i 1)
  have hτone (i : Fin n) : τ (single i i 1) = 1 / (n : ℂ) := by
    have hh := hsum .univ fun j => single j j 1
    rw [sum_single_one, hone] at hh
    simp only [hη _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    rw [eq_div_iff (by exact_mod_cast hn.ne' : (n : ℂ) ≠ 0), mul_comm, ← hh]
  let diag (s : Finset (Fin n)) := diagonal fun i => if i ∈ s then (1 : ℂ) else 0
  have hdiag (s : Finset (Fin n)) : τ (diag s) = (s.card : ℂ) / (n : ℂ) := by
    rw [show diag s = ∑ i ∈ s, single i i (1 : ℂ) by
      simp [diag, ← sum_single_eq_diagonal, apply_ite (single _ _)], hsum]
    simp [hτone, div_eq_mul_inv]
  have hdiagR (s : Finset (Fin n)) : (τ (diag s)).re = (s.card : ℝ) / (n : ℝ) := by
    rw [hdiag, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
      Complex.ofReal_re]
  have hHerm : e.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr he.isSelfAdjoint
  let α := Unitary.conjStarAlgAut ℂ _ hHerm.eigenvectorUnitary
  let v := fun i => (hHerm.eigenvalues i : ℂ)
  have hspec : e = α (diagonal v) := hHerm.spectral_theorem
  have hdiagproj : IsStarProjection (diagonal v) := by
    rw [hspec] at he
    simpa using he.map α.symm
  have hv (i : Fin n) : v i = 0 ∨ v i = 1 := by
    have hi := congr($(hdiagproj.isIdempotentElem.eq) i i)
    simp only [diagonal_mul_diagonal, diagonal_apply_eq] at hi
    exact IsIdempotentElem.iff_eq_zero_or_one.1 hi
  let s := Finset.univ.filter fun i => v i = 1
  have hs : diagonal v = diag s :=
    congrArg diagonal (funext fun i => by rcases hv i with hi | hi <;> simp [s, hi])
  have hα (A : Matrix (Fin n) (Fin n) ℂ) : τ (α A) = τ A := by
    rw [show α A = _ from Unitary.conjStarAlgAut_apply _ _, hτ, ← mul_assoc,
      Unitary.coe_star_mul_self, one_mul]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : (s.card : ℝ) ≤ t * n := by
    rw [hspec, hs, hα, hdiagR] at hte
    exact (div_le_iff₀ hn').mp hte
  let k := ⌊t * (n : ℝ)⌋₊
  have hsk : s.card ≤ k := (Nat.le_floor_iff (by positivity)).mpr hsn
  have hkn : k ≤ n := Nat.floor_le_of_le (by nlinarith : t * (n : ℝ) ≤ n)
  obtain ⟨w, hsw, -, hwk⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hsk
    (by simpa using hkn)
  have hproj : IsStarProjection (diag w) := by
    constructor
    · change diag w * diag w = diag w
      simp only [diag, diagonal_mul_diagonal]
      apply congrArg diagonal
      funext i
      split <;> simp [*]
    · change star (diag w) = diag w
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      apply congrArg diagonal
      funext i
      split <;> simp [*]
  refine ⟨α (diag w), hproj.map α.toStarAlgHom, ?_, ?_, ?_⟩
  · rw [hspec, hs, ← map_mul]
    apply congrArg α
    simp only [diag, diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    by_cases hi : i ∈ s
    · simp [hi, hsw hi]
    · simp [hi]
  · rw [hα, hdiagR, hwk]
    exact (div_le_iff₀ hn').mpr (Nat.floor_le (by positivity))
  · rw [hα, hdiagR, hwk, le_div_iff₀ hn', sub_mul, one_div_mul_cancel hn'.ne']
    linarith [show t * (n : ℝ) < k + 1 from Nat.lt_floor_add_one _]

theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H3_R1.H4 := by
  intro E _ _ _ O R F Ω hΩ htr hF hFm hR t ht ht'
  let τ : O → ℂ := fun x => ⟪x Ω, Ω⟫_ℂ
  have hFR (j : ℕ) : F j ≤ R := by
    intro x hx
    change x ∈ (R : Set O)
    rw [← hR]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.mpr ⟨j, hx⟩)
  let C (j : ℕ) := {p : O // p ∈ F (j + 1) ∧ IsStarProjection p ∧
    (τ p).re ≤ t ∧ t - 1 / ((j : ℝ) + 1) ≤ (τ p).re}
  have hnext : ∀ j (p : C j), ∃ q : C (j + 1), p.1 ≤ q.1 := by
    intro j p
    obtain ⟨n, hjn, ⟨φ⟩⟩ := hFm (j + 1 + 1)
    let ψ := (F (j + 1 + 1)).subtype.comp φ.symm.toStarAlgHom
    let p' : F (j + 1 + 1) := ⟨p.1, hF (Nat.le_succ _) p.2.1⟩
    let e := φ p'
    have he : IsStarProjection e :=
      (show IsStarProjection p' from
        ⟨Subtype.ext p.2.2.1.isIdempotentElem, Subtype.ext p.2.2.1.isSelfAdjoint.star_eq⟩).map
          φ.toStarAlgHom
    have hψe : ψ e = p.1 := congrArg Subtype.val (φ.symm_apply_apply p')
    obtain ⟨f, hf, hef, hft, htf⟩ := matrix_extension (by omega) (τ ∘ ψ)
      (fun A B => by
        simp only [Function.comp_apply, map_mul]
        exact htr _ (hFR _ (φ.symm A).2) _ (hFR _ (φ.symm B).2))
      (fun A B => by simp only [Function.comp_apply, map_add]; exact inner_add_left _ _ _)
      (by simp [τ, inner_self_eq_norm_sq_to_K, hΩ]) e he t ht ht'
      (by simpa only [Function.comp_apply, hψe] using p.2.2.2.1)
    let q := ψ f
    have hq : IsStarProjection q := hf.map ψ
    have hmul : p.1 * q = p.1 := by
      simpa only [map_mul, hψe] using congrArg ψ hef
    exact ⟨⟨q, (φ.symm f).2, hq, hft, htf.trans' (by gcongr; exact_mod_cast hjn)⟩,
      (p.2.2.1.le_iff_mul_eq_left hq).mpr hmul⟩
  let p0 : C 0 := ⟨0, (F _).zero_mem, IsStarProjection.zero _, by simpa [τ] using ht, by simp [τ, ht']⟩
  let p : (j : ℕ) → C j := Nat.rec p0 (fun j p => Classical.choose (hnext j p))
  let a : ℕ → O := fun j => (p j).1
  have hamono : Monotone a := monotone_nat_of_le_succ fun j => Classical.choose_spec (hnext j (p j))
  have hap (j : ℕ) : IsStarProjection (a j) := (p j).2.2.1
  choose hI hE using fun j => isStarProjection_iff_eq_starProjection_range.mp (hap j)
  have hU : Monotone fun j => (a j).range := fun i j h => by
    rintro _ ⟨w, rfl⟩
    exact ⟨a i w, congr($(((hap i).le_iff_mul_eq_right (hap j)).mp (hamono h)) w)⟩
  let b := (⨆ j, (a j).range).topologicalClosure.starProjection
  have hb : IsStarProjection b := isStarProjection_starProjection
  have hs (v : E) : Tendsto (fun j => a j v) atTop (𝓝 (b v)) := by
    simpa only [← hE] using Submodule.starProjection_tendsto_closure_iSup _ hU v
  refine ⟨b, ?_, hb, ?_⟩
  · change b ∈ (R : Set O)
    rw [← hR]
    intro x hx
    ext v
    exact tendsto_nhds_unique ((x.continuous.tendsto _).comp (hs v))
      ((hs (x v)).congr fun j => congr($(hx _ (Set.mem_iUnion.mpr ⟨j + 1, (p j).2.1⟩)) v))
  · have hlow : Tendsto (fun j : ℕ => t - 1 / ((j : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub t
    rw [← tendsto_nhds_unique ((Complex.continuous_re.tendsto _).comp ((hs Ω).inner tendsto_const_nhds))
      (hlow.squeeze tendsto_const_nhds (fun j => (p j).2.2.2.2) fun j => (p j).2.2.2.1)]
    exact (hb.isSelfAdjoint.isSymmetric.coe_re_inner_apply_self Ω).symm

end
