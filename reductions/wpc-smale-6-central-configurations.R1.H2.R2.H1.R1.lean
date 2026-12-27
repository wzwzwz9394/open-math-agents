import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R2

/-!
# Smale's 6th problem (n = 4 non-collinear): Albouy-Chenciner, Dziobek no-three-collinear, and planar rigidity

Reduces `OMA.R_wpc_smale_6_central_configurations_R1_H2_R2.H1` (finiteness of non-collinear
4-body central configurations) by proving inside `main`:
* affine similarity invariance and canonical gauge fixing (`p 0 = 0`, `p 1 = 1`),
* Dziobek's theorem: no three bodies are collinear in any non-collinear 4-body central
  configuration (every triple has nonzero oriented area `((p j - p i) * star (p k - p i)).im`),
* Albouy-Chenciner symmetric mutual-distance equations,
* planar Euclidean rigidity from normalized mutual distances (`q = p` or `q = star ∘ p`).

Splits `H1` into two strictly non-degenerate mutual-distance sign chambers:
* `H1`: same-side chamber (`Delta_012 * Delta_013 > 0`),
* `H2`: opposite-side chamber (`Delta_012 * Delta_013 < 0`).
-/

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R2_H1_R1

open OMA.S_wpc_smale_6_central_configurations
open Finset

/-- Same-side non-degenerate 4-body chamber (`Delta_012 * Delta_013 > 0`). -/
def H1 : Prop :=
  ∀ (m : Fin 4 → ℝ), (∀ i, 0 < m i) →
    {d : Fin 4 × Fin 4 → ℝ |
      ∃ p : Fin 4 → ℂ, IsCentralConfiguration m p ∧ p 0 = 0 ∧ p 1 = 1 ∧
        (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ((p j - p i) * star (p k - p i)).im ≠ 0) ∧
        0 < ((p 1 - p 0) * star (p 2 - p 0)).im * ((p 1 - p 0) * star (p 3 - p 0)).im ∧
        (∃ l : ℝ, ∀ i j : Fin 4,
          (∑ k ∈ univ.erase i, (m k / ‖p k - p i‖ ^ 3) * (‖p k - p j‖ ^ 2 - ‖p k - p i‖ ^ 2 - ‖p i - p j‖ ^ 2)) +
          (∑ k ∈ univ.erase j, (m k / ‖p k - p j‖ ^ 3) * (‖p k - p i‖ ^ 2 - ‖p k - p j‖ ^ 2 - ‖p j - p i‖ ^ 2)) =
          (2 * l) * ‖p i - p j‖ ^ 2) ∧
        d = fun e => ‖p e.1 - p e.2‖}.Finite

/-- Opposite-side non-degenerate 4-body chamber (`Delta_012 * Delta_013 < 0`). -/
def H2 : Prop :=
  ∀ (m : Fin 4 → ℝ), (∀ i, 0 < m i) →
    {d : Fin 4 × Fin 4 → ℝ |
      ∃ p : Fin 4 → ℂ, IsCentralConfiguration m p ∧ p 0 = 0 ∧ p 1 = 1 ∧
        (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ((p j - p i) * star (p k - p i)).im ≠ 0) ∧
        ((p 1 - p 0) * star (p 2 - p 0)).im * ((p 1 - p 0) * star (p 3 - p 0)).im < 0 ∧
        (∃ l : ℝ, ∀ i j : Fin 4,
          (∑ k ∈ univ.erase i, (m k / ‖p k - p i‖ ^ 3) * (‖p k - p j‖ ^ 2 - ‖p k - p i‖ ^ 2 - ‖p i - p j‖ ^ 2)) +
          (∑ k ∈ univ.erase j, (m k / ‖p k - p j‖ ^ 3) * (‖p k - p i‖ ^ 2 - ‖p k - p j‖ ^ 2 - ‖p j - p i‖ ^ 2)) =
          (2 * l) * ‖p i - p j‖ ^ 2) ∧
        d = fun e => ‖p e.1 - p e.2‖}.Finite

lemma similarity_invariant (n : ℕ) (m : Fin n → ℝ) (q : Fin n → ℂ)
    (a b : ℂ) (hm : ∀ i, 0 < m i) (ha : a ≠ 0) (hq : IsCentralConfiguration m q) :
    IsCentralConfiguration m (fun i => a * q i + b) := by
  obtain ⟨hinj, l, hl⟩ := hq
  refine ⟨?_, l / ‖a‖ ^ 3, ?_⟩
  · intro i j hij
    apply hinj
    exact mul_left_cancel₀ ha (add_right_cancel hij)
  · intro i
    have hM_pos : 0 < ∑ k : Fin n, m k := Finset.sum_pos (fun k _ => hm k) ⟨i, mem_univ i⟩
    have hM_ne : (∑ k : Fin n, m k) ≠ 0 := ne_of_gt hM_pos
    have hcm : centreOfMass m (fun k => a * q k + b) = a * centreOfMass m q + b := by
      unfold centreOfMass
      have hsum : ∑ k : Fin n, m k • (a * q k + b) =
          a * (∑ k : Fin n, m k • q k) + (∑ k : Fin n, m k) • b := by
        simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.real_smul, Complex.real_smul]; ring
      rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hM_ne, one_smul]
      congr 1
      rw [Complex.real_smul, Complex.real_smul]; ring
    have ha_norm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have hsub : (a * q i + b) - centreOfMass m (fun k => a * q k + b) =
        a * (q i - centreOfMass m q) := by rw [hcm]; ring
    rw [hsub]
    have hlhs : ∑ j ∈ univ.erase i,
        (m j / ‖(a * q j + b) - (a * q i + b)‖ ^ 3) • ((a * q j + b) - (a * q i + b)) =
        (a * ((‖a‖ ^ 3)⁻¹ : ℂ)) *
          ∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hd : (a * q j + b) - (a * q i + b) = a * (q j - q i) := by ring
      rw [hd, norm_mul, mul_pow]
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
      field_simp [ha_norm]
    rw [hlhs, hl i]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow]
    field_simp [ha_norm]

lemma canonical_normalization (n : ℕ) (m : Fin n → ℝ) (q : Fin n → ℂ)
    (hm : ∀ i, 0 < m i) (hn : 2 ≤ n) (hq : IsCentralConfiguration m q) :
    ∃ p : Fin n → ℂ, IsCentralConfiguration m p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have ha : q i1 - q i0 ≠ 0 := sub_ne_zero.mpr (hq.1.ne h01.symm)
  let a : ℂ := q i1 - q i0
  have ha' : a ≠ 0 := ha
  let p : Fin n → ℂ := fun i => a⁻¹ * q i + (-(a⁻¹ * q i0))
  refine ⟨p, similarity_invariant n m q a⁻¹ (-(a⁻¹ * q i0)) hm (inv_ne_zero ha') hq,
    ?_, ?_, a, q i0, ha', ?_⟩
  · dsimp [p]; ring
  · dsimp [p, a]; field_simp [ha]; ring
  · intro i; dsimp [p]; field_simp [ha']; ring

lemma albouy_chenciner_equations (n : ℕ) (m : Fin n → ℝ) (q : Fin n → ℂ) (l : ℝ)
    (hl : ∀ i, ∑ k ∈ univ.erase i, (m k / ‖q k - q i‖ ^ 3) • (q k - q i) =
      l • (q i - centreOfMass m q)) (i j : Fin n) :
    (∑ k ∈ univ.erase i, (m k / ‖q k - q i‖ ^ 3) * (‖q k - q j‖ ^ 2 - ‖q k - q i‖ ^ 2 - ‖q i - q j‖ ^ 2)) +
    (∑ k ∈ univ.erase j, (m k / ‖q k - q j‖ ^ 3) * (‖q k - q i‖ ^ 2 - ‖q k - q j‖ ^ 2 - ‖q j - q i‖ ^ 2)) =
    (2 * l) * ‖q i - q j‖ ^ 2 := by
  let dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im
  have hdot_smul (r : ℝ) (u v : ℂ) : dot (r • u) v = r * dot u v := by
    dsimp [dot]; simp; ring
  have hdot_self (u : ℂ) : dot u u = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hdot_sum (s : Finset (Fin n)) (f : Fin n → ℂ) (v : ℂ) :
      dot (∑ k ∈ s, f k) v = ∑ k ∈ s, dot (f k) v := by
    dsimp [dot]
    rw [Complex.re_sum, Complex.im_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  have pol (k u v : Fin n) :
      ‖q k - q v‖ ^ 2 - ‖q k - q u‖ ^ 2 - ‖q u - q v‖ ^ 2 =
      2 * dot (q k - q u) (q u - q v) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    dsimp [dot]
    ring
  have hU (u v : Fin n) :
      ∑ k ∈ univ.erase u,
        (m k / ‖q k - q u‖ ^ 3) * (‖q k - q v‖ ^ 2 - ‖q k - q u‖ ^ 2 - ‖q u - q v‖ ^ 2) =
      2 * dot (l • (q u - centreOfMass m q)) (q u - q v) := by
    rw [← hl u, hdot_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pol k u v, hdot_smul]; ring
  rw [hU i j, hU j i]
  have hcomb : 2 * dot (l • (q i - centreOfMass m q)) (q i - q j) +
      2 * dot (l • (q j - centreOfMass m q)) (q j - q i) =
      (2 * l) * dot (q i - q j) (q i - q j) := by
    rw [hdot_smul, hdot_smul]
    dsimp [dot]
    ring
  rw [hcomb, hdot_self]

lemma dziobek_no_three_collinear (m : Fin 4 → ℝ) (q : Fin 4 → ℂ)
    (hm : ∀ i, 0 < m i) (hq : IsCentralConfiguration m q)
    (hncol : ¬ (∃ a b : ℂ, a ≠ 0 ∧ ∀ i : Fin 4, ∃ t : ℝ, q i = a * (t : ℂ) + b))
    (i j k : Fin 4) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ((q j - q i) * star (q k - q i)).im ≠ 0 := by
  classical
  intro harea
  have hex_d_all : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c → ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    decide
  obtain ⟨d, hdi, hdj, hdk⟩ := hex_d_all i j k hij hjk hik
  have hall_all : ∀ a b c e : Fin 4, a ≠ b → b ≠ c → a ≠ c → e ≠ a → e ≠ b → e ≠ c →
      ∀ u : Fin 4, u = a ∨ u = b ∨ u = c ∨ u = e := by
    decide
  have hall : ∀ u : Fin 4, u = i ∨ u = j ∨ u = k ∨ u = d :=
    hall_all i j k d hij hjk hik hdi hdj hdk
  have hqj_ne : q j - q i ≠ 0 := sub_ne_zero.mpr (hq.1.ne hij.symm)
  let a : ℂ := (q j - q i)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hqj_ne
  let p : Fin 4 → ℂ := fun u => a * q u + (-(a * q i))
  have hp : IsCentralConfiguration m p :=
    similarity_invariant 4 m q a (-(a * q i)) hm ha hq
  have hpi : p i = 0 := by dsimp [p]; ring
  have hpj : p j = 1 := by dsimp [p, a]; field_simp [hqj_ne]; ring
  have hpk_im : (p k).im = 0 := by
    have hmul : (q j - q i) * star (q j - q i) = ((‖q j - q i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]
    have hpk_eq : p k = ((q k - q i) * star (q j - q i)) / ((‖q j - q i‖ ^ 2 : ℝ) : ℂ) := by
      have hst : star (q j - q i) ≠ 0 := star_ne_zero.mpr hqj_ne
      dsimp [p, a]
      rw [← hmul]
      field_simp [hqj_ne, hst]
      simp only [Complex.star_def]
      ring
    have him_num : ((q k - q i) * star (q j - q i)).im = 0 := by
      have h0 : ((q j - q i) * star (q k - q i)).im = 0 := harea
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im] at h0 ⊢
      linarith
    rw [hpk_eq, Complex.div_ofReal_im, him_num, zero_div]
  have him_zero : ∀ u : Fin 4, u ≠ d → (p u).im = 0 := by
    intro u hud
    rcases hall u with rfl | rfl | rfl | rfl
    · simp [hpi]
    · simp [hpj]
    · exact hpk_im
    · exact absurd rfl hud
  have hpd_im : (p d).im ≠ 0 := by
    intro hdim
    apply hncol
    refine ⟨q j - q i, q i, hqj_ne, fun u => ?_⟩
    have hu_im : (p u).im = 0 := by
      by_cases hud : u = d
      · subst hud; exact hdim
      · exact him_zero u hud
    refine ⟨(p u).re, ?_⟩
    have hpu : p u = ((p u).re : ℂ) := by apply Complex.ext <;> simp [hu_im]
    have hqu : q u = (q j - q i) * p u + q i := by
      dsimp [p, a]; field_simp [hqj_ne]; ring
    rw [hqu]
    exact congrArg (fun z => (q j - q i) * z + q i) hpu
  obtain ⟨hp_inj, l, hl⟩ := hp
  set M := ∑ u : Fin 4, m u
  have hc_im : (centreOfMass m p).im = M⁻¹ * (m d * (p d).im) := by
    unfold centreOfMass
    change (M⁻¹ • ∑ u : Fin 4, m u • p u).im = _
    rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.im_sum]
    congr 1
    rw [Finset.sum_eq_single d]
    · simp [Complex.real_smul]
    · intro u _ hud; simp [Complex.real_smul, him_zero u hud]
    · intro h; exact absurd (mem_univ d) h
  have hdist (u : Fin 4) (hud : u ≠ d) : 1 / ‖p d - p u‖ ^ 3 = -(l * M⁻¹) := by
    have hu_im := him_zero u hud
    have heq := congrArg Complex.im (hl u)
    rw [Complex.im_sum, Finset.sum_eq_single d] at heq
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.sub_im, hu_im, sub_zero, hc_im, zero_sub] at heq
      have hmul : (1 / ‖p d - p u‖ ^ 3) * (m d * (p d).im) = (-(l * M⁻¹)) * (m d * (p d).im) := by
        calc (1 / ‖p d - p u‖ ^ 3) * (m d * (p d).im)
            = (m d / ‖p d - p u‖ ^ 3) * (p d).im := by ring
          _ = l * -(M⁻¹ * (m d * (p d).im)) := heq
          _ = (-(l * M⁻¹)) * (m d * (p d).im) := by ring
      exact mul_right_cancel₀ (mul_ne_zero (ne_of_gt (hm d)) hpd_im) hmul
    · intro v _ hvd
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_im, hu_im, him_zero v hvd, sub_self, mul_zero, zero_mul, add_zero]
    · intro h
      exact absurd (Finset.mem_erase.mpr ⟨hud.symm, mem_univ d⟩) h
  have hnorm_eq (u v : Fin 4) (hud : u ≠ d) (hvd : v ≠ d) : ‖p d - p u‖ = ‖p d - p v‖ := by
    have h1 := hdist u hud
    have h2 := hdist v hvd
    have hcub : ‖p d - p u‖ ^ 3 = ‖p d - p v‖ ^ 3 := by
      have hinv : (‖p d - p u‖ ^ 3)⁻¹ = (‖p d - p v‖ ^ 3)⁻¹ := by
        simpa [one_div] using h1.trans h2.symm
      exact inv_injective hinv
    have hnu : 0 ≤ ‖p d - p u‖ := norm_nonneg _
    have hnv : 0 ≤ ‖p d - p v‖ := norm_nonneg _
    have hfac : (‖p d - p u‖ - ‖p d - p v‖) *
        (‖p d - p u‖ ^ 2 + ‖p d - p u‖ * ‖p d - p v‖ + ‖p d - p v‖ ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hsub | hquad
    · linarith
    · nlinarith [mul_nonneg hnu hnv]
  have hsq_eq (u v : Fin 4) (hud : u ≠ d) (hvd : v ≠ d) :
      ((p d).re - (p u).re) ^ 2 = ((p d).re - (p v).re) ^ 2 := by
    have hn := hnorm_eq u v hud hvd
    have h1 := Complex.sq_norm (p d - p u)
    have h2 := Complex.sq_norm (p d - p v)
    rw [hn] at h1
    rw [Complex.normSq_apply] at h1 h2
    simp only [Complex.sub_re, Complex.sub_im, him_zero u hud, him_zero v hvd, sub_zero] at h1 h2
    nlinarith
  have hre_ne (u v : Fin 4) (huv : u ≠ v) (hud : u ≠ d) (hvd : v ≠ d) : (p u).re ≠ (p v).re := by
    intro hre
    apply huv
    apply hp_inj
    apply Complex.ext
    · exact hre
    · rw [him_zero u hud, him_zero v hvd]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq_eq i j hdi.symm hdj.symm) with h1 | h1
  · exact hre_ne i j hij hdi.symm hdj.symm (by linarith)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq_eq i k hdi.symm hdk.symm) with h2 | h2
    · exact hre_ne i k hik hdi.symm hdk.symm (by linarith)
    · exact hre_ne j k hjk hdj.symm hdk.symm (by linarith)

lemma planar_rigidity (n : ℕ) (hn : 2 ≤ n) (p q : Fin n → ℂ)
    (hp0 : p ⟨0, by omega⟩ = 0) (hq0 : q ⟨0, by omega⟩ = 0)
    (hp1 : p ⟨1, by omega⟩ = 1) (hq1 : q ⟨1, by omega⟩ = 1)
    (hd : ∀ i j : Fin n, ‖p i - p j‖ = ‖q i - q j‖) :
    (∀ i : Fin n, q i = p i) ∨ (∀ i : Fin n, q i = star (p i)) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hre (i : Fin n) : (q i).re = (p i).re := by
    have h0 : ‖p i‖ ^ 2 = ‖q i‖ ^ 2 := by
      have := hd i i0; simp only [i0, hp0, hq0, sub_zero] at this; rw [this]
    have h1 : ‖p i - 1‖ ^ 2 = ‖q i - 1‖ ^ 2 := by
      have := hd i i1; simp only [i1, hp1, hq1] at this; rw [this]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h0 h1
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h1
    linarith
  have him_sq (i : Fin n) : (q i).im ^ 2 = (p i).im ^ 2 := by
    have h0 : ‖p i‖ ^ 2 = ‖q i‖ ^ 2 := by
      have := hd i i0; simp only [i0, hp0, hq0, sub_zero] at this; rw [this]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hre i] at h0
    nlinarith
  have him_prod (i j : Fin n) : (q i).im * (q j).im = (p i).im * (p j).im := by
    have hij : ‖p i - p j‖ ^ 2 = ‖q i - q j‖ ^ 2 := by rw [hd i j]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hij
    simp only [Complex.sub_re, Complex.sub_im, hre i, hre j] at hij
    have hsi := him_sq i
    have hsj := him_sq j
    nlinarith
  by_cases hall : ∀ i : Fin n, (p i).im = 0
  · left
    intro i
    have hqi : (q i).im = 0 := by
      have h := him_sq i; rw [hall i] at h; nlinarith
    apply Complex.ext
    · exact hre i
    · rw [hqi, hall i]
  · obtain ⟨k, hk⟩ := Classical.not_forall.mp hall
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (him_sq k) with hkp | hkm
    · left
      intro i
      apply Complex.ext
      · exact hre i
      · have hp_eq := him_prod i k
        rw [hkp] at hp_eq
        exact mul_right_cancel₀ hk hp_eq
    · right
      intro i
      apply Complex.ext
      · simpa using hre i
      · simp only [Complex.star_def, Complex.conj_im]
        have hp_eq := him_prod i k
        rw [hkm] at hp_eq
        have hmul : (q i).im * (p k).im = (-(p i).im) * (p k).im := by linarith
        exact mul_right_cancel₀ hk hmul

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R1_H2_R2.H1 := by
  classical
  intro hSame hOpp m hm
  let Dsame := {d : Fin 4 × Fin 4 → ℝ |
    ∃ p : Fin 4 → ℂ, IsCentralConfiguration m p ∧ p 0 = 0 ∧ p 1 = 1 ∧
      (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ((p j - p i) * star (p k - p i)).im ≠ 0) ∧
      0 < ((p 1 - p 0) * star (p 2 - p 0)).im * ((p 1 - p 0) * star (p 3 - p 0)).im ∧
      (∃ l : ℝ, ∀ i j : Fin 4,
        (∑ k ∈ univ.erase i, (m k / ‖p k - p i‖ ^ 3) * (‖p k - p j‖ ^ 2 - ‖p k - p i‖ ^ 2 - ‖p i - p j‖ ^ 2)) +
        (∑ k ∈ univ.erase j, (m k / ‖p k - p j‖ ^ 3) * (‖p k - p i‖ ^ 2 - ‖p k - p j‖ ^ 2 - ‖p j - p i‖ ^ 2)) =
        (2 * l) * ‖p i - p j‖ ^ 2) ∧
      d = fun e => ‖p e.1 - p e.2‖}
  let Dopp := {d : Fin 4 × Fin 4 → ℝ |
    ∃ p : Fin 4 → ℂ, IsCentralConfiguration m p ∧ p 0 = 0 ∧ p 1 = 1 ∧
      (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ((p j - p i) * star (p k - p i)).im ≠ 0) ∧
      ((p 1 - p 0) * star (p 2 - p 0)).im * ((p 1 - p 0) * star (p 3 - p 0)).im < 0 ∧
      (∃ l : ℝ, ∀ i j : Fin 4,
        (∑ k ∈ univ.erase i, (m k / ‖p k - p i‖ ^ 3) * (‖p k - p j‖ ^ 2 - ‖p k - p i‖ ^ 2 - ‖p i - p j‖ ^ 2)) +
        (∑ k ∈ univ.erase j, (m k / ‖p k - p j‖ ^ 3) * (‖p k - p i‖ ^ 2 - ‖p k - p j‖ ^ 2 - ‖p j - p i‖ ^ 2)) =
        (2 * l) * ‖p i - p j‖ ^ 2) ∧
      d = fun e => ‖p e.1 - p e.2‖}
  have hD_fin : (Dsame ∪ Dopp).Finite := (hSame m hm).union (hOpp m hm)
  let rep (d : Fin 4 × Fin 4 → ℝ) : Fin 4 → ℂ :=
    if h : ∃ p : Fin 4 → ℂ, p 0 = 0 ∧ p 1 = 1 ∧ d = fun e => ‖p e.1 - p e.2‖
    then Classical.choose h
    else 0
  let T : Finset (Fin 4 → ℂ) :=
    (hD_fin.toFinset.image rep) ∪ (hD_fin.toFinset.image fun d i => star (rep d i))
  refine ⟨T, fun q hq hncol => ?_⟩
  obtain ⟨p, hp, hp0_raw, hp1_raw, a, b, ha, hqp⟩ :=
    canonical_normalization 4 m q hm (by omega) hq
  have hp0 : p 0 = 0 := hp0_raw
  have hp1 : p 1 = 1 := hp1_raw
  have hp_ncol : ¬ (∃ a' b' : ℂ, a' ≠ 0 ∧ ∀ i : Fin 4, ∃ t : ℝ, p i = a' * (t : ℂ) + b') := by
    intro hcol
    apply hncol
    obtain ⟨a', b', ha', hpt⟩ := hcol
    refine ⟨a * a', a * b' + b, mul_ne_zero ha ha', fun i => ?_⟩
    obtain ⟨t, ht⟩ := hpt i
    exact ⟨t, by rw [hqp i, ht]; ring⟩
  have hno3 : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k → ((p j - p i) * star (p k - p i)).im ≠ 0 :=
    fun i j k hij hjk hik => dziobek_no_three_collinear m p hm hp hp_ncol i j k hij hjk hik
  have hAC : ∃ l : ℝ, ∀ i j : Fin 4,
      (∑ k ∈ univ.erase i, (m k / ‖p k - p i‖ ^ 3) * (‖p k - p j‖ ^ 2 - ‖p k - p i‖ ^ 2 - ‖p i - p j‖ ^ 2)) +
      (∑ k ∈ univ.erase j, (m k / ‖p k - p j‖ ^ 3) * (‖p k - p i‖ ^ 2 - ‖p k - p j‖ ^ 2 - ‖p j - p i‖ ^ 2)) =
      (2 * l) * ‖p i - p j‖ ^ 2 := by
    obtain ⟨_, l, hl⟩ := hp
    exact ⟨l, fun i j => albouy_chenciner_equations 4 m p l hl i j⟩
  let d : Fin 4 × Fin 4 → ℝ := fun e => ‖p e.1 - p e.2‖
  have hprod_ne : ((p 1 - p 0) * star (p 2 - p 0)).im * ((p 1 - p 0) * star (p 3 - p 0)).im ≠ 0 :=
    mul_ne_zero (hno3 0 1 2 (by decide) (by decide) (by decide))
      (hno3 0 1 3 (by decide) (by decide) (by decide))
  have hd_mem : d ∈ Dsame ∪ Dopp := by
    rcases lt_or_gt_of_ne hprod_ne with hlt | hgt
    · exact Or.inr ⟨p, hp, hp0, hp1, hno3, hlt, hAC, rfl⟩
    · exact Or.inl ⟨p, hp, hp0, hp1, hno3, hgt, hAC, rfl⟩
  have hex : ∃ p' : Fin 4 → ℂ, p' 0 = 0 ∧ p' 1 = 1 ∧ d = fun e => ‖p' e.1 - p' e.2‖ :=
    ⟨p, hp0, hp1, rfl⟩
  have hrep_spec : (rep d) 0 = 0 ∧ (rep d) 1 = 1 ∧ d = fun e => ‖(rep d) e.1 - (rep d) e.2‖ := by
    dsimp [rep]; rw [dif_pos hex]; exact Classical.choose_spec hex
  have hd_eq : ∀ i j : Fin 4, ‖(rep d) i - (rep d) j‖ = ‖p i - p j‖ := by
    intro i j
    have := congrFun hrep_spec.2.2 (i, j)
    exact this.symm
  rcases planar_rigidity 4 (by omega) (rep d) p
      hrep_spec.1 hp0 hrep_spec.2.1 hp1 hd_eq with heq | hconj
  · refine ⟨rep d, mem_union_left _ (mem_image.mpr ⟨d, hD_fin.mem_toFinset.mpr hd_mem, rfl⟩),
      a, b, ha, fun i => ?_⟩
    rw [hqp i, heq i]
  · refine ⟨fun i => star (rep d i),
      mem_union_right _ (mem_image.mpr ⟨d, hD_fin.mem_toFinset.mpr hd_mem, rfl⟩),
      a, b, ha, fun i => ?_⟩
    rw [hqp i, hconj i]

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R2_H1_R1
