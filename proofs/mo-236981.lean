import OMAStatements.S_mo_236981
import Mathlib

namespace OMA.P_mo_236981

open OMA.S_mo_236981

lemma sum_skew {d : ℕ} {A : Type} [AddCommGroup A] [Module ℚ A] {F : Fin d → Fin d → A}
    (hF : ∀ b c, F b c = -F c b) : ∑ b, ∑ c, F b c = 0 := by
  have := IsAddTorsionFree.of_module_rat A
  refine self_eq_neg.1 (Finset.sum_comm.trans ?_)
  simp only [← Finset.sum_neg_distrib, ← hF]

lemma cyc {d : ℕ} {A : Type} [Ring A] {ω : Fin d → A} (hω : ∀ a b, ω a * ω b = -(ω b * ω a))
    (x y z : Fin d) : ω x * ω y * ω z = ω y * ω z * ω x := by
  rw [hω x y, neg_mul, mul_assoc, hω x z, mul_neg, neg_neg, mul_assoc]

lemma jacobi_omega3 {d : ℕ} {A : Type} [Ring A] [Algebra ℚ A]
    (f : Fin d → Fin d → Fin d → ℚ) (ω : Fin d → A)
    (hf : IsLieStruct f) (hω : ∀ a b, ω a * ω b = -(ω b * ω a)) (a : Fin d) :
    ∑ b : Fin d, ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
      (f a b c * f b p q) • (ω p * ω q * ω c) = 0 := by
  let S : A := ∑ b : Fin d, ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
    (f a b c * f b p q) • (ω p * ω q * ω c)
  have sum3_rot : ∀ F : Fin d → Fin d → Fin d → A,
      (∑ x : Fin d, ∑ y : Fin d, ∑ z : Fin d, F x y z) =
      ∑ y : Fin d, ∑ z : Fin d, ∑ x : Fin d, F x y z := fun F => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have hS1 : S = ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ e : Fin d,
      (f a e c * f e p q) • (ω p * ω q * ω c) := by
    simp only [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have hS3 : S = ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ e : Fin d,
      (f a e q * f e c p) • (ω p * ω q * ω c) := by
    rw [hS1, sum3_rot]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun e _ => ?_
    rw [cyc hω c p q]
  have hS2 : S = ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ e : Fin d,
      (f a e p * f e q c) • (ω p * ω q * ω c) := by
    rw [hS3, sum3_rot]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun e _ => ?_
    rw [cyc hω c p q]
  have h3S : (3 : ℚ) • S = 0 := by
    calc (3 : ℚ) • S = S + S + S := by module
      _ = (∑ c, ∑ p, ∑ q, ∑ e, (f a e c * f e p q) • (ω p * ω q * ω c)) +
          (∑ c, ∑ p, ∑ q, ∑ e, (f a e p * f e q c) • (ω p * ω q * ω c)) +
          (∑ c, ∑ p, ∑ q, ∑ e, (f a e q * f e c p) • (ω p * ω q * ω c)) :=
            congrArg₂ (· + ·) (congrArg₂ (· + ·) hS1 hS2) hS3
      _ = ∑ c, ∑ p, ∑ q,
            (∑ e, (f a e c * f e p q + f a e p * f e q c + f a e q * f e c p)) •
              (ω p * ω q * ω c) := by
            simp only [← Finset.sum_add_distrib, Finset.sum_smul, add_smul]
      _ = 0 := by
            refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun p _ =>
              Finset.sum_eq_zero fun q _ => ?_
            have hs : ∀ e, f a e c * f e p q + f a e p * f e q c + f a e q * f e c p =
                -(f a c e * f e p q + f a p e * f e q c + f a q e * f e c p) := fun e => by
              rw [hf.1 a e c, hf.1 a e p, hf.1 a e q]; ring
            simp only [hs, Finset.sum_neg_distrib, hf.2 a c p q, neg_zero, zero_smul]
  calc S = (1 / 3 : ℚ) • ((3 : ℚ) • S) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h3S, smul_zero]

lemma ce_omega_sq {d : ℕ} {A : Type} [Ring A] [Algebra ℚ A]
    (f : Fin d → Fin d → Fin d → ℚ) (ω : Fin d → A)
    (hf : IsLieStruct f) (hω : ∀ a b, ω a * ω b = -(ω b * ω a)) (a : Fin d) :
    ∑ b : Fin d, ∑ c : Fin d, f a b c • (dOmegaCE f ω b * ω c - ω b * dOmegaCE f ω c) = 0 := by
  have h1 : ∀ b c, dOmegaCE f ω b * ω c =
      -(1 / 2 : ℚ) • ∑ p : Fin d, ∑ q : Fin d, f b p q • (ω p * ω q * ω c) := fun b c => by
    simp only [dOmegaCE, smul_mul_assoc, Finset.sum_mul]
  have hcomm : ∀ b c : Fin d, ω b * dOmegaCE f ω c = dOmegaCE f ω c * ω b := fun b c => by
    simp only [dOmegaCE, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul,
      ← mul_assoc, cyc hω b]
  have hzero : ∑ b : Fin d, ∑ c : Fin d, f a b c • (dOmegaCE f ω b * ω c) = 0 := by
    simp_rw [h1, smul_smul, Finset.smul_sum, smul_smul]
    calc ∑ b, ∑ c, ∑ p, ∑ q, (f a b c * -(1 / 2) * f b p q) • (ω p * ω q * ω c)
        = -(1 / 2 : ℚ) • ∑ b, ∑ c, ∑ p, ∑ q, (f a b c * f b p q) • (ω p * ω q * ω c) := by
            simp only [Finset.smul_sum, smul_smul]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            congr 1; ring
      _ = 0 := by rw [jacobi_omega3 f ω hf hω a, smul_zero]
  have h2 : ∑ b : Fin d, ∑ c : Fin d,
      f a b c • (dOmegaCE f ω b * ω c + ω b * dOmegaCE f ω c) = 0 :=
    sum_skew fun b c => by rw [hf.1 a b c, neg_smul, hcomm, hcomm c, add_comm]
  simpa only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hzero, zero_add,
    zero_sub, neg_eq_zero] using h2

lemma ce_phi_sq {d : ℕ} {A : Type} [Ring A] [Algebra ℚ A]
    (f : Fin d → Fin d → Fin d → ℚ) (φ ω : Fin d → A)
    (hf : IsLieStruct f) (hg : IsWeilGens φ ω) (a : Fin d) :
    ∑ b : Fin d, ∑ c : Fin d, f a b c • (dOmegaCE f ω b * φ c - ω b * dPhi f φ ω c) = 0 := by
  have ht1 : ∑ b : Fin d, ∑ c : Fin d, f a b c • (dOmegaCE f ω b * φ c) =
      -(1 / 2 : ℚ) • ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        (∑ e : Fin d, f a e c * f e p q) • (ω p * ω q * φ c) := by
    simp only [dOmegaCE, smul_mul_assoc, Finset.sum_mul, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun e _ => ?_
    congr 1; ring
  have hjac : ∀ c p q, (∑ e : Fin d, f a e c * f e p q) =
      (∑ e : Fin d, (f a p e * f e q c - f a q e * f e p c)) := fun c p q => by
    have h0 := hf.2 a c p q
    have hrew : ∀ e, f a c e * f e p q + f a p e * f e q c + f a q e * f e c p =
        -(f a e c * f e p q) + (f a p e * f e q c - f a q e * f e p c) := fun e => by
      rw [hf.1 a c e, hf.1 e c p]; ring
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_neg_distrib] at h0
    linarith
  have h2_eq : -(∑ b : Fin d, ∑ c : Fin d, f a b c • (ω b * dPhi f φ ω c)) =
      ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        (∑ e : Fin d, f a p e * f e q c) • (ω p * ω q * φ c) := by
    simp only [dPhi, mul_neg, smul_neg, Finset.sum_neg_distrib, neg_neg,
      Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul, mul_assoc, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
  have hanti : ∑ c : Fin d, ∑ p : Fin d, ∑ q : Fin d,
      ((∑ e : Fin d, f a p e * f e q c) + ∑ e : Fin d, f a q e * f e p c) •
        (ω p * ω q * φ c) = 0 :=
    Finset.sum_eq_zero fun c _ => sum_skew fun p q => by
      rw [hg.2.2 p q, add_comm, neg_mul, smul_neg]
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_add_neg, ht1, h2_eq]
  simp_rw [hjac, Finset.sum_sub_distrib, sub_smul, Finset.sum_sub_distrib]
  simp only [add_smul, Finset.sum_add_distrib] at hanti
  linear_combination (norm := module) (1 / 2 : ℚ) • hanti

end OMA.P_mo_236981

open OMA.P_mo_236981 OMA.S_mo_236981 in
theorem OMA.solution : type_of% @OMA.S_mo_236981.main := by
  intro d f A _ _ φ ω M _ _ C η hf hg
  dsimp only
  refine ⟨fun a => by simp [dOmega, dOmegaCE], ?_, ?_,
    fun a => by rw [ce_phi_sq f φ ω hf hg a, neg_zero],
    fun a => by rw [ce_omega_sq f ω hf hg.2.2 a, smul_zero], ?_⟩
  · intro a
    have : ∀ b c, dOmega f φ ω b * φ c - ω b * dPhi f φ ω c =
        (dOmegaCE f ω b * φ c - ω b * dPhi f φ ω c) + φ b * φ c := fun b c => by
      simp only [dOmega, dOmegaCE, add_mul]; abel
    have h0 : ∑ b : Fin d, ∑ c : Fin d, f a b c • (φ b * φ c) = 0 :=
      sum_skew fun b c => by rw [hf.1 a b c, hg.1 b c, neg_smul]
    simp_rw [this, smul_add, Finset.sum_add_distrib, ce_phi_sq f φ ω hf hg a, h0,
      add_zero, neg_zero]
  · intro a
    have : ∀ b c, dOmega f φ ω b * ω c - ω b * dOmega f φ ω c =
        (dOmegaCE f ω b * ω c - ω b * dOmegaCE f ω c) + (φ b * ω c - ω b * φ c) := fun b c => by
      simp only [dOmega, dOmegaCE, add_mul, mul_add]; abel
    have hswap : ∑ b : Fin d, ∑ c : Fin d, f a b c • (φ b * ω c) =
        -(∑ b : Fin d, ∑ c : Fin d, f a b c • (ω b * φ c)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hg.2.1 b c, hf.1 a b c, neg_smul]
    simp_rw [this, smul_add, Finset.sum_add_distrib, ce_omega_sq f ω hf hg.2.2 a, zero_add]
    simp only [smul_sub, Finset.sum_sub_distrib, hswap, dPhi]
    module
  · rintro ⟨h1, h2, h3, h4, h5⟩
    simp only [LinearMap.ext_iff, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h1 h2 h3 h4 h5
    exact ⟨h1 η, fun a => by simp [h2, h1], fun a => by rw [h2]; abel,
      fun b c => by rw [h3, sub_self], fun b c => by rw [← h4]; abel, fun a b => h5 a b η⟩
