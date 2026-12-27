import OMAReductions.R_ferromagnetic_spin_ring_singlet_below_triplet_R1

-- Credit: @PythonProgrammer77
-- Project the shifted Hamiltonian onto a Casimir eigenspace and take its trace.
-- The raising operator transports the trace across consecutive Hamming weights.
-- Only the two ends of a spin multiplet contribute jumps.

open Matrix OMA.S_ferromagnetic_spin_ring_singlet_below_triplet
open OMA.R_ferromagnetic_spin_ring_singlet_below_triplet_R1
namespace RingCounts

abbrev Bits (L : ℕ) := Fin L → Fin 2
abbrev Op (L : ℕ) := Matrix (Bits L) (Bits L) ℂ
noncomputable def up (L : ℕ) : Op L := ∑ i, atSite i (sp 2)
noncomputable def dn (L : ℕ) : Op L := ∑ i, atSite i (sm 2)
noncomputable def z (L : ℕ) : Op L := ∑ i, atSite i (sz 2)
noncomputable abbrev cas (L : ℕ) := totalSpinSq L 2
def wt {L : ℕ} (σ : Bits L) := ∑ i, (σ i).val
noncomputable def D (L r : ℕ) : Op L := diagonal (fun σ => if wt σ = r then 1 else 0)

variable {L : ℕ}

lemma zdiag : z L = diagonal (fun σ : Bits L => (L : ℂ)/2 - (wt σ : ℂ)) := by
  apply Matrix.mulVec_injective
  funext v σ
  have h (i : Fin L) : (atSite i (sz 2) *ᵥ v) σ = (1/2 - ((σ i).val : ℂ)) * v σ := by
    rw [site_action]
    simp only [sz, diagonal_apply, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Function.update_eq_self]
    ring
  rw [z, Matrix.sum_mulVec, Finset.sum_apply, mulVec_diagonal]
  simp only [h, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, wt, Nat.cast_sum]
  ring

lemma other_comm {i j : Fin L} (h : i ≠ j) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (atSite i A) (atSite j B) := by
  apply Matrix.mulVec_injective
  funext v σ
  simp only [← mulVec_mulVec, site_action, Function.update_of_ne h, Function.update_of_ne h.symm,
    Function.update_comm h, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma same_commutator (i : Fin L) (A B C : Matrix (Fin 2) (Fin 2) ℂ)
    (h : A * B - B * A = C) :
    atSite i A * atSite i B - atSite i B * atSite i A = atSite i C := by
  subst C
  apply Matrix.mulVec_injective
  funext v σ
  simp only [sub_mulVec, Pi.sub_apply, ← mulVec_mulVec, site_action, Function.update_self,
    Function.update_idem, Matrix.sub_apply, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  congr 1 <;> rw [Finset.sum_comm]

lemma sum_commutator (A B C : Matrix (Fin 2) (Fin 2) ℂ) (h : A * B - B * A = C) :
    (∑ i : Fin L, atSite i A) * (∑ i, atSite i B) -
      (∑ i, atSite i B) * (∑ i, atSite i A) = ∑ i, atSite i C := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i hi]
  · exact same_commutator i A B C h
  · intro j _ hn
    exact sub_eq_zero.mpr (other_comm hn.symm A B).eq

lemma zu : z L * up L - up L * z L = up L := by
  apply sum_commutator
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sp, sz, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]

lemma ud : up L * dn L - dn L * up L = (2 : ℂ) • z L := by
  have h : sp 2 * sm 2 - sm 2 * sp 2 = (2 : ℂ) • sz 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sp, sm, sz, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
  rw [up, dn, sum_commutator _ _ _ h, z, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ext σ τ
  simp [atSite]

lemma cas_dn : cas L = dn L * up L + z L * z L + z L := by
  rw [cas, casimir_expand]
  change z L * z L + (2:ℂ)⁻¹ • (up L * dn L + dn L * up L) = _
  rw [sub_eq_iff_eq_add.mp ud]
  module

lemma cas_up : cas L = up L * dn L + z L * z L - z L := by
  rw [cas_dn, sub_eq_iff_eq_add.mp ud]
  module

lemma cas_comm_up : Commute (cas L) (up L) := by
  change cas L * up L = up L * cas L
  conv_lhs => rw [cas_up]
  conv_rhs => rw [cas_dn]
  have h := sub_eq_iff_eq_add.mp (zu (L := L))
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_assoc, h]
  noncomm_ring
  rw [← Matrix.mul_assoc (z L) (up L), h]
  noncomm_ring

lemma cas_sym : (cas L).IsHermitian := by
  have h : (up L)ᴴ = dn L := by
    rw [up, dn, conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro i _
    ext σ τ
    have : (∀ k, k ≠ i → τ k = σ k) ↔ (∀ k, k ≠ i → σ k = τ k) :=
      ⟨fun he k hk => (he k hk).symm, fun he k hk => (he k hk).symm⟩
    simp only [atSite, sm, conjTranspose_apply, Matrix.of_apply, this]
    split_ifs <;> simp
  have hz : (z L)ᴴ = z L := by
    rw [zdiag]
    ext σ τ
    by_cases he : σ = τ
    · simp [he]
    · simp [he, Ne.symm he]
  rw [Matrix.IsHermitian, cas_dn, ← h]
  simp only [conjTranspose_add, conjTranspose_mul, hz, conjTranspose_conjTranspose]

lemma cross (r : ℕ) : up L * D L (r+1) = D L r * up L := by
  ext σ τ
  rw [D, D, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hx : up L σ τ = 0
  · simp [hx]
  have h := congrArg (fun A : Op L => A σ τ) (zu (L := L))
  simp only [zdiag, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  have hw : wt τ = wt σ + 1 := by
    have h' : ((wt τ : ℂ) - (wt σ : ℂ) - 1) * up L σ τ = 0 := by linear_combination h
    have h'' : (wt τ : ℂ) = (wt σ : ℂ) + 1 :=
      sub_eq_iff_eq_add.mp ((sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hx))) |>.trans (add_comm _ _)
    exact_mod_cast h''
  simp [hw, mul_ite, ite_mul]

lemma d_z (r : ℕ) : D L r * z L = ((L : ℂ)/2 - r) • D L r := by
  rw [D, zdiag, diagonal_mul_diagonal]
  ext σ τ
  by_cases he : σ = τ
  · subst τ
    by_cases hw : wt σ = r <;> simp [hw]
  · simp [he]

-- Cyclicity cancels the two ladder products in the adjacent weight traces.
lemma edge_identity (r : ℕ) (B : Op L) (hc : Commute (up L) B) :
    (D L (r+1) * cas L * B).trace - (D L r * cas L * B).trace =
    (((L : ℂ)/2 - r) * ((L : ℂ)/2 - r - 1)) *
      ((D L (r+1) * B).trace - (D L r * B).trace) := by
  have h : (D L (r+1) * (dn L * up L) * B).trace = (D L r * (up L * dn L) * B).trace := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (up L), hc.eq, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, cross,
      Matrix.mul_assoc (D L r) (up L)]
  conv_lhs =>
    lhs
    rw [cas_dn]
  conv_lhs =>
    rhs
    rw [cas_up]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    ← Matrix.mul_assoc, d_z, Matrix.smul_mul, trace_add, trace_sub, trace_smul,
    smul_eq_mul, Nat.cast_add, Nat.cast_one] at h ⊢
  linear_combination h

end RingCounts

open Matrix OMA.S_ferromagnetic_spin_ring_singlet_below_triplet
open OMA.R_ferromagnetic_spin_ring_singlet_below_triplet_R1

namespace RingCounts
variable {L : ℕ}

-- Finite spectral interpolation for the inverse away from the zero eigenspace.
lemma partial_inverse {F U : Op L} (h : Commute U F) (s : Finset ℂ) :
    ∃ R : Op L, Commute U R ∧ Commute F R ∧
      ∀ μ ∈ s, ∀ v : Bits L → ℂ, F *ᵥ v = μ • v →
        (F * (1 - R * F)) *ᵥ v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Commute.zero_right _, Commute.zero_right _, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨R, hu, hf, hg⟩ := ih
    let Q := 1 - R * F
    have u : Commute U Q := (Commute.one_right _).sub_right (hu.mul_right h)
    have f : Commute F Q := (Commute.one_right _).sub_right (hf.mul_right (Commute.refl _))
    refine ⟨R + x⁻¹ • Q, hu.add_right (u.smul_right _), hf.add_right (f.smul_right _), ?_⟩
    intro μ hμ v hv
    have id : 1 - (R + x⁻¹ • Q) * F = Q - x⁻¹ • (Q * F) := by
      rw [Matrix.add_mul, Matrix.smul_mul, ← sub_sub]
    rw [id, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, sub_mulVec,
      smul_mulVec, ← mulVec_mulVec _ (F * Q), hv, mulVec_smul, smul_smul]
    rcases Finset.mem_insert.mp hμ with rfl | hμ
    · by_cases hz : μ = 0
      · rw [f.eq, ← mulVec_mulVec, hv, hz]
        simp
      · rw [inv_mul_cancel₀ hz, one_smul, sub_self]
    · have he : (F * Q) *ᵥ v = 0 := hg μ hμ v hv
      rw [he, smul_zero, sub_zero]

lemma projector (c : ℝ) :
    ∃ R Q : Op L, Commute (up L) R ∧ Commute (up L) Q ∧
      Commute (cas L) R ∧ Q = 1 - R * (cas L - (c : ℂ) • 1) ∧
      cas L * Q = (c : ℂ) • Q := by
  let F : Op L := cas L - (c : ℂ) • 1
  have hF : F.IsHermitian := by
    simp [F, Matrix.IsHermitian, (cas_sym (L := L)).eq]
  have hu : Commute (up L) F := cas_comm_up.symm.sub_right ((Commute.one_right _).smul_right _)
  obtain ⟨R, hr, hfr, hz⟩ := partial_inverse hu
    (Finset.univ.image (fun i => (hF.eigenvalues i : ℂ)))
  let Q := 1 - R * F
  have hcr : Commute (cas L) R := by
    rw [show cas L = F + (c : ℂ) • 1 by simp [F]]
    exact hfr.add_left ((Commute.one_left _).smul_left _)
  refine ⟨R, Q, hr, (Commute.one_right _).sub_right (hr.mul_right hu), hcr, rfl, ?_⟩
  have eq : F * Q = 0 := by
    apply Matrix.toEuclideanLin.injective
    rw [map_zero]
    apply hF.eigenvectorBasis.toBasis.ext
    intro i
    have he : F *ᵥ (hF.eigenvectorBasis i).ofLp =
        (hF.eigenvalues i : ℂ) • (hF.eigenvectorBasis i).ofLp := by
      simpa [Complex.coe_smul] using hF.mulVec_eigenvectorBasis i
    exact WithLp.ofLp_injective 2 (hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _ he)
  simpa only [F, Matrix.sub_mul, Matrix.smul_mul, one_mul, sub_eq_zero] using eq

noncomputable abbrev lin (L : ℕ) :=
  Matrix.toLinAlgEquiv (PiLp.basisFun 2 ℂ (Bits L))

lemma lin_eq (M : Op L) : lin L M = M.toEuclideanLin := by
  change _ = Matrix.toLpLin 2 2 M
  rw [Matrix.toLpLin_eq_toLin]
  rfl

lemma tr_lin (M : Op L) :
    LinearMap.trace ℂ (EuclideanSpace ℂ (Bits L)) (lin L M) = M.trace :=
  M.trace_toLin_eq (PiLp.basisFun 2 ℂ (Bits L))

noncomputable abbrev shift (L : ℕ) : Op L :=
  (2 * L : ℂ) • (1 : Op L) - (2 : ℂ) • hamiltonian L

lemma sector_trace (hL : 2 ≤ L) (c : ℂ) (k : ℕ) {Q R : Op L}
    (hQ : Q = 1 - R * (cas L - c • 1)) (he : cas L * Q = c • Q) :
    let V := Module.End.eigenspace (totalSpinSq L 2).toEuclideanLin c
    let T := V.orthogonalProjectionOnto.toLinearMap.comp
      ((hamiltonian L).toEuclideanLin.comp V.subtype)
    LinearMap.trace ℂ V (((2 * L : ℂ) • (1 : Module.End ℂ V) - (2 : ℂ) • T)^k) =
      (Q * shift L ^ k).trace := by
  intro V T
  have mem (v : EuclideanSpace ℂ (Bits L)) : v ∈ V ↔ lin L (cas L) v = c • v := by
    rw [lin_eq, Module.End.mem_eigenspace_iff]
  have inv (x : V) : lin L (hamiltonian L) x ∈ V := by
    rw [mem, ← Module.End.mul_apply, ← map_mul, ← (ring_comm_casimir hL).eq, map_mul,
      Module.End.mul_apply, (mem _).mp x.property, map_smul]
  have cod (x : EuclideanSpace ℂ (Bits L)) : lin L Q x ∈ V := by
    rw [mem, ← Module.End.mul_apply, ← map_mul, he, map_smul, LinearMap.smul_apply]
  let q := (lin L Q).codRestrict V cod
  have fix (x : V) : q x = x := by
    apply Subtype.ext
    change lin L Q x.val = x.val
    rw [hQ, map_sub, map_one, map_mul, map_sub, map_smul, map_one, LinearMap.sub_apply,
      Module.End.one_apply, Module.End.mul_apply, LinearMap.sub_apply, (mem _).mp x.property,
      LinearMap.smul_apply, Module.End.one_apply, sub_self, map_zero, sub_zero]
  have t (x : V) : (T x).val = lin L (hamiltonian L) x.val := by
    let y : V := ⟨_, inv x⟩
    have ty : T x = y := by
      change V.orthogonalProjectionOnto ((hamiltonian L).toEuclideanLin x.val) = y
      rw [← lin_eq]
      exact V.orthogonalProjectionOnto_mem_subspace_eq_self y
    rw [ty]
  let B := (2 * L : ℂ) • (1 : Module.End ℂ V) - (2 : ℂ) • T
  have step (x : V) : lin L (shift L) x.val = (B x).val := by
    simp only [shift, B, map_sub, map_smul, map_one, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_sub, Submodule.coe_smul_of_tower, t]
  have it (x : V) (n : ℕ) : lin L (shift L ^ n) x.val = ((B ^ n) x).val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, step, pow_succ', Module.End.mul_apply]
  let f := q.comp (lin L (shift L ^ k))
  rw [← tr_lin, map_mul]
  change _ = LinearMap.trace ℂ _ (V.subtype.comp f)
  rw [LinearMap.trace_comp_comm']
  congr 1
  apply LinearMap.ext
  intro x
  change (B ^ k) x = q (lin L (shift L ^ k) x.val)
  rw [it, fix]

end RingCounts

open Matrix OMA.S_ferromagnetic_spin_ring_singlet_below_triplet
open OMA.R_ferromagnetic_spin_ring_singlet_below_triplet_R1
namespace RingCounts
variable {L : ℕ}

lemma wt_le (σ : Bits L) : wt σ ≤ L := by
  have h (i : Fin L) (_ : i ∈ Finset.univ) : (σ i).val ≤ 1 := by omega
  simpa [wt] using Finset.sum_le_card_nsmul Finset.univ (fun i => (σ i).val) 1 h

lemma wt_partition : ∑ r ∈ Finset.range (L+1), D L r = 1 := by
  ext σ τ
  rw [Matrix.sum_apply]
  by_cases h : σ = τ
  · subst τ
    simp [D, Finset.sum_ite_eq, Nat.lt_succ_of_le (wt_le σ)]
  · simp [D, h]

lemma wt_end : D L (L+1) = 0 := by
  ext σ τ
  have h : wt σ ≠ L+1 := by have := wt_le σ; omega
  simp [D, diagonal_apply, h]

lemma up_zero : up L * D L 0 = 0 := by
  ext σ τ
  rw [D, Matrix.mul_diagonal]
  by_cases he : wt τ = 0
  · have h := congrArg (fun A : Op L => A σ τ) (zu (L := L))
    simp only [zdiag, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      he, Nat.cast_zero] at h
    have hh : ((wt σ : ℂ) + 1) * up L σ τ = 0 := by linear_combination -h
    have hn : (wt σ : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (wt σ))
    simp [(mul_eq_zero.mp hh).resolve_left hn]
  · simp [he]

noncomputable def weightTrace (B : Op L) (r : ℕ) := (D L r * B).trace

lemma initial_zero (B : Op L) {c : ℂ} (hc : cas L * B = c • B)
    (hp : Commute (up L) B) (hl : (L : ℂ)/2 * ((L : ℂ)/2 + 1) ≠ c) :
    weightTrace B 0 = 0 := by
  have hb : (D L 0 * (dn L * up L) * B).trace = 0 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (up L), hp.eq, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, up_zero]
    simp
  have hh : (D L 0 * cas L * B).trace = c * weightTrace B 0 := by
    rw [Matrix.mul_assoc, hc, Matrix.mul_smul, trace_smul]
    rfl
  rw [cas_dn, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    trace_add, trace_add, hb, ← Matrix.mul_assoc (D L 0) (z L), d_z, Matrix.smul_mul, d_z,
    Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul] at hh
  simp only [weightTrace, smul_eq_mul, Nat.cast_zero] at hh ⊢
  apply (mul_eq_zero.mp (show ((L : ℂ)/2 * ((L : ℂ)/2 + 1) - c) *
    (D L 0 * B).trace = 0 from by linear_combination hh)).resolve_left (sub_ne_zero.mpr hl)

lemma same_band (B : Op L) (hB : Commute (up L) B) {c : ℂ} (hc : cas L * B = c • B)
    (r : ℕ) (h : ((L : ℂ)/2 - r) * ((L : ℂ)/2 - r - 1) ≠ c) :
    weightTrace B (r+1) = weightTrace B r := by
  have he := edge_identity r B hB
  rw [Matrix.mul_assoc, Matrix.mul_assoc (D L r) (cas L), hc, Matrix.mul_smul, Matrix.mul_smul,
    trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (((L : ℂ)/2 - r) * ((L : ℂ)/2 - r - 1) - c) *
    (weightTrace B (r+1) - weightTrace B r) = 0 from by
      unfold weightTrace
      linear_combination -he)).resolve_left (sub_ne_zero.mpr h)

lemma two_jumps {g : ℕ → ℂ} {a b N : ℕ} (hab : a < b) (hb : b < N)
    (h0 : g 0 = 0) (hN : g N = 0)
    (hs : ∀ i : ℕ, i ≠ a → i ≠ b → g (i+1) = g i) :
    (∑ r ∈ Finset.range N, g r) = ((b - a : ℕ) : ℂ) * (g (a+1) - g a) := by
  have flat (i j : ℕ) (hij : i ≤ j) (ha : a < i ∨ j ≤ a) (hb' : b < i ∨ j ≤ b) :
      g j = g i := by
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hj ih => rw [hs j (by omega) (by omega), ih (by omega) (by omega)]
  have ga : g a = 0 := (flat 0 a (by omega) (by omega) (by omega)).trans h0
  rw [ga, sub_zero]
  calc
    _ = ∑ r ∈ Finset.range N, if r ∈ Finset.Ioc a b then g (a+1) else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Finset.mem_range] at hr
      by_cases h : r ∈ Finset.Ioc a b
      · rw [if_pos h]
        rw [Finset.mem_Ioc] at h
        exact flat _ _ (by omega) (by omega) (by omega)
      · rw [if_neg h]
        rw [Finset.mem_Ioc] at h
        by_cases h' : r ≤ a
        · exact (flat 0 r (by omega) (by omega) (by omega)).trans h0
        · exact (flat r N (by omega) (by omega) (by omega)).symm.trans hN
    _ = _ := by
      have h : Finset.Ioc a b ⊆ Finset.range N := by
        intro r hr
        rw [Finset.mem_Ioc] at hr
        rw [Finset.mem_range]
        omega
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr h]
      simp

end RingCounts

open Matrix OMA.S_ferromagnetic_spin_ring_singlet_below_triplet
open OMA.R_ferromagnetic_spin_ring_singlet_below_triplet_R1
namespace RingCounts
variable {L : ℕ}

lemma jump_transfer (B R Q : Op L) (hu : Commute (up L) B)
    (hr : Commute (up L) R) (hcr : Commute (cas L) R)
    (a : ℕ) (c : ℂ) (hc : ((L : ℂ)/2 - a) * ((L : ℂ)/2 - a - 1) = c)
    (hq : Q = 1 - R * (cas L - c • 1)) :
    weightTrace (Q * B) (a+1) - weightTrace (Q * B) a =
      weightTrace B (a+1) - weightTrace B a := by
  have h := edge_identity a (R*B) (hr.mul_right hu)
  rw [hc] at h
  have e : Q * B = B - (cas L * (R * B) - c • (R * B)) := by
    rw [hq, Matrix.sub_mul, one_mul, Matrix.mul_sub, Matrix.mul_smul, mul_one, Matrix.sub_mul,
      ← hcr.eq, Matrix.mul_assoc, Matrix.smul_mul]
  rw [e]
  simp only [weightTrace, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul,
    ← Matrix.mul_assoc] at h ⊢
  linear_combination -h

-- The only possible jumps in these traces are at the two ends of the band.
lemma cas_trace {n s : ℕ} (hl : L = n+n) (hs : s < n)
    (B : Op L) (hu : Commute (up L) B)
    (c : ℂ) (hc : c = s * ((s:ℂ) + 1))
    (he : cas L * B = c • B) :
    B.trace = (2 * s + 1 : ℂ) *
      (weightTrace B (n-s) - weightTrace B (n-s-1)) := by
  have hL : (L : ℂ)/2 = n := by rw [hl, Nat.cast_add]; ring
  have h0 : (L : ℂ)/2 * ((L : ℂ)/2 + 1) ≠ c := by
    rw [hL, hc]
    have hh : s * (s+1) < n * (n+1) :=
      Nat.mul_lt_mul_of_lt_of_le hs (by omega) (by omega)
    exact_mod_cast (ne_of_gt hh)
  let g := weightTrace B
  have hend : g (L+1) = 0 := by simp [g, weightTrace, wt_end]
  have hedges (i : ℕ) (hi : i ≠ n-s-1) (hj : i ≠ n+s) : g (i+1) = g i := by
    apply same_band B hu he
    rw [hL, hc]
    intro h
    have hz : ((n : ℂ) - i - 1 - s) * ((n : ℂ) - i + s) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hz with hx | hx
    · have hn : (n : ℂ) = i + 1 + (s : ℂ) := by linear_combination hx
      have hn' : n = i + 1 + s := by exact_mod_cast hn
      omega
    · have hn : (i : ℂ) = n + (s : ℂ) := by linear_combination -hx
      exact hj (by exact_mod_cast hn)
  have h := two_jumps (a := n-s-1) (b := n+s) (by omega) (by omega)
    (initial_zero B he hu h0) hend hedges
  rw [show n-s-1+1 = n-s by omega, show n+s-(n-s-1) = 2*s+1 by omega,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  unfold weightTrace at h
  rw [← Matrix.trace_sum, ← Finset.sum_mul, wt_partition, one_mul] at h
  exact h

lemma spin_as_weights (hl : 2 ≤ L) {n s : ℕ} (hn : L = n+n) (hs : s < n) (k : ℕ)
    (a : ℝ) (ha : a = (s : ℝ) * ((s : ℝ) + 1)) :
    let V := Module.End.eigenspace (totalSpinSq L 2).toEuclideanLin (a : ℂ)
    let T := V.orthogonalProjectionOnto.toLinearMap.comp
      ((hamiltonian L).toEuclideanLin.comp V.subtype)
    LinearMap.trace ℂ V (((2 * L : ℂ) • (1 : Module.End ℂ V) - (2 : ℂ) • T)^k) =
      (2 * s + 1 : ℂ) * (weightTrace (shift L ^ k) (n-s) - weightTrace (shift L ^ k) (n-s-1)) := by
  intro V T
  obtain ⟨R, Q, hr, hq, hcr, he, hc⟩ := projector (L := L) a
  have hau : Commute (up L) (shift L ^ k) :=
    (((Commute.one_right _).smul_right _).sub_right
      ((ring_comm hl (sp 2)).symm.smul_right _)).pow_right _
  have heq : cas L * (Q * shift L ^ k) = (a : ℂ) • (Q * shift L ^ k) := by
    rw [← Matrix.mul_assoc, hc, Matrix.smul_mul]
  have hac : (a : ℂ) = s * ((s:ℂ) + 1) := by rw [ha]; push_cast; rfl
  have hj : ((L : ℂ)/2 - ((n-s-1 : ℕ) : ℂ)) * ((L : ℂ)/2 - ((n-s-1 : ℕ) : ℂ) - 1) = a := by
    rw [hac, hn, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n-s), Nat.cast_sub hs.le, Nat.cast_one]
    ring
  have h := jump_transfer _ R Q hau hr hcr _ _ hj he
  rw [show n-s-1+1 = n-s by omega] at h
  rw [sector_trace hl _ k he hc, cas_trace hn hs _ (hq.mul_right hau) _ hac heq, h]

end RingCounts

open Matrix OMA.S_ferromagnetic_spin_ring_singlet_below_triplet
open OMA.R_ferromagnetic_spin_ring_singlet_below_triplet_R1
namespace RingCounts

variable {L : ℕ}

def walk (L : ℕ) : Matrix (Bits L) (Bits L) ℕ :=
  ∑ i : Fin L, (1 + Matrix.of (fun σ τ =>
    if σ ∘ Equiv.swap i (finRotate L i) = τ then 1 else 0))

lemma transfer (hl : 2 ≤ L) : shift L = (Nat.castRingHom ℂ).mapMatrix (walk L) := by
  ext σ τ
  have h := ring_action hl (Pi.single τ 1) σ
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [walk, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply]
  have he (x : ℕ) : (Nat.castRingHom ℂ) x = (x : ℂ) := rfl
  rw [he]
  simp only [shift, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Matrix.add_apply, Matrix.of_apply,
    Nat.cast_sum, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_mul]
  linear_combination -2 * h

-- The shift is a sum of identity and adjacent bit swaps. Count both choices.
lemma wt_count (hl : 2 ≤ L) (k r : ℕ) :
    (weightTrace (shift L ^ k) r).re =
      ∑ σ : Bits L, if wt σ = r then ((walk L ^ k) σ σ : ℝ) else 0 := by
  rw [weightTrace, D, transfer hl, ← map_pow, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hw : wt σ = r <;> simp [Matrix.diagonal_mul, hw]

theorem spin_identity : H1 := by
  intro L hl he S hs k V T A W
  have hh : L = L/2 + L/2 := by
    obtain ⟨m, hm⟩ := he
    omega
  let a : ℝ := let r : ℝ := if S = 0 then 0 else 1
               r * (r+1)
  have ha : a = (S:ℝ) * (S+1) := by unfold a; interval_cases S <;> norm_num
  have hc := spin_as_weights (by omega : 2 ≤ L) hh (by omega : S < L/2) k a ha
  have hr : ((2 * S + 1 : ℝ) : ℂ) = (2 * S + 1 : ℂ) := by push_cast; rfl
  rw [← hr] at hc
  apply_fun Complex.re at hc
  rw [Complex.re_ofReal_mul, Complex.sub_re, wt_count (by omega), wt_count (by omega)] at hc
  exact hc

end RingCounts

theorem OMA.solution : OMA.R_ferromagnetic_spin_ring_singlet_below_triplet_R1.H1 := by
  exact RingCounts.spin_identity
