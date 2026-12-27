import OMAStatements.S_ferromagnetic_spin_ring_singlet_below_triplet

-- Reduction ferromagnetic-spin-ring-singlet-below-triplet.R1 of Is the lowest singlet below the lowest triplet in even ferromagnetic spin rings?
-- Credit: @PythonProgrammer77
-- Based on Conjecture 2.1 of Heson, Starr and Thornton, arXiv 2307.12773.
-- The transfer matrix 2L I - 2H counts walks with a choice of staying or swapping.
-- Its largest eigenvalue on each spin sector gives the lowest energy in that sector.
-- The power test below is an equivalence, including when the two levels coincide.
-- H1 computes the two traces by weight differences. H2 is purely a counting problem.

open Matrix OMA.S_ferromagnetic_spin_ring_singlet_below_triplet
open scoped InnerProductSpace

namespace OMA.R_ferromagnetic_spin_ring_singlet_below_triplet_R1

variable {L : ℕ}

lemma site_action (i : Fin L) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (v : (Fin L → Fin 2) → ℂ) (σ : Fin L → Fin 2) :
    (atSite i A *ᵥ v) σ = ∑ b, A (σ i) b * v (Function.update σ i b) := by
  have h (τ : Fin L → Fin 2) :
      atSite i A σ τ * v τ =
        ∑ b, if τ = Function.update σ i b then A (σ i) b * v τ else 0 := by
    simp only [atSite, Matrix.of_apply]
    split_ifs with he
    · have eq : τ = Function.update σ i (τ i) := by
        ext k
        by_cases hk : k = i
        · simp [hk]
        · simp [hk, he k hk]
      rw [Finset.sum_eq_single (τ i)]
      · rw [if_pos eq]
      · intro b _ hb
        exact if_neg (fun e => hb (by simpa using (congrFun e i).symm))
      · simp
    · rw [zero_mul, Finset.sum_eq_zero]
      intro b _
      refine if_neg fun e => he ?_
      intro k hk
      rw [e, Function.update_of_ne hk]
  change (∑ τ, atSite i A σ τ * v τ) = _
  simp_rw [h]
  rw [Finset.sum_comm]
  simp

lemma update_swap {i j : Fin L} (h : i ≠ j) (σ : Fin L → Fin 2) :
    Function.update (Function.update σ i (σ j)) j (σ i) = σ ∘ Equiv.swap i j := by
  ext k
  by_cases hi : k = i
  · simp [hi, h]
  by_cases hj : k = j
  · simp [hj]
  simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

set_option maxHeartbeats 800000 in
lemma bond_action {i j : Fin L} (h : i ≠ j)
    (v : (Fin L → Fin 2) → ℂ) (σ : Fin L → Fin 2) :
    (exchange 2 i j *ᵥ v) σ = 2⁻¹ * v (σ ∘ Equiv.swap i j) - 4⁻¹ * v σ := by
  rw [← update_swap h, exchange, add_mulVec, smul_mulVec, add_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mulVec_mulVec, site_action,
    Fin.sum_univ_two, Function.update_of_ne h.symm]
  generalize hx : σ i = a
  generalize hy : σ j = b
  fin_cases a <;> fin_cases b <;>
    norm_num [sz, sp, sm, diagonal_apply] <;>
    norm_num at hx hy <;>
    simp only [← hx, ← hy, Function.update_eq_self] <;>
    (try rw [hx.trans hy.symm, Function.update_eq_self]) <;> ring

lemma next_ne (hL : 2 ≤ L) (i : Fin L) : i ≠ finRotate L i := by
  cases L with
  | zero => omega
  | succ n =>
    by_cases e : i = Fin.last n
    · subst i
      rw [finRotate_last]
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · intro h
      have hh := congrArg Fin.val h
      rw [coe_finRotate_of_ne_last e] at hh
      omega

lemma bond_hermitian {i j : Fin L} (h : i ≠ j) : (exchange 2 i j).IsHermitian := by
  have he (σ τ : Fin L → Fin 2) :
      exchange 2 i j σ τ = 2⁻¹ * (if σ ∘ Equiv.swap i j = τ then 1 else 0) -
        4⁻¹ * (if σ = τ then 1 else 0) := by
    simpa only [mulVec_single_one, Matrix.col_apply, Pi.single_apply] using
      bond_action h (Pi.single τ 1) σ
  apply Matrix.ext
  intro σ τ
  have iff : τ ∘ Equiv.swap i j = σ ↔ σ ∘ Equiv.swap i j = τ := by
    constructor
    · rintro rfl
      ext x
      simp
    · rintro rfl
      ext x
      simp
  simp only [conjTranspose_apply, he, iff, (eq_comm : τ = σ ↔ σ = τ)]
  split_ifs <;> simp

lemma ring_hermitian (hL : 2 ≤ L) : (hamiltonian L).IsHermitian := by
  unfold Matrix.IsHermitian hamiltonian
  rw [conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    (bond_hermitian (next_ne hL i)).eq, star_inv₀, star_ofNat]

lemma total_equivariant (p : Equiv.Perm (Fin L)) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (v : (Fin L → Fin 2) → ℂ) (σ : Fin L → Fin 2) :
    ((∑ i, atSite i A) *ᵥ (fun τ => v (τ ∘ p))) σ =
      ((∑ i, atSite i A) *ᵥ v) (σ ∘ p) := by
  simp only [Matrix.sum_mulVec, Finset.sum_apply, site_action, Function.update_comp_equiv]
  exact Fintype.sum_equiv p.symm _ _ fun i => by simp

lemma bond_comm {i j : Fin L} (h : i ≠ j) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (exchange 2 i j) (∑ k, atSite k A) := by
  apply Matrix.mulVec_injective
  funext v
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hb : exchange 2 i j *ᵥ v =
      (2 : ℂ)⁻¹ • (fun σ => v (σ ∘ Equiv.swap i j)) - (4 : ℂ)⁻¹ • v :=
    funext (bond_action h v)
  rw [hb, mulVec_sub, mulVec_smul, mulVec_smul]
  ext σ
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, bond_action h, total_equivariant]

lemma ring_comm (hL : 2 ≤ L) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (hamiltonian L) (∑ k, atSite k A) := by
  unfold hamiltonian
  apply Commute.sum_left
  intro i _
  exact ((Commute.one_left _).smul_left _).sub_left (bond_comm (next_ne hL i) A)

lemma casimir_expand :
    totalSpinSq L 2 = (∑ i : Fin L, atSite i (sz 2)) * (∑ i, atSite i (sz 2)) +
      (2 : ℂ)⁻¹ • ((∑ i, atSite i (sp 2)) * (∑ i, atSite i (sm 2)) +
        (∑ i, atSite i (sm 2)) * (∑ i, atSite i (sp 2))) := by
  simp only [totalSpinSq, exchange, Finset.sum_add_distrib, ← Finset.smul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul]

lemma ring_comm_casimir (hL : 2 ≤ L) : Commute (hamiltonian L) (totalSpinSq L 2) := by
  rw [casimir_expand]
  exact ((ring_comm hL _).mul_right (ring_comm hL _)).add_right
    ((((ring_comm hL _).mul_right (ring_comm hL _)).add_right
      ((ring_comm hL _).mul_right (ring_comm hL _))).smul_right _)

lemma pair_invariant (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A 0 0 + A 1 1 = 0)
    (a b : Fin 2) :
    (∑ i : Fin 2, A a i * ((i.val : ℂ) - b.val)) +
    (∑ j : Fin 2, A b j * ((a.val : ℂ) - j.val)) = 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two] <;> first | linear_combination hA | linear_combination -hA

lemma pair_total (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A 0 0 + A 1 1 = 0)
    (v : (Fin L → Fin 2) → ℂ) :
    (∑ i : Fin (L + 2), atSite i A) *ᵥ
        (fun σ => ((σ 0).val - ((σ (Fin.succ 0)).val : ℂ)) *
          v (fun i => σ i.succ.succ)) =
      fun σ => ((σ 0).val - ((σ (Fin.succ 0)).val : ℂ)) *
        (((∑ i, atSite i A) *ᵥ v) (fun i => σ i.succ.succ)) := by
  funext σ
  have ht (i : Fin L) (b : Fin 2) :
      (fun j : Fin L => Function.update σ i.succ.succ b j.succ.succ) =
        Function.update (fun j : Fin L => σ j.succ.succ) i b := by
    funext j
    by_cases h : j = i
    · simp [h]
    · simp [h]
  rw [Matrix.sum_mulVec, Finset.sum_apply, Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  simp only [site_action, ht, Matrix.sum_mulVec, Finset.sum_apply]
  simp only [Function.update_apply, Fin.succ_inj, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _),
    ↓reduceIte]
  have h := congrArg (fun z => z * v (fun i => σ i.succ.succ))
    (pair_invariant A hA (σ 0) (σ (Fin.succ 0)))
  simp only [add_mul, Finset.sum_mul, mul_assoc, zero_mul] at h
  rw [h, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

lemma extend_pair {s : ℂ} (v : (Fin L → Fin 2) → ℂ) (hn : v ≠ 0)
    (hv : totalSpinSq L 2 *ᵥ v = s • v) :
    ∃ w : (Fin (L + 2) → Fin 2) → ℂ, w ≠ 0 ∧ totalSpinSq (L + 2) 2 *ᵥ w = s • w := by
  let lift : ((Fin L → Fin 2) → ℂ) → ((Fin (L+2) → Fin 2) → ℂ) :=
    fun x σ => ((σ 0).val - ((σ (Fin.succ 0)).val : ℂ)) * x (fun i => σ i.succ.succ)
  refine ⟨lift v, ?_, ?_⟩
  · intro h
    apply hn
    funext σ
    let τ : Fin (L+2) → Fin 2 := Fin.cons 1 (Fin.cons 0 σ)
    simpa [lift, τ] using congrFun h τ
  · have hz : (sz 2) 0 0 + (sz 2) 1 1 = 0 := by norm_num [sz]
    have hp : (sp 2) 0 0 + (sp 2) 1 1 = 0 := by norm_num [sp]
    have hm : (sm 2) 0 0 + (sm 2) 1 1 = 0 := by norm_num [sm, sp]
    have ht (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A 0 0 + A 1 1 = 0)
        (x : (Fin L → Fin 2) → ℂ) :
        (∑ i, atSite i A) *ᵥ lift x = lift ((∑ i, atSite i A) *ᵥ x) :=
      pair_total A hA x
    rw [casimir_expand] at hv ⊢
    simp only [add_mulVec, smul_mulVec, ← mulVec_mulVec, ht _ hz, ht _ hp, ht _ hm] at hv ⊢
    funext σ
    have h := congrFun hv (fun i => σ i.succ.succ)
    simp only [lift, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
    linear_combination ((σ 0).val - ((σ (Fin.succ 0)).val : ℂ)) * h

set_option maxHeartbeats 1200000 in
lemma two_triplet : ∃ v : (Fin 2 → Fin 2) → ℂ, v ≠ 0 ∧
    totalSpinSq 2 2 *ᵥ v = (2 : ℂ) • v := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · exact fun h => one_ne_zero (congrFun h (fun _ => 0))
  · funext σ
    rw [casimir_expand]
    simp only [Fin.sum_univ_two, add_mulVec, smul_mulVec, ← mulVec_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, site_action]
    norm_num [Function.update_apply, sz, sp, sm, diagonal_apply]
    generalize σ 0 = a
    generalize σ 1 = b
    fin_cases a <;> fin_cases b <;> norm_num

lemma spins_exist (hL : 2 ≤ L) (hE : Even L) (S : ℝ) (hs : S = 0 ∨ S = 1) :
    ∃ v : (Fin L → Fin 2) → ℂ, v ≠ 0 ∧
      totalSpinSq L 2 *ᵥ v = ((S * (S+1) : ℝ) : ℂ) • v := by
  obtain ⟨n, rfl⟩ := hE
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      rcases hs with rfl | rfl
      · norm_num
        have h0 : ∃ v : (Fin 0 → Fin 2) → ℂ, v ≠ 0 ∧ totalSpinSq 0 2 *ᵥ v = (0 : ℂ) • v :=
          ⟨fun _ => 1, fun h => one_ne_zero (congrFun h Fin.elim0), by simp [totalSpinSq]⟩
        obtain ⟨v, hn, hv⟩ := h0
        simpa using extend_pair v hn hv
      · simpa [one_add_one_eq_two] using two_triplet
    · rw [show n.succ + n.succ = (n+n)+2 by omega]
      obtain ⟨v, hn, hv⟩ := ih (by omega)
      exact extend_pair v hn hv

lemma min_symmetric {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] {T : E →ₗ[ℂ] E} (hs : T.IsSymmetric) :
    ∃ a : ℝ, (∃ w : E, w ≠ 0 ∧ T w = (a : ℂ) • w) ∧
      ∀ w : E, a * ‖w‖ ^ 2 ≤ (⟪T w, w⟫_ℂ).re := by
  let R : {x : E // x ≠ 0} → ℝ := fun x => (⟪T x, x.val⟫_ℂ).re / ‖x.val‖ ^ 2
  have he : Module.End.HasEigenvalue T ((⨅ x, R x : ℝ) : ℂ) :=
    hs.hasEigenvalue_iInf_of_finiteDimensional
  obtain ⟨x, hx⟩ := he.exists_hasEigenvector
  refine ⟨_, ⟨x, hx.2, Module.End.mem_eigenspace_iff.mp hx.1⟩, ?_⟩
  intro w
  by_cases hw : w = 0
  · simp [hw]
  have hb : BddBelow (Set.range R) := by
    refine ⟨-‖T.toContinuousLinearMap‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact (abs_le.mp (T.toContinuousLinearMap.rayleighQuotient_le_norm y.val)).1
  exact (le_div_iff₀ (by positivity : 0 < ‖w‖ ^ 2)).mp (ciInf_le hb ⟨w, hw⟩)

lemma min_sector (hL : 2 ≤ L) (hE : Even L) (S : ℝ) (hs : S = 0 ∨ S = 1) :
    ∃ a : ℝ, IsLeast (levelsOfSpin L S) a ∧
      ∀ v : (Fin L → Fin 2) → ℂ,
        totalSpinSq L 2 *ᵥ v = ((S * (S+1) : ℝ) : ℂ) • v →
        a * (v ⬝ᵥ star v).re ≤ (v ⬝ᵥ star (hamiltonian L *ᵥ v)).re := by
  let C := (totalSpinSq L 2).toEuclideanLin
  let H := (hamiltonian L).toEuclideanLin
  let s : ℂ := ((S * (S+1) : ℝ) : ℂ)
  let V := Module.End.eigenspace C s
  have mem (x : EuclideanSpace ℂ (Fin L → Fin 2)) :
      x ∈ V ↔ totalSpinSq L 2 *ᵥ x.ofLp = s • x.ofLp := by
    rw [Module.End.mem_eigenspace_iff]
    exact (WithLp.ofLp_injective 2).eq_iff.symm
  have inv : ∀ x ∈ V, H x ∈ V := by
    intro x hx
    rw [mem] at hx ⊢
    change totalSpinSq L 2 *ᵥ (hamiltonian L *ᵥ x.ofLp) = s • (hamiltonian L *ᵥ x.ofLp)
    rw [mulVec_mulVec, ← (ring_comm_casimir hL).eq, ← mulVec_mulVec, hx, mulVec_smul]
  have nz (v : (Fin L → Fin 2) → ℂ) (hv : v ≠ 0) (hc : totalSpinSq L 2 *ᵥ v = s • v) :
      (⟨WithLp.toLp 2 v, (mem _).mpr hc⟩ : V) ≠ 0 :=
    fun e => hv (congrArg (fun z : V => z.val.ofLp) e)
  have : Nontrivial V := by
    obtain ⟨v, hn, hc⟩ := spins_exist hL hE S hs
    exact ⟨_, 0, nz v hn hc⟩
  have hSym : H.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (ring_hermitian hL)
  obtain ⟨a, ⟨x, hn, he⟩, hmin⟩ := min_symmetric (hSym.restrict_invariant inv)
  have hbound (v : (Fin L → Fin 2) → ℂ) (hc : totalSpinSq L 2 *ᵥ v = s • v) :
      a * (v ⬝ᵥ star v).re ≤ (v ⬝ᵥ star (hamiltonian L *ᵥ v)).re := by
    let y : V := ⟨WithLp.toLp 2 v, (mem _).mpr hc⟩
    have hb := hmin y
    have hnrm : (v ⬝ᵥ star v).re = ‖y‖ ^ 2 := by
      change (y.val.ofLp ⬝ᵥ star y.val.ofLp).re = ‖y.val‖ ^ 2
      rw [← EuclideanSpace.inner_eq_star_dotProduct]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) y.val
    rw [hnrm]
    change a * ‖y‖ ^ 2 ≤ (⟪H y.val, y.val⟫_ℂ).re at hb
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hb
    exact hb
  refine ⟨a, ⟨⟨x.val.ofLp, ?_, ?_, (mem _).mp x.property⟩, ?_⟩, hbound⟩
  · exact fun h => hn (Subtype.ext (WithLp.ofLp_injective 2 h))
  · exact congrArg (fun z : V => z.val.ofLp) he
  · rintro b ⟨v, hv, hev, hc⟩
    let y : V := ⟨WithLp.toLp 2 v, (mem _).mpr hc⟩
    have hne : y ≠ 0 := nz v hv hc
    have hy : H.restrict inv y = (b : ℂ) • y :=
      Subtype.ext (WithLp.ofLp_injective 2 hev)
    have hb := hmin y
    rw [hy, inner_smul_left (𝕜 := ℂ) y y (b : ℂ), Complex.conj_ofReal, Complex.re_ofReal_mul] at hb
    have hid : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
    rw [hid] at hb
    exact le_of_mul_le_mul_right hb (by positivity)

lemma ring_action (hL : 2 ≤ L) (v : (Fin L → Fin 2) → ℂ) (σ : Fin L → Fin 2) :
    (hamiltonian L *ᵥ v) σ = ∑ i : Fin L, (v σ - v (σ ∘ Equiv.swap i (finRotate L i))) / 2 := by
  rw [hamiltonian, Matrix.sum_mulVec, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    bond_action (next_ne hL i)]
  ring

lemma level_cap (hL : 2 ≤ L) {S E : ℝ} (hE : E ∈ levelsOfSpin L S) : E ≤ L := by
  obtain ⟨v, hn, hv, _⟩ := hE
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun τ => ‖v τ‖)
    Finset.univ_nonempty
  have hp : 0 < ‖v σ‖ := by
    by_contra! h
    apply hn
    funext τ
    exact norm_le_zero_iff.mp ((hmax τ (Finset.mem_univ _)).trans h)
  apply le_of_mul_le_mul_right _ hp
  calc
    E * ‖v σ‖ ≤ |E| * ‖v σ‖ := mul_le_mul_of_nonneg_right (le_abs_self _) hp.le
    _ = ‖(hamiltonian L *ᵥ v) σ‖ := by rw [hv, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ _ : Fin L, ‖v σ‖ := by
      rw [ring_action hL]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro i _
      rw [norm_div, Complex.norm_two, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      apply (norm_sub_le _ _).trans
      linarith [hmax (σ ∘ Equiv.swap i (finRotate L i)) (Finset.mem_univ _)]
    _ = (L : ℝ) * ‖v σ‖ := by simp

lemma moment_expand {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hs : T.IsSymmetric)
    {n : ℕ} (hd : Module.finrank ℂ E = n) (k : ℕ) :
    (LinearMap.trace ℂ E ((((2 * L : ℂ) • (1 : Module.End ℂ E)) - (2 : ℂ) • T)^k)).re =
    ∑ i : Fin n, (2 * L - 2 * hs.eigenvalues hd i)^k := by
  let b := hs.eigenvectorBasis hd
  let A := ((2 * L : ℂ) • (1 : Module.End ℂ E)) - (2 : ℂ) • T
  rw [LinearMap.trace_eq_sum_inner _ b, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  let r : ℝ := 2 * L - 2 * hs.eigenvalues hd i
  have ha : A (b i) = (r : ℂ) • b i := by
    simp only [A, b, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      hs.apply_eigenvectorBasis hd, smul_smul, ← sub_smul, r]
    push_cast
    rfl
  have hak (m : ℕ) : (A ^ m) (b i) = ((r : ℂ)^m) • b i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, ha, smul_smul, pow_succ]
  change (⟪b i, (A ^ k) (b i)⟫_ℂ).re = r ^ k
  rw [hak, inner_smul_right (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  simp [← Complex.ofReal_pow]

lemma spectral_list (hL : 2 ≤ L) (S : ℝ) :
    let V := Module.End.eigenspace (totalSpinSq L 2).toEuclideanLin ((S * (S + 1) : ℝ) : ℂ)
    let T := V.orthogonalProjectionOnto.toLinearMap.comp
      ((hamiltonian L).toEuclideanLin.comp V.subtype)
    ∃ n : ℕ, ∃ e : Fin n → ℝ, Set.range e = levelsOfSpin L S ∧
      ∀ k : ℕ, (LinearMap.trace ℂ V ((((2 * L : ℂ) • (1 : Module.End ℂ V)) -
        (2 : ℂ) • T)^k)).re = ∑ i, (2 * L - 2 * e i)^k := by
  intro V T
  let H := (hamiltonian L).toEuclideanLin
  let s : ℂ := ((S * (S+1) : ℝ) : ℂ)
  have mem (x : EuclideanSpace ℂ (Fin L → Fin 2)) :
      x ∈ V ↔ totalSpinSq L 2 *ᵥ x.ofLp = s • x.ofLp := by
    rw [Module.End.mem_eigenspace_iff]
    exact (WithLp.ofLp_injective 2).eq_iff.symm
  have inv : ∀ x ∈ V, H x ∈ V := by
    intro x hx
    rw [mem] at hx ⊢
    change totalSpinSq L 2 *ᵥ (hamiltonian L *ᵥ x.ofLp) = s • (hamiltonian L *ᵥ x.ofLp)
    rw [mulVec_mulVec, ← (ring_comm_casimir hL).eq, ← mulVec_mulVec, hx, mulVec_smul]
  have eqT : T = H.restrict inv := by
    apply LinearMap.ext
    intro x
    exact V.orthogonalProjectionOnto_mem_subspace_eq_self (H.restrict inv x)
  rw [eqT]
  have hSym : H.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (ring_hermitian hL)
  have ht := hSym.restrict_invariant inv
  let n := Module.finrank ℂ V
  have hd : Module.finrank ℂ V = n := rfl
  refine ⟨n, ht.eigenvalues hd, ?_, moment_expand ht hd⟩
  ext a
  constructor
  · rintro ⟨i, rfl⟩
    let w := ht.eigenvectorBasis hd i
    have hn : w ≠ 0 := (ht.eigenvectorBasis hd).toBasis.ne_zero i
    exact ⟨w.val.ofLp, fun h => hn (Subtype.ext (WithLp.ofLp_injective 2 h)),
      congrArg (fun z : V => z.val.ofLp) (ht.apply_eigenvectorBasis hd i),
      (mem _).mp w.property⟩
  · rintro ⟨v, hv, he, hc⟩
    let w : V := ⟨WithLp.toLp 2 v, (mem _).mpr hc⟩
    have heig : Module.End.HasEigenvector (H.restrict inv) (a : ℂ) w :=
      ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext (WithLp.ofLp_injective 2 he)),
        fun h => hv (congrArg (fun z : V => z.val.ofLp) h)⟩
    obtain ⟨i, hi⟩ := ht.exists_eigenvalues_eq hd (Module.End.hasEigenvalue_of_hasEigenvector heig)
    exact ⟨i, Complex.ofReal_injective hi⟩

lemma moment_bounds (hL : 2 ≤ L) {S a : ℝ} (ha : IsLeast (levelsOfSpin L S) a) :
    let V := Module.End.eigenspace (totalSpinSq L 2).toEuclideanLin ((S * (S + 1) : ℝ) : ℂ)
    let T := V.orthogonalProjectionOnto.toLinearMap.comp
      ((hamiltonian L).toEuclideanLin.comp V.subtype)
    let m := fun k : ℕ => (LinearMap.trace ℂ V ((((2 * L : ℂ) • (1 : Module.End ℂ V)) -
        (2 : ℂ) • T)^k)).re
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, (2 * L - 2 * a)^k ≤ m k ∧
      m k ≤ D * (2 * L - 2 * a)^k ∧ m (2*k) ≤ m k * (2 * L - 2 * a)^k := by
  intro V T m
  obtain ⟨n, e, hE, htr⟩ := spectral_list hL S
  rw [← hE] at ha
  obtain ⟨i, hi⟩ := ha.1
  refine ⟨n, by exact_mod_cast i.pos, fun k => ?_⟩
  have hn (j : Fin n) : 0 ≤ 2 * (L : ℝ) - 2 * e j := by
    have h : e j ∈ levelsOfSpin L S := hE ▸ (Set.mem_range_self (f := e) j)
    linarith [level_cap hL h]
  have hb (j : Fin n) : (2 * (L : ℝ) - 2 * e j)^k ≤ (2 * (L : ℝ) - 2 * a)^k := by
    apply pow_le_pow_left₀ (hn j)
    linarith [ha.2 (Set.mem_range_self (f := e) j)]
  dsimp only [m]
  rw [htr, htr]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hi]
    exact Finset.single_le_sum (f := fun j => (2 * (L : ℝ) - 2 * e j)^k)
      (fun j _ => pow_nonneg (hn j) _) (Finset.mem_univ i)
  · simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hb j
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [two_mul k, pow_add]
    exact mul_le_mul_of_nonneg_left (hb j) (pow_nonneg (hn j) _)

lemma power_test {r s D F : ℝ} {u v : ℕ → ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hd : 0 < D) (hf : 0 < F)
    (hu : ∀ k : ℕ, r^k ≤ u k ∧ u k ≤ D * r^k ∧ u (2*k) ≤ u k * r^k)
    (hv : ∀ k : ℕ, s^k ≤ v k ∧ v k ≤ F * s^k ∧ v (2*k) ≤ v k * s^k) :
    s < r ↔ ∃ k : ℕ, u k * v k < u (2*k) := by
  constructor
  · intro h
    have hp := hs.trans_lt h
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : (0:ℝ) < 1 / (D * F))
      ((div_lt_one hp).mpr h)
    rw [div_pow, div_lt_div_iff₀ (pow_pos hp _) (mul_pos hd hf), one_mul] at hk
    refine ⟨k, ?_⟩
    calc
      u k * v k ≤ (D * r^k) * (F * s^k) :=
        mul_le_mul (hu k).2.1 (hv k).2.1 ((pow_nonneg hs _).trans (hv k).1) (by positivity)
      _ = r^k * (s^k * (D * F)) := by ring
      _ < r^k * r^k := mul_lt_mul_of_pos_left hk (pow_pos hp _)
      _ = r^(2*k) := by rw [two_mul, pow_add]
      _ ≤ u (2*k) := (hu _).1
  · rintro ⟨k, hk⟩
    by_contra! h
    exact hk.not_ge <| (hu k).2.2.trans <| mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hr h k).trans (hv k).1) ((pow_nonneg hr k).trans (hu k).1)

theorem ordering_iff_trace (hL : 2 ≤ L) (hE : Even L) :
    let V := fun S : ℝ =>
      Module.End.eigenspace (totalSpinSq L 2).toEuclideanLin ((S * (S + 1) : ℝ) : ℂ)
    let T := fun S : ℝ => (V S).orthogonalProjectionOnto.toLinearMap.comp
      ((hamiltonian L).toEuclideanLin.comp (V S).subtype)
    let m := fun (S : ℝ) (k : ℕ) => (LinearMap.trace ℂ (V S)
      (((2 * L : ℂ) • (1 : Module.End ℂ (V S)) - (2 : ℂ) • T S)^k)).re
    (∃ a b : ℝ, IsLeast (levelsOfSpin L 0) a ∧ IsLeast (levelsOfSpin L 1) b ∧ a < b) ↔
      ∃ k : ℕ, m 0 k * m 1 k < m 0 (2*k) := by
  intro V T m
  obtain ⟨a, ha, _⟩ := min_sector hL hE 0 (.inl rfl)
  obtain ⟨b, hb, _⟩ := min_sector hL hE 1 (.inr rfl)
  obtain ⟨D, hd, hu⟩ := moment_bounds hL ha
  obtain ⟨F, hf, hv⟩ := moment_bounds hL hb
  have hra : 0 ≤ 2 * (L : ℝ) - 2 * a := by linarith [level_cap hL ha.1]
  have hrb : 0 ≤ 2 * (L : ℝ) - 2 * b := by linarith [level_cap hL hb.1]
  rw [← power_test (u := m 0) (v := m 1) hra hrb hd hf hu hv]
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    rw [ha.unique hx, hb.unique hy]
    linarith
  · exact fun h => ⟨a, b, ha, hb, by linarith⟩


/-- On a fixed spin sector, the shift of the Hamiltonian has a trace determined by
two consecutive Hamming weights. The factor counts the magnetic substates. -/
def H1 : Prop := ∀ L : ℕ, 6 ≤ L → Even L → ∀ S : ℕ, S ≤ 1 → ∀ k : ℕ,
  let V := Module.End.eigenspace (totalSpinSq L 2).toEuclideanLin
    (let r : ℝ := if S = 0 then 0 else 1
     ((r * (r+1) : ℝ) : ℂ))
  let T := V.orthogonalProjectionOnto.toLinearMap.comp
    ((hamiltonian L).toEuclideanLin.comp V.subtype)
  let A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℕ :=
    ∑ i : Fin L, (1 + Matrix.of (fun σ τ =>
      if σ ∘ Equiv.swap i (finRotate L i) = τ then 1 else 0))
  let W := fun r : ℕ => ∑ σ : Fin L → Fin 2,
    if ∑ i, (σ i).val = r then ((A^k) σ σ : ℝ) else 0
  (LinearMap.trace ℂ V (((2 * L : ℂ) • (1 : Module.End ℂ V) - (2 : ℂ) • T)^k)).re =
    (2 * S + 1 : ℝ) * (W (L / 2 - S) - W (L / 2 - S - 1))

/-- A closed walk chooses an edge and either keeps the two bits or swaps them.
Different choices that give the same new word count separately. -/
def H2 : Prop := ∀ L : ℕ, 6 ≤ L → Even L →
  let A : Matrix (Fin L → Fin 2) (Fin L → Fin 2) ℕ :=
    ∑ i : Fin L, (1 + Matrix.of (fun σ τ =>
      if σ ∘ Equiv.swap i (finRotate L i) = τ then 1 else 0))
  let W := fun k r : ℕ => ∑ σ : Fin L → Fin 2,
    if ∑ i, (σ i).val = r then ((A^k) σ σ : ℝ) else 0
  let d := fun k j : ℕ => W k (L / 2 - j) - W k (L / 2 - j - 1)
  ∃ k : ℕ, d k 0 * (3 * d k 1) < d (2*k) 0

theorem main : H1 → H2 → type_of% @OMA.S_ferromagnetic_spin_ring_singlet_below_triplet.main := by
  intro h₁ h₂ L hL he
  apply (ordering_iff_trace (by omega : 2 ≤ L) he).mpr
  obtain ⟨k, hk⟩ := h₂ L hL he
  refine ⟨k, ?_⟩
  have hs (n : ℕ) := h₁ L hL he 0 (by decide) n
  have ht := h₁ L hL he 1 (by decide) k
  apply lt_of_eq_of_lt (congrArg₂ (· * ·) (hs k) ht)
  apply lt_of_lt_of_eq _ (hs (2*k)).symm
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, one_mul, mul_one,
    show (2 : ℝ) + 1 = 3 by norm_num]
  exact hk

end OMA.R_ferromagnetic_spin_ring_singlet_below_triplet_R1
