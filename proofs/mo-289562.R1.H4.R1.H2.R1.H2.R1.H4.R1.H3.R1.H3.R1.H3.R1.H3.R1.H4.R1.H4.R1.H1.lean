import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1`
(McConnell-Robson Theorem 7.9.18 / 7.5.6(iii), strongly `ℤ`-graded ring global dimension bound):
If `T = Rᵐᵒᵖ` admits a strong `ℤ`-grading `A : ℤ → AddSubgroup T` (`1 ∈ A 1 · A (-1)` and
`1 ∈ A (-1) · A 1`) with `leftGlobalDim (A 0) ≤ d`, then:
1. For every `j : ℤ`, `1 ∈ A j · A (-j)` and `A j` is a direct summand of a finite free left
   `(A 0)`-module, so `T = ⨁_{j : ℤ} A j` is projective as a left `(A 0)`-module.
2. For every left `T`-module `M`, the induced module `IndMod A M := ℤ →₀ M` (with homogeneous
   `t_i ∈ A i` acting by `t_i • single j m = single (i + j) (t_i • m)`) satisfies the adjunction
   property: if `M|_{A 0}` is projective over `A 0`, then `IndMod A M` is projective over `T`.
3. By induction on `k`, `HasProjectiveDimensionLE (M|_{A 0}) k` implies
   `HasProjectiveDimensionLE (IndMod A M) k`.
4. The telescoping short exact sequence `0 → IndMod A M —α→ IndMod A M —ε→ M → 0` (where
   `α(single j m) = single j m - single (j - 1) m` and `ε(f) = ∑ j, f j`) yields
   `HasProjectiveDimensionLE M (d + 1)`, hence `projDim T (T ⧸ J) ≤ d + 1 < ⊤`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

lemma hasProjectiveDimensionLE_iff_projDim_le (R : Type) [Ring R]
    (M : ModuleCat.{0} R) (n : ℕ) :
    HasProjectiveDimensionLE M n ↔ projDim R M ≤ (n : ℕ∞) := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  constructor
  · intro hM
    unfold projDim
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hlt
    have hk : n + 1 ≤ k := by
      have : ¬ (k ≤ n) := fun h => hlt (Nat.cast_le.mpr h)
      omega
    have hsub : Subsingleton (Ext.{0} M N k) :=
      HasProjectiveDimensionLT.subsingleton M (n + 1) k hk N
    exact not_subsingleton_iff_nontrivial.mpr hnt hsub
  · intro hle
    refine HasProjectiveDimensionLT.mk fun i hi Y e => ?_
    by_contra he
    have hnt : Nontrivial (Ext.{0} M Y i) := ⟨⟨e, 0, he⟩⟩
    have hi_le : (i : ℕ∞) ≤ projDim R M :=
      le_iSup_of_le Y (le_iSup_of_le i (le_iSup_of_le hnt le_rfl))
    have : (i : ℕ∞) ≤ (n : ℕ∞) := hi_le.trans hle
    have : i ≤ n := Nat.cast_le.mp this
    omega

lemma hasProjectiveDimensionLE_of_leftGlobalDim_le (R : Type) [Ring R] (d : ℕ)
    (hgd : leftGlobalDim R ≤ (d : ℕ∞)) (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE M d := by
  rw [hasProjectiveDimensionLE_iff_projDim_le]
  exact (le_iSup (projDim R) M).trans hgd

section StrongZGraded

open Classical

variable {T : Type} [Ring T]

/-- Inclusion of the degree-0 subring `A 0` into `T`. -/
def incl0 (A : ℤ → AddSubgroup T) [GradedRing A] : A 0 →+* T where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma decompose_sum (A : ℤ → AddSubgroup T) [GradedRing A] (t : T) :
    ∑ i ∈ (DirectSum.decompose A t).support, ((DirectSum.decompose A t i : A i) : T) = t := by
  have hcoe : DirectSum.coeAddMonoidHom A (DirectSum.decompose A t) = t :=
    DirectSum.Decomposition.left_inv t
  conv_rhs => rw [← hcoe, DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]

/-- Strong `ℤ`-grading yields `1 ∈ A j · A (-j)` for every `j : ℤ`. -/
lemma exists_strong_decomp (A : ℤ → AddSubgroup T) [GradedRing A]
    (hpos : ∃ (m : ℕ) (u v : Fin m → T),
      (∀ i, u i ∈ A 1) ∧ (∀ i, v i ∈ A (-1)) ∧ ∑ i, u i * v i = 1)
    (hneg : ∃ (m : ℕ) (w z : Fin m → T),
      (∀ i, w i ∈ A (-1)) ∧ (∀ i, z i ∈ A 1) ∧ ∑ i, w i * z i = 1)
    (j : ℤ) :
    ∃ (m : ℕ) (a b : Fin m → T),
      (∀ i, a i ∈ A j) ∧ (∀ i, b i ∈ A (-j)) ∧ ∑ i, a i * b i = 1 := by
  have hstep : ∀ {k l : ℤ},
      (∃ (m₁ : ℕ) (a₁ b₁ : Fin m₁ → T),
        (∀ i, a₁ i ∈ A k) ∧ (∀ i, b₁ i ∈ A (-k)) ∧ ∑ i, a₁ i * b₁ i = 1) →
      (∃ (m₂ : ℕ) (a₂ b₂ : Fin m₂ → T),
        (∀ i, a₂ i ∈ A l) ∧ (∀ i, b₂ i ∈ A (-l)) ∧ ∑ i, a₂ i * b₂ i = 1) →
      ∃ (m : ℕ) (a b : Fin m → T),
        (∀ i, a i ∈ A (k + l)) ∧ (∀ i, b i ∈ A (-(k + l))) ∧ ∑ i, a i * b i = 1 := by
    rintro k l ⟨m₁, a₁, b₁, ha₁, hb₁, hs₁⟩ ⟨m₂, a₂, b₂, ha₂, hb₂, hs₂⟩
    let e := finProdFinEquiv (m := m₁) (n := m₂)
    refine ⟨m₁ * m₂, fun p => a₁ (e.symm p).1 * a₂ (e.symm p).2,
      fun p => b₂ (e.symm p).2 * b₁ (e.symm p).1, ?_, ?_, ?_⟩
    · intro p
      exact SetLike.GradedMul.mul_mem (ha₁ _) (ha₂ _)
    · intro p
      have hmem := SetLike.GradedMul.mul_mem (hb₂ (e.symm p).2) (hb₁ (e.symm p).1)
      have heq : -l + -k = -(k + l) := by omega
      rwa [heq] at hmem
    · rw [← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      calc ∑ x : Fin m₁, ∑ y : Fin m₂, (a₁ x * a₂ y) * (b₂ y * b₁ x)
          = ∑ x : Fin m₁, a₁ x * (∑ y : Fin m₂, a₂ y * b₂ y) * b₁ x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => by simp only [mul_assoc]
        _ = ∑ x : Fin m₁, a₁ x * 1 * b₁ x := by simp [hs₂]
        _ = 1 := by simp [hs₁]
  induction j using Int.induction_on with
  | zero =>
    refine ⟨1, fun _ => 1, fun _ => 1, ?_, ?_, by simp⟩
    · intro _; exact SetLike.GradedOne.one_mem
    · intro _; simpa using (SetLike.GradedOne.one_mem (A := A))
  | succ n ih => exact hstep ih hpos
  | pred n ih =>
    have h := hstep ih hneg
    simpa [sub_eq_add_neg] using h

/-- `T` is projective as a left `A 0`-module (direct sum of the projective pieces `A j`). -/
lemma projective_ring_over_deg0 (A : ℤ → AddSubgroup T) [GradedRing A]
    (hpos : ∃ (m : ℕ) (u v : Fin m → T),
      (∀ i, u i ∈ A 1) ∧ (∀ i, v i ∈ A (-1)) ∧ ∑ i, u i * v i = 1)
    (hneg : ∃ (m : ℕ) (w z : Fin m → T),
      (∀ i, w i ∈ A (-1)) ∧ (∀ i, z i ∈ A 1) ∧ ∑ i, w i * z i = 1) :
    Projective ((ModuleCat.restrictScalars.{0} (incl0 A)).obj (ModuleCat.of T T)) := by
  let R₀ := A 0
  let M₀ : ModuleCat.{0} R₀ := (ModuleCat.restrictScalars.{0} (incl0 A)).obj (ModuleCat.of T T)
  have hcomp_proj : ∀ j : ℤ,
      ∃ (m : ℕ) (s : A j →ₗ[ℤ] (Fin m → R₀)) (r : (Fin m → R₀) →ₗ[ℤ] A j),
        (∀ (c : R₀) (x : A j) (i : Fin m), s ⟨c.1 * x.1, by
            have h := SetLike.GradedMul.mul_mem c.2 x.2; rwa [zero_add] at h⟩ i = c * s x i) ∧
        (∀ (c : R₀) (f : Fin m → R₀), (r (c • f)).1 = c.1 * (r f).1) ∧
        (∀ x : A j, r (s x) = x) := by
    intro j
    rcases exists_strong_decomp A hpos hneg (-j) with ⟨m, b, a, hb, ha, hsum⟩
    have ha' : ∀ i, a i ∈ A j := fun i => by simpa using ha i
    refine ⟨m,
      { toFun := fun x i => ⟨x.1 * b i, by
          have h := SetLike.GradedMul.mul_mem x.2 (hb i); rwa [add_neg_cancel] at h⟩
        map_add' := fun x y => by ext i; exact add_mul x.1 y.1 (b i)
        map_smul' := fun n x => by
          ext i
          change (n • x.1) * b i = n • (x.1 * b i)
          exact smul_mul_assoc n x.1 (b i) },
      { toFun := fun f => ⟨∑ i : Fin m, (f i).1 * a i,
          AddSubgroup.sum_mem _ fun i _ => by
            have h := SetLike.GradedMul.mul_mem (f i).2 (ha' i)
            rwa [zero_add] at h⟩
        map_add' := fun f g => Subtype.ext (by
          change ∑ i : Fin m, ((f i).1 + (g i).1) * a i =
            (∑ i : Fin m, (f i).1 * a i) + (∑ i : Fin m, (g i).1 * a i)
          simp_rw [add_mul]
          exact Finset.sum_add_distrib)
        map_smul' := fun n f => Subtype.ext (by
          change ∑ i : Fin m, (n • (f i).1) * a i = n • ∑ i : Fin m, (f i).1 * a i
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => smul_mul_assoc n (f i).1 (a i)) },
      ?_, ?_, ?_⟩
    · intro c x i
      apply Subtype.ext
      exact mul_assoc c.1 x.1 (b i)
    · intro c f
      change ∑ i : Fin m, (c.1 * (f i).1) * a i = c.1 * ∑ i : Fin m, (f i).1 * a i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    · intro x
      apply Subtype.ext
      change ∑ i : Fin m, (x.1 * b i) * a i = x.1
      calc ∑ i : Fin m, (x.1 * b i) * a i
          = x.1 * ∑ i : Fin m, b i * a i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
        _ = x.1 * 1 := by rw [hsum]
        _ = x.1 := mul_one _
  choose m s r hs_smul hr_smul hrs using hcomp_proj
  let ι := Σ j : ℤ, Fin (m j)
  have hPfree : Projective (ModuleCat.of R₀ (ι →₀ R₀)) :=
    ModuleCat.projective_of_free (Finsupp.basisSingleOne)
  let secT : M₀ →ₗ[R₀] (ι →₀ R₀) :=
    { toFun := fun t =>
        (DirectSum.decompose A t).sum fun j x =>
          ∑ i : Fin (m j), Finsupp.single ⟨j, i⟩ (s j x i)
      map_add' := fun t₁ t₂ => by
        let u₁ : T := t₁
        let u₂ : T := t₂
        have hdecomp : DirectSum.decompose A (u₁ + u₂) =
            DirectSum.decompose A u₁ + DirectSum.decompose A u₂ :=
          DirectSum.decompose_add A u₁ u₂
        change (DirectSum.decompose A (u₁ + u₂)).sum _ = _
        rw [hdecomp]
        let f : ∀ j : ℤ, A j →+ (ι →₀ R₀) := fun j =>
          { toFun := fun x => ∑ i : Fin (m j), Finsupp.single ⟨j, i⟩ (s j x i)
            map_zero' := by simp
            map_add' := fun x y => by
              simp only [map_add, Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib] }
        exact DFinsupp.sum_add_index (fun j => (f j).map_zero) (fun j x y => (f j).map_add x y)
      map_smul' := fun c t => by
        simp only [RingHom.id_apply]
        have hmul : ∀ j : ℤ, ∀ x : A j,
            DirectSum.decompose A (c.1 * x.1) =
              DirectSum.of (fun k => A k) j ⟨c.1 * x.1, by
                have h := SetLike.GradedMul.mul_mem c.2 x.2; rwa [zero_add] at h⟩ :=
          fun j x => DirectSum.decompose_of_mem A _
        let t₀ : T := t
        change (DirectSum.decompose A (c.1 * t₀)).sum _ = c • ((DirectSum.decompose A t₀).sum _)
        have ht : t₀ = ∑ j ∈ (DirectSum.decompose A t₀).support,
            ((DirectSum.decompose A t₀ j : A j) : T) := (decompose_sum A t₀).symm
        conv_lhs => rw [ht, Finset.mul_sum]
        have hdec_sum : ∀ (S : Finset ℤ) (g : ℤ → T),
            DirectSum.decompose A (∑ j ∈ S, g j) = ∑ j ∈ S, DirectSum.decompose A (g j) := by
          intro S g
          induction S using Finset.induction with
          | empty => simp [DirectSum.decompose_zero]
          | insert a S ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.decompose_add, ih]
        rw [hdec_sum]
        have hsum_f : ∀ (g : ℤ → DirectSum ℤ (fun j => A j)) (S : Finset ℤ),
            (∑ j ∈ S, g j).sum (fun j x => ∑ i : Fin (m j), Finsupp.single (⟨j, i⟩ : ι) (s j x i)) =
              ∑ j ∈ S, (g j).sum (fun k x => ∑ i : Fin (m k), Finsupp.single (⟨k, i⟩ : ι) (s k x i)) := by
          intro g S
          induction S using Finset.induction with
          | empty =>
            rw [Finset.sum_empty, Finset.sum_empty]
            exact DFinsupp.sum_zero_index
          | insert a S ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
            let f : ∀ j : ℤ, A j →+ (ι →₀ R₀) := fun j =>
              { toFun := fun x => ∑ i : Fin (m j), Finsupp.single ⟨j, i⟩ (s j x i)
                map_zero' := by simp
                map_add' := fun x y => by
                  simp only [map_add, Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib] }
            exact DFinsupp.sum_add_index (fun j => (f j).map_zero) (fun j x y => (f j).map_add x y)
        rw [hsum_f]
        rw [DFinsupp.sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hmul j (DirectSum.decompose A t₀ j)]
        change (DFinsupp.single (β := fun k => A k) j _).sum _ = _
        rw [DFinsupp.sum_single_index (by simp)]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs_smul j c (DirectSum.decompose A t₀ j) i, Finsupp.smul_single, smul_eq_mul] }
  let retT : (ι →₀ R₀) →ₗ[R₀] M₀ :=
    { toFun := fun f => f.sum fun p c => (r p.1 (Pi.single p.2 c)).1
      map_add' := fun f g =>
        Finsupp.sum_add_index'
          (fun p => by
            change (r p.1 (Pi.single p.2 (0 : R₀))).1 = 0
            rw [Pi.single_zero, map_zero]; rfl)
          (fun p c₁ c₂ => by
            change (r p.1 (Pi.single p.2 (c₁ + c₂))).1 =
              (r p.1 (Pi.single p.2 c₁)).1 + (r p.1 (Pi.single p.2 c₂)).1
            rw [Pi.single_add, map_add]; rfl)
      map_smul' := fun d f => by
        simp only [RingHom.id_apply]
        change (d • f).sum (fun p c => (r p.1 (Pi.single p.2 c)).1) =
          d.1 * (f.sum fun p c => (r p.1 (Pi.single p.2 c)).1)
        rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        rw [Finset.sum_subset Finsupp.support_smul]
        · refine Finset.sum_congr rfl fun p _ => ?_
          have hps : Pi.single p.2 ((d • f) p) = d • Pi.single p.2 (f p) := by
            ext i; by_cases h : i = p.2 <;> simp [h]
          rw [hps, hr_smul]
        · intro p _ hp
          rw [Finsupp.notMem_support_iff] at hp
          rw [hp, Pi.single_zero, map_zero]; rfl }
  have hcomp : retT.comp secT = LinearMap.id := by
    apply LinearMap.ext; intro t
    let t₀ : T := t
    change retT ((DirectSum.decompose A t₀).sum fun j x =>
      ∑ i : Fin (m j), Finsupp.single ⟨j, i⟩ (s j x i)) = t₀
    rw [DFinsupp.sum, map_sum]
    conv_rhs => rw [← decompose_sum A t₀]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    have hsingle : ∀ i : Fin (m j),
        retT (Finsupp.single (⟨j, i⟩ : ι) (s j (DirectSum.decompose A t₀ j) i)) =
          (r j (Pi.single i (s j (DirectSum.decompose A t₀ j) i))).1 := fun i => by
      change (Finsupp.single (⟨j, i⟩ : ι) (s j (DirectSum.decompose A t₀ j) i)).sum
        (fun (p : ι) (c : R₀) => (r p.1 (Pi.single p.2 c)).1) = _
      exact Finsupp.sum_single_index (by rw [Pi.single_zero, map_zero]; rfl)
    simp_rw [hsingle]
    change ∑ i : Fin (m j), (r j (Pi.single i (s j (DirectSum.decompose A t₀ j) i))).1 =
      (DirectSum.decompose A t₀ j).1
    have hsum_r : ∑ i : Fin (m j), (r j (Pi.single i (s j (DirectSum.decompose A t₀ j) i))).1 =
        (r j (∑ i : Fin (m j), Pi.single i (s j (DirectSum.decompose A t₀ j) i))).1 := by
      rw [map_sum]
      have hval : ∀ (S : Finset (Fin (m j))) (f : Fin (m j) → A j),
          (∑ i ∈ S, f i).1 = ∑ i ∈ S, (f i).1 := by
        intro S f
        induction S using Finset.induction with
        | empty => rfl
        | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg _ ih
      exact (hval _ _).symm
    rw [hsum_r]
    have hpi : ∑ i : Fin (m j), Pi.single i (s j (DirectSum.decompose A t₀ j) i) =
        s j (DirectSum.decompose A t₀ j) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hpi, hrs]
  let ret : Retract M₀ (ModuleCat.of R₀ (ι →₀ R₀)) :=
    { i := ModuleCat.ofHom (X := M₀) (Y := ModuleCat.of R₀ (ι →₀ R₀)) secT
      r := ModuleCat.ofHom (X := ModuleCat.of R₀ (ι →₀ R₀)) (Y := M₀) retT
      retract := by apply ModuleCat.hom_ext; exact hcomp }
  exact ret.projective

/-- Action of `t ∈ T` on `ℤ →₀ M` via the `ℤ`-grading `A`. -/
noncomputable def smulVal (A : ℤ → AddSubgroup T) [GradedRing A]
    {M : Type} [AddCommGroup M] [Module T M] (t : T) (f : ℤ →₀ M) :
    ℤ →₀ M :=
  (DirectSum.decompose A t).sum fun i a =>
    f.sum fun j m => Finsupp.single (i + j) (a.1 • m)

lemma smulVal_eq_sum (A : ℤ → AddSubgroup T) [GradedRing A]
    {M : Type} [AddCommGroup M] [Module T M] (t : T) (f : ℤ →₀ M) :
    smulVal A t f = ∑ i ∈ (DirectSum.decompose A t).support,
      f.sum fun j m => Finsupp.single (i + j) ((DirectSum.decompose A t i : A i).1 • m) :=
  rfl

lemma smulVal_single (A : ℤ → AddSubgroup T) [GradedRing A]
    {M : Type} [AddCommGroup M] [Module T M] {i : ℤ} {a : T} (ha : a ∈ A i)
    (j : ℤ) (m : M) :
    smulVal A a (Finsupp.single j m) = Finsupp.single (i + j) (a • m) := by
  unfold smulVal
  rw [DirectSum.decompose_of_mem A ha]
  change (DFinsupp.single (β := fun k => A k) i ⟨a, ha⟩).sum _ = _
  rw [DFinsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]

lemma smulVal_zero_right (A : ℤ → AddSubgroup T) [GradedRing A]
    {M : Type} [AddCommGroup M] [Module T M] (t : T) :
    smulVal A t (0 : ℤ →₀ M) = 0 := by
  unfold smulVal
  simp

lemma smulVal_add_right (A : ℤ → AddSubgroup T) [GradedRing A]
    {M : Type} [AddCommGroup M] [Module T M] (t : T) (f g : ℤ →₀ M) :
    smulVal A t (f + g) = smulVal A t f + smulVal A t g := by
  rw [smulVal_eq_sum, smulVal_eq_sum, smulVal_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finsupp.sum_add_index' (fun _ => by simp)
    (fun j m₁ m₂ => by simp [smul_add, Finsupp.single_add])

lemma smulVal_zero_left (A : ℤ → AddSubgroup T) [GradedRing A]
    {M : Type} [AddCommGroup M] [Module T M] (f : ℤ →₀ M) :
    smulVal A (0 : T) f = 0 := by
  unfold smulVal
  rw [DirectSum.decompose_zero]
  exact DFinsupp.sum_zero_index

lemma smulVal_add_left (A : ℤ → AddSubgroup T) [GradedRing A]
    {M : Type} [AddCommGroup M] [Module T M] (t₁ t₂ : T) (f : ℤ →₀ M) :
    smulVal A (t₁ + t₂) f = smulVal A t₁ f + smulVal A t₂ f := by
  unfold smulVal
  rw [DirectSum.decompose_add]
  refine DFinsupp.sum_add_index (fun _ => by simp) (fun i a b => ?_)
  rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change Finsupp.single (i + j) ((a.1 + b.1) • f j) = _
  rw [add_smul, Finsupp.single_add]

lemma smulVal_one (A : ℤ → AddSubgroup T) [GradedRing A]
    {M : Type} [AddCommGroup M] [Module T M] (f : ℤ →₀ M) :
    smulVal A (1 : T) f = f := by
  induction f using Finsupp.induction_linear with
  | zero => exact smulVal_zero_right A 1
  | add f₁ f₂ h₁ h₂ => rw [smulVal_add_right, h₁, h₂]
  | single j m =>
    rw [smulVal_single A (SetLike.GradedOne.one_mem (A := A)) j m, zero_add, one_smul]

lemma smulVal_mul (A : ℤ → AddSubgroup T) [GradedRing A]
    {M : Type} [AddCommGroup M] [Module T M] (t₁ t₂ : T) (f : ℤ →₀ M) :
    smulVal A (t₁ * t₂) f = smulVal A t₁ (smulVal A t₂ f) := by
  have hhom : ∀ {i₁ i₂ : ℤ} {a₁ a₂ : T}, a₁ ∈ A i₁ → a₂ ∈ A i₂ →
      ∀ g : ℤ →₀ M, smulVal A (a₁ * a₂) g = smulVal A a₁ (smulVal A a₂ g) := by
    intro i₁ i₂ a₁ a₂ ha₁ ha₂ g
    induction g using Finsupp.induction_linear with
    | zero => simp [smulVal_zero_right]
    | add g₁ g₂ h₁ h₂ => rw [smulVal_add_right, smulVal_add_right, smulVal_add_right, h₁, h₂]
    | single j m =>
      have hmul : a₁ * a₂ ∈ A (i₁ + i₂) := SetLike.GradedMul.mul_mem ha₁ ha₂
      rw [smulVal_single A hmul, smulVal_single A ha₂, smulVal_single A ha₁, add_assoc, mul_smul]
  have h1 : t₁ = ∑ i ∈ (DirectSum.decompose A t₁).support,
      ((DirectSum.decompose A t₁ i : A i) : T) := (decompose_sum A t₁).symm
  have h2 : t₂ = ∑ k ∈ (DirectSum.decompose A t₂).support,
      ((DirectSum.decompose A t₂ k : A k) : T) := (decompose_sum A t₂).symm
  have hsum_left : ∀ (S : Finset ℤ) (c : ℤ → T) (g : ℤ →₀ M),
      smulVal A (∑ i ∈ S, c i) g = ∑ i ∈ S, smulVal A (c i) g := by
    intro S c g
    classical
    induction S using Finset.induction with
    | empty => exact smulVal_zero_left A g
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, smulVal_add_left, ih]
  have hsum_right : ∀ (S : Finset ℤ) (c : T) (g : ℤ → ℤ →₀ M),
      smulVal A c (∑ i ∈ S, g i) = ∑ i ∈ S, smulVal A c (g i) := by
    intro S c g
    classical
    induction S using Finset.induction with
    | empty => exact smulVal_zero_right A c
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, smulVal_add_right, ih]
  conv_lhs => rw [h1, h2, Finset.sum_mul]
  rw [hsum_left]
  conv_rhs => rw [h1, h2, hsum_left]
  rw [hsum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, hsum_left, hsum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact hhom (DirectSum.decompose A t₁ i).2 (DirectSum.decompose A t₂ k).2 f

/-- The induced left `T`-module `IndMod A M := ℤ →₀ M`. -/
structure IndMod (A : ℤ → AddSubgroup T) [GradedRing A]
    (M : Type) [AddCommGroup M] [Module T M] where
  val : ℤ →₀ M

namespace IndMod

variable {A : ℤ → AddSubgroup T} [GradedRing A]

lemma ext {M : Type} [AddCommGroup M] [Module T M] {x y : IndMod A M}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

noncomputable instance instAddCommGroup (M : Type) [AddCommGroup M] [Module T M] :
    AddCommGroup (IndMod A M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := ext (sub_eq_add_neg _ _)
  add_assoc x y z := ext (add_assoc _ _ _)
  zero_add x := ext (zero_add _)
  add_zero x := ext (add_zero _)
  neg_add_cancel x := ext (neg_add_cancel _)
  add_comm x y := ext (add_comm _ _)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := ext (zero_nsmul _)
  nsmul_succ n x := ext (succ_nsmul _ _)
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := ext (zero_zsmul _)
  zsmul_succ' n x := ext (by
    change ((n.succ : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    push_cast
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := ext (by
    change Int.negSucc n • x.val = -(((n.succ : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])

noncomputable instance instModule (M : Type) [AddCommGroup M] [Module T M] :
    Module T (IndMod A M) where
  smul t x := ⟨smulVal A t x.val⟩
  one_smul x := ext (smulVal_one A x.val)
  mul_smul t₁ t₂ x := ext (smulVal_mul A t₁ t₂ x.val)
  smul_zero t := ext (smulVal_zero_right A t)
  smul_add t x y := ext (smulVal_add_right A t x.val y.val)
  add_smul t₁ t₂ x := ext (smulVal_add_left A t₁ t₂ x.val)
  zero_smul x := ext (smulVal_zero_left A x.val)

lemma smul_single {M : Type} [AddCommGroup M] [Module T M]
    {i : ℤ} {a : T} (ha : a ∈ A i) (j : ℤ) (m : M) :
    a • (⟨Finsupp.single j m⟩ : IndMod A M) = ⟨Finsupp.single (i + j) (a • m)⟩ :=
  ext (smulVal_single A ha j m)

/-- Functorial action of `f : M →ₗ[T] N` on `IndMod A`. -/
noncomputable def map {M N : Type} [AddCommGroup M] [Module T M] [AddCommGroup N] [Module T N]
    (f : M →ₗ[T] N) : IndMod A M →ₗ[T] IndMod A N where
  toFun x := ⟨Finsupp.mapRange.linearMap (α := ℤ) f x.val⟩
  map_add' x y := ext (map_add _ _ _)
  map_smul' t x := by
    apply ext
    simp only [RingHom.id_apply]
    change Finsupp.mapRange.linearMap (α := ℤ) f (smulVal A t x.val) =
      smulVal A t (Finsupp.mapRange.linearMap (α := ℤ) f x.val)
    rw [smulVal_eq_sum, smulVal_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum, Finsupp.sum, map_sum]
    have hmap_single : ∀ j m, Finsupp.mapRange.linearMap (α := ℤ) f
        (Finsupp.single (i + j) ((DirectSum.decompose A t i : A i).1 • m)) =
        Finsupp.single (i + j) ((DirectSum.decompose A t i : A i).1 • f m) := fun j m => by
      ext k
      simp [Finsupp.mapRange.linearMap_apply, Finsupp.single_apply, map_smul]
    have hsupp : (Finsupp.mapRange.linearMap (α := ℤ) f x.val).support ⊆ x.val.support := by
      intro j hj
      rw [Finsupp.mem_support_iff] at hj ⊢
      intro hx0
      apply hj
      simp [Finsupp.mapRange.linearMap_apply, hx0]
    rw [Finset.sum_subset hsupp]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [hmap_single j (x.val j)]
      simp [Finsupp.mapRange.linearMap_apply]
    · intro j _ hj
      rw [Finsupp.notMem_support_iff] at hj
      rw [hj, smul_zero, Finsupp.single_zero]

/-- Adjunction: if `M|_{A 0}` is projective over `A 0`, then `IndMod A M` is projective over `T`. -/
lemma projective_of_projective_restrict (A : ℤ → AddSubgroup T) [GradedRing A]
    (hpos : ∃ (m : ℕ) (u v : Fin m → T),
      (∀ i, u i ∈ A 1) ∧ (∀ i, v i ∈ A (-1)) ∧ ∑ i, u i * v i = 1)
    (hneg : ∃ (m : ℕ) (w z : Fin m → T),
      (∀ i, w i ∈ A (-1)) ∧ (∀ i, z i ∈ A 1) ∧ ∑ i, w i * z i = 1)
    (M : ModuleCat.{0} T)
    [hPM : Projective ((ModuleCat.restrictScalars.{0} (incl0 A)).obj M)] :
    Projective (ModuleCat.of T (IndMod A M)) := by
  refine ⟨fun {E Y} g e he => ?_⟩
  have he_surj : Function.Surjective e.hom := (ModuleCat.epi_iff_surjective e).mp he
  let R₀ := A 0
  let restrict := ModuleCat.restrictScalars.{0} (incl0 A)
  have he₀ : Epi (restrict.map e) := (ModuleCat.epi_iff_surjective _).mpr he_surj
  let g₀_lin : restrict.obj M →ₗ[A 0] restrict.obj Y :=
    { toFun := fun m => g.hom ⟨Finsupp.single (0 : ℤ) (m : M)⟩
      map_add' := fun m₁ m₂ => by
        have h : (⟨Finsupp.single (0 : ℤ) ((m₁ : M) + (m₂ : M))⟩ : IndMod A M) =
            ⟨Finsupp.single 0 (m₁ : M)⟩ + ⟨Finsupp.single 0 (m₂ : M)⟩ :=
          ext (Finsupp.single_add 0 (m₁ : M) (m₂ : M))
        change g.hom ⟨Finsupp.single 0 ((m₁ : M) + (m₂ : M))⟩ =
          g.hom ⟨Finsupp.single 0 (m₁ : M)⟩ + g.hom ⟨Finsupp.single 0 (m₂ : M)⟩
        rw [h, map_add]
      map_smul' := fun c m => by
        simp only [RingHom.id_apply]
        let m₀ : M := m
        have h : (⟨Finsupp.single (0 : ℤ) (c.1 • m₀)⟩ : IndMod A M) =
            c.1 • (⟨Finsupp.single 0 m₀⟩ : IndMod A M) := by
          rw [smul_single c.2 0 m₀, zero_add]
        change g.hom ⟨Finsupp.single 0 (c.1 • m₀)⟩ = c.1 • g.hom ⟨Finsupp.single 0 m₀⟩
        rw [h, map_smul] }
  let g₀ : restrict.obj M ⟶ restrict.obj Y :=
    ModuleCat.ofHom (X := restrict.obj M) (Y := restrict.obj Y) g₀_lin
  let ψm : restrict.obj M ⟶ restrict.obj E := Projective.factorThru g₀ (restrict.map e)
  have hψm : ψm ≫ restrict.map e = g₀ := Projective.factorThru_comp g₀ (restrict.map e)
  let ψ : M →+ E :=
    { toFun := fun m => ψm.hom m
      map_zero' := map_zero ψm.hom
      map_add' := fun m₁ m₂ => map_add ψm.hom m₁ m₂ }
  have hψ_comp : ∀ m : M, e.hom (ψ m) = g.hom ⟨Finsupp.single 0 m⟩ := fun m =>
    DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hψm) m
  have hψ_smul : ∀ (c : R₀) (m : M), ψ (c.1 • m) = c.1 • ψ m := fun c m =>
    map_smul ψm.hom c m
  have hdec := exists_strong_decomp A hpos hneg
  choose degm dega degb hdega hdegb hdegsum using hdec
  let φ_deg : ∀ j : ℤ, M →+ E := fun j =>
    { toFun := fun m => ∑ k : Fin (degm j), dega j k • ψ (degb j k • m)
      map_zero' := by simp
      map_add' := fun m₁ m₂ => by
        simp only [smul_add, map_add, Finset.sum_add_distrib] }
  let φ : IndMod A M →ₗ[T] E :=
    { toFun := fun x => x.val.sum fun j m => φ_deg j m
      map_add' := fun x y =>
        Finsupp.sum_add_index' (fun j => (φ_deg j).map_zero)
          (fun j m₁ m₂ => (φ_deg j).map_add m₁ m₂)
      map_smul' := fun t x => by
        simp only [RingHom.id_apply]
        have hhom_single : ∀ {i : ℤ} {a : T} (ha : a ∈ A i) (j : ℤ) (m : M),
            φ_deg (i + j) (a • m) = a • φ_deg j m := by
          intro i a ha j m
          change ∑ k : Fin (degm (i + j)), dega (i + j) k • ψ (degb (i + j) k • (a • m)) =
            a • ∑ l : Fin (degm j), dega j l • ψ (degb j l • m)
          calc ∑ k : Fin (degm (i + j)), dega (i + j) k • ψ (degb (i + j) k • (a • m))
              = ∑ k : Fin (degm (i + j)), dega (i + j) k •
                  ψ (((degb (i + j) k * a) * (∑ l : Fin (degm j), dega j l * degb j l)) • m) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [hdegsum j, mul_one, mul_smul]
            _ = ∑ k : Fin (degm (i + j)), ∑ l : Fin (degm j),
                  dega (i + j) k • ψ (((degb (i + j) k * a * dega j l) * degb j l) • m) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.mul_sum, Finset.sum_smul, map_sum, Finset.smul_sum]
                refine Finset.sum_congr rfl fun l _ => by simp only [mul_assoc]
            _ = ∑ k : Fin (degm (i + j)), ∑ l : Fin (degm j),
                  (dega (i + j) k * (degb (i + j) k * a * dega j l)) • ψ (degb j l • m) := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
                have hc_mem : degb (i + j) k * a * dega j l ∈ A 0 := by
                  have h1 := SetLike.GradedMul.mul_mem (hdegb (i + j) k) ha
                  have h2 := SetLike.GradedMul.mul_mem h1 (hdega j l)
                  have hidx : -(i + j) + i + j = 0 := by omega
                  rwa [hidx] at h2
                rw [mul_smul, hψ_smul ⟨_, hc_mem⟩ (degb j l • m), smul_smul]
            _ = ∑ l : Fin (degm j),
                  ((∑ k : Fin (degm (i + j)), dega (i + j) k * degb (i + j) k) * a * dega j l) •
                    ψ (degb j l • m) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => ?_
                rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_smul]
                refine Finset.sum_congr rfl fun k _ => by simp [mul_assoc]
            _ = a • ∑ l : Fin (degm j), dega j l • ψ (degb j l • m) := by
                rw [hdegsum (i + j), one_mul, Finset.smul_sum]
                refine Finset.sum_congr rfl fun l _ => by rw [mul_smul]
        have hsum_phi : ∀ (S : Finset ℤ) (h : ℤ → ℤ →₀ M),
            (∑ i ∈ S, h i).sum (fun j m => φ_deg j m) =
              ∑ i ∈ S, (h i).sum (fun j m => φ_deg j m) := by
          intro S h
          classical
          induction S using Finset.induction with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
            exact Finsupp.sum_add_index' (fun j => (φ_deg j).map_zero)
              (fun j m₁ m₂ => (φ_deg j).map_add m₁ m₂)
        change (smulVal A t x.val).sum (fun j m => φ_deg j m) =
          t • (x.val.sum fun j m => φ_deg j m)
        rw [smulVal_eq_sum, hsum_phi]
        conv_rhs => rw [← decompose_sum A t, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (∑ j ∈ x.val.support,
            Finsupp.single (i + j) ((DirectSum.decompose A t i : A i).1 • x.val j)).sum
          (fun j m => φ_deg j m) =
          (DirectSum.decompose A t i : A i).1 • ∑ j ∈ x.val.support, φ_deg j (x.val j)
        rw [hsum_phi, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finsupp.sum_single_index (h := fun j' m' => φ_deg j' m') (φ_deg _).map_zero]
        exact hhom_single (DirectSum.decompose A t i).2 j (x.val j) }
  refine ⟨ModuleCat.ofHom φ, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext; rintro ⟨f⟩
  induction f using Finsupp.induction_linear with
  | zero =>
    have h0 : (⟨0⟩ : IndMod A M) = 0 := rfl
    rw [h0, map_zero, map_zero]
  | add f₁ f₂ h₁ h₂ =>
    have hadd : (⟨f₁ + f₂⟩ : IndMod A M) = ⟨f₁⟩ + ⟨f₂⟩ := rfl
    rw [hadd, map_add, map_add]
    exact congrArg₂ (· + ·) h₁ h₂
  | single j m =>
    change e.hom (φ ⟨Finsupp.single j m⟩) = g.hom ⟨Finsupp.single j m⟩
    have hφ_single : φ ⟨Finsupp.single j m⟩ =
        ∑ k : Fin (degm j), dega j k • ψ (degb j k • m) := by
      change (Finsupp.single j m).sum (fun j' m' => φ_deg j' m') = φ_deg j m
      exact Finsupp.sum_single_index (φ_deg j).map_zero
    rw [hφ_single, map_sum e.hom]
    calc ∑ k : Fin (degm j), e.hom (dega j k • ψ (degb j k • m))
        = ∑ k : Fin (degm j), dega j k • g.hom ⟨Finsupp.single 0 (degb j k • m)⟩ := by
          refine Finset.sum_congr rfl fun k _ => by rw [map_smul, hψ_comp]
      _ = g.hom (∑ k : Fin (degm j), dega j k • (⟨Finsupp.single 0 (degb j k • m)⟩ : IndMod A M)) := by
          rw [map_sum g.hom]
          refine Finset.sum_congr rfl fun k _ => (map_smul g.hom _ _).symm
      _ = g.hom ⟨Finsupp.single j m⟩ := by
          congr 1
          apply ext
          have hval_sum : ∀ (S : Finset (Fin (degm j))) (h : Fin (degm j) → IndMod A M),
              (∑ k ∈ S, h k).val = ∑ k ∈ S, (h k).val := by
            intro S h
            classical
            induction S using Finset.induction with
            | empty => rfl
            | insert a S ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              exact congrArg ((h a).val + ·) ih
          rw [hval_sum]
          have hterm : ∀ k : Fin (degm j),
              (dega j k • (⟨Finsupp.single 0 (degb j k • m)⟩ : IndMod A M)).val =
                Finsupp.single j ((dega j k * degb j k) • m) := fun k => by
            rw [smul_single (hdega j k) 0 (degb j k • m), add_zero, mul_smul]
          simp_rw [hterm]
          have hsum_single : ∑ k : Fin (degm j), Finsupp.single j ((dega j k * degb j k) • m) =
              Finsupp.single j (∑ k : Fin (degm j), (dega j k * degb j k) • m) := by
            ext l
            simp [Finsupp.single_apply, Finset.sum_apply]
          rw [hsum_single, ← Finset.sum_smul, hdegsum j, one_smul]

/-- Telescoping map `α : IndMod A M →ₗ[T] IndMod A M`, `single j m ↦ single j m - single (j - 1) m`. -/
noncomputable def alphaMap (M : Type) [AddCommGroup M] [Module T M] : IndMod A M →ₗ[T] IndMod A M where
  toFun x := ⟨x.val.sum fun j m => Finsupp.single j m - Finsupp.single (j - 1) m⟩
  map_add' x y := ext (by
    change (x.val + y.val).sum (fun j m => Finsupp.single j m - Finsupp.single (j - 1) m) =
      (x.val.sum fun j m => Finsupp.single j m - Finsupp.single (j - 1) m) +
      (y.val.sum fun j m => Finsupp.single j m - Finsupp.single (j - 1) m)
    exact Finsupp.sum_add_index'
      (fun j => by rw [Finsupp.single_zero, Finsupp.single_zero, sub_self])
      (fun j m₁ m₂ => by rw [Finsupp.single_add, Finsupp.single_add]; abel))
  map_smul' t x := by
    apply ext
    simp only [RingHom.id_apply]
    change (smulVal A t x.val).sum (fun j m => Finsupp.single j m - Finsupp.single (j - 1) m) =
      smulVal A t (x.val.sum fun j m => Finsupp.single j m - Finsupp.single (j - 1) m)
    have hsum_a : ∀ (S : Finset ℤ) (h : ℤ → ℤ →₀ M),
        (∑ i ∈ S, h i).sum (fun j m => Finsupp.single j m - Finsupp.single (j - 1) m) =
          ∑ i ∈ S, (h i).sum (fun j m => Finsupp.single j m - Finsupp.single (j - 1) m) := by
      intro S h
      classical
      induction S using Finset.induction with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        exact Finsupp.sum_add_index'
          (fun j => by rw [Finsupp.single_zero, Finsupp.single_zero, sub_self])
          (fun j m₁ m₂ => by rw [Finsupp.single_add, Finsupp.single_add]; abel)
    have hsum_s : ∀ (S : Finset ℤ) (c : T) (h : ℤ → ℤ →₀ M),
        smulVal A c (∑ i ∈ S, h i) = ∑ i ∈ S, smulVal A c (h i) := by
      intro S c h
      classical
      induction S using Finset.induction with
      | empty => exact smulVal_zero_right A c
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, smulVal_add_right, ih]
    have hsum_l : ∀ (S : Finset ℤ) (c : ℤ → T) (g : ℤ →₀ M),
        smulVal A (∑ i ∈ S, c i) g = ∑ i ∈ S, smulVal A (c i) g := by
      intro S c g
      classical
      induction S using Finset.induction with
      | empty => exact smulVal_zero_left A g
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, smulVal_add_left, ih]
    have hsub_s : ∀ (c : T) (g₁ g₂ : ℤ →₀ M),
        smulVal A c (g₁ - g₂) = smulVal A c g₁ - smulVal A c g₂ := fun c g₁ g₂ => by
      have h := smulVal_add_right A c (g₁ - g₂) g₂
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    conv_rhs => rw [← decompose_sum A t, hsum_l]
    rw [smulVal_eq_sum, hsum_a]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ j ∈ x.val.support,
        Finsupp.single (i + j) ((DirectSum.decompose A t i : A i).1 • x.val j)).sum
      (fun j m => Finsupp.single j m - Finsupp.single (j - 1) m) =
      smulVal A (DirectSum.decompose A t i : A i).1
        (∑ j ∈ x.val.support, (Finsupp.single j (x.val j) - Finsupp.single (j - 1) (x.val j)))
    rw [hsum_a, hsum_s]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.sum_single_index (by rw [Finsupp.single_zero, Finsupp.single_zero, sub_self]),
      hsub_s, smulVal_single A (DirectSum.decompose A t i).2 j (x.val j),
      smulVal_single A (DirectSum.decompose A t i).2 (j - 1) (x.val j)]
    have hidx : i + j - 1 = i + (j - 1) := by omega
    rw [hidx]

/-- Augmentation map `ε : IndMod A M →ₗ[T] M`, `f ↦ ∑ j, f j`. -/
noncomputable def epsMap (M : Type) [AddCommGroup M] [Module T M] : IndMod A M →ₗ[T] M where
  toFun x := x.val.sum fun _ m => m
  map_add' x y := Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  map_smul' t x := by
    simp only [RingHom.id_apply]
    change (smulVal A t x.val).sum (fun _ m => m) = t • (x.val.sum fun _ m => m)
    have hsum_e : ∀ (S : Finset ℤ) (h : ℤ → ℤ →₀ M),
        (∑ i ∈ S, h i).sum (fun _ m => m) = ∑ i ∈ S, (h i).sum (fun _ m => m) := by
      intro S h
      classical
      induction S using Finset.induction with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    rw [smulVal_eq_sum, hsum_e]
    conv_rhs => rw [← decompose_sum A t, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (∑ j ∈ x.val.support,
        Finsupp.single (i + j) ((DirectSum.decompose A t i : A i).1 • x.val j)).sum
      (fun _ m => m) =
      (DirectSum.decompose A t i : A i).1 • ∑ j ∈ x.val.support, x.val j
    rw [hsum_e, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finsupp.sum_single_index rfl]

lemma alphaMap_apply_val {M : Type} [AddCommGroup M] [Module T M]
    (x : IndMod A M) (k : ℤ) :
    (alphaMap (A := A) M x).val k = x.val k - x.val (k + 1) := by
  change (x.val.sum fun j m => Finsupp.single j m - Finsupp.single (j - 1) m) k = _
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  have h1 : ∀ j : ℤ, (Finsupp.single j (x.val j) - Finsupp.single (j - 1) (x.val j)) k =
      (if j = k then x.val j else 0) - (if j = k + 1 then x.val j else 0) := fun j => by
    simp only [Finsupp.sub_apply, Finsupp.single_apply]
    have hiff : j - 1 = k ↔ j = k + 1 := by omega
    simp [hiff]
  simp_rw [h1, Finset.sum_sub_distrib]
  congr 1
  · by_cases hk : k ∈ x.val.support
    · simp [hk]
    · rw [Finset.sum_ite_eq']
      simp [hk, Finsupp.notMem_support_iff.mp hk]
  · by_cases hk : k + 1 ∈ x.val.support
    · simp [hk]
    · rw [Finset.sum_ite_eq']
      simp [hk, Finsupp.notMem_support_iff.mp hk]

lemma epsMap_comp_alphaMap (M : Type) [AddCommGroup M] [Module T M] :
    (epsMap (A := A) M).comp (alphaMap (A := A) M) = 0 := by
  apply LinearMap.ext; intro x
  change (∑ j ∈ x.val.support,
    (Finsupp.single j (x.val j) - Finsupp.single (j - 1) (x.val j))).sum (fun _ m => m) = 0
  have hsum_e : ∀ (S : Finset ℤ) (h : ℤ → ℤ →₀ M),
      (∑ i ∈ S, h i).sum (fun _ m => m) = ∑ i ∈ S, (h i).sum (fun _ m => m) := by
    intro S h
    classical
    induction S using Finset.induction with
    | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact Finsupp.sum_zero_index
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
      exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
  rw [hsum_e]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hsub : (Finsupp.single j (x.val j) - Finsupp.single (j - 1) (x.val j)).sum
      (fun _ m => m) = (Finsupp.single j (x.val j)).sum (fun _ m => m) -
        (Finsupp.single (j - 1) (x.val j)).sum (fun _ m => m) := by
    have h := Finsupp.sum_add_index'
      (f := Finsupp.single j (x.val j) - Finsupp.single (j - 1) (x.val j))
      (g := Finsupp.single (j - 1) (x.val j)) (h := fun _ m => m)
      (fun _ => rfl) (fun _ _ _ => rfl)
    rw [sub_add_cancel] at h
    exact eq_sub_of_add_eq h.symm
  rw [hsub, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, sub_self]

/-- Short exact sequence `0 → IndMod A M —α→ IndMod A M —ε→ M → 0`. -/
lemma shortExact_telescoping (M : Type) [AddCommGroup M] [Module T M] :
    (ShortComplex.moduleCatMk (alphaMap (A := A) M) (epsMap (A := A) M)
      (epsMap_comp_alphaMap (A := A) M)).ShortExact := by
  refine
    { exact := ?_
      mono_f := ?_
      epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    change x.val.sum (fun _ m => m) = 0 at hx
    classical
    let S := x.val.support
    let Bnat : ℕ := S.sup Int.natAbs
    let B : ℤ := (Bnat : ℤ) + 1
    have hbound : ∀ j ∈ S, -B < j ∧ j < B := by
      intro j hj
      have hle : j.natAbs ≤ Bnat := Finset.le_sup hj
      have h1 : (j.natAbs : ℤ) ≤ (Bnat : ℤ) := Int.ofNat_le.mpr hle
      omega
    let gfun : ℤ → M := fun j =>
      if 0 < j then ∑ k ∈ S.filter (fun k => j ≤ k), x.val k
      else - ∑ k ∈ S.filter (fun k => k < j), x.val k
    have hg_supp : ∀ j : ℤ, gfun j ≠ 0 → j ∈ Finset.Icc (-B) B := by
      intro j hj
      rw [Finset.mem_Icc]
      by_contra hnot
      push_neg at hnot
      apply hj
      simp only [gfun]
      split_ifs with hpos
      · have hB : B < j := hnot (by omega)
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_filter] at hk
        have := (hbound k hk.1).2
        omega
      · have hB : j < -B := by
          by_contra hge
          have := hnot (by omega)
          omega
        rw [neg_eq_zero]
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_filter] at hk
        have := (hbound k hk.1).1
        omega
    let g : ℤ →₀ M := Finsupp.onFinset (Finset.Icc (-B) B) gfun hg_supp
    refine ⟨(⟨g⟩ : IndMod A M), ext ?_⟩
    ext k
    change (alphaMap (A := A) M ⟨g⟩).val k = x.val k
    rw [alphaMap_apply_val]
    change gfun k - gfun (k + 1) = x.val k
    have hx_split : ∀ a : ℤ,
        (∑ j ∈ S.filter (fun j => j < a), x.val j) +
        (∑ j ∈ S.filter (fun j => a ≤ j), x.val j) = 0 := by
      intro a
      rw [← Finset.sum_union]
      · have hunion : S.filter (fun j => j < a) ∪ S.filter (fun j => a ≤ j) = S := by
          ext j
          simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h
            by_cases hlt : j < a
            · exact Or.inl ⟨h, hlt⟩
            · exact Or.inr ⟨h, by omega⟩
        rw [hunion]
        exact hx
      · rw [Finset.disjoint_filter]
        intro j _ h1 h2; omega
    have hstep_pos : ∀ a : ℤ,
        (∑ j ∈ S.filter (fun j => a ≤ j), x.val j) -
        (∑ j ∈ S.filter (fun j => a + 1 ≤ j), x.val j) = x.val a := by
      intro a
      by_cases ha : a ∈ S
      · have hfilt : S.filter (fun j => a ≤ j) = insert a (S.filter (fun j => a + 1 ≤ j)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨hj, hle⟩
            by_cases hja : j = a
            · exact Or.inl hja
            · exact Or.inr ⟨hj, by omega⟩
          · rintro (rfl | ⟨hj, hle⟩)
            · exact ⟨ha, le_rfl⟩
            · exact ⟨hj, by omega⟩
        rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]
      · have hfilt : S.filter (fun j => a ≤ j) = S.filter (fun j => a + 1 ≤ j) := by
          ext j; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hj, hle⟩
            refine ⟨hj, ?_⟩
            have hne : j ≠ a := fun h => ha (h ▸ hj)
            omega
          · rintro ⟨hj, hle⟩; exact ⟨hj, by omega⟩
        rw [hfilt, sub_self]
        exact (Finsupp.notMem_support_iff.mp ha).symm
    have hstep_neg : ∀ a : ℤ,
        (∑ j ∈ S.filter (fun j => j < a + 1), x.val j) -
        (∑ j ∈ S.filter (fun j => j < a), x.val j) = x.val a := by
      intro a
      by_cases ha : a ∈ S
      · have hfilt : S.filter (fun j => j < a + 1) = insert a (S.filter (fun j => j < a)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨hj, hlt⟩
            by_cases hja : j = a
            · exact Or.inl hja
            · exact Or.inr ⟨hj, by omega⟩
          · rintro (rfl | ⟨hj, hlt⟩)
            · exact ⟨ha, by omega⟩
            · exact ⟨hj, by omega⟩
        rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]
      · have hfilt : S.filter (fun j => j < a + 1) = S.filter (fun j => j < a) := by
          ext j; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hj, hlt⟩
            refine ⟨hj, ?_⟩
            have hne : j ≠ a := fun h => ha (h ▸ hj)
            omega
          · rintro ⟨hj, hlt⟩; exact ⟨hj, by omega⟩
        rw [hfilt, sub_self]
        exact (Finsupp.notMem_support_iff.mp ha).symm
    by_cases hk1 : 0 < k
    · have hk2 : 0 < k + 1 := by omega
      simp only [gfun, hk1, hk2, ↓reduceIte]
      exact hstep_pos k
    · by_cases hk2 : 0 < k + 1
      · have hk0 : k = 0 := by omega
        subst hk0
        simp only [gfun, lt_irrefl, ↓reduceIte, zero_add, zero_lt_one]
        have h1 := hx_split 0
        have h2 := hstep_pos 0
        have h3 : - ∑ j ∈ S.filter (fun j => j < 0), x.val j =
            ∑ j ∈ S.filter (fun j => 0 ≤ j), x.val j :=
          neg_eq_of_add_eq_zero_right h1
        rw [h3]
        simpa using h2
      · simp only [gfun, hk1, hk2, ↓reduceIte]
        rw [sub_neg_eq_add, neg_add_eq_sub]
        exact hstep_neg k
  · rw [ModuleCat.mono_iff_injective]
    intro (x : IndMod A M) (y : IndMod A M) hxy
    have hxy' : alphaMap (A := A) M x = alphaMap (A := A) M y := hxy
    apply ext
    have hdiff : alphaMap (A := A) M (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hxy'
    have hstep : ∀ k : ℤ, (x - y).val k = (x - y).val (k + 1) := fun k => by
      have hk := alphaMap_apply_val (A := A) (x - y) k
      rw [hdiff] at hk
      exact sub_eq_zero.mp hk.symm
    have hconst : ∀ (k : ℤ) (n : ℕ), (x - y).val k = (x - y).val (k + n) := by
      intro k n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ih, hstep (k + n)]
        congr 1; omega
    have hzero : ∀ k : ℤ, (x - y).val k = 0 := by
      intro k
      classical
      let B : ℕ := (x - y).val.support.sup Int.natAbs + 1 + k.natAbs
      rw [hconst k B]
      by_contra hne
      have hmem : k + B ∈ (x - y).val.support := Finsupp.mem_support_iff.mpr hne
      have hle : (k + B).natAbs ≤ (x - y).val.support.sup Int.natAbs := Finset.le_sup hmem
      omega
    ext k
    have hk := hzero k
    exact sub_eq_zero.mp hk
  · rw [ModuleCat.epi_iff_surjective]
    intro m
    refine ⟨⟨Finsupp.single (0 : ℤ) m⟩, ?_⟩
    change (Finsupp.single (0 : ℤ) m).sum (fun _ x => x) = m
    exact Finsupp.sum_single_index rfl

/-- Induction on `k`: `HasProjectiveDimensionLE (M|_{A 0}) k` implies
`HasProjectiveDimensionLE (IndMod A M) k`. -/
lemma hasProjectiveDimensionLE_indMod (A : ℤ → AddSubgroup T) [GradedRing A]
    (hpos : ∃ (m : ℕ) (u v : Fin m → T),
      (∀ i, u i ∈ A 1) ∧ (∀ i, v i ∈ A (-1)) ∧ ∑ i, u i * v i = 1)
    (hneg : ∃ (m : ℕ) (w z : Fin m → T),
      (∀ i, w i ∈ A (-1)) ∧ (∀ i, z i ∈ A 1) ∧ ∑ i, w i * z i = 1)
    (k : ℕ) :
    ∀ (M : ModuleCat.{0} T),
      HasProjectiveDimensionLE ((ModuleCat.restrictScalars.{0} (incl0 A)).obj M) k →
      HasProjectiveDimensionLE (ModuleCat.of T (IndMod A M)) k := by
  induction k with
  | zero =>
    intro M hle
    have hPM : Projective ((ModuleCat.restrictScalars.{0} (incl0 A)).obj M) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr hle
    exact projective_iff_hasProjectiveDimensionLT_one.mp
      (projective_of_projective_restrict A hpos hneg M)
  | succ k ih =>
    intro M hle
    let π : (M →₀ T) →ₗ[T] M :=
      { toFun := fun f => f.sum fun m t => t • m
        map_add' := fun f g =>
          Finsupp.sum_add_index' (fun _ => zero_smul T _) (fun _ _ _ => add_smul _ _ _)
        map_smul' := fun r f => by
          simp only [RingHom.id_apply]
          rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
          rw [Finset.sum_subset Finsupp.support_smul]
          · refine Finset.sum_congr rfl fun m _ => by
              simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
          · intro m _ hm
            rw [Finsupp.notMem_support_iff] at hm
            simp [hm] }
    have hπ : Function.Surjective π := fun m =>
      ⟨Finsupp.single m (1 : T), by
        change (Finsupp.single m (1 : T)).sum (fun m' t => t • m') = m
        rw [Finsupp.sum_single_index (zero_smul T m), one_smul]⟩
    let K : Submodule T (M →₀ T) := LinearMap.ker π
    have hPT₀ : Projective ((ModuleCat.restrictScalars.{0} (incl0 A)).obj (ModuleCat.of T T)) :=
      projective_ring_over_deg0 A hpos hneg
    have hPF₀ : Projective ((ModuleCat.restrictScalars.{0} (incl0 A)).obj
        (ModuleCat.of T (M →₀ T))) := by
      let res := ModuleCat.restrictScalars.{0} (incl0 A)
      let T₀ := res.obj (ModuleCat.of T T)
      let F₀ := res.obj (ModuleCat.of T (M →₀ T))
      refine ⟨fun {E Y} g e he => ?_⟩
      have lift : ∀ m : M, ∃ f : T₀ ⟶ E,
          f ≫ e = res.map (ModuleCat.ofHom (Finsupp.lsingle (R := T) m)) ≫ g :=
        fun m => ⟨Projective.factorThru _ e, Projective.factorThru_comp _ _⟩
      choose f hf using lift
      let fAdd : M → (T →+ E) := fun m =>
        { toFun := fun t => (f m).hom (t : T₀)
          map_zero' := map_zero (f m).hom
          map_add' := fun t₁ t₂ => map_add (f m).hom (t₁ : T₀) (t₂ : T₀) }
      let gAdd : (M →₀ T) →+ Y :=
        { toFun := fun x => g.hom (x : F₀)
          map_zero' := map_zero g.hom
          map_add' := fun x₁ x₂ => map_add g.hom (x₁ : F₀) (x₂ : F₀) }
      let liftHom : F₀ →ₗ[A 0] E :=
        { toFun := fun x => (x : M →₀ T).sum fun m t => fAdd m t
          map_add' := fun x y =>
            Finsupp.sum_add_index' (f := (x : M →₀ T)) (g := (y : M →₀ T))
              (fun m => (fAdd m).map_zero) (fun m t₁ t₂ => (fAdd m).map_add t₁ t₂)
          map_smul' := fun c x => by
            simp only [RingHom.id_apply]
            let x₀ : M →₀ T := x
            change (c.1 • x₀).sum (fun m t => fAdd m t) = c • (x₀.sum fun m t => fAdd m t)
            rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
            rw [Finset.sum_subset Finsupp.support_smul]
            · refine Finset.sum_congr rfl fun m _ => ?_
              exact map_smul (f m).hom c (x₀ m : T₀)
            · intro m _ hm
              rw [Finsupp.notMem_support_iff] at hm
              rw [hm]
              exact (fAdd m).map_zero }
      refine ⟨ModuleCat.ofHom (X := F₀) (Y := E) liftHom, ?_⟩
      apply ModuleCat.hom_ext
      apply LinearMap.ext; intro x
      let x₀ : M →₀ T := x
      change e.hom (x₀.sum fun m t => fAdd m t) = gAdd x₀
      induction x₀ using Finsupp.induction_linear with
      | zero =>
        rw [Finsupp.sum_zero_index, map_zero, map_zero]
      | add x₁ x₂ hx₁ hx₂ =>
        rw [Finsupp.sum_add_index' (fun m => (fAdd m).map_zero)
          (fun m t₁ t₂ => (fAdd m).map_add t₁ t₂), map_add, hx₁, hx₂, map_add]
      | single m t =>
        rw [Finsupp.sum_single_index (h := fun m t => fAdd m t) (fAdd m).map_zero]
        exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hf m)) (t : T₀)
    let CT : ShortComplex (ModuleCat.{0} T) :=
      ShortComplex.mk (ModuleCat.ofHom (X := ModuleCat.of T K) (Y := ModuleCat.of T (M →₀ T)) K.subtype)
        (ModuleCat.ofHom (X := ModuleCat.of T (M →₀ T)) (Y := M) π)
        (by apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨x, hx⟩; exact hx)
    have hCT : CT.ShortExact := by
      refine
        { exact := ?_
          mono_f := ?_
          epi_g := ?_ }
      · rw [ShortComplex.moduleCat_exact_iff]
        intro x hx; exact ⟨⟨x, hx⟩, rfl⟩
      · rw [ModuleCat.mono_iff_injective]; exact Subtype.val_injective
      · rw [ModuleCat.epi_iff_surjective]; exact hπ
    let C₀ : ShortComplex (ModuleCat.{0} (A 0)) :=
      CT.map (ModuleCat.restrictScalars.{0} (incl0 A))
    have hC₀ : C₀.ShortExact :=
      { exact := by
          rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
          exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact CT).mp hCT.exact
        mono_f := by
          rw [ModuleCat.mono_iff_injective]
          exact hCT.moduleCat_injective_f
        epi_g := by
          rw [ModuleCat.epi_iff_surjective]
          exact hCT.moduleCat_surjective_g }
    have hleK₀ : HasProjectiveDimensionLE
        ((ModuleCat.restrictScalars.{0} (incl0 A)).obj (ModuleCat.of T K)) k :=
      (hC₀.hasProjectiveDimensionLT_X₃_iff k hPF₀).mp hle
    have hleIndK : HasProjectiveDimensionLE (ModuleCat.of T (IndMod A K)) k :=
      ih (ModuleCat.of T K) hleK₀
    let CI : ShortComplex (ModuleCat.{0} T) :=
      ShortComplex.mk
        (ModuleCat.ofHom (X := ModuleCat.of T (IndMod A K))
          (Y := ModuleCat.of T (IndMod A (M →₀ T))) (map (A := A) K.subtype))
        (ModuleCat.ofHom (X := ModuleCat.of T (IndMod A (M →₀ T)))
          (Y := ModuleCat.of T (IndMod A M)) (map (A := A) π))
        (by
          apply ModuleCat.hom_ext
          apply LinearMap.ext; rintro ⟨x⟩
          apply ext
          ext j
          change π (K.subtype (x j)) = 0
          exact (x j).2)
    have hCI : CI.ShortExact := by
      refine
        { exact := ?_
          mono_f := ?_
          epi_g := ?_ }
      · rw [ShortComplex.moduleCat_exact_iff]
        intro ⟨x⟩ hx
        have hxj : ∀ j : ℤ, x j ∈ K := fun j =>
          DFunLike.congr_fun (congrArg IndMod.val hx) j
        let y : ℤ →₀ K := Finsupp.onFinset x.support
          (fun j => ⟨x j, hxj j⟩)
          (fun j hj => by
            rw [Finsupp.mem_support_iff]
            intro h0
            exact hj (Subtype.ext h0))
        exact ⟨⟨y⟩, ext (Finsupp.ext fun j => rfl)⟩
      · rw [ModuleCat.mono_iff_injective]
        intro ⟨x⟩ ⟨y⟩ hxy
        apply ext
        apply Finsupp.ext
        intro j
        exact Subtype.ext (DFunLike.congr_fun (congrArg IndMod.val hxy) j)
      · rw [ModuleCat.epi_iff_surjective]
        intro ⟨x⟩
        classical
        let b : ℤ → (M →₀ T) := fun j =>
          if _ : j ∈ x.support then Classical.choose (hπ (x j)) else 0
        let y : ℤ →₀ (M →₀ T) := Finsupp.onFinset x.support b (fun j hj => by
          by_contra hni; exact hj (dif_neg hni))
        refine ⟨⟨y⟩, ext (Finsupp.ext fun j => ?_)⟩
        change π (b j) = x j
        by_cases hj : j ∈ x.support
        · simp only [b, hj, ↓reduceDIte]
          exact Classical.choose_spec (hπ (x j))
        · simp only [b, hj, ↓reduceDIte, map_zero]
          exact (Finsupp.notMem_support_iff.mp hj).symm
    have hPIndF : Projective CI.X₂ :=
      projective_of_projective_restrict A hpos hneg (ModuleCat.of T (M →₀ T))
    exact (hCI.hasProjectiveDimensionLT_X₃_iff k hPIndF).mpr hleIndK

end IndMod

end StrongZGraded

theorem h1_proof :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro R _ _ _ hzgr J
  rcases hzgr with ⟨A, hGr, hpos, hneg, hgld⟩
  let T := Rᵐᵒᵖ
  rcases WithTop.ne_top_iff_exists.mp hgld.ne with ⟨d, hd⟩
  have hgld_le : leftGlobalDim (A 0) ≤ (d : ℕ∞) := hd.ge
  let M : ModuleCat.{0} T := ModuleCat.of T (T ⧸ J)
  have hM₀ : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars.{0} (incl0 A)).obj M) d :=
    hasProjectiveDimensionLE_of_leftGlobalDim_le (A 0) d hgld_le _
  have hInd : HasProjectiveDimensionLE (ModuleCat.of T (IndMod A M)) d :=
    IndMod.hasProjectiveDimensionLE_indMod A hpos hneg d M hM₀
  have hInd_lt : HasProjectiveDimensionLT (ModuleCat.of T (IndMod A M)) (d + 2) :=
    @hasProjectiveDimensionLT_of_ge (ModuleCat.{0} T) _ _ (ModuleCat.of T (IndMod A M))
      (d + 1) (d + 2) (by omega) hInd
  have hseq := IndMod.shortExact_telescoping (A := A) M
  have hM_le : HasProjectiveDimensionLE M (d + 1) :=
    hseq.hasProjectiveDimensionLT_X₃ (d + 1) hInd hInd_lt
  have hpd_le : projDim T M ≤ ((d + 1 : ℕ) : ℕ∞) :=
    (hasProjectiveDimensionLE_iff_projDim_le T M (d + 1)).mp hM_le
  exact lt_of_le_of_lt hpd_le (WithTop.coe_lt_top (d + 1))

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1.h1_proof
