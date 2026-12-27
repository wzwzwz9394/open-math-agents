import OMAStatements.S_mo_484375
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_484375 Polynomial CommRing TensorProduct

noncomputable def pull {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (N : Submodule A (ℕ →₀ A)) : Submodule B (ℕ →₀ B) :=
  Submodule.span B ((fun v => v.mapRange f (map_zero _)) '' (N : Set (ℕ →₀ A)))

section
variable {A : Type} [CommRing A] {L : Type} [AddCommMonoid L] [Module A L] [Module.Invertible A L]

lemma range_line {φ : L →ₗ[A] (ℕ →₀ A)} {ρ : (ℕ →₀ A) →ₗ[A] L} (h : ∀ l, ρ (φ l) = l) :
    IsLine (LinearMap.range φ) := by
  refine ⟨⟨LinearMap.ker (φ.rangeRestrict ∘ₗ ρ), LinearMap.isCompl_of_proj ?_⟩,
    Module.Invertible.congr (LinearEquiv.ofInjective φ (Function.LeftInverse.injective h))⟩
  rintro ⟨_, l, rfl⟩
  ext1
  simp [h]

lemma cls_eq (N : PInf A) (e : L ≃ₗ[A] N.1) : cls N = Pic.mk A L :=
  have := N.2.2
  Pic.mk_eq_mk_iff.2 ⟨e.symm⟩

lemma exists_retr (N : PInf A) : ∃ ρ : (ℕ →₀ A) →ₗ[A] N.1, ∀ l, ρ (N.1.subtype l) = l :=
  ⟨_, Submodule.projectionOnto_apply_left N.2.1.choose_spec⟩

variable (B : Type) [CommRing B] [Algebra A B]

noncomputable def bc (φ : L →ₗ[A] (ℕ →₀ A)) : B ⊗[A] L →ₗ[B] (ℕ →₀ B) :=
  (finsuppScalarRight A B B ℕ).toLinearMap ∘ₗ φ.baseChange B

noncomputable def bcr (ρ : (ℕ →₀ A) →ₗ[A] L) : (ℕ →₀ B) →ₗ[B] B ⊗[A] L :=
  ρ.baseChange B ∘ₗ (finsuppScalarRight A B B ℕ).symm.toLinearMap

lemma bc_tmul (φ : L →ₗ[A] (ℕ →₀ A)) (b : B) (l : L) :
    bc B φ (b ⊗ₜ l) = b • (φ l).mapRange (algebraMap A B) (map_zero _) := by
  ext i
  simp [bc, Algebra.smul_def, mul_comm]

lemma bcr_bc {φ : L →ₗ[A] (ℕ →₀ A)} {ρ : (ℕ →₀ A) →ₗ[A] L} (h : ∀ l, ρ (φ l) = l)
    (z : B ⊗[A] L) : bcr B ρ (bc B φ z) = z := by
  simp only [bcr, bc, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, (LinearMap.ext h : ρ ∘ₗ φ = .id)]
  simp

lemma range_bc (φ : L →ₗ[A] (ℕ →₀ A)) :
    LinearMap.range (bc B φ) = pull (algebraMap A B) (LinearMap.range φ) := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z with
    | zero => simp
    | tmul b l =>
      rw [bc_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ l, ⟨l, rfl⟩, rfl⟩)
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact ⟨1 ⊗ₜ l, by rw [bc_tmul, one_smul]⟩
end

lemma pull_line {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (N : PInf A) :
    ∃ h : IsLine (pull f N.1), cls ⟨pull f N.1, h⟩ = Pic.mapRingHom f (cls N) := by
  letI := f.toAlgebra
  haveI := N.2.2
  obtain ⟨ρ, hρ⟩ := exists_retr N
  have hr : LinearMap.range (bc B N.1.subtype) = pull f N.1 := by
    rw [range_bc, Submodule.range_subtype]; rfl
  have hl := range_line (bcr_bc B hρ)
  rw [hr] at hl
  refine ⟨hl, ?_⟩
  rw [cls_eq ⟨pull f N.1, hl⟩ ((LinearEquiv.ofInjective _
    (Function.LeftInverse.injective (bcr_bc B hρ))).trans (LinearEquiv.ofEq _ _ hr))]
  change _ = Pic.mk B (B ⊗[A] (Pic.mk A N.1))
  exact Pic.mk_eq_mk_iff.2 ⟨(Pic.mk.linearEquiv A N.1).symm.baseChange A B _ _⟩

section
variable {R : Type} [CommRing R] {L : Type} [AddCommMonoid L] [Module R L] [Module.Invertible R L]

noncomputable def hom (φ0 φ1 : L →ₗ[R] (ℕ →₀ R)) : R[X] ⊗[R] L →ₗ[R[X]] (ℕ →₀ R[X]) :=
  (1 - X : R[X]) • bc R[X] φ0 + (X : R[X]) • bc R[X] φ1

lemma spec_hom (φ0 φ1 : L →ₗ[R] (ℕ →₀ R)) (a : R) :
    specialize a (LinearMap.range (hom φ0 φ1)) = LinearMap.range ((1 - a) • φ0 + a • φ1) := by
  have key (p : R[X]) (l : L) : (hom φ0 φ1 (p ⊗ₜ l)).mapRange (evalRingHom a) (map_zero _)
      = ((1 - a) • φ0 + a • φ1) (p.eval a • l) := by
    ext i
    simp [hom, bc_tmul]
    ring
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    induction z with
    | zero => simp
    | tmul b l => exact ⟨_, (key b l).symm⟩
    | add x y hx hy =>
      simp only [map_add, Finsupp.mapRange_add']
      exact Submodule.add_mem _ hx hy
  · rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨1 ⊗ₜ l, rfl⟩, by simp only [key, eval_one, one_smul]⟩

lemma homotopic_of {φ0 φ1 : L →ₗ[R] (ℕ →₀ R)} {r : (ℕ →₀ R) →ₗ[R] L}
    (h0 : ∀ l, r (φ0 l) = l) (h1 : ∀ l, r (φ1 l) = l) (N0 N1 : PInf R)
    (e0 : N0.1 = LinearMap.range φ0) (e1 : N1.1 = LinearMap.range φ1) : Homotopic N0 N1 := by
  have h (z) : bcr R[X] r (hom φ0 φ1 z) = z := by
    simp [hom, bcr_bc R[X] h0, bcr_bc R[X] h1, ← add_smul]
  exact ⟨⟨_, range_line h⟩, by simp [spec_hom, e0], by simp [spec_hom, e1]⟩

lemma bounded (φ : L →ₗ[R] (ℕ →₀ R)) : ∃ n, ∀ l i, n ≤ i → φ l i = 0 := by
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := L)
  refine ⟨Finset.univ.sup fun j => (φ (s j)).support.sup id + 1, fun l i hi => ?_⟩
  have hl : l ∈ Submodule.span R (Set.range s) := hs ▸ Submodule.mem_top
  induction hl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_contra hne
    have : i ≤ _ := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)
    have := Finset.le_sup (f := fun j => (φ (s j)).support.sup id + 1) (Finset.mem_univ j)
    omega
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

lemma quot_eq {φ0 φ1 : L →ₗ[R] (ℕ →₀ R)} {r0 r1 : (ℕ →₀ R) →ₗ[R] L}
    (h0 : ∀ l, r0 (φ0 l) = l) (h1 : ∀ l, r1 (φ1 l) = l) (N0 N1 : PInf R)
    (e0 : N0.1 = LinearMap.range φ0) (e1 : N1.1 = LinearMap.range φ1) :
    Quot.mk Homotopic N0 = Quot.mk Homotopic N1 := by
  obtain ⟨n0, hn0⟩ := bounded φ0
  obtain ⟨n1, hn1⟩ := bounded φ1
  let n := n0 + n1
  have hinj := add_left_injective n
  let S : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) := Finsupp.lmapDomain R R (· + n)
  let T : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) := Finsupp.lcomapDomain _ hinj
  have hTS (v) : T (S v) = v := Finsupp.ext (Finsupp.mapDomain_apply hinj v)
  have hT0 (l) : T (φ0 l) = 0 := by ext i; exact hn0 l (i + n) (by omega)
  have hT1 (l) : T (φ1 l) = 0 := by ext i; exact hn1 l (i + n) (by omega)
  have hS (l) : (r1 ∘ₗ T) ((S ∘ₗ φ1) l) = l := by simp [hTS, h1]
  exact (Quot.sound (homotopic_of (r := r0 ∘ₗ (LinearMap.id - S ∘ₗ T) + r1 ∘ₗ T)
    (by simp [hT0, h0]) (by simp [hTS, h1]) N0 ⟨_, range_line hS⟩ e0 rfl)).trans
    (Quot.sound (homotopic_of (r := r1 ∘ₗ (LinearMap.id - S ∘ₗ T + T))
    (by simp [hT1, h1]) (by simp [hTS, h1]) N1 ⟨_, range_line hS⟩ e1 rfl)).symm
end

lemma cls_surj {R : Type} [CommRing R] (x : Pic R) : ∃ N : PInf R, cls N = x := by
  obtain ⟨m, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := x)
  let f := Finsupp.linearCombination R fun i => if h : i < m then s ⟨i, h⟩ else 0
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, eq_top_iff, ← hs]
    exact Submodule.span_mono (Set.range_subset_iff.2 fun j => ⟨j, by simp⟩)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  have hg' : ∀ l, f (g l) = l := LinearMap.congr_fun hg
  exact ⟨_, (cls_eq ⟨_, range_line hg'⟩
    (LinearEquiv.ofInjective g (Function.LeftInverse.injective hg'))).trans Pic.mk_eq_self⟩

lemma cls_spec {R : Type} [CommRing R] (hR : PicInvariant R) (N0 N1 : PInf R) :
    Homotopic N0 N1 → cls N0 = cls N1 := by
  rintro ⟨M, h0, h1⟩
  obtain ⟨x, hx⟩ := hR (cls M)
  have (a : R) (N : PInf R) (e : specialize a M.1 = N.1) : cls N = x := by
    obtain ⟨hl, hc⟩ := pull_line (evalRingHom a) M
    rw [show N = ⟨_, hl⟩ from Subtype.ext e.symm, hc, ← hx, ← Pic.mapRingHom_algebraMap,
      Pic.mapRingHom_mapRingHom, show (evalRingHom a).comp (algebraMap R R[X]) = .id R by ext; simp,
      Pic.mapRingHom_id_apply]
  rw [this 0 N0 h0, this 1 N1 h1]

end OMA_Helpers

open OMA.S_mo_484375 Polynomial CommRing OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_484375.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ hR
    refine ⟨Equiv.ofBijective (Quot.lift cls (cls_spec hR))
      ⟨?_, (Quot.surjective_lift _).2 cls_surj⟩, fun N => rfl⟩
    rintro ⟨N0⟩ ⟨N1⟩ h
    haveI := N0.2.2
    haveI := N1.2.2
    obtain ⟨e⟩ := Pic.mk_eq_mk_iff.1 h
    obtain ⟨r0, h0⟩ := exists_retr N0
    obtain ⟨r1, h1⟩ := exists_retr N1
    exact quot_eq (φ1 := N1.1.subtype ∘ₗ e.toLinearMap) (r1 := e.symm.toLinearMap ∘ₗ r1) h0
      (fun l => by simpa using congrArg e.symm (h1 (e l))) N0 N1 (by simp) (by simp)
  · intro R _ H x
    obtain ⟨N, rfl⟩ := cls_surj x
    let σ : R[X] →+* R[X][X] := eval₂RingHom (C.comp C) (X * C X)
    obtain ⟨hM, hc⟩ := pull_line σ N
    obtain ⟨h0, c0⟩ := pull_line (evalRingHom 0) ⟨_, hM⟩
    obtain ⟨h1, c1⟩ := pull_line (evalRingHom 1) ⟨_, hM⟩
    have := H ⟨_, h0⟩ ⟨_, h1⟩ ⟨⟨_, hM⟩, rfl, rfl⟩
    rw [c0, c1, hc, Pic.mapRingHom_mapRingHom, Pic.mapRingHom_mapRingHom,
      show (evalRingHom 1).comp σ = .id _ by ext <;> simp [σ], Pic.mapRingHom_id_apply] at this
    refine ⟨Pic.mapRingHom (evalRingHom 0) (cls N), Eq.trans ?_ this⟩
    rw [← Pic.mapRingHom_algebraMap, Pic.mapRingHom_mapRingHom]
    congr 2
    ext <;> simp [σ]
  · exact fun k _ x => ⟨1, Subsingleton.elim _ _⟩
