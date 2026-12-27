import OMAStatements.S_arxiv_2408_10728

open OMA.S_arxiv_2408_10728 MvPolynomial TensorProduct

namespace H2

theorem permBnd_one {n : ℕ} : permBnd (1 : Equiv.Perm (Fin n)) = id := by
  funext S
  apply Subtype.ext
  ext x
  simp only [permBnd, Finset.mem_map_equiv]
  exact Iff.rfl

theorem permBnd_mul {n : ℕ} (s t : Equiv.Perm (Fin n)) :
    permBnd (s * t) = permBnd s ∘ permBnd t := by
  funext S
  apply Subtype.ext
  simp [permBnd, Finset.map_map]
  rfl

theorem act_mk {n : ℕ} (s : Equiv.Perm (Fin n)) (p : MvPolynomial (Bnd n) ℚ) :
    act s (Ideal.Quotient.mk (keelIdeal n) p) =
      Ideal.Quotient.mk (keelIdeal n) (rename (permBnd s) p) := rfl

theorem act_one {n : ℕ} (x : KeelRing n) : act (1 : Equiv.Perm (Fin n)) x = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [act_mk, permBnd_one, rename_id_apply]

theorem act_mul {n : ℕ} (s t : Equiv.Perm (Fin n)) (x : KeelRing n) :
    act (s * t) x = act s (act t x) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [act_mk, act_mk, act_mk, permBnd_mul, rename_rename]

@[simp] theorem coe_actH {n : ℕ} (s : Equiv.Perm (Fin n)) (k : ℕ) (x : H n k) :
    ((actH s k x : H n k) : KeelRing n) = act s (x : KeelRing n) := rfl

theorem actH_one (n k : ℕ) : actH (1 : Equiv.Perm (Fin n)) k = LinearMap.id := by
  ext x
  simp [act_one]

theorem actH_mul {n : ℕ} (s t : Equiv.Perm (Fin n)) (k : ℕ) :
    actH (s * t) k = actH s k ∘ₗ actH t k := by
  ext x
  simp [act_mul]

/-- An injective equivariant linear map exists. -/
def Emb {G V W : Type*} [AddCommMonoid V] [Module ℚ V] [AddCommMonoid W] [Module ℚ W]
    (r : G → V →ₗ[ℚ] V) (r' : G → W →ₗ[ℚ] W) : Prop :=
  ∃ f : V →ₗ[ℚ] W, Function.Injective f ∧ ∀ s, f ∘ₗ r s = r' s ∘ₗ f

/-- A surjective equivariant linear map exists. -/
def Sur {G V W : Type*} [AddCommMonoid V] [Module ℚ V] [AddCommMonoid W] [Module ℚ W]
    (r : G → V →ₗ[ℚ] V) (r' : G → W →ₗ[ℚ] W) : Prop :=
  ∃ f : V →ₗ[ℚ] W, Function.Surjective f ∧ ∀ s, f ∘ₗ r s = r' s ∘ₗ f

section general

variable {G V W U Z : Type*} [AddCommMonoid V] [Module ℚ V] [AddCommMonoid W] [Module ℚ W]
  [AddCommMonoid U] [Module ℚ U] [AddCommMonoid Z] [Module ℚ Z]

theorem Emb.refl (r : G → V →ₗ[ℚ] V) : Emb r r :=
  ⟨LinearMap.id, fun _ _ h => h, fun s => by simp⟩

theorem Emb.trans {r : G → V →ₗ[ℚ] V} {r' : G → W →ₗ[ℚ] W} {r'' : G → U →ₗ[ℚ] U}
    (h : Emb r r') (h' : Emb r' r'') : Emb r r'' := by
  obtain ⟨f, hf, hfe⟩ := h
  obtain ⟨g, hg, hge⟩ := h'
  refine ⟨g ∘ₗ f, ?_, fun s => ?_⟩
  · rw [LinearMap.coe_comp]; exact hg.comp hf
  · rw [LinearMap.comp_assoc, hfe, ← LinearMap.comp_assoc, hge, LinearMap.comp_assoc]

theorem Emb.swap (r : G → V →ₗ[ℚ] V) (q : G → U →ₗ[ℚ] U) :
    Emb (fun s => TensorProduct.map (r s) (q s)) (fun s => TensorProduct.map (q s) (r s)) := by
  refine ⟨(TensorProduct.comm ℚ V U).toLinearMap, (TensorProduct.comm ℚ V U).injective,
    fun s => ?_⟩
  ext; simp

end general

section group

variable {G V W U Z : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup Z] [Module ℚ Z]

theorem Emb.tensor {r : G → V →ₗ[ℚ] V} {r' : G → W →ₗ[ℚ] W} {q : G → U →ₗ[ℚ] U}
    {q' : G → Z →ₗ[ℚ] Z} (h : Emb r r') (h' : Emb q q') :
    Emb (fun s => TensorProduct.map (r s) (q s)) (fun s => TensorProduct.map (r' s) (q' s)) := by
  obtain ⟨f, hf, hfe⟩ := h
  obtain ⟨g, hg, hge⟩ := h'
  refine ⟨TensorProduct.map f g, ?_, fun s => ?_⟩
  · have : TensorProduct.map f g = f.rTensor Z ∘ₗ g.lTensor V := by
      ext; simp
    rw [this, LinearMap.coe_comp]
    exact (Module.Flat.rTensor_preserves_injective_linearMap f hf).comp
      (Module.Flat.lTensor_preserves_injective_linearMap g hg)
  · rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, hfe, hge]

variable [Group G] [Fintype G]

/-- Averaging a linear section. -/
theorem Sur.toEmb {r : G → V →ₗ[ℚ] V} {r' : G → W →ₗ[ℚ] W}
    (r1 : r 1 = LinearMap.id) (rm : ∀ s t, r (s * t) = r s ∘ₗ r t)
    (rm' : ∀ s t, r' (s * t) = r' s ∘ₗ r' t) (h : Sur r' r) : Emb r r' := by
  obtain ⟨g, hg, hge⟩ := h
  obtain ⟨c, hc⟩ := LinearMap.exists_rightInverse_of_surjective g (LinearMap.range_eq_top.2 hg)
  have hcard : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc' : ∀ v, g (c v) = v := fun v => LinearMap.congr_fun hc v
  have hge' : ∀ s v, g (r' s v) = r s (g v) := fun s v => LinearMap.congr_fun (hge s) v
  have hrr : ∀ s v, r s (r s⁻¹ v) = v := fun s v => by
    have h := LinearMap.congr_fun (rm s s⁻¹) v
    rw [mul_inv_cancel, r1] at h
    exact h.symm
  let f : V →ₗ[ℚ] W := (Fintype.card G : ℚ)⁻¹ • ∑ s : G, r' s ∘ₗ c ∘ₗ r s⁻¹
  have hfa : ∀ v, f v = (Fintype.card G : ℚ)⁻¹ • ∑ s : G, r' s (c (r s⁻¹ v)) := fun v => by
    simp [f, LinearMap.sum_apply]
  refine ⟨f, ?_, fun t => ?_⟩
  · apply Function.LeftInverse.injective (g := g)
    intro v
    rw [hfa, map_smul, map_sum]
    simp only [hge', hc', hrr]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  · ext v
    simp only [LinearMap.comp_apply, hfa, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft t)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : r (t * s)⁻¹ (r t v) = r s⁻¹ v := by
      have h := LinearMap.congr_fun (rm (t * s)⁻¹ t) v
      rw [show (t * s)⁻¹ * t = s⁻¹ by group] at h
      exact h.symm
    change r' (t * s) (c (r (t * s)⁻¹ (r t v))) = r' t (r' s (c (r s⁻¹ v)))
    rw [h1, rm']
    rfl

/-- Averaging a linear retraction. -/
theorem Emb.toSur {r : G → V →ₗ[ℚ] V} {r' : G → W →ₗ[ℚ] W}
    (r1 : r 1 = LinearMap.id) (rm : ∀ s t, r (s * t) = r s ∘ₗ r t)
    (rm' : ∀ s t, r' (s * t) = r' s ∘ₗ r' t) (h : Emb r r') : Sur r' r := by
  obtain ⟨g, hg, hge⟩ := h
  obtain ⟨c, hc⟩ := LinearMap.exists_leftInverse_of_injective g (LinearMap.ker_eq_bot.2 hg)
  have hcard : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hc' : ∀ v, c (g v) = v := fun v => LinearMap.congr_fun hc v
  have hge' : ∀ s v, r' s (g v) = g (r s v) := fun s v => (LinearMap.congr_fun (hge s) v).symm
  have hrr : ∀ s v, r s (r s⁻¹ v) = v := fun s v => by
    have h := LinearMap.congr_fun (rm s s⁻¹) v
    rw [mul_inv_cancel, r1] at h
    exact h.symm
  let f : W →ₗ[ℚ] V := (Fintype.card G : ℚ)⁻¹ • ∑ s : G, r s ∘ₗ c ∘ₗ r' s⁻¹
  have hfa : ∀ v, f v = (Fintype.card G : ℚ)⁻¹ • ∑ s : G, r s (c (r' s⁻¹ v)) := fun v => by
    simp [f, LinearMap.sum_apply]
  refine ⟨f, ?_, fun t => ?_⟩
  · apply Function.RightInverse.surjective (g := g)
    intro v
    rw [hfa]
    simp only [hge', hc', hrr]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  · ext v
    simp only [LinearMap.comp_apply, hfa, map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft t)]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h1 : r' (t * s)⁻¹ (r' t v) = r' s⁻¹ v := by
      have h := LinearMap.congr_fun (rm' (t * s)⁻¹ t) v
      rw [show (t * s)⁻¹ * t = s⁻¹ by group] at h
      exact h.symm
    change r (t * s) (c (r' (t * s)⁻¹ (r' t v))) = r t (r s (c (r' s⁻¹ v)))
    rw [h1, rm]
    rfl

end group

theorem H_add (n j k : ℕ) : H n j * H n k = H n (j + k) := by
  unfold H
  have h : homogeneousSubmodule (Bnd n) ℚ (j + k) =
      homogeneousSubmodule (Bnd n) ℚ j * homogeneousSubmodule (Bnd n) ℚ k := by
    rw [← homogeneousSubmodule_one_pow, pow_add, homogeneousSubmodule_one_pow,
      homogeneousSubmodule_one_pow]
  rw [h, Submodule.map_mul]

/-- The cup product. -/
noncomputable def cup (n j k : ℕ) : H n j ⊗[ℚ] H n k →ₗ[ℚ] H n (j + k) :=
  (LinearEquiv.ofEq _ _ (H_add n j k)).toLinearMap ∘ₗ Submodule.mulMap' (H n j) (H n k)

theorem coe_cup_tmul (n j k : ℕ) (x : H n j) (y : H n k) :
    ((cup n j k (x ⊗ₜ[ℚ] y) : H n (j + k)) : KeelRing n) = (x : KeelRing n) * (y : KeelRing n) :=
  rfl

theorem cup_surjective (n j k : ℕ) : Function.Surjective (cup n j k) := by
  unfold cup
  rw [LinearMap.coe_comp]
  exact (LinearEquiv.ofEq _ _ (H_add n j k)).surjective.comp
    (Submodule.mulMap'_surjective (H n j) (H n k))

theorem cup_equivariant {n : ℕ} (s : Equiv.Perm (Fin n)) (j k : ℕ) :
    cup n j k ∘ₗ TensorProduct.map (actH s j) (actH s k) = actH s (j + k) ∘ₗ cup n j k := by
  apply TensorProduct.ext'
  intro x y
  apply Subtype.ext
  rw [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul, coe_cup_tmul, coe_actH,
    coe_actH, coe_actH, coe_cup_tmul, map_mul]

theorem sur_cup (n j k : ℕ) :
    Sur (fun s : Equiv.Perm (Fin n) => TensorProduct.map (actH s j) (actH s k))
      (fun s => actH s (j + k)) :=
  ⟨cup n j k, cup_surjective n j k, fun s => cup_equivariant s j k⟩

theorem emb_cup (n j k : ℕ) :
    Emb (fun s : Equiv.Perm (Fin n) => actH s (j + k))
      (fun s => TensorProduct.map (actH s j) (actH s k)) := by
  have h1 : (fun s : Equiv.Perm (Fin n) => actH s (j + k)) 1 = LinearMap.id := actH_one n (j + k)
  have h2 : ∀ s t : Equiv.Perm (Fin n), (fun s : Equiv.Perm (Fin n) => actH s (j + k)) (s * t) =
      (fun s : Equiv.Perm (Fin n) => actH s (j + k)) s ∘ₗ
        (fun s : Equiv.Perm (Fin n) => actH s (j + k)) t := fun s t => actH_mul s t (j + k)
  have h3 : ∀ s t : Equiv.Perm (Fin n),
      TensorProduct.map (actH (s * t) j) (actH (s * t) k) =
      TensorProduct.map (actH s j) (actH s k) ∘ₗ TensorProduct.map (actH t j) (actH t k) := by
    intro s t
    rw [actH_mul, actH_mul, TensorProduct.map_comp]
  have h4 := sur_cup n j k
  exact Sur.toEmb (G := Equiv.Perm (Fin n)) (V := H n (j + k)) (W := H n j ⊗[ℚ] H n k)
    (r := fun s => actH s (j + k))
    (r' := fun s => TensorProduct.map (actH s j) (actH s k)) h1 h2 h3 h4

theorem finite_H (n k : ℕ) : Module.Finite ℚ (H n k) :=
  Module.Finite.iff_fg.2 ((homogeneousSubmodule_fg (σ := Bnd n) (R := ℚ) k).map _)


end H2

namespace CE

structure RT (V : Type) where
  le : V → V → Prop
  refl : ∀ u, le u u
  trans : ∀ u v w, le u v → le v w → le u w
  antisymm : ∀ u v, le u v → le v u → u = v
  chain : ∀ u a b, le u a → le u b → le a b ∨ le b a
  top : ∃ t, ∀ u, le u t

def RT.Iso {V W : Type} (S : RT V) (T : RT W) : Prop :=
  ∃ e : V ≃ W, ∀ u v, S.le u v ↔ T.le (e u) (e v)

def RT.Twin {V : Type} (T : RT V) : Prop :=
  ∃ u v, u ≠ v ∧ (∀ w, T.le w u → w = u) ∧ (∀ w, T.le w v → w = v) ∧
    ∀ w, w ≠ u → w ≠ v → (T.le u w ↔ T.le v w)

noncomputable def Sg (n i l : ℕ) : Submodule ℚ (Module.Dual ℚ (H n i ⊗[ℚ] H n l)) where
  carrier := {φ | ∀ σ : Equiv.Perm (Fin n),
    φ ∘ₗ TensorProduct.map (actH σ i) (actH σ l) = ((Equiv.Perm.sign σ : ℤ) : ℚ) • φ}
  add_mem' := by
    intro a b ha hb σ
    simp only [Set.mem_setOf_eq] at ha hb
    rw [LinearMap.add_comp, ha σ, hb σ, smul_add]
  zero_mem' := by
    intro σ
    simp
  smul_mem' := by
    intro c a ha σ
    simp only [Set.mem_setOf_eq] at ha
    rw [LinearMap.smul_comp, ha σ, smul_comm]

def RT.map {V W : Type} (T : RT V) (e : V ≃ W) : RT W where
  le u v := T.le (e.symm u) (e.symm v)
  refl _ := T.refl _
  trans _ _ _ := T.trans _ _ _
  antisymm _ _ h h' := e.symm.injective (T.antisymm _ _ h h')
  chain _ _ _ := T.chain _ _ _
  top := by
    obtain ⟨t, ht⟩ := T.top
    exact ⟨e t, fun u => by simpa using ht (e.symm u)⟩

theorem RT.map_iso {V W : Type} (T : RT V) (e : V ≃ W) : T.Iso (T.map e) :=
  ⟨e, fun u v => by simp [RT.map]⟩

theorem RT.Iso.symm {V W : Type} {S : RT V} {T : RT W} (h : S.Iso T) : T.Iso S := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun u v => by rw [he]; simp⟩

theorem RT.Iso.trans {V W U : Type} {S : RT V} {T : RT W} {R : RT U}
    (h : S.Iso T) (h' : T.Iso R) : S.Iso R := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun u v => by rw [he, he']; rfl⟩

def optLe {V : Type} (T : RT V) : Option V → Option V → Prop
  | _, none => True
  | none, some _ => False
  | some u, some v => T.le u v

def RT.opt {V : Type} (T : RT V) : RT (Option V) where
  le := optLe T
  refl u := by
    cases u with
    | none => trivial
    | some u => exact T.refl u
  trans u v w h h' := by
    cases w with
    | none => cases u <;> trivial
    | some w =>
      cases v with
      | none => exact h'.elim
      | some v =>
        cases u with
        | none => exact h.elim
        | some u => exact T.trans _ _ _ h h'
  antisymm u v h h' := by
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some v => exact h.elim
    | some u =>
      cases v with
      | none => exact h'.elim
      | some v => exact congrArg some (T.antisymm _ _ h h')
  chain u a b h h' := by
    cases a with
    | none => right; cases b <;> trivial
    | some a =>
      cases b with
      | none => left; trivial
      | some b =>
        cases u with
        | none => exact h.elim
        | some u => exact T.chain u a b h h'
  top := ⟨none, fun u => by cases u <;> trivial⟩

theorem RT.opt_iso {V W : Type} {S : RT V} {T : RT W} (h : S.opt.Iso T.opt) : S.Iso T := by
  obtain ⟨e, he⟩ := h
  have hn : e none = none := by
    have h1 := (he (e.symm none) none).1 (by cases (e.symm none) <;> trivial)
    rw [Equiv.apply_symm_apply] at h1
    cases h2 : e none with
    | none => rfl
    | some w => rw [h2] at h1; exact h1.elim
  have hs : ∀ v, some (Equiv.removeNone e v) = e (some v) := by
    intro v
    apply Equiv.removeNone_some
    cases h2 : e (some v) with
    | none => exact absurd (e.injective (h2.trans hn.symm)) (by simp)
    | some w => exact ⟨w, rfl⟩
  refine ⟨Equiv.removeNone e, fun u v => ?_⟩
  have h3 := he (some u) (some v)
  rw [← hs, ← hs] at h3
  exact h3

theorem RT_succ (r K : ℕ) (F : Fin K → RT (Fin r)) (hF : ∀ a b, (F a).Iso (F b) → a = b) :
    ∃ F' : Fin K → RT (Fin (r + 1)), ∀ a b, (F' a).Iso (F' b) → a = b := by
  refine ⟨fun a => (F a).opt.map (finSuccEquiv r).symm, fun a b h => hF a b ?_⟩
  exact RT.opt_iso (((RT.map_iso _ _).trans h).trans (RT.map_iso _ _).symm)

theorem sg_mono (n i j k l : ℕ)
    (h : ∃ f : H n i ⊗[ℚ] H n l →ₗ[ℚ] H n j ⊗[ℚ] H n k, Function.Injective f ∧
      ∀ σ : Equiv.Perm (Fin n), f ∘ₗ TensorProduct.map (actH σ i) (actH σ l) =
          TensorProduct.map (actH σ j) (actH σ k) ∘ₗ f) :
    Module.finrank ℚ (Sg n i l) ≤ Module.finrank ℚ (Sg n j k) := by

  let r : ∀ a b : ℕ, Equiv.Perm (Fin n) → (H n a ⊗[ℚ] H n b →ₗ[ℚ] H n a ⊗[ℚ] H n b) :=
    fun a b s => TensorProduct.map (actH s a) (actH s b)
  have h1 : r i l 1 = LinearMap.id := by
    show TensorProduct.map (actH 1 i) (actH 1 l) = LinearMap.id
    rw [H2.actH_one, H2.actH_one, TensorProduct.map_id]
  have hm : ∀ a b : ℕ, ∀ s t : Equiv.Perm (Fin n), r a b (s * t) = r a b s ∘ₗ r a b t := by
    intro a b s t
    show TensorProduct.map (actH (s * t) a) (actH (s * t) b) =
      TensorProduct.map (actH s a) (actH s b) ∘ₗ TensorProduct.map (actH t a) (actH t b)
    rw [H2.actH_mul, H2.actH_mul, TensorProduct.map_comp]
  have hE : H2.Emb (r i l) (r j k) := h
  have hS : H2.Sur (r j k) (r i l) :=
    H2.Emb.toSur (G := Equiv.Perm (Fin n)) (V := H n i ⊗[ℚ] H n l) (W := H n j ⊗[ℚ] H n k)
      (r := r i l) (r' := r j k) h1 (hm i l) (hm j k) hE
  obtain ⟨g, hg, hge'⟩ := hS
  have hge : ∀ s : Equiv.Perm (Fin n), g ∘ₗ TensorProduct.map (actH s j) (actH s k) =
      TensorProduct.map (actH s i) (actH s l) ∘ₗ g := hge'
  have := H2.finite_H n j
  have := H2.finite_H n k
  have hmem : ∀ φ ∈ Sg n i l, g.dualMap φ ∈ Sg n j k := by
    intro φ hφ σ
    apply LinearMap.ext
    intro x
    have e1 := LinearMap.congr_fun (hge σ) x
    have e2 := LinearMap.congr_fun (hφ σ) (g x)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.dualMap_apply] at e1 e2 ⊢
    rw [e1, e2]
  refine LinearMap.finrank_le_finrank_of_injective (f := g.dualMap.restrict hmem) ?_
  intro φ ψ hφψ
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hg y
  have e3 := LinearMap.congr_fun (congrArg Subtype.val hφψ) x
  simpa using e3



abbrev lo_Q (n : ℕ) := Sym2 (Finset (Fin n))

def lo_sy {n : ℕ} (S : Finset (Fin n)) : lo_Q n := s(S, Sᶜ)

def lo_a {n : ℕ} (σ : Equiv.Perm (Fin n)) : lo_Q n → lo_Q n :=
  Sym2.map (fun S => S.map σ.toEmbedding)

theorem lo_sy_eq {n : ℕ} {S T : Finset (Fin n)} : lo_sy S = lo_sy T ↔ S = T ∨ S = Tᶜ := by
  unfold lo_sy
  rw [Sym2.eq_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩)
    exacts [Or.inl h, Or.inr h]
  · rintro (h | h)
    · left; exact ⟨h, by rw [h]⟩
    · right; exact ⟨h, by rw [h, compl_compl]⟩

theorem lo_map_compl {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Sᶜ.map σ.toEmbedding = (S.map σ.toEmbedding)ᶜ := by
  ext x
  simp only [Finset.mem_map_equiv, Finset.mem_compl]

theorem lo_a_sy {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    lo_a σ (lo_sy S) = lo_sy (S.map σ.toEmbedding) := by
  unfold lo_a lo_sy
  rw [Sym2.map_mk, lo_map_compl]

theorem lo_a_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (q : lo_Q n) :
    lo_a (σ * τ) q = lo_a σ (lo_a τ q) := by
  unfold lo_a
  rw [Sym2.map_map]
  congr 1
  funext S
  ext x
  simp only [Finset.mem_map_equiv, Function.comp]
  exact Iff.rfl

theorem lo_a_one {n : ℕ} (q : lo_Q n) : lo_a (1 : Equiv.Perm (Fin n)) q = q := by
  unfold lo_a
  have : (fun S : Finset (Fin n) => S.map (1 : Equiv.Perm (Fin n)).toEmbedding) = id := by
    funext S
    ext x
    simp only [Finset.mem_map_equiv, id]
    exact Iff.rfl
  rw [this, Sym2.map_id, id]

theorem lo_a_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Injective (lo_a σ) := by
  intro x y h
  have := congrArg (lo_a σ⁻¹) h
  rwa [← lo_a_mul, ← lo_a_mul, inv_mul_cancel, lo_a_one, lo_a_one] at this

noncomputable def lo_A {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : lo_Q n →₀ ℕ) : lo_Q n →₀ ℕ :=
  a.mapDomain (lo_a σ)

theorem lo_A_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (a : lo_Q n →₀ ℕ) :
    lo_A (σ * τ) a = lo_A σ (lo_A τ a) := by
  unfold lo_A
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext q
  exact lo_a_mul σ τ q

theorem lo_A_one {n : ℕ} (a : lo_Q n →₀ ℕ) : lo_A (1 : Equiv.Perm (Fin n)) a = a := by
  unfold lo_A
  have : lo_a (1 : Equiv.Perm (Fin n)) = id := funext lo_a_one
  rw [this, Finsupp.mapDomain_id]

theorem lo_A_supp {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : lo_Q n →₀ ℕ) (S : Finset (Fin n))
    (h : lo_sy S ∈ (lo_A σ a).support) : lo_sy (S.map σ⁻¹.toEmbedding) ∈ a.support := by
  classical
  obtain ⟨q, hq, hqs⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  have : q = lo_a σ⁻¹ (lo_sy S) := by
    rw [← hqs, ← lo_a_mul, inv_mul_cancel, lo_a_one]
  rwa [this, lo_a_sy] at hq

def lo_X {n : ℕ} (S T : Finset (Fin n)) : Prop :=
  (∃ x, x ∈ S ∧ x ∈ T) ∧ (∃ x, x ∈ S ∧ x ∉ T) ∧ (∃ x, x ∈ T ∧ x ∉ S) ∧ (∃ x, x ∉ S ∧ x ∉ T)

theorem lo_X_map {n : ℕ} (σ : Equiv.Perm (Fin n)) {S T : Finset (Fin n)} (h : lo_X S T) :
    lo_X (S.map σ.toEmbedding) (T.map σ.toEmbedding) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ⟨w, hw⟩⟩ := h
  refine ⟨⟨σ x, ?_⟩, ⟨σ y, ?_⟩, ⟨σ z, ?_⟩, ⟨σ w, ?_⟩⟩ <;>
    simpa only [Finset.mem_map_equiv, Equiv.symm_apply_apply]

def lo_NC {n : ℕ} (a : lo_Q n →₀ ℕ) : Prop :=
  ∀ S T, lo_sy S ∈ a.support → lo_sy T ∈ a.support → ¬ lo_X S T

theorem lo_NC_A {n : ℕ} (σ : Equiv.Perm (Fin n)) {a : lo_Q n →₀ ℕ} (h : lo_NC a) :
    lo_NC (lo_A σ a) := fun S T hS hT hX =>
  h _ _ (lo_A_supp σ a S hS) (lo_A_supp σ a T hT) (lo_X_map σ⁻¹ hX)

theorem lo_L1 {n : ℕ} (F : Finset (Finset (Fin n)))
    (hF : ∀ S ∈ F, ∀ T ∈ F, ¬ lo_X S T) :
    ∃ f : Fin n → Option F, ∀ x y, f x = f y → ∀ S ∈ F, (x ∈ S ↔ y ∈ S) := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨p0⟩⟩
  · exact ⟨fun _ => none, fun x => (he.false x).elim⟩
  let o : Finset (Fin n) → Finset (Fin n) := fun S => if p0 ∈ S then Sᶜ else S
  have o1 : ∀ S x, p0 ∈ S → (x ∈ o S ↔ x ∉ S) := fun S x h => by simp [o, h]
  have o2 : ∀ S x, p0 ∉ S → (x ∈ o S ↔ x ∈ S) := fun S x h => by simp [o, h]
  have key : ∀ x y S, (x ∈ o S ↔ y ∈ o S) → (x ∈ S ↔ y ∈ S) := by
    intro x y S h
    by_cases hp : p0 ∈ S
    · rw [o1 S x hp, o1 S y hp] at h
      exact not_iff_not.1 h
    · rwa [o2 S x hp, o2 S y hp] at h
  have chain : ∀ S ∈ F, ∀ T ∈ F, ∀ x, x ∈ o S → x ∈ o T → (o S).card ≤ (o T).card →
      o S ⊆ o T := by
    intro S hS T hT x hxS hxT hc
    by_contra hn
    obtain ⟨y, hyS, hyT⟩ := Finset.not_subset.1 hn
    obtain ⟨z, hzT, hzS⟩ : ∃ z, z ∈ o T ∧ z ∉ o S := by
      by_contra! hz
      have hss : o T ⊂ o S := (Finset.ssubset_iff_of_subset hz).2 ⟨y, hyS, hyT⟩
      exact absurd (Finset.card_lt_card hss) (not_lt.2 hc)
    apply hF S hS T hT
    by_cases h1 : p0 ∈ S <;> by_cases h2 : p0 ∈ T
    · simp only [o1 S _ h1, o1 T _ h2, not_not] at hxS hxT hyS hyT hzT hzS
      exact ⟨⟨p0, h1, h2⟩, ⟨z, hzS, hzT⟩, ⟨y, hyT, hyS⟩, ⟨x, hxS, hxT⟩⟩
    · simp only [o1 S _ h1, o2 T _ h2, not_not] at hxS hxT hyS hyT hzT hzS
      exact ⟨⟨z, hzS, hzT⟩, ⟨p0, h1, h2⟩, ⟨x, hxT, hxS⟩, ⟨y, hyS, hyT⟩⟩
    · simp only [o2 S _ h1, o1 T _ h2, not_not] at hxS hxT hyS hyT hzT hzS
      exact ⟨⟨y, hyS, hyT⟩, ⟨x, hxS, hxT⟩, ⟨p0, h2, h1⟩, ⟨z, hzS, hzT⟩⟩
    · simp only [o2 S _ h1, o2 T _ h2] at hxS hxT hyS hyT hzT hzS
      exact ⟨⟨x, hxS, hxT⟩, ⟨y, hyS, hyT⟩, ⟨z, hzT, hzS⟩, ⟨p0, h1, h2⟩⟩
  have hex : ∀ x, ∃ r : Option F, (r = none ∧ ∀ S ∈ F, x ∉ o S) ∨
      (∃ S : F, r = some S ∧ x ∈ o S.1 ∧ ∀ T ∈ F, x ∈ o T → (o S.1).card ≤ (o T).card) := by
    intro x
    by_cases h : (F.filter (fun S => x ∈ o S)).Nonempty
    · obtain ⟨S, hS, hm⟩ := Finset.exists_min_image _ (fun S => (o S).card) h
      rw [Finset.mem_filter] at hS
      exact ⟨some ⟨S, hS.1⟩, Or.inr ⟨⟨S, hS.1⟩, rfl, hS.2, fun T hT hx =>
        hm T (Finset.mem_filter.2 ⟨hT, hx⟩)⟩⟩
    · refine ⟨none, Or.inl ⟨rfl, fun S hS hx => h ⟨S, Finset.mem_filter.2 ⟨hS, hx⟩⟩⟩⟩
  choose f hf using hex
  have half : ∀ x y, f x = f y → ∀ S ∈ F, x ∈ o S → y ∈ o S := by
    intro x y hxy S hS hx
    rcases hf x with ⟨_, h⟩ | ⟨U, hU, hxU, hUm⟩
    · exact absurd hx (h S hS)
    · rcases hf y with ⟨h, _⟩ | ⟨V, hV, hyV, _⟩
      · rw [hxy, h] at hU; exact absurd hU (by simp)
      · have hUV : U = V := by
          rw [hxy, hV] at hU
          exact (Option.some.inj hU).symm
        subst hUV
        exact chain U.1 U.2 S hS x hxU hx (hUm S hS hx) hyV
  exact ⟨f, fun x y h S hS => key x y S ⟨half x y h S hS, half y x h.symm S hS⟩⟩

theorem lo_card_supp {α : Type*} (m : α →₀ ℕ) : m.support.card ≤ m.degree := by
  rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

theorem lo_pig {n : ℕ} (m m' : Bnd n →₀ ℕ)
    (h : ∀ S ∈ m.support, ∀ T ∈ m.support, ¬ lo_X S.1 T.1)
    (h' : ∀ S ∈ m'.support, ∀ T ∈ m'.support, ¬ lo_X S.1 T.1)
    (hd : (m.degree + 1) * (m'.degree + 1) + 4 < n) (i j k l : Fin n) :
    ∃ x y : Fin n, x ≠ y ∧ (x ≠ i ∧ x ≠ j ∧ x ≠ k ∧ x ≠ l) ∧ (y ≠ i ∧ y ≠ j ∧ y ≠ k ∧ y ≠ l) ∧
      (∀ S ∈ m.support, (x ∈ S.1 ↔ y ∈ S.1)) ∧ (∀ S ∈ m'.support, (x ∈ S.1 ↔ y ∈ S.1)) := by
  classical
  have aux : ∀ m : Bnd n →₀ ℕ, (∀ S ∈ m.support, ∀ T ∈ m.support, ¬ lo_X S.1 T.1) →
      ∃ F : Finset (Finset (Fin n)), F.card ≤ m.degree ∧ ∃ f : Fin n → Option F,
        ∀ x y, f x = f y → ∀ S ∈ m.support, (x ∈ S.1 ↔ y ∈ S.1) := by
    intro m h
    refine ⟨m.support.image Subtype.val, Finset.card_image_le.trans (lo_card_supp m), ?_⟩
    obtain ⟨f, hf⟩ := lo_L1 (m.support.image Subtype.val) (by
      intro S hS T hT
      obtain ⟨S', hS', rfl⟩ := Finset.mem_image.1 hS
      obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hT
      exact h S' hS' T' hT')
    exact ⟨f, fun x y hxy S hS => hf x y hxy S.1 (Finset.mem_image_of_mem _ hS)⟩
  obtain ⟨F, hFc, f, hf⟩ := aux m h
  obtain ⟨F', hFc', f', hf'⟩ := aux m' h'
  let s : Finset (Fin n) := ({i, j, k, l} : Finset (Fin n))ᶜ
  have hs : n - 4 ≤ s.card := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := Finset.card_le_four (a := i) (b := j) (c := k) (d := l)
    omega
  have hc : (Finset.univ : Finset (Option F × Option F')).card < s.card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_option, Fintype.card_option,
      Fintype.card_coe, Fintype.card_coe]
    have : (F.card + 1) * (F'.card + 1) ≤ (m.degree + 1) * (m'.degree + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun x => (f x, f' x)) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  simp only [s, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
  rw [Prod.mk.injEq] at hxy
  exact ⟨x, y, hne, hx, hy, hf x y hxy.1, hf' x y hxy.2⟩

noncomputable def lo_ren (n : ℕ) : MvPolynomial (Bnd n) ℚ →ₐ[ℚ] MvPolynomial (lo_Q n) ℚ :=
  rename (fun S : Bnd n => lo_sy S.1)

noncomputable def lo_c {n : ℕ} (a : lo_Q n →₀ ℕ) : MvPolynomial (Bnd n) ℚ →ₗ[ℚ] ℚ :=
  (lcoeff ℚ a) ∘ₗ (lo_ren n).toLinearMap

theorem lo_c_apply {n : ℕ} (a : lo_Q n →₀ ℕ) (p : MvPolynomial (Bnd n) ℚ) :
    lo_c a p = coeff a (lo_ren n p) := rfl

noncomputable def lo_Phi {n : ℕ} (a b : lo_Q n →₀ ℕ) :
    MvPolynomial (Bnd n) ℚ →ₗ[ℚ] MvPolynomial (Bnd n) ℚ →ₗ[ℚ] ℚ :=
  ∑ s : Equiv.Perm (Fin n), ((Equiv.Perm.sign s : ℤ) : ℚ) •
    (LinearMap.mul ℚ ℚ).compl₁₂ (lo_c (lo_A s a)) (lo_c (lo_A s b))

theorem lo_Phi_apply {n : ℕ} (a b : lo_Q n →₀ ℕ) (p q : MvPolynomial (Bnd n) ℚ) :
    lo_Phi a b p q = ∑ s : Equiv.Perm (Fin n), ((Equiv.Perm.sign s : ℤ) : ℚ) *
      (lo_c (lo_A s a) p * lo_c (lo_A s b) q) := by
  simp only [lo_Phi, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compl₁₂_apply,
    LinearMap.mul_apply', smul_eq_mul]

theorem lo_Phi_swap {n : ℕ} (a b : lo_Q n →₀ ℕ) (p q : MvPolynomial (Bnd n) ℚ) :
    lo_Phi a b p q = lo_Phi b a q p := by
  rw [lo_Phi_apply, lo_Phi_apply]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem lo_c_ren {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : lo_Q n →₀ ℕ)
    (p : MvPolynomial (Bnd n) ℚ) : lo_c (lo_A σ a) (rename (permBnd σ) p) = lo_c a p := by
  rw [lo_c_apply, lo_c_apply]
  have h : lo_ren n (rename (permBnd σ) p) = rename (lo_a σ) (lo_ren n p) := by
    unfold lo_ren
    rw [rename_rename, rename_rename]
    congr 2
    funext S
    exact (lo_a_sy σ S.1).symm
  rw [h]
  exact coeff_rename_mapDomain _ (lo_a_inj σ) _ _

theorem lo_Phi_ren {n : ℕ} (a b : lo_Q n →₀ ℕ) (σ : Equiv.Perm (Fin n))
    (p q : MvPolynomial (Bnd n) ℚ) :
    lo_Phi a b (rename (permBnd σ) p) (rename (permBnd σ) q) =
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * lo_Phi a b p q := by
  rw [lo_Phi_apply, lo_Phi_apply, ← Equiv.sum_comp (Equiv.mulLeft σ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Equiv.coe_mulLeft, lo_A_mul, lo_A_mul, lo_c_ren, lo_c_ren, Equiv.Perm.sign_mul]
  push_cast
  ring

theorem lo_ren_X {n : ℕ} (S : Bnd n) : lo_ren n (X S) = X (lo_sy S.1) := by
  unfold lo_ren; rw [rename_X]

theorem lo_ren_mono {n : ℕ} (m : Bnd n →₀ ℕ) (c : ℚ) : lo_ren n (monomial m c) =
    monomial (m.mapDomain (fun S : Bnd n => lo_sy S.1)) c := by
  unfold lo_ren; rw [rename_monomial]

theorem lo_c_mono {n : ℕ} (a : lo_Q n →₀ ℕ) (m : Bnd n →₀ ℕ) (c : ℚ) : lo_c a (monomial m c) =
    if m.mapDomain (fun S : Bnd n => lo_sy S.1) = a then c else 0 := by
  classical
  rw [lo_c_apply, lo_ren_mono, coeff_monomial]

theorem lo_van1 {n : ℕ} (a : lo_Q n →₀ ℕ) (S T : Bnd n) (h : T.1 = S.1ᶜ)
    (p : MvPolynomial (Bnd n) ℚ) : lo_c a (p * (X S - X T)) = 0 := by
  have h2 : lo_sy T.1 = lo_sy S.1 := lo_sy_eq.2 (Or.inr h)
  rw [lo_c_apply, map_mul, map_sub, lo_ren_X, lo_ren_X, h2, sub_self, mul_zero, coeff_zero]

theorem lo_van2 {n : ℕ} (a : lo_Q n →₀ ℕ) (ha : lo_NC a) (S T : Bnd n) (h : lo_X S.1 T.1)
    (p : MvPolynomial (Bnd n) ℚ) : lo_c a (p * (X S * X T)) = 0 := by
  classical
  rw [lo_c_apply, map_mul, map_mul, lo_ren_X, lo_ren_X, ← mul_assoc, coeff_mul_X']
  split_ifs with h1
  · rw [coeff_mul_X']
    split_ifs with h2
    · refine absurd h (ha _ _ ?_ h1)
      rw [Finsupp.mem_support_iff] at h2 ⊢
      intro h3
      apply h2
      rw [Finsupp.tsub_apply, h3, Nat.zero_sub]
    · rfl
  · rfl

theorem lo_mono_mul {n : ℕ} (a : lo_Q n →₀ ℕ) (m : Bnd n →₀ ℕ) (c : ℚ) (S : Bnd n)
    (h : lo_c a (monomial m c * X S) ≠ 0) :
    m.degree + 1 = a.degree ∧ ∀ T ∈ m.support, lo_sy T.1 ∈ a.support := by
  classical
  have e : (monomial m c * X S : MvPolynomial (Bnd n) ℚ) =
      monomial (m + Finsupp.single S 1) c := by
    rw [X, monomial_mul, mul_one]
  rw [e, lo_c_mono] at h
  have h2 : (m + Finsupp.single S 1).mapDomain (fun S : Bnd n => lo_sy S.1) = a := by
    by_contra h3
    exact h (if_neg h3)
  constructor
  · rw [← h2, Finsupp.degree_mapDomain, map_add, Finsupp.degree_single]
  · intro T hT
    rw [← h2, Finsupp.mapDomain_add, Finsupp.mem_support_iff, Finsupp.add_apply]
    have h4 : m T ≤ m.mapDomain (fun S : Bnd n => lo_sy S.1) (lo_sy T.1) := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
      refine le_trans ?_ (Finset.single_le_sum (f := fun x => (Finsupp.single (lo_sy x.1) (m x))
        (lo_sy T.1)) (fun _ _ => Nat.zero_le _) hT)
      simp only [Finsupp.single_eq_same, le_refl]
    have h5 := Finsupp.mem_support_iff.1 hT
    omega

theorem lo_c_supp {n : ℕ} (a : lo_Q n →₀ ℕ) (m : Bnd n →₀ ℕ) (c : ℚ)
    (h : lo_c a (monomial m c) ≠ 0) :
    m.degree = a.degree ∧ ∀ T ∈ m.support, lo_sy T.1 ∈ a.support := by
  classical
  rw [lo_c_mono] at h
  have h2 : m.mapDomain (fun S : Bnd n => lo_sy S.1) = a := by
    by_contra h3
    exact h (if_neg h3)
  constructor
  · rw [← h2, Finsupp.degree_mapDomain]
  · intro T hT
    rw [← h2, Finsupp.mem_support_iff]
    have h4 : m T ≤ m.mapDomain (fun S : Bnd n => lo_sy S.1) (lo_sy T.1) := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
      refine le_trans ?_ (Finset.single_le_sum (f := fun x => (Finsupp.single (lo_sy x.1) (m x))
        (lo_sy T.1)) (fun _ _ => Nat.zero_le _) hT)
      simp only [Finsupp.single_eq_same, le_refl]
    have h5 := Finsupp.mem_support_iff.1 hT
    omega

theorem lo_swap_fix {n : ℕ} (x y : Fin n) (S : Bnd n) (h : x ∈ S.1 ↔ y ∈ S.1) :
    permBnd (Equiv.swap x y) S = S := by
  apply Subtype.ext
  ext z
  simp only [permBnd, Finset.mem_map_equiv, Equiv.symm_swap]
  rcases eq_or_ne z x with rfl | h1
  · rw [Equiv.swap_apply_left]; exact h.symm
  · rcases eq_or_ne z y with rfl | h2
    · rw [Equiv.swap_apply_right]; exact h
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem lo_swap_mono {n : ℕ} (x y : Fin n) (m : Bnd n →₀ ℕ) (c : ℚ)
    (h : ∀ S ∈ m.support, (x ∈ S.1 ↔ y ∈ S.1)) :
    rename (permBnd (Equiv.swap x y)) (monomial m c) = monomial m c := by
  rw [rename_monomial]
  congr 1
  rw [Finsupp.mapDomain_congr (g := id) (fun S hS => lo_swap_fix x y S (h S hS)),
    Finsupp.mapDomain_id]

theorem lo_swap_rel {n : ℕ} (x y i j k l : Fin n) (hx : x ≠ i ∧ x ≠ j ∧ x ≠ k ∧ x ≠ l)
    (hy : y ≠ i ∧ y ≠ j ∧ y ≠ k ∧ y ≠ l) :
    rename (permBnd (Equiv.swap x y))
      (∑ S : Bnd n with i ∈ S.1 ∧ j ∈ S.1 ∧ k ∉ S.1 ∧ l ∉ S.1, X S : MvPolynomial (Bnd n) ℚ) =
      ∑ S : Bnd n with i ∈ S.1 ∧ j ∈ S.1 ∧ k ∉ S.1 ∧ l ∉ S.1, X S := by
  rw [map_sum]
  simp only [rename_X]
  have hinv : ∀ S : Bnd n, permBnd (Equiv.swap x y) (permBnd (Equiv.swap x y) S) = S := by
    intro S
    apply Subtype.ext
    ext z
    simp only [permBnd, Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_self]
  have hmem : ∀ (z : Fin n) (S : Bnd n), z ≠ x → z ≠ y →
      (z ∈ (permBnd (Equiv.swap x y) S).1 ↔ z ∈ S.1) := by
    intro z S h1 h2
    simp only [permBnd, Finset.mem_map_equiv, Equiv.symm_swap]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hm : ∀ S : Bnd n, S ∈ (Finset.univ.filter fun S : Bnd n =>
      i ∈ S.1 ∧ j ∈ S.1 ∧ k ∉ S.1 ∧ l ∉ S.1) → permBnd (Equiv.swap x y) S ∈
      (Finset.univ.filter fun S : Bnd n => i ∈ S.1 ∧ j ∈ S.1 ∧ k ∉ S.1 ∧ l ∉ S.1) := by
    intro S hS
    rw [Finset.mem_filter] at hS ⊢
    rw [hmem i S hx.1.symm hy.1.symm, hmem j S hx.2.1.symm hy.2.1.symm,
      hmem k S hx.2.2.1.symm hy.2.2.1.symm, hmem l S hx.2.2.2.symm hy.2.2.2.symm]
    exact ⟨Finset.mem_univ _, hS.2⟩
  exact Finset.sum_bij' (fun S _ => permBnd (Equiv.swap x y) S)
    (fun S _ => permBnd (Equiv.swap x y) S) hm hm (fun S _ => hinv S) (fun S _ => hinv S)
    (fun S _ => rfl)

theorem lo_van3 {n : ℕ} (a b : lo_Q n →₀ ℕ) (ha : lo_NC a) (hb : lo_NC b)
    (hd : a.degree * (b.degree + 1) + 4 < n) (i j k l : Fin n) (p q : MvPolynomial (Bnd n) ℚ) :
    lo_Phi a b (p * ((∑ S : Bnd n with i ∈ S.1 ∧ j ∈ S.1 ∧ k ∉ S.1 ∧ l ∉ S.1, X S) -
          (∑ S : Bnd n with i ∈ S.1 ∧ k ∈ S.1 ∧ j ∉ S.1 ∧ l ∉ S.1, X S))) q = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p p' hp hp' => rw [add_mul, map_add, LinearMap.add_apply, hp, hp', add_zero]
  | monomial m c =>
  induction q using MvPolynomial.induction_on' with
  | add q q' hq hq' => rw [map_add, hq, hq', add_zero]
  | monomial m' c' =>
  set R : MvPolynomial (Bnd n) ℚ :=
    (∑ S : Bnd n with i ∈ S.1 ∧ j ∈ S.1 ∧ k ∉ S.1 ∧ l ∉ S.1, X S) -
          (∑ S : Bnd n with i ∈ S.1 ∧ k ∈ S.1 ∧ j ∉ S.1 ∧ l ∉ S.1, X S) with hR
  by_cases hex : ∃ s : Equiv.Perm (Fin n), lo_c (lo_A s a) (monomial m c * R) ≠ 0 ∧
      lo_c (lo_A s b) (monomial m' c') ≠ 0
  · obtain ⟨s, h1, h2⟩ := hex
    obtain ⟨S, hS⟩ : ∃ S, lo_c (lo_A s a) (monomial m c * X S) ≠ 0 := by
      by_contra! hz
      apply h1
      rw [hR, mul_sub, Finset.mul_sum, Finset.mul_sum, map_sub, map_sum, map_sum,
        Finset.sum_eq_zero (fun S _ => hz S), Finset.sum_eq_zero (fun S _ => hz S), sub_zero]
    obtain ⟨d1, u1⟩ := lo_mono_mul _ _ _ _ hS
    obtain ⟨d2, u2⟩ := lo_c_supp _ _ _ h2
    have na := lo_NC_A s ha
    have nb := lo_NC_A s hb
    have da : (lo_A s a).degree = a.degree := Finsupp.degree_mapDomain _ _
    have db : (lo_A s b).degree = b.degree := Finsupp.degree_mapDomain _ _
    obtain ⟨x, y, hne, hx, hy, e1, e2⟩ := lo_pig m m'
      (fun S hS T hT => na _ _ (u1 S hS) (u1 T hT)) (fun S hS T hT => nb _ _ (u2 S hS) (u2 T hT))
      (by rw [d1, d2, da, db]; exact hd) i j k l
    have h3 := lo_Phi_ren a b (Equiv.swap x y) (monomial m c * R) (monomial m' c')
    have h4 : rename (permBnd (Equiv.swap x y)) R = R := by
      rw [hR, map_sub, lo_swap_rel x y i j k l hx hy,
        lo_swap_rel x y i k j l ⟨hx.1, hx.2.2.1, hx.2.1, hx.2.2.2⟩
          ⟨hy.1, hy.2.2.1, hy.2.1, hy.2.2.2⟩]
    rw [map_mul, lo_swap_mono x y m c e1, lo_swap_mono x y m' c' e2, h4,
      Equiv.Perm.sign_swap hne] at h3
    push_cast at h3
    linarith
  · rw [lo_Phi_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h1 : lo_c (lo_A s a) (monomial m c * R) = 0
    · rw [h1, zero_mul, mul_zero]
    · have h2 : lo_c (lo_A s b) (monomial m' c') = 0 := by
        by_contra h2
        exact hex ⟨s, h1, h2⟩
      rw [h2, mul_zero, mul_zero]

theorem lo_van {n : ℕ} (a b : lo_Q n →₀ ℕ) (ha : lo_NC a) (hb : lo_NC b)
    (hd : a.degree * (b.degree + 1) + 4 < n) (g : MvPolynomial (Bnd n) ℚ) (hg : g ∈ keelRels n)
    (p q : MvPolynomial (Bnd n) ℚ) : lo_Phi a b (p * g) q = 0 := by
  rcases hg with (⟨S, T, h, rfl⟩ | ⟨S, T, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ⟨w, hw⟩, rfl⟩) |
    ⟨i, j, k, l, _, _, _, _, _, _, rfl⟩
  · rw [lo_Phi_apply]
    exact Finset.sum_eq_zero fun s _ => by rw [lo_van1 _ S T h, zero_mul, mul_zero]
  · have hX : lo_X S.1 T.1 := by
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union,
        not_or] at hx hy hz hw
      exact ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ⟨w, hw⟩⟩
    rw [lo_Phi_apply]
    exact Finset.sum_eq_zero fun s _ => by
      rw [lo_van2 _ (lo_NC_A s ha) S T hX, zero_mul, mul_zero]
  · exact lo_van3 a b ha hb hd i j k l p q

theorem lo_ren_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : MvPolynomial (Bnd n) ℚ) :
    rename (permBnd σ) (rename (permBnd σ⁻¹) p) = p := by
  rw [rename_rename]
  have : permBnd σ ∘ permBnd σ⁻¹ = id := by
    funext S
    apply Subtype.ext
    ext z
    simp only [permBnd, Function.comp, Finset.mem_map_equiv, id]
    rw [show (Equiv.symm σ⁻¹) ((Equiv.symm σ) z) = z from Equiv.apply_symm_apply σ z]
  rw [this, rename_id_apply]

theorem lo_ideal {n : ℕ} (a b : lo_Q n →₀ ℕ) (ha : lo_NC a) (hb : lo_NC b)
    (hd : a.degree * (b.degree + 1) + 4 < n) (g : MvPolynomial (Bnd n) ℚ) (hg : g ∈ keelIdeal n) :
    ∀ p q : MvPolynomial (Bnd n) ℚ, lo_Phi a b (p * g) q = 0 := by
  unfold keelIdeal at hg
  refine Submodule.span_induction (p := fun g _ => ∀ p q : MvPolynomial (Bnd n) ℚ,
    lo_Phi a b (p * g) q = 0) ?_ ?_ ?_ ?_ hg
  · intro x hx p q
    obtain ⟨σ, g, hg, rfl⟩ := Set.mem_iUnion.1 hx
    have h := lo_Phi_ren a b σ (rename (permBnd σ⁻¹) p * g) (rename (permBnd σ⁻¹) q)
    rw [map_mul, lo_ren_inv, lo_ren_inv, lo_van a b ha hb hd g hg, mul_zero] at h
    exact h
  · intro p q
    rw [mul_zero, map_zero, LinearMap.zero_apply]
  · intro x y _ _ hx hy p q
    rw [mul_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
  · intro r x _ hx p q
    rw [smul_eq_mul, ← mul_assoc, hx]

theorem lo_desc {n : ℕ} (a b : lo_Q n →₀ ℕ) (ha : lo_NC a) (hb : lo_NC b)
    (hd : a.degree * (b.degree + 1) + 4 < n) (hd' : b.degree * (a.degree + 1) + 4 < n) (i l : ℕ) :
    ∃ φ : Module.Dual ℚ (H n i ⊗[ℚ] H n l), φ ∈ Sg n i l ∧
      ∀ (x : H n i) (y : H n l) (p q : MvPolynomial (Bnd n) ℚ),
        (x : KeelRing n) = Ideal.Quotient.mk (keelIdeal n) p →
        (y : KeelRing n) = Ideal.Quotient.mk (keelIdeal n) q → φ (x ⊗ₜ[ℚ] y) = lo_Phi a b p q := by
  let π : MvPolynomial (Bnd n) ℚ →ₗ[ℚ] KeelRing n :=
    (Ideal.Quotient.mkₐ ℚ (keelIdeal n)).toLinearMap
  have hπ : ∀ p, π p = Ideal.Quotient.mk (keelIdeal n) p := fun _ => rfl
  obtain ⟨c, hc⟩ := LinearMap.exists_rightInverse_of_surjective π
    (LinearMap.range_eq_top.2 (Ideal.Quotient.mk_surjective))
  have hc' : ∀ x, Ideal.Quotient.mk (keelIdeal n) (c x) = x := fun x => LinearMap.congr_fun hc x
  have h0 : ∀ g ∈ keelIdeal n, ∀ q, lo_Phi a b g q = 0 := fun g hg q => by
    have := lo_ideal a b ha hb hd g hg 1 q
    rwa [one_mul] at this
  have h0' : ∀ g ∈ keelIdeal n, ∀ q, lo_Phi a b q g = 0 := fun g hg q => by
    have := lo_ideal b a hb ha hd' g hg 1 q
    rwa [one_mul, lo_Phi_swap] at this
  have hw : ∀ p p' q q', Ideal.Quotient.mk (keelIdeal n) p = Ideal.Quotient.mk (keelIdeal n) p' →
      Ideal.Quotient.mk (keelIdeal n) q = Ideal.Quotient.mk (keelIdeal n) q' →
      lo_Phi a b p q = lo_Phi a b p' q' := by
    intro p p' q q' h1 h2
    have e1 := h0 _ (Ideal.Quotient.eq.1 h1) q
    have e2 := h0' _ (Ideal.Quotient.eq.1 h2) p'
    rw [map_sub, LinearMap.sub_apply] at e1
    rw [map_sub] at e2
    linarith
  let φ : Module.Dual ℚ (H n i ⊗[ℚ] H n l) := TensorProduct.lift
    ((lo_Phi a b).compl₁₂ (c ∘ₗ (H n i).subtype) (c ∘ₗ (H n l).subtype))
  have hφ : ∀ (x : H n i) (y : H n l) (p q : MvPolynomial (Bnd n) ℚ),
        (x : KeelRing n) = Ideal.Quotient.mk (keelIdeal n) p →
        (y : KeelRing n) = Ideal.Quotient.mk (keelIdeal n) q →
        φ (x ⊗ₜ[ℚ] y) = lo_Phi a b p q := by
    intro x y p q hx hy
    have : φ (x ⊗ₜ[ℚ] y) = lo_Phi a b (c x) (c y) := by
      simp only [φ, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
        Submodule.subtype_apply]
    rw [this]
    exact hw _ _ _ _ ((hc' _).trans hx) ((hc' _).trans hy)
  refine ⟨φ, ?_, hφ⟩
  intro σ
  apply TensorProduct.ext'
  intro x y
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.smul_apply, smul_eq_mul]
  rw [hφ x y (c x) (c y) (hc' _).symm (hc' _).symm]
  rw [hφ (actH σ i x) (actH σ l y) (rename (permBnd σ) (c x)) (rename (permBnd σ) (c y)), lo_Phi_ren]
  · have : ((actH σ i x : H n i) : KeelRing n) = act σ (x : KeelRing n) := rfl
    rw [this]
    conv_lhs => rw [← hc' (x : KeelRing n)]
    rfl
  · have : ((actH σ l y : H n l) : KeelRing n) = act σ (y : KeelRing n) := rfl
    rw [this]
    conv_lhs => rw [← hc' (y : KeelRing n)]
    rfl

theorem lo_finite_H (n k : ℕ) : Module.Finite ℚ (H n k) :=
  Module.Finite.iff_fg.2 ((homogeneousSubmodule_fg (σ := Bnd n) (R := ℚ) k).map _)

noncomputable def lo_top {V : Type} (T : RT V) : V := T.top.choose

theorem lo_le_top {V : Type} (T : RT V) (u : V) : T.le u (lo_top T) := T.top.choose_spec u

theorem lo_top_le {V : Type} (T : RT V) {v : V} (h : T.le (lo_top T) v) : v = lo_top T :=
  T.antisymm _ _ (lo_le_top T v) h

theorem lo_le_iff {V : Type} (T : RT V) (u v : V) :
    T.le u v ↔ ∀ w, w ≠ lo_top T → T.le v w → T.le u w := by
  constructor
  · intro h w _ hw
    exact T.trans _ _ _ h hw
  · intro h
    by_cases hv : v = lo_top T
    · rw [hv]; exact lo_le_top T u
    · exact h v hv (T.refl v)

open Classical in
noncomputable def lo_E {n : ℕ} {V : Type} (π : Fin n → V) (T : RT V) (v : V) : Finset (Fin n) :=
  Finset.univ.filter (fun x => T.le (π x) v)

theorem lo_mem_E {n : ℕ} {V : Type} (π : Fin n → V) (T : RT V) (v : V) (x : Fin n) :
    x ∈ lo_E π T v ↔ T.le (π x) v := by
  simp only [lo_E, Finset.mem_filter, Finset.mem_univ, true_and]

open Classical in
noncomputable def lo_ex {n : ℕ} {V : Type} [Fintype V] (π : Fin n → V) (T : RT V) :
    lo_Q n →₀ ℕ :=
  ∑ v ∈ Finset.univ.filter (fun v => v ≠ lo_top T), Finsupp.single (lo_sy (lo_E π T v)) 1

theorem lo_ex_degree {n : ℕ} {V : Type} [Fintype V] (π : Fin n → V) (T : RT V) :
    (lo_ex π T).degree = Fintype.card V - 1 := by
  classical
  unfold lo_ex
  rw [map_sum]
  simp only [Finsupp.degree_single]
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_ne', Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ]

theorem lo_ex_supp {n : ℕ} {V : Type} [Fintype V] (π : Fin n → V) (T : RT V) (q : lo_Q n) :
    q ∈ (lo_ex π T).support ↔ ∃ v, v ≠ lo_top T ∧ q = lo_sy (lo_E π T v) := by
  classical
  rw [Finsupp.mem_support_iff]
  unfold lo_ex
  rw [Finsupp.finsetSum_apply]
  constructor
  · intro h
    obtain ⟨v, hv, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨v, (Finset.mem_filter.1 hv).2, ?_⟩
    by_contra h3
    exact h2 (Finsupp.single_eq_of_ne h3)
  · rintro ⟨v, hv, rfl⟩ h
    have := (Finset.sum_eq_zero_iff.1 h) v (Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩)
    rw [Finsupp.single_eq_same] at this
    exact one_ne_zero this

theorem lo_X_compl {n : ℕ} {S T : Finset (Fin n)} (h : lo_X Sᶜ T) : lo_X S T := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ⟨w, hw⟩⟩ := h
  simp only [Finset.mem_compl, not_not] at hx hy hz hw
  exact ⟨⟨z, hz.2, hz.1⟩, ⟨w, hw⟩, ⟨x, hx.2, hx.1⟩, ⟨y, hy⟩⟩

theorem lo_X_symm {n : ℕ} {S T : Finset (Fin n)} (h : lo_X S T) : lo_X T S := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, ⟨w, hw⟩⟩ := h
  exact ⟨⟨x, hx.2, hx.1⟩, ⟨z, hz⟩, ⟨y, hy⟩, ⟨w, hw.2, hw.1⟩⟩

theorem lo_ex_NC {n : ℕ} {V : Type} [Fintype V] (π : Fin n → V) (T : RT V) :
    lo_NC (lo_ex π T) := by
  intro S S' hS hS' hX
  obtain ⟨v, _, hv⟩ := (lo_ex_supp π T _).1 hS
  obtain ⟨w, _, hw⟩ := (lo_ex_supp π T _).1 hS'
  have h1 : lo_X (lo_E π T v) S' := by
    rcases lo_sy_eq.1 hv with h | h
    · rwa [h] at hX
    · rw [h] at hX; exact lo_X_compl hX
  have h2 : lo_X (lo_E π T w) (lo_E π T v) := by
    have h1 := lo_X_symm h1
    rcases lo_sy_eq.1 hw with h | h
    · rwa [h] at h1
    · rw [h] at h1; exact lo_X_compl h1
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, _⟩ := h2
  simp only [lo_mem_E] at hx hy hz
  rcases T.chain _ _ _ hx.1 hx.2 with h | h
  · exact hy.2 (T.trans _ _ _ hy.1 h)
  · exact hz.2 (T.trans _ _ _ hz.1 h)

theorem lo_move {n : ℕ} {V : Type} [Fintype V] (π : Fin n → V) (T T' : RT V)
    (s : Equiv.Perm (Fin n)) (h : lo_A s (lo_ex π T) = lo_ex π T') (v : V) (hv : v ≠ lo_top T) :
    ∃ w, w ≠ lo_top T' ∧ ((∀ x, T.le (π x) v ↔ T'.le (π (s x)) w) ∨
      (∀ x, T.le (π x) v ↔ ¬ T'.le (π (s x)) w)) := by
  have h1 : lo_sy (lo_E π T v) ∈ (lo_ex π T).support := (lo_ex_supp π T _).2 ⟨v, hv, rfl⟩
  have h2 : lo_a s (lo_sy (lo_E π T v)) ∈ (lo_ex π T').support := by
    rw [← h, Finsupp.mem_support_iff, lo_A, Finsupp.mapDomain_apply (lo_a_inj s)]
    exact Finsupp.mem_support_iff.1 h1
  rw [lo_a_sy] at h2
  obtain ⟨w, hw, h3⟩ := (lo_ex_supp π T' _).1 h2
  have h4 : ∀ x, T.le (π x) v ↔ s x ∈ (lo_E π T v).map s.toEmbedding := by
    intro x
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply, lo_mem_E]
  refine ⟨w, hw, ?_⟩
  rcases lo_sy_eq.1 h3 with h5 | h5
  · left; intro x; rw [h4, h5, lo_mem_E]
  · right; intro x; rw [h4, h5, Finset.mem_compl, lo_mem_E]

theorem lo_A_inv {n : ℕ} (s : Equiv.Perm (Fin n)) (a b : lo_Q n →₀ ℕ) (h : lo_A s a = b) :
    lo_A s⁻¹ b = a := by
  rw [← h, ← lo_A_mul, inv_mul_cancel, lo_A_one]

theorem lo_move' {n : ℕ} {V : Type} [Fintype V] (π : Fin n → V) (T T' : RT V)
    (s : Equiv.Perm (Fin n)) (h : lo_A s (lo_ex π T) = lo_ex π T') (w : V) (hw : w ≠ lo_top T') :
    ∃ v, v ≠ lo_top T ∧ ((∀ x, T'.le (π (s x)) w ↔ T.le (π x) v) ∨
      (∀ x, T'.le (π (s x)) w ↔ ¬ T.le (π x) v)) := by
  obtain ⟨v, hv, h1⟩ := lo_move π T' T s⁻¹ (lo_A_inv s _ _ h) w hw
  have h2 : ∀ x, s⁻¹ (s x) = x := fun x => Equiv.symm_apply_apply s x
  refine ⟨v, hv, h1.imp (fun h x => ?_) (fun h x => ?_)⟩
  · have := h (s x); rwa [h2] at this
  · have := h (s x); rwa [h2] at this

theorem lo_row {n : ℕ} {V : Type} [Fintype V] (π : Fin n → V) (T T' : RT V)
    (s : Equiv.Perm (Fin n)) (h : lo_A s (lo_ex π T) = lo_ex π T') (x y : Fin n)
    (hxy : π x = π y) : π (s x) = π (s y) := by
  have key : ∀ w, w ≠ lo_top T' → (T'.le (π (s x)) w ↔ T'.le (π (s y)) w) := by
    intro w hw
    obtain ⟨v, _, h1 | h1⟩ := lo_move' π T T' s h w hw
    · rw [h1, h1, hxy]
    · rw [h1, h1, hxy]
  apply T'.antisymm
  · rw [lo_le_iff]; exact fun w hw h => (key w hw).2 h
  · rw [lo_le_iff]; exact fun w hw h => (key w hw).1 h

theorem lo_iso {n : ℕ} {V : Type} [Fintype V] (π : Fin n → V) (hπ : Function.Surjective π)
    (T T' : RT V) (s : Equiv.Perm (Fin n)) (h : lo_A s (lo_ex π T) = lo_ex π T') (x0 : Fin n)
    (h0 : π x0 = lo_top T) (h0' : π (s x0) = lo_top T') : T.Iso T' := by
  obtain ⟨g, hg⟩ := hπ.hasRightInverse
  have m1 : ∀ v, v ≠ lo_top T → ∃ w, w ≠ lo_top T' ∧
      (∀ x, T.le (π x) v ↔ T'.le (π (s x)) w) := by
    intro v hv
    obtain ⟨w, hw, h1 | h1⟩ := lo_move π T T' s h v hv
    · exact ⟨w, hw, h1⟩
    · have h2 := h1 x0
      rw [h0, h0'] at h2
      exact absurd (lo_top_le T (h2.2 fun h3 => hw (lo_top_le T' h3))) hv
  have m2 : ∀ w, w ≠ lo_top T' → ∃ v, v ≠ lo_top T ∧
      (∀ x, T'.le (π (s x)) w ↔ T.le (π x) v) := by
    intro w hw
    obtain ⟨v, hv, h1 | h1⟩ := lo_move' π T T' s h w hw
    · exact ⟨v, hv, h1⟩
    · have h2 := h1 x0
      rw [h0, h0'] at h2
      exact absurd (lo_top_le T' (h2.2 fun h3 => hv (lo_top_le T h3))) hw
  let e : V → V := fun u => π (s (g u))
  have he : ∀ u v, T.le u v ↔ T'.le (e u) (e v) := by
    intro u v
    rw [lo_le_iff T, lo_le_iff T']
    constructor
    · intro h1 w hw hvw
      obtain ⟨v', hv', h2⟩ := m2 w hw
      have h3 := (h2 (g v)).1 hvw
      rw [hg] at h3
      apply (h2 (g u)).2
      rw [hg]
      exact h1 v' hv' h3
    · intro h1 w hw hvw
      obtain ⟨v', hv', h2⟩ := m1 w hw
      have h3 := h2 (g v)
      have h4 := h2 (g u)
      rw [hg] at h3 h4
      exact h4.2 (h1 v' hv' (h3.1 hvw))
  have hinj : Function.Injective e := by
    intro u v huv
    apply T.antisymm
    · rw [he, huv]; exact T'.refl _
    · rw [he, huv]; exact T'.refl _
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj), he⟩

theorem lo_units (u : ℤˣ) (j : ℕ) (hj : Even j) : u ^ j = 1 := by
  obtain ⟨k, rfl⟩ := hj
  rw [pow_add]
  exact Int.units_mul_self _

theorem lo_sign_grid (j k : ℕ) (hj : Even j) (hk : Even k) (t : Equiv.Perm (Fin j × Fin k))
    (h1 : ∀ x y, x.1 = y.1 → (t x).1 = (t y).1) (h2 : ∀ x y, x.2 = y.2 → (t x).2 = (t y).2) :
    Equiv.Perm.sign t = 1 := by
  rcases isEmpty_or_nonempty (Fin j × Fin k) with he | ⟨⟨a0, b0⟩⟩
  · rw [Subsingleton.elim t 1, map_one]
  let α : Fin j → Fin j := fun a => (t (a, b0)).1
  let β : Fin k → Fin k := fun b => (t (a0, b)).2
  have ht : ∀ a b, t (a, b) = (α a, β b) := fun a b =>
    Prod.ext (h1 (a, b) (a, b0) rfl) (h2 (a, b) (a0, b) rfl)
  have hα : Function.Surjective α := by
    intro a'
    obtain ⟨⟨a, b⟩, h⟩ := t.surjective (a', b0)
    rw [ht] at h
    exact ⟨a, congrArg Prod.fst h⟩
  have hβ : Function.Surjective β := by
    intro b'
    obtain ⟨⟨a, b⟩, h⟩ := t.surjective (a0, b')
    rw [ht] at h
    exact ⟨b, congrArg Prod.snd h⟩
  let α' : Equiv.Perm (Fin j) := Equiv.ofBijective α (Finite.surjective_iff_bijective.1 hα)
  let β' : Equiv.Perm (Fin k) := Equiv.ofBijective β (Finite.surjective_iff_bijective.1 hβ)
  have : t = Equiv.prodCongrLeft (fun _ : Fin k => α') *
      Equiv.prodCongrRight (fun _ : Fin j => β') := by
    ext1 ⟨a, b⟩
    rw [ht]
    rfl
  rw [this, Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_prodCongrRight,
    Finset.prod_const, Finset.prod_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fin, lo_units _ _ hj, lo_units _ _ hk, one_mul]

theorem lo_bnd {n : ℕ} (S : Finset (Fin n)) (x y z w : Fin n) (hxy : x ≠ y) (hzw : z ≠ w)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∉ S) (hw : w ∉ S) : 2 ≤ S.card ∧ S.card + 2 ≤ n := by
  have h1 : 1 < S.card := Finset.one_lt_card.2 ⟨x, hx, y, hy, hxy⟩
  have h2 : 1 < Sᶜ.card := Finset.one_lt_card.2
    ⟨z, Finset.mem_compl.2 hz, w, Finset.mem_compl.2 hw, hzw⟩
  have h3 := Finset.card_add_card_compl S
  rw [Fintype.card_fin] at h3
  omega

theorem lo_lift {n : ℕ} {V : Type} [Fintype V] (π : Fin n → V)
    (hπ : ∀ v, ∃ x y, x ≠ y ∧ π x = v ∧ π y = v) (T : RT V) :
    ∃ m : Bnd n →₀ ℕ, m.mapDomain (fun S : Bnd n => lo_sy S.1) = lo_ex π T := by
  classical
  have hb : ∀ v, v ≠ lo_top T → ∃ S : Bnd n, S.1 = lo_E π T v := by
    intro v hv
    obtain ⟨x, y, hxy, hx, hy⟩ := hπ v
    obtain ⟨z, w, hzw, hz, hw⟩ := hπ (lo_top T)
    refine ⟨⟨lo_E π T v, lo_bnd _ x y z w hxy hzw ?_ ?_ ?_ ?_⟩, rfl⟩
    · rw [lo_mem_E, hx]; exact T.refl v
    · rw [lo_mem_E, hy]; exact T.refl v
    · rw [lo_mem_E, hz]; exact fun h => hv (lo_top_le T h)
    · rw [lo_mem_E, hw]; exact fun h => hv (lo_top_le T h)
  have hb' : ∀ v, ∃ m : Bnd n →₀ ℕ, v ≠ lo_top T →
      m.mapDomain (fun S : Bnd n => lo_sy S.1) = Finsupp.single (lo_sy (lo_E π T v)) 1 := by
    intro v
    by_cases hv : v = lo_top T
    · exact ⟨0, fun h => absurd hv h⟩
    · obtain ⟨S, hS⟩ := hb v hv
      exact ⟨Finsupp.single S 1, fun _ => by rw [Finsupp.mapDomain_single, hS]⟩
  choose m hm using hb'
  refine ⟨∑ v ∈ Finset.univ.filter (fun v => v ≠ lo_top T), m v, ?_⟩
  rw [Finsupp.mapDomain_finsetSum]
  exact Finset.sum_congr rfl fun v hv => hm v (Finset.mem_filter.1 hv).2

theorem lo_Phi_val {n : ℕ} (a b a' b' : lo_Q n →₀ ℕ) (m m' : Bnd n →₀ ℕ)
    (hm : m.mapDomain (fun S : Bnd n => lo_sy S.1) = a')
    (hm' : m'.mapDomain (fun S : Bnd n => lo_sy S.1) = b') :
    lo_Phi a b (monomial m 1) (monomial m' 1) = ∑ s : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign s : ℤ) : ℚ) *
        ((if a' = lo_A s a then 1 else 0) * (if b' = lo_A s b then 1 else 0)) := by
  classical
  rw [lo_Phi_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [lo_c_mono, lo_c_mono, hm, hm']

theorem lo_Phi_zero {n : ℕ} (a b a' b' : lo_Q n →₀ ℕ) (m m' : Bnd n →₀ ℕ)
    (hm : m.mapDomain (fun S : Bnd n => lo_sy S.1) = a')
    (hm' : m'.mapDomain (fun S : Bnd n => lo_sy S.1) = b')
    (h : ¬ ∃ s, lo_A s a = a' ∧ lo_A s b = b') :
    lo_Phi a b (monomial m 1) (monomial m' 1) = 0 := by
  classical
  rw [lo_Phi_val a b a' b' m m' hm hm']
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases h1 : a' = lo_A s a
  · rw [if_neg (fun h2 : b' = lo_A s b => h ⟨s, h1.symm, h2.symm⟩), mul_zero, mul_zero]
  · rw [if_neg h1, zero_mul, mul_zero]

theorem lo_Phi_ne {n : ℕ} (a b : lo_Q n →₀ ℕ) (m m' : Bnd n →₀ ℕ)
    (hm : m.mapDomain (fun S : Bnd n => lo_sy S.1) = a)
    (hm' : m'.mapDomain (fun S : Bnd n => lo_sy S.1) = b)
    (h : ∀ s, lo_A s a = a → lo_A s b = b → Equiv.Perm.sign s = 1) :
    lo_Phi a b (monomial m 1) (monomial m' 1) ≠ 0 := by
  classical
  rw [lo_Phi_val a b a b m m' hm hm']
  apply ne_of_gt
  have hv : ∀ s : Equiv.Perm (Fin n), ((Equiv.Perm.sign s : ℤ) : ℚ) *
        ((if a = lo_A s a then 1 else 0) * (if b = lo_A s b then 1 else 0)) =
      if a = lo_A s a ∧ b = lo_A s b then 1 else 0 := by
    intro s
    by_cases h1 : a = lo_A s a
    · by_cases h2 : b = lo_A s b
      · rw [h s h1.symm h2.symm, if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
        norm_num
      · rw [if_neg h2, if_neg (fun h3 : a = lo_A s a ∧ b = lo_A s b => h2 h3.2), mul_zero, mul_zero]
    · rw [if_neg h1, if_neg (fun h3 : a = lo_A s a ∧ b = lo_A s b => h1 h3.1),
        zero_mul, mul_zero]
  simp only [hv]
  refine Finset.sum_pos' (fun s _ => ?_) ⟨1, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact zero_le_one
    · exact le_rfl
  · rw [lo_A_one, lo_A_one, if_pos ⟨rfl, rfl⟩]
    exact zero_lt_one

theorem sg_lower (j : ℕ) (hj : Even j) (h6 : 6 ≤ j) (K K' : ℕ)
    (F : Fin K → RT (Fin j)) (F' : Fin K' → RT (Fin (j + 2)))
    (hF : ∀ a b, (F a).Iso (F b) → a = b) (hF' : ∀ a b, (F' a).Iso (F' b) → a = b) :
    K * K' ≤ (j * (j + 2)) * Module.finrank ℚ (Sg (j * (j + 2)) (j - 1) (j + 1)) := by
  classical
  let G : Fin j × Fin (j + 2) ≃ Fin (j * (j + 2)) := finProdFinEquiv
  let π : Fin (j * (j + 2)) → Fin j := fun x => (G.symm x).1
  let π' : Fin (j * (j + 2)) → Fin (j + 2) := fun x => (G.symm x).2
  have hG : ∀ a b, π (G (a, b)) = a := fun a b => by simp only [π, Equiv.symm_apply_apply]
  have hG' : ∀ a b, π' (G (a, b)) = b := fun a b => by simp only [π', Equiv.symm_apply_apply]
  have p2 : ∀ v, ∃ x y, x ≠ y ∧ π x = v ∧ π y = v := by
    intro v
    refine ⟨G (v, ⟨0, by omega⟩), G (v, ⟨1, by omega⟩), ?_, hG _ _, hG _ _⟩
    intro h
    have := congrArg (fun p => p.2.1) (G.injective h)
    exact absurd this (by norm_num)
  have p2' : ∀ v, ∃ x y, x ≠ y ∧ π' x = v ∧ π' y = v := by
    intro v
    refine ⟨G (⟨0, by omega⟩, v), G (⟨1, by omega⟩, v), ?_, hG' _ _, hG' _ _⟩
    intro h
    have := congrArg (fun p => p.1.1) (G.injective h)
    exact absurd this (by norm_num)
  have hs : Function.Surjective π := fun v => (p2 v).imp fun x h => h.choose_spec.2.1
  have hs' : Function.Surjective π' := fun v => (p2' v).imp fun x h => h.choose_spec.2.1
  let I := Fin K × Fin K'
  let A : I → (lo_Q (j * (j + 2)) →₀ ℕ) := fun p => lo_ex π (F p.1)
  let B : I → (lo_Q (j * (j + 2)) →₀ ℕ) := fun p => lo_ex π' (F' p.2)
  have dA : ∀ p, (A p).degree = j - 1 := fun p => by
    simp only [A]; rw [lo_ex_degree, Fintype.card_fin]
  have dB : ∀ p, (B p).degree = j + 1 := fun p => by
    simp only [B]; rw [lo_ex_degree, Fintype.card_fin]; rfl
  have n1 : (j - 1) * (j + 1 + 1) + 4 < j * (j + 2) := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 6 := ⟨j - 6, by omega⟩
    rw [show k + 6 - 1 = k + 5 by omega]
    nlinarith
  have n2 : (j + 1) * (j - 1 + 1) + 4 < j * (j + 2) := by
    rw [show j - 1 + 1 = j by omega]
    nlinarith
  have hφ := fun p : I => lo_desc (A p) (B p) (lo_ex_NC _ _) (lo_ex_NC _ _)
    (by rw [dA, dB]; exact n1) (by rw [dA, dB]; exact n2) (j - 1) (j + 1)
  choose φ hφS hφ using hφ
  have hM := fun p : I => lo_lift π p2 (F p.1)
  have hM' := fun p : I => lo_lift π' p2' (F' p.2)
  choose M hM using hM
  choose M' hM' using hM'
  have dM : ∀ p, (M p).degree = j - 1 := fun p => by
    have := congrArg Finsupp.degree (hM p)
    rw [Finsupp.degree_mapDomain] at this
    exact this.trans (dA p)
  have dM' : ∀ p, (M' p).degree = j + 1 := fun p => by
    have := congrArg Finsupp.degree (hM' p)
    rw [Finsupp.degree_mapDomain] at this
    exact this.trans (dB p)
  let x : I → H (j * (j + 2)) (j - 1) := fun p =>
    ⟨Ideal.Quotient.mk _ (monomial (M p) 1), ⟨monomial (M p) 1,
      isHomogeneous_monomial 1 (dM p), rfl⟩⟩
  let y : I → H (j * (j + 2)) (j + 1) := fun p =>
    ⟨Ideal.Quotient.mk _ (monomial (M' p) 1), ⟨monomial (M' p) 1,
      isHomogeneous_monomial 1 (dM' p), rfl⟩⟩
  have hval : ∀ p q, φ p (x q ⊗ₜ[ℚ] y q) =
      lo_Phi (A p) (B p) (monomial (M q) 1) (monomial (M' q) 1) := fun p q =>
    hφ p (x q) (y q) _ _ rfl rfl
  let cls : I → Set ((lo_Q (j * (j + 2)) →₀ ℕ) × (lo_Q (j * (j + 2)) →₀ ℕ)) := fun p =>
    {r | ∃ s, r = (lo_A s (A p), lo_A s (B p))}
  have c1 : ∀ p q, cls p = cls q → ∃ s, lo_A s (A p) = A q ∧ lo_A s (B p) = B q := by
    intro p q h
    have h1 : (A q, B q) ∈ cls q := ⟨1, by rw [lo_A_one, lo_A_one]⟩
    rw [← h] at h1
    obtain ⟨s, hs⟩ := h1
    rw [Prod.mk.injEq] at hs
    exact ⟨s, hs.1.symm, hs.2.symm⟩
  have c2' : ∀ p q, (∃ s, lo_A s (A p) = A q ∧ lo_A s (B p) = B q) → cls q ⊆ cls p := by
    rintro p q ⟨s, h1, h2⟩ r ⟨t, rfl⟩
    exact ⟨t * s, by rw [lo_A_mul, lo_A_mul, h1, h2]⟩
  have c2 : ∀ p q, (∃ s, lo_A s (A p) = A q ∧ lo_A s (B p) = B q) → cls p = cls q := by
    rintro p q ⟨s, h1, h2⟩
    exact Set.Subset.antisymm (c2' q p ⟨s⁻¹, lo_A_inv _ _ _ h1, lo_A_inv _ _ _ h2⟩)
      (c2' p q ⟨s, h1, h2⟩)
  have hdiag : ∀ p, φ p (x p ⊗ₜ[ℚ] y p) ≠ 0 := by
    intro p
    rw [hval]
    refine lo_Phi_ne _ _ _ _ (hM p) (hM' p) fun s h1 h2 => ?_
    have h3 := lo_sign_grid j (j + 2) hj (hj.add even_two) (G.symm.permCongr s) ?_ ?_
    · rwa [Equiv.Perm.sign_permCongr] at h3
    · intro u v huv
      have := lo_row π (F p.1) (F p.1) s h1 (G u) (G v) (by
        simp only [π, Equiv.symm_apply_apply]; exact huv)
      simpa only [Equiv.permCongr_apply, Equiv.symm_symm] using this
    · intro u v huv
      have := lo_row π' (F' p.2) (F' p.2) s h2 (G u) (G v) (by
        simp only [π', Equiv.symm_apply_apply]; exact huv)
      simpa only [Equiv.permCongr_apply, Equiv.symm_symm] using this
  have hoff : ∀ p q, cls p ≠ cls q → φ p (x q ⊗ₜ[ℚ] y q) = 0 := by
    intro p q h
    rw [hval]
    exact lo_Phi_zero _ _ _ _ _ _ (hM q) (hM' q) fun h1 => h (c2 p q h1)
  have hrep : ∀ c : (Finset.univ.image cls : Finset _), ∃ p, cls p = c.1 := by
    intro c
    obtain ⟨p, _, hp⟩ := Finset.mem_image.1 c.2
    exact ⟨p, hp⟩
  choose r hr using hrep
  have := lo_finite_H (j * (j + 2)) (j - 1)
  have := lo_finite_H (j * (j + 2)) (j + 1)
  have hli : LinearIndependent ℚ (fun c : (Finset.univ.image cls : Finset _) =>
      (⟨φ (r c), hφS (r c)⟩ : Sg (j * (j + 2)) (j - 1) (j + 1))) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have h1 := congrArg (fun ψ : Sg (j * (j + 2)) (j - 1) (j + 1) =>
      ψ.1 (x (r i) ⊗ₜ[ℚ] y (r i))) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      Submodule.coe_zero, LinearMap.zero_apply, smul_eq_mul] at h1
    rw [Finset.sum_eq_single i] at h1
    · exact (mul_eq_zero.1 h1).resolve_right (hdiag _)
    · intro k _ hk
      rw [hoff, mul_zero]
      rw [hr, hr]
      exact fun h => hk (Subtype.ext h)
    · exact fun h => absurd hi h
  have hcard : (Finset.univ.image cls).card ≤
      Module.finrank ℚ (Sg (j * (j + 2)) (j - 1) (j + 1)) := by
    have := hli.fintype_card_le_finrank
    rwa [Fintype.card_coe] at this
  have hfib : (Finset.univ : Finset I).card ≤ (j * (j + 2)) * (Finset.univ.image cls).card := by
    refine Finset.card_le_mul_card_image _ _ ?_
    intro c hc
    obtain ⟨p0, _, rfl⟩ := Finset.mem_image.1 hc
    have hex : ∀ p, ∃ s : Equiv.Perm (Fin (j * (j + 2))), cls p = cls p0 →
        lo_A s (A p) = A p0 ∧ lo_A s (B p) = B p0 := by
      intro p
      by_cases h : cls p = cls p0
      · obtain ⟨s, hs⟩ := c1 p p0 h
        exact ⟨s, fun _ => hs⟩
      · exact ⟨1, fun h' => absurd h' h⟩
    choose s hsp using hex
    have := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun a => cls a = cls p0)
      (t := (Finset.univ : Finset (Fin (j * (j + 2)))))
      (fun p => s p (G (lo_top (F p.1), lo_top (F' p.2)))) (fun _ _ => Finset.mem_coe.2
        (Finset.mem_univ _)) ?_
    · rwa [Finset.card_univ, Fintype.card_fin] at this
    · intro p hp q hq hpq
      have hp := hsp p (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
      have hq := hsp q (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
      have hpq' : s p (G (lo_top (F p.1), lo_top (F' p.2))) =
        s q (G (lo_top (F q.1), lo_top (F' q.2))) := hpq
      have t1 : lo_A ((s q)⁻¹ * s p) (A p) = A q := by
        rw [lo_A_mul, hp.1]; exact lo_A_inv _ _ _ hq.1
      have t2 : lo_A ((s q)⁻¹ * s p) (B p) = B q := by
        rw [lo_A_mul, hp.2]; exact lo_A_inv _ _ _ hq.2
      have t3 : ((s q)⁻¹ * s p) (G (lo_top (F p.1), lo_top (F' p.2))) =
          G (lo_top (F q.1), lo_top (F' q.2)) := by
        rw [Equiv.Perm.mul_apply, hpq']
        exact Equiv.symm_apply_apply (s q) _
      have e1 := hF _ _ (lo_iso π hs (F p.1) (F q.1) _ t1 _ (hG _ _) (by rw [t3, hG]))
      have e2 := hF' _ _ (lo_iso π' hs' (F' p.2) (F' q.2) _ t2 _ (hG' _ _) (by rw [t3, hG']))
      exact Prod.ext e1 e2
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hfib
  exact hfib.trans (Nat.mul_le_mul_left _ hcard)



theorem up_permBnd_one {n : ℕ} : permBnd (1 : Equiv.Perm (Fin n)) = id := by
  funext S
  apply Subtype.ext
  ext x
  simp only [permBnd, Finset.mem_map_equiv]
  exact Iff.rfl

theorem up_keel_mem {n : ℕ} {p : MvPolynomial (Bnd n) ℚ} (hp : p ∈ keelRels n) :
    p ∈ keelIdeal n := by
  unfold keelIdeal
  apply Ideal.subset_span
  refine Set.mem_iUnion.2 ⟨1, p, hp, ?_⟩
  rw [up_permBnd_one, rename_id_apply]

/-- The class of a subset, zero when it is not a boundary index. -/
noncomputable def up_cls {n : ℕ} (S : Finset (Fin n)) : KeelRing n :=
  if h : 2 ≤ S.card ∧ S.card + 2 ≤ n then
    Ideal.Quotient.mk (keelIdeal n) (X (⟨S, h⟩ : Bnd n)) else 0

theorem up_cls_coe {n : ℕ} (S : Bnd n) :
    up_cls S.1 = Ideal.Quotient.mk (keelIdeal n) (X S) := by
  unfold up_cls
  rw [dif_pos S.2]

theorem up_cls_compl {n : ℕ} (S : Finset (Fin n)) : up_cls Sᶜ = up_cls S := by
  have hc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hl : S.card ≤ n := by simpa using S.card_le_univ
  by_cases h : 2 ≤ S.card ∧ S.card + 2 ≤ n
  · have h' : 2 ≤ Sᶜ.card ∧ Sᶜ.card + 2 ≤ n := by rw [hc]; omega
    unfold up_cls
    rw [dif_pos h, dif_pos h', eq_comm, Ideal.Quotient.eq]
    exact up_keel_mem (Or.inl (Or.inl ⟨⟨S, h⟩, ⟨Sᶜ, h'⟩, rfl, rfl⟩))
  · have h' : ¬ (2 ≤ Sᶜ.card ∧ Sᶜ.card + 2 ≤ n) := by rw [hc]; omega
    unfold up_cls
    rw [dif_neg h, dif_neg h']

theorem up_cls_cross {n : ℕ} (S T : Bnd n) (h1 : (S.1 ∩ T.1).Nonempty)
    (h2 : (S.1 \ T.1).Nonempty) (h3 : (T.1 \ S.1).Nonempty) (h4 : (S.1 ∪ T.1)ᶜ.Nonempty) :
    up_cls S.1 * up_cls T.1 = 0 := by
  rw [up_cls_coe, up_cls_coe, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact up_keel_mem (Or.inl (Or.inr ⟨S, T, h1, h2, h3, h4, rfl⟩))

theorem up_act_cls {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    act σ (up_cls S) = up_cls (S.map σ.toEmbedding) := by
  by_cases h : 2 ≤ S.card ∧ S.card + 2 ≤ n
  · have h' : 2 ≤ (S.map σ.toEmbedding).card ∧ (S.map σ.toEmbedding).card + 2 ≤ n := by
      rw [Finset.card_map]; exact h
    unfold up_cls
    rw [dif_pos h, dif_pos h']
    change Ideal.Quotient.mk (keelIdeal n) (rename (permBnd σ) (X (⟨S, h⟩ : Bnd n))) = _
    rw [rename_X]
    rfl
  · have h' : ¬ (2 ≤ (S.map σ.toEmbedding).card ∧ (S.map σ.toEmbedding).card + 2 ≤ n) := by
      rw [Finset.card_map]; exact h
    unfold up_cls
    rw [dif_neg h, dif_neg h', map_zero]

/-- The product of the classes of a family of boundary indices. -/
noncomputable def up_mon {n k : ℕ} (w : Fin k → Bnd n) : KeelRing n := ∏ a, up_cls (w a).1

theorem up_mon_eq {n k : ℕ} (w : Fin k → Bnd n) :
    up_mon w = Ideal.Quotient.mk (keelIdeal n) (∏ a, X (w a)) := by
  unfold up_mon
  rw [map_prod]
  exact Finset.prod_congr rfl fun a _ => up_cls_coe (w a)

theorem up_mon_mem {n k : ℕ} (w : Fin k → Bnd n) : up_mon w ∈ H n k := by
  rw [up_mon_eq]
  refine ⟨∏ a, X (w a), ?_, rfl⟩
  have h := MvPolynomial.IsHomogeneous.prod (R := ℚ) (Finset.univ : Finset (Fin k))
    (fun a => (X (w a) : MvPolynomial (Bnd n) ℚ)) (fun _ => 1)
    (fun a _ => isHomogeneous_X ℚ (w a))
  simpa using h

/-- The same product inside `H n k`. -/
noncomputable def up_x {n k : ℕ} (w : Fin k → Bnd n) : H n k := ⟨up_mon w, up_mon_mem w⟩

theorem up_span (n k : ℕ) : Submodule.span ℚ (Set.range (up_x : (Fin k → Bnd n) → H n k)) = ⊤ := by
  apply Submodule.map_injective_of_injective (H n k).injective_subtype
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact up_mon_mem w
  · have h : homogeneousSubmodule (Bnd n) ℚ k ≤
        Submodule.comap (Ideal.Quotient.mkₐ ℚ (keelIdeal n)).toLinearMap
          (Submodule.span ℚ ((H n k).subtype '' Set.range up_x)) := by
      rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X,
        Submodule.span_pow, Submodule.span_le]
      intro p hp
      obtain ⟨f, rfl⟩ := Set.mem_pow.1 hp
      choose w hw using fun i => (f i).2
      refine Submodule.subset_span ⟨up_x w, ⟨w, rfl⟩, ?_⟩
      change up_mon w = Ideal.Quotient.mk (keelIdeal n) _
      rw [up_mon_eq, List.prod_ofFn]
      congr 1
      exact Finset.prod_congr rfl fun i _ => hw i
    exact Submodule.map_le_iff_le_comap.2 h

theorem up_ext {n j k : ℕ} (φ : Module.Dual ℚ (H n j ⊗[ℚ] H n k))
    (h : ∀ w1 w2, φ (up_x w1 ⊗ₜ[ℚ] up_x w2) = 0) : φ = 0 := by
  have h1 : TensorProduct.curry φ = 0 := by
    apply LinearMap.ext_on (up_span n j)
    rintro _ ⟨w1, rfl⟩
    apply LinearMap.ext_on (up_span n k)
    rintro _ ⟨w2, rfl⟩
    exact h w1 w2
  apply TensorProduct.ext'
  intro a b
  exact LinearMap.congr_fun (LinearMap.congr_fun h1 a) b

theorem up_sign {n j k : ℕ} {φ : Module.Dual ℚ (H n j ⊗[ℚ] H n k)} (hφ : φ ∈ Sg n j k)
    (σ : Equiv.Perm (Fin n)) (w1 w1' : Fin j → Bnd n) (w2 w2' : Fin k → Bnd n)
    (h1 : act σ (up_mon w1) = up_mon w1') (h2 : act σ (up_mon w2) = up_mon w2') :
    φ (up_x w1' ⊗ₜ[ℚ] up_x w2') =
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * φ (up_x w1 ⊗ₜ[ℚ] up_x w2) := by
  have e1 : actH σ j (up_x w1) = up_x w1' := Subtype.ext h1
  have e2 : actH σ k (up_x w2) = up_x w2' := Subtype.ext h2
  have h := LinearMap.congr_fun (hφ σ) (up_x w1 ⊗ₜ[ℚ] up_x w2)
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, e1, e2] at h
  exact h

theorem up_zero {n k : ℕ} (w : Fin k → Bnd n) (a b : Fin k)
    (h1 : ((w a).1 ∩ (w b).1).Nonempty) (h2 : ((w a).1 \ (w b).1).Nonempty)
    (h3 : ((w b).1 \ (w a).1).Nonempty) (h4 : ((w a).1 ∪ (w b).1)ᶜ.Nonempty) :
    up_mon w = 0 := by
  have hab : b ≠ a := by
    rintro rfl
    simp at h2
  unfold up_mon
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase (Finset.univ.erase a) _
      (Finset.mem_erase.2 ⟨hab, Finset.mem_univ b⟩), ← mul_assoc,
    up_cls_cross _ _ h1 h2 h3 h4, zero_mul]

theorem up_swap {n k : ℕ} (w : Fin k → Bnd n) (x y : Fin n)
    (h : ∀ a, x ∈ (w a).1 ↔ y ∈ (w a).1) : act (Equiv.swap x y) (up_mon w) = up_mon w := by
  unfold up_mon
  rw [map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [up_act_cls]
  congr 1
  ext z
  rw [Finset.mem_map_equiv, Equiv.symm_swap]
  by_cases hx : z = x
  · subst hx; rw [Equiv.swap_apply_left]; exact (h a).symm
  by_cases hy : z = y
  · subst hy; rw [Equiv.swap_apply_right]; exact h a
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]

theorem up_single {n j : ℕ} (S : Fin j → Finset (Fin n)) (p0 : Fin n) (h0 : ∀ a, p0 ∉ S a)
    (hnc : ∀ a b x y z, x ∈ S a → x ∈ S b → y ∈ S a → y ∉ S b → z ∉ S a → z ∈ S b → False)
    {ι : Type} (q : Fin n → ι) (hq : Function.Surjective q)
    (hqa : ∀ x y, q x = q y ↔ ∀ a, x ∈ S a ↔ y ∈ S a) :
    ∃ T : RT ι, (∀ u, T.le u (q p0)) ∧ ∃ m : {u // u ≠ q p0} → Fin j,
      Function.Injective m ∧ ∀ u x, x ∈ S (m u) ↔ T.le (q x) u.1 := by
  classical
  choose r hr using hq
  have hrq : ∀ x a, r (q x) ∈ S a ↔ x ∈ S a := fun x => (hqa _ _).1 (hr (q x))
  let T : RT ι :=
    { le := fun u v => ∀ a, r v ∈ S a → r u ∈ S a
      refl := fun u a h => h
      trans := fun u v w h1 h2 a h => h1 a (h2 a h)
      antisymm := fun u v h1 h2 => by
        have := (hqa (r u) (r v)).2 fun a => ⟨h2 a, h1 a⟩
        rwa [hr, hr] at this
      chain := fun u a b h1 h2 => by
        by_contra hcon
        rw [not_or] at hcon
        obtain ⟨c1, c2⟩ := hcon
        push Not at c1 c2
        obtain ⟨s, s1, s2⟩ := c1
        obtain ⟨t, t1, t2⟩ := c2
        exact hnc s t (r u) (r b) (r a) (h2 s s1) (h1 t t1) s1 t2 s2 t1
      top := ⟨q p0, fun u a h => absurd ((hrq p0 a).1 h) (h0 a)⟩ }
  have hT : ∀ u v, T.le u v ↔ ∀ a, r v ∈ S a → r u ∈ S a := fun u v => Iff.rfl
  have hex : ∀ u : {u // u ≠ q p0}, ∃ a, r u.1 ∈ S a ∧
      ∀ b, r u.1 ∈ S b → (S a).card ≤ (S b).card := by
    intro u
    have hne : (Finset.univ.filter fun a => r u.1 ∈ S a).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
      apply u.2
      rw [← hr u.1, hqa]
      exact fun a => ⟨fun h => absurd h (hcon (Finset.mem_univ a)), fun h => absurd h (h0 a)⟩
    obtain ⟨a, ha, hm⟩ := Finset.exists_min_image _ (fun a => (S a).card) hne
    exact ⟨a, (Finset.mem_filter.1 ha).2, fun b hb =>
      hm b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩)⟩
  choose m hm1 hm2 using hex
  have hsub : ∀ u b, r u.1 ∈ S b → S (m u) ⊆ S b := by
    intro u b hb
    by_contra hcon
    obtain ⟨y, hy1, hy2⟩ := Finset.not_subset.1 hcon
    have hs : S b ⊆ S (m u) := by
      intro z hz
      by_contra hz'
      exact hnc (m u) b (r u.1) y z (hm1 u) hb hy1 hy2 hz' hz
    have he := Finset.eq_of_subset_of_card_le hs (hm2 u b hb)
    rw [he] at hy2
    exact hy2 hy1
  have hmem : ∀ u x, x ∈ S (m u) ↔ T.le (q x) u.1 := by
    intro u x
    rw [hT]
    constructor
    · intro hx b hb
      rw [hrq]
      exact hsub u b hb hx
    · intro h
      exact (hrq x _).1 (h _ (hm1 u))
  refine ⟨T, fun u a h => absurd ((hrq p0 a).1 h) (h0 a), m, ?_, hmem⟩
  intro u v huv
  apply Subtype.ext
  apply T.antisymm
  · have h := (hmem v (r u.1)).1 (huv ▸ hm1 u)
    rwa [hr] at h
  · have h := (hmem u (r v.1)).1 (huv ▸ hm1 v)
    rwa [hr] at h

/-- No two members of the family cross. -/
def up_NC {n j : ℕ} (w : Fin j → Finset (Fin n)) : Prop :=
  ∀ a b, ¬ ((∃ x, x ∈ w a ∧ x ∈ w b) ∧ (∃ x, x ∈ w a ∧ x ∉ w b) ∧ (∃ x, x ∉ w a ∧ x ∈ w b) ∧
    ∃ x, x ∉ w a ∧ x ∉ w b)

theorem up_root {n j : ℕ} (w : Fin j → Finset (Fin n)) (hw : up_NC w) (p0 : Fin n)
    {ι : Type} (q : Fin n → ι) (hq : Function.Surjective q)
    (hqa : ∀ x y, q x = q y ↔ ∀ a, x ∈ w a ↔ y ∈ w a) :
    ∃ T : RT ι, (∀ u, T.le u (q p0)) ∧ ∃ m : {u // u ≠ q p0} → Fin j,
      Function.Injective m ∧ ∀ u x,
        x ∈ (if p0 ∈ w (m u) then (w (m u))ᶜ else w (m u)) ↔ T.le (q x) u.1 := by
  refine up_single (fun a => if p0 ∈ w a then (w a)ᶜ else w a) p0 ?_ ?_ q hq ?_
  · intro a
    by_cases h : p0 ∈ w a <;> simp [h]
  · intro a b x y z h1 h2 h3 h4 h5 h6
    apply hw a b
    by_cases ha : p0 ∈ w a <;> by_cases hb : p0 ∈ w b <;>
      simp only [ha, hb, if_true, if_false, Finset.mem_compl, not_not] at h1 h2 h3 h4 h5 h6
    · exact ⟨⟨p0, ha, hb⟩, ⟨z, h5, h6⟩, ⟨y, h3, h4⟩, ⟨x, h1, h2⟩⟩
    · exact ⟨⟨z, h5, h6⟩, ⟨p0, ha, hb⟩, ⟨x, h1, h2⟩, ⟨y, h3, h4⟩⟩
    · exact ⟨⟨y, h3, h4⟩, ⟨x, h1, h2⟩, ⟨p0, ha, hb⟩, ⟨z, h5, h6⟩⟩
    · exact ⟨⟨x, h1, h2⟩, ⟨y, h3, h4⟩, ⟨z, h5, h6⟩, ⟨p0, ha, hb⟩⟩
  · intro x y
    rw [hqa]
    refine forall_congr' fun a => ?_
    by_cases ha : p0 ∈ w a
    · simp only [ha, if_true, Finset.mem_compl]
      exact not_iff_not.symm
    · simp only [ha, if_false]

theorem up_atoms {n j : ℕ} (w : Fin j → Finset (Fin n)) (hw : up_NC w) (p0 : Fin n)
    {ι : Type} [Fintype ι] (q : Fin n → ι) (hq : Function.Surjective q)
    (hqa : ∀ x y, q x = q y ↔ ∀ a, x ∈ w a ↔ y ∈ w a) : Fintype.card ι ≤ j + 1 := by
  classical
  obtain ⟨T, -, m, hm, -⟩ := up_root w hw p0 q hq hqa
  have h := Fintype.card_le_of_injective m hm
  rw [Fintype.card_fin] at h
  have h2 : Fintype.card {u // u ≠ q p0} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  omega

/-- The tree of a noncrossing family with all atoms present, and the product read off it. -/
theorem up_tree {n j : ℕ} (w : Fin j → Finset (Fin n)) (hw : up_NC w) (p0 : Fin n)
    (q : Fin n → Fin (j + 1)) (hq : Function.Surjective q)
    (hqa : ∀ x y, q x = q y ↔ ∀ a, x ∈ w a ↔ y ∈ w a) :
    ∃ T : RT (Fin (j + 1)), (∀ u, T.le u (q p0)) ∧
      ∀ s : Fin (j + 1) → Finset (Fin n), (∀ u x, x ∈ s u ↔ T.le (q x) u) →
        ∏ a, up_cls (w a) = ∏ u : {u // u ≠ q p0}, up_cls (s u.1) := by
  classical
  obtain ⟨T, hT, m, hm, hx⟩ := up_root w hw p0 q hq hqa
  refine ⟨T, hT, fun s hs => ?_⟩
  have h2 : Fintype.card {u // u ≠ q p0} = Fintype.card (Fin j) := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_fin]
    omega
  have hb : Function.Bijective m := (Fintype.bijective_iff_injective_and_card m).2 ⟨hm, h2⟩
  rw [← (Equiv.ofBijective m hb).prod_comp]
  refine Finset.prod_congr rfl fun u _ => ?_
  have h3 : s u.1 = if p0 ∈ w (m u) then (w (m u))ᶜ else w (m u) := by
    ext x
    rw [hs, hx]
  rw [h3, Equiv.ofBijective_apply]
  split_ifs
  · rw [up_cls_compl]
  · rfl

theorem up_push {n : ℕ} {V : Type} [Fintype V] [DecidableEq V] (σ : Equiv.Perm (Fin n))
    (q q' : Fin n → V) (T T' : RT V) (e : V ≃ V) (he : ∀ u v, T.le u v ↔ T'.le (e u) (e v))
    (hσ : ∀ x, q' (σ x) = e (q x)) (t t' : V) (ht : ∀ u, T.le u t) (ht' : ∀ u, T'.le u t')
    (s s' : V → Finset (Fin n)) (hs : ∀ u x, x ∈ s u ↔ T.le (q x) u)
    (hs' : ∀ u x, x ∈ s' u ↔ T'.le (q' x) u) :
    act σ (∏ u : {u // u ≠ t}, up_cls (s u.1)) = ∏ u : {u // u ≠ t'}, up_cls (s' u.1) := by
  have het : e t = t' := by
    apply T'.antisymm _ _ (ht' _)
    have h := (he (e.symm t') t).1 (ht _)
    rwa [Equiv.apply_symm_apply] at h
  have hp : ∀ u, u ≠ t ↔ e u ≠ t' := fun u => by
    rw [← het]
    exact not_congr e.injective.eq_iff.symm
  obtain ⟨E, hE⟩ : ∃ E : {u // u ≠ t} ≃ {u // u ≠ t'}, ∀ u, (E u).1 = e u.1 :=
    ⟨e.subtypeEquiv (p := fun u => u ≠ t) (q := fun u => u ≠ t') hp, fun u => rfl⟩
  rw [map_prod, ← E.prod_comp]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [up_act_cls]
  congr 1
  ext x
  rw [Finset.mem_map_equiv, hs, hs', he, ← hσ, Equiv.apply_symm_apply, hE]

/-- The pair of families is read off a pair of trees on a grid without its top cell. -/
def up_Good {n j : ℕ} (w1 w2 : Fin j → Bnd n) (T1 T2 : RT (Fin (j + 1))) : Prop :=
  ∃ t1 t2, (∀ u, T1.le u t1) ∧ (∀ u, T2.le u t2) ∧
    ∃ E : Fin n ≃ {c : Fin (j + 1) × Fin (j + 1) // c ≠ (t1, t2)},
      (∀ s : Fin (j + 1) → Finset (Fin n), (∀ u x, x ∈ s u ↔ T1.le (E x).1.1 u) →
        up_mon w1 = ∏ u : {u // u ≠ t1}, up_cls (s u.1)) ∧
      (∀ s : Fin (j + 1) → Finset (Fin n), (∀ u x, x ∈ s u ↔ T2.le (E x).1.2 u) →
        up_mon w2 = ∏ u : {u // u ≠ t2}, up_cls (s u.1))

theorem up_sets {n : ℕ} {V : Type} (T : RT V) (q : Fin n → V) :
    ∃ s : V → Finset (Fin n), ∀ u x, x ∈ s u ↔ T.le (q x) u := by
  classical
  exact ⟨fun u => Finset.univ.filter fun x => T.le (q x) u, fun u x => by simp⟩

theorem up_iso {n j : ℕ} {w1 w2 w1' w2' : Fin j → Bnd n} {T1 T2 T1' T2' : RT (Fin (j + 1))}
    (h : up_Good w1 w2 T1 T2) (h' : up_Good w1' w2' T1' T2') (i1 : T1.Iso T1')
    (i2 : T2.Iso T2') :
    ∃ σ : Equiv.Perm (Fin n), act σ (up_mon w1) = up_mon w1' ∧
      act σ (up_mon w2) = up_mon w2' := by
  obtain ⟨t1, t2, a1, a2, E, m1, m2⟩ := h
  obtain ⟨t1', t2', a1', a2', E', m1', m2'⟩ := h'
  obtain ⟨e1, he1⟩ := i1
  obtain ⟨e2, he2⟩ := i2
  have k1 : e1 t1 = t1' := by
    apply T1'.antisymm _ _ (a1' _)
    have h := (he1 (e1.symm t1') t1).1 (a1 _)
    rwa [Equiv.apply_symm_apply] at h
  have k2 : e2 t2 = t2' := by
    apply T2'.antisymm _ _ (a2' _)
    have h := (he2 (e2.symm t2') t2).1 (a2 _)
    rwa [Equiv.apply_symm_apply] at h
  have hp : ∀ c : Fin (j + 1) × Fin (j + 1),
      c ≠ (t1, t2) ↔ (e1.prodCongr e2) c ≠ (t1', t2') := fun c => by
    have : (t1', t2') = (e1.prodCongr e2) (t1, t2) := by
      rw [← k1, ← k2]; rfl
    rw [this]
    exact not_congr (e1.prodCongr e2).injective.eq_iff.symm
  let σ : Equiv.Perm (Fin n) := E.trans (((e1.prodCongr e2).subtypeEquiv (p := fun c => c ≠ (t1, t2))
      (q := fun c => c ≠ (t1', t2')) hp).trans E'.symm)
  have hσ : ∀ x, (E' (σ x)).1 = (e1 (E x).1.1, e2 (E x).1.2) := fun x => by
    change (E' (E'.symm (((e1.prodCongr e2).subtypeEquiv (p := fun c => c ≠ (t1, t2))
      (q := fun c => c ≠ (t1', t2')) hp) (E x)))).1 = _
    rw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨s1, hs1⟩ := up_sets T1 fun x => (E x).1.1
  obtain ⟨s2, hs2⟩ := up_sets T2 fun x => (E x).1.2
  obtain ⟨s1', hs1'⟩ := up_sets T1' fun x => (E' x).1.1
  obtain ⟨s2', hs2'⟩ := up_sets T2' fun x => (E' x).1.2
  refine ⟨σ, ?_, ?_⟩
  · rw [m1 s1 hs1, m1' s1' hs1']
    exact up_push σ _ _ T1 T1' e1 he1 (fun x => by rw [hσ]) t1 t1' a1 a1' s1 s1' hs1 hs1'
  · rw [m2 s2 hs2, m2' s2' hs2']
    exact up_push σ _ _ T2 T2' e2 he2 (fun x => by rw [hσ]) t2 t2' a2 a2' s2 s2' hs2 hs2'

theorem up_auto {n j : ℕ} {w1 w2 : Fin j → Bnd n} {T1 T2 : RT (Fin (j + 1))}
    (h : up_Good w1 w2 T1 T2) (e1 e2 : Equiv.Perm (Fin (j + 1)))
    (he1 : ∀ u v, T1.le u v ↔ T1.le (e1 u) (e1 v))
    (he2 : ∀ u v, T2.le u v ↔ T2.le (e2 u) (e2 v)) :
    ∃ σ : Equiv.Perm (Fin n), act σ (up_mon w1) = up_mon w1 ∧
      act σ (up_mon w2) = up_mon w2 ∧
      Equiv.Perm.sign σ = Equiv.Perm.sign e1 ^ (j + 1) * Equiv.Perm.sign e2 ^ (j + 1) := by
  obtain ⟨t1, t2, a1, a2, E, m1, m2⟩ := h
  have k1 : e1 t1 = t1 := by
    apply T1.antisymm _ _ (a1 _)
    have h := (he1 (e1.symm t1) t1).1 (a1 _)
    rwa [Equiv.apply_symm_apply] at h
  have k2 : e2 t2 = t2 := by
    apply T2.antisymm _ _ (a2 _)
    have h := (he2 (e2.symm t2) t2).1 (a2 _)
    rwa [Equiv.apply_symm_apply] at h
  let τ : Equiv.Perm (Fin (j + 1) × Fin (j + 1)) :=
    (Equiv.prodCongrLeft fun _ => e1) * (Equiv.prodCongrRight fun _ => e2)
  have hτ : ∀ c, τ c = (e1 c.1, e2 c.2) := fun c => rfl
  have hp : ∀ c : Fin (j + 1) × Fin (j + 1), τ c ≠ (t1, t2) ↔ c ≠ (t1, t2) := fun c => by
    have : (t1, t2) = τ (t1, t2) := by rw [hτ, k1, k2]
    nth_rewrite 1 [this]
    exact not_congr τ.injective.eq_iff
  let ρ : Equiv.Perm {c : Fin (j + 1) × Fin (j + 1) // c ≠ (t1, t2)} :=
    τ.subtypePerm (p := fun c => c ≠ (t1, t2)) hp
  let σ : Equiv.Perm (Fin n) := (E.trans ρ).trans E.symm
  have hσ : ∀ x, (E (σ x)).1 = (e1 (E x).1.1, e2 (E x).1.2) := fun x => by
    change (E (E.symm (ρ (E x)))).1 = _
    rw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨s1, hs1⟩ := up_sets T1 fun x => (E x).1.1
  obtain ⟨s2, hs2⟩ := up_sets T2 fun x => (E x).1.2
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [m1 s1 hs1]
    exact up_push σ _ _ T1 T1 e1 he1 (fun x => by rw [hσ]) t1 t1 a1 a1 s1 s1 hs1 hs1
  · rw [m2 s2 hs2]
    exact up_push σ _ _ T2 T2 e2 he2 (fun x => by rw [hσ]) t2 t2 a2 a2 s2 s2 hs2 hs2
  · have h1 : Equiv.Perm.sign σ = Equiv.Perm.sign ρ := Equiv.Perm.sign_trans_trans_symm ρ E
    have h2 : Equiv.Perm.sign ρ = Equiv.Perm.sign τ := by
      refine Equiv.Perm.sign_subtypePerm τ (p := fun c => c ≠ (t1, t2)) hp ?_
      intro c hc hct
      apply hc
      rw [hct, hτ, k1, k2]
    rw [h1, h2, Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft,
      Equiv.Perm.sign_prodCongrRight]
    simp

theorem up_twin_swap {V : Type} [DecidableEq V] (T : RT V) (h : T.Twin) :
    ∃ u v, u ≠ v ∧ ∀ a b, T.le a b ↔ T.le (Equiv.swap u v a) (Equiv.swap u v b) := by
  obtain ⟨u, v, huv, hu, hv, hw⟩ := h
  have key : ∀ a b, T.le a b → T.le (Equiv.swap u v a) (Equiv.swap u v b) := by
    intro a b hab
    by_cases hbu : b = u
    · subst hbu
      rw [hu a hab]
      exact T.refl _
    by_cases hbv : b = v
    · subst hbv
      rw [hv a hab]
      exact T.refl _
    rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]
    by_cases hau : a = u
    · subst hau
      rw [Equiv.swap_apply_left]
      exact (hw b hbu hbv).1 hab
    by_cases hav : a = v
    · subst hav
      rw [Equiv.swap_apply_right]
      exact (hw b hbu hbv).2 hab
    rwa [Equiv.swap_apply_of_ne_of_ne hau hav]
  refine ⟨u, v, huv, fun a b => ⟨key a b, fun h => ?_⟩⟩
  have := key _ _ h
  rwa [Equiv.swap_apply_self, Equiv.swap_apply_self] at this

theorem up_twin {n j : ℕ} (hj : Odd (j + 1)) {w1 w2 : Fin j → Bnd n}
    {T1 T2 : RT (Fin (j + 1))} (h : up_Good w1 w2 T1 T2) (ht : T1.Twin ∨ T2.Twin) :
    ∃ σ : Equiv.Perm (Fin n), act σ (up_mon w1) = up_mon w1 ∧
      act σ (up_mon w2) = up_mon w2 ∧ Equiv.Perm.sign σ = -1 := by
  rcases ht with ht | ht
  · obtain ⟨u, v, huv, hs⟩ := up_twin_swap T1 ht
    obtain ⟨σ, h1, h2, h3⟩ := up_auto h (Equiv.swap u v) 1 hs (fun a b => Iff.rfl)
    refine ⟨σ, h1, h2, ?_⟩
    rw [h3, Equiv.Perm.sign_swap huv, Equiv.Perm.sign_one, one_pow, mul_one, hj.neg_one_pow]
  · obtain ⟨u, v, huv, hs⟩ := up_twin_swap T2 ht
    obtain ⟨σ, h1, h2, h3⟩ := up_auto h 1 (Equiv.swap u v) (fun a b => Iff.rfl) hs
    refine ⟨σ, h1, h2, ?_⟩
    rw [h3, Equiv.Perm.sign_swap huv, Equiv.Perm.sign_one, one_pow, one_mul, hj.neg_one_pow]

theorem up_quot {n j : ℕ} (w : Fin j → Finset (Fin n)) : ∃ (ι : Type) (_ : Fintype ι)
    (q : Fin n → ι), Function.Surjective q ∧
      ∀ x y, q x = q y ↔ ∀ a, x ∈ w a ↔ y ∈ w a := by
  classical
  let f : Fin n → Finset (Fin j) := fun x => Finset.univ.filter fun a => x ∈ w a
  refine ⟨{s // s ∈ Finset.univ.image f}, inferInstance,
    fun x => ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hs
    exact ⟨x, rfl⟩
  · intro x y
    rw [Subtype.mk.injEq]
    simp only [f, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]

theorem up_struct {n j : ℕ} (hj : 1 ≤ j) (hn : n = j * (j + 2)) (w1 w2 : Fin j → Bnd n)
    (nc1 : up_NC fun a => (w1 a).1) (nc2 : up_NC fun a => (w2 a).1)
    (hsep : ∀ x y, (∀ a, x ∈ (w1 a).1 ↔ y ∈ (w1 a).1) →
      (∀ a, x ∈ (w2 a).1 ↔ y ∈ (w2 a).1) → x = y) :
    ∃ T1 T2, up_Good w1 w2 T1 T2 := by
  classical
  have hn1 : n + 1 = (j + 1) * (j + 1) := by rw [hn]; ring
  have hn0 : 0 < n := by rw [hn]; positivity
  obtain ⟨Q1, hQ1, hA1, Q2, hQ2, hA2⟩ : ∃ Q1 : Fin n → Fin (j + 1), Function.Surjective Q1 ∧
      (∀ x y, Q1 x = Q1 y ↔ ∀ a, x ∈ (w1 a).1 ↔ y ∈ (w1 a).1) ∧
      ∃ Q2 : Fin n → Fin (j + 1), Function.Surjective Q2 ∧
      (∀ x y, Q2 x = Q2 y ↔ ∀ a, x ∈ (w2 a).1 ↔ y ∈ (w2 a).1) := by
    obtain ⟨I1, _, q1, hq1, ha1⟩ := up_quot fun a => (w1 a).1
    obtain ⟨I2, _, q2, hq2, ha2⟩ := up_quot fun a => (w2 a).1
    have c1 := up_atoms _ nc1 ⟨0, hn0⟩ q1 hq1 ha1
    have c2 := up_atoms _ nc2 ⟨0, hn0⟩ q2 hq2 ha2
    have hinj : Function.Injective fun x => (q1 x, q2 x) := fun x y h => by
      rw [Prod.mk.injEq] at h
      exact hsep x y ((ha1 x y).1 h.1) ((ha2 x y).1 h.2)
    have hc := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, Fintype.card_prod] at hc
    have d1 : Fintype.card I1 = j + 1 := by
      by_contra hne
      have h1 : Fintype.card I1 ≤ j := by omega
      have h2 := Nat.mul_le_mul h1 c2
      nlinarith
    have d2 : Fintype.card I2 = j + 1 := by
      by_contra hne
      have h1 : Fintype.card I2 ≤ j := by omega
      have h2 := Nat.mul_le_mul c1 h1
      nlinarith
    let e1 := Fintype.equivFinOfCardEq d1
    let e2 := Fintype.equivFinOfCardEq d2
    refine ⟨fun x => e1 (q1 x), e1.surjective.comp hq1, fun x y => ?_,
      fun x => e2 (q2 x), e2.surjective.comp hq2, fun x y => ?_⟩
    · rw [e1.injective.eq_iff]; exact ha1 x y
    · rw [e2.injective.eq_iff]; exact ha2 x y
  have hinj : Function.Injective fun x => (Q1 x, Q2 x) := fun x y h => by
    rw [Prod.mk.injEq] at h
    exact hsep x y ((hA1 x y).1 h.1) ((hA2 x y).1 h.2)
  have hcc : (Finset.univ.image fun x => (Q1 x, Q2 x))ᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]
    omega
  obtain ⟨⟨t1, t2⟩, ht⟩ := Finset.card_eq_one.1 hcc
  have hne : ∀ x, (Q1 x, Q2 x) ≠ (t1, t2) := fun x hx => by
    have h1 : (t1, t2) ∈ (Finset.univ.image fun x => (Q1 x, Q2 x))ᶜ := by
      rw [ht]; exact Finset.mem_singleton_self _
    rw [Finset.mem_compl] at h1
    exact h1 (Finset.mem_image.2 ⟨x, Finset.mem_univ x, hx⟩)
  have hbij : Function.Bijective
      (fun x => (⟨(Q1 x, Q2 x), hne x⟩ : {c : Fin (j + 1) × Fin (j + 1) // c ≠ (t1, t2)})) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => hinj (Subtype.ext_iff.1 h), ?_⟩
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    omega
  obtain ⟨p1, hp1⟩ := hQ1 t1
  obtain ⟨p2, hp2⟩ := hQ2 t2
  obtain ⟨T1, a1, m1⟩ := up_tree _ nc1 p1 Q1 hQ1 hA1
  obtain ⟨T2, a2, m2⟩ := up_tree _ nc2 p2 Q2 hQ2 hA2
  rw [hp1] at a1 m1
  rw [hp2] at a2 m2
  exact ⟨T1, T2, t1, t2, a1, a2, Equiv.ofBijective _ hbij, fun s hs => m1 s hs,
    fun s hs => m2 s hs⟩

theorem up_nc_of_ne {n k : ℕ} (w : Fin k → Bnd n) (h : up_mon w ≠ 0) :
    up_NC fun a => (w a).1 := by
  rintro a b ⟨⟨x, h1, h1'⟩, ⟨y, h2, h2'⟩, ⟨z, h3, h3'⟩, ⟨t, h4, h4'⟩⟩
  apply h
  apply up_zero w a b
  · exact ⟨x, Finset.mem_inter.2 ⟨h1, h1'⟩⟩
  · exact ⟨y, Finset.mem_sdiff.2 ⟨h2, h2'⟩⟩
  · exact ⟨z, Finset.mem_sdiff.2 ⟨h3', h3⟩⟩
  · refine ⟨t, ?_⟩
    rw [Finset.mem_compl, Finset.mem_union, not_or]
    exact ⟨h4, h4'⟩

theorem up_vanish {n j k : ℕ} {φ : Module.Dual ℚ (H n j ⊗[ℚ] H n k)} (hφ : φ ∈ Sg n j k)
    (σ : Equiv.Perm (Fin n)) (hs : Equiv.Perm.sign σ = -1) (w1 : Fin j → Bnd n)
    (w2 : Fin k → Bnd n) (h1 : act σ (up_mon w1) = up_mon w1)
    (h2 : act σ (up_mon w2) = up_mon w2) : φ (up_x w1 ⊗ₜ[ℚ] up_x w2) = 0 := by
  have h := up_sign hφ σ w1 w1 w2 w2 h1 h2
  rw [hs] at h
  push_cast at h
  linarith

theorem up_key {n j : ℕ} (hj : 1 ≤ j) (ho : Odd (j + 1)) (hn : n = j * (j + 2))
    {φ : Module.Dual ℚ (H n j ⊗[ℚ] H n j)} (hφ : φ ∈ Sg n j j) (w1 w2 : Fin j → Bnd n)
    (h : φ (up_x w1 ⊗ₜ[ℚ] up_x w2) ≠ 0) :
    ∃ T1 T2, up_Good w1 w2 T1 T2 ∧ ¬ T1.Twin ∧ ¬ T2.Twin := by
  have n1 : up_mon w1 ≠ 0 := fun h0 => h (by
    have : (up_x w1 : H n j) = 0 := Subtype.ext h0
    rw [this, TensorProduct.zero_tmul, map_zero])
  have n2 : up_mon w2 ≠ 0 := fun h0 => h (by
    have : (up_x w2 : H n j) = 0 := Subtype.ext h0
    rw [this, TensorProduct.tmul_zero, map_zero])
  have hsep : ∀ x y, (∀ a, x ∈ (w1 a).1 ↔ y ∈ (w1 a).1) →
      (∀ a, x ∈ (w2 a).1 ↔ y ∈ (w2 a).1) → x = y := by
    intro x y h1 h2
    by_contra hxy
    exact h (up_vanish hφ (Equiv.swap x y) (Equiv.Perm.sign_swap hxy) w1 w2
      (up_swap w1 x y h1) (up_swap w2 x y h2))
  obtain ⟨T1, T2, hG⟩ := up_struct hj hn w1 w2 (up_nc_of_ne w1 n1) (up_nc_of_ne w2 n2) hsep
  have hT : ¬ (T1.Twin ∨ T2.Twin) := fun ht => by
    obtain ⟨σ, h1, h2, h3⟩ := up_twin ho hG ht
    exact h (up_vanish hφ σ h3 w1 w2 h1 h2)
  exact ⟨T1, T2, hG, fun a => hT (Or.inl a), fun a => hT (Or.inr a)⟩

theorem sg_upper (j : ℕ) (hj : Even j) (h6 : 6 ≤ j) (K : ℕ) (cl : RT (Fin (j + 1)) → Fin K)
    (hcl : ∀ T T', ¬ T.Twin → ¬ T'.Twin → cl T = cl T' → T.Iso T') :
    Module.finrank ℚ (Sg (j * (j + 2)) j j) ≤ K * K := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = j * (j + 2) := ⟨_, rfl⟩
  rw [← hn]
  have hψ : ∀ c : Fin K × Fin K, ∃ ψ : Sg n j j →ₗ[ℚ] ℚ, ∀ φ : Sg n j j, ψ φ = 0 →
      ∀ (w1 w2 : Fin j → Bnd n) (T1 T2 : RT (Fin (j + 1))), up_Good w1 w2 T1 T2 →
        ¬ T1.Twin → ¬ T2.Twin → cl T1 = c.1 → cl T2 = c.2 →
        φ.1 (up_x w1 ⊗ₜ[ℚ] up_x w2) = 0 := by
    intro c
    by_cases hc : ∃ (w1 w2 : Fin j → Bnd n) (T1 T2 : RT (Fin (j + 1))), up_Good w1 w2 T1 T2 ∧
        ¬ T1.Twin ∧ ¬ T2.Twin ∧ cl T1 = c.1 ∧ cl T2 = c.2
    · obtain ⟨v1, v2, U1, U2, hG, u1, u2, c1, c2⟩ := hc
      refine ⟨(LinearMap.applyₗ (up_x v1 ⊗ₜ[ℚ] up_x v2)) ∘ₗ (Sg n j j).subtype, ?_⟩
      intro φ h0 w1 w2 T1 T2 hG' t1 t2 d1 d2
      have h0' : φ.1 (up_x v1 ⊗ₜ[ℚ] up_x v2) = 0 := h0
      obtain ⟨σ, h1, h2⟩ := up_iso hG hG' (hcl _ _ u1 t1 (c1.trans d1.symm))
        (hcl _ _ u2 t2 (c2.trans d2.symm))
      rw [up_sign φ.2 σ v1 w1 v2 w2 h1 h2, h0', mul_zero]
    · refine ⟨0, fun φ _ w1 w2 T1 T2 hG t1 t2 d1 d2 => ?_⟩
      exact absurd ⟨w1, w2, T1, T2, hG, t1, t2, d1, d2⟩ hc
  choose ψ hψ using hψ
  have hinj : Function.Injective (LinearMap.pi ψ) := by
    rw [injective_iff_map_eq_zero]
    intro φ h0
    apply Subtype.ext
    apply up_ext
    intro w1 w2
    by_contra hne
    obtain ⟨T1, T2, hG, t1, t2⟩ := up_key (by omega) hj.add_one hn φ.2 w1 w2 hne
    exact hne (hψ (cl T1, cl T2) φ (congr_fun h0 (cl T1, cl T2)) w1 w2 T1 T2 hG t1 t2 rfl rfl)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_fintype_fun_eq_card] using h



def ct_Code (N : ℕ) : ℕ → Type
  | 0 => Unit
  | h + 1 => ct_Code N h → Fin (N + 1)

noncomputable instance ct_ft (N : ℕ) : (h : ℕ) → Fintype (ct_Code N h)
  | 0 => (inferInstance : Fintype Unit)
  | h + 1 => by
      classical
      haveI := ct_ft N h
      exact (inferInstance : Fintype (ct_Code N h → Fin (N + 1)))

def ct_leaf (N : ℕ) : (h : ℕ) → ct_Code N h
  | 0 => ()
  | h + 1 => fun _ : ct_Code N h => (0 : Fin (N + 1))

noncomputable def ct_size (N : ℕ) : (h : ℕ) → ct_Code N h → ℕ
  | 0, _ => 1
  | h + 1, f => 1 + ∑ c : ct_Code N h, ((f : ct_Code N h → Fin (N + 1)) c : ℕ) * ct_size N h c

def ct_Good (N : ℕ) : (h : ℕ) → ct_Code N h → Prop
  | 0, _ => True
  | h + 1, f => (∀ c : ct_Code N h, ((f : ct_Code N h → Fin (N + 1)) c : ℕ) ≠ 0 → ct_Good N h c) ∧
      ((f : ct_Code N h → Fin (N + 1)) (ct_leaf N h) : ℕ) ≤ 1

theorem ct_size_pos (N : ℕ) : ∀ h (c : ct_Code N h), 1 ≤ ct_size N h c
  | 0, _ => le_rfl
  | h + 1, f => by
      show 1 ≤ 1 + _
      omega

theorem ct_size_leaf (N : ℕ) : ∀ h, ct_size N h (ct_leaf N h) = 1
  | 0 => rfl
  | h + 1 => by
      show 1 + ∑ c : ct_Code N h, ((0 : Fin (N + 1)) : ℕ) * ct_size N h c = 1
      simp

theorem ct_good_leaf (N : ℕ) : ∀ h, ct_Good N h (ct_leaf N h)
  | 0 => trivial
  | h + 1 => by
      refine ⟨fun c hc => absurd ?_ hc, ?_⟩
      · show ((0 : Fin (N + 1)) : ℕ) = 0
        simp
      · show ((0 : Fin (N + 1)) : ℕ) ≤ 1
        simp

theorem ct_size_two (N : ℕ) : ∀ h (c : ct_Code N h), c ≠ ct_leaf N h → 2 ≤ ct_size N h c
  | 0, _, hc => absurd rfl hc
  | h + 1, f, hf => by
      obtain ⟨c, hc⟩ := Function.ne_iff.mp
        (show (f : ct_Code N h → Fin (N + 1)) ≠ fun _ => 0 from hf)
      have hc' : 1 ≤ ((f : ct_Code N h → Fin (N + 1)) c : ℕ) := by
        have : ((f : ct_Code N h → Fin (N + 1)) c : ℕ) ≠ 0 := fun h0 => hc (Fin.ext (by simpa using h0))
        omega
      have h1 := Finset.single_le_sum
        (f := fun c : ct_Code N h => ((f : ct_Code N h → Fin (N + 1)) c : ℕ) * ct_size N h c)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
      have h2 : 1 ≤ ((f : ct_Code N h → Fin (N + 1)) c : ℕ) * ct_size N h c :=
        Nat.mul_le_mul hc' (ct_size_pos N h c)
      show 2 ≤ 1 + ∑ c : ct_Code N h, ((f : ct_Code N h → Fin (N + 1)) c : ℕ) * ct_size N h c
      exact Nat.add_le_add_left (h2.trans h1) 1

theorem ct_expand (N h : ℕ) (W : ct_Code N h → Fin (N + 1) → ℝ) :
    ∑ f : ct_Code N (h + 1), ∏ c : ct_Code N h, W c ((f : ct_Code N h → Fin (N + 1)) c) =
      ∏ c : ct_Code N h, ∑ k, W c k := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Fintype.sum_equiv (Equiv.refl (ct_Code N h → Fin (N + 1))) _ _ (fun _ => rfl)

theorem ct_pow_size (N h : ℕ) (x : ℝ) (f : ct_Code N (h + 1)) :
    x ^ ct_size N (h + 1) f =
      x * ∏ c : ct_Code N h, (x ^ ct_size N h c) ^ ((f : ct_Code N h → Fin (N + 1)) c : ℕ) := by
  show x ^ (1 + ∑ c : ct_Code N h, ((f : ct_Code N h → Fin (N + 1)) c : ℕ) * ct_size N h c) = _
  rw [pow_add, pow_one, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [← pow_mul, mul_comm]

theorem ct_geom (N : ℕ) (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 0.369 ^ 2) :
    ∑ k : Fin (N + 1), u ^ (k : ℕ) ≤ Real.exp (1.08 * u) := by
  have h2 : (∑ k : Fin (N + 1), u ^ (k : ℕ)) * (1 - u) ≤ 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => u ^ k), geom_sum_mul_neg]
    have := pow_nonneg h0 (N + 1)
    linarith
  have h3 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 1.08 * u by positivity)
  have h4 : 0 < 1 - u := by norm_num at h1; linarith
  have h5 : 1 ≤ (1 + 1.08 * u + (1.08 * u) ^ 2 / 2) * (1 - u) := by
    norm_num at h1
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]
  have h6 := mul_le_mul_of_nonneg_right h3 h4.le
  exact le_of_mul_le_mul_right (h2.trans (h5.trans h6)) h4

theorem ct_num : (0.369 : ℝ) * ((1 + 0.369) * Real.exp (-(1.08 * 0.369)) * Real.exp (1.08 * 0.93)) ≤ 0.93 := by
  have h1 : Real.exp (-(1.08 * 0.369)) * Real.exp (1.08 * 0.93) = Real.exp 0.60588 := by
    rw [← Real.exp_add]
    norm_num
  have h2 : Real.exp 0.60588 ≤ 1.84 := by
    refine (Real.exp_bound' (x := 0.60588) (by norm_num) (by norm_num) (n := 5) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [mul_assoc (1 + 0.369 : ℝ), h1]
  linarith

open Classical in
theorem ct_good_sum (N : ℕ) : ∀ h, ∑ c : ct_Code N h,
    (if ct_Good N h c then (0.369 : ℝ) ^ ct_size N h c else 0) ≤ 0.93
  | 0 => by
      have : ∀ c : ct_Code N 0,
          (if ct_Good N 0 c then (0.369 : ℝ) ^ ct_size N 0 c else 0) = 0.369 := by
        intro c
        rw [if_pos (show ct_Good N 0 c from trivial)]
        show (0.369 : ℝ) ^ 1 = _
        rw [pow_one]
      rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_const]
      have hc : (Finset.univ : Finset (ct_Code N 0)).card = 1 := by
        show Fintype.card (ct_Code N 0) = 1
        exact Fintype.card_eq_one_iff.mpr ⟨(), fun _ => rfl⟩
      rw [hc]
      norm_num
  | h + 1 => by
      have ih := ct_good_sum N h
      let W : ct_Code N h → Fin (N + 1) → ℝ := fun c k =>
        if ((k : ℕ) ≠ 0 → ct_Good N h c) ∧ (c = ct_leaf N h → (k : ℕ) ≤ 1) then
          ((0.369 : ℝ) ^ ct_size N h c) ^ (k : ℕ) else 0
      have h1 : ∀ f : ct_Code N (h + 1),
          (if ct_Good N (h + 1) f then (0.369 : ℝ) ^ ct_size N (h + 1) f else 0) =
            0.369 * ∏ c : ct_Code N h, W c ((f : ct_Code N h → Fin (N + 1)) c) := by
        intro f
        by_cases hf : ct_Good N (h + 1) f
        · rw [if_pos hf, ct_pow_size]
          congr 1
          refine Finset.prod_congr rfl fun c _ => ?_
          exact (if_pos ⟨hf.1 c, fun hc => by rw [hc]; exact hf.2⟩).symm
        · rw [if_neg hf]
          have : ∃ c : ct_Code N h, ¬ (((((f : ct_Code N h → Fin (N + 1)) c : ℕ)) ≠ 0 → ct_Good N h c) ∧
              (c = ct_leaf N h → ((f : ct_Code N h → Fin (N + 1)) c : ℕ) ≤ 1)) := by
            by_contra hcon
            have hcon' := fun c => not_not.mp (not_exists.mp hcon c)
            exact hf ⟨fun c => (hcon' c).1, (hcon' _).2 rfl⟩
          obtain ⟨c, hc⟩ := this
          rw [Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc), mul_zero]
      rw [Finset.sum_congr rfl (fun f _ => h1 f), ← Finset.mul_sum, ct_expand]
      have hW0 : ∀ c k, 0 ≤ W c k := by
        intro c k
        simp only [W]
        split_ifs
        · positivity
        · exact le_rfl
      have h2 : ∀ c : ct_Code N h, ∑ k, W c k ≤
          (if c = ct_leaf N h then (1 + 0.369) * Real.exp (-(1.08 * 0.369)) else 1) *
            Real.exp (1.08 * (if ct_Good N h c then (0.369 : ℝ) ^ ct_size N h c else 0)) := by
        intro c
        by_cases hc : c = ct_leaf N h
        · subst hc
          rw [if_pos rfl, if_pos (ct_good_leaf N h), ct_size_leaf, pow_one, mul_assoc, ← Real.exp_add,
            neg_add_cancel, Real.exp_zero, mul_one]
          have h3 : ∀ k : Fin (N + 1), W (ct_leaf N h) k ≤
              (fun k : ℕ => if k < 2 then (0.369 : ℝ) ^ k else 0) k := by
            intro k
            simp only [W, ct_size_leaf, pow_one]
            split_ifs with h4 h5 h5
            · exact le_rfl
            · exact absurd (h4.2 trivial) (by omega)
            · positivity
            · exact le_rfl
          refine (Finset.sum_le_sum fun k _ => h3 k).trans ?_
          rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < 2 then (0.369 : ℝ) ^ k else 0),
            ← Finset.sum_filter]
          refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range 2) ?_ ?_).trans ?_
          · intro k hk
            simpa using (Finset.mem_filter.mp hk).2
          · intro k _ _
            positivity
          · norm_num [Finset.sum_range_succ]
        · rw [if_neg hc, one_mul]
          by_cases hg : ct_Good N h c
          · rw [if_pos hg]
            refine le_trans (Finset.sum_le_sum fun k _ => ?_) (ct_geom N _ (by positivity)
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (ct_size_two N h c hc)))
            simp only [W]
            split_ifs
            · exact le_rfl
            · positivity
          · rw [if_neg hg, mul_zero, Real.exp_zero]
            rw [Finset.sum_eq_single (0 : Fin (N + 1))]
            · simp only [W]
              split_ifs
              · simp
              · norm_num
            · intro k _ hk
              refine if_neg fun h4 => hg (h4.1 fun h5 => hk (Fin.ext (by simpa using h5)))
            · intro h4
              exact absurd (Finset.mem_univ _) h4
      have h3 := Finset.prod_le_prod (s := Finset.univ)
        (fun c _ => Finset.sum_nonneg fun k _ => hW0 c k) (fun c _ => h2 c)
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ, if_pos (Finset.mem_univ _),
        ← Real.exp_sum, ← Finset.mul_sum] at h3
      have h4 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 1.08 by norm_num))
      refine le_trans (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 ?_)) ?_) ct_num
      · positivity
      · norm_num

open Classical in
theorem ct_good_card (N h r : ℕ) :
    ((Finset.univ.filter fun c : ct_Code N h => ct_Good N h c ∧ ct_size N h c = r).card : ℝ) ≤
      (1 / 0.369 : ℝ) ^ r := by
  have h1 : ((Finset.univ.filter fun c : ct_Code N h => ct_Good N h c ∧ ct_size N h c = r).card : ℝ) *
      (0.369 : ℝ) ^ r ≤ 0.93 := by
    refine le_trans ?_ (ct_good_sum N h)
    rw [← Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun c hc => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun c : ct_Code N h => (0.369 : ℝ) ^ ct_size N h c) ?_ ?_)
    · rw [(Finset.mem_filter.mp hc).2.2]
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2.1⟩
    · intro c _ _
      positivity
  rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
  linarith

noncomputable def ct_Y (h : ℕ) : ℝ := ∑ c : ct_Code 2 h, (0.368 : ℝ) ^ ct_size 2 h c

theorem ct_Y_succ (h : ℕ) : 0.368 * Real.exp (ct_Y h) ≤ ct_Y (h + 1) := by
  unfold ct_Y
  rw [Finset.sum_congr rfl (fun f _ => ct_pow_size 2 h 0.368 f), ← Finset.mul_sum,
    ct_expand 2 h (fun c k => ((0.368 : ℝ) ^ ct_size 2 h c) ^ (k : ℕ)), Real.exp_sum]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun c _ => (Real.exp_pos _).le)
    fun c _ => ?_) (by norm_num)
  have h0 : (0 : ℝ) ≤ (0.368 : ℝ) ^ ct_size 2 h c := by positivity
  have h1 : (0.368 : ℝ) ^ ct_size 2 h c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg h0]))).2
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  linarith

theorem ct_Y_grow (h : ℕ) : (1.0002 : ℝ) ^ h * 0.368 ≤ ct_Y h := by
  induction h with
  | zero =>
      have hu : ct_Y 0 = 0.368 := by
        unfold ct_Y
        have : ∀ c : ct_Code 2 0, (0.368 : ℝ) ^ ct_size 2 0 c = 0.368 := by
          intro c
          show (0.368 : ℝ) ^ 1 = _
          rw [pow_one]
        rw [Finset.sum_congr rfl (fun c _ => this c), Finset.sum_const]
        have hc : (Finset.univ : Finset (ct_Code 2 0)).card = 1 := by
          show Fintype.card (ct_Code 2 0) = 1
          exact Fintype.card_eq_one_iff.mpr ⟨(), fun _ => rfl⟩
        rw [hc, one_smul]
      rw [hu]
      norm_num
  | succ h ih =>
      refine le_trans ?_ (ct_Y_succ h)
      have h1 := Real.add_one_le_exp (ct_Y h - 1)
      have h2 : Real.exp (ct_Y h) = Real.exp (ct_Y h - 1) * Real.exp 1 := by
        rw [← Real.exp_add]
        ring_nf
      have h3 := Real.exp_one_gt_d9
      have h4 : (0 : ℝ) < ct_Y h := lt_of_lt_of_le (by positivity) ih
      have h5 : ct_Y h * 2.718 ≤ Real.exp (ct_Y h) := by
        rw [h2]
        refine mul_le_mul (by linarith) (by linarith) (by norm_num) (Real.exp_pos _).le
      rw [pow_succ]
      linarith

theorem ct_Y_unbounded (C : ℝ) : ∃ h, C < ct_Y h := by
  obtain ⟨h, hh⟩ := pow_unbounded_of_one_lt (C / 0.368) (show (1 : ℝ) < 1.0002 by norm_num)
  refine ⟨h, lt_of_lt_of_le ?_ (ct_Y_grow h)⟩
  rwa [div_lt_iff₀ (by norm_num)] at hh

def ct_Child {V : Type} (T : RT V) (x v : V) : Prop :=
  x ≠ v ∧ T.le x v ∧ ∀ y, T.le x y → T.le y v → y = x ∨ y = v

theorem ct_child_unique {V : Type} (T : RT V) {x y v u : V} (hx : ct_Child T x v)
    (hy : ct_Child T y v) (h1 : T.le u x) (h2 : T.le u y) : x = y := by
  rcases T.chain u x y h1 h2 with h | h
  · rcases hx.2.2 y h hy.2.1 with h' | h'
    · exact h'.symm
    · exact absurd h' hy.1
  · rcases hy.2.2 x h hx.2.1 with h' | h'
    · exact h'
    · exact absurd h' hx.1

open Classical in
noncomputable def ct_D {V : Type} [Fintype V] (T : RT V) (v : V) : Finset V :=
  Finset.univ.filter fun w => T.le w v

theorem ct_mem_D {V : Type} [Fintype V] (T : RT V) (v w : V) : w ∈ ct_D T v ↔ T.le w v := by
  simp [ct_D]

theorem ct_D_lt {V : Type} [Fintype V] (T : RT V) {x y : V} (h1 : T.le x y) (h2 : x ≠ y) :
    (ct_D T x).card < (ct_D T y).card := by
  apply Finset.card_lt_card
  refine ⟨fun w hw => ?_, fun hsub => h2 ?_⟩
  · exact (ct_mem_D T y w).mpr (T.trans _ _ _ ((ct_mem_D T x w).mp hw) h1)
  · exact T.antisymm _ _ h1 ((ct_mem_D T x y).mp (hsub ((ct_mem_D T y y).mpr (T.refl y))))

theorem ct_child_exists {V : Type} [Fintype V] (T : RT V) {u v : V} (hu : T.le u v) (hne : u ≠ v) :
    ∃ x, ct_Child T x v ∧ T.le u x := by
  classical
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun x => T.le u x ∧ T.le x v ∧ x ≠ v) (fun x => (ct_D T x).card)
    ⟨u, by simp [T.refl, hu, hne]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hmax
  refine ⟨x, ⟨hx.2.2, hx.2.1, fun y h1 h2 => ?_⟩, hx.1⟩
  by_contra hcon
  rw [not_or] at hcon
  have h3 := hmax y ⟨T.trans _ _ _ hx.1 h1, h2, hcon.2⟩
  have h4 := ct_D_lt T h1 (fun h => hcon.1 h.symm)
  omega

open Classical in
noncomputable def ct_code {V : Type} [Fintype V] (T : RT V) (N : ℕ) : (h : ℕ) → V → ct_Code N h
  | 0, _ => ()
  | h + 1, v => fun c : ct_Code N h =>
      (⟨min (Finset.univ.filter fun x => ct_Child T x v ∧ ct_code T N h x = c).card N,
        Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (N + 1))

open Classical in
theorem ct_code_succ {V : Type} [Fintype V] (T : RT V) (N h : ℕ) (v : V) (c : ct_Code N h) :
    ((ct_code T N (h + 1) v : ct_Code N h → Fin (N + 1)) c : ℕ) =
      min (Finset.univ.filter fun x => ct_Child T x v ∧ ct_code T N h x = c).card N := rfl

open Classical in
theorem ct_code_succ' {V : Type} [Fintype V] (T : RT V) (N h : ℕ) (hV : Fintype.card V ≤ N)
    (v : V) (c : ct_Code N h) :
    ((ct_code T N (h + 1) v : ct_Code N h → Fin (N + 1)) c : ℕ) =
      (Finset.univ.filter fun x => ct_Child T x v ∧ ct_code T N h x = c).card := by
  rw [ct_code_succ]
  exact min_eq_left ((Finset.card_le_univ _).trans hV)

theorem ct_code_emb {V W : Type} [Fintype V] [Fintype W] (T : RT V) (T' : RT W) (N : ℕ)
    (e : V → W) (he : ∀ u v, T.le u v ↔ T'.le (e u) (e v))
    (hd : ∀ w v, T'.le w (e v) → ∃ u, e u = w) :
    ∀ h v, ct_code T' N h (e v) = ct_code T N h v := by
  classical
  have hinj : Function.Injective e := fun a b hab => T.antisymm _ _
    ((he a b).mpr (by rw [hab]; exact T'.refl _)) ((he b a).mpr (by rw [hab]; exact T'.refl _))
  have hch : ∀ x v, ct_Child T' (e x) (e v) ↔ ct_Child T x v := by
    intro x v
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun h => h1 (by rw [h]), (he _ _).mpr h2, fun y h4 h5 => ?_⟩
      rcases h3 (e y) ((he _ _).mp h4) ((he _ _).mp h5) with h | h
      · exact Or.inl (hinj h)
      · exact Or.inr (hinj h)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun h => h1 (hinj h), (he _ _).mp h2, fun y h4 h5 => ?_⟩
      obtain ⟨u, rfl⟩ := hd y v h5
      rcases h3 u ((he _ _).mpr h4) ((he _ _).mpr h5) with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h])
  intro h
  induction h with
  | zero => intro v; rfl
  | succ h ih =>
      intro v
      refine funext fun c : ct_Code N h => Fin.ext ?_
      rw [ct_code_succ, ct_code_succ]
      congr 1
      rw [← Finset.card_image_of_injective _ hinj]
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨u, rfl⟩ := hd w v h1.2.1
        exact ⟨u, ⟨(hch u v).mp h1, by rw [← ih, h2]⟩, rfl⟩
      · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
        exact ⟨(hch u v).mpr h1, by rw [ih, h2]⟩

theorem ct_code_size {V : Type} [Fintype V] (T : RT V) (N : ℕ) (hV : Fintype.card V ≤ N) :
    ∀ h v, (ct_D T v).card ≤ h + 1 → ct_size N h (ct_code T N h v) = (ct_D T v).card := by
  classical
  intro h
  induction h with
  | zero =>
      intro v hv
      have h1 : 0 < (ct_D T v).card := Finset.card_pos.mpr ⟨v, (ct_mem_D T v v).mpr (T.refl v)⟩
      show 1 = _
      omega
  | succ h ih =>
      intro v hv
      have h1 : ct_D T v = insert v ((Finset.univ.filter fun x => ct_Child T x v).biUnion (ct_D T)) := by
        ext u
        simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and, ct_mem_D]
        constructor
        · intro hu
          by_cases huv : u = v
          · exact Or.inl huv
          · exact Or.inr (ct_child_exists T hu huv)
        · rintro (rfl | ⟨x, hx, hu⟩)
          · exact T.refl _
          · exact T.trans _ _ _ hu hx.2.1
      have h2 : v ∉ (Finset.univ.filter fun x => ct_Child T x v).biUnion (ct_D T) := by
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, ct_mem_D,
          not_exists, not_and]
        intro x hx hvx
        exact hx.1 (T.antisymm _ _ hx.2.1 hvx)
      have h3 : (ct_D T v).card = 1 + ∑ x ∈ Finset.univ.filter (fun x => ct_Child T x v), (ct_D T x).card := by
        conv_lhs => rw [h1]
        rw [Finset.card_insert_of_notMem h2, Finset.card_biUnion, add_comm]
        intro x hx y hy hxy
        show Disjoint (ct_D T x) (ct_D T y)
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        exact hxy (ct_child_unique T (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
          ((ct_mem_D T x u).mp hu1) ((ct_mem_D T y u).mp hu2))
      rw [h3]
      show 1 + ∑ c : ct_Code N h, ((ct_code T N (h + 1) v : ct_Code N h → Fin (N + 1)) c : ℕ) * ct_size N h c = _
      congr 1
      rw [← Finset.sum_fiberwise (Finset.univ.filter fun x => ct_Child T x v) (ct_code T N h)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [ct_code_succ' T N h hV, Finset.filter_filter, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨h4, h5⟩ := (Finset.mem_filter.mp hx).2
      rw [← h5]
      refine ih x ?_
      have := ct_D_lt T h4.2.1 h4.1
      omega

theorem ct_code_good {V : Type} [Fintype V] (T : RT V) (N : ℕ) (hV : Fintype.card V ≤ N)
    (hT : ¬ T.Twin) :
    ∀ h v, (ct_D T v).card ≤ h + 1 → ct_Good N h (ct_code T N h v) := by
  classical
  have hpos : ∀ v, 0 < (ct_D T v).card := fun v =>
    Finset.card_pos.mpr ⟨v, (ct_mem_D T v v).mpr (T.refl v)⟩
  have hleaf : ∀ h x, (ct_D T x).card ≤ h + 1 → ct_code T N h x = ct_leaf N h → ∀ w, T.le w x → w = x := by
    intro h x hx hc w hw
    by_contra hne
    obtain ⟨y, hy, _⟩ := ct_child_exists T hw hne
    cases h with
    | zero =>
        exact hne (Finset.card_le_one.mp hx w ((ct_mem_D T x w).mpr hw) x
          ((ct_mem_D T x x).mpr (T.refl x)))
    | succ h =>
        have h1 := ct_code_succ' T N h hV x (ct_code T N h y)
        rw [hc] at h1
        have h2 : 0 < (Finset.univ.filter fun z => ct_Child T z x ∧
            ct_code T N h z = ct_code T N h y).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, rfl⟩⟩
        rw [← h1] at h2
        exact absurd h2 (by
          show ¬ 0 < ((0 : Fin (N + 1)) : ℕ)
          simp)
  intro h
  induction h with
  | zero => intro v _; trivial
  | succ h ih =>
      intro v hv
      have hlt : ∀ x, ct_Child T x v → (ct_D T x).card ≤ h + 1 := by
        intro x hx
        have := ct_D_lt T hx.2.1 hx.1
        omega
      refine ⟨fun c hc => ?_, ?_⟩
      · rw [ct_code_succ' T N h hV] at hc
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
        rw [← h2]
        exact ih x (hlt x h1)
      · rw [ct_code_succ' T N h hV, Finset.card_le_one]
        intro x hx y hy
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨h3, h4⟩ := (Finset.mem_filter.mp hy).2
        by_contra hne
        have key : ∀ a b, ct_Child T a v → ct_Child T b v → ∀ w, w ≠ a → T.le a w → T.le b w := by
          intro a b ha hb w hw haw
          rcases T.chain a w v haw ha.2.1 with h5 | h5
          · rcases ha.2.2 w haw h5 with h6 | h6
            · exact absurd h6 hw
            · rw [h6]; exact hb.2.1
          · exact T.trans _ _ _ hb.2.1 h5
        exact hT ⟨x, y, hne, hleaf h x (hlt x h1) h2, hleaf h y (hlt y h3) h4,
          fun w hwx hwy => ⟨key x y h1 h3 w hwx, key y x h3 h1 w hwy⟩⟩

theorem ct_exists_map {V W : Type} [Fintype V] [Fintype W] (T : RT V) (T' : RT W) (N : ℕ)
    (hV : Fintype.card V ≤ N) (hW : Fintype.card W ≤ N) :
    ∀ h (v : V) (w : W), (ct_D T v).card ≤ h + 1 → ct_code T N h v = ct_code T' N h w →
      ∃ g : V → W, (∀ u, T.le u v → T'.le (g u) w) ∧
        ∀ u u', T.le u v → T.le u' v → (T.le u u' ↔ T'.le (g u) (g u')) := by
  classical
  intro h
  induction h with
  | zero =>
      intro v w hv _
      have h1 : ∀ u, T.le u v → u = v := by
        intro u hu
        exact Finset.card_le_one.mp hv u ((ct_mem_D T v u).mpr hu) v ((ct_mem_D T v v).mpr (T.refl v))
      refine ⟨fun _ => w, fun _ _ => T'.refl w, fun u u' hu hu' => ?_⟩
      rw [h1 u hu, h1 u' hu']
      exact ⟨fun _ => T'.refl w, fun _ => T.refl v⟩
  | succ h ih =>
      intro v w hv hc
      have h1 : ∀ c : ct_Code N h, ∃ s : V → W,
          (∀ x, ct_Child T x v → ct_code T N h x = c → ct_Child T' (s x) w ∧ ct_code T' N h (s x) = c) ∧
          ∀ x x', ct_Child T x v → ct_code T N h x = c → ct_Child T x' v → ct_code T N h x' = c →
            s x = s x' → x = x' := by
        intro c
        have h2 := ct_code_succ' T N h hV v c
        rw [hc, ct_code_succ' T' N h hW w c] at h2
        let ε := Finset.equivOfCardEq h2.symm
        refine ⟨fun x => if hx : x ∈ Finset.univ.filter (fun x => ct_Child T x v ∧ ct_code T N h x = c)
          then (ε ⟨x, hx⟩ : W) else w, ?_, ?_⟩
        · intro x hx hxc
          have hx' : x ∈ Finset.univ.filter (fun x => ct_Child T x v ∧ ct_code T N h x = c) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxc⟩
          simp only [dif_pos hx']
          exact (Finset.mem_filter.mp (ε ⟨x, hx'⟩).2).2
        · intro x y hx hxc hy hyc hxy
          have hx' : x ∈ Finset.univ.filter (fun x => ct_Child T x v ∧ ct_code T N h x = c) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxc⟩
          have hy' : y ∈ Finset.univ.filter (fun x => ct_Child T x v ∧ ct_code T N h x = c) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hyc⟩
          simp only [dif_pos hx', dif_pos hy'] at hxy
          exact congrArg Subtype.val (ε.injective (Subtype.ext hxy))
      choose s hs hsinj using h1
      have h3 : ∀ x, ∃ g : V → W, ct_Child T x v →
          (∀ u, T.le u x → T'.le (g u) (s (ct_code T N h x) x)) ∧
          ∀ u u', T.le u x → T.le u' x → (T.le u u' ↔ T'.le (g u) (g u')) := by
        intro x
        by_cases hx : ct_Child T x v
        · have h4 := ct_D_lt T hx.2.1 hx.1
          obtain ⟨g, hg⟩ := ih x (s (ct_code T N h x) x) (by omega) (hs _ x hx rfl).2.symm
          exact ⟨g, fun _ => hg⟩
        · exact ⟨fun _ => w, fun h => absurd h hx⟩
      choose G hG using h3
      have h5 : ∀ u, ∃ x, T.le u v → u ≠ v → ct_Child T x v ∧ T.le u x := by
        intro u
        by_cases hu : T.le u v ∧ u ≠ v
        · obtain ⟨x, hx⟩ := ct_child_exists T hu.1 hu.2
          exact ⟨x, fun _ _ => hx⟩
        · exact ⟨u, fun h1 h2 => absurd ⟨h1, h2⟩ hu⟩
      choose p hp using h5
      have hinj : ∀ x x', ct_Child T x v → ct_Child T x' v →
          s (ct_code T N h x) x = s (ct_code T N h x') x' → x = x' := by
        intro x x' hx hx' hxx
        have h6 : ct_code T N h x = ct_code T N h x' := by
          rw [← (hs _ x hx rfl).2, hxx, (hs _ x' hx' rfl).2]
        rw [h6] at hxx
        exact hsinj _ x x' hx h6 hx' rfl hxx
      have hm : ∀ u, T.le u v → u ≠ v → T'.le (G (p u) u) (s (ct_code T N h (p u)) (p u)) :=
        fun u hu hne => (hG (p u) (hp u hu hne).1).1 u (hp u hu hne).2
      have hcw : ∀ u, T.le u v → u ≠ v → ct_Child T' (s (ct_code T N h (p u)) (p u)) w :=
        fun u hu hne => (hs _ (p u) (hp u hu hne).1 rfl).1
      refine ⟨fun u => if u = v then w else G (p u) u, ?_, ?_⟩
      · intro u hu
        by_cases huv : u = v
        · simp only [if_pos huv]
          exact T'.refl w
        · simp only [if_neg huv]
          exact T'.trans _ _ _ (hm u hu huv) (hcw u hu huv).2.1
      · intro u u' hu hu'
        by_cases huv : u = v
        · by_cases huv' : u' = v
          · simp only [if_pos huv, if_pos huv']
            rw [huv, huv']
            exact ⟨fun _ => T'.refl w, fun _ => T.refl v⟩
          · simp only [if_pos huv, if_neg huv']
            constructor
            · intro h7
              rw [huv] at h7
              exact absurd (T.antisymm _ _ hu' h7) huv'
            · intro h7
              have h8 := hcw u' hu' huv'
              exact absurd (T'.antisymm _ _ h8.2.1 (T'.trans _ _ _ h7 (hm u' hu' huv'))) h8.1
        · by_cases huv' : u' = v
          · simp only [if_neg huv, if_pos huv']
            rw [huv']
            exact ⟨fun _ => T'.trans _ _ _ (hm u hu huv) (hcw u hu huv).2.1, fun _ => hu⟩
          · simp only [if_neg huv, if_neg huv']
            by_cases hpp : p u = p u'
            · rw [← hpp]
              exact (hG (p u) (hp u hu huv).1).2 u u' (hp u hu huv).2 (by rw [hpp]; exact (hp u' hu' huv').2)
            · constructor
              · intro h7
                exact absurd (ct_child_unique T (hp u hu huv).1 (hp u' hu' huv').1 (hp u hu huv).2
                  (T.trans _ _ _ h7 (hp u' hu' huv').2)) hpp
              · intro h7
                exact absurd (hinj _ _ (hp u hu huv).1 (hp u' hu' huv').1
                  (ct_child_unique T' (hcw u hu huv) (hcw u' hu' huv') (hm u hu huv)
                    (T'.trans _ _ _ h7 (hm u' hu' huv')))) hpp

inductive ct_SL {ι : Type} {V : ι → Type} (le : ∀ i, V i → V i → Prop) :
    Option (Σ i, V i) → Option (Σ i, V i) → Prop
  | top (u : Option (Σ i, V i)) : ct_SL le u none
  | sub (i : ι) (a b : V i) (h : le i a b) : ct_SL le (some ⟨i, a⟩) (some ⟨i, b⟩)

theorem ct_SL_inv {ι : Type} {V : ι → Type} {le : ∀ i, V i → V i → Prop} {i : ι} {a : V i}
    {y : Option (Σ i, V i)} (h : ct_SL le (some ⟨i, a⟩) y) :
    y = none ∨ ∃ b, y = some ⟨i, b⟩ ∧ le i a b := by
  cases h with
  | top => exact Or.inl rfl
  | sub _ _ b h => exact Or.inr ⟨b, rfl, h⟩

theorem ct_SL_inv' {ι : Type} {V : ι → Type} {le : ∀ i, V i → V i → Prop} {i : ι} {b : V i}
    {x : Option (Σ i, V i)} (h : ct_SL le x (some ⟨i, b⟩)) :
    ∃ a, x = some ⟨i, a⟩ ∧ le i a b := by
  cases h with
  | sub _ a _ h => exact ⟨a, rfl, h⟩

theorem ct_some_inj {ι : Type} {V : ι → Type} {i : ι} {a b : V i}
    (h : (some ⟨i, a⟩ : Option (Σ i, V i)) = some ⟨i, b⟩) : a = b :=
  eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2

theorem ct_SL_some {ι : Type} {V : ι → Type} {le : ∀ i, V i → V i → Prop} {i : ι} {a b : V i} :
    ct_SL le (some ⟨i, a⟩) (some ⟨i, b⟩) ↔ le i a b := by
  constructor
  · intro h
    rcases ct_SL_inv h with h' | ⟨b', h', h''⟩
    · exact absurd h' (by simp)
    · rw [ct_some_inj h']
      exact h''
  · exact ct_SL.sub i a b

def ct_join {ι : Type} {V : ι → Type} (T : ∀ i, RT (V i)) : RT (Option (Σ i, V i)) where
  le := ct_SL fun i => (T i).le
  refl := by
    rintro (_ | ⟨i, a⟩)
    · exact ct_SL.top _
    · exact ct_SL.sub i a a ((T i).refl a)
  trans := by
    rintro (_ | ⟨i, a⟩) v w h1 h2
    · cases h1
      exact h2
    · rcases ct_SL_inv h1 with rfl | ⟨b, rfl, h3⟩
      · cases h2
        exact ct_SL.top _
      · rcases ct_SL_inv h2 with rfl | ⟨c, rfl, h4⟩
        · exact ct_SL.top _
        · exact ct_SL.sub i a c ((T i).trans _ _ _ h3 h4)
  antisymm := by
    rintro (_ | ⟨i, a⟩) v h1 h2
    · cases h1
      rfl
    · rcases ct_SL_inv h1 with rfl | ⟨b, rfl, h3⟩
      · cases h2
      · rw [(T i).antisymm a b h3 (ct_SL_some.mp h2)]
  chain := by
    rintro (_ | ⟨i, u⟩) a b h1 h2
    · cases h1
      exact Or.inr (ct_SL.top _)
    · rcases ct_SL_inv h1 with rfl | ⟨x, rfl, h3⟩
      · exact Or.inr (ct_SL.top _)
      · rcases ct_SL_inv h2 with rfl | ⟨y, rfl, h4⟩
        · exact Or.inl (ct_SL.top _)
        · rcases (T i).chain u x y h3 h4 with h | h
          · exact Or.inl (ct_SL.sub i x y h)
          · exact Or.inr (ct_SL.sub i y x h)
  top := ⟨none, fun u => ct_SL.top u⟩

theorem ct_realize (N : ℕ) : ∀ h (c : ct_Code N h), ∃ (V : Type) (_ : Fintype V) (T : RT V) (t : V),
    (∀ u, T.le u t) ∧ Fintype.card V = ct_size N h c ∧ ct_code T N h t = c := by
  classical
  intro h
  induction h with
  | zero =>
      intro c
      refine ⟨Unit, inferInstance, ⟨fun _ _ => True, fun _ => trivial, fun _ _ _ _ _ => trivial,
        fun _ _ _ _ => rfl, fun _ _ _ _ _ => Or.inl trivial, ⟨(), fun _ => trivial⟩⟩, (),
        fun _ => trivial, ?_, rfl⟩
      show Fintype.card Unit = 1
      simp
  | succ h ih =>
      intro f
      choose V iV T t ht hcard hcode using ih
      obtain ⟨m, hm⟩ : ∃ m : ct_Code N h → ℕ, ∀ d, m d = ((f : ct_Code N h → Fin (N + 1)) d : ℕ) :=
        ⟨_, fun _ => rfl⟩
      let S : RT (Option (Σ i : (Σ d : ct_Code N h, Fin (m d)), V i.1)) := ct_join fun i => T i.1
      have hS : ∀ (d : ct_Code N h) (k : Fin (m d)) (a : V d),
          ct_code S N h (some ⟨⟨d, k⟩, a⟩) = ct_code (T d) N h a := by
        intro d k a
        refine ct_code_emb (T d) S N
          (fun a => (some ⟨⟨d, k⟩, a⟩ : Option (Σ i : (Σ d : ct_Code N h, Fin (m d)), V i.1))) ?_ ?_ h a
        · intro u v
          exact (ct_SL_some (le := fun i : (Σ d : ct_Code N h, Fin (m d)) => (T i.1).le)
            (i := ⟨d, k⟩)).symm
        · intro w v hw
          obtain ⟨a, ha, _⟩ := ct_SL_inv' hw
          exact ⟨a, ha.symm⟩
      refine ⟨Option (Σ i : (Σ d : ct_Code N h, Fin (m d)), V i.1), inferInstance, S, none,
        fun u => ct_SL.top u, ?_, ?_⟩
      · rw [Fintype.card_option, Fintype.card_sigma, Fintype.sum_sigma, add_comm]
        show _ = 1 + ∑ c : ct_Code N h, ((f : ct_Code N h → Fin (N + 1)) c : ℕ) * ct_size N h c
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        show ∑ _k : Fin (m d), Fintype.card (V d) = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hcard, hm]
      · refine funext fun d : ct_Code N h => Fin.ext ?_
        rw [ct_code_succ, ← hm]
        have h1 : (Finset.univ.filter fun x => ct_Child S x none ∧ ct_code S N h x = d) =
            (Finset.univ : Finset (Fin (m d))).image fun k =>
              (some ⟨⟨d, k⟩, t d⟩ : Option (Σ i : (Σ d : ct_Code N h, Fin (m d)), V i.1)) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · rintro ⟨h1, h2⟩
            rcases x with _ | ⟨⟨d', k⟩, a⟩
            · exact absurd rfl h1.1
            · have h3 : t d' = a := by
                rcases h1.2.2 (some ⟨⟨d', k⟩, t d'⟩) (ct_SL.sub _ _ _ (ht d' a)) (ct_SL.top _) with h5 | h5
                · exact ct_some_inj (V := fun i : (Σ d : ct_Code N h, Fin (m d)) => V i.1) h5
                · exact absurd h5 (by simp)
              subst h3
              rw [hS, hcode] at h2
              subst h2
              exact ⟨k, rfl⟩
          · rintro ⟨k, rfl⟩
            refine ⟨⟨by simp, ct_SL.top _, fun y h1 _ => ?_⟩, by rw [hS, hcode]⟩
            rcases ct_SL_inv h1 with h | ⟨b, h, h2⟩
            · exact Or.inr h
            · left
              rw [h, (T d).antisymm _ _ (ht d b) h2]
        rw [h1, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
        · refine min_eq_left ?_
          rw [hm]
          exact Nat.lt_succ_iff.mp (Fin.is_lt _)
        · intro k k' hk
          have h2 : (⟨d, k⟩ : (Σ d : ct_Code N h, Fin (m d))) = ⟨d, k'⟩ :=
            congrArg Sigma.fst (Option.some.inj hk)
          exact eq_of_heq (Sigma.mk.inj h2).2

theorem ct_realize_fin (N h r : ℕ) (c : ct_Code N h) (hc : ct_size N h c = r) :
    ∃ T : RT (Fin r), ∃ t, (∀ u, T.le u t) ∧ ct_code T N h t = c := by
  obtain ⟨V, _, T, t, ht, hcard, hcode⟩ := ct_realize N h c
  let e : V ≃ Fin r := Fintype.equivFinOfCardEq (hcard.trans hc)
  let T' : RT (Fin r) :=
    { le := fun a b => T.le (e.symm a) (e.symm b)
      refl := fun a => T.refl _
      trans := fun a b c h1 h2 => T.trans _ _ _ h1 h2
      antisymm := fun a b h1 h2 => e.symm.injective (T.antisymm _ _ h1 h2)
      chain := fun u a b h1 h2 => T.chain _ _ _ h1 h2
      top := ⟨e t, fun u => by rw [e.symm_apply_apply]; exact ht _⟩ }
  refine ⟨T', e t, fun u => ?_, ?_⟩
  · show T.le (e.symm u) (e.symm (e t))
    rw [e.symm_apply_apply]
    exact ht _
  · rw [← hcode]
    refine ct_code_emb T T' N e (fun u v => ?_) (fun w v _ => ⟨e.symm w, e.apply_symm_apply w⟩) h t
    show _ ↔ T.le (e.symm (e u)) (e.symm (e v))
    rw [e.symm_apply_apply, e.symm_apply_apply]

theorem ct_iso_code {V W : Type} [Fintype V] [Fintype W] (T : RT V) (T' : RT W) (N h : ℕ)
    (hi : T.Iso T') (t : V) (t' : W) (ht : ∀ u, T.le u t) (ht' : ∀ u, T'.le u t') :
    ct_code T N h t = ct_code T' N h t' := by
  obtain ⟨e, he⟩ := hi
  have h1 : e t = t' := by
    refine T'.antisymm _ _ (ht' _) ?_
    have := (he (e.symm t') t).mp (ht _)
    rwa [e.apply_symm_apply] at this
  rw [← h1]
  exact (ct_code_emb T T' N e he (fun w v _ => ⟨e.symm w, e.apply_symm_apply w⟩) h t).symm

open Classical in
theorem ct_family (N h r : ℕ) :
    ∃ F : Fin (Finset.univ.filter fun c : ct_Code N h => ct_size N h c = r).card → RT (Fin r),
      ∀ a b, (F a).Iso (F b) → a = b := by
  have h1 : ∀ a : Fin (Finset.univ.filter fun c : ct_Code N h => ct_size N h c = r).card,
      ∃ T : RT (Fin r), ∃ t, (∀ u, T.le u t) ∧ ct_code T N h t =
        ((Finset.equivFin _).symm a : (Finset.univ.filter fun c : ct_Code N h => ct_size N h c = r)).1 :=
    fun a => ct_realize_fin N h r _ (Finset.mem_filter.mp ((Finset.equivFin _).symm a).2).2
  choose F t ht hF using h1
  refine ⟨F, fun a b hab => ?_⟩
  have h2 := ct_iso_code (F a) (F b) N h hab (t a) (t b) (ht a) (ht b)
  rw [hF, hF] at h2
  exact (Finset.equivFin _).symm.injective (Subtype.ext h2)

theorem count_upper (r : ℕ) (hr : 1 ≤ r) : ∃ K : ℕ, ∃ cl : RT (Fin r) → Fin K,
    (∀ T T', ¬ T.Twin → ¬ T'.Twin → cl T = cl T' → T.Iso T') ∧
    (K : ℝ) ≤ 1 + (1 / 0.369 : ℝ) ^ r := by
  classical
  have h1 : ∀ T : RT (Fin r), ∃ t, ∀ u, T.le u t := fun T => T.top
  choose t ht using h1
  have hcard : Fintype.card (Fin r) ≤ r := by simp
  have hD : ∀ T : RT (Fin r), (ct_D T (t T)).card = r := by
    intro T
    have : ct_D T (t T) = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun u => (ct_mem_D T _ u).mpr (ht T u)
    rw [this, Finset.card_univ, Fintype.card_fin]
  let s := Finset.univ.filter fun c : ct_Code r r => ct_Good r r c ∧ ct_size r r c = r
  have hs : ∀ T : RT (Fin r), ¬ T.Twin → ct_code T r r (t T) ∈ s := by
    intro T hT
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ct_code_good T r hcard hT r _ ?_, ?_⟩
    · rw [hD]; omega
    · rw [ct_code_size T r hcard r _ (by rw [hD]; omega), hD]
  refine ⟨s.card + 1, fun T => if h : ct_code T r r (t T) ∈ s then (s.equivFin ⟨_, h⟩).castSucc
    else Fin.last _, ?_, ?_⟩
  · intro T T' hT hT' h
    simp only [dif_pos (hs T hT), dif_pos (hs T' hT')] at h
    have h2 : ct_code T r r (t T) = ct_code T' r r (t T') :=
      congrArg Subtype.val (s.equivFin.injective (Fin.castSucc_injective _ h))
    obtain ⟨g, _, hg⟩ := ct_exists_map T T' r hcard hcard r (t T) (t T') (by rw [hD]; omega) h2
    have hg' : ∀ u u', T.le u u' ↔ T'.le (g u) (g u') := fun u u' => hg u u' (ht T u) (ht T u')
    have hinj : Function.Injective g := fun a b hab => T.antisymm _ _
      ((hg' a b).mpr (by rw [hab]; exact T'.refl _)) ((hg' b a).mpr (by rw [hab]; exact T'.refl _))
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), hg'⟩
  · have h3 : (s.card : ℝ) ≤ (1 / 0.369 : ℝ) ^ r := ct_good_card r r r
    rw [Nat.cast_add, Nat.cast_one]
    linarith

theorem count_lower (R0 : ℕ) : ∃ r, R0 ≤ r ∧ ∃ K : ℕ, ∃ F : Fin K → RT (Fin r),
    (∀ a b, (F a).Iso (F b) → a = b) ∧ (1 / 0.368 : ℝ) ^ r / (r : ℝ) ^ 2 ≤ K := by
  classical
  by_contra hcon
  have hlt : ∀ h r, R0 ≤ r →
      ((Finset.univ.filter fun c : ct_Code 2 h => ct_size 2 h c = r).card : ℝ) <
        (1 / 0.368 : ℝ) ^ r / (r : ℝ) ^ 2 := by
    intro h r hr
    obtain ⟨F, hF⟩ := ct_family 2 h r
    by_contra hle
    exact hcon ⟨r, hr, _, F, hF, not_lt.mp hle⟩
  have hM : ∀ h r, (Finset.univ.filter fun c : ct_Code 2 h => ct_size 2 h c = r).card ≤
      Fintype.card (Fin r → Fin r → Prop) := by
    intro h r
    obtain ⟨F, hF⟩ := ct_family 2 h r
    have h1 : Function.Injective fun a => (F a).le := by
      intro a b hab
      exact hF a b ⟨Equiv.refl _, fun u v => iff_of_eq (congrFun (congrFun hab u) v)⟩
    have h2 := Fintype.card_le_of_injective _ h1
    rwa [Fintype.card_fin] at h2
  let A : ℕ → ℝ := fun r => (if r < R0 then (Fintype.card (Fin r → Fin r → Prop) : ℝ) * 0.368 ^ r else 0) +
    1 / (r : ℝ) ^ 2
  have hA0 : ∀ r, 0 ≤ A r := by
    intro r
    simp only [A]
    refine add_nonneg ?_ (by positivity)
    split_ifs
    · positivity
    · exact le_rfl
  have hA : Summable A := by
    refine Summable.add
      (f := fun r : ℕ => if r < R0 then (Fintype.card (Fin r → Fin r → Prop) : ℝ) * 0.368 ^ r else 0)
      (g := fun r : ℕ => 1 / (r : ℝ) ^ 2) ?_ (Real.summable_one_div_nat_pow.mpr (by norm_num))
    refine summable_of_ne_finset_zero (s := Finset.range R0) fun r hr => ?_
    exact if_neg (by simpa using hr)
  obtain ⟨h, hh⟩ := ct_Y_unbounded (∑' r, A r)
  refine absurd hh (not_lt.mpr ?_)
  have h2 : ct_Y h = ∑ r ∈ Finset.univ.image (ct_size 2 h),
      ((Finset.univ.filter fun c : ct_Code 2 h => ct_size 2 h c = r).card : ℝ) * 0.368 ^ r := by
    unfold ct_Y
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image (ct_size 2 h)) (g := ct_size 2 h)
      (fun c hc => Finset.mem_image_of_mem _ hc)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
  rw [h2]
  refine le_trans (Finset.sum_le_sum fun r _ => ?_) (hA.sum_le_tsum _ fun r _ => hA0 r)
  have hp : (0 : ℝ) < 0.368 ^ r := by positivity
  by_cases hr : r < R0
  · have h3 : ((Finset.univ.filter fun c : ct_Code 2 h => ct_size 2 h c = r).card : ℝ) ≤
        (Fintype.card (Fin r → Fin r → Prop) : ℝ) := by exact_mod_cast hM h r
    simp only [A, if_pos hr]
    have h4 := mul_le_mul_of_nonneg_right h3 hp.le
    have h5 : (0 : ℝ) ≤ 1 / (r : ℝ) ^ 2 := by positivity
    linarith
  · simp only [A, if_neg hr, zero_add]
    have h4 := mul_le_mul_of_nonneg_right (hlt h r (not_lt.mp hr)).le hp.le
    refine h4.trans (le_of_eq ?_)
    rw [div_mul_eq_mul_div, ← mul_pow]
    norm_num

theorem growth : ∃ R0 : ℕ, 6 ≤ R0 ∧ ∀ r j : ℕ, R0 ≤ r → r ≤ j → j ≤ r + 1 →
    ((j * (j + 2) : ℕ) : ℝ) * (1 + (1 / 0.369 : ℝ) ^ (j + 1)) ^ 2 <
      ((1 / 0.368 : ℝ) ^ r / (r : ℝ) ^ 2) ^ 2 := by
  have hq : (1 : ℝ) < 0.369 / 0.368 := by norm_num
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 3 hq
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 42 by norm_num)))
  refine ⟨max N 6, le_max_right _ _, ?_⟩
  intro r j hr h1 h2
  have hrN := hN r ((le_max_left _ _).trans hr)
  have hr6 : 6 ≤ r := (le_max_right _ _).trans hr
  have hrr : (6 : ℝ) ≤ r := by exact_mod_cast hr6
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 / 0.369 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / 0.368 := ⟨_, rfl⟩
  rw [← hb, ← ha]
  have hb1 : (1 : ℝ) ≤ b := by rw [hb]; norm_num
  have hb4 : b ^ 4 ≤ 54 := by rw [hb]; norm_num
  have hab : a = (0.369 / 0.368) * b := by rw [ha, hb]; norm_num
  have hbr : 0 < b ^ r := by positivity
  have key : 42 * (r : ℝ) ^ 3 * b ^ r < a ^ r := by
    rw [hab, mul_pow]
    have hc : (0 : ℝ) < (0.369 / 0.368 : ℝ) ^ r := by positivity
    have h3 : (r : ℝ) ^ 3 < 1 / 42 * (0.369 / 0.368 : ℝ) ^ r := (div_lt_iff₀ hc).1 hrN
    have h4 : 42 * (r : ℝ) ^ 3 < (0.369 / 0.368 : ℝ) ^ r := by linarith
    exact mul_lt_mul_of_pos_right h4 hbr
  have hj : ((j * (j + 2) : ℕ) : ℝ) ≤ 8 * (r : ℝ) ^ 2 := by
    have h3 : j * (j + 2) ≤ (r + 1) * (r + 3) := Nat.mul_le_mul h2 (by omega)
    have h4 : ((j * (j + 2) : ℕ) : ℝ) ≤ ((r : ℝ) + 1) * (r + 3) := by exact_mod_cast h3
    nlinarith
  have hp : b ^ (j + 1) ≤ b ^ (r + 2) := pow_le_pow_right₀ hb1 (by omega)
  have hp1 : 1 ≤ b ^ (r + 2) := one_le_pow₀ hb1
  have hpj : 0 < b ^ (j + 1) := by positivity
  have hs : (1 + b ^ (j + 1)) ^ 2 ≤ 216 * (b ^ r) ^ 2 := by
    have h3 : (1 + b ^ (j + 1)) ^ 2 ≤ (2 * b ^ (r + 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h4 : (2 * b ^ (r + 2)) ^ 2 = 4 * b ^ 4 * (b ^ r) ^ 2 := by ring
    rw [h4] at h3
    have h5 : 0 < (b ^ r) ^ 2 := by positivity
    nlinarith
  have hsq : (42 * (r : ℝ) ^ 3 * b ^ r) ^ 2 < (a ^ r) ^ 2 :=
    pow_lt_pow_left₀ key (by positivity) two_ne_zero
  have hr4 : (0 : ℝ) < ((r : ℝ) ^ 2) ^ 2 := by positivity
  rw [div_pow, lt_div_iff₀ hr4]
  have h6 : ((j * (j + 2) : ℕ) : ℝ) * (1 + b ^ (j + 1)) ^ 2 ≤
      (8 * (r : ℝ) ^ 2) * (216 * (b ^ r) ^ 2) :=
    mul_le_mul hj hs (by positivity) (by positivity)
  calc ((j * (j + 2) : ℕ) : ℝ) * (1 + b ^ (j + 1)) ^ 2 * ((r : ℝ) ^ 2) ^ 2
      ≤ (8 * (r : ℝ) ^ 2) * (216 * (b ^ r) ^ 2) * ((r : ℝ) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right h6 hr4.le
    _ ≤ (42 * (r : ℝ) ^ 3 * b ^ r) ^ 2 := by
        have h7 : 0 ≤ (r : ℝ) ^ 6 * (b ^ r) ^ 2 := by positivity
        nlinarith
    _ < (a ^ r) ^ 2 := hsq


end CE

open OMA.S_arxiv_2408_10728 CE in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2408_10728.main) := by
  intro hmain
  obtain ⟨R0, h6, hg⟩ := growth
  obtain ⟨r, hr, K, F, hF, hK⟩ := count_lower R0
  obtain ⟨j, hrj, hjr, hj, F1, hF1⟩ : ∃ j, r ≤ j ∧ j ≤ r + 1 ∧ Even j ∧
      ∃ F1 : Fin K → RT (Fin j), ∀ a b, (F1 a).Iso (F1 b) → a = b := by
    rcases Nat.even_or_odd r with he | ho
    · exact ⟨r, le_rfl, by omega, he, F, hF⟩
    · obtain ⟨F1, hF1⟩ := RT_succ r K F hF
      exact ⟨r + 1, by omega, le_rfl, ho.add_one, F1, hF1⟩
  obtain ⟨F2, hF2⟩ := RT_succ j K F1 hF1
  obtain ⟨F3, hF3⟩ := RT_succ (j + 1) K F2 hF2
  obtain ⟨B, cl, hcl, hB⟩ := count_upper (j + 1) (by omega)
  have h1 := sg_lower j hj (by omega) K K F1 F3 hF1 hF3
  have h2 := sg_upper j hj (by omega) B cl hcl
  have hn : j + 1 ≤ j * (j + 2) - 3 := by
    have : j * 8 ≤ j * (j + 2) := Nat.mul_le_mul_left j (by omega)
    omega
  have h3 := sg_mono (j * (j + 2)) (j - 1) j j (j + 1)
    (hmain (j * (j + 2)) (by omega) (j - 1) j j (j + 1) (by omega) le_rfl (by omega) (by omega) hn)
  have h4 : K * K ≤ (j * (j + 2)) * (B * B) :=
    h1.trans (Nat.mul_le_mul_left _ (h3.trans h2))
  have h5 : (K : ℝ) * K ≤ ((j * (j + 2) : ℕ) : ℝ) * (B * B) := by exact_mod_cast h4
  have h7 := hg r j hr hrj hjr
  have h8 : ((1 / 0.368 : ℝ) ^ r / (r : ℝ) ^ 2) ^ 2 ≤ (K : ℝ) * K := by
    rw [sq]
    exact mul_le_mul hK hK (by positivity) (by positivity)
  have h9 : ((j * (j + 2) : ℕ) : ℝ) * (B * B) ≤
      ((j * (j + 2) : ℕ) : ℝ) * (1 + (1 / 0.369 : ℝ) ^ (j + 1)) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sq]
    exact mul_le_mul hB hB (by positivity) (by positivity)
  linarith
