import OMAReductions.R_Erdos103_erdos_103_R4

/-!
# Proof of Erdos103.erdos_103.R4.H2

Any set `B` in `S` admits an isometry `f : ℝ² ≃ᵢ ℝ²` sending `B` onto `A`.
Since the three anchors `a, b, c` lie in `B` and separate points of `ℝ²` by
their distances, two isometries `f₁, f₂` agreeing on `(a, b, c)` satisfy
`dist p (f₁.symm (f₂ x)) = dist p x` for `p ∈ {a, b, c}`, hence `f₁ = f₂`
and therefore `B₁ = B₂`. Thus `S` injects into `A ×ˢ A ×ˢ A`, giving
`S.card ≤ A.card ^ 3`.
-/

namespace OMA.P_Erdos103_erdos_103_R4_H2

open Erdos103 EuclideanGeometry

private lemma exists_iso_to {A B : Finset ℝ²}
    (h : B = A ∨ Congruent B A ∨ Congruent A B) :
    ∃ f : ℝ² ≃ᵢ ℝ², f '' (B : Set ℝ²) = (A : Set ℝ²) := by
  rcases h with rfl | ⟨f, hf⟩ | ⟨f, hf⟩
  · exact ⟨IsometryEquiv.refl ℝ², Set.image_id _⟩
  · exact ⟨f, hf⟩
  · refine ⟨f.symm, ?_⟩
    rw [← hf, Set.image_image]
    simp

private lemma eq_of_agree_on_anchors {a b c : ℝ²}
    (hres : ∀ x y : ℝ², dist a x = dist a y → dist b x = dist b y → dist c x = dist c y → x = y)
    {f₁ f₂ : ℝ² ≃ᵢ ℝ²}
    (ha : f₁ a = f₂ a) (hb : f₁ b = f₂ b) (hc : f₁ c = f₂ c) :
    ∀ x : ℝ², f₁ x = f₂ x := by
  intro x
  have h1 : f₁.symm (f₂ x) = x := by
    apply hres
    · calc
        dist a (f₁.symm (f₂ x)) = dist (f₁ a) (f₁ (f₁.symm (f₂ x))) := (f₁.dist_eq _ _).symm
        _ = dist (f₁ a) (f₂ x) := by rw [f₁.apply_symm_apply]
        _ = dist (f₂ a) (f₂ x) := by rw [ha]
        _ = dist a x := f₂.dist_eq _ _
    · calc
        dist b (f₁.symm (f₂ x)) = dist (f₁ b) (f₁ (f₁.symm (f₂ x))) := (f₁.dist_eq _ _).symm
        _ = dist (f₁ b) (f₂ x) := by rw [f₁.apply_symm_apply]
        _ = dist (f₂ b) (f₂ x) := by rw [hb]
        _ = dist b x := f₂.dist_eq _ _
    · calc
        dist c (f₁.symm (f₂ x)) = dist (f₁ c) (f₁ (f₁.symm (f₂ x))) := (f₁.dist_eq _ _).symm
        _ = dist (f₁ c) (f₂ x) := by rw [f₁.apply_symm_apply]
        _ = dist (f₂ c) (f₂ x) := by rw [hc]
        _ = dist c x := f₂.dist_eq _ _
  calc
    f₁ x = f₁ (f₁.symm (f₂ x)) := by rw [h1]
    _ = f₂ x := f₁.apply_symm_apply (f₂ x)

end OMA.P_Erdos103_erdos_103_R4_H2

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R4.H2 := by
  classical
  intro a b c hres A S hS
  let P := EuclideanSpace ℝ (Fin 2)
  let iso : Finset P → P ≃ᵢ P := fun B =>
    if hB : B ∈ S then Classical.choose (OMA.P_Erdos103_erdos_103_R4_H2.exists_iso_to (hS B hB).2.2.2)
    else IsometryEquiv.refl P
  have hiso : ∀ B ∈ S, (iso B) '' (B : Set P) = (A : Set P) := by
    intro B hB
    simp only [iso, dif_pos hB]
    exact Classical.choose_spec (OMA.P_Erdos103_erdos_103_R4_H2.exists_iso_to (hS B hB).2.2.2)
  let tag : Finset P → P × P × P := fun B => (iso B a, iso B b, iso B c)
  have hmaps : Set.MapsTo tag (S : Set (Finset P)) ((A ×ˢ (A ×ˢ A) : Finset (P × P × P)) : Set (P × P × P)) := by
    intro B hB
    have hB' : B ∈ S := Finset.mem_coe.mp hB
    have hmem := hS B hB'
    have hfa : iso B a ∈ (A : Set P) := hiso B hB' ▸ ⟨a, Finset.mem_coe.mpr hmem.1, rfl⟩
    have hfb : iso B b ∈ (A : Set P) := hiso B hB' ▸ ⟨b, Finset.mem_coe.mpr hmem.2.1, rfl⟩
    have hfc : iso B c ∈ (A : Set P) := hiso B hB' ▸ ⟨c, Finset.mem_coe.mpr hmem.2.2.1, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_coe.mp hfa,
      Finset.mem_product.mpr ⟨Finset.mem_coe.mp hfb, Finset.mem_coe.mp hfc⟩⟩)
  have hinj : Set.InjOn tag (S : Set (Finset P)) := by
    intro B₁ hB₁ B₂ hB₂ heq
    have hB₁' : B₁ ∈ S := Finset.mem_coe.mp hB₁
    have hB₂' : B₂ ∈ S := Finset.mem_coe.mp hB₂
    have ha : iso B₁ a = iso B₂ a := congrArg Prod.fst heq
    have hb : iso B₁ b = iso B₂ b := congrArg (fun p => p.2.1) heq
    have hc : iso B₁ c = iso B₂ c := congrArg (fun p => p.2.2) heq
    have hfun := OMA.P_Erdos103_erdos_103_R4_H2.eq_of_agree_on_anchors hres ha hb hc
    have himg : (iso B₁) '' (B₁ : Set P) = (iso B₁) '' (B₂ : Set P) := by
      rw [hiso B₁ hB₁', ← hiso B₂ hB₂']
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, hfun x⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (hfun x).symm⟩
    exact Finset.coe_injective (Set.image_injective.mpr (iso B₁).injective himg)
  calc
    S.card ≤ (A ×ˢ (A ×ˢ A)).card := Finset.card_le_card_of_injOn tag hmaps hinj
    _ = A.card * (A.card * A.card) := by simp [Finset.card_product]
    _ = A.card ^ 3 := by ring
