import OMAStatements.S_mo_296251

-- Problem: mo-296251
-- Upstream: formal-conjectures statements/mo-296251.lean:0 (declaration OMA.S_mo_296251.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/296251 (Wenzhe)
-- Motivation: François Brunault on MO 296251 and Dustin Clausen on MO 102839.
-- Crux: the two consecutive truncations use the amplitude bound for
-- different reasons, first to lift the cycle and then to recover the
-- extension uniquely. Testing on the lower aisle forces the bound back.

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_296251.main := by
  intro C _ _ _ _ _ _ t U _ _
  have into (X : C) (g g' : U ⟶ (t.truncLT 0).obj X)
      (h : g ≫ (t.truncLTι 0).app X = g' ≫ (t.truncLTι 0).app X) : g = g' := by
    have hz : (g - g') ≫ (t.truncLTι 0).app X = 0 := by
      rw [Preadditive.sub_comp, h, sub_self]
    obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _
      (inv_rot_of_distTriang _ (t.triangleLTGE_distinguished 0 X)) (g - g') hz
    have hw0 := t.zero_of_isLE_of_isGE w 0 1 (by decide) inferInstance
      (t.isGE_shift ((t.truncGE 0).obj X) 0 (-1) 1)
    rw [← sub_eq_zero, hw, hw0, zero_comp]
    rfl
  constructor
  · intro vanish X
    have onto (Y : C) (n : ℤ) (hn : n ≤ 0) :
        Function.Surjective (fun f : U ⟶ Y => f ≫ (t.truncGEπ n).app Y) := by
      intro b
      have hz : b ≫ (t.truncGEδLT n).app Y = 0 := by
        have := t.isLE_shift ((t.truncLT n).obj Y) (n - 1) 1 (n - 2)
        exact vanish _ (t.isLE_of_le (((t.truncLT n).obj Y)⟦(1 : ℤ)⟧) (n - 2) (-2) (by omega)) _
      obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _
        (t.triangleLTGE_distinguished n Y) b hz
      exact ⟨f, hf.symm⟩
    refine ⟨⟨?_, ?_⟩, onto X 0 le_rfl, ?_, ⟨?_, onto _ (-1) (by decide)⟩⟩
    · intro a b h
      have : t.IsLE U (1 - 1) := by simpa using (inferInstance : t.IsLE U 0)
      exact t.to_truncLT_obj_ext h
    · intro a
      exact ⟨t.liftTruncLT a 0 1 rfl, t.liftTruncLT_ι a 0 1 rfl⟩
    · intro f
      constructor
      · intro hf
        obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _
          (t.triangleLTGE_distinguished 0 X) f hf
        exact ⟨g, hg.symm, fun g' hg' => into X g' g (hg'.trans hg)⟩
      · rintro ⟨g, rfl, _⟩
        simp
    · intro g g' h
      dsimp only at h
      have hz : (g - g') ≫ (t.truncGEπ (-1)).app ((t.truncLT 0).obj X) = 0 := by
        rw [Preadditive.sub_comp, h, sub_self]
      obtain ⟨w, hw⟩ := Triangle.coyoneda_exact₂ _
        (t.triangleLTGE_distinguished (-1) ((t.truncLT 0).obj X)) (g - g') hz
      have hw0 : w = 0 := vanish _ (by
        change t.IsLE ((t.truncLT (-1)).obj _) ((-1 : ℤ) - 1)
        infer_instance) w
      rw [← sub_eq_zero, hw, hw0, zero_comp]
      rfl
  · intro h Y hy f
    have h0 := t.isZero_truncGE_obj_of_isLE (-2) (-1) rfl ((t.truncLT 0).obj Y)
    have : t.IsLE Y (-1) := t.isLE_of_le Y (-2) (-1)
    have h1 := t.isZero_truncGE_obj_of_isLE (-1) 0 rfl Y
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _
      (t.triangleLTGE_distinguished 0 Y) f (h1.eq_of_tgt _ _)
    have hg0 : g = 0 := (h Y).2.2.2.1 (h0.eq_of_tgt _ _)
    rw [hg, hg0, zero_comp]
    rfl
