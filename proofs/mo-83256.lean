import OMAStatements.S_mo_83256
import Mathlib

section

open CategoryTheory OMA.S_mo_83256

theorem bunExt {G H : Type _} [Groupoid G] [Groupoid H] {F : G ⥤ H} {x y} {u v : F.obj x ⟶ y}
    (h : u = v) : (⟨x, y, u⟩ : (bun F).P) = ⟨x, y, v⟩ := by rw [h]

theorem OMA.solution : type_of% @OMA.S_mo_83256.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G H _ _ F₁ F₂
    constructor
    · rintro ⟨α⟩
      refine ⟨{ toFun := fun ⟨x, y, u⟩ => ⟨x, y, α.inv.app x ≫ u⟩
                invFun := fun ⟨x, y, v⟩ => ⟨x, y, α.hom.app x ≫ v⟩
                left_inv := fun ⟨x, y, u⟩ => bunExt (by simp)
                right_inv := fun ⟨x, y, v⟩ => bunExt (by simp) },
        fun _ => rfl, fun _ => rfl, ?_, ?_⟩
      · rintro x y g ⟨x', w, u⟩ rfl
        exact bunExt (α.inv.naturality_assoc _ _).symm
      · rintro w z ⟨x, w', u⟩ h rfl
        exact bunExt (Category.assoc _ _ _).symm
    · rintro ⟨e, hL, hR, hactL, hactR⟩
      have hα_data : ∀ x : G, ∃ u : F₂.obj x ⟶ F₁.obj x,
          e ⟨x, F₁.obj x, 𝟙 (F₁.obj x)⟩ = ⟨x, F₁.obj x, u⟩ := fun x => by
        have h1 : (e ⟨x, F₁.obj x, 𝟙 (F₁.obj x)⟩).1 = x := hL ⟨x, F₁.obj x, 𝟙 _⟩
        have h2 : (e ⟨x, F₁.obj x, 𝟙 (F₁.obj x)⟩).2.1 = F₁.obj x := hR ⟨x, F₁.obj x, 𝟙 _⟩
        rcases he : e ⟨x, F₁.obj x, 𝟙 (F₁.obj x)⟩ with ⟨x', y', u⟩
        rw [he] at h1 h2; dsimp only at h1 h2; subst h1; subst h2
        exact ⟨u, rfl⟩
      choose αinv hαinv using hα_data
      have he_eq : ∀ (x : G) (y : H) (u : F₁.obj x ⟶ y),
          e ⟨x, y, u⟩ = ⟨x, y, αinv x ≫ u⟩ := fun x y u => by
        have h := hactR ⟨x, F₁.obj x, 𝟙 (F₁.obj x)⟩ u rfl
        have h' : e ⟨x, y, u⟩ = (bun F₂).actR (e ⟨x, F₁.obj x, 𝟙 (F₁.obj x)⟩) u (hR _) := by
          simpa [bun] using h
        rw [h']
        have ha : ∀ (p : (bun F₂).P), p = ⟨x, F₁.obj x, αinv x⟩ →
            ∀ (hr : (bun F₂).aR p = F₁.obj x),
              (bun F₂).actR p u hr = ⟨x, y, αinv x ≫ u⟩ := by
          rintro p rfl hr; rfl
        exact ha _ (hαinv x) _
      have hnat : ∀ {x y : G} (g : x ⟶ y),
          F₂.map g ≫ αinv y = αinv x ≫ F₁.map g := fun {x y} g => by
        have h := hactL (Groupoid.inv g) ⟨y, F₁.obj y, 𝟙 (F₁.obj y)⟩ rfl
        have hinv : Groupoid.inv (Groupoid.inv g) = g := by simp
        have h' : e ⟨x, F₁.obj y, F₁.map g⟩ =
            (bun F₂).actL (Groupoid.inv g) (e ⟨y, F₁.obj y, 𝟙 (F₁.obj y)⟩) (hL _) := by
          simpa [bun, hinv] using h
        rw [he_eq x (F₁.obj y) (F₁.map g)] at h'
        have ha : ∀ (p : (bun F₂).P), p = ⟨y, F₁.obj y, αinv y⟩ →
            ∀ (hl : (bun F₂).aL p = y),
              (bun F₂).actL (Groupoid.inv g) p hl = ⟨x, F₁.obj y, F₂.map g ≫ αinv y⟩ := by
          rintro p rfl hl; change (⟨x, F₁.obj y, F₂.map (Groupoid.inv (Groupoid.inv g)) ≫ αinv y⟩ : (bun F₂).P) = _; rw [hinv]
        have h_eq : (⟨x, F₁.obj y, αinv x ≫ F₁.map g⟩ : (bun F₂).P) =
            ⟨x, F₁.obj y, F₂.map g ≫ αinv y⟩ := h'.trans (ha _ (hαinv y) _)
        injection h_eq with _ h2; injection h2 with _ h3
        exact h3.symm
      exact ⟨(NatIso.ofComponents (fun x => asIso (αinv x)) hnat).symm⟩
  · intro G H _ _ B
    choose sec hsec using B.surjL
    let Fobj : G → H := fun x => B.aR (sec x)
    let Fmap : ∀ {x y : G}, (x ⟶ y) → (Fobj x ⟶ Fobj y) := fun {x y} g =>
      Classical.choose (B.transR (sec x) (B.actL (Groupoid.inv g) (sec y) (hsec y))
        ((hsec x).trans (B.aL_actL (Groupoid.inv g) (sec y) (hsec y)).symm)).exists ≫
      eqToHom (B.aR_actL (Groupoid.inv g) (sec y) (hsec y))
    have hFmap : ∀ {x y : G} (g : x ⟶ y),
        B.actR (sec x) (Fmap g) rfl = B.actL (Groupoid.inv g) (sec y) (hsec y) := fun {x y} g => by
      dsimp only [Fmap]
      rw [← B.actR_comp]
      have hch := Classical.choose_spec (B.transR (sec x) (B.actL (Groupoid.inv g) (sec y) (hsec y))
        ((hsec x).trans (B.aL_actL (Groupoid.inv g) (sec y) (hsec y)).symm)).exists
      have ha : ∀ (p : B.P), p = B.actL (Groupoid.inv g) (sec y) (hsec y) →
          ∀ (hr : B.aR p = B.aR (B.actL (Groupoid.inv g) (sec y) (hsec y))),
            B.actR p (eqToHom (B.aR_actL (Groupoid.inv g) (sec y) (hsec y))) hr =
              B.actL (Groupoid.inv g) (sec y) (hsec y) := by
        rintro p rfl hr; exact actR_eqToHom B _ hr (B.aR_actL _ _ _)
      exact ha _ hch _
    have hFmap_uniq : ∀ {x y : G} (g : x ⟶ y) (h : Fobj x ⟶ Fobj y),
        B.actR (sec x) h rfl = B.actL (Groupoid.inv g) (sec y) (hsec y) → h = Fmap g := fun {x y} g h hh => by
      have heq : h ≫ eqToHom (B.aR_actL (Groupoid.inv g) (sec y) (hsec y)).symm =
          Classical.choose (B.transR (sec x) (B.actL (Groupoid.inv g) (sec y) (hsec y))
            ((hsec x).trans (B.aL_actL (Groupoid.inv g) (sec y) (hsec y)).symm)).exists := by
        apply (B.transR (sec x) (B.actL (Groupoid.inv g) (sec y) (hsec y))
          ((hsec x).trans (B.aL_actL (Groupoid.inv g) (sec y) (hsec y)).symm)).unique
        · rw [← B.actR_comp]
          have ha : ∀ (p : B.P), p = B.actL (Groupoid.inv g) (sec y) (hsec y) →
              ∀ (hr : B.aR p = B.aR (sec y)),
                B.actR p (eqToHom (B.aR_actL (Groupoid.inv g) (sec y) (hsec y)).symm) hr =
                  B.actL (Groupoid.inv g) (sec y) (hsec y) := by
            rintro p rfl hr; exact actR_eqToHom B _ hr _
          exact ha _ hh _
        · exact Classical.choose_spec (B.transR (sec x) (B.actL (Groupoid.inv g) (sec y) (hsec y))
            ((hsec x).trans (B.aL_actL (Groupoid.inv g) (sec y) (hsec y)).symm)).exists
      dsimp only [Fmap]
      rw [← heq, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    let F : G ⥤ H :=
      { obj := Fobj
        map := Fmap
        map_id := fun x => by
          symm; apply hFmap_uniq
          have h1 : B.actL (Groupoid.inv (𝟙 x)) (sec x) (hsec x) = sec x := by
            rw [show Groupoid.inv (𝟙 x) = 𝟙 x by simp]
            have ha : ∀ (w : G) (hw : B.aL (sec x) = w),
                B.actL (𝟙 w) (sec x) hw = sec x := by
              intro w hw; subst hw; exact B.actL_id (sec x)
            exact ha x (hsec x)
          rw [h1]
          exact B.actR_id (sec x)
        map_comp := fun {x y z} g₁ g₂ => by
          symm; apply hFmap_uniq
          rw [← B.actR_comp]
          have h1 : B.actR (B.actR (sec x) (Fmap g₁) rfl) (Fmap g₂) (B.aR_actR _ _ _) =
              B.actR (B.actL (Groupoid.inv g₁) (sec y) (hsec y)) (Fmap g₂)
                ((B.aR_actL _ _ _).trans rfl) := by
            have ha : ∀ (p : B.P), p = B.actL (Groupoid.inv g₁) (sec y) (hsec y) →
                ∀ (hr : B.aR p = Fobj y),
                  B.actR p (Fmap g₂) hr =
                    B.actR (B.actL (Groupoid.inv g₁) (sec y) (hsec y)) (Fmap g₂)
                      ((B.aR_actL _ _ _).trans rfl) := by rintro p rfl hr; rfl
            exact ha _ (hFmap g₁) _
          rw [h1, B.comm (Groupoid.inv g₁) (sec y) (Fmap g₂) (hsec y) rfl]
          have h2 : B.actL (Groupoid.inv g₁) (B.actR (sec y) (Fmap g₂) rfl)
              ((B.aL_actR _ _ _).trans (hsec y)) =
              B.actL (Groupoid.inv g₁) (B.actL (Groupoid.inv g₂) (sec z) (hsec z))
                (B.aL_actL _ _ _) := by
            have ha : ∀ (p : B.P), p = B.actL (Groupoid.inv g₂) (sec z) (hsec z) →
                ∀ (hl : B.aL p = y),
                  B.actL (Groupoid.inv g₁) p hl =
                    B.actL (Groupoid.inv g₁) (B.actL (Groupoid.inv g₂) (sec z) (hsec z))
                      (B.aL_actL _ _ _) := by rintro p rfl hl; rfl
            exact ha _ (hFmap g₂) _
          rw [h2, B.actL_comp]
          congr 1; simp }
    let toFun : (bun F).P → B.P := fun ⟨x, _, u⟩ => B.actR (sec x) u rfl
    let invFun : B.P → (bun F).P := fun p =>
      let x := B.aL p
      let h := Classical.choose (B.transR (sec x) p (hsec x)).exists
      ⟨x, B.aR p, h⟩
    have hinv_spec : ∀ p : B.P, toFun (invFun p) = p := fun p =>
      Classical.choose_spec (B.transR (sec (B.aL p)) p (hsec (B.aL p))).exists
    have hleft_inv : ∀ a : (bun F).P, invFun (toFun a) = a := by
      rintro ⟨x, y, u⟩
      dsimp only [toFun, invFun]
      have hx : B.aL (B.actR (sec x) u rfl) = x := (B.aL_actR _ _ _).trans (hsec x)
      have hy : B.aR (B.actR (sec x) u rfl) = y := B.aR_actR _ _ _
      have hgen : ∀ (x' : G) (hx' : x' = x)
          (p : B.P) (hp : p = B.actR (sec x) u rfl)
          (hL' : B.aL (sec x') = B.aL p),
          (⟨x', B.aR p, Classical.choose (B.transR (sec x') p hL').exists⟩ : (bun F).P) = ⟨x, y, u⟩ := by
        rintro x' rfl p rfl hL'
        have hy' : B.aR (B.actR (sec x') u rfl) = y := B.aR_actR _ _ _
        have hch := Classical.choose_spec (B.transR (sec x') (B.actR (sec x') u rfl) hL').exists
        have hu' : Classical.choose (B.transR (sec x') (B.actR (sec x') u rfl) hL').exists =
            u ≫ eqToHom hy'.symm :=
          (B.transR (sec x') (B.actR (sec x') u rfl) hL').unique hch (by
            rw [← B.actR_comp]; exact actR_eqToHom B _ (B.aR_actR _ _ _) hy'.symm)
        rw [hu']
        have haux : ∀ (y' : H) (he : y' = y),
            (⟨x', y', u ≫ eqToHom he.symm⟩ : (bun F).P) = ⟨x', y, u⟩ := by
          rintro y' rfl; simp
        exact haux _ hy'
      exact hgen _ hx _ rfl (hsec _)
    let e : (bun F).P ≃ B.P :=
      { toFun := toFun
        invFun := invFun
        left_inv := hleft_inv
        right_inv := hinv_spec }
    refine ⟨F, e, fun ⟨x, y, u⟩ => (B.aL_actR _ _ _).trans (hsec x),
      fun ⟨x, y, u⟩ => B.aR_actR _ _ _, ?_, ?_⟩
    · rintro x y g ⟨x', w, u⟩ hp
      dsimp only [bun] at hp; subst hp
      change B.actR (sec y) (Fmap (Groupoid.inv g) ≫ u) rfl =
        B.actL g (B.actR (sec x') u rfl) ((B.aL_actR _ _ _).trans (hsec x'))
      rw [← B.actR_comp]
      have h1 : B.actR (B.actR (sec y) (Fmap (Groupoid.inv g)) rfl) u (B.aR_actR _ _ _) =
          B.actR (B.actL g (sec x') (hsec x')) u (by rw [B.aR_actL]) := by
        have hinv : Groupoid.inv (Groupoid.inv g) = g := by simp
        have hfm := hFmap (Groupoid.inv g)
        rw [hinv] at hfm
        have ha : ∀ (p : B.P), p = B.actL g (sec x') (hsec x') → ∀ (hr : B.aR p = Fobj x'),
            B.actR p u hr = B.actR (B.actL g (sec x') (hsec x')) u (B.aR_actL _ _ _) := by
          rintro p rfl hr; rfl
        exact ha _ hfm _
      rw [h1, B.comm g (sec x') u (hsec x') rfl]
    · rintro w z ⟨x, w', u⟩ h hp
      dsimp only [bun] at hp; subst hp
      change B.actR (sec x) (u ≫ h) rfl = B.actR (B.actR (sec x) u rfl) h (B.aR_actR _ _ _)
      exact (B.actR_comp (sec x) u h rfl).symm
  · intro G H K _ _ _ F E
    let Q := compBibundle (bun F) (bun E)
    let toFun : (bun (F ⋙ E)).P → Q.P := fun ⟨x, z, w⟩ =>
      Quotient.mk (compSetoid (bun F) (bun E)) ⟨(⟨x, F.obj x, 𝟙 (F.obj x)⟩, ⟨F.obj x, z, w⟩), rfl⟩
    let invFun : Q.P → (bun (F ⋙ E)).P := Quotient.lift
      (fun a => ⟨a.1.1.1, a.1.2.2.1, E.map (a.1.1.2.2 ≫ eqToHom a.2) ≫ a.1.2.2.2⟩) (by
      rintro ⟨⟨⟨x₁, y₁, u₁⟩, ⟨y₁', z₁, v₁⟩⟩, h1⟩ ⟨⟨⟨x₂, y₂, u₂⟩, ⟨y₂', z₂, v₂⟩⟩, h2⟩ ⟨h, hp, hq⟩
      dsimp only [bun] at h1 h2 hp hq ⊢
      subst h1; subst h2
      have hx : x₁ = x₂ := congrArg (fun p : (bun F).P => p.1) hp
      have hz : z₁ = z₂ := congrArg (fun p : (bun E).P => p.2.1) hq
      subst hx; subst hz
      change y₁ ⟶ y₂ at h
      have hv : E.map (Groupoid.inv h) ≫ v₁ = v₂ := by
        simpa [bun, Sigma.mk.inj_iff] using hq
      have hu : u₁ ≫ h = u₂ := by
        simpa [bun, Sigma.mk.inj_iff] using hp
      subst hu hv
      congr 1; congr 1
      change E.map (u₁ ≫ eqToHom rfl) ≫ v₁ = E.map ((u₁ ≫ h) ≫ eqToHom rfl) ≫ E.map (Groupoid.inv h) ≫ v₁
      simp)
    let e : (bun (F ⋙ E)).P ≃ Q.P :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun ⟨x, z, w⟩ => bunExt (show E.map (𝟙 (F.obj x) ≫ eqToHom rfl) ≫ w = w by simp)
        right_inv := fun q => by
          induction q using Quotient.inductionOn with | h a =>
          rcases a with ⟨⟨⟨x, y, u⟩, ⟨y', z, v⟩⟩, hy⟩
          dsimp only [bun] at hy; subst hy
          dsimp only [toFun, invFun]
          apply Quotient.sound
          exact ⟨u, bunExt (Category.id_comp u),
            bunExt (show E.map (Groupoid.inv u) ≫ E.map (u ≫ eqToHom rfl) ≫ v = v by simp)⟩ }
    refine ⟨e, fun ⟨x, z, w⟩ => rfl, fun ⟨x, z, w⟩ => rfl, ?_, ?_⟩
    · rintro x y g ⟨x', z, w⟩ hp
      dsimp only [bun] at hp; subst hp
      let p1 : (bun F).P := ⟨x', F.obj x', 𝟙 (F.obj x')⟩
      let p2 : (bun E).P := ⟨F.obj x', z, w⟩
      let q1 : (bun F).P := ⟨y, F.obj y, 𝟙 (F.obj y)⟩
      let q2 : (bun E).P := ⟨F.obj y, z, E.map (F.map (Groupoid.inv g)) ≫ w⟩
      change Quotient.mk (compSetoid (bun F) (bun E)) ⟨(q1, q2), rfl⟩ =
        Q.actL g (Quotient.mk (compSetoid (bun F) (bun E)) ⟨(p1, p2), rfl⟩) rfl
      dsimp only [Q, compBibundle]
      have hp1 : (bun F).aL p1 = x' := rfl
      simp only [Quotient.lift_mk]
      rw [dif_pos hp1]
      apply Quotient.sound
      exact ⟨F.map (Groupoid.inv g), bunExt ((Category.id_comp _).trans (Category.comp_id _).symm),
        bunExt (show E.map (Groupoid.inv (F.map (Groupoid.inv g))) ≫ E.map (F.map (Groupoid.inv g)) ≫ w = w by simp)⟩
    · rintro w z ⟨x, w', u⟩ h hp
      dsimp only [bun] at hp; subst hp
      let p1 : (bun F).P := ⟨x, F.obj x, 𝟙 (F.obj x)⟩
      let p2 : (bun E).P := ⟨F.obj x, w', u⟩
      let q2 : (bun E).P := ⟨F.obj x, z, u ≫ h⟩
      change Quotient.mk (compSetoid (bun F) (bun E)) ⟨(p1, q2), rfl⟩ =
        Q.actR (Quotient.mk (compSetoid (bun F) (bun E)) ⟨(p1, p2), rfl⟩) h rfl
      dsimp only [Q, compBibundle]
      have hp2 : (bun E).aR p2 = w' := rfl
      simp only [Quotient.lift_mk]
      rw [dif_pos hp2]
      exact Quotient.sound ⟨𝟙 _, (bun F).actR_id p1, (bun E).actL_id q2⟩

end
