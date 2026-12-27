import OMAStatements.S_mo_470480

/-!
Source: https://mathoverflow.net/questions/470480
Credit: @Student, @Kay0k1

Conduche fibrations, Grothendieck (Cartesian) fibrations, discrete Conduche
fibrations, and their stability under composition and base change.

Proved:
1. Every identity functor is a discrete Conduche fibration.
2. Every discrete Conduche fibration is a Conduche fibration.
3. Closure of discrete Conduche fibrations under functor composition.
4. Closure of discrete Conduche fibrations under strict pullback along any
   functor F : C -> B.
5. Every Cartesian (Grothendieck) fibration is a Conduche fibration (length-1
   zigzag in the middle fiber).

Scope caveat: Formalizes the categorical Conduche, discrete Conduche, and
Cartesian fibration foundations. Does not construct full pseudo-double
limits or colimits from Grandis-Pare (2007).
-/

/-- A type in which every element equals a fixed one is nonempty and subsingleton. -/
private theorem exists_eq_all {α} :
    (∃ a : α, ∀ b, b = a) → Nonempty α ∧ ∀ b c : α, b = c :=
  fun ⟨a, h⟩ => ⟨⟨a⟩, fun b c => (h b).trans (h c).symm⟩

open CategoryTheory OMA.S_mo_470480 in
theorem OMA.solution : type_of% @OMA.S_mo_470480.main := by
  and_intros
  · intro B _ x z e b f g he
    refine exists_eq_all
      ⟨⟨b, rfl, f ≫ 𝟙 _, 𝟙 _ ≫ g, by simpa using he.symm, rfl, rfl⟩, ?_⟩
    rintro ⟨_, rfl, l, r, -, (rfl : l = _), (rfl : r = _)⟩
    rfl
  · intro E _ B _ p hd x z e b f g he
    obtain ⟨h, k⟩ := hd e f g he
    exact ⟨h, fun a c => k a c ▸ .refl a⟩
  · intro E _ D _ B _ p q hp hq x z e b f g he
    obtain ⟨⟨Q⟩, hQ⟩ := hq _ f g he
    obtain ⟨⟨P⟩, hP⟩ := hp e _ _ Q.comp_eq.symm
    refine exists_eq_all ⟨⟨P.mid, ?_, P.left, P.right, P.comp_eq, ?_, ?_⟩, ?_⟩
    iterate 3 simp [P.obj_eq, Q.obj_eq, P.map_left, Q.map_left, P.map_right, Q.map_right,
      eqToHom_map]
    rintro ⟨m, h, l, r, k, hl, hr⟩
    obtain rfl := hQ ⟨_, h, _, _, by simp [← k], hl, hr⟩ Q
    obtain rfl := hP ⟨m, rfl, l, r, k, by simp, by simp⟩ P
    rfl
  · rintro E _ B _ C _ p F hp x z e b (f : x.c ⟶ b) (g : b ⟶ z.c) (he : e.hc = f ≫ g)
    obtain ⟨⟨P⟩, hP⟩ := hp e.he (eqToHom x.eq ≫ F.map f) (F.map g ≫ eqToHom z.eq.symm)
      (by simpa [he] using (comp_eqToHom_iff ..).1 e.comm)
    refine exists_eq_all ⟨⟨⟨P.mid, b, P.obj_eq⟩, rfl,
      ⟨P.left, f ≫ 𝟙 _, by simp [P.map_left]⟩,
      ⟨P.right, 𝟙 _ ≫ g, by simp [P.map_right]⟩,
      (PullbackHom.mk.injEq ..).mpr ⟨P.comp_eq, by simp [he]⟩, rfl, rfl⟩, ?_⟩
    rintro ⟨⟨m, c, h⟩, (rfl : c = b), ⟨l, lc, hl⟩, ⟨r, rc, hr⟩, k,
      (rfl : lc = f ≫ 𝟙 _), (rfl : rc = 𝟙 _ ≫ g)⟩
    obtain rfl := hP ⟨m, h, l, r, k ▸ rfl, by simpa using (comp_eqToHom_iff ..).1 hl,
      by simpa using (comp_eqToHom_iff ..).1 hr⟩ P
    rfl
  · intro E _ B _ p hc x z e b f g he
    obtain ⟨y, hy, u, hu, hc⟩ := hc g
    obtain ⟨w, ⟨h1, h2⟩, hw⟩ := hc e (f ≫ eqToHom hy.symm) (by simp [he, hu])
    have H (L) : FiberStep L ⟨y, hy, w, u, h1, h2, hu⟩ := by
      obtain ⟨v, ⟨h3, h4⟩, -⟩ :=
        hc L.right (eqToHom (L.obj_eq.trans hy.symm)) (by simp [L.map_right, hu])
      exact ⟨v, h4, hw _ (by simp [h3, L.comp_eq, L.map_left, h4]), h3⟩
    exact ⟨⟨⟨y, hy, w, u, h1, h2, hu⟩⟩,
      fun a c => .trans _ _ _ (.rel _ _ (H a)) (.symm _ _ (.rel _ _ (H c)))⟩
