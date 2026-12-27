import OMAStatements.S_mo_461307

open OMA.S_mo_461307 Set

lemma sp (x : ℝ) : EuclideanSpace.single (0 : Fin 2) x = point x 0 := by
  ext i; fin_cases i <;> simp [point, EuclideanSpace.single_apply]

lemma iv {f : ℝ → Plane} (hf : Isometry f) (s : Set ℝ) :
    eVariationOn f s = eVariationOn id s := by
  simp only [eVariationOn, hf.edist_eq, id_eq]

lemma idVar (a b : ℝ) :
    eVariationOn (id : ℝ → ℝ) (Icc a b) = ENNReal.ofReal (b - a) := by
  simpa using (monotone_id.monotoneOn univ).eVariationOn_eq (mem_univ a) (mem_univ b)

theorem OMA.solution : type_of% @OMA.S_mo_461307.main := by
  let b : ℝ := Real.exp 1
  have hb : 0 < b := Real.exp_pos _
  let f : ℝ → Plane := fun t => EuclideanSpace.single 0 (1 + min t (b - t))
  have hs : Isometry (EuclideanSpace.single (0 : Fin 2) : ℝ → Plane) :=
    fun x y => EuclideanSpace.edist_single_same _ _ _
  have hpt : point 1 0 ∈ constructible := mem_iUnion.2 ⟨0, by simp [stage]⟩
  refine ⟨b, hb, f, (hs.continuous.comp (continuous_const.add (continuous_id.min
      (continuous_const.sub continuous_id)))).continuousOn,
    by simpa [f, min_eq_left hb.le, sp] using hpt, by simpa [f, min_eq_right hb.le, sp] using hpt,
    ?_, fun p q _ x hx => mem_iUnion.2 ⟨0, Or.inr hx.2⟩⟩
  let g : ℝ → Plane := fun t => EuclideanSpace.single 0 (1 + t)
  let k : ℝ → Plane := fun t => EuclideanSpace.single 0 (1 + (b - t))
  have hg : Isometry g := hs.comp (IsometryEquiv.addLeft (1:ℝ)).isometry
  have hk : Isometry k :=
    hs.comp ((IsometryEquiv.addLeft (1:ℝ)).isometry.comp (IsometryEquiv.subLeft b).isometry)
  have hfg : EqOn f g (Icc 0 (b/2)) := fun t ht => by
    simp only [f, g, min_eq_left (by linarith [ht.2] : t ≤ b - t)]
  have hfk : EqOn f k (Icc (b/2) b) := fun t ht => by
    simp only [f, k, min_eq_right (by linarith [ht.1] : b - t ≤ t)]
  have hadd := eVariationOn.Icc_add_Icc f (s := univ)
    (show (0 : ℝ) ≤ b/2 by linarith) (show b/2 ≤ b by linarith) (mem_univ (b/2))
  simp only [univ_inter] at hadd
  rw [← hadd, eVariationOn.congr hfg, eVariationOn.congr hfk,
    iv hg, iv hk, idVar, idVar, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  congr 1
  ring
