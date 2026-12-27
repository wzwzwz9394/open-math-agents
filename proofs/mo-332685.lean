import OMAStatements.S_mo_332685

open Polynomial OMA.S_mo_332685 in
theorem OMA.solution : type_of% @OMA.S_mo_332685.main := by
  let e : Biv ℚ := X + C (X - 1)
  let p : Biv ℚ := C X * X
  let g (i : Fin 2) : ℚ := i.val
  have hg : Function.Injective g := by intro i j; simp [g, Fin.ext_iff]
  have he : e.natDegree = 1 := natDegree_X_add_C _
  have hp : p.natDegree = 1 := by simp [p]
  have se : degreeX e = 1 := by simpa [degreeX,swap,e] using natDegree_X_sub_C (1 : Polynomial ℚ)
  have sp : degreeX p = 1 := by simp [degreeX, swap, p]
  refine ⟨ℚ, inferInstance, 2, 2, g, g, e, p, by decide, by decide, hg, hg,
    fun h => by simp [h] at he, fun h => by simp [h] at hp, ?_, ?_, ?_,
    ?_, ?_, fun d => ?_⟩
  all_goals first | omega | try simp [Fin.forall_fin_two,atX,atY,g,e,p]
  have := map_dvd ((evalRingHom (-1 : ℚ)).comp (mapRingHom (evalRingHom 2))) d
  norm_num [e, p] at this
