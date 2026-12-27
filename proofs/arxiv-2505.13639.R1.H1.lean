import OMAReductions.R_arxiv_2505_13639_R1


private def matZ2 (p : ℤ × ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j =>
    if i = j then 1
    else if i = 0 ∧ j = 1 then p.1
    else if i = 0 ∧ j = 2 then p.2
    else 0

private def slZ2 (x : Multiplicative (ℤ × ℤ)) : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨matZ2 (Multiplicative.toAdd x), by
    simp [matZ2, Matrix.det_fin_three]⟩

private def matZ1 (c : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j =>
    if i = j then 1
    else if i = 1 ∧ j = 2 then c
    else 0

private def slZ1 (x : Multiplicative ℤ) : Matrix.SpecialLinearGroup (Fin 3) ℤ :=
  ⟨matZ1 (Multiplicative.toAdd x), by
    simp [matZ1, Matrix.det_fin_three]⟩

theorem OMA.solution : OMA.R_arxiv_2505_13639_R1.H1 := by
  refine ⟨?_, ?_⟩
  · refine ⟨{
      toFun := slZ2
      map_one' := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      map_mul' := fun x y => by
        apply Subtype.ext
        change matZ2 (Multiplicative.toAdd (x * y)) =
          matZ2 (Multiplicative.toAdd x) * matZ2 (Multiplicative.toAdd y)
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [matZ2, Matrix.mul_apply, Fin.sum_univ_three, add_comm]
    }, fun x y hxy => ?_⟩
    change slZ2 x = slZ2 y at hxy
    have h01 : (Multiplicative.toAdd x).1 = (Multiplicative.toAdd y).1 := by
      simpa [slZ2, matZ2] using congrFun (congrFun (congrArg Subtype.val hxy) 0) 1
    have h02 : (Multiplicative.toAdd x).2 = (Multiplicative.toAdd y).2 := by
      simpa [slZ2, matZ2] using congrFun (congrFun (congrArg Subtype.val hxy) 0) 2
    exact Multiplicative.toAdd.injective (Prod.ext h01 h02)
  · refine ⟨{
      toFun := slZ1
      map_one' := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      map_mul' := fun x y => by
        apply Subtype.ext
        change matZ1 (Multiplicative.toAdd (x * y)) =
          matZ1 (Multiplicative.toAdd x) * matZ1 (Multiplicative.toAdd y)
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [matZ1, Matrix.mul_apply, Fin.sum_univ_three, add_comm]
    }, fun x y hxy => ?_⟩
    change slZ1 x = slZ1 y at hxy
    have h12 : Multiplicative.toAdd x = Multiplicative.toAdd y := by
      simpa [slZ1, matZ1] using congrFun (congrFun (congrArg Subtype.val hxy) 1) 2
    exact Multiplicative.toAdd.injective h12
