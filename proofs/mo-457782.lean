import OMAStatements.S_mo_457782
open OMA.S_mo_457782
theorem OMA.solution : type_of% @OMA.S_mo_457782.main := by
  intro k L _ _ _ _
  classical
  let m (l : L) : Characters k L := ⟨AddMonoidAlgebra.single l 1, by
    constructor
    · simp
    · intro i j
      by_cases hi : i = l <;> by_cases hj : j = l <;> by_cases hij : i = j <;> simp_all⟩
  refine ⟨Equiv.ofBijective m ⟨?_, ?_⟩, fun _ => rfl, ?_⟩
  · intro i j h
    by_contra hn
    have hh := congrArg (fun x : Characters k L => x.1.coeff i) h
    simp [m, hn] at hh
  · rintro ⟨f, hc, hd⟩
    have hn : ∃ i, f.coeff i ≠ 0 := by
      by_contra! h
      have hz : f.coeff = 0 := Finsupp.ext h
      simp [hz] at hc
    obtain ⟨i, hi⟩ := hn
    refine ⟨i, Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_))⟩
    change (AddMonoidAlgebra.single i 1).coeff j = f.coeff j
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hij : i = j
    · subst hij
      have hh : f.coeff i * f.coeff i = f.coeff i * 1 := by simpa using hd i i
      simp [mul_left_cancel₀ hi hh]
    · have hh := hd i j
      simp [hij, hi] at hh
      simp [hij, hh]
  · intro i j
    change (m (i+j)).1 = (m i).1 * (m j).1
    simp [m]
