import OMAReductions.R_oeis_a085495_R1_H1_R2_H1_R1

open Matrix

-- As in @nixhound's reduction oeis-a085495.R2, use a rational
-- reflection. Here we construct it by averaging the conjugates of
-- a matrix unit, then disprove maximality by adjoining the reflection.
private lemma reflection (H : Subgroup (SpecialLinearGroup (Fin 2) ℚ)) [Finite H] :
    ∃ r : GL (Fin 2) ℚ, r * r = 1 ∧ GeneralLinearGroup.det r = -1 ∧
      ∀ x ∈ H.map SpecialLinearGroup.toGL, r * x = x⁻¹ * r := by
  classical
  let _ := Fintype.ofFinite H
  let M (x : H) : Matrix (Fin 2) (Fin 2) ℚ := x.val.val
  have prod (x y : H) : M (x * y) = M x * M y := rfl
  have inv (x : H) : M x⁻¹ = (M x).adjugate := rfl
  have unit : M 1 = 1 := rfl
  let E : Matrix (Fin 2) (Fin 2) ℚ := !![0,0;1,0]
  let Z := ∑ x : H, M x * E * M x⁻¹
  have comm (h : H) : M h * Z = Z * M h := by
    dsimp only [Z]
    rw [Finset.mul_sum, Finset.sum_mul]
    have cancel : M h⁻¹ * M h = 1 := by rw [← prod, inv_mul_cancel, unit]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
    intro x
    change M h * (M x * E * M x⁻¹) = M (h*x) * E * M (h*x)⁻¹ * M h
    rw [_root_.mul_inv_rev, prod, prod]
    simp only [mul_assoc, cancel, mul_one]
  have pos : 0 < Z 1 0 := by
    have entry (x : H) : (M x * E * M x⁻¹) 1 0 = M x 1 1 * M x 1 1 := by
      simp [E, inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Z, Matrix.sum_apply, entry]
    apply Finset.sum_pos'
    · exact fun _ _ => mul_self_nonneg _
    · refine ⟨1, Finset.mem_univ _, ?_⟩
      norm_num [unit, Matrix.one_apply]
  let z := (Z 1 1 - Z 0 0) / Z 1 0
  let R : Matrix (Fin 2) (Fin 2) ℚ := !![1,z;0,-1]
  have sq : R * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_two]
  let r : GL (Fin 2) ℚ := ⟨R,R,sq,sq⟩
  refine ⟨r, Units.ext sq, ?_, ?_⟩
  · apply Units.ext
    change R.det = -1
    norm_num [R, Matrix.det_fin_two]
  rintro _ ⟨x, hx, rfl⟩
  let g : H := ⟨x,hx⟩
  have eq := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => A 1 0) (comm g)
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at eq
  have diag : M g 1 1 = M g 0 0 + z * M g 1 0 := by
    dsimp only [z]
    field_simp [pos.ne']
    linarith
  rw [← map_inv]
  apply Units.ext
  change R * M g = M g⁻¹ * R
  rw [inv, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, diag] <;> ring

private lemma adjoinReflection {G : Type*} [Group G] (S : Subgroup G) [Finite S]
    (r : G) (sq : r * r = 1) (act : ∀ x ∈ S, r * x = x⁻¹ * r) :
    ∃ K : Subgroup G, Finite K ∧ S ≤ K ∧ r ∈ K := by
  have hinv : r⁻¹ = r := inv_eq_of_mul_eq_one_right sq
  have conj (x : G) (hx : x ∈ S) : r * (x * r) = x⁻¹ := by
    rw [← mul_assoc, act x hx, mul_assoc, sq, mul_one]
  let K : Subgroup G := {
    carrier := (S : Set G) ∪ ((fun x => x * r) '' (S : Set G))
    one_mem' := Or.inl S.one_mem
    mul_mem' := by
      rintro x y (hx | ⟨u,hu,rfl⟩) (hy | ⟨v,hv,rfl⟩)
      · exact Or.inl (S.mul_mem hx hy)
      · exact Or.inr ⟨x * v, S.mul_mem hx hv, mul_assoc _ _ _⟩
      · right
        refine ⟨u * y⁻¹, S.mul_mem hu (S.inv_mem hy), ?_⟩
        change (u * y⁻¹) * r = u * r * y
        rw [mul_assoc, mul_assoc u r, act y hy]
      · left
        rw [mul_assoc u r, conj v hv]
        exact S.mul_mem hu (S.inv_mem hv)
    inv_mem' := by
      rintro x (hx | ⟨u,hu,rfl⟩)
      · exact Or.inl (S.inv_mem hx)
      · right
        refine ⟨u, hu, ?_⟩
        change u * r = (u * r)⁻¹
        rw [_root_.mul_inv_rev, hinv, act _ (S.inv_mem hu), inv_inv] }
  have fin := Set.toFinite (S : Set G)
  refine ⟨K, fin.union (fin.image (fun x => x * r)), fun _ hx => Or.inl hx, ?_⟩
  exact Or.inr ⟨1, S.one_mem, one_mul r⟩

theorem OMA.solution : OMA.R_oeis_a085495_R1_H1_R2_H1_R1.H1 := by
  intro H hH _ hmax
  let S := H.map SpecialLinearGroup.toGL
  letI : Finite S := Finite.of_equiv H
    (H.equivMapOfInjective SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective).toEquiv
  obtain ⟨r, sq, neg, act⟩ := reflection H
  obtain ⟨K, hK, le, hr⟩ := adjoinReflection S r sq act
  rw [← hmax K hK le] at hr
  obtain ⟨x, _, rfl⟩ := hr
  have hd : GeneralLinearGroup.det (SpecialLinearGroup.toGL x) = 1 := by ext; simp
  rw [hd] at neg
  exact ((by decide : (1 : ℚˣ) ≠ -1) neg).elim
