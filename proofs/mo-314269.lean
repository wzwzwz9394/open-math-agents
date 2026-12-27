import OMAStatements.S_mo_314269

open OMA.S_mo_314269
open scoped TensorProduct

namespace Example314269

def cgrade (V : Type) [AddCommGroup V] [Module ℚ V] (n : ℤ) : Submodule ℚ V :=
  if n = 0 then ⊤ else ⊥

lemma cgrade_zero (V : Type) [AddCommGroup V] [Module ℚ V] (v : V) :
    v ∈ cgrade V 0 := by simp [cgrade]

lemma cgrade_eq_zero {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℤ}
    (hn : n ≠ 0) {v : V} (hv : v ∈ cgrade V n) : v = 0 := by
  simpa [cgrade, hn] using hv

abbrev cdecomp (V : Type) [AddCommGroup V] [Module ℚ V] :
    DirectSum.Decomposition (cgrade V) := by
  let L : V →ₗ[ℚ] cgrade V 0 :=
    { toFun := fun v => ⟨v, cgrade_zero V v⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f := (DirectSum.lof ℚ ℤ (fun n => ↥(cgrade V n)) 0).comp L
  refine ⟨f, ?_, ?_⟩
  · intro v
    change DirectSum.coeAddMonoidHom (cgrade V) (DirectSum.lof ℚ ℤ (fun n => ↥(cgrade V n)) 0 (L v)) = v
    rw [DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
    rfl
  · intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | of n v =>
      rw [DirectSum.coeAddMonoidHom_of]
      by_cases hn : n = 0
      · subst n
        change DirectSum.lof ℚ ℤ (fun n => ↥(cgrade V n)) 0 (L v.1) = _
        rw [DirectSum.lof_eq_of]
        rfl
      · have hv : v = 0 := Subtype.ext (cgrade_eq_zero hn v.2)
        simp [hv]

abbrev ordinary (A : Type) [Ring A] [Algebra ℚ A] : DGCategory ℚ where
  Obj := Unit
  Hom _ _ := A
  addCommGroup _ _ := inferInstance
  module _ _ := inferInstance
  grade _ _ := cgrade A
  decomp _ _ := cdecomp A
  comp := Algebra.lmul ℚ A
  id _ := 1
  comp_assoc := mul_assoc
  id_comp := one_mul
  comp_id := mul_one
  id_mem_grade _ := cgrade_zero A 1
  comp_mem_grade := by
    intro X Y Z p q g f hg hf
    change g * f ∈ cgrade A (p + q)
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · subst p; subst q; exact cgrade_zero A _
      · rw [cgrade_eq_zero hq hf, mul_zero]; exact Submodule.zero_mem _
    · rw [cgrade_eq_zero hp hg, zero_mul]; exact Submodule.zero_mem _
  d := 0
  d_sq := by intros; rfl
  d_mem_grade := by intros; exact Submodule.zero_mem _
  d_comp := by
    intros
    change (0 : A) = 0 * _ + _ • (_ * 0)
    simp

abbrev Cex := ordinary (ℚ × ℚ)
abbrev Dex := ordinary ℚ

def Fex : DGFunctor Cex Dex where
  obj := id
  map _ _ := LinearMap.fst ℚ ℚ ℚ
  map_id _ := rfl
  map_comp _ _ := rfl
  map_mem_grade := by
    intro X Y p f hf
    change f ∈ cgrade (ℚ × ℚ) p at hf
    change f.1 ∈ cgrade ℚ p
    by_cases hp : p = 0
    · subst p; exact cgrade_zero ℚ _
    · have hf0 := cgrade_eq_zero hp hf
      subst f
      exact Submodule.zero_mem _
  map_d _ := rfl

lemma lifts_Fex : LiftsContractions Fex := by
  intro X r hr
  have h : (0 : ℚ) = 1 := hr.2
  exact (zero_ne_one h).elim

def twoShift (i : Fin 2) : ℤ := if i = 0 then 0 else -1

def twoTwist {A : Type} [Zero A] (a : A) (j i : Fin 2) : A :=
  if j = 1 ∧ i = 0 then a else 0

abbrev twoObj {A : Type} [Ring A] [Algebra ℚ A] (a : A) : PreTrObj (ordinary A) where
  m := 2
  obj _ := ()
  shift := twoShift
  twist := twoTwist a
  twist_strict := by
    intro j i h
    change twoTwist a j i = 0
    by_cases hj : j = 1 ∧ i = 0
    · obtain ⟨rfl, rfl⟩ := hj
      exact (h (by decide)).elim
    · exact if_neg hj
  twist_grade := by
    intro j i
    change twoTwist a j i ∈ cgrade A (1 + twoShift j - twoShift i)
    by_cases hj : j = 1 ∧ i = 0
    · obtain ⟨rfl, rfl⟩ := hj
      have hh : (1 : ℤ) + twoShift 1 - twoShift 0 = 0 := by decide
      rw [hh]
      exact cgrade_zero A _
    · rw [twoTwist, if_neg hj]
      exact Submodule.zero_mem _
  maurer_cartan := by
    intro j i
    change (koszulSign ℚ (twoShift j) • (0 : A)) + ∑ l : Fin 2, twoTwist a j l * twoTwist a l i = 0
    simp [Fin.sum_univ_two, twoTwist]

lemma two_diff {A : Type} [Ring A] [Algebra ℚ A] (X : PreTrObj (ordinary A))
    (r : PreTrHom X X) (hr : r ∈ preTrGrade X X (-1)) (j i : Fin X.m) :
    preTrD r j i = (∑ l : Fin X.m, X.twist j l * r l i) +
      (∑ l : Fin X.m, r j l * X.twist l i) := by
  have hp : parityMap (preTrGrade X X) r = koszulSign ℚ (-1) • r := by
    simp only [parityMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem (preTrGrade X X) hr,
      ← DirectSum.lof_eq_of ℚ, DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.coe_subtype]
  have hs : koszulSign ℚ (-1) = -1 := by norm_num [koszulSign]
  simp only [hs, neg_one_smul] at hp
  change (koszulSign ℚ (X.shift j) • (0 : A)) + preTrComp X.twist r j i -
    preTrComp (parityMap (preTrGrade X X) r) X.twist j i = _
  simp only [hp, map_neg, LinearMap.neg_apply, Pi.neg_apply, smul_zero, zero_add, sub_neg_eq_add] <;> rfl

abbrev CX : PreTrObj Cex := twoObj (1, 0)
abbrev DX := preTrFunctorObj Fex CX

def rx : PreTrHom DX DX := fun (j i : Fin 2) => if j = 0 ∧ i = 1 then 1 else 0

lemma rx_grade : rx ∈ preTrGrade DX DX (-1) := by
  intro j i
  change Fin 2 at j i
  change rx j i ∈ cgrade ℚ (-1 + twoShift j - twoShift i)
  by_cases hj : j = 0 ∧ i = 1
  · obtain ⟨rfl, rfl⟩ := hj
    have hh : (-1 : ℤ) + twoShift 0 - twoShift 1 = 0 := by decide
    rw [hh]
    exact cgrade_zero ℚ _
  · rw [rx, if_neg hj]
    exact Submodule.zero_mem _

lemma rx_contract : IsContraction (PreTr Dex) DX rx := by
  refine ⟨rx_grade, ?_⟩
  change preTrD rx = preTrId DX
  have hd (j i : Fin 2) :
      (∑ l : Fin 2, DX.twist j l * rx l i) +
        (∑ l : Fin 2, rx j l * DX.twist l i) = preTrId DX j i := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases j <;> fin_cases i <;> decide +kernel
  funext j i
  exact (two_diff DX rx rx_grade j i).trans (hd j i)

lemma no_pre : ¬ LiftsContractions (preTrFunctor Fex) := by
  intro h
  obtain ⟨r, hr, _⟩ := h CX rx rx_contract
  have hg : r ∈ preTrGrade CX CX (-1) := hr.1
  have hd : preTrD r = preTrId CX := hr.2
  have hh := congrFun (congrFun hd 0) 0
  rw [two_diff CX r hg] at hh
  change (∑ l : Fin 2, twoTwist ((1 : ℚ), (0 : ℚ)) 0 l * r l 0) +
    (∑ l : Fin 2, r 0 l * twoTwist ((1 : ℚ), (0 : ℚ)) l 0) = (1, 1) at hh
  have he := congrArg Prod.snd hh
  norm_num [Fin.sum_univ_two, twoTwist, Prod.snd_add, Prod.snd_mul] at he
  change (r 0 1).2 * (0 : ℚ) = 1 at he
  exact zero_ne_one ((mul_zero _).symm.trans he)

abbrev Mex : DGModObj Cex where
  val _ := ℚ
  addCommGroup _ := inferInstance
  module _ := inferInstance
  grade _ := cgrade ℚ
  decomp _ := cdecomp ℚ
  d _ := 0
  d_sq _ _ := rfl
  d_mem_grade := by intros; exact Submodule.zero_mem _
  act := (LinearMap.compr₂ (Algebra.lmul ℚ ℚ) (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).comp LinearMap.id
    |>.flip |>.comp (LinearMap.snd ℚ ℚ ℚ) |>.flip
  act_id := by intros; change _ * (1 : ℚ) = _; simp
  act_comp := by intros; exact mul_assoc _ _ _
  act_mem_grade := by
    intro X Y q p m f hm hf
    change m ∈ cgrade ℚ q at hm
    change f ∈ cgrade (ℚ × ℚ) p at hf
    change m * f.2 ∈ cgrade ℚ (q + p)
    by_cases hq : q = 0
    · by_cases hp : p = 0
      · subst p; subst q; exact cgrade_zero ℚ _
      · rw [cgrade_eq_zero hp hf]; simp
    · rw [cgrade_eq_zero hq hm, zero_mul]; exact Submodule.zero_mem _
  d_act := by
    intros
    change (0 : ℚ) = 0 * _ + _ • (_ * (0 : ℚ))
    simp

lemma induced_zero (Y : Dex.Obj) (w : IndVal Fex Mex Y) : w = 0 := by
  let _ := Classical.decEq Cex.Obj
  refine Submodule.Quotient.induction_on (balSubmodule Fex Mex Y) w (fun z => ?_)
  change (balSubmodule Fex Mex Y).mkQ z = 0
  induction z using DirectSum.induction_on with
  | zero => exact map_zero _
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | of X u =>
    rw [← DirectSum.lof_eq_of ℚ]
    induction u using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | tmul m g =>
      apply (Submodule.Quotient.mk_eq_zero (balSubmodule Fex Mex Y)).2
      apply Submodule.subset_span
      have hm : m ∈ Mex.grade X 0 := cgrade_zero ℚ _
      have hf : ((0, 1) : Cex.Hom X X) ∈ Cex.grade X X 0 := cgrade_zero (ℚ × ℚ) _
      have hg : g ∈ Dex.grade Y (Fex.obj X) 0 := cgrade_zero ℚ _
      refine ⟨X, X, 0, 0, 0, m, (0, 1), g, hm, hf, hg, ?_⟩
      let L := DirectSum.lof ℚ Cex.Obj (fun W => Mex.val W ⊗[ℚ] Dex.Hom Y (Fex.obj W)) X
      change L (m ⊗ₜ[ℚ] g) = L ((m * (1 : ℚ)) ⊗ₜ[ℚ] g) - L (m ⊗ₜ[ℚ] ((0 : ℚ) * g))
      rw [mul_one, zero_mul, TensorProduct.tmul_zero, map_zero, sub_zero]

lemma no_mod : ¬ LiftsContractions (indDGMod Fex) := by
  intro h
  let N := indDGModObj Fex Mex
  have hid : dgModIdDeg N = 0 := by
    apply Subtype.ext
    funext Y
    apply LinearMap.ext
    intro w
    exact induced_zero Y w
  have hzero : IsContraction (DGMod Dex) N (0 : DGModHom N N) := by
    refine ⟨(show (0 : DGModHom N N) ∈ dgModGrade N N (-1) from Submodule.zero_mem _), ?_⟩
    change dgModD (0 : DGModHom N N) = DirectSum.lof ℚ ℤ
      (fun p => DGModHomDeg N N p) 0 (dgModIdDeg N)
    rw [hid, map_zero, map_zero]
  obtain ⟨r, hr, _⟩ := h Mex (0 : DGModHom N N) hzero
  have hg : r ∈ dgModGrade Mex Mex (-1) := hr.1
  have hd : dgModD r = DirectSum.lof ℚ ℤ (fun p => DGModHomDeg Mex Mex p) 0 (dgModIdDeg Mex) := hr.2
  obtain ⟨φ, rfl⟩ := hg
  simp only [dgModD, DirectSum.toModule_lof, LinearMap.comp_apply] at hd
  have he : dgModDDeg φ = dgModIdDeg Mex := by
    rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of] at hd
    have hh := congrArg (fun z : DGModHom Mex Mex => z 0) hd
    simpa using hh
  have hh := congrArg (fun z : DGModHomDeg Mex Mex 0 => z.1 () 1) he
  change (0 : ℚ) - koszulSign ℚ (-1) • φ.1 () 0 = 1 at hh
  rw [map_zero, smul_zero, sub_zero] at hh
  exact zero_ne_one hh

end Example314269

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314269.main) := by
  intro h
  have hh := h ℚ Example314269.Cex Example314269.Dex Example314269.Fex
    (fun x => ⟨x, rfl⟩) (fun _ _ x => ⟨(x, 0), rfl⟩) Example314269.lifts_Fex
  exact hh.elim Example314269.no_pre Example314269.no_mod
