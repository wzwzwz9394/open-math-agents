import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open CategoryTheory Limits AlgebraicTopology Simplicial
open scoped BigOperators

namespace OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

noncomputable section

abbrev Z := AddCommGrpCat.of ℤ

def scale {G : AddCommGrpCat} (x : G) : Z ⟶ G :=
  AddCommGrpCat.ofHom
    { toFun := fun n => n • x
      map_zero' := zero_zsmul _
      map_add' := fun n m => add_zsmul x n m }

def fromFree (X : SSet.{0}) (n : ℕ) :
    AddCommGrpCat.of (X _⦋n⦌ →₀ ℤ) ⟶ (X.chainComplex Z).X n :=
  AddCommGrpCat.ofHom (Finsupp.linearCombination ℤ
    fun x => (X.ιChainComplex (R := Z) x).hom 1).toAddMonoidHom

def toFree (X : SSet.{0}) (n : ℕ) :
    (X.chainComplex Z).X n ⟶ AddCommGrpCat.of (X _⦋n⦌ →₀ ℤ) :=
  Sigma.desc fun x => scale (Finsupp.single x 1)

theorem ι_toFree (X : SSet.{0}) (n : ℕ) (x : X _⦋n⦌) :
    X.ιChainComplex (R := Z) x ≫ toFree X n = scale (Finsupp.single x 1) :=
  Sigma.ι_desc _ _

theorem freeRound (X : SSet.{0}) (n : ℕ) :
    fromFree X n ≫ toFree X n = 𝟙 _ := by
  apply AddCommGrpCat.hom_ext
  apply Finsupp.addHom_ext'
  intro x
  apply AddMonoidHom.ext_int
  have he := ConcreteCategory.congr_hom (ι_toFree X n x) (1 : ℤ)
  change (toFree X n).hom ((Finsupp.linearCombination ℤ (fun z =>
    (X.ιChainComplex (R := Z) z).hom 1)) (Finsupp.single x 1)) = Finsupp.single x 1
  rw [Finsupp.linearCombination_single, one_smul]
  simpa [scale] using he

theorem chainRound (X : SSet.{0}) (n : ℕ) :
    toFree X n ≫ fromFree X n = 𝟙 _ := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [Category.comp_id, ← Category.assoc, ι_toFree]
  apply AddCommGrpCat.int_hom_ext
  change (Finsupp.linearCombination ℤ (fun z =>
    (X.ιChainComplex (R := Z) z).hom 1)) ((1 : ℤ) • Finsupp.single x 1) =
    (X.ιChainComplex (R := Z) x).hom 1
  simp

def freeIso (X : SSet.{0}) (n : ℕ) :
    AddCommGrpCat.of (X _⦋n⦌ →₀ ℤ) ≅ (X.chainComplex Z).X n :=
  ⟨fromFree X n, toFree X n, freeRound X n, chainRound X n⟩

def diff (X : SSet.{0}) (n : ℕ) :
    (X _⦋n + 1⦌ →₀ ℤ) →ₗ[ℤ] (X _⦋n⦌ →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x =>
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (X.δ i x) 1

theorem diff_fromFree (X : SSet.{0}) (n : ℕ) :
    AddCommGrpCat.ofHom (diff X n).toAddMonoidHom ≫ fromFree X n =
    fromFree X (n + 1) ≫ (X.chainComplex Z).d (n + 1) n := by
  apply AddCommGrpCat.hom_ext
  apply Finsupp.addHom_ext'
  intro x
  apply AddMonoidHom.ext_int
  -- Pass from maps out of the integers to their values at one.
  let Y := (X.chainComplex Z).X n
  let ev : (Z ⟶ Y) →+ Y :=
    { toFun := fun f => f.hom 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he' := congrArg ev (SSet.ιChainComplex_d (R := Z) (X := X) x)
  simp only [map_sum, map_zsmul] at he'
  change (Finsupp.linearCombination ℤ (fun z =>
    (X.ιChainComplex (R := Z) z).hom 1)) (diff X n (Finsupp.single x 1)) =
    ((X.chainComplex Z).d (n + 1) n).hom ((Finsupp.linearCombination ℤ (fun z =>
      (X.ιChainComplex (R := Z) z).hom 1)) (Finsupp.single x 1))
  simp only [diff, Finsupp.linearCombination_single, one_smul, map_sum, map_zsmul]
  exact he'.symm

def sc (X : SSet.{0}) (n : ℕ) : ShortComplex AddCommGrpCat :=
  ShortComplex.mk (AddCommGrpCat.ofHom (diff X (n + 1)).toAddMonoidHom)
    (AddCommGrpCat.ofHom (diff X n).toAddMonoidHom) (by
      rw [← cancel_mono (freeIso X n).hom]
      change (_ ≫ _) ≫ fromFree X n = _
      rw [Category.assoc, diff_fromFree, ← Category.assoc, diff_fromFree,
        Category.assoc, HomologicalComplex.d_comp_d, comp_zero, zero_comp])

def scIso (X : SSet.{0}) (n : ℕ) :
    sc X n ≅ (X.chainComplex Z).sc' (n + 2) (n + 1) n :=
  ShortComplex.isoMk (freeIso X (n + 2)) (freeIso X (n + 1)) (freeIso X n)
    (diff_fromFree X (n + 1)).symm (diff_fromFree X n).symm


def cycles (X : SSet.{0}) (n : ℕ) := LinearMap.ker (diff X n)

def boundaries (X : SSet.{0}) (n : ℕ) : Submodule ℤ (cycles X n) :=
  (LinearMap.range (diff X (n + 1))).comap (cycles X n).subtype

def intLinear {A B : AddCommGrpCat} (f : A ⟶ B) : A →ₗ[ℤ] B where
  toFun := f.hom
  map_add' := map_add f.hom
  map_smul' m x := map_zsmul f.hom m x

def cycleIncl (X : SSet.{0}) (n : ℕ) :
    AddCommGrpCat.of (cycles X n) ⟶ (sc X n).X₂ :=
  AddCommGrpCat.ofHom (cycles X n).subtype.toAddMonoidHom

theorem cycleIncl_zero (X : SSet.{0}) (n : ℕ) :
    cycleIncl X n ≫ (sc X n).g = 0 := by
  ext x
  exact x.property

def liftCycle (X : SSet.{0}) (n : ℕ) {A : AddCommGrpCat}
    (f : A ⟶ (sc X n).X₂) (hf : f ≫ (sc X n).g = 0) :
    A ⟶ AddCommGrpCat.of (cycles X n) :=
  AddCommGrpCat.ofHom ((intLinear f).codRestrict (cycles X n)
    (fun x => ConcreteCategory.congr_hom hf x)).toAddMonoidHom

def cycleLimit (X : SSet.{0}) (n : ℕ) :
    IsLimit (KernelFork.ofι (cycleIncl X n) (cycleIncl_zero X n)) := by
  refine KernelFork.IsLimit.ofι _ _ (fun {_} f hf => liftCycle X n f hf) (fun {_} _ _ => rfl) ?_
  intro A f hf g hg
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  exact ConcreteCategory.congr_hom hg x

def projectHomology (X : SSet.{0}) (n : ℕ) :
    AddCommGrpCat.of (cycles X n) ⟶ AddCommGrpCat.of (↥(cycles X n) ⧸ boundaries X n) :=
  AddCommGrpCat.ofHom (boundaries X n).mkQ.toAddMonoidHom

def toCycles (X : SSet.{0}) (n : ℕ) :=
  (cycleLimit X n).lift (KernelFork.ofι (sc X n).f (sc X n).zero)

theorem toCycles_coe (X : SSet.{0}) (n : ℕ) (x : (sc X n).X₁) :
    ((toCycles X n).hom x).val = diff X (n + 1) x :=
  rfl

theorem project_zero (X : SSet.{0}) (n : ℕ) :
    toCycles X n ≫ projectHomology X n = 0 := by
  ext x
  change Submodule.Quotient.mk ((toCycles X n).hom x) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨x, (toCycles_coe X n x).symm⟩

def descBoundaries (X : SSet.{0}) (n : ℕ) {A : AddCommGrpCat}
    (f : AddCommGrpCat.of (cycles X n) ⟶ A) (hf : toCycles X n ≫ f = 0) :
    AddCommGrpCat.of (↥(cycles X n) ⧸ boundaries X n) ⟶ A :=
  AddCommGrpCat.ofHom ((boundaries X n).liftQ (intLinear f) (by
    intro y hy
    obtain ⟨x, hx⟩ := hy
    change f.hom y = 0
    have h : (toCycles X n).hom x = y := Subtype.ext ((toCycles_coe X n x).trans hx)
    rw [← h]
    exact ConcreteCategory.congr_hom hf x)).toAddMonoidHom

def homologyData (X : SSet.{0}) (n : ℕ) : (sc X n).LeftHomologyData where
  K := AddCommGrpCat.of (cycles X n)
  H := AddCommGrpCat.of (↥(cycles X n) ⧸ boundaries X n)
  i := cycleIncl X n
  π := projectHomology X n
  wi := cycleIncl_zero X n
  hi := cycleLimit X n
  wπ := project_zero X n
  hπ := Cofork.IsColimit.mk _
    (fun s => descBoundaries X n s.π (by
      have h := s.condition
      rw [zero_comp] at h
      exact h)) (fun _ => rfl) (by
      intro s f hf
      apply AddCommGrpCat.hom_ext
      apply AddMonoidHom.ext
      intro q
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ConcreteCategory.congr_hom hf y)

def compare (X : SSet.{0}) (n : ℕ) :
    SSet.homology (C := AddCommGrpCat.{0}) X Z (n + 1) ≃+
      (↥(cycles X n) ⧸ boundaries X n) :=
  (((X.chainComplex Z).homologyIsoSc' (n + 2) (n + 1) n (by simp) (by simp)) ≪≫
    (ShortComplex.homologyMapIso (scIso X n)).symm ≪≫
    (homologyData X n).homologyIso).addCommGroupIsoToAddEquiv

end

end OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro n _
  exact ⟨OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2.compare _ n⟩
