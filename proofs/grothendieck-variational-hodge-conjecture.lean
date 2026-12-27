import OMAStatements.S_grothendieck_variational_hodge_conjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_grothendieck_variational_hodge_conjecture

namespace OMA.DegreeZero

open scoped Classical

variable {X : Scheme.{0}} {Y : TopCat.{0}}

/-- 每个点都属于某个泛点的闭包。 -/
lemma componentThrough (x : X) : ∃ η ∈ genericPoints X, x ∈ closure {η} := by
  let Z : irreducibleComponents X := ⟨irreducibleComponent x,
    irreducibleComponent_mem_irreducibleComponents x⟩
  refine ⟨genericPoints.ofComponent Z, (genericPoints.ofComponent Z).property, ?_⟩
  rw [(genericPoints.isGenericPoint_ofComponent Z).def]
  exact mem_irreducibleComponent

lemma clopen_mem {η x : X} (hx : x ∈ closure {η}) {V : Set X} (hV : IsClopen V) :
    η ∈ V ↔ x ∈ V :=
  ⟨fun h => ((isGenericPoint_closure (x := η)).mem_closed_set_iff hV.isClosed).mp h hx,
    fun h => ((isGenericPoint_closure (x := η)).specializes hx).mem_open hV.isOpen h⟩

/-- Noether 性保证按分支指定的系数只有有限支撑。 -/
lemma makeCycle [AlgebraicGeometry.IsNoetherian X] (a : genericPoints X → ℚ) :
    ∃ z : AlgebraicCycle X ℚ, z.support ⊆ genericPoints X ∧
      ∀ g : genericPoints X, z g = a g := by
  classical
  let b : X → ℚ := fun x => if h : x ∈ genericPoints X then a ⟨x, h⟩ else 0
  have hs : Function.support b ⊆ genericPoints X := by
    intro x hx
    by_contra h
    exact hx (dif_neg h)
  have hf : (Function.support b).Finite :=
    (genericPoints.finite (finite_irreducibleComponents_of_isNoetherian (X := X))).subset hs
  exact ⟨⟨b, Set.subset_univ _, fun _ _ =>
    ⟨Set.univ, Filter.univ_mem, hf.subset Set.inter_subset_right⟩⟩,
    hs, fun g => dif_pos g.property⟩

/-- 用 H₀ 的直和泛性质把道路分支上的函数实现为上同调类。 -/
lemma realize (a : ZerothHomotopy Y → ℚ) :
    ∃ α : BettiZero Y, ∀ y : Y, valueAt α y = a (.mk y) := by
  let f : ZerothHomotopy Y → (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) :=
    fun t => ModuleCat.ofHom (a t • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
  refine ⟨(Y.singularHomology₀Iso (ModuleCat.of ℚ ℚ)).hom ≫
    Sigma.desc (f := fun _ : ZerothHomotopy Y => ModuleCat.of ℚ ℚ) f, ?_⟩
  intro y
  unfold valueAt
  rw [Iso.inv_hom_id_assoc, Sigma.ι_desc]
  change a (.mk y) * 1 = _
  exact mul_one _

/-- 开闭集的示性函数沿道路不变，因而给出一个有理 H⁰ 类。 -/
lemma indicatorClass {U : Set Y} (hU : IsClopen U) :
    ∃ α : BettiZero Y, ∀ y : Y, valueAt α y = if y ∈ U then 1 else 0 := by
  classical
  let b : Y → ℚ := fun y => if y ∈ U then 1 else 0
  have hb : ∀ ⦃x y : Y⦄, Path x y → b x = b y := by
    intro x y p
    have he : x ∈ U ↔ y ∈ U :=
      ⟨fun hx => hU.connectedComponent_subset hx (pathComponent_subset_component x ⟨p⟩),
       fun hy => hU.connectedComponent_subset hy (pathComponent_subset_component y ⟨p.symm⟩)⟩
    simp only [b, he]
  obtain ⟨α, hα⟩ := realize (Y := Y) (ZerothHomotopy.lift b hb)
  refine ⟨α, fun y => ?_⟩
  rw [hα, ZerothHomotopy.lift_mk]

end OMA.DegreeZero

open OMA.DegreeZero

theorem OMA.solution : type_of% @OMA.S_grothendieck_variational_hodge_conjecture.main := by
  classical
  intro X hX Y hY π hopen
  constructor
  · intro descend α
    -- 空集的下降唯一性保证每个代数分支上都有解析点。
    have hit : ∀ g : genericPoints X, ∃ y : Y, π y ∈ closure {g.val} := by
      intro g
      by_contra h
      have he : π ⁻¹' closure {g.val} = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy => h ⟨y, hy⟩
      have hz : closure {g.val} = ∅ :=
        (descend ∅ isClopen_empty).unique
          ⟨⟨isClosed_closure, hopen _ g.property⟩, he⟩ ⟨isClopen_empty, rfl⟩
      have hm : g.val ∈ closure {g.val} := subset_closure (Set.mem_singleton _)
      rw [hz] at hm
      exact hm
    choose pt hpt using hit
    obtain ⟨z, hs, hz⟩ := makeCycle (X := X) (fun g => valueAt α (pt g))
    refine ⟨z, ⟨hs, ?_⟩, ?_⟩
    · intro η hη y hy
      let g : genericPoints X := ⟨η, hη⟩
      -- 道路分支是开闭集。下降后，包含一个点就包含它所在的整个不可约分支。
      obtain ⟨V, ⟨hV, he⟩, _⟩ := descend _ (IsClopen.pathComponent (pt g))
      have hp : π (pt g) ∈ V := by
        change pt g ∈ π ⁻¹' V
        rw [he]
        exact mem_pathComponent_self _
      have hj : y ∈ pathComponent (pt g) := by
        rw [← he]
        exact (clopen_mem hy hV).mp ((clopen_mem (hpt g) hV).mpr hp)
      obtain ⟨p⟩ := mem_pathComponent_iff.mp hj
      change z g.val = _
      rw [hz g]
      unfold valueAt
      rw [ZerothHomotopy.sound p]
    · rintro w ⟨hw, hwval⟩
      apply DFunLike.ext
      intro x
      by_cases hx : x ∈ genericPoints X
      · let g : genericPoints X := ⟨x, hx⟩
        exact (hwval x hx (pt g) (hpt g)).trans (hz g).symm
      · have h0 : w x = 0 := Classical.byContradiction fun h => hx (hw h)
        have h1 : z x = 0 := Classical.byContradiction fun h => hx (hs h)
        exact h0.trans h1.symm
  · intro algebraic U hU
    obtain ⟨α, hind⟩ := indicatorClass hU
    have hα (y : Y) : valueAt α y = 1 ↔ y ∈ U := by simp [hind]
    obtain ⟨z, ⟨_, hz⟩, unique⟩ := algebraic α
    -- 把系数为 1 的不可约分支合并为开闭集。
    let G : Set X := {η | η ∈ genericPoints X ∧ z η = 1}
    let V : Set X := ⋃ η ∈ G, closure {η}
    have hfin : G.Finite :=
      (genericPoints.finite (finite_irreducibleComponents_of_isNoetherian (X := X))).subset
        (fun _ h => h.1)
    have hV : IsClopen V :=
      hfin.isClopen_biUnion fun η hη => ⟨isClosed_closure, hopen _ hη.1⟩
    refine ⟨V, ⟨hV, ?_⟩, ?_⟩
    · ext y
      change π y ∈ V ↔ y ∈ U
      simp only [V, Set.mem_iUnion]
      constructor
      · rintro ⟨η, hη, hy⟩
        exact (hα y).mp ((hz η hη.1 y hy).symm.trans hη.2)
      · intro hy
        obtain ⟨η, hη, hp⟩ := componentThrough (π y)
        exact ⟨η, ⟨hη, (hz η hη y hp).trans ((hα y).mpr hy)⟩, hp⟩
    · rintro W ⟨hW, hpre⟩
      -- 任何另一个下降给出的示性循环都表示同一个类，故各泛点的系数相同。
      obtain ⟨w, hw, hwval⟩ := makeCycle (X := X)
        (fun g => if g.val ∈ W then 1 else 0)
      have hwz : w = z := by
        apply unique w
        refine ⟨hw, ?_⟩
        intro η hη y hy
        have hiff : η ∈ W ↔ y ∈ U := by
          rw [← hpre]
          exact clopen_mem hy hW
        change w (⟨η, hη⟩ : genericPoints X).val = _
        rw [hwval, hind]
        simp only [hiff]
      have hcoeff (η : X) (hη : η ∈ genericPoints X) : z η = 1 ↔ η ∈ W := by
        rw [← hwz]
        change w (⟨η, hη⟩ : genericPoints X).val = 1 ↔ _
        rw [hwval]
        simp
      ext x
      simp only [V, Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨η, hη, hp⟩ := componentThrough x
        exact ⟨η, ⟨hη, (hcoeff η hη).mpr ((clopen_mem hp hW).mpr hx)⟩, hp⟩
      · rintro ⟨η, hη, hx⟩
        exact (clopen_mem hx hW).mp ((hcoeff η hη.1).mp hη.2)
