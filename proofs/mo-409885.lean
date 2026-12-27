import OMAStatements.S_mo_409885

open NumberField MeasureTheory MeasureTheory.Measure Set
open scoped NumberField.AdeleRing ENNReal Topology

namespace OMA.S_mo_409885

variable {ι G D : Type} [Infinite ι] [TopologicalSpace G]

-- 在给定的开邻域中找一个柱集，保留一个完全自由的坐标。
private theorem cylinder {U : Set (ι → G)} (hU : IsOpen U) {x : ι → G} (hx : x ∈ U) :
    ∃ (V : Set (ι → G)) (i : ι), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ y ∈ V, ∀ z : ι → G, (∀ j, j ≠ i → z j = y j) → z ∈ V := by
  obtain ⟨S, t, ht, hsub⟩ := isOpen_pi_iff.mp hU x hx
  obtain ⟨i, hi⟩ := S.exists_notMem
  refine ⟨(S : Set ι).pi t, i, isOpen_set_pi S.finite_toSet (fun j hj => (ht j hj).1),
    fun j hj => (ht j hj).2, hsub, ?_⟩
  intro y hy z hz j hj
  rw [hz j (fun e => hi (e ▸ (show j ∈ S from hj)))]
  exact hy j hj

variable [Group D] [Group G]

private theorem range_not_discrete (p : D →* G) (d : D) (hd : p d ≠ 1) :
    ¬ IsDiscrete (range (fun (x : ι → D) i => p (x i))) := by
  classical
  intro h
  have h₁ : (1 : ι → G) ∈ range (fun (x : ι → D) i => p (x i)) :=
    ⟨1, funext fun _ => map_one p⟩
  obtain ⟨U, hU, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp h 1 h₁
  have hu : (1 : ι → G) ∈ U := (show (1 : ι → G) ∈ U ∩ _ by
    rw [he]
    exact mem_singleton _).1
  obtain ⟨V, i, _, hv, hsub, hfree⟩ := cylinder hU hu
  let x : ι → D := Function.update 1 i d
  have hx : (fun j => p (x j)) ∈ V := by
    apply hfree 1 hv
    intro j hj
    simp [x, Function.update_of_ne hj]
  have heq : (fun j => p (x j)) = (1 : ι → G) :=
    mem_singleton_iff.mp (he ▸ (show (fun j => p (x j)) ∈ U ∩
      range (fun (y : ι → D) j => p (y j)) from ⟨hsub hx, x, rfl⟩))
  exact hd (by simpa [x] using congrFun heq i)

private theorem no_compact_nhds (ι : Type) [Infinite ι] (w : G →* ℝ)
    (hw : Continuous w) (a : G) (ha : w a = 2) :
    ¬ WeaklyLocallyCompactSpace (ι → G) := by
  classical
  intro h
  obtain ⟨C, hc, hn⟩ := exists_compact_mem_nhds (1 : ι → G)
  obtain ⟨V, i, _, hv, hsub, hfree⟩ :=
    cylinder isOpen_interior (mem_interior_iff_mem_nhds.mpr hn)
  obtain ⟨b, hb⟩ := (hc.image (hw.comp (continuous_apply i))).bddAbove
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt b (show (1 : ℝ) < 2 by norm_num)
  let z : ι → G := Function.update 1 i (a ^ n)
  have hz : z ∈ V := hfree 1 hv z fun _ hj => Function.update_of_ne hj _ _
  have hle : w (z i) ≤ b := hb ⟨z, interior_subset (hsub hz), rfl⟩
  exact hn'.not_ge (by simpa [z, map_pow, ha] using hle)

-- 在自由坐标上乘以 a 会把 w 放大两倍。取逆像后，原切片还多出
-- 一个非空开带，故左不变性和开集正性迫使切片的测度为无穷大。
private theorem open_mass [ContinuousMul G] [MeasurableSpace (ι → G)]
    [BorelSpace (ι → G)] (w : G →* ℝ) (hw : Continuous w) (a : G) (ha : w a = 2)
    (μ : Measure (ι → G)) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
    (U : Set (ι → G)) (hU : IsOpen U) (hne : U.Nonempty) : μ U = ∞ := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨V, i, hv, hxv, hsub, hfree⟩ := cylinder hU hx
  let g : ι → G := Function.update 1 i a
  let f : (ι → G) → ℝ := fun y => w (y i)
  have hf : Continuous f := hw.comp (continuous_apply i)
  have hscale (y : ι → G) : f (g * y) = 2 * f y := by
    simp [f, g, map_mul, ha]
  let A := V ∩ f ⁻¹' Iio (3 / 2)
  let B := V ∩ f ⁻¹' Ioo (3 / 4) (3 / 2)
  let T := (fun y => g * y) ⁻¹' A
  have hB : IsOpen B := hv.inter (isOpen_Ioo.preimage hf)
  have hneB : B.Nonempty := by
    refine ⟨Function.update x i 1, hfree x hxv _ (fun _ hj => Function.update_of_ne hj _ _), ?_⟩
    change f (Function.update x i 1) ∈ Ioo (3 / 4) (3 / 2)
    norm_num [f]
  have hdisj : Disjoint T B := by
    apply Set.disjoint_left.mpr
    intro y ht hb
    have hlt : f (g * y) < 3 / 2 := ht.2
    have hgt : 3 / 4 < f y := hb.2.1
    linarith [hscale y]
  have hinc : T ∪ B ⊆ A := by
    rintro y (ht | hb)
    · have hlt : f (g * y) < 3 / 2 := ht.2
      refine ⟨hfree (g * y) ht.1 y ?_, show f y < 3 / 2 by linarith [hscale y]⟩
      intro j hj
      simp [g, Function.update_of_ne hj]
    · exact ⟨hb.1, hb.2.2⟩
  have hle : μ T + μ B ≤ μ A := by
    rw [← measure_union hdisj hB.measurableSet]
    exact measure_mono hinc
  have ht : μ T = μ A := measure_preimage_mul μ g A
  rw [ht] at hle
  by_contra hfin
  have hA : μ A ≠ ∞ := (lt_of_le_of_lt (measure_mono (inter_subset_left.trans hsub))
    (lt_top_iff_ne_top.mpr hfin)).ne
  exact (ENNReal.lt_add_right hA (hB.measure_ne_zero μ hneB)).not_ge hle

end OMA.S_mo_409885

open OMA.S_mo_409885

theorem OMA.solution : type_of% @OMA.S_mo_409885.main := by
  intro K ι _ _ _
  let p := Units.map (algebraMap K 𝔸[K]).toMonoidHom
  let d : Kˣ := Units.mk0 2 (by norm_num)
  obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let ev : (𝔸[K])ˣ → v.Completion := fun x => (x.val.1) v
  have hev : Continuous ev := by
    have hfst : Continuous (fun x : (𝔸[K])ˣ => x.val.1) :=
      continuous_fst.comp Units.continuous_val
    exact (continuous_apply v).comp hfst
  let w : (𝔸[K])ˣ →* ℝ :=
    { toFun := fun x => ‖ev x‖
      map_one' := show ‖(1 : v.Completion)‖ = 1 from norm_one
      map_mul' := fun x y => norm_mul (ev x) (ev y) }
  have hw : Continuous w := hev.norm
  have hd : w (p d) = 2 := by
    change ‖algebraMap K v.Completion 2‖ = 2
    rw [← (InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
      (map_zero _)]
    simp only [map_ofNat, Complex.norm_two]
  have hne : p d ≠ 1 := by
    intro he
    rw [he, map_one] at hd
    norm_num at hd
  let : MeasurableSpace (ι → (𝔸[K])ˣ) := borel _
  let : BorelSpace (ι → (𝔸[K])ˣ) := ⟨rfl⟩
  exact ⟨range_not_discrete p d hne, no_compact_nhds ι w hw (p d) hd,
    open_mass w hw (p d) hd⟩
