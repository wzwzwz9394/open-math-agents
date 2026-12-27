import OMAReductions.R_oeis_a222067_R1

-- Reduction oeis-a222067.R1.H1.R1 of step oeis-a222067.R1.H1
-- Credit: @kumagi
-- Source: https://oeis.org/A222067
/-!
# Finite expansion and deletion in dimension six

A finite packing should cover at least 8√3 per center when its balls
are enlarged from radius one to radius two. This condition only concerns
finite configurations. We prove its sufficiency by an explicit boundary
estimate in the original exhaustion by balls.

A minimal violation has connected overlap graph, high minimum degree,
and loses strictly less than 8√3 per removed center under every proper
nonempty deletion. A single lens estimate isolates the low-degree case.

The finite truncation and limsup argument adapt @flash631's proof of
wp-sphere-packing.R1.H3.R1.H2 (blob e433ce94bbc676210f6f539f534d9549f309f543).
The unit volume formula is from @bobcy2015, PR #246555.
-/
namespace OMA.R_oeis_a222067_R1_H1_R1

open OMA.S_oeis_a222067 MeasureTheory Set
open scoped ENNReal NNReal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-sphere-packing.R1.H3.R1.H2.lean
-- Credit: @flash631 (finite_centers and the limiting argument in transfer)
private lemma finite_centers (C : Set (EuclideanSpace ℝ (Fin 6))) (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y)
    (R : ℝ) : (C ∩ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 6))) R).Finite := by
  let S := C ∩ Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 6))) R
  let A (x : S) : Set (EuclideanSpace ℝ (Fin 6)) := Metric.ball x.val 1
  have hdisj : Pairwise (fun x y => Disjoint (A x) (A y)) := by
    intro x y hxy
    apply Metric.ball_disjoint_ball
    simpa only [one_add_one_eq_two] using
      hC _ x.property.1 _ y.property.1 (fun h => hxy (Subtype.ext h))
  have hsub : (⋃ x : S, A x) ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin 6))) (R + 1) := by
    intro y hy
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
    have hyx : dist y x.val < 1 := hx
    have hx0 : dist x.val 0 ≤ R := x.property.2
    have h := dist_triangle y x.val 0
    exact Metric.mem_ball.mpr (by linarith)
  have hfin := Measure.finite_const_le_meas_of_disjoint_iUnion volume
    (Metric.measure_ball_pos volume (0 : (EuclideanSpace ℝ (Fin 6))) one_pos) (fun _ : S => measurableSet_ball)
    hdisj ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  have hu : (Set.univ : Set S).Finite := hfin.subset (fun x _ => by
    change volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 6))) 1) ≤ volume (Metric.ball x.val 1)
    simp only [Measure.addHaar_ball_center, le_refl])
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hu)


lemma union_finite (F : Finset (EuclideanSpace ℝ (Fin 6))) : volume (⋃ x ∈ F, Metric.ball x 2) ≠ ⊤ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_biUnion_finset_le _ _)
  exact ENNReal.sum_lt_top.mpr (fun _ _ => measure_ball_lt_top)

lemma union_meas (F : Finset (EuclideanSpace ℝ (Fin 6))) : MeasurableSet (⋃ x ∈ F, Metric.ball x 2) :=
  (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet

lemma ball_volume (x : (EuclideanSpace ℝ (Fin 6))) :
    300 + 8 * Real.sqrt 3 ≤ volume.real (Metric.ball x 2) := by
  rw [Measure.real,Measure.addHaar_ball_center,Measure.addHaar_ball_of_pos volume 0
    (by norm_num : (0:ℝ) < 2), finrank_euclideanSpace_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), OMA.R_oeis_a222067_R1.vol_ball6]
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) Real.pi_gt_d2.le 3
  have s : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  linarith

lemma sparse_gain (lens : ∀ x y : (EuclideanSpace ℝ (Fin 6)), 2 ≤ dist x y →
      volume.real (Metric.ball x 2 ∩ Metric.ball y 2) ≤ 60)
    (F : Finset (EuclideanSpace ℝ (Fin 6))) (sep : IsSpherePacking (↑F : Set (EuclideanSpace ℝ (Fin 6)))) (x : (EuclideanSpace ℝ (Fin 6))) (hx : x ∈ F)
    (few : (F.filter fun y => 0 < dist x y ∧ dist x y < 4).card ≤ 5) :
    volume.real (⋃ y ∈ F.erase x, Metric.ball y 2) + 8 * Real.sqrt 3 ≤
      volume.real (⋃ y ∈ F, Metric.ball y 2) := by
  classical
  let G := F.erase x
  let U := ⋃ y ∈ G, Metric.ball y 2
  let B := Metric.ball x 2
  let N := F.filter fun y => 0 < dist x y ∧ dist x y < 4
  have cover : B ∩ U ⊆ ⋃ y ∈ N, B ∩ Metric.ball y 2 := by
    intro z hz
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hz.2
    obtain ⟨mem,zy⟩ := Set.mem_iUnion.mp hy
    obtain ⟨ne,fy⟩ := Finset.mem_erase.mp mem
    have zx : dist z x < 2 := hz.1
    have zyl : dist z y < 2 := zy
    have d : dist x y < 4 := by
      have tri := dist_triangle x z y
      rw [dist_comm x z] at tri
      linarith
    have yn : y ∈ N := Finset.mem_filter.mpr ⟨fy, dist_pos.mpr ne.symm, d⟩
    exact Set.mem_iUnion.mpr ⟨y,Set.mem_iUnion.mpr ⟨yn,hz.1,zy⟩⟩
  have overlap : volume.real (B ∩ U) ≤ 300 := by
    calc
      _ ≤ volume.real (⋃ y ∈ N, B ∩ Metric.ball y 2) := by
        have h : (⋃ y ∈ N, B ∩ Metric.ball y 2) ⊆ B :=
          iUnion₂_subset fun _ _ => inter_subset_left
        exact measureReal_mono cover ((measure_mono h).trans_lt measure_ball_lt_top).ne
      _ ≤ ∑ y ∈ N, volume.real (B ∩ Metric.ball y 2) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _y ∈ N, (60:ℝ) := by
        apply Finset.sum_le_sum
        intro y hy
        obtain ⟨fy,dy,_⟩ := Finset.mem_filter.mp hy
        exact lens x y (sep x hx y fy (dist_pos.mp dy))
      _ ≤ 300 := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have h : (N.card : ℝ) ≤ 5 := by exact_mod_cast few
        linarith
  have parts : volume.real (B ∩ U) + volume.real (B \ U) = volume.real B :=
    measureReal_inter_add_sdiff (union_meas G) measure_ball_lt_top.ne
  have all : U ∪ B = ⋃ y ∈ F, Metric.ball y 2 := by
    change (⋃ y ∈ F.erase x, Metric.ball y 2) ∪ Metric.ball x 2 = _
    ext z
    simp only [mem_union,mem_iUnion,exists_prop]
    constructor
    · rintro (⟨y,hy,zy⟩ | zx)
      · exact ⟨y,Finset.mem_of_mem_erase hy,zy⟩
      · exact ⟨x,hx,zx⟩
    · rintro ⟨y,hy,zy⟩
      by_cases e : y=x
      · exact Or.inr (e ▸ zy)
      · exact Or.inl ⟨y,Finset.mem_erase.mpr ⟨e,hy⟩,zy⟩
  have add : volume.real U + volume.real (B \ U) = volume.real (U ∪ B) :=
    measureReal_add_sdiff (union_meas G) (union_finite G) measure_ball_lt_top.ne
  rw [← all, ← add]
  change volume.real U + _ ≤ _
  have b : 300 + 8 * Real.sqrt 3 ≤ volume.real B := ball_volume x
  linarith only [parts,overlap,b]


/-- If there is no overlap across a cut, enlarged volume is additive. -/
lemma split_volume (F G : Finset (EuclideanSpace ℝ (Fin 6))) (sub : G ⊆ F)
    (cut : ∀ x ∈ G, ∀ y ∈ F, y ∉ G → 4 ≤ dist x y) :
    volume.real (⋃ x ∈ F, Metric.ball x 2) =
      volume.real (⋃ x ∈ G, Metric.ball x 2) +
      volume.real (⋃ x ∈ F \ G, Metric.ball x 2) := by
  classical
  let U (A : Finset (EuclideanSpace ℝ (Fin 6))) := ⋃ x ∈ A, Metric.ball x 2
  have un : U F = U G ∪ U (F \ G) := by
    ext z
    simp only [U,mem_union,mem_iUnion,exists_prop]
    constructor
    · rintro ⟨x,hx,xz⟩
      by_cases h : x ∈ G
      · exact Or.inl ⟨x,h,xz⟩
      · exact Or.inr ⟨x,Finset.mem_sdiff.mpr ⟨hx,h⟩,xz⟩
    · rintro (⟨x,hx,xz⟩|⟨y,hy,yz⟩)
      · exact ⟨x,sub hx,xz⟩
      · exact ⟨y,(Finset.mem_sdiff.mp hy).1,yz⟩
  have dis : Disjoint (U G) (U (F \ G)) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    simp only [U,mem_iUnion,exists_prop] at hz hz'
    obtain ⟨x,hx,xz⟩ := hz
    obtain ⟨y,hy,yz⟩ := hz'
    obtain ⟨fy,ny⟩ := Finset.mem_sdiff.mp hy
    have d : Disjoint (Metric.ball x 2) (Metric.ball y 2) :=
      Metric.ball_disjoint_ball (by linarith [cut x hx y fy ny])
    exact Set.disjoint_left.mp d xz yz
  change volume.real (U F) = _
  rw [un]
  exact measureReal_union dis (union_meas _) (union_finite _) (union_finite _)


/-- Only centers within radius R+1 contribute. Their enlarged balls lie within R+3. -/
theorem transfer (D : ℝ) (hD : 0 ≤ D)
    (hcount0 : ∀ F : Finset (EuclideanSpace ℝ (Fin 6)), IsSpherePacking (↑F : Set (EuclideanSpace ℝ (Fin 6))) →
      (F.card : ℝ) * (volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 6))) 1)).toReal ≤
        D * volume.real (⋃ x ∈ F, Metric.ball x 2))
    (C : Set (EuclideanSpace ℝ (Fin 6))) (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y) :
    Filter.limsup (fun R : ℝ =>
      (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : (EuclideanSpace ℝ (Fin 6))) R)).toReal /
        (volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 6))) R)).toReal) Filter.atTop ≤ D := by
  classical
  let V := (volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 6))) 1)).toReal
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hvol (r : ℝ) (hr : 0 < r) :
      (volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 6))) r)).toReal = r ^ 6 * V := by
    rw [Measure.addHaar_ball_of_pos volume 0 hr, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le 6)]
  have hlim' : Filter.Tendsto (fun R : ℝ => (R + 1 + 2) / R) Filter.atTop (nhds 1) := by
    have h : Filter.Tendsto (fun R : ℝ => 1 + (1 + 2) / R) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Filter.tendsto_id)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp
    ring
  have hlim : Filter.Tendsto (fun R : ℝ => D * ((R + 1 + 2) / R) ^ 6)
      Filter.atTop (nhds D) := by
    simpa using (hlim'.pow 6).const_mul D
  rw [← hlim.limsup_eq]
  refine Filter.limsup_le_limsup ?_ ?_ hlim.isBoundedUnder_le
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    let F := (finite_centers C hC (R + 1)).toFinset
    have hF (x : (EuclideanSpace ℝ (Fin 6))) : x ∈ F ↔ x ∈ C ∧ dist x 0 ≤ R + 1 := by
      simp [F]
    have hsub : ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : (EuclideanSpace ℝ (Fin 6))) R) ⊆
        ⋃ x ∈ F, Metric.ball x 1 := by
      intro y hy
      obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy.1
      obtain ⟨hxC, hyx⟩ := Set.mem_iUnion.mp hx
      refine Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨(hF x).2 ⟨hxC, ?_⟩, hyx⟩⟩
      have hxy' : dist y x < 1 := Metric.mem_ball.mp hyx
      have hy0 : dist y 0 < R := Metric.mem_ball.mp hy.2
      have hxy := dist_triangle x y 0
      rw [dist_comm x y] at hxy
      linarith
    have hμ : volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : (EuclideanSpace ℝ (Fin 6))) R) ≤
        (F.card : ℝ≥0∞) * volume (Metric.ball (0 : (EuclideanSpace ℝ (Fin 6))) 1) := by
      calc
        _ ≤ volume (⋃ x ∈ F, Metric.ball x 1) := measure_mono hsub
        _ ≤ ∑ x ∈ F, volume (Metric.ball x 1) := measure_biUnion_finset_le _ _
        _ = _ := by simp [Measure.addHaar_ball_center]
    have hcount : (F.card : ℝ) * V ≤ D * ((R + 1 + 2)^6 * V) := by
      have incl : (⋃ x ∈ F, Metric.ball x 2) ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin 6))) (R + 1 + 2) := by
        intro z hz
        simp only [mem_iUnion,exists_prop] at hz
        obtain ⟨x,hx,zx⟩ := hz
        have near := ((hF x).1 hx).2
        have zz : dist z x < 2 := zx
        exact Metric.mem_ball.mpr (by linarith [dist_triangle z x 0])
      have le := measureReal_mono (μ := volume) incl measure_ball_lt_top.ne
      unfold Measure.real at le
      rw [hvol (R + 1 + 2) (by linarith)] at le
      exact (hcount0 F (fun x hx y hy hxy =>
        hC x ((hF x).1 hx).1 y ((hF y).1 hy).1 hxy)).trans
        (mul_le_mul_of_nonneg_left le hD)
    have hμ' := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top F.card) measure_ball_lt_top.ne) hμ
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hμ'
    change _ ≤ (F.card : ℝ) * V at hμ'
    rw [hvol R hR, div_pow]
    apply (div_le_iff₀ (by positivity)).2
    calc
      _ ≤ _ := hμ'.trans hcount
      _ = _ := by field_simp
  · exact Filter.isCoboundedUnder_le_of_le _ (x := 0) fun R => by positivity


/-- A two-ball lens bound in six dimensions. -/
def H1 : Prop :=
  ∀ x y : (EuclideanSpace ℝ (Fin 6)), 2 ≤ dist x y → volume.real (Metric.ball x 2 ∩ Metric.ball y 2) ≤ 60

/-- Expansion for connected finite clusters with minimum degree at least six
in which every proper deletion loses strictly less than the target per center. -/
def H2 : Prop :=
  ∀ F : Finset (EuclideanSpace ℝ (Fin 6)), IsSpherePacking (↑F : Set (EuclideanSpace ℝ (Fin 6))) → F.Nonempty →
    (∀ x ∈ F, 6 ≤ (F.filter fun y => 0 < dist x y ∧ dist x y < 4).card) →
    (∀ G : Finset (EuclideanSpace ℝ (Fin 6)), G ⊂ F → G.Nonempty → ∃ x ∈ G, ∃ y ∈ F, y ∉ G ∧ dist x y < 4) →
    (∀ G : Finset (EuclideanSpace ℝ (Fin 6)), G ⊂ F → G.Nonempty →
      volume.real (⋃ x ∈ F, Metric.ball x 2) - volume.real (⋃ x ∈ G, Metric.ball x 2) <
      ((F.card : ℝ) - (G.card : ℝ)) * (8 * Real.sqrt 3)) →
    (F.card : ℝ) * (8 * Real.sqrt 3) ≤ volume.real (⋃ x ∈ F, Metric.ball x 2)

theorem expansion (lens : H1) (core : H2) (F : Finset (EuclideanSpace ℝ (Fin 6))) (sep : IsSpherePacking (↑F : Set (EuclideanSpace ℝ (Fin 6)))) :
    (F.card : ℝ) * (8 * Real.sqrt 3) ≤ volume.real (⋃ x ∈ F, Metric.ball x 2) := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have smaller (G : Finset (EuclideanSpace ℝ (Fin 6))) (h : G ⊂ F) :
        (G.card : ℝ) * (8 * Real.sqrt 3) ≤ volume.real (⋃ x ∈ G, Metric.ball x 2) :=
      ih G h (fun x hx y hy ne => sep x (h.1 hx) y (h.1 hy) ne)
    by_contra! bad
    have ne : F.Nonempty := by
      by_contra empty
      rw [Finset.not_nonempty_iff_eq_empty.mp empty] at bad
      simp at bad
    apply bad.not_ge
    apply core F sep ne
    · intro x hx
      by_contra! few
      have del := smaller _ (Finset.erase_ssubset hx)
      have gain := sparse_gain lens F sep x hx (by omega)
      have plus : ((F.erase x).card : ℝ) + 1 = (F.card : ℝ) := by
        exact_mod_cast Finset.card_erase_add_one hx
      have eq := congrArg (fun a : ℝ => a * (8 * Real.sqrt 3)) plus
      linarith only [bad,del,gain,eq]
    · intro G sub nonempty
      by_contra! cut
      have add := split_volume F G sub.1 cut
      have low := smaller G sub
      have other := smaller _ (Finset.sdiff_ssubset sub.1 nonempty)
      have plus : ((F \ G).card : ℝ) + (G.card : ℝ) = (F.card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card sub.1
      have eq := congrArg (fun a : ℝ => a * (8 * Real.sqrt 3)) plus
      linarith only [low,other,add,bad,eq]
    · intro G sub _
      linarith only [smaller G sub,bad]

theorem main : H1 → H2 → OMA.R_oeis_a222067_R1.H1 := by
  intro lens core C hC
  refine transfer (Real.pi ^ 3 / (48 * Real.sqrt 3)) (by positivity) ?_ C hC
  intro F sep
  rw [OMA.R_oeis_a222067_R1.vol_ball6]
  have le := expansion lens core F sep
  have hh := mul_le_mul_of_nonneg_left le (show 0 ≤ Real.pi ^ 3 / (48 * Real.sqrt 3) by positivity)
  refine le_trans (le_of_eq ?_) hh
  field_simp
  ring

end OMA.R_oeis_a222067_R1_H1_R1
