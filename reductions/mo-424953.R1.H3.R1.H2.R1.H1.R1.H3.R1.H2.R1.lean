import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib

open Set Topology
open scoped BigOperators

-- Credit: @bigdegenenergy

namespace OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

private abbrev simplexSet {m : ℕ} {T : Finset (Finset (Fin m))} (t : Finset (Fin m)) :
    Set (GeomReal m T) := {x | ∀ v, x.1 v ≠ 0 → v ∈ t}

private noncomputable def eval {m : ℕ} (p : Fin m → E2) : (Fin m → ℝ) →ₗ[ℝ] E2 :=
  ∑ v, (LinearMap.proj v).smulRight (p v)

@[simp] private theorem eval_apply {m : ℕ} (p : Fin m → E2) (x : Fin m → ℝ) :
    eval p x = ∑ v, x v • p v := by
  simp [eval, LinearMap.sum_apply]

private noncomputable abbrev affineMap {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (x : GeomReal m T) : E2 := ∑ v, x.1 v • p v

private def weights {m : ℕ} (t : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin m) ∧ ∀ v, x v ≠ 0 → v ∈ t}

private def positiveWeights {m : ℕ} (t : Finset (Fin m)) : Set (Fin m → ℝ) :=
  {x | x ∈ weights t ∧ ∀ v ∈ t, 0 < x v}

private def cell {m : ℕ} (p : Fin m → E2) (t : Finset (Fin m)) : Set E2 :=
  convexHull ℝ (p '' (t : Set (Fin m)))

private theorem single_weights {m : ℕ} {t : Finset (Fin m)} {v : Fin m} (hv : v ∈ t) :
    Pi.single v (1 : ℝ) ∈ weights t := by
  refine ⟨single_mem_stdSimplex ℝ v, ?_⟩
  intro u hu
  by_contra h
  have hne : u ≠ v := by rintro rfl; exact h hv
  exact hu (Pi.single_eq_of_ne hne _)

private theorem weights_eq {m : ℕ} (t : Finset (Fin m)) :
    weights t = convexHull ℝ (range fun v : t => Pi.single v.1 (1 : ℝ)) := by
  classical
  have hw : weights t = stdSimplex ℝ (Fin m) ∩ ⋂ v : Fin m, ⋂ (_ : v ∉ t), {x | x v = 0} := by
    ext x
    simp only [weights, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact and_congr_right fun _ => forall_congr' fun v =>
      ⟨fun h hv => not_not.mp (mt h hv), fun h hn => by_contra fun hv => hn (h hv)⟩
  refine Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · intro x hx
    change x ∈ stdSimplex ℝ (Fin m) ∧ _ at hx
    have hz (v : Fin m) (hv : v ∉ t) : x v = 0 := not_not.mp (mt (hx.2 v) hv)
    have hsum : ∑ v ∈ t, x v = 1 := by
      exact (Finset.sum_subset (Finset.subset_univ t) (fun v _ hv => hz v hv)).trans hx.1.2
    have htotal : ∑ v ∈ t, x v • Pi.single v (1 : ℝ) = x := by
      ext v
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hv : v ∈ t
      · simp [hv]
      · simp [hv, hz v hv]
    have hcm := Finset.centerMass_mem_convexHull (R := ℝ) (w := x)
      (s := range fun v : t => Pi.single v.1 (1 : ℝ))
      (z := fun v => Pi.single v (1 : ℝ)) t (fun v _ => hx.1.1 v)
      (by rw [hsum]; exact zero_lt_one)
      (fun v hv => ⟨⟨v, hv⟩, rfl⟩)
    simpa only [Finset.centerMass, hsum, inv_one, one_smul, htotal] using hcm
  · rintro _ ⟨v, rfl⟩
    exact single_weights v.2
  · rw [hw]
    refine (convex_stdSimplex ℝ (Fin m)).inter (convex_iInter fun v => convex_iInter fun _ => ?_)
    exact (convex_singleton (0 : ℝ)).linear_preimage (LinearMap.proj v : (Fin m → ℝ) →ₗ[ℝ] ℝ)

private theorem cell_eq_image {m : ℕ} (p : Fin m → E2) (t : Finset (Fin m)) :
    cell p t = eval p '' weights t := by
  classical
  unfold cell
  rw [weights_eq, LinearMap.image_convexHull, ← Set.range_comp]
  have h (v : Fin m) : eval p (Pi.single v 1) = p v := by
    simp [Pi.single_apply, eq_comm, ite_smul]
  congr 1
  ext y
  simp [Function.comp_def, h]

private theorem closed_cell {m : ℕ} (p : Fin m → E2) (t : Finset (Fin m)) : IsClosed (cell p t) :=
  (t.finite_toSet.image p).isClosed_convexHull (𝕜 := ℝ)

private theorem affine_image {m : ℕ} {T : Finset (Finset (Fin m))} {t : Finset (Fin m)}
    (ht : t ∈ T) (p : Fin m → E2) :
    affineMap (T := T) p '' simplexSet t = cell p t := by
  rw [cell_eq_image]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, ⟨⟨x.2.1, x.2.2.1⟩, hx⟩, eval_apply p x.val⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1.1, hx.1.2, t, ht, hx.2⟩, hx.2, (eval_apply p x).symm⟩

private theorem affine_range {m : ℕ} {T : Finset (Finset (Fin m))} (p : Fin m → E2) :
    range (affineMap (T := T) p) = ⋃ t ∈ T, cell p t := by
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨t, ht, hs⟩ := x.2.2.2
    exact ⟨t, ht, affine_image ht p ▸ mem_image_of_mem _ hs⟩
  · rintro ⟨t, ht, hz⟩
    rw [← affine_image ht p] at hz
    obtain ⟨x, _, rfl⟩ := hz
    exact mem_range_self _

private theorem cell_image {m n : ℕ} (e : Fin m → Fin n) (p : Fin m → E2) (q : Fin n → E2)
    (he : ∀ v, q (e v) = p v) (t : Finset (Fin m)) :
    cell q (t.image e) = cell p t := by
  unfold cell
  congr 1
  ext y
  simp [Set.image_image, he]

private theorem vertex_mem_cell_iff {m : ℕ} {T : Finset (Finset (Fin m))}
    {p : Fin m → E2} (hp : Function.Injective (affineMap (T := T) p))
    {t s : Finset (Fin m)} (ht : t ∈ T) (hs : s ∈ T) {v : Fin m} (hv : v ∈ s) :
    p v ∈ cell p t ↔ v ∈ t := by
  classical
  have he : eval p (Pi.single v 1) = p v := by simp [Pi.single_apply, eq_comm, ite_smul]
  rw [cell_eq_image]
  constructor
  · rintro ⟨x, hx, heq⟩
    have hvw := single_weights hv
    let x₁ : GeomReal m T := ⟨x, hx.1.1, hx.1.2, t, ht, hx.2⟩
    let x₂ : GeomReal m T := ⟨_, hvw.1.1, hvw.1.2, s, hs, hvw.2⟩
    have heq' : affineMap p x₁ = affineMap p x₂ := by
      simpa only [x₁, x₂, ← eval_apply, he] using heq
    have hw : x = Pi.single v (1 : ℝ) := congrArg Subtype.val (hp heq')
    exact hx.2 v (by simp [hw])
  · intro h
    exact ⟨_, single_weights h, he⟩


private def rect (l r b u : ℝ) : Set E2 :=
  {z | (l ≤ z 0 ∧ z 0 ≤ r) ∧ (b ≤ z 1 ∧ z 1 ≤ u)}

private theorem closed_rect (l r b u : ℝ) : IsClosed (rect l r b u) := by
  have h0 := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0
  have h1 := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1
  exact ((isClosed_Icc (α := ℝ)).preimage h0).inter (isClosed_Icc.preimage h1)

private theorem weights_mono {m : ℕ} {s t : Finset (Fin m)} (h : s ⊆ t) :
    weights s ⊆ weights t := fun _ hx => ⟨hx.1, fun v hv => h (hx.2 v hv)⟩

private theorem unique_weights {m : ℕ} {p : Fin m → E2} {t : Finset (Fin m)} {x y : Fin m → ℝ}
    (ht : AffineIndependent ℝ (fun v : t => p v.val)) (hx : x ∈ weights t)
    (hy : y ∈ weights t) (h : eval p x = eval p y) : x = y := by
  have hzero {z : Fin m → ℝ} (hz : z ∈ weights t) (v : Fin m) (hv : v ∉ t) : z v = 0 :=
    not_not.mp (mt (hz.2 v) hv)
  have hsum {z : Fin m → ℝ} (hz : z ∈ weights t) : ∑ v : t, z v.val = 1 := by
    rw [Finset.sum_coe_sort]
    exact (Finset.sum_subset (Finset.subset_univ t) (fun v _ hv => hzero hz v hv)).trans hz.1.2
  have heval {z : Fin m → ℝ} (hz : z ∈ weights t) : ∑ v : t, z v.val • p v.val = eval p z := by
    rw [Finset.sum_coe_sort t (fun v => z v • p v), eval_apply]
    apply Finset.sum_subset (Finset.subset_univ t)
    intro v _ hv
    simp [hzero hz v hv]
  have heq := ht.eq_of_sum_eq_sum
    (s := Finset.univ) ((hsum hx).trans (hsum hy).symm)
    ((heval hx).trans (h.trans (heval hy).symm))
  funext v
  by_cases hv : v ∈ t
  · exact heq ⟨v, hv⟩ (Finset.mem_univ _)
  · rw [hzero hx v hv, hzero hy v hv]

private theorem affine_inj_of_faces {m : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    (hi : ∀ t ∈ T, AffineIndependent ℝ (fun v : t => p v.val))
    (hface : ∀ t ∈ T, ∀ s ∈ T, cell p t ∩ cell p s ⊆ cell p (t ∩ s)) :
    Function.Injective (affineMap (T := T) p) := by
  intro x y hxy
  obtain ⟨t, ht, hx⟩ := x.2.2.2
  obtain ⟨s, hs, hy⟩ := y.2.2.2
  have hxe : x.val ∈ weights t := ⟨⟨x.2.1, x.2.2.1⟩, hx⟩
  have hye : y.val ∈ weights s := ⟨⟨y.2.1, y.2.2.1⟩, hy⟩
  have he : eval p x.val = eval p y.val := by simpa only [eval_apply] using hxy
  have hz : eval p x.val ∈ cell p (t ∩ s) := hface t ht s hs (by
    rw [mem_inter_iff, cell_eq_image, cell_eq_image]
    refine ⟨mem_image_of_mem _ hxe, ?_⟩
    rw [he]
    exact mem_image_of_mem _ hye)
  rw [cell_eq_image] at hz
  obtain ⟨z, hz, hez⟩ := hz
  apply Subtype.ext
  exact (unique_weights (hi t ht) hxe (weights_mono Finset.inter_subset_left hz) hez.symm).trans
    (unique_weights (hi s hs) (weights_mono Finset.inter_subset_right hz) hye (hez.trans he))

private def rectFaces : Finset (Finset (Fin 4)) := {{0, 1, 3}, {0, 2, 3}}

private noncomputable def corners (l r b u : ℝ) : Fin 4 → E2 :=
  ![WithLp.toLp 2 ![l, b], WithLp.toLp 2 ![r, b],
    WithLp.toLp 2 ![l, u], WithLp.toLp 2 ![r, u]]

private theorem eval_corners (l r b u : ℝ) (w : Fin 4 → ℝ) (hw : ∑ i, w i = 1) :
    eval (corners l r b u) w 0 = l + (w 1 + w 3) * (r - l) ∧
      eval (corners l r b u) w 1 = b + (w 2 + w 3) * (u - b) := by
  rw [Fin.sum_univ_four] at hw
  constructor
  · simp [eval_apply, Fin.sum_univ_four, corners, PiLp.add_apply, PiLp.smul_apply]
    linear_combination l * hw
  · simp [eval_apply, Fin.sum_univ_four, corners, PiLp.add_apply, PiLp.smul_apply]
    linear_combination b * hw

private theorem rect_weights_side (w : GeomReal 4 rectFaces) : w.val 1 = 0 ∨ w.val 2 = 0 := by
  obtain ⟨t, ht, hsupport⟩ := w.2.2.2
  simp [rectFaces] at ht
  rcases ht with rfl | rfl
  · right
    by_contra hn
    have := hsupport 2 hn
    simp at this
  · left
    by_contra hn
    have := hsupport 1 hn
    simp at this

private theorem rect_min (w : GeomReal 4 rectFaces) : min (w.val 1 + w.val 3) (w.val 2 + w.val 3) = w.val 3 := by
  rcases rect_weights_side w with h | h
  · rw [h, zero_add, min_eq_left (by linarith [w.2.1 2])]
  · rw [h, zero_add, min_eq_right (by linarith [w.2.1 1])]

private theorem rect_mesh (l r b u : ℝ) (hlr : l < r) (hbu : b < u) :
    (∀ t ∈ rectFaces, t.card = 3) ∧ (∀ v : Fin 4, ∃ t ∈ rectFaces, v ∈ t) ∧
    Function.Injective (affineMap (T := rectFaces) (corners l r b u)) ∧
    range (affineMap (T := rectFaces) (corners l r b u)) = rect l r b u := by
  classical
  have hr : 0 < r - l := sub_pos.mpr hlr
  have hu : 0 < u - b := sub_pos.mpr hbu
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    simp [rectFaces] at ht
    rcases ht with rfl | rfl <;> decide +kernel
  · intro i
    fin_cases i
    · exact ⟨{0, 1, 3}, by simp [rectFaces], by simp⟩
    · exact ⟨{0, 1, 3}, by simp [rectFaces], by simp⟩
    · exact ⟨{0, 2, 3}, by simp [rectFaces], by simp⟩
    · exact ⟨{0, 1, 3}, by simp [rectFaces], by simp⟩
  · intro x y hxy
    have he : eval (corners l r b u) x.val = eval (corners l r b u) y.val := by
      simpa [eval_apply] using hxy
    obtain ⟨hx0, hx1⟩ := eval_corners l r b u x.val x.2.2.1
    obtain ⟨hy0, hy1⟩ := eval_corners l r b u y.val y.2.2.1
    rw [he, hy0] at hx0
    rw [he, hy1] at hx1
    have h0 : x.val 1 + x.val 3 = y.val 1 + y.val 3 := by
      apply mul_right_cancel₀ hr.ne'
      linarith only [hx0]
    have h1 : x.val 2 + x.val 3 = y.val 2 + y.val 3 := by
      apply mul_right_cancel₀ hu.ne'
      linarith only [hx1]
    have h3 : x.val 3 = y.val 3 := by rw [← rect_min x, h0, h1, rect_min y]
    have hxsum := x.2.2.1
    have hysum := y.2.2.1
    rw [Fin.sum_univ_four] at hxsum hysum
    apply Subtype.ext
    funext i
    fin_cases i
    · change x.val 0 = y.val 0
      linarith only [hxsum, hysum, h0, h1, h3]
    · change x.val 1 = y.val 1
      linarith only [h0, h3]
    · change x.val 2 = y.val 2
      linarith only [h1, h3]
    · exact h3
  · apply Subset.antisymm
    · rintro z ⟨w, rfl⟩
      obtain ⟨h0, h1⟩ := eval_corners l r b u w.val w.2.2.1
      simp only [eval_apply] at h0 h1
      have hs := w.2.2.1
      rw [Fin.sum_univ_four] at hs
      have hlow0 : 0 ≤ w.val 1 + w.val 3 := by linarith [w.2.1 1, w.2.1 3]
      have hlow1 : 0 ≤ w.val 2 + w.val 3 := by linarith [w.2.1 2, w.2.1 3]
      have hhigh0 : w.val 1 + w.val 3 ≤ 1 := by linarith [w.2.1 0, w.2.1 2]
      have hhigh1 : w.val 2 + w.val 3 ≤ 1 := by linarith [w.2.1 0, w.2.1 1]
      change (_ ≤ _ ∧ _ ≤ _) ∧ (_ ≤ _ ∧ _ ≤ _)
      constructor
      · rw [h0]
        constructor
        · linarith only [mul_nonneg hlow0 hr.le]
        · linarith only [mul_le_mul_of_nonneg_right hhigh0 hr.le]
      · rw [h1]
        constructor
        · linarith only [mul_nonneg hlow1 hu.le]
        · linarith only [mul_le_mul_of_nonneg_right hhigh1 hu.le]
    · intro z hz
      change (l ≤ z 0 ∧ z 0 ≤ r) ∧ (b ≤ z 1 ∧ z 1 ≤ u) at hz
      let x := (z 0 - l) / (r - l)
      let y := (z 1 - b) / (u - b)
      have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hz.1.1) hr.le
      have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr hz.2.1) hu.le
      have hx1 : x ≤ 1 := (div_le_one hr).mpr (by linarith [hz.1.2])
      have hy1 : y ≤ 1 := (div_le_one hu).mpr (by linarith [hz.2.2])
      let w : Fin 4 → ℝ := ![1 - max x y, x - min x y, y - min x y, min x y]
      have hwpos (i : Fin 4) : 0 ≤ w i := by
        fin_cases i
        · exact sub_nonneg.mpr (max_le_iff.mpr ⟨hx1, hy1⟩)
        · exact sub_nonneg.mpr (min_le_left _ _)
        · exact sub_nonneg.mpr (min_le_right _ _)
        · exact le_min hx0 hy0
      have hwsum : ∑ i, w i = 1 := by
        simp only [Fin.sum_univ_four]
        change 1 - max x y + (x - min x y) + (y - min x y) + min x y = 1
        rcases le_total x y with h | h
        · rw [max_eq_right h, min_eq_left h]
          ring
        · rw [max_eq_left h, min_eq_right h]
          ring
      have hwsupp : ∃ t ∈ rectFaces, ∀ i, w i ≠ 0 → i ∈ t := by
        rcases le_total x y with h | h
        · refine ⟨{0, 2, 3}, by simp [rectFaces], fun i hi => ?_⟩
          fin_cases i <;> simp_all [w]
        · refine ⟨{0, 1, 3}, by simp [rectFaces], fun i hi => ?_⟩
          fin_cases i <;> simp_all [w]
      refine ⟨⟨w, hwpos, hwsum, hwsupp⟩, ?_⟩
      change eval (corners l r b u) w = z
      obtain ⟨hc0, hc1⟩ := eval_corners l r b u w hwsum
      have hx : x * (r - l) = z 0 - l := div_mul_cancel₀ _ hr.ne'
      have hy : y * (u - b) = z 1 - b := div_mul_cancel₀ _ hu.ne'
      apply PiLp.ext
      intro i
      fin_cases i
      · change eval (corners l r b u) w 0 = z 0
        rw [hc0]
        change l + (x - min x y + min x y) * (r - l) = z 0
        rw [sub_add_cancel, hx]
        ring
      · change eval (corners l r b u) w 1 = z 1
        rw [hc1]
        change b + (y - min x y + min x y) * (u - b) = z 1
        rw [sub_add_cancel, hy]
        ring

private theorem sum_pull {m n : ℕ} {G : Type} [AddCommMonoid G]
    {e : Fin m → Fin n} (he : Function.Injective e) (f : Fin n → G)
    (hf : ∀ v, v ∉ range e → f v = 0) :
    ∑ v, f (e v) = ∑ v, f v := by
  have hsum : (∑ v ∈ Finset.univ.image e, f v) = ∑ v, f (e v) :=
    Finset.sum_image (fun _ _ _ _ h => he h)
  rw [← hsum]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  apply hf
  rintro ⟨w, rfl⟩
  exact hv (Finset.mem_image_of_mem _ (Finset.mem_univ _))

private theorem pull_face {m n : ℕ} {T : Finset (Finset (Fin m))} {S : Finset (Finset (Fin n))}
    (e : Fin m → Fin n) (he : Function.Injective e) (p : Fin m → E2) (q : Fin n → E2)
    (hq : ∀ v, q (e v) = p v) (t : Finset (Fin m)) (ht : t ∈ T)
    (x : GeomReal n S) (hx : ∀ v, x.val v ≠ 0 → v ∈ t.image e) :
    ∃ y : GeomReal m T, (∀ v, y.val v = x.val (e v)) ∧ affineMap p y = affineMap q x := by
  have hz (v : Fin n) (hv : v ∉ range e) : x.val v = 0 := by
    by_contra hn
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (hx v hn)
    exact hv ⟨w, hw⟩
  have hsupport (v : Fin m) (hv : x.val (e v) ≠ 0) : v ∈ t := by
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (hx (e v) hv)
    exact he heq ▸ hw
  let y : GeomReal m T := ⟨fun v => x.val (e v), fun v => x.2.1 (e v),
    (sum_pull he x.val hz).trans x.2.2.1, t, ht, hsupport⟩
  refine ⟨y, fun _ => rfl, ?_⟩
  change (∑ v, x.val (e v) • p v) = ∑ v, x.val v • q v
  simp only [← hq]
  exact sum_pull he (fun v => x.val v • q v) fun v hv => by simp [hz v hv]

private theorem equal_if_same_side {m n : ℕ} {T : Finset (Finset (Fin m))} {S : Finset (Finset (Fin n))}
    (e : Fin m → Fin n) (he : Function.Injective e) (p : Fin m → E2) (q : Fin n → E2)
    (hq : ∀ v, q (e v) = p v) (hp : Function.Injective (affineMap (T := T) p))
    {t u : Finset (Fin m)} (ht : t ∈ T) (hu : u ∈ T)
    {x y : GeomReal n S} (hx : ∀ v, x.val v ≠ 0 → v ∈ t.image e)
    (hy : ∀ v, y.val v ≠ 0 → v ∈ u.image e) (hxy : affineMap q x = affineMap q y) :
    x = y := by
  obtain ⟨x', hx', heq⟩ := pull_face e he p q hq t ht x hx
  obtain ⟨y', hy', heq'⟩ := pull_face e he p q hq u hu y hy
  have h : x' = y' := hp (heq.trans (hxy.trans heq'.symm))
  apply Subtype.ext
  funext v
  by_cases hv : v ∈ range e
  · obtain ⟨w, rfl⟩ := hv
    rw [← hx', ← hy', h]
  · have fo (w : Finset (Fin m)) (a : GeomReal n S)
        (ha : ∀ z, a.val z ≠ 0 → z ∈ w.image e) : a.val v = 0 := by
      by_contra hn
      obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (ha v hn)
      exact hv ⟨z, hz⟩
    rw [fo t x hx, fo u y hy]

private theorem glue_separate {m n : ℕ} {T : Finset (Finset (Fin m))}
    {U : Finset (Finset (Fin n))} (p : Fin m → E2) (r : Fin n → E2)
    (hT : ∀ t ∈ T, t.card = 3) (hU : ∀ u ∈ U, u.card = 3)
    (htused : ∀ v, ∃ t ∈ T, v ∈ t) (huused : ∀ v, ∃ u ∈ U, v ∈ u)
    (hp : Function.Injective (affineMap (T := T) p))
    (hr : Function.Injective (affineMap (T := U) r))
    (hd : Disjoint (range (affineMap (T := T) p)) (range (affineMap (T := U) r))) :
    ∃ (S : Finset (Finset (Fin (m + n)))) (q : Fin (m + n) → E2),
      (∀ t ∈ S, t.card = 3) ∧ (∀ v, ∃ t ∈ S, v ∈ t) ∧
      (∀ v, q (Fin.castAdd n v) = p v) ∧
      (∀ v, q (Fin.natAdd m v) = r v) ∧
      Function.Injective (affineMap (T := S) q) ∧
      range (affineMap (T := S) q) = range (affineMap (T := T) p) ∪ range (affineMap (T := U) r) ∧
      ∀ t ∈ T, t.image (Fin.castAdd n) ∈ S := by
  classical
  let S := T.image (fun t => t.image (Fin.castAdd n)) ∪ U.image (fun u => u.image (Fin.natAdd m))
  let q : Fin (m + n) → E2 := Fin.addCases p r
  have hL (v : Fin m) : q (Fin.castAdd n v) = p v := by simp [q]
  have hR (v : Fin n) : q (Fin.natAdd m v) = r v := by simp [q]
  have hiL : Function.Injective (Fin.castAdd n : Fin m → Fin (m + n)) :=
    Fin.castLE_injective _
  have hiR : Function.Injective (Fin.natAdd m : Fin n → Fin (m + n)) := Fin.natAdd_injective n m
  have hs (t : Finset (Fin (m + n))) : t ∈ S ↔
      (∃ a ∈ T, a.image (Fin.castAdd n) = t) ∨ (∃ b ∈ U, b.image (Fin.natAdd m) = t) := by
    simp [S]
  refine ⟨S, q, ?_, ?_, hL, hR, ?_, ?_, fun t ht => (hs _).mpr (Or.inl ⟨t, ht, rfl⟩)⟩
  · intro t ht
    rcases (hs _).mp ht with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [Finset.card_image_of_injective _ hiL, hT a ha]
    · rw [Finset.card_image_of_injective _ hiR, hU b hb]
  · intro v
    refine Fin.addCases (m := m) (n := n) (motive := fun v => ∃ t ∈ S, v ∈ t) ?_ ?_ v
    · intro i
      obtain ⟨a, ha, hi⟩ := htused i
      exact ⟨_, (hs _).mpr (Or.inl ⟨a, ha, rfl⟩), Finset.mem_image_of_mem _ hi⟩
    · intro i
      obtain ⟨b, hb, hi⟩ := huused i
      exact ⟨_, (hs _).mpr (Or.inr ⟨b, hb, rfl⟩), Finset.mem_image_of_mem _ hi⟩
  · intro x y hxy
    obtain ⟨t, ht, hxt⟩ := x.2.2.2
    obtain ⟨u, hu, hyu⟩ := y.2.2.2
    rcases (hs _).mp ht with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rcases (hs _).mp hu with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · exact equal_if_same_side _ hiL p q hL hp ha hb hxt hyu hxy
      · obtain ⟨x', _, hx'⟩ := pull_face _ hiL p q hL a ha x hxt
        obtain ⟨y', _, hy'⟩ := pull_face _ hiR r q hR b hb y hyu
        have h : affineMap p x' = affineMap r y' := hx'.trans (hxy.trans hy'.symm)
        exact (Set.disjoint_left.mp hd (mem_range_self x') ⟨y', h.symm⟩).elim
    · rcases (hs _).mp hu with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · obtain ⟨x', _, hx'⟩ := pull_face _ hiR r q hR a ha x hxt
        obtain ⟨y', _, hy'⟩ := pull_face _ hiL p q hL b hb y hyu
        have h : affineMap r x' = affineMap p y' := hx'.trans (hxy.trans hy'.symm)
        exact (Set.disjoint_left.mp hd (mem_range_self y') ⟨x', h⟩).elim
      · exact equal_if_same_side _ hiR r q hR hr ha hb hxt hyu hxy
  · simp only [affine_range]
    ext z
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨t, ht, hz⟩
      rcases (hs _).mp ht with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact Or.inl ⟨a, ha, cell_image _ p q hL a ▸ hz⟩
      · exact Or.inr ⟨b, hb, cell_image _ r q hR b ▸ hz⟩
    · rintro (⟨a, ha, hz⟩ | ⟨b, hb, hz⟩)
      · exact ⟨_, (hs _).mpr (Or.inl ⟨a, ha, rfl⟩), (cell_image _ p q hL a).symm ▸ hz⟩
      · exact ⟨_, (hs _).mpr (Or.inr ⟨b, hb, rfl⟩), (cell_image _ r q hR b).symm ▸ hz⟩

/-- A mesh for one rectangle added to an old mesh. Each old face contains a new face. -/
private def BoxExtension {m : ℕ} (T : Finset (Finset (Fin m))) (p : Fin m → E2) (B : Set E2) : Prop :=
  ∃ (n : ℕ) (h : m ≤ n) (S : Finset (Finset (Fin n))) (q : Fin n → E2),
    (∀ t ∈ S, t.card = 3) ∧ (∀ v, ∃ t ∈ S, v ∈ t) ∧
    (∀ v, q (Fin.castLE h v) = p v) ∧ Function.Injective (affineMap (T := S) q) ∧
    range (affineMap (T := S) q) = range (affineMap (T := T) p) ∪ B ∧
    (∀ v : Fin n, m ≤ v.val → q v ∈ B) ∧
    ∀ t ∈ T, ∃ u ∈ S, cell q u ⊆ cell p t

/-- Add a single rectangle which meets the old carrier and has points outside it. -/
def H1 : Prop :=
  ∀ (m : ℕ) (T : Finset (Finset (Fin m))) (p : Fin m → E2) (l r b u : ℝ),
    (∀ t ∈ T, t.card = 3) → (∀ v, ∃ t ∈ T, v ∈ t) →
    Function.Injective (affineMap (T := T) p) → l < r → b < u →
    (range (affineMap (T := T) p) ∩ rect l r b u).Nonempty →
    ¬ rect l r b u ⊆ range (affineMap (T := T) p) →
    ∃ (n : ℕ) (h : m ≤ n) (S : Finset (Finset (Fin n))) (q : Fin n → E2),
      (∀ s ∈ S, s.card = 3) ∧ (∀ v, ∃ s ∈ S, v ∈ s) ∧
      (∀ v, q (Fin.castLE h v) = p v) ∧
      (∀ s ∈ S, AffineIndependent ℝ (fun v : s => q v.val)) ∧
      (∀ s ∈ S, ∀ t ∈ S, cell q s ∩ cell q t ⊆ cell q (s ∩ t)) ∧
      (⋃ s ∈ S, cell q s) = (⋃ t ∈ T, cell p t) ∪ rect l r b u ∧
      (∀ v : Fin n, m ≤ v.val → q v ∈ rect l r b u) ∧
      ∀ t ∈ T, ∃ s ∈ S, cell q s ⊆ cell p t

/-- Each vertex weight lies in the closure of the strictly positive weights on its face. -/
def H2 : Prop :=
  ∀ (m : ℕ) (t : Finset (Fin m)) (v : Fin m), v ∈ t →
    Pi.single v (1 : ℝ) ∈ closure
      {x | (x ∈ stdSimplex ℝ (Fin m) ∧ ∀ w, x w ≠ 0 → w ∈ t) ∧ ∀ w ∈ t, 0 < x w}

section

private theorem extend_box (hbox : H1) (m : ℕ) (T : Finset (Finset (Fin m))) (p : Fin m → E2)
    (l r b u : ℝ) (hT : ∀ t ∈ T, t.card = 3) (hused : ∀ v, ∃ t ∈ T, v ∈ t)
    (hp : Function.Injective (affineMap (T := T) p)) (hlr : l < r) (hbu : b < u) :
    BoxExtension T p (rect l r b u) := by
  classical
  by_cases hsub : rect l r b u ⊆ range (affineMap (T := T) p)
  · refine ⟨m, le_rfl, T, p, hT, hused, fun _ => rfl, hp, (union_eq_left.mpr hsub).symm,
      fun v hv => (Nat.not_le_of_gt v.isLt hv).elim, fun t ht => ⟨t, ht, Subset.rfl⟩⟩
  by_cases hd : Disjoint (range (affineMap (T := T) p)) (rect l r b u)
  · obtain ⟨hR, hRu, hRi, hRr⟩ := rect_mesh l r b u hlr hbu
    obtain ⟨S, q, hS, hSu, hL, hRq, hqi, hqr, hkeep⟩ :=
      glue_separate p (corners l r b u) hT hR hused hRu hp hRi (hRr.symm ▸ hd)
    refine ⟨m + 4, Nat.le_add_right _ _, S, q, hS, hSu, hL, hqi, hRr ▸ hqr, ?_, ?_⟩
    · intro v
      refine Fin.addCases (m := m) (n := 4)
        (motive := fun v => m ≤ v.val → q v ∈ rect l r b u) ?_ ?_ v
      · intro i hi
        exact (Nat.not_le_of_gt i.isLt hi).elim
      · intro i _
        rw [hRq, ← hRr, affine_range]
        obtain ⟨t, ht, hi⟩ := hRu i
        exact mem_iUnion₂.mpr ⟨t, ht, (vertex_mem_cell_iff hRi ht ht hi).mpr hi⟩
    · intro t ht
      exact ⟨_, hkeep t ht, (cell_image _ p q hL t).le⟩
  · obtain ⟨n, h, S, q, hc, hu, hq, hi, hf, hr, hn, ht⟩ :=
      hbox m T p l r b u hT hused hp hlr hbu (not_disjoint_iff_nonempty_inter.mp hd) hsub
    refine ⟨n, h, S, q, hc, hu, hq, affine_inj_of_faces hi hf, ?_, hn, ht⟩
    simpa only [affine_range] using hr

/-- A closed added set disjoint from a fixed star cannot introduce a new face at its vertex. -/
private theorem fixed_star (hdense : H2) {m n : ℕ} {T : Finset (Finset (Fin m))}
    {S : Finset (Finset (Fin n))} {p : Fin m → E2} {q : Fin n → E2}
    {F : Finset (Finset (Fin m))} {B : Set E2} (h : m ≤ n)
    (hT : ∀ t ∈ T, t.card = 3) (hS : ∀ s ∈ S, s.card = 3)
    (hused : ∀ v, ∃ t ∈ T, v ∈ t) (hp : Function.Injective (affineMap (T := T) p))
    (hq : ∀ v, q (Fin.castLE h v) = p v) (hi : Function.Injective (affineMap (T := S) q))
    (hr : range (affineMap (T := S) q) = range (affineMap (T := T) p) ∪ B)
    (hc : IsClosed B) (hdisj : ∀ t ∈ F, Disjoint (cell p t) B)
    (hkeep : ∀ t ∈ F, t.image (Fin.castLE h) ∈ S) :
    ∀ v : Fin m, (∀ t ∈ T, v ∈ t → t ∈ F) →
      ∀ s ∈ S, Fin.castLE h v ∈ s → ∃ t ∈ F, s = t.image (Fin.castLE h) := by
  classical
  intro v hstar s hs hvs
  by_contra hnone
  let bad : Set E2 := (⋃ t ∈ T \ F, cell p t) ∪ B
  have hclosed : IsClosed bad := (isClosed_biUnion_finset fun t _ => closed_cell p t).union hc
  have havoid : p v ∉ bad := by
    obtain ⟨t, ht, hv⟩ := hused v
    intro hz
    rcases hz with hz | hz
    · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz
      obtain ⟨huT, huF⟩ := Finset.mem_sdiff.mp hu
      exact huF (hstar u huT ((vertex_mem_cell_iff hp huT ht hv).mp hzu))
    · exact Set.disjoint_left.mp (hdisj t (hstar t ht hv))
        ((vertex_mem_cell_iff hp ht ht hv).mpr hv) hz
  have hre : eval q '' positiveWeights s ⊆ bad := by
    rintro _ ⟨x, hx, rfl⟩
    have hxS : eval q x ∈ range (affineMap (T := S) q) := by
      rw [affine_range]
      refine mem_iUnion₂.mpr ⟨s, hs, ?_⟩
      rw [cell_eq_image]
      exact mem_image_of_mem _ hx.1
    rw [hr, affine_range] at hxS
    rcases hxS with hxT | hxB
    · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxT
      by_cases htF : t ∈ F
      · let t' := t.image (Fin.castLE h)
        have ht' : t' ∈ S := hkeep t htF
        have hxt' : eval q x ∈ cell q t' := (cell_image (Fin.castLE h) p q hq t).symm ▸ hxt
        rw [cell_eq_image] at hxt'
        obtain ⟨y, hy, heq⟩ := hxt'
        let a : GeomReal n S := ⟨x, hx.1.1.1, hx.1.1.2, s, hs, hx.1.2⟩
        let b : GeomReal n S := ⟨y, hy.1.1, hy.1.2, t', ht', hy.2⟩
        have hab : affineMap q b = affineMap q a := by
          simpa only [a, b, eval_apply] using heq
        have hyx : y = x := congrArg Subtype.val (hi hab)
        have hsub : s ⊆ t' := fun w hw => hy.2 w (by rw [hyx]; exact (hx.2 w hw).ne')
        have heqt : s = t' := Finset.eq_of_subset_of_card_le hsub (by
          rw [hS s hs]
          simpa [t', Finset.card_image_of_injective _ (Fin.castLE_injective h)] using (hT t ht).le)
        exact (hnone ⟨t, htF, heqt⟩).elim
      · exact Or.inl (mem_iUnion₂.mpr ⟨t, Finset.mem_sdiff.mpr ⟨ht, htF⟩, hxt⟩)
    · exact Or.inr hxB
  have hcl : eval q (Pi.single (Fin.castLE h v) 1) ∈ closure (eval q '' positiveWeights s) :=
    image_closure_subset_closure_image (eval q).continuous_of_finiteDimensional
      (mem_image_of_mem _ (hdense n s _ hvs))
  have hev : eval q (Pi.single (Fin.castLE h v) 1) = p v := by
    simpa [Pi.single_apply, eq_comm, ite_smul] using hq v
  rw [hev] at hcl
  exact havoid (closure_minimal hre hclosed hcl)

private abbrev Side (k : ℕ) := Fin k × Bool

private def boxAt {k : ℕ} (a b : Side k → ℝ) (i : Fin k) : Set E2 :=
  rect (a (i, false)) (a (i, true)) (b (i, false)) (b (i, true))

private def covered {k : ℕ} (a b : Side k → ℝ) (s : Finset (Fin k)) : Set E2 :=
  ⋃ i ∈ s, boxAt a b i

private theorem covered_insert {k : ℕ} (a b : Side k → ℝ) (i : Fin k) (s : Finset (Fin k))
    [DecidableEq (Fin k)] :
    covered a b (insert i s) = covered a b s ∪ boxAt a b i := by
  ext z
  simp only [covered, mem_iUnion, mem_union, Finset.mem_insert]
  constructor
  · rintro ⟨j, rfl | hj, hz⟩
    · exact Or.inr hz
    · exact Or.inl ⟨j, hj, hz⟩
  · rintro (⟨j, hj, hz⟩ | hz)
    · exact ⟨j, Or.inr hj, hz⟩
    · exact ⟨i, Or.inl rfl, hz⟩

/-- Add a finite family of rectangles while retaining each disjoint fixed face. -/
private theorem add_boxes (hbox : H1) {m k : ℕ} {T : Finset (Finset (Fin m))} {p : Fin m → E2}
    {F : Finset (Finset (Fin m))} (a b : Side k → ℝ)
    (hT : ∀ t ∈ T, t.card = 3) (hused : ∀ v, ∃ t ∈ T, v ∈ t)
    (hp : Function.Injective (affineMap (T := T) p)) (hF : F ⊆ T)
    (hord : ∀ i, a (i, false) < a (i, true) ∧ b (i, false) < b (i, true))
    (hdisj : ∀ t ∈ F, Disjoint (cell p t) (covered a b Finset.univ)) :
    ∀ s : Finset (Fin k),
    ∃ (n : ℕ) (h : m ≤ n) (S : Finset (Finset (Fin n))) (q : Fin n → E2),
      (∀ t ∈ S, t.card = 3) ∧ (∀ v, ∃ t ∈ S, v ∈ t) ∧
      (∀ v, q (Fin.castLE h v) = p v) ∧ Function.Injective (affineMap (T := S) q) ∧
      range (affineMap (T := S) q) = range (affineMap (T := T) p) ∪ covered a b s ∧
      (∀ v : Fin n, m ≤ v.val → q v ∈ covered a b s) ∧
      ∀ t ∈ F, t.image (Fin.castLE h) ∈ S := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨m, le_rfl, T, p, hT, hused, fun v => rfl, hp, ?_, ?_, ?_⟩
    · simp [covered]
    · intro v hv
      exact (Nat.not_le_of_gt v.isLt hv).elim
    · intro t ht
      simpa using hF ht
  | insert i s hi ih =>
    obtain ⟨n, h, S, q, hS, hSu, hq, hqi, hqr, hqn, hqkeep⟩ := ih
    obtain ⟨n', h', S', q', hS', hSu', hq', hqi', hqr', hqn', hqkeep'⟩ :=
      extend_box hbox n S q _ _ _ _ hS hSu hqi (hord i).1 (hord i).2
    let hh := h.trans h'
    have hcast (v : Fin m) : Fin.castLE h' (Fin.castLE h v) = Fin.castLE hh v := rfl
    refine ⟨n', hh, S', q', hS', hSu', fun v => ?_, hqi', ?_, ?_, ?_⟩
    · rw [← hcast v, hq', hq]
    · rw [hqr', hqr, covered_insert, union_assoc]
      rfl
    · intro v hv
      rw [covered_insert]
      by_cases hn : n ≤ v.val
      · exact Or.inr (hqn' v hn)
      · let w : Fin n := ⟨v.val, Nat.lt_of_not_ge hn⟩
        have hw : Fin.castLE h' w = v := Fin.ext rfl
        rw [← hw, hq']
        exact Or.inl (hqn w hv)
    · intro t ht
      have hsub : boxAt a b i ⊆ covered a b Finset.univ :=
        fun z hz => mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hz⟩
      have hd : Disjoint (cell q (t.image (Fin.castLE h))) (boxAt a b i) := by
        rw [cell_image (Fin.castLE h) p q hq]
        exact (hdisj t ht).mono_right hsub
      obtain ⟨u, hu, husub⟩ := hqkeep' _ (hqkeep t ht)
      have hsub' : u ⊆ (t.image (Fin.castLE h)).image (Fin.castLE h') := by
        intro z hz
        have hzu : q' z ∈ cell q' u :=
          subset_convexHull ℝ _ ⟨z, hz, rfl⟩
        have hzq := husub hzu
        have hzlt : z.val < n := by
          by_contra! hzn
          exact Set.disjoint_left.mp hd hzq (hqn' z hzn)
        let w : Fin n := ⟨z.val, hzlt⟩
        have hwz : Fin.castLE h' w = z := Fin.ext rfl
        have hwq : q w ∈ cell q (t.image (Fin.castLE h)) := by
          rw [← hq' w, hwz]
          exact hzq
        obtain ⟨f, hf, hwf⟩ := hSu w
        have hw := (vertex_mem_cell_iff hqi (hqkeep t ht) hf hwf).mp hwq
        rw [← hwz]
        exact Finset.mem_image_of_mem _ hw
      rw [Finset.image_image] at hsub'
      have hsub'' : u ⊆ t.image (Fin.castLE hh) := hsub'
      have heq : u = t.image (Fin.castLE hh) := Finset.eq_of_subset_of_card_le hsub'' (by
        rw [hS' u hu, Finset.card_image_of_injective _ (Fin.castLE_injective hh), hT t (hF ht)])
      exact heq ▸ hu

private theorem boxes_preserving_fixed_faces (hbox : H1) (hdense : H2)
    (m : ℕ) (T : Finset (Finset (Fin m))) (p : Fin m → E2)
    (F : Finset (Finset (Fin m))) (k : ℕ) (a b : Side k → ℝ)
    (hT : ∀ t ∈ T, t.card = 3) (hused : ∀ v, ∃ t ∈ T, v ∈ t)
    (hp : Function.Injective (affineMap (T := T) p)) (hF : F ⊆ T)
    (hord : ∀ i, a (i, false) < a (i, true) ∧ b (i, false) < b (i, true))
    (hdisj : ∀ t ∈ F, Disjoint (affineMap (T := T) p '' simplexSet t) (⋃ i, boxAt a b i)) :
    ∃ (n : ℕ) (h : m ≤ n) (S : Finset (Finset (Fin n))) (q : Fin n → E2),
      (∀ t ∈ S, t.card = 3) ∧ (∀ v, ∃ t ∈ S, v ∈ t) ∧
      (∀ v, q (Fin.castLE h v) = p v) ∧ Function.Injective (affineMap (T := S) q) ∧
      range (affineMap (T := S) q) = range (affineMap (T := T) p) ∪ (⋃ i, boxAt a b i) ∧
      (∀ v : Fin n, m ≤ v.val → q v ∈ ⋃ i, boxAt a b i) ∧
      (∀ t ∈ F, t.image (Fin.castLE h) ∈ S) ∧
      (∀ v : Fin m, (∀ t ∈ T, v ∈ t → t ∈ F) →
        ∀ s ∈ S, Fin.castLE h v ∈ s → ∃ t ∈ F, s = t.image (Fin.castLE h)) := by
  classical
  have hcov : covered a b Finset.univ = ⋃ i, boxAt a b i := by simp [covered]
  have hd (t : Finset (Fin m)) (ht : t ∈ F) : Disjoint (cell p t) (⋃ i, boxAt a b i) := by
    rw [← affine_image (hF ht) p]
    exact hdisj t ht
  obtain ⟨n, h, S, q, hc, hu, hq, hi, hr, hn, hk⟩ :=
    add_boxes hbox a b hT hused hp hF hord (fun t ht => hcov.symm ▸ hd t ht) Finset.univ
  rw [hcov] at hr hn
  have hb : IsClosed (⋃ i, boxAt a b i) :=
    isClosed_iUnion_of_finite fun _ => closed_rect _ _ _ _
  exact ⟨n, h, S, q, hc, hu, hq, hi, hr, hn, hk,
    fixed_star hdense h hT hc hused hp hq hi hr hb hd hk⟩

end

theorem main : H1 → H2 → OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2
  exact boxes_preserving_fixed_faces h1 h2

end OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
