import OMAReductions.R_oeis_a290653_R1_H2_R1

/-!
# Lower bound for perfect equilateral triangle dissections

Corner, boundary, and edge coverage force at least seven upright and four
inverted tiles. At equality, consider whether the largest two corners fill
their common outer side. If all sides have gaps, the upright levels on
different axes force incompatible full-edge matches. On a filled side,
the junction forces an interior upright. There are at most two such tiles,
and the possible boundary gap owners and inverted widths contradict
either coverage or the prohibition on translated copies.
-/

section
open Set OMA.S_oeis_a290653
namespace TriangleLower

private theorem affine_weighted (f : Plane →ᵃ[ℝ] ℝ) (x y : Plane) {a b : ℝ}
    (h : a + b = 1) : f (a • x + b • y) = a * f x + b * f y := by
  have he := f.apply_lineMap x y b
  simpa [AffineMap.lineMap_apply_module, show 1 - b = a by linarith] using he

/-- A supporting line meeting the generators only at a specified point meets their hull there too. -/
theorem supporting_point (f : Plane →ᵃ[ℝ] ℝ) (w : Fin 3 → Plane) (p : Plane)
    (h : ∀ i, 0 ≤ f (w i) ∧ (f (w i) = 0 → w i = p)) :
    ∀ x ∈ convexHull ℝ (range w), f x = 0 → x = p := by
  let C : Set Plane := {x | 0 ≤ f x ∧ (f x = 0 → x = p)}
  have hc : Convex ℝ C := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy a b ha hb hab
    change 0 ≤ f x ∧ _ at hx
    change 0 ≤ f y ∧ _ at hy
    change 0 ≤ f (a • x + b • y) ∧ _
    have he := affine_weighted f x y hab
    refine ⟨by rw [he]; exact add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1), ?_⟩
    intro hz
    have hx0 : f x = 0 := by
      by_contra! nh
      have hp := mul_pos ha (lt_of_le_of_ne hx.1 (Ne.symm nh))
      nlinarith [mul_nonneg hb.le hy.1]
    have hy0 : f y = 0 := by
      by_contra! nh
      have hp := mul_pos hb (lt_of_le_of_ne hy.1 (Ne.symm nh))
      nlinarith [mul_nonneg ha.le hx.1]
    rw [hx.2 hx0, hy.2 hy0, ← add_smul, hab, one_smul]
  have hh : convexHull ℝ (range w) ⊆ C := convexHull_min (by rintro _ ⟨i,rfl⟩; exact h i) hc
  exact fun x hx => (hh hx).2

/-- Two distinct points of contact with a supporting line force two generating vertices onto it. -/
theorem two_generators_on_face (f : Plane →ᵃ[ℝ] ℝ) (w : Fin 3 → Plane)
    (h : ∀ i, 0 ≤ f (w i)) {x y : Plane} (hx : x ∈ convexHull ℝ (range w))
    (hy : y ∈ convexHull ℝ (range w)) (hfx : f x = 0) (hfy : f y = 0) (hxy : x ≠ y) :
    ∃ i j, i ≠ j ∧ f (w i) = 0 ∧ f (w j) = 0 := by
  by_contra! hs
  by_cases he : ∃ i, f (w i) = 0
  · obtain ⟨i, hi⟩ := he
    have hun (j) (hj : f (w j) = 0) : w j = w i := by
      by_contra! hne
      exact hs i j (fun heq => hne (heq ▸ rfl)) hi hj
    have hh := supporting_point f w (w i) (fun j => ⟨h j, hun j⟩)
    exact hxy ((hh x hx hfx).trans (hh y hy hfy).symm)
  · have hh := supporting_point f w (w 0) (fun j => ⟨h j, fun hj => (he ⟨j,hj⟩).elim⟩)
    exact hxy ((hh x hx hfx).trans (hh y hy hfy).symm)

/-- Two nontrivial side-contacts with a triangle force a vertex at the intersection of their lines. -/
theorem common_vertex_of_two_contacts (w : Fin 3 → Plane) (f g : Plane →ᵃ[ℝ] ℝ)
    (hf : ∀ i, 0 ≤ f (w i)) (hg : ∀ i, 0 ≤ g (w i))
    (cf : ∃ x ∈ convexHull ℝ (range w), ∃ y ∈ convexHull ℝ (range w),
      f x = 0 ∧ f y = 0 ∧ x ≠ y)
    (cg : ∃ x ∈ convexHull ℝ (range w), ∃ y ∈ convexHull ℝ (range w),
      g x = 0 ∧ g y = 0 ∧ x ≠ y) :
    ∃ i : Fin 3, f (w i) = 0 ∧ g (w i) = 0 := by
  obtain ⟨x,hx,y,hy,hfx,hfy,hxy⟩ := cf
  obtain ⟨x',hx',y',hy',hgx,hgy,hxy'⟩ := cg
  obtain ⟨i,j,hij,hi,hj⟩ := two_generators_on_face f w hf hx hy hfx hfy hxy
  obtain ⟨u,v,huv,hu,hv⟩ := two_generators_on_face g w hg hx' hy' hgx hgy hxy'
  have h : i = u ∨ i = v ∨ j = u ∨ j = v := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨i,hi,hu⟩
  · exact ⟨i,hi,hv⟩
  · exact ⟨j,hj,hu⟩
  · exact ⟨j,hj,hv⟩
end TriangleLower
end

section
open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

private theorem coord_hom (b : AffineBasis (Fin 3) ℝ Plane) (i j : Fin 3) (r : ℝ) (p : Plane) :
    b.coord j (homothety (b i) r p) =
      (1-r) * (if j = i then 1 else 0) + r * b.coord j p := by
  rw [homothety_eq_lineMap, apply_lineMap, lineMap_apply_ring, b.coord_apply]

theorem corner_lower (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3)
    {t : ℝ} (ht : 0 ≤ t) {p : Plane}
    (hp : p ∈ homothety (b i) t '' convexHull ℝ (range b)) :
    1 - t ≤ b.coord i p := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [b.convexHull_eq_nonneg_coord] at hx
  simpa [coord_hom] using (le_add_of_nonneg_right (mul_nonneg ht (hx i)) :
    1 - t ≤ 1 - t + t * b.coord i x)

theorem corner_interior (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3)
    {t : ℝ} (ht : 0 < t) {p : Plane}
    (hp : ∀ j, (if j = i then 1 - t else 0) < b.coord j p) :
    p ∈ interior (homothety (b i) t '' convexHull ℝ (range b)) := by
  apply (homothety_isOpenMap (b i) t ht.ne').image_interior_subset
  refine ⟨homothety (b i) t⁻¹ p, ?_, ?_⟩
  · rw [b.interior_convexHull]
    intro j
    rw [coord_hom]
    have h := hp j
    by_cases hj : j = i
    · simp [hj] at h ⊢
      rw [inv_mul_eq_div]
      apply (mul_lt_mul_iff_of_pos_right ht).mp
      field_simp
      linarith
    · simpa [hj, ht] using mul_pos (inv_pos.mpr ht) (by simpa [hj] using h)
  · simp [← homothety_mul_apply, ht.ne']

theorem corner_pair (b : AffineBasis (Fin 3) ℝ Plane) (i j : Fin 3) (_hij : i ≠ j)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (ha' : a ≤ 1) (hc' : c ≤ 1)
    (hd : Disjoint (interior (homothety (b i) a '' convexHull ℝ (range b)))
      (interior (homothety (b j) c '' convexHull ℝ (range b)))) : a + c ≤ 1 := by
  by_contra! hn
  let g := (a+c-1)/3
  have hg : 0 < g := by dsimp [g]; linarith
  let w (k : Fin 3) := g + (if k = i then 1-a else 0) + (if k = j then 1-c else 0)
  have hw : ∑ k, w k = 1 := by
    simp [w, Finset.sum_add_distrib, g]
    ring
  let p := Finset.univ.affineCombination ℝ b w
  have eqw (k : Fin 3) : b.coord k p = w k :=
    b.coord_apply_combination_of_mem (Finset.mem_univ _) hw
  apply (Set.disjoint_left.mp hd) (a := p)
  · apply corner_interior b i ha
    intro k
    rw [eqw]
    dsimp [w]
    split_ifs <;> linarith
  · apply corner_interior b j hc
    intro k
    rw [eqw]
    dsimp [w]
    split_ifs <;> linarith

/-- The three corner homotheties of a nondegenerate planar triangle cannot form a dissection. -/
theorem three_corners_impossible (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (h1 : ∀ i, t i ≤ 1)
    (cov : convexHull ℝ (range b) ⊆ ⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint
      (interior (homothety (b i) (t i) '' convexHull ℝ (range b)))
      (interior (homothety (b j) (t j) '' convexHull ℝ (range b)))) : False := by
  have pair (i j : Fin 3) (h : i ≠ j) : t i + t j ≤ 1 :=
    corner_pair b i j h (ht i) (ht j) (h1 i) (h1 j) (dis i j h)
  have ab := pair 0 1 (by decide)
  have bc := pair 1 2 (by decide)
  have ca := pair 2 0 (by decide)
  let total := ∑ k, (1 - t k)
  have htotal : 1 < total := by dsimp [total]; rw [Fin.sum_univ_three]; linarith
  have small (i : Fin 3) : t i < 1 := by
    fin_cases i <;> dsimp <;> linarith [ht 0, ht 1, ht 2]
  let w (k : Fin 3) := (1-t k) / total
  have hw : ∑ k, w k = 1 := by
    simp only [w, ← Finset.sum_div]
    exact div_self (by linarith : total ≠ 0)
  let p := Finset.univ.affineCombination ℝ b w
  have eqw (k : Fin 3) : b.coord k p = w k :=
    b.coord_apply_combination_of_mem (Finset.mem_univ _) hw
  have hp : p ∈ convexHull ℝ (range b) := by
    rw [b.convexHull_eq_nonneg_coord]
    intro k
    rw [eqw]
    exact div_nonneg (by linarith [small k]) (by linarith)
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cov hp)
  have hl := corner_lower b i (ht i).le hi
  rw [eqw] at hl
  exact (not_le_of_gt (div_lt_self (by linarith [small i]) htotal)) hl

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- Along an incompletely covered side, the fourth tile has a nontrivial interval of contact. -/
private theorem fourth_contact (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (K : Set Plane)
    (cov : convexHull ℝ (range b) ⊆ (⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b)) ∪ K)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hgap : t j + t k < 1) :
    ∃ x ∈ K, ∃ y ∈ K, b.coord i x = 0 ∧ b.coord i y = 0 ∧ x ≠ y := by
  let p (s : ℝ) := lineMap (b j) (b k) s
  have c (n : Fin 3) (s : ℝ) : b.coord n (p s) =
      (1-s) * (if n = j then 1 else 0) + s * (if n = k then 1 else 0) := by
    simp [p, apply_lineMap, lineMap_apply_ring, b.coord_apply]
  have hs (s : ℝ) (hl : t j < s) (hr : s < 1-t k) : p s ∈ K := by
    have nh (n : Fin 3) : b.coord n (p s) < 1 - t n := by
      rw [c]
      by_cases hj : n = j
      · subst n
        simp [hjk]
        linarith
      by_cases hk : n = k
      · subst n
        simp [Ne.symm hjk]
        linarith
      simpa [hj,hk] using (sub_pos.mpr (h1 n))
    have hx : p s ∈ convexHull ℝ (range b) := by
      rw [b.convexHull_eq_nonneg_coord]
      intro n
      rw [c]
      have hs0 := ht j
      have hs1 := ht k
      split_ifs <;> linarith
    rcases cov hx with hin | hin
    · obtain ⟨n,hn⟩ := mem_iUnion.mp hin
      exact ((nh n).not_ge (corner_lower b n (ht n).le hn)).elim
    · exact hin
  let l := (2*t j + (1-t k))/3
  let r := (t j + 2*(1-t k))/3
  have hl : t j < l := by dsimp [l]; linarith
  have hlr : l < r := by dsimp [l,r]; linarith
  have hr : r < 1-t k := by dsimp [r]; linarith
  refine ⟨p l, hs _ hl (hlr.trans hr), p r, hs _ (hl.trans hlr) hr, ?_, ?_, ?_⟩
  · simp [c, hij, hik]
  · simp [c, hij, hik]
  · intro h
    have he := congrArg (b.coord k) h
    simp [c, Ne.symm hjk] at he
    linarith

/-- A point with two vanishing barycentric coordinates is one of the three vertices. -/
theorem vertex_of_two_zeros (b : AffineBasis (Fin 3) ℝ Plane) (p : Plane)
    {i j : Fin 3} (hij : i ≠ j) (hi : b.coord i p = 0) (hj : b.coord j p = 0) :
    ∃ k, p = b k := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  have hn (n : Fin 3) (hnk : n ≠ k) : b.coord n p = 0 := by
    have h : n = i ∨ n = j := by omega
    rcases h with rfl | rfl
    · exact hi
    · exact hj
  have hs := b.sum_coord_apply_eq_one p
  rw [Finset.sum_eq_single k (fun n _ h => hn n h) (by simp)] at hs
  refine ⟨k, b.ext_elem ?_⟩
  intro n
  rw [b.coord_apply]
  by_cases h : n = k
  · simpa [h] using hs
  · simpa [h] using hn n h

/-- A fourth triangle cannot cover both boundary gaps of three unequal corner triangles. -/
theorem four_corners_impossible (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (h1 : ∀ i, t i ≤ 1) (hinj : Function.Injective t)
    (w : Fin 3 → Plane) (hsub : convexHull ℝ (range w) ⊆ convexHull ℝ (range b))
    (hmiss : ∀ i, b i ∉ convexHull ℝ (range w))
    (cov : convexHull ℝ (range b) ⊆ (⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b))
      ∪ convexHull ℝ (range w))
    (dis : ∀ i j, i ≠ j → Disjoint
      (interior (homothety (b i) (t i) '' convexHull ℝ (range b)))
      (interior (homothety (b j) (t j) '' convexHull ℝ (range b)))) : False := by
  have pair (i j : Fin 3) (h : i ≠ j) : t i + t j ≤ 1 :=
    corner_pair b i j h (ht i) (ht j) (h1 i) (h1 j) (dis i j h)
  have ab := pair 0 1 (by decide)
  have bc := pair 1 2 (by decide)
  have ca := pair 2 0 (by decide)
  have small (i : Fin 3) : t i < 1 := by
    fin_cases i <;> dsimp <;> linarith [ht 0, ht 1, ht 2]
  let contact (i : Fin 3) := ∃ x ∈ convexHull ℝ (range w), ∃ y ∈ convexHull ℝ (range w),
    b.coord i x = 0 ∧ b.coord i y = 0 ∧ x ≠ y
  have wg (i : Fin 3) : w i ∈ convexHull ℝ (range w) :=
    subset_convexHull ℝ _ (mem_range_self i)
  have nn (i j : Fin 3) : 0 ≤ b.coord i (w j) := by
    have hh := hsub (wg j)
    rw [b.convexHull_eq_nonneg_coord] at hh
    exact hh i
  have impossible {i j : Fin 3} (h : i ≠ j) (c : contact i) (d : contact j) : False := by
    obtain ⟨n,hn,hn'⟩ := TriangleLower.common_vertex_of_two_contacts w _ _ (nn i) (nn j) c d
    obtain ⟨k,hk⟩ := vertex_of_two_zeros b _ h hn hn'
    exact hmiss k (hk ▸ wg n)
  have gaps {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (h : t j + t k < 1) : contact i :=
    fourth_contact b t ht small _ cov hij hik hjk h
  have g0 := gaps (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
  have g1 := gaps (i:=1) (j:=2) (k:=0) (by decide) (by decide) (by decide)
  have g2 := gaps (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)
  have ne01 := hinj.ne (show (0 : Fin 3) ≠ 1 by decide)
  have ne12 := hinj.ne (show (1 : Fin 3) ≠ 2 by decide)
  have ne20 := hinj.ne (show (2 : Fin 3) ≠ 0 by decide)
  by_cases g : t 0 + t 1 < 1
  · by_cases g' : t 1 + t 2 < 1
    · exact impossible (by decide : (2 : Fin 3) ≠ 0) (g2 g) (g0 g')
    · apply impossible (by decide : (2 : Fin 3) ≠ 1) (g2 g) (g1 ?_)
      by_contra! h; exact ne01 (by linarith)
  · have g' : t 1 + t 2 < 1 := by by_contra! h; exact ne20 (by linarith)
    have g'' : t 2 + t 0 < 1 := by by_contra! h; exact ne12 (by linarith)
    exact impossible (by decide : (0 : Fin 3) ≠ 1) (g0 g') (g1 g'')

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

def triangleBasis {A B C : Plane} (h : AffineIndependent ℝ ![A,B,C]) : AffineBasis (Fin 3) ℝ Plane :=
  ⟨![A,B,C], h, h.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Plane])⟩

@[simp] theorem triangleBasis_apply {A B C : Plane} (h : AffineIndependent ℝ ![A,B,C]) (i : Fin 3) :
    triangleBasis h i = ![A,B,C] i := rfl

@[simp] theorem triangleBasis_range {A B C : Plane} (h : AffineIndependent ℝ ![A,B,C]) :
    range (triangleBasis h) = {A,B,C} := by
  change range ![A,B,C] = _
  simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]

theorem corner_image (A B C : Plane) (t : ℝ) :
    homothety A t '' convexHull ℝ {A,B,C} = convexHull ℝ {A,A+t • (B-A),A+t • (C-A)} := by
  rw [AffineMap.image_convexHull]
  simp only [Set.image_insert_eq, Set.image_singleton, AffineMap.homothety_apply_same]
  congr 1
  change {A, t • (B-A) + A, t • (C-A) + A} = _
  simp only [add_comm A]

end TriLower
end

section
open OMA.S_oeis_a290653
namespace TriLower

/-- Barycentric coordinates relative to the first vertex. -/
theorem mem_triangle {A B C X : Plane} :
    X ∈ convexHull ℝ {A, B, C} ↔ ∃ x y : ℝ,
      0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1 ∧ X = A + (x • (B-A) + y • (C-A)) := by
  let F : Set Plane := {p | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1 ∧
    p = A + (x • (B-A) + y • (C-A))}
  constructor
  · apply convexHull_min (t := F)
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0,0,by norm_num,by norm_num,by norm_num,by simp⟩
      · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by simp⟩
      · exact ⟨0,1,by norm_num,by norm_num,by norm_num,by simp⟩
    · intro p hp q hq s t hs ht hst
      obtain ⟨x,y,hx,hy,hxy,rfl⟩ := hp
      obtain ⟨z,w,hz,hw,hzw,rfl⟩ := hq
      refine ⟨s*x+t*z,s*y+t*w,by positivity,by positivity,?_,?_⟩
      · linarith [mul_le_mul_of_nonneg_left hxy hs, mul_le_mul_of_nonneg_left hzw ht]
      · rw [show t = 1-s by linarith]
        module
  · rintro ⟨x,y,hx,hy,hxy,rfl⟩
    apply mem_convexHull_of_exists_fintype ![1-x-y, x, y] ![A, B, C]
    · intro i
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> simp
    · simp only [Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.sum_univ_zero, add_zero]
      module

end TriLower
end

section
open OMA.S_oeis_a290653
open scoped RealInnerProductSpace
namespace TriLower

/-- Two equally long rays that make 60 degrees inside a 60-degree sector
must be its two boundary rays. In oblique coordinates the norm form is x²+xy+y². -/
private theorem boundary_rays {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hp : 0 < x^2 + x*y + y^2)
    (hn : z^2 + z*w + w^2 = x^2 + x*y + y^2)
    (hi : 2*x*z+x*w+y*z+2*y*w = x^2+x*y+y^2) :
    (y = 0 ∧ z = 0 ∧ w = x) ∨ (x = 0 ∧ w = 0 ∧ z = y) := by
  let Q := x^2 + x*y + y^2
  have h : 3*Q*(w+x)*(w-x-y) = 0 := by
    dsimp [Q]
    linear_combination (2*x+y)^2 * hn -
      ((2*x+y)*z+(x-y)*w+(x^2+x*y+y^2)) * hi
  have hQ : 0 < Q := hp
  rcases mul_eq_zero.mp h with hm | hm
  · have h' : w+x = 0 := (mul_eq_zero.mp hm).resolve_left (by positivity)
    have X : x = 0 := by linarith
    have W : w = 0 := by linarith
    subst x; subst w
    exact Or.inr ⟨rfl,rfl,by nlinarith⟩
  · have W : w = x+y := by linarith
    rw [W] at hi
    have hsum : (2*x+y)*(z+y) = 0 := by linarith only [hi]
    have hpos : 0 < 2*x+y := by
      by_contra! hneg
      have X : x = 0 := by linarith
      have Y : y = 0 := by linarith
      simp [X,Y] at hp
    have ZY : z+y=0 := (mul_eq_zero.mp hsum).resolve_left (ne_of_gt hpos)
    exact Or.inl ⟨by linarith,by linarith,by linarith⟩

private theorem gram {A B C : Plane} {L : ℝ}
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L) :
    inner ℝ (B-A) (B-A) = L^2 ∧ inner ℝ (C-A) (C-A) = L^2 ∧ 2*inner ℝ (B-A) (C-A) = L^2 := by
  have hb : inner ℝ (B-A) (B-A) = L^2 := by rw [real_inner_self_eq_norm_sq, ← dist_eq_norm,
    dist_comm B A, hAB]
  have hc : inner ℝ (C-A) (C-A) = L^2 := by rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hCA]
  have hbc : inner ℝ ((B-A)-(C-A)) ((B-A)-(C-A)) = L^2 := by
    rw [show (B-A)-(C-A) = B-C by abel, real_inner_self_eq_norm_sq, ← dist_eq_norm,hBC]
  generalize B-A = U at hb hbc ⊢
  generalize C-A = V at hc hbc ⊢
  have rev : inner ℝ V U = inner ℝ U V := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right, hb, hc, rev] at hbc
  exact ⟨hb,hc,by linarith⟩

theorem incident_shape {A B C P R : Plane} {L s : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hAP : dist A P = s) (hPR : dist P R = s) (hRA : dist R A = s)
    (hP : P ∈ convexHull ℝ {A,B,C}) (hR : R ∈ convexHull ℝ {A,B,C}) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      convexHull ℝ {A,P,R} = convexHull ℝ {A,A+t • (B-A),A+t • (C-A)} := by
  obtain ⟨x,y,hx,hy,hxy,eqP⟩ := mem_triangle.mp hP
  obtain ⟨z,w,hz,hw,hzw,eqR⟩ := mem_triangle.mp hR
  obtain ⟨hb,hc,hbc⟩ := gram hAB hBC hCA
  obtain ⟨hp,hr,hpr⟩ := gram hAP hPR hRA
  have hP' : P-A = x • (B-A) + y • (C-A) := by rw [eqP]; abel
  have hR' : R-A = z • (B-A) + w • (C-A) := by rw [eqR]; abel
  have hbc' : inner ℝ (B-A) (C-A) = L^2 / 2 := by linarith
  have hcb' : inner ℝ (C-A) (B-A) = L^2 / 2 := (real_inner_comm _ _).trans hbc'
  simp only [hP',hR',inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    hb,hc,hcb',hbc'] at hp hr hpr
  have hxn : (x^2+x*y+y^2)*L^2 = s^2 := by linarith only [hp]
  have hzn : (z^2+z*w+w^2)*L^2 = s^2 := by linarith only [hr]
  have hdot : (2*x*z+x*w+y*z+2*y*w)*L^2 = s^2 := by linarith only [hpr]
  have hpos : 0 < x^2+x*y+y^2 := by
    exact pos_of_mul_pos_left (hxn.symm ▸ sq_pos_of_pos hs) (sq_nonneg L)
  rcases boundary_rays hx hy hz hw hpos
      ((mul_right_cancel₀ (by positivity : L^2 ≠ 0)) (hzn.trans hxn.symm))
      ((mul_right_cancel₀ (by positivity : L^2 ≠ 0)) (hdot.trans hxn.symm)) with h | h
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨w, by nlinarith only [hw,hpos], by linarith, by simp [eqP,eqR]⟩
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨z, by nlinarith only [hz,hpos], by linarith, by
      simp only [eqP,eqR,zero_smul,zero_add,add_zero]
      congr 1
      ext v
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto⟩

end TriLower
end

section
open Set Metric OMA.S_oeis_a290653

namespace TriLower

theorem dist_le_side {L : ℝ} {A B C x y : Plane} (hL : 0 ≤ L)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hx : x ∈ convexHull ℝ {A, B, C}) (hy : y ∈ convexHull ℝ {A, B, C}) :
    dist x y ≤ L := by
  obtain ⟨u,hu,v,hv,h⟩ := convexHull_exists_dist_ge2 hx hy
  apply h.trans
  simp only [mem_insert_iff, mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact hAB.le | exact hBC.le | exact hCA.le | simpa [dist_comm] using hAB.le |
      simpa [dist_comm] using hBC.le | simpa [dist_comm] using hCA.le | simpa using hL

private theorem endpoint_in_generators {L : ℝ} {x y : Plane} {U : Set Plane}
    (hL : L ≠ 0) (h : convexHull ℝ U ⊆ closedBall y L) (hx : x ∈ convexHull ℝ U)
    (hd : dist x y = L) : x ∈ U := by
  have he : x ∈ (closedBall y L).extremePoints ℝ :=
    StrictConvexSpace.sphere_subset_extremePoints_closedBall y hL hd
  exact extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset h ⟨hx,he⟩)

theorem corner_of_full_distance {L : ℝ} {A B C x y : Plane} (hL : 0 < L)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hx : x ∈ convexHull ℝ {A,B,C}) (hy : y ∈ convexHull ℝ {A,B,C})
    (hd : dist x y = L) : x ∈ ({A,B,C} : Set Plane) := by
  exact endpoint_in_generators hL.ne' (fun _ hz => dist_le_side hL.le hAB hBC hCA hz hy) hx hd

theorem vertex_of_mem {L : ℝ} {A B C p q r : Plane} (hL : 0 < L)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hsub : convexHull ℝ {p,q,r} ⊆ convexHull ℝ {A,B,C})
    (hA : A ∈ convexHull ℝ {p,q,r}) : A = p ∨ A = q ∨ A = r := by
  have hB : B ∈ convexHull ℝ ({A,B,C} : Set Plane) := subset_convexHull ℝ _ (by simp)
  exact endpoint_in_generators hL.ne' (fun _ hz => dist_le_side hL.le hAB hBC hCA (hsub hz) hB) hA hAB

theorem tile_eq_of_full_distance {L s : ℝ} {S T : Set Plane}
    (hS : IsEquilateralTriangle L S) (hT : IsEquilateralTriangle s T)
    (hsub : T ⊆ S) {x y : Plane} (hx : x ∈ T) (hy : y ∈ T) (hd : dist x y = L) : T = S := by
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ := hS
  obtain ⟨hs,p,q,r,hpq,hqr,hrp,rfl⟩ := hT
  have hvert : ({p,q,r} : Set Plane) ⊆ convexHull ℝ {p,q,r} := subset_convexHull ℝ _
  have hp := hvert (show p ∈ ({p,q,r} : Set Plane) by simp)
  have hq := hvert (show q ∈ ({p,q,r} : Set Plane) by simp)
  have hr := hvert (show r ∈ ({p,q,r} : Set Plane) by simp)
  have h1 := dist_le_side hs.le hpq hqr hrp hx hy
  have h2 := dist_le_side hL.le hAB hBC hCA (hsub hp) (hsub hq)
  have hsL : s = L := by linarith
  rw [hsL] at hpq hqr hrp
  have hp' := corner_of_full_distance hL hAB hBC hCA (hsub hp) (hsub hq) hpq
  have hq' := corner_of_full_distance hL hAB hBC hCA (hsub hq) (hsub hr) hqr
  have hr' := corner_of_full_distance hL hAB hBC hCA (hsub hr) (hsub hp) hrp
  have hpq' : p ≠ q := dist_pos.mp (hpq ▸ hL)
  have hqr' : q ≠ r := dist_pos.mp (hqr ▸ hL)
  have hrp' : r ≠ p := dist_pos.mp (hrp ▸ hL)
  congr 1
  ext z
  simp only [mem_insert_iff,mem_singleton_iff] at hp' hq' hr' ⊢
  grind

theorem equilateral_independent {L : ℝ} {A B C : Plane} (hL : 0 < L)
    (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L) :
    AffineIndependent ℝ ![A, B, C] := by
  apply affineIndependent_iff_not_collinear_set.2
  intro hc
  have hAC : dist A C = L := (dist_comm _ _).trans hCA
  have hBA : dist B A = L := (dist_comm _ _).trans hAB
  have hCB : dist C B = L := (dist_comm _ _).trans hBC
  rcases hc.wbtw_or_wbtw_or_wbtw with h | h | h <;> linarith [h.dist_add_dist]

theorem equilateral_interior_nonempty {s : ℝ} {T : Set Plane} (hT : IsEquilateralTriangle s T) :
    (interior T).Nonempty := by
  obtain ⟨hs,A,B,C,hAB,hBC,hCA,rfl⟩ := hT
  have hind := equilateral_independent hs hAB hBC hCA
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.2
  have hspan := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp [Plane])
  simpa only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] using hspan

theorem proper_tile {n : ℕ} (hn : 2 ≤ n) {S : Set Plane} {side : Fin n → ℕ}
    {T : Fin n → Set Plane} (ht : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (hu : (⋃ i, T i) = S)
    (hd : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (i : Fin n) :
    T i ≠ S := by
  let := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨j,hj⟩ := exists_ne i
  have hsub : T j ⊆ S := hu ▸ subset_iUnion T j
  obtain ⟨x,hx⟩ := equilateral_interior_nonempty (ht j)
  intro he
  exact Set.disjoint_left.mp (hd j i hj) hx (he ▸ interior_mono hsub hx)

theorem corner_owners {n : ℕ} (hn : 2 ≤ n) {L : ℝ} {S : Set Plane}
    {side : Fin n → ℕ} {T : Fin n → Set Plane} (hS : IsEquilateralTriangle L S)
    (ht : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (hu : (⋃ i, T i) = S)
    (hd : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (v : Fin 3 → Plane) (hv : ∀ i, v i ∈ S)
    (hdv : ∀ i j, i ≠ j → dist (v i) (v j) = L) :
    ∃ owner : Fin 3 → Fin n, Function.Injective owner ∧ ∀ i, v i ∈ T (owner i) := by
  have hex (i : Fin 3) : ∃ j, v i ∈ T j := mem_iUnion.mp (hu ▸ hv i)
  choose owner ho using hex
  refine ⟨owner, ?_, ho⟩
  intro i j hij
  by_contra hne
  have hsub : T (owner i) ⊆ S := hu ▸ subset_iUnion T (owner i)
  exact proper_tile hn ht hu hd (owner i)
    (tile_eq_of_full_distance hS (ht _) hsub (ho i) (hij ▸ ho j) (hdv i j hne))

theorem not_two : ¬ HasPerfectDissection 2 := by
  rintro ⟨L,S,side,T,hS,ht,hu,hd,_⟩
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,hHull⟩ := hS
  let v : Fin 3 → Plane := ![A,B,C]
  have hv (i : Fin 3) : v i ∈ S := by
    rw [hHull]
    apply subset_convexHull
    fin_cases i <;> simp [v]
  have hdv (i j : Fin 3) (h : i ≠ j) : dist (v i) (v j) = L := by
    fin_cases i <;> fin_cases j <;> simp_all [v, dist_comm]
  obtain ⟨o,ho,_⟩ := corner_owners (n := 2) (by decide)
    ⟨hL,A,B,C,hAB,hBC,hCA,hHull⟩ ht hu hd v hv hdv
  have hc := Fintype.card_le_of_injective o ho
  norm_num at hc

end TriLower
end

section
open OMA.S_oeis_a290653
namespace TriLower

/-- An equilateral tile containing an outer vertex is a homothetic copy
of the outer triangle, centered at that vertex. -/
theorem corner_shape {L s : ℝ} {A B C : Plane} {T : Set Plane}
    (hL : 0 < L) (hAB : dist A B = L) (hBC : dist B C = L) (hCA : dist C A = L)
    (hT : IsEquilateralTriangle s T) (hsub : T ⊆ convexHull ℝ {A,B,C}) (hA : A ∈ T) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ T = AffineMap.homothety A t '' convexHull ℝ {A,B,C} := by
  obtain ⟨hs,p,q,r,hpq,hqr,hrp,rfl⟩ := hT
  have shape {P R : Plane} (hAP : dist A P = s) (hPR : dist P R = s)
      (hRA : dist R A = s) (hh : convexHull ℝ {p,q,r} = convexHull ℝ {A,P,R}) :
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ convexHull ℝ {p,q,r} =
        AffineMap.homothety A t '' convexHull ℝ {A,B,C} := by
    rw [hh] at hsub ⊢
    have hP := hsub (subset_convexHull ℝ _ (show P ∈ ({A,P,R} : Set Plane) by simp))
    have hR := hsub (subset_convexHull ℝ _ (show R ∈ ({A,P,R} : Set Plane) by simp))
    obtain ⟨t,ht,hle,heq⟩ := incident_shape hL hs hAB hBC hCA hAP hPR hRA hP hR
    refine ⟨t,ht,hle, heq.trans ?_⟩
    rw [AffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, AffineMap.homothety_apply_same]
    congr 1
    change _ = {A,t • (B-A) + A,t • (C-A) + A}
    simp only [add_comm A]
  rcases vertex_of_mem hL hAB hBC hCA hsub hA with h | h | h
  · subst p
    exact shape hpq hqr hrp rfl
  · subst q
    apply shape hqr hrp hpq
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · subst r
    apply shape hrp hpq hqr
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- Positive homotheties about the same vertex contain a common interior point. -/
theorem same_corner_overlap (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) {a c : ℝ}
    (ha : 0 < a) (hc : 0 < c) :
    ¬ Disjoint (interior (homothety (b i) a '' convexHull ℝ (range b)))
      (interior (homothety (b i) c '' convexHull ℝ (range b))) := by
  let g := min a c / 3
  have hg : 0 < g := div_pos (lt_min ha hc) (by norm_num)
  have hga : 2*g < a := by dsimp [g]; linarith [min_le_left a c, min_le_right a c, lt_min ha hc]
  have hgc : 2*g < c := by dsimp [g]; linarith [min_le_left a c, min_le_right a c, lt_min ha hc]
  let w (k : Fin 3) := g + (if k = i then 1-3*g else 0)
  have hw : ∑ k, w k = 1 := by simp [w, Finset.sum_add_distrib]
  let p := Finset.univ.affineCombination ℝ b w
  have hmem (s : ℝ) (hs : 0 < s) (hs' : 2*g < s) :
      p ∈ interior (homothety (b i) s '' convexHull ℝ (range b)) := by
    apply corner_interior b i hs
    intro j
    have hj : b.coord j p = w j := b.coord_apply_combination_of_mem (Finset.mem_univ _) hw
    rw [hj]
    by_cases h : j = i <;> simp [h,w] <;> linarith
  exact fun h => Set.disjoint_left.mp h (hmem a ha hga) (hmem c hc hgc)

/-- Equal-ratio homotheties about different centers differ by a translation. -/
theorem homothety_translate (A B : Plane) (s : ℝ) (U : Set Plane) :
    homothety B s '' U = (fun x => x + (1-s) • (B-A)) '' (homothety A s '' U) := by
  rw [Set.image_image]
  apply Set.image_congr
  intro x _
  simp only [homothety_eq_lineMap, lineMap_apply_module]
  module

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- In any nontrivial dissection each outer vertex has exactly one tile, a homothetic copy
of the outer triangle centered at that vertex. These three tiles are distinct. -/
theorem dissection_corners_equilateral {n : ℕ} (hn : 2 ≤ n) (d : HasPerfectDissection n) :
    ∃ (b : AffineBasis (Fin 3) ℝ Plane) (side : Fin n → ℕ) (T : Fin n → Set Plane)
      (f : Fin 3 ↪ Fin n) (t : Fin 3 → ℝ),
      (∀ i, IsEquilateralTriangle (side i : ℝ) (T i)) ∧
      (⋃ i, T i) = convexHull ℝ (range b) ∧
      (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
      (∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i) ∧
      (∀ i, 0 < t i ∧ t i ≤ 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b)) ∧
      (∀ i j, b i ∈ T j → j = f i) ∧
      (∃ L > 0, ∀ i j, i ≠ j → dist (b i) (b j) = L) := by
  obtain ⟨L,S,side,T,hS,ht,hu,hd,hperf⟩ := d
  obtain ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ := hS
  let b := triangleBasis (equilateral_independent hL hAB hBC hCA)
  have hr : range b = {A,B,C} := triangleBasis_range _
  have hv (i : Fin 3) : b i ∈ convexHull ℝ {A,B,C} :=
    subset_convexHull ℝ _ (hr ▸ mem_range_self i)
  have hdv (i j : Fin 3) (h : i ≠ j) : dist (b i) (b j) = L := by
    fin_cases i <;> fin_cases j <;> simp_all [b, dist_comm] <;> exact (dist_comm _ _).trans hCA
  obtain ⟨f,hfi,hf⟩ := corner_owners hn ⟨hL,A,B,C,hAB,hBC,hCA,rfl⟩ ht hu hd b hv hdv
  have rot (x y z : Plane) : ({x,y,z} : Set Plane) = {y,z,x} := by
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have corner (i : Fin 3) (j : Fin n) (hj : b i ∈ T j) :
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ T j = homothety (b i) t '' convexHull ℝ (range b) := by
    have hs : T j ⊆ convexHull ℝ {A,B,C} := hu ▸ subset_iUnion T j
    rw [hr]
    fin_cases i
    · exact corner_shape hL hAB hBC hCA (ht j) hs hj
    · rw [rot A B C] at hs ⊢
      exact corner_shape hL hBC hCA hAB (ht j) hs hj
    · rw [← rot C A B] at hs ⊢
      exact corner_shape hL hCA hAB hBC (ht j) hs hj
  choose t h0 h1 heq using fun i => corner i (f i) (hf i)
  refine ⟨b,side,T,⟨f,hfi⟩,t,ht,hr ▸ hu,hd,hperf,fun i => ⟨h0 i,h1 i,heq i⟩,?_,L,hL,hdv⟩
  intro i j hj
  by_contra hne
  obtain ⟨u,hu0,_,huj⟩ := corner i j hj
  have hdis := hd j (f i) hne
  rw [huj,heq i] at hdis
  exact same_corner_overlap b i hu0 (h0 i) hdis

theorem dissection_corners {n : ℕ} (hn : 2 ≤ n) (d : HasPerfectDissection n) :
    ∃ (b : AffineBasis (Fin 3) ℝ Plane) (side : Fin n → ℕ) (T : Fin n → Set Plane)
      (f : Fin 3 ↪ Fin n) (t : Fin 3 → ℝ),
      (∀ i, IsEquilateralTriangle (side i : ℝ) (T i)) ∧
      (⋃ i, T i) = convexHull ℝ (range b) ∧
      (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) ∧
      (∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i) ∧
      (∀ i, 0 < t i ∧ t i ≤ 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b)) ∧
      (∀ i j, b i ∈ T j → j = f i) := by
  obtain ⟨b,side,T,f,t,ht,hu,hd,hp,hc,huniq,_⟩ := dissection_corners_equilateral hn d
  exact ⟨b,side,T,f,t,ht,hu,hd,hp,hc,huniq⟩

theorem not_three : ¬ HasPerfectDissection 3 := by
  intro d
  obtain ⟨b,_,T,f,t,_,hu,hd,_,hc,_⟩ := dissection_corners (by decide) d
  apply three_corners_impossible b t (fun i => (hc i).1) (fun i => (hc i).2.1)
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hu ▸ hx)
    obtain ⟨i,rfl⟩ := Finite.surjective_of_injective f.injective j
    exact mem_iUnion.mpr ⟨i,(hc i).2.2 ▸ hj⟩
  · intro i j hij
    simpa only [← (hc i).2.2, ← (hc j).2.2] using hd (f i) (f j) (f.injective.ne hij)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

private theorem fourth_tile (f : Fin 3 ↪ Fin 4) :
    ∃ e, (∀ i, e ≠ f i) ∧ ∀ j, j = e ∨ ∃ i, j = f i := by
  classical
  let F := Finset.univ.image f
  have hf : F.card = 3 := by simp [F, Finset.card_image_of_injective _ f.injective]
  have h : F.card < (Finset.univ : Finset (Fin 4)).card := by simp [hf]
  obtain ⟨e, _, he⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  have heq : insert e F = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [Finset.card_insert_of_notMem he,hf]
  refine ⟨e, ?_, ?_⟩
  · intro i hi
    exact he (by simp [F,hi])
  · intro j
    have hj : j ∈ insert e F := heq ▸ Finset.mem_univ j
    simpa [F,eq_comm] using hj

theorem four_tiles_impossible (b : AffineBasis (Fin 3) ℝ Plane) (side : Fin 4 → ℕ)
    (T : Fin 4 → Set Plane) (f : Fin 3 ↪ Fin 4) (t : Fin 3 → ℝ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i, T i) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (perfect : ∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i)
    (corn : ∀ i, 0 < t i ∧ t i ≤ 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j = f i) : False := by
  obtain ⟨e,he,hj⟩ := fourth_tile f
  obtain ⟨_,p,q,r,_,_,_,hT⟩ := shape e
  let w : Fin 3 → Plane := ![p,q,r]
  have hew : T e = convexHull ℝ (range w) := by
    simpa only [w,Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] using hT
  have hors (i) := (corn i).2.2
  apply four_corners_impossible b t (fun i => (corn i).1) (fun i => (corn i).2.1) _ w
  · rw [← hew, ← cov]
    exact subset_iUnion T e
  · rw [← hew]
    exact fun i h => he i (unique i e h)
  · rw [← hew]
    intro x hx
    obtain ⟨j,h⟩ := mem_iUnion.mp (cov.symm ▸ hx)
    rcases hj j with rfl | ⟨i,rfl⟩
    · exact Or.inr h
    · exact Or.inl (mem_iUnion.mpr ⟨i,hors i ▸ h⟩)
  · intro i j h
    rw [← hors i, ← hors j]
    exact dis _ _ (f.injective.ne h)
  · intro i j hij
    by_contra hn
    apply perfect _ _ (f.injective.ne hn) ((1-t i) • (b j-b i))
    rw [hors j,hors i,← hij]
    exact homothety_translate _ _ _ _

/-- Every nontrivial perfect equilateral dissection has more than four tiles. -/
theorem not_four : ¬ HasPerfectDissection 4 := by
  intro h
  obtain ⟨b,side,T,f,t,shape,cov,dis,per,corn,un⟩ := dissection_corners (by decide : 2 ≤ 4) h
  exact four_tiles_impossible b side T f t shape cov dis per corn un

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- The portion of the outer triangle left after its three corners are cut off. -/
def clipped (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) : Set Plane :=
  {x | ∀ i, 0 ≤ b.coord i x ∧ b.coord i x ≤ 1-t i}

theorem clipped_convex (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) :
    Convex ℝ (clipped b t) := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a c ha hc hac i
  have eq : b.coord i (a • x+c • y) = a*b.coord i x+c*b.coord i y := by
    simpa [AffineMap.lineMap_apply_module,show 1-c=a by linarith] using (b.coord i).apply_lineMap x y c
  rw [eq]
  constructor
  · exact add_nonneg (mul_nonneg ha.le (hx i).1) (mul_nonneg hc.le (hy i).1)
  · nlinarith [mul_le_mul_of_nonneg_left (hx i).2 ha.le, mul_le_mul_of_nonneg_left (hy i).2 hc.le,
      show a*(1-t i)+c*(1-t i)=1-t i by rw [← add_mul,hac,one_mul]]

noncomputable def cutPoint (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (i j : Fin 3) :=
  lineMap (b i) (b j) (t i)

theorem cut_coord (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (i j k : Fin 3) :
    b.coord k (cutPoint b t i j) =
    (1-t i)*(if k=i then 1 else 0) + t i*(if k=j then 1 else 0) := by
  rw [cutPoint, apply_lineMap, lineMap_apply_ring,b.coord_apply,b.coord_apply]

theorem cut_extreme (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1)
    (pair : ∀ i j, i ≠ j → t i + t j ≤ 1) {i j : Fin 3} (hij : i ≠ j) :
    cutPoint b t i j ∈ (clipped b t).extremePoints ℝ := by
  have mem : cutPoint b t i j ∈ clipped b t := by
    intro k
    rw [cut_coord]
    by_cases h : k=i
    · subst k; simp [hij,(h1 i).le]
    by_cases h' : k=j
    · subst k; simp [h,(h0 i).le]; linarith [pair i j hij]
    · simp [h,h',(h1 k).le]
  refine mem_extremePoints_iff_left.mpr ⟨mem,?_⟩
  intro x hx y hy hz
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨s,hs,he⟩ := hz
  have mix (a : Fin 3) := congrArg (b.coord a) he
  simp only [apply_lineMap,lineMap_apply_ring,cut_coord] at mix
  obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> first | contradiction | decide
  have hs0 := hs.1
  have hs1 := hs.2
  have hi := mix i
  have hk := mix k
  simp [hij] at hi
  simp [hki,hkj] at hk
  have xi : b.coord i x = 1-t i := by
    have hx' := (hx i).2
    by_contra! h
    have hlt : b.coord i x < 1-t i := lt_of_le_of_ne hx' h
    have hpos := mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hlt)
    nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr (hy i).2)]
  have xk : b.coord k x = 0 := by
    have hx' := (hx k).1
    by_contra! h
    have hpos := mul_pos (sub_pos.mpr hs1) (lt_of_le_of_ne hx' (Ne.symm h))
    nlinarith [mul_nonneg hs0.le (hy k).1]
  have same (a : Fin 3) (ha : a ≠ j) :
      b.coord a x = b.coord a (cutPoint b t i j) := by
    have cases : a = i ∨ a = k := by omega
    rcases cases with rfl | rfl
    · simpa [cut_coord,hij] using xi
    · simpa [cut_coord,hki,hkj] using xk
  apply b.ext_elem
  intro a
  by_cases ha : a=j
  · subst a
    have ssum : ∑ n, (b.coord n x - b.coord n (cutPoint b t i j)) = 0 := by
      rw [Finset.sum_sub_distrib,b.sum_coord_apply_eq_one,b.sum_coord_apply_eq_one, sub_self]
    rw [Finset.sum_eq_single j (fun n _ hn => sub_eq_zero.mpr (same n hn)) (by simp)] at ssum
    exact sub_eq_zero.mp ssum
  · exact same a ha

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem five_of_two_gaps (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1)
    (pair : ∀ i j, i ≠ j → t i+t j ≤ 1) {a c d : Fin 3}
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (gac : t a+t c < 1) (gad : t a+t d < 1) :
    ∃ v : Fin 5 → Plane, Function.Injective v ∧ ∀ i, v i ∈ (clipped b t).extremePoints ℝ := by
  let v : Fin 5 → Plane := ![cutPoint b t a c, cutPoint b t c a, cutPoint b t a d,
    cutPoint b t d a, cutPoint b t c d]
  refine ⟨v,?_,?_⟩
  · intro i j he
    have ea := congrArg (b.coord a) he
    have ec := congrArg (b.coord c) he
    have ed := congrArg (b.coord d) he
    have ha := h0 a
    have hc := h0 c
    have hd := h0 d
    have ha1 := h1 a
    have hc1 := h1 c
    have hd1 := h1 d
    fin_cases i <;> fin_cases j <;> first | rfl | (
      simp [v,cut_coord,hac,had,hcd,Ne.symm hac,Ne.symm had,Ne.symm hcd] at ea ec ed
      <;> linarith)
  · intro i
    fin_cases i <;> apply cut_extreme b t h0 h1 pair <;> tauto

theorem clipped_five_extreme (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (hi : Function.Injective t)
    (pair : ∀ i j, i ≠ j → t i+t j ≤ 1) :
    ∃ v : Fin 5 → Plane, Function.Injective v ∧ ∀ i, v i ∈ (clipped b t).extremePoints ℝ := by
  have ab := pair 0 1 (by decide)
  have ac := pair 0 2 (by decide)
  have bc := pair 1 2 (by decide)
  have ne01 := hi.ne (show (0 : Fin 3) ≠ 1 by decide)
  have ne02 := hi.ne (show (0 : Fin 3) ≠ 2 by decide)
  have ne12 := hi.ne (show (1 : Fin 3) ≠ 2 by decide)
  by_cases g : t 0+t 1 < 1
  · by_cases g' : t 0+t 2 < 1
    · exact five_of_two_gaps b t h0 h1 pair (by decide : (0:Fin 3) ≠ 1)
        (by decide : (0:Fin 3) ≠ 2) (by decide) g g'
    · apply five_of_two_gaps b t h0 h1 pair (by decide : (1:Fin 3) ≠ 0)
        (by decide : (1:Fin 3) ≠ 2) (by decide) (by linarith)
      by_contra! h
      exact ne01 (by linarith)
  · apply five_of_two_gaps b t h0 h1 pair (by decide : (2:Fin 3) ≠ 0)
        (by decide : (2:Fin 3) ≠ 1) (by decide)
    · by_contra! h; exact ne12 (by linarith)
    · by_contra! h; exact ne02 (by linarith)

end TriLower
end

section
open Set OMA.S_oeis_a290653

namespace TriLower

theorem equilateral_closed {s : ℝ} {T : Set Plane} (ht : IsEquilateralTriangle s T) :
    IsClosed T := by
  obtain ⟨_,A,B,C,_,_,_,rfl⟩ := ht
  exact ((finite_singleton C).insert B |>.insert A).isCompact_convexHull ℝ |>.isClosed

theorem collinear_inter_of_disjoint_interiors {U V : Set Plane} (hu : Convex ℝ U)
    (hv : Convex ℝ V) (hd : Disjoint (interior U) (interior V)) : Collinear ℝ (U ∩ V) := by
  rw [collinear_iff_finrank_le_one]
  by_contra! h
  have htop : vectorSpan ℝ (U ∩ V) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hl := Submodule.finrank_le (vectorSpan ℝ (U ∩ V))
    rw [show Module.finrank ℝ Plane = 2 by simp [Plane]] at hl ⊢
    omega
  have hs := (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial ℝ Plane Plane).2 htop
  obtain ⟨x,hx⟩ := (hu.inter hv).interior_nonempty_iff_affineSpan_eq_top.2 hs
  rw [interior_inter] at hx
  exact Set.disjoint_left.mp hd hx.1 hx.2

theorem other_tile_at_interior_edge {n : ℕ} {T : Fin n → Set Plane} {S : Set Plane}
    (ht : ∀ j, IsClosed (T j)) (hu : (⋃ j, T j) = S) (i : Fin n) {x : Plane}
    (hxS : x ∈ interior S) (hx : x ∉ interior (T i)) : ∃ j ≠ i, x ∈ T j := by
  let U := ⋂ j : {j : Fin n // j ≠ i}, (T j.val)ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun j => (ht j.val).isOpen_compl
  by_contra! hnone
  have hxU : x ∈ U := mem_iInter.mpr fun j => hnone j.val j.property
  have hsub : interior S ∩ U ⊆ T i := by
    rintro y ⟨hyS, hyU⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hu ▸ interior_subset hyS)
    by_cases hji : j = i
    · simpa [hji] using hj
    · exact False.elim ((mem_iInter.mp hyU ⟨j,hji⟩) hj)
  exact hx (interior_maximal hsub (isOpen_interior.inter hU) ⟨hxS,hxU⟩)

theorem edge_neighbor {n : ℕ} {T : Fin n → Set Plane} {S : Set Plane}
    (ht : ∀ j, IsClosed (T j)) (hu : (⋃ j, T j) = S) (i : Fin n)
    {p q : Plane} (hpq : p ≠ q) (he : openSegment ℝ p q ⊆ interior S \ interior (T i)) :
    ∃ j ≠ i, ∃ x ∈ openSegment ℝ p q ∩ T j, ∃ y ∈ openSegment ℝ p q ∩ T j, x ≠ y := by
  let E := openSegment ℝ p q
  have hinf : E.Infinite := by
    rw [show E = openSegment ℝ p q from rfl, openSegment_eq_image_lineMap]
    exact (Ioo_infinite (show (0:ℝ) < 1 by norm_num)).image (AffineMap.lineMap_injective ℝ hpq).injOn
  let F (j : {j : Fin n // j ≠ i}) := E ∩ T j.val
  have hcover : E ⊆ ⋃ j, F j := by
    intro z hz
    obtain ⟨j,hji,hzj⟩ := other_tile_at_interior_edge ht hu i (he hz).1 (he hz).2
    exact mem_iUnion.mpr ⟨⟨j,hji⟩, hz, hzj⟩
  by_contra! h
  apply hinf
  apply (finite_iUnion (f := F) ?_).subset hcover
  intro j
  apply Subsingleton.finite
  intro x hx y hy
  exact h j.val j.property x hx y hy

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- When a convex union extends across a side of a simplex, the other closed set contains that side. -/
theorem simplex_side_subset_of_convex_union (b : AffineBasis (Fin 3) ℝ Plane)
    {V : Set Plane} (hc : IsClosed V) (hu : Convex ℝ (convexHull ℝ (range b) ∪ V))
    {x : Plane} (hx : x ∈ V) {i : Fin 3} (hi : b.coord i x < 0)
    {z : Plane} (hz : z ∈ convexHull ℝ (range b)) (hiz : b.coord i z = 0) : z ∈ V := by
  apply (closure_minimal (s := openSegment ℝ x z) ?_ hc)
    (segment_subset_closure_openSegment (right_mem_segment ..))
  intro y hy
  have hyU := hu.openSegment_subset (Or.inr hx) (Or.inl hz) hy
  apply hyU.resolve_left
  intro hyb
  rw [b.convexHull_eq_nonneg_coord] at hyb
  rw [openSegment_eq_image_lineMap] at hy
  obtain ⟨t,ht,rfl⟩ := hy
  have h := hyb i
  rw [apply_lineMap, lineMap_apply_ring, hiz, mul_zero, add_zero] at h
  exact (mul_neg_of_pos_of_neg (by linarith [ht.2]) hi).not_ge h

/-- A convex union of two closed triangles is the convex hull of at most four points. -/
theorem convex_two_triangle_union {s t : ℝ} {U V : Set Plane}
    (hU : IsEquilateralTriangle s U) (hV : IsEquilateralTriangle t V)
    (hc : Convex ℝ (U ∪ V)) : ∃ w : Fin 4 → Plane, U ∪ V = convexHull ℝ (range w) := by
  have hcl := equilateral_closed hV
  obtain ⟨hs,A,B,C,hab,hbc,hca,rfl⟩ := hU
  obtain ⟨_,D,E,F,_,_,_,rfl⟩ := hV
  let b := triangleBasis (equilateral_independent hs hab hbc hca)
  have he : range b = {A,B,C} := triangleBasis_range _
  rw [← he] at hc ⊢
  let U := convexHull ℝ (range b)
  let V := convexHull ℝ ({D,E,F} : Set Plane)
  change ∃ w : Fin 4 → Plane, U ∪ V = convexHull ℝ (range w)
  by_cases hsub : V ⊆ U
  · refine ⟨![A,B,C,C], ?_⟩
    rw [union_eq_left.mpr hsub]
    dsimp [U]
    rw [he]
    simp only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
    congr 1
    ext z
    simp
  · obtain ⟨x,hx,hxu⟩ := Set.not_subset.mp hsub
    change x ∉ convexHull ℝ (range b) at hxu
    rw [b.convexHull_eq_nonneg_coord] at hxu
    have hneg : ∃ i, b.coord i x < 0 := by
      by_contra! h
      exact hxu h
    obtain ⟨i,hi⟩ := hneg
    have hall (j : Fin 3) (hji : j ≠ i) : b j ∈ V := by
      apply simplex_side_subset_of_convex_union b hcl hc hx hi
        (subset_convexHull ℝ _ (mem_range_self j))
      simp [b.coord_apply, Ne.symm hji]
    let w : Fin 4 → Plane := ![b i,D,E,F]
    have hw : range w = insert (b i) ({D,E,F} : Set Plane) := by
      simp only [w, Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
    refine ⟨w, ?_⟩
    have hV' : V ⊆ convexHull ℝ (range w) := convexHull_mono (by rw [hw]; exact subset_insert _ _)
    apply Subset.antisymm
    · apply union_subset _ hV'
      apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨j,rfl⟩
      by_cases hji : j = i
      · exact subset_convexHull ℝ _ (by simp [hw,hji])
      · exact hV' (hall j hji)
    · apply convexHull_min _ hc
      rw [hw]
      apply insert_subset
      · exact Or.inl (subset_convexHull ℝ _ (mem_range_self i))
      · exact (subset_convexHull ℝ _).trans subset_union_right

theorem not_five_extreme_two_triangles {s t : ℝ} {U V : Set Plane}
    (hU : IsEquilateralTriangle s U) (hV : IsEquilateralTriangle t V)
    (hc : Convex ℝ (U ∪ V)) (v : Fin 5 → Plane) (hv : Function.Injective v)
    (he : ∀ i, v i ∈ (U ∪ V).extremePoints ℝ) : False := by
  obtain ⟨w,hw⟩ := convex_two_triangle_union hU hV hc
  have hh (i : Fin 5) : v i ∈ range w := extremePoints_convexHull_subset (𝕜 := ℝ) (hw ▸ he i)
  change ∀ i, ∃ j, w j = v i at hh
  choose f hf using hh
  have inj : Function.Injective f := fun i j hij => hv ((hf i).symm.trans ((congrArg w hij).trans (hf j)))
  have hcard := Fintype.card_le_of_injective f inj
  norm_num at hcard

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem clipped_eq_residual {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ j, IsEquilateralTriangle (side j : ℝ) (T j))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (corn : ∀ i, 0 < t i ∧ t i ≤ 1 ∧
      T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (small : ∀ i, t i < 1) (pair : ∀ i j, i ≠ j → t i+t j ≤ 1) :
    clipped b t = ⋃ j : {j : Fin n // j ∉ range f}, T j.val := by
  classical
  let U := ⋃ j : {j : Fin n // j ∉ range f}, T j.val
  have closedU : IsClosed U := isClosed_iUnion_of_finite fun j => equilateral_closed (shape j.val)
  have inS (j) : T j ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion T j
  have strict (x : Plane) (hx : ∀ i, 0 < b.coord i x ∧ b.coord i x < 1-t i) : x ∈ U := by
    have hS : x ∈ convexHull ℝ (range b) := by
      rw [b.convexHull_eq_nonneg_coord]
      exact fun i => (hx i).1.le
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cov ▸ hS)
    have hne : j ∉ range f := by
      rintro ⟨i,rfl⟩
      exact (hx i).2.not_ge (corner_lower b i (corn i).1.le ((corn i).2.2 ▸ hj))
    exact mem_iUnion.mpr ⟨⟨j,hne⟩,hj⟩
  apply Subset.antisymm
  · intro x hx
    let total := ∑ k, (1-t k)
    have hh : 1 < total := by
      dsimp [total]; rw [Fin.sum_univ_three]
      linarith [pair 0 1 (by decide),pair 1 2 (by decide),pair 2 0 (by decide)]
    let w (k : Fin 3) := (1-t k)/total
    have hw : ∑ k, w k = 1 := by
      simp only [w, ← Finset.sum_div]
      exact div_self (by linarith : total ≠ 0)
    let p := Finset.univ.affineCombination ℝ b w
    have hp (k) : 0 < b.coord k p ∧ b.coord k p < 1-t k := by
      rw [show b.coord k p = w k from b.coord_apply_combination_of_mem (Finset.mem_univ _) hw]
      exact ⟨div_pos (sub_pos.mpr (small k)) (by linarith), div_lt_self (sub_pos.mpr (small k)) hh⟩
    have seg : openSegment ℝ x p ⊆ U := by
      rw [openSegment_eq_image_lineMap]
      rintro z ⟨a,ha,rfl⟩
      apply strict
      intro k
      rw [apply_lineMap,lineMap_apply_ring]
      constructor
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2.le) (hx k).1)
          (mul_pos ha.1 (hp k).1)
      · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2.le) (sub_nonneg.mpr (hx k).2),
          mul_pos ha.1 (sub_pos.mpr (hp k).2)]
    exact (closure_minimal seg closedU) (segment_subset_closure_openSegment (left_mem_segment ..))
  · intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    intro i
    have hS := inS j.val hj
    rw [b.convexHull_eq_nonneg_coord] at hS
    refine ⟨hS i,?_⟩
    have cd : Convex ℝ (T j.val) := by
      obtain ⟨_,p,q,r,_,_,_,he⟩ := shape j.val
      rw [he]
      exact convex_convexHull _ _
    have hi : interior (T j.val) ⊆ {z | b.coord i z ≤ 1 - t i} := by
      intro z hz
      change b.coord i z ≤ 1-t i
      by_contra! hn
      have hzi := interior_mono (inS j.val) hz
      rw [b.interior_convexHull] at hzi
      have hc : z ∈ interior (T (f i)) := by
        rw [(corn i).2.2]
        apply corner_interior b i (corn i).1
        intro k
        by_cases h : k=i
        · simpa [h] using hn
        · simpa [h] using hzi k
      exact Set.disjoint_left.mp (dis j.val (f i) (fun he => j.property ⟨i,he.symm⟩)) hz hc
    have incl := closure_minimal hi (isClosed_le (continuous_barycentric_coord b i) continuous_const)
    rw [cd.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty (shape j.val))] at incl
    exact incl (subset_closure hj)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem corner_scales {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin n → Set Plane)
    (f : Fin 3 ↪ Fin n) (t : Fin 3 → ℝ)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (perfect : ∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x + v) '' T i)
    (corn : ∀ i, 0 < t i ∧ t i ≤ 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b)) :
    Function.Injective t ∧ (∀ i, t i < 1) ∧ ∀ i j, i ≠ j → t i + t j ≤ 1 := by
  have pair (i j : Fin 3) (hij : i ≠ j) : t i + t j ≤ 1 := by
    apply corner_pair b i j hij (corn i).1 (corn j).1 (corn i).2.1 (corn j).2.1
    rw [← (corn i).2.2, ← (corn j).2.2]
    exact dis _ _ (f.injective.ne hij)
  refine ⟨?_, ?_, pair⟩
  · intro i j heq
    by_contra hne
    apply perfect _ _ (f.injective.ne hne) ((1-t i) • (b j-b i))
    rw [(corn j).2.2,(corn i).2.2, ← heq]
    exact homothety_translate _ _ _ _
  · intro i
    obtain ⟨j,hj⟩ := exists_ne i
    linarith [pair j i hj, (corn j).1]

private theorem residual_two (f : Fin 3 ↪ Fin 5) (T : Fin 5 → Set Plane) :
    ∃ j k : Fin 5, (⋃ p : {i : Fin 5 // i ∉ range f}, T p.val) = T j ∪ T k := by
  classical
  have hcard : Fintype.card (↥(range f)ᶜ) = 2 := by
    rw [Fintype.card_compl_set, Fintype.card_range]
    decide
  let e : Fin 2 ≃ ↥(range f)ᶜ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨(e 0).val,(e 1).val,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨k,rfl⟩ := e.surjective j
    fin_cases k
    · exact Or.inl hj
    · exact Or.inr hj
  · rintro (h|h)
    · exact mem_iUnion.mpr ⟨e 0,h⟩
    · exact mem_iUnion.mpr ⟨e 1,h⟩

private theorem five_obstruction (b : AffineBasis (Fin 3) ℝ Plane) (side : Fin 5 → ℕ)
    (T : Fin 5 → Set Plane) (f : Fin 3 ↪ Fin 5) (t : Fin 3 → ℝ)
    (ht : ∀ j, IsEquilateralTriangle (side j : ℝ) (T j))
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (hinj : Function.Injective t)
    (pair : ∀ i j, i ≠ j → t i + t j ≤ 1)
    (hc : clipped b t = ⋃ p : {j : Fin 5 // j ∉ range f}, T p.val) : False := by
  obtain ⟨j,k,heq⟩ := residual_two f T
  have hull := hc.trans heq
  obtain ⟨v,hv,he⟩ := clipped_five_extreme b t h0 h1 hinj pair
  exact not_five_extreme_two_triangles (ht j) (ht k) (hull ▸ clipped_convex b t) v hv (hull ▸ he)

/-- No perfect equilateral dissection has five tiles. -/
theorem not_five : ¬ HasPerfectDissection 5 := by
  intro d
  obtain ⟨b,side,T,f,t,shape,cov,dis,per,corn,_⟩ := dissection_corners (by decide : 2 ≤ 5) d
  obtain ⟨hinj,hsmall,hpair⟩ := corner_scales b T f t dis per corn
  exact five_obstruction b side T f t shape (fun i => (corn i).1) hsmall hinj hpair
    (clipped_eq_residual b t f T side shape cov dis corn hsmall hpair)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
open scoped RealInnerProductSpace
namespace TriLower

/-- In an equilateral affine basis the Euclidean squared norm is symmetric in its three coordinates. -/
theorem equilateral_dist_sq (b : AffineBasis (Fin 3) ℝ Plane) (L : ℝ)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) (p q : Plane) :
    2 * dist p q ^ 2 = L^2 * ∑ i, (b.coord i p - b.coord i q)^2 := by
  let c (i : Fin 3) := b.coord i p - b.coord i q
  have sc : c 0 + c 1 + c 2 = 0 := by
    have a := b.sum_coord_apply_eq_one p
    have d := b.sum_coord_apply_eq_one q
    simp only [Fin.sum_univ_three] at a d
    dsimp [c]
    linarith
  have pe := b.linear_combination_coord_eq_self p
  have qe := b.linear_combination_coord_eq_self q
  simp only [Fin.sum_univ_three] at pe qe
  have e : p-q = c 1 • (b 1 - b 0) + c 2 • (b 2 - b 0) := by
    have h : c 0 = -(c 1 + c 2) := by linarith only [sc]
    calc
      p-q = c 0 • b 0 + c 1 • b 1 + c 2 • b 2 := by
        conv_lhs => rw [←pe,←qe]
        dsimp [c]
        module
      _ = _ := by rw [h]; module
  have b1 : inner ℝ (b 1-b 0) (b 1-b 0) = L^2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, sides 1 0 (by decide)]
  have b2 : inner ℝ (b 2-b 0) (b 2-b 0) = L^2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, sides 2 0 (by decide)]
  have b12 : inner ℝ ((b 1-b 0)-(b 2-b 0)) ((b 1-b 0)-(b 2-b 0)) = L^2 := by
    rw [show (b 1-b 0)-(b 2-b 0) = b 1 - b 2 by abel, real_inner_self_eq_norm_sq,
      ← dist_eq_norm,sides 1 2 (by decide)]
  have rev : inner ℝ (b 2-b 0) (b 1-b 0) = inner ℝ (b 1-b 0) (b 2-b 0) := real_inner_comm _ _
  simp only [inner_sub_left, inner_sub_right] at b12
  have cross : inner ℝ (b 1-b 0) (b 2-b 0) = L^2 / 2 := by
    simp only [inner_sub_left, inner_sub_right] at b1 b2 rev ⊢
    linarith only [b1,b2,b12,rev]
  have rev' := rev.trans cross
  change 2 * dist p q ^ 2 = L^2 * ∑ i, (c i)^2
  rw [Fin.sum_univ_three, dist_eq_norm, ←real_inner_self_eq_norm_sq, e]
  generalize b 1 - b 0 = U at b1 cross rev' ⊢
  generalize b 2 - b 0 = V at b2 cross rev' ⊢
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    b1,b2,cross,rev']
  rw [show c 0 = - (c 1 + c 2) by linarith only [sc]]
  ring

private theorem sum_fin_three (F : Fin 3 → ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ n, F n = F i + F j + F k := by
  have h : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
    ext n
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    omega
  rw [h]
  simp [hij,hik,hjk]
  ring

/-- The apex of an equilateral triangle resting on one outer side cannot be the unique vertex on another side. -/
theorem boundary_apex (b : AffineBasis (Fin 3) ℝ Plane) {L : ℝ} (hL : 0 < L)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) {i j : Fin 3} (hij : i ≠ j)
    {P Q R : Plane} (distPQ : 0 < dist P Q) (eq1 : dist P R = dist P Q) (eq2 : dist Q R = dist P Q)
    (p0 : b.coord i P = 0) (q0 : b.coord i Q = 0) (rj : b.coord j R = 0)
    (pos : 0 ≤ b.coord i R) (pj : 0 ≤ b.coord j P) (qj : 0 ≤ b.coord j Q) :
    b.coord j P = 0 ∨ b.coord j Q = 0 := by
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by fin_cases i <;> fin_cases j <;> decide
  have S (x : Plane) : b.coord k x = 1-b.coord i x-b.coord j x := by
    have u := b.sum_coord_apply_eq_one x
    rw [sum_fin_three _ hij hki.symm hkj.symm] at u
    linarith
  have d (p q : Plane) := equilateral_dist_sq b L sides p q
  simp only [sum_fin_three _ hij hki.symm hkj.symm] at d
  have A := d P R
  have B := d Q R
  have C := d P Q
  rw [eq1] at A
  rw [eq2] at B
  have A' := mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hL)) (A.symm.trans C)
  have B' := mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hL)) (B.symm.trans C)
  simp only [S,p0,q0,rj] at A' B' C
  let a := b.coord j P
  let e := b.coord j Q
  let h := b.coord i R
  have hd : a ≠ e := by
    intro H
    change b.coord j P = b.coord j Q at H
    rw [H] at C
    nlinarith only [C, sq_pos_of_pos distPQ]
  have d1 : a^2-a*h+h^2 = (a-e)^2 := by dsimp [a,e,h]; linarith only [A']
  have d2 : e^2-e*h+h^2 = (a-e)^2 := by dsimp [a,e,h]; linarith only [B']
  have prod : (a-e)*(a+e-h) = 0 := by linarith only [d1,d2]
  have he := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hd)
  have H : h = a+e := by linarith only [he]
  rw [H] at d1
  exact mul_eq_zero.mp (show a*e=0 by linarith only [d1])

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

def FaceTouch (b : AffineBasis (Fin 3) ℝ Plane) (T : Set Plane) (i : Fin 3) :=
  ∃ p ∈ T, b.coord i p = 0

def FaceContact (b : AffineBasis (Fin 3) ℝ Plane) (T : Set Plane) (i : Fin 3) :=
  ∃ x ∈ T, ∃ y ∈ T, b.coord i x = 0 ∧ b.coord i y = 0 ∧ x ≠ y

private theorem in_rest (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (K : Set Plane)
    (cov : convexHull ℝ (range b) ⊆ (⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b)) ∪ K)
    (p : Plane) (lo : ∀ i, 0 ≤ b.coord i p) (hi : ∀ i, b.coord i p < 1-t i) : p ∈ K := by
  rcases cov (by rwa [b.convexHull_eq_nonneg_coord]) with h | h
  · obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact ((hi n).not_ge (corner_lower b n (ht n).le hn)).elim
  · exact h

/-- Every outer side meets the remainder, even when the two endpoint triangles exactly fill it. -/
theorem touch_remainder (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (K : Set Plane) (hc : IsClosed K)
    (cov : convexHull ℝ (range b) ⊆ (⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b)) ∪ K)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hpair : t j + t k ≤ 1) : FaceTouch b K i := by
  let x := lineMap (b j) (b k) (t j)
  have cx (n : Fin 3) : b.coord n x =
      (1-t j) * (if n = j then 1 else 0) + t j * (if n = k then 1 else 0) := by
    simp [x, apply_lineMap, lineMap_apply_ring, b.coord_apply]
  let P (u : ℝ) := lineMap x (b i) u
  have cp (n : Fin 3) (u : ℝ) : b.coord n (P u) =
      (1-u) * b.coord n x + u * (if n=i then 1 else 0) := by
    simp [P, apply_lineMap, lineMap_apply_ring, b.coord_apply]
  have hmem : Ioo 0 (1-t i) ⊆ P ⁻¹' K := by
    intro u hu
    have hu' : 0 < 1-u := by linarith [ht i,hu.2]
    have un : ∀ n : Fin 3, n = i ∨ n = j ∨ n = k := fun n => by omega
    have lo (n : Fin 3) : 0 ≤ b.coord n (P u) := by
      rw [cp,cx]
      rcases un n with H | H | H <;> subst n
      · simpa [hij,hik] using hu.1.le
      · simpa [hjk,Ne.symm hij] using mul_nonneg hu'.le (sub_nonneg.mpr (h1 j).le)
      · simpa [Ne.symm hjk,Ne.symm hik] using mul_nonneg hu'.le (ht j).le
    have hi (n : Fin 3) : b.coord n (P u) < 1-t n := by
      rw [cp,cx]
      rcases un n with H | H | H <;> subst n
      · simpa [hij,hik] using hu.2
      · simp [hjk,Ne.symm hij]
        nlinarith [mul_pos hu.1 (sub_pos.mpr (h1 j))]
      · simp [Ne.symm hjk,Ne.symm hik]
        nlinarith [mul_pos hu.1 (ht j)]
    exact in_rest b t ht K cov _ lo hi
  have hp : Continuous P := by dsimp [P]; fun_prop
  have hcl := closure_minimal hmem (hc.preimage hp)
  rw [closure_Ioo (ne_of_lt (sub_pos.mpr (h1 i)))] at hcl
  have hx : x ∈ K := by
    have hh := hcl (show (0 : ℝ) ∈ Icc 0 (1-t i) from ⟨le_rfl, sub_nonneg.mpr (h1 i).le⟩)
    simpa [P] using hh
  exact ⟨x,hx, by simp [cx,hij,hik]⟩

/-- A genuine boundary gap covered by two tiles has a nontrivial contact with at least one of them. -/
theorem gap_two_remainders (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (ht : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (U V : Set Plane)
    (cov : convexHull ℝ (range b) ⊆ (⋃ i, homothety (b i) (t i) '' convexHull ℝ (range b)) ∪ (U ∪ V))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hgap : t j + t k < 1) : FaceContact b U i ∨ FaceContact b V i := by
  let p (s : ℝ) := lineMap (b j) (b k) s
  have c (n : Fin 3) (s : ℝ) : b.coord n (p s) =
      (1-s) * (if n = j then 1 else 0) + s * (if n = k then 1 else 0) := by
    simp [p, apply_lineMap, lineMap_apply_ring, b.coord_apply]
  have mem (s : ℝ) (hl : t j < s) (hr : s < 1-t k) : p s ∈ U ∪ V := by
    apply in_rest b t ht _ cov
    · intro n
      rw [c]
      have := ht j
      have := ht k
      split_ifs <;> linarith
    · intro n
      rw [c]
      by_cases hj : n = j
      · subst n; simp [hjk]; linarith
      by_cases hk : n = k
      · subst n; simp [Ne.symm hjk]; linarith
      simpa [hj,hk] using (sub_pos.mpr (h1 n))
  have inj : Function.Injective p := by
    intro s u h
    have he := congrArg (b.coord k) h
    simpa [c,Ne.symm hjk] using he
  let mid := (t j+(1-t k))/2
  let l := (t j+mid)/2
  let r := (mid+1-t k)/2
  have a : t j < l := by dsimp [l,mid]; linarith
  have d : l < mid := by dsimp [l,mid]; linarith
  have e : mid < r := by dsimp [r,mid]; linarith
  have z : r < 1-t k := by dsimp [r,mid]; linarith
  have con {D : Set Plane} {u v : ℝ} (hl : u < v) (hu : p u ∈ D) (hv : p v ∈ D) :
      FaceContact b D i := ⟨_,hu,_,hv,by simp [c,hij,hik],by simp [c,hij,hik],inj.ne hl.ne⟩
  rcases mem l a ((d.trans e).trans z) with x | x <;>
    rcases mem mid (a.trans d) (e.trans z) with y | y <;>
    rcases mem r ((a.trans d).trans e) z with z | z <;>
    first | exact Or.inl (con d x y) | exact Or.inr (con d x y)
          | exact Or.inl (con e y z) | exact Or.inr (con e y z)
          | exact Or.inl (con (d.trans e) x z) | exact Or.inr (con (d.trans e) x z)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem contact_excludes_other_face (b : AffineBasis (Fin 3) ℝ Plane) {L : ℝ} (hL : 0 < L)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) {T : Set Plane} {s : ℝ}
    (shape : IsEquilateralTriangle s T) (hsub : T ⊆ convexHull ℝ (range b))
    (hmiss : ∀ i, b i ∉ T) {i j : Fin 3} (hij : i ≠ j)
    (hcon : FaceContact b T i) : ¬ FaceTouch b T j := by
  obtain ⟨hs,P,Q,R,pq,qr,rp,hT⟩ := shape
  let w : Fin 3 → Plane := ![P,Q,R]
  have hw : T = convexHull ℝ (range w) := by
    simpa only [w,Matrix.range_cons,Matrix.range_empty,Set.singleton_union,insert_empty_eq] using hT
  have eqd (v z : Fin 3) (h : v ≠ z) : dist (w v) (w z) = s := by
    fin_cases v <;> fin_cases z <;>
      first | exact (h rfl).elim | exact pq | exact qr | exact rp
            | exact (dist_comm _ _).trans pq | exact (dist_comm _ _).trans qr | exact (dist_comm _ _).trans rp
  have wg (n : Fin 3) : w n ∈ T := hw ▸ subset_convexHull ℝ _ (mem_range_self n)
  have nn (r v : Fin 3) : 0 ≤ b.coord r (w v) := by
    have hh := hsub (wg v)
    rw [b.convexHull_eq_nonneg_coord] at hh
    exact hh r
  obtain ⟨x,hx,y,hy,xi,yi,xy⟩ := hcon
  obtain ⟨u,v,uv,ui,vi⟩ := TriangleLower.two_generators_on_face (b.coord i) w (nn i)
    (hw ▸ hx) (hw ▸ hy) xi yi xy
  rintro ⟨p,hp,pj⟩
  obtain ⟨z,zj⟩ : ∃ z, b.coord j (w z) = 0 := by
    by_contra! ne
    have hh : convexHull ℝ (range w) ⊆ (b.coord j) ⁻¹' Ioi 0 := by
      apply convexHull_min _ (Convex.affine_preimage _ (convex_Ioi 0))
      rintro _ ⟨v,rfl⟩
      exact lt_of_le_of_ne (nn j v) (ne v).symm
    exact (ne_of_gt (hh (hw ▸ hp))) pj
  have bad (v : Fin 3) (hi : b.coord i (w v) = 0) (hj : b.coord j (w v) = 0) : False := by
    obtain ⟨k,hk⟩ := vertex_of_two_zeros b _ hij hi hj
    exact hmiss k (hk ▸ wg v)
  by_cases hu : z = u
  · exact bad u ui (hu ▸ zj)
  by_cases hv : z = v
  · exact bad v vi (hv ▸ zj)
  have uv' := eqd u v uv
  have dez := boundary_apex b hL sides hij (uv'.symm ▸ hs) ((eqd u z (Ne.symm hu)).trans uv'.symm)
    ((eqd v z (Ne.symm hv)).trans uv'.symm) ui vi zj (nn i z) (nn j u) (nn j v)
  exact dez.elim (bad u ui) (bad v vi)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- All three corners are obtained by increasing one of three lower barycentric bounds. -/
structure UpTriangle (b : AffineBasis (Fin 3) ℝ Plane) (T : Set Plane) where
  v : Fin 3 → Plane
  a : Fin 3 → ℝ
  g : ℝ
  pos : 0 < g
  hull : T = convexHull ℝ (range v)
  coords : ∀ i j, b.coord i (v j) = a i + if i=j then g else 0

namespace UpTriangle
variable {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane} (U : UpTriangle b T)

theorem sum_lower : ∑ i, U.a i = 1-U.g := by
  have s := b.sum_coord_apply_eq_one (U.v 0)
  simp [U.coords,Finset.sum_add_distrib] at s
  linarith

theorem mem_iff (p : Plane) : p ∈ T ↔ ∀ i, U.a i ≤ b.coord i p := by
  conv_lhs => rw [U.hull]
  constructor
  · intro hp i
    apply convexHull_min _ (Convex.affine_preimage (b.coord i) (convex_Ici (U.a i))) hp
    rintro _ ⟨j,rfl⟩
    change U.a i ≤ b.coord i (U.v j)
    rw [U.coords]
    split_ifs <;> linarith [U.pos]
  · intro hp
    let w (i : Fin 3) := (b.coord i p-U.a i)/U.g
    have hw : ∑ i, w i = 1 := by
      simp only [w,←Finset.sum_div, Finset.sum_sub_distrib, b.sum_coord_apply_eq_one, U.sum_lower]
      field_simp [U.pos.ne']
      ring
    have h := affineCombination_mem_convexHull (v:=U.v) (fun i _ => div_nonneg (sub_nonneg.mpr (hp i)) U.pos.le) hw
    let q := Finset.univ.affineCombination ℝ U.v w
    have he : q = p := by
      apply b.ext_elem
      intro i
      change b.coord i (Finset.univ.affineCombination ℝ U.v w) = _
      rw [Finset.univ.map_affineCombination U.v w hw, Finset.univ.affineCombination_eq_linear_combination _ _ hw]
      simp only [Function.comp_apply, U.coords,smul_eq_mul,mul_add,Finset.sum_add_distrib,
        ←Finset.sum_mul,hw,one_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      dsimp [w]
      field_simp [U.pos.ne']
      ring
    exact he ▸ h

theorem interior_of_lt {p : Plane} (hp : ∀ i, U.a i < b.coord i p) : p ∈ interior T := by
  let D := ⋂ i : Fin 3, (b.coord i) ⁻¹' Ioi (U.a i)
  have hopen : IsOpen D := isOpen_iInter_of_finite fun i =>
    isOpen_Ioi.preimage (b.coord i).continuous_of_finiteDimensional
  exact interior_maximal (fun x hx => (U.mem_iff x).2 fun i => (mem_iInter.mp hx i).le)
    hopen (mem_iInter.mpr hp)

include U in
theorem inter_subsingleton {S : Set Plane} (V : UpTriangle b S)
    (hd : Disjoint (interior T) (interior S)) : (T ∩ S).Subsingleton := by
  let m i := max (U.a i) (V.a i)
  have hle (x : Plane) (hx : x ∈ T ∩ S) (i : Fin 3) : m i ≤ b.coord i x :=
    max_le ((U.mem_iff x).1 hx.1 i) ((V.mem_iff x).1 hx.2 i)
  intro x hx y hy
  by_contra ne
  have hlt : ∑ i, m i < 1 := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hle x hx i)
    rw [b.sum_coord_apply_eq_one] at h
    apply lt_of_le_of_ne h
    intro he
    apply ne
    apply b.ext_elem
    have mcoord (p) (hp : p ∈ T ∩ S) (i) : m i = b.coord i p := by
      have sm : ∑ i, m i = ∑ i, b.coord i p := he.trans (b.sum_coord_apply_eq_one p).symm
      exact (Finset.sum_eq_sum_iff_of_le (fun n _ => hle p hp n)).mp sm _ (Finset.mem_univ i)
    exact fun i => (mcoord x hx i).symm.trans (mcoord y hy i)
  let w i := m i + (1 - ∑ j, m j)/3
  have hw : ∑ i, w i = 1 := by simp [w,Finset.sum_add_distrib]; ring
  let p := Finset.univ.affineCombination ℝ b w
  have lower (i) : m i < b.coord i p := by
    rw [show b.coord i p = w i from b.coord_apply_combination_of_mem (Finset.mem_univ _) hw]
    dsimp [w]; linarith only [hlt]
  exact Set.disjoint_left.mp hd (U.interior_of_lt (fun i => lt_of_le_of_lt (le_max_left _ _) (lower i)))
    (V.interior_of_lt fun i => lt_of_le_of_lt (le_max_right _ _) (lower i))

noncomputable def corner (b : AffineBasis (Fin 3) ℝ Plane) (i : Fin 3) (s : ℝ) (hs : 0 < s) :
    UpTriangle b (homothety (b i) s '' convexHull ℝ (range b)) where
  v j := homothety (b i) s (b j)
  a k := (1-s) * (if k=i then 1 else 0)
  g := s
  pos := hs
  hull := by rw [AffineMap.image_convexHull,←Set.range_comp]; rfl
  coords k j := by
    simp only [homothety_eq_lineMap,apply_lineMap,lineMap_apply_ring,b.coord_apply]
    split_ifs <;> ring

end UpTriangle
end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem sum_coords_three (F : Fin 3 → ℝ) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ∑ n, F n = F i + F j + F k := by
  have h : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
    ext n; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]; omega
  rw [h]; simp [hij,hik,hjk]; ring

private theorem ordered_base (b : AffineBasis (Fin 3) ℝ Plane) {L : ℝ} (hL : 0 < L)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {P Q R : Plane}
    (eq1 : dist P R = dist P Q) (eq2 : dist Q R = dist P Q)
    (p0 : b.coord i P = 0) (q0 : b.coord i Q = 0) (rh : 0 ≤ b.coord i R)
    (ord : b.coord j P < b.coord j Q) :
    b.coord j R = b.coord j P ∧ b.coord i R = b.coord j Q - b.coord j P := by
  have S (x : Plane) : b.coord k x = 1-b.coord i x-b.coord j x := by
    have u := b.sum_coord_apply_eq_one x
    rw [sum_coords_three _ hij hik hjk] at u
    linarith
  have d (p q : Plane) := equilateral_dist_sq b L sides p q
  simp only [sum_coords_three _ hij hik hjk] at d
  have A := d P R
  have B := d Q R
  have C := d P Q
  rw [eq1] at A
  rw [eq2] at B
  have a := mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hL)) (A.symm.trans C)
  have a' := mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hL)) (B.symm.trans C)
  simp only [S,p0,q0] at a a'
  let x := b.coord j P
  let y := b.coord j Q
  let z := b.coord j R
  let h := b.coord i R
  have da : (x-z)^2-(x-z)*h+h^2=(x-y)^2 := by dsimp [x,y,z,h]; linarith only [a]
  have db : (y-z)^2-(y-z)*h+h^2=(x-y)^2 := by dsimp [x,y,z,h]; linarith only [a']
  have H : h = x+y-2*z := by
    have prod : (x-y)*(x+y-2*z-h)=0 := by linarith only [da,db]
    have := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr ord.ne)
    linarith only [this]
  rw [H] at da
  have prod : (x-z)*(y-z)=0 := by linarith only [da]
  rcases mul_eq_zero.mp prod with h1 | h2
  · exact ⟨by linarith only [h1],by linarith only [H,h1]⟩
  · change 0 ≤ h at rh
    change x < y at ord
    exfalso
    linarith only [H,h2,rh,ord]

theorem upright_of_contact (b : AffineBasis (Fin 3) ℝ Plane) {L : ℝ} (hL : 0 < L)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) {T : Set Plane} {s : ℝ}
    (shape : IsEquilateralTriangle s T) (hsub : T ⊆ convexHull ℝ (range b))
    {i : Fin 3} (hc : FaceContact b T i) : Nonempty (UpTriangle b T) := by
  classical
  obtain ⟨hs,P,Q,R,pq,qr,rp,hT⟩ := shape
  let w : Fin 3 → Plane := ![P,Q,R]
  have hw : T = convexHull ℝ (range w) := by
    simpa only [w,Matrix.range_cons,Matrix.range_empty,Set.singleton_union,insert_empty_eq] using hT
  have eqd (v z : Fin 3) (h : v ≠ z) : dist (w v) (w z) = s := by
    fin_cases v <;> fin_cases z <;>
      first | exact (h rfl).elim | exact pq | exact qr | exact rp
            | exact (dist_comm _ _).trans pq | exact (dist_comm _ _).trans qr | exact (dist_comm _ _).trans rp
  have wg (n : Fin 3) : w n ∈ T := hw ▸ subset_convexHull ℝ _ (mem_range_self n)
  have nn (r v : Fin 3) : 0 ≤ b.coord r (w v) := by
    have hh := hsub (wg v)
    rw [b.convexHull_eq_nonneg_coord] at hh
    exact hh r
  obtain ⟨x,hx,y,hy,xi,yi,xy⟩ := hc
  obtain ⟨u,v,uv,ui,vi⟩ := TriangleLower.two_generators_on_face (b.coord i) w (nn i)
    (hw ▸ hx) (hw ▸ hy) xi yi xy
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by fin_cases i <;> decide
  obtain ⟨z,zu,zv⟩ : ∃ z : Fin 3, z ≠ u ∧ z ≠ v := by fin_cases u <;> fin_cases v <;> decide
  have S (p : Plane) : b.coord k p = 1 - b.coord i p - b.coord j p := by
    have h := b.sum_coord_apply_eq_one p
    rw [sum_coords_three _ hij hik hjk] at h
    linarith
  have assemble (u v : Fin 3) (uv : u ≠ v) (zu : z ≠ u) (zv : z ≠ v)
      (ui : b.coord i (w u)=0) (vi : b.coord i (w v)=0)
      (ord : b.coord j (w u) < b.coord j (w v)) : Nonempty (UpTriangle b T) := by
    let val (n : Fin 3) := if n=i then w z else if n=j then w v else w u
    let a (n : Fin 3) := if n=i then 0 else if n=j then b.coord j (w u) else b.coord k (w v)
    let g := b.coord j (w v) - b.coord j (w u)
    obtain ⟨Rj,Ri⟩ := ordered_base b hL sides hij hik hjk ((eqd u z (Ne.symm zu)).trans (eqd u v uv).symm)
      ((eqd v z (Ne.symm zv)).trans (eqd u v uv).symm) ui vi (nn i z) ord
    have f (n : Fin 3) : n = i ∨ n = j ∨ n = k := by omega
    have fr (n : Fin 3) : n = u ∨ n = v ∨ n = z := by omega
    have hr : range val = range w := by
      ext p
      constructor
      · rintro ⟨n,rfl⟩
        rcases f n with h|h|h <;> subst n <;> simp [val,Ne.symm hik,Ne.symm hij,Ne.symm hjk]
      · rintro ⟨n,rfl⟩
        rcases fr n with h|h|h <;> subst n
        · exact ⟨k,by simp [val,Ne.symm hik,Ne.symm hjk]⟩
        · exact ⟨j,by simp [val,Ne.symm hij]⟩
        · exact ⟨i,by simp [val]⟩
    refine ⟨⟨val,a,g,sub_pos.mpr ord,hw.trans (congrArg (convexHull ℝ) hr.symm),?_⟩⟩
    intro n m
    rcases f n with h|h|h <;> subst n <;> rcases f m with h|h|h <;> subst m <;>
      simp [a,val,g,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk,ui,vi,S,Rj,Ri] <;> ring
  rcases lt_trichotomy (b.coord j (w u)) (b.coord j (w v)) with h | h | h
  · exact assemble u v uv zu zv ui vi h
  · exfalso
    have he : w u = w v := by
      apply b.ext_elem
      intro n
      have hh : n = i ∨ n = j ∨ n = k := by omega
      rcases hh with H|H|H <;> subst n <;> simp [ui,vi,h,S]
    have hz := eqd u v uv
    rw [he,dist_self] at hz
    linarith
  · exact assemble v u uv.symm zv zu vi ui h

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem gap_owner {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane)
    (h0 : ∀ i, 0 < t i) (small : ∀ i, t i < 1) (pair : ∀ i j, i≠j → t i+t j ≤ 1)
    (hc : clipped b t = ⋃ j : {j : Fin n // j ∉ range f}, T j.val)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (gap : t j+t k < 1) :
    ∃ z : {z : Fin n // z ∉ range f}, FaceContact b (T z.val) i := by
  let p := cutPoint b t j k
  let q := cutPoint b t k j
  have cp : b.coord i p = 0 := by simp [p,cut_coord,hij,hik]
  have cq : b.coord i q = 0 := by simp [q,cut_coord,hij,hik]
  have hpq : p ≠ q := by
    intro e
    have eq := congrArg (b.coord j) e
    simp [p,q,cut_coord,hjk] at eq
    linarith
  let E := openSegment ℝ p q
  have hinf : E.Infinite := by
    rw [show E = openSegment ℝ p q from rfl,openSegment_eq_image_lineMap]
    exact (Ioo_infinite (show (0:ℝ)<1 by norm_num)).image (lineMap_injective ℝ hpq).injOn
  have sub : E ⊆ clipped b t := (clipped_convex b t).openSegment_subset
    (extremePoints_subset (cut_extreme b t h0 small pair hjk))
    (extremePoints_subset (cut_extreme b t h0 small pair (Ne.symm hjk)))
  have zero {x : Plane} (hx : x ∈ E) : b.coord i x = 0 := by
    rw [show E=openSegment ℝ p q from rfl,openSegment_eq_image_lineMap] at hx
    obtain ⟨s,_,rfl⟩ := hx
    simp [apply_lineMap,lineMap_apply_ring,cp,cq]
  let F (z : {z : Fin n // z ∉ range f}) := E ∩ T z.val
  have cov : E ⊆ ⋃ z, F z := by
    intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hc ▸ sub hx)
    exact mem_iUnion.mpr ⟨z,hx,hz⟩
  by_contra! hn
  apply hinf
  apply (finite_iUnion (f := F) ?_).subset cov
  intro z
  apply Subsingleton.finite
  intro x hx y hy
  by_contra e
  exact hn z ⟨x,hx.2,y,hy.2,zero hx.1,zero hy.1,e⟩

theorem two_gap_owners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane)
    (h0 : ∀ i, 0 < t i) (small : ∀ i, t i < 1) (pair : ∀ i j, i≠j → t i+t j ≤ 1)
    (hinj : Function.Injective t)
    (hc : clipped b t = ⋃ j : {j : Fin n // j ∉ range f}, T j.val)
    (sep : ∀ z : {z : Fin n // z ∉ range f}, ∀ i j : Fin 3, i ≠ j →
      FaceContact b (T z.val) i → ¬ FaceTouch b (T z.val) j) :
    ∃ e d : {j : Fin n // j ∉ range f}, e ≠ d ∧
      (∃ i, FaceContact b (T e.val) i) ∧ (∃ j, FaceContact b (T d.val) j) := by
  let own (i : Fin 3) := ∃ z : {z : Fin n // z ∉ range f}, FaceContact b (T z.val) i
  have g0 (g : t 1+t 2 < 1) : own 0 := gap_owner b t f T h0 small pair hc (by decide) (by decide) (by decide) g
  have g1 (g : t 2+t 0 < 1) : own 1 := gap_owner b t f T h0 small pair hc (by decide) (by decide) (by decide) g
  have g2 (g : t 0+t 1 < 1) : own 2 := gap_owner b t f T h0 small pair hc (by decide) (by decide) (by decide) g
  have ex : ∃ i j, i ≠ j ∧ own i ∧ own j := by
    have a := pair 0 1 (by decide)
    have b := pair 1 2 (by decide)
    have c := pair 2 0 (by decide)
    by_cases x : t 0+t 1 < 1
    · by_cases y : t 1+t 2 < 1
      · exact ⟨2,0,by decide,g2 x,g0 y⟩
      · refine ⟨2,1,by decide,g2 x,g1 ?_⟩
        by_contra! h
        exact hinj.ne (show (0:Fin 3) ≠ 1 by decide) (by linarith)
    · refine ⟨0,1,by decide,g0 ?_,g1 ?_⟩
      · by_contra! h; exact hinj.ne (show (0:Fin 3) ≠ 2 by decide) (by linarith)
      · by_contra! h; exact hinj.ne (show (1:Fin 3) ≠ 2 by decide) (by linarith)
  obtain ⟨i,j,hij,⟨e,he⟩,⟨d,hd⟩⟩ := ex
  refine ⟨e,d,?_,⟨i,he⟩,⟨j,hd⟩⟩
  rintro rfl
  obtain ⟨x,hx,_,_,hz,_,_⟩ := hd
  exact sep e i j hij he ⟨x,hx,hz⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- The non-upright tiles cover every internally exposed straight edge of an upright tile. -/
theorem edge_in_nonup {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {S : Set Plane}
    {T : Fin n → Set Plane} (closed : ∀ i, IsClosed (T i)) (cov : (⋃ i, T i) = S)
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    {e : Fin n} (U : UpTriangle b (T e)) {p q : Plane} (hpq : p ≠ q)
    (he : ∀ s ∈ Ioo (0:ℝ) 1, lineMap p q s ∈ T e ∧
      lineMap p q s ∈ interior S ∧ lineMap p q s ∉ interior (T e)) :
    segment ℝ p q ⊆ ⋃ d : {d : Fin n // ¬ Nonempty (UpTriangle b (T d))}, T d.val := by
  classical
  let B := ⋃ j : {j : Fin n // j ≠ e ∧ Nonempty (UpTriangle b (T j))}, T e ∩ T j.val
  let R := ⋃ d : {d : Fin n // ¬ Nonempty (UpTriangle b (T d))}, T d.val
  have hb : B.Finite := by
    apply finite_iUnion
    intro j
    obtain ⟨V⟩ := j.property.2
    exact (U.inter_subsingleton V (dis _ _ j.property.1.symm)).finite
  let F : ℝ → Plane := lineMap p q
  have fi : Function.Injective F := lineMap_injective ℝ hpq
  have fin : (F ⁻¹' B).Finite := hb.preimage fi.injOn
  have op := (fin.countable.dense_compl ℝ).open_subset_closure_inter (isOpen_Ioo (a:=(0:ℝ)) (b:=1))
  have cont : Continuous F := by dsimp [F]; fun_prop
  have hR : IsClosed R := isClosed_iUnion_of_finite fun j => closed j.val
  have D := hR.preimage cont
  have hh : Ioo (0:ℝ) 1 ∩ (F ⁻¹' B)ᶜ ⊆ F ⁻¹' R := by
    rintro s ⟨hs,nb⟩
    obtain ⟨es,is,nin⟩ := he s hs
    obtain ⟨j,je,mem⟩ := other_tile_at_interior_edge closed cov e is nin
    by_cases up : Nonempty (UpTriangle b (T j))
    · exact False.elim (nb (mem_iUnion.mpr ⟨⟨j,je,up⟩,es,mem⟩))
    · exact mem_iUnion.mpr ⟨⟨j,up⟩,mem⟩
  have all := closure_minimal (op.trans (closure_minimal hh D)) D
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at all
  rw [segment_eq_image_lineMap]
  rintro _ ⟨y,hy,rfl⟩
  exact all hy

/-- Both ends of every inner corner edge must be met by non-upright tiles, even where
adjacent corner scales add to one. -/
theorem cutPoint_in_nonup {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (T : Fin n → Set Plane) (f : Fin 3 ↪ Fin n) (closed : ∀ i, IsClosed (T i))
    (cov : (⋃ i, T i) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (corn : ∀ i, 0 < t i ∧ t i < 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (i j : Fin 3) (hij : i ≠ j) :
    ∃ d : Fin n, ¬ Nonempty (UpTriangle b (T d)) ∧ cutPoint b t i j ∈ T d := by
  obtain ⟨k,hik,hjk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by fin_cases i <;> fin_cases j <;> decide
  let p := cutPoint b t i j
  let q := cutPoint b t i k
  have ht := (corn i).1
  have h1 := (corn i).2.1
  let U := UpTriangle.corner b i (t i) ht
  let V : UpTriangle b (T (f i)) := (corn i).2.2 ▸ U
  have hpq : p ≠ q := by
    intro ee
    have h := congrArg (b.coord j) ee
    simp [p,q,cut_coord,hij.symm,hjk] at h
    linarith
  have hedge (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) :
      lineMap p q s ∈ T (f i) ∧ lineMap p q s ∈ interior (convexHull ℝ (range b)) ∧
      lineMap p q s ∉ interior (T (f i)) := by
    let z := lineMap p q s
    have ci : b.coord i z = 1-t i := by
      simp [z,p,q,apply_lineMap,cut_coord,hij,hik]
    have cj : b.coord j z = (1-s)*t i := by
      simp [z,p,q,apply_lineMap,lineMap_apply_ring,cut_coord,hij.symm,hjk]
    have ck : b.coord k z = s*t i := by
      simp [z,p,q,apply_lineMap,lineMap_apply_ring,cut_coord,hik.symm,hjk.symm]
    have pos (m : Fin 3) : 0 < b.coord m z := by
      have h : m = i ∨ m = j ∨ m = k := by omega
      rcases h with rfl|rfl|rfl
      · linarith
      · rw [cj]; exact mul_pos (sub_pos.mpr hs.2) ht
      · rw [ck]; exact mul_pos hs.1 ht
    refine ⟨?_,b.interior_convexHull ▸ pos,?_⟩
    · rw [(corn i).2.2]
      apply (U.mem_iff z).mpr
      intro m
      change (1-t i)*(if m=i then 1 else 0) ≤ _
      by_cases h : m=i
      · simp [h,ci]
      · simpa [h] using (pos m).le
    · intro inz
      have low : T (f i) ⊆ (b.coord i) ⁻¹' Ici (1-t i) := by
        intro x hx
        exact corner_lower b i ht.le ((corn i).2.2 ▸ hx)
      have strict := (isOpenMap_barycentric_coord b i).interior_preimage_subset_preimage_interior (interior_mono low inz)
      rw [interior_Ici] at strict
      change 1-t i < b.coord i z at strict
      exact (ne_of_gt strict) ci
  have hh := edge_in_nonup closed cov dis V hpq hedge (left_mem_segment ℝ p q)
  obtain ⟨d,hd⟩ := mem_iUnion.mp hh
  exact ⟨d.val,d.property,hd⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

def IsCut (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (x : Plane) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ x = cutPoint b t i j

private theorem cuts_of_two_gaps (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1)
    (_pair : ∀ i j, i ≠ j → t i+t j ≤ 1) {a c d : Fin 3}
    (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (gac : t a+t c < 1) (gad : t a+t d < 1) :
    ∃ v : Fin 5 → Plane, Function.Injective v ∧ ∀ i, IsCut b t (v i) := by
  let v : Fin 5 → Plane := ![cutPoint b t a c, cutPoint b t c a, cutPoint b t a d,
    cutPoint b t d a, cutPoint b t c d]
  refine ⟨v,?_,?_⟩
  · intro i j he
    have ea := congrArg (b.coord a) he
    have ec := congrArg (b.coord c) he
    have ed := congrArg (b.coord d) he
    have ha := h0 a
    have hc := h0 c
    have hd := h0 d
    have ha1 := h1 a
    have hc1 := h1 c
    have hd1 := h1 d
    fin_cases i <;> fin_cases j <;> first | rfl | (
      simp [v,cut_coord,hac,had,hcd,Ne.symm hac,Ne.symm had,Ne.symm hcd] at ea ec ed
      <;> linarith)
  · intro i
    fin_cases i <;> first
      | exact ⟨a,c,hac,rfl⟩ | exact ⟨c,a,Ne.symm hac,rfl⟩ | exact ⟨a,d,had,rfl⟩
      | exact ⟨d,a,Ne.symm had,rfl⟩ | exact ⟨c,d,hcd,rfl⟩

theorem five_distinct_cuts (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (hi : Function.Injective t)
    (pair : ∀ i j, i ≠ j → t i+t j ≤ 1) :
    ∃ v : Fin 5 → Plane, Function.Injective v ∧ ∀ i, IsCut b t (v i) := by
  have ab := pair 0 1 (by decide)
  have ac := pair 0 2 (by decide)
  have bc := pair 1 2 (by decide)
  have ne01 := hi.ne (show (0 : Fin 3) ≠ 1 by decide)
  have ne02 := hi.ne (show (0 : Fin 3) ≠ 2 by decide)
  have ne12 := hi.ne (show (1 : Fin 3) ≠ 2 by decide)
  by_cases g : t 0+t 1 < 1
  · by_cases g' : t 0+t 2 < 1
    · exact cuts_of_two_gaps b t h0 h1 pair (by decide : (0:Fin 3) ≠ 1)
        (by decide : (0:Fin 3) ≠ 2) (by decide) g g'
    · apply cuts_of_two_gaps b t h0 h1 pair (by decide : (1:Fin 3) ≠ 0)
        (by decide : (1:Fin 3) ≠ 2) (by decide) (by linarith)
      by_contra! h
      exact ne01 (by linarith)
  · apply cuts_of_two_gaps b t h0 h1 pair (by decide : (2:Fin 3) ≠ 0)
        (by decide : (2:Fin 3) ≠ 1) (by decide)
    · by_contra! h; exact ne12 (by linarith)
    · by_contra! h; exact ne02 (by linarith)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower
open Classical

theorem five_upright {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (s : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (s i : ℝ) (T i))
    (sub : ∀ i, T i ⊆ convexHull ℝ (range b)) (L : ℝ) (hL : 0<L)
    (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    (small : ∀ i, t i < 1) (pair : ∀ i j, i≠j → t i+t j ≤ 1) (hinj : Function.Injective t)
    (hc : clipped b t = ⋃ j : {j : Fin n // j ∉ range f}, T j.val) :
    5 ≤ (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card := by
  classical
  have sep (z : {j : Fin n // j ∉ range f}) (i j : Fin 3) (hij : i≠j)
      (hi : FaceContact b (T z.val) i) : ¬FaceTouch b (T z.val) j :=
    contact_excludes_other_face b hL sides (shape _) (sub _)
      (fun k hk => z.property ⟨k,(unique k _ hk).symm⟩) hij hi
  obtain ⟨e,d,hed,⟨i,hi⟩,⟨j,hj⟩⟩ :=
    two_gap_owners b t f T (fun k => (corn k).1) small pair hinj hc sep
  let F := Finset.univ.image f
  have hf : F.card = 3 := by simp [F,Finset.card_image_of_injective _ f.injective]
  have ne : e.val ∉ F := by simpa [F] using e.property
  have nd : d.val ∉ F := by simpa [F] using d.property
  have ed : e.val ≠ d.val := fun h => hed (Subtype.ext h)
  have ned : e.val ∉ insert d.val F := by simp [ed,ne]
  have card : (insert e.val (insert d.val F)).card=5 := by
    rw [Finset.card_insert_of_notMem ned,Finset.card_insert_of_notMem nd,hf]
  rw [← card]
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact upright_of_contact b hL sides (shape _) (sub _) hi
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact upright_of_contact b hL sides (shape _) (sub _) hj
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
  rw [(corn k).2.2]
  exact ⟨UpTriangle.corner b k _ (corn k).1⟩

theorem three_nonup_of_cut_capacity {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (T : Fin n → Set Plane)
    (v : Fin 5 → Plane) (vinj : Function.Injective v) (cuts : ∀ i, IsCut b t (v i))
    (cover : ∀ i, ∃ z : Fin n, ¬Nonempty (UpTriangle b (T z)) ∧ v i ∈ T z)
    (cap : ∀ z, ¬Nonempty (UpTriangle b (T z)) → ∀ P Q R : Plane,
      IsCut b t P → IsCut b t Q → IsCut b t R → P≠Q → P≠R → Q≠R →
      P∈T z → Q∈T z → R∈T z → False) :
    3 ≤ (Finset.univ.filter (fun i => ¬Nonempty (UpTriangle b (T i)))).card := by
  classical
  choose o ho hm using cover
  let F := Finset.univ.filter (fun i => ¬Nonempty (UpTriangle b (T i)))
  have hF (i) : o i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ho i⟩
  let g (i : Fin 5) : F := ⟨o i,hF i⟩
  change 3 ≤ F.card
  by_contra hn
  have lt := lt_of_not_ge hn
  have hc : Fintype.card F * 2 < Fintype.card (Fin 5) := by
    rw [Fintype.card_coe,Fintype.card_fin]; omega
  obtain ⟨z,hz⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card g hc
  obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := Finset.two_lt_card_iff.mp hz
  have mem (a : Fin 5) (ha : g a = z) : v a ∈ T z.val :=
    (congrArg Subtype.val ha : o a=z.val) ▸ hm a
  exact cap z.val (Finset.mem_filter.mp z.property).2 _ _ _ (cuts i) (cuts j) (cuts k)
    (vinj.ne ij) (vinj.ne ik) (vinj.ne jk)
    (mem i (Finset.mem_filter.mp hi).2) (mem j (Finset.mem_filter.mp hj).2) (mem k (Finset.mem_filter.mp hk).2)

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

/-- Three side contacts of a non-upright tile away from all outer vertices give its exact
three vertices, in the side order of the outer triangle. -/
theorem nonup_support_points (b : AffineBasis (Fin 3) ℝ Plane) {L s : ℝ} (hL : 0 < L)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) {T : Set Plane}
    (shape : IsEquilateralTriangle s T) (hsub : T ⊆ convexHull ℝ (range b))
    (hmiss : ∀ i, b i ∉ T) (hnu : ¬ Nonempty (UpTriangle b T))
    (p : Fin 3 → Plane) (mem : ∀ i, p i ∈ T) (zero : ∀ i, b.coord i (p i) = 0) :
    Function.Injective p ∧ T = convexHull ℝ (range p) ∧ ∀ i j, i ≠ j → dist (p i) (p j) = s := by
  have hn (i : Fin 3) : ¬ FaceContact b T i := fun h => hnu (upright_of_contact b hL sides shape hsub h)
  obtain ⟨_,A,B,C,hAB,hBC,hCA,hT⟩ := shape
  let w : Fin 3 → Plane := ![A,B,C]
  have hw : T = convexHull ℝ (range w) := by
    simpa only [w, Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] using hT
  have dist_w (i j : Fin 3) (h : i ≠ j) : dist (w i) (w j) = s := by
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | exact hAB | exact hBC | exact hCA
            | exact (dist_comm _ _).trans hAB | exact (dist_comm _ _).trans hBC | exact (dist_comm _ _).trans hCA
  have wg (n : Fin 3) : w n ∈ T := hw ▸ subset_convexHull ℝ _ (mem_range_self n)
  have hg (i : Fin 3) : ∃ n, w n = p i := by
    have pos (n : Fin 3) : 0 ≤ b.coord i (w n) := by
      have h := hsub (wg n)
      rw [b.convexHull_eq_nonneg_coord] at h
      exact h i
    obtain ⟨n,hn0⟩ : ∃ n : Fin 3, b.coord i (w n) = 0 := by
      by_contra! nz
      have hh : convexHull ℝ (range w) ⊆ (b.coord i) ⁻¹' Ioi 0 := by
        apply convexHull_min _ ((convex_Ioi (0:ℝ)).affine_preimage _)
        rintro _ ⟨k,rfl⟩
        exact lt_of_le_of_ne (pos k) (nz k).symm
      exact (ne_of_gt (hh (hw ▸ mem i))) (zero i)
    refine ⟨n,?_⟩
    by_contra h
    exact hn i ⟨w n,wg n,p i,mem i,hn0,zero i,h⟩
  choose g eq using hg
  have pinj : Function.Injective p := by
    intro i j hij
    by_contra hn
    obtain ⟨k,hk⟩ := vertex_of_two_zeros b (p i) hn (zero i) (hij ▸ zero j)
    exact hmiss k (hk ▸ mem i)
  have ginj : Function.Injective g := fun i j hij => pinj ((eq i).symm.trans ((congrArg w hij).trans (eq j)))
  refine ⟨pinj, hw.trans (congrArg (convexHull ℝ) ?_), fun i j hij => ?_⟩
  · ext x
    constructor
    · rintro ⟨n,rfl⟩
      obtain ⟨i,rfl⟩ := Finite.surjective_of_injective ginj n
      exact ⟨i,(eq i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨g i,eq i⟩
  · rw [← eq i,← eq j]
    exact dist_w _ _ (ginj.ne hij)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- An equilateral triangle with one vertex on each side of an equilateral outer triangle
has the same directed side fraction on the three cyclically ordered sides. -/
theorem inscribed_equilateral (b : AffineBasis (Fin 3) ℝ Plane) {L : ℝ} (hL : 0 < L)
    (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {P Q R : Plane} (pi0 : b.coord i P = 0) (qj0 : b.coord j Q = 0) (rk0 : b.coord k R = 0)
    (h1 : dist P Q = dist Q R) (h2 : dist Q R = dist R P) :
    b.coord k P = b.coord i Q ∧ b.coord i Q = b.coord j R := by
  have su (F : Fin 3 → ℝ) : ∑ n, F n = F i + F j + F k := by
    have H : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
      ext n; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]; omega
    rw [H]; simp [hij,hik,hjk]; ring
  let x := b.coord k P
  let y := b.coord i Q
  let z := b.coord j R
  have sco (p : Plane) : b.coord i p+b.coord j p+b.coord k p=1 := by
    have h := b.sum_coord_apply_eq_one p
    rwa [su] at h
  have p1 : b.coord j P = 1-x := by dsimp [x]; linarith only [sco P,pi0]
  have q1 : b.coord k Q = 1-y := by dsimp [y]; linarith only [sco Q,qj0]
  have r1 : b.coord i R = 1-z := by dsimp [z]; linarith only [sco R,rk0]
  have d (p q : Plane) := equilateral_dist_sq b L sides p q
  simp only [su] at d
  have pq := d P Q
  have qr := d Q R
  have rp := d R P
  rw [h1] at pq
  rw [←h2] at rp
  have a := mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hL)) (pq.symm.trans qr)
  have c := mul_left_cancel₀ (ne_of_gt (sq_pos_of_pos hL)) (qr.symm.trans rp)
  simp only [pi0,qj0,rk0,p1,q1,r1] at a c
  let s := x+y+z
  have ax : (3-2*s)*(x-y)-s*(y-z)=0 := by
    dsimp [s]; dsimp [x,y,z] at *; linarith only [a,c]
  have ay : (3-s)*(y-z)+s*(x-y)=0 := by
    dsimp [s]; dsimp [x,y,z] at *; linarith only [a,c]
  have pos : 0 < (3-2*s)*(3-s) + s^2 := by nlinarith [sq_nonneg (s-3/2)]
  have e1 : ((3-2*s)*(3-s)+s^2)*(x-y)=0 := by linear_combination (3-s)*ax + s*ay
  have e2 : ((3-2*s)*(3-s)+s^2)*(y-z)=0 := by linear_combination (3-2*s)*ay - s*ax
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_left pos.ne'),
    sub_eq_zero.mp ((mul_eq_zero.mp e2).resolve_left pos.ne')⟩

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

private theorem cut_face (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) {p : Plane}
    (hc : IsCut b t p) : ∃ i, b.coord i p = 0 := by
  obtain ⟨u,v,uv,rfl⟩ := hc
  obtain ⟨i,iu,iv⟩ : ∃ i : Fin 3, i ≠ u ∧ i ≠ v := by fin_cases u <;> fin_cases v <;> decide
  exact ⟨i,by simp [cut_coord,iu,iv]⟩

private theorem cut_fraction (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) {p : Plane} (hc : IsCut b t p)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hp : b.coord i p = 0) :
    b.coord k p = t j ∨ 1-b.coord k p = t k := by
  obtain ⟨u,v,uv,rfl⟩ := hc
  have iu : i ≠ u := by
    rintro rfl
    simp [cut_coord,uv] at hp
    linarith [h1 i]
  have iv : i ≠ v := by
    rintro rfl
    simp [cut_coord,Ne.symm uv] at hp
    linarith [h0 u]
  have cases : (u=j ∧ v=k) ∨ (u=k ∧ v=j) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left; simp [cut_coord,Ne.symm uv]
  · right; simp [cut_coord,uv]

/-- Pairwise-distinct corner scales prevent any non-upright tile from containing three
distinct endpoints of the corner triangles' internal edges. -/
theorem no_three_cuts_on_nonup (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) (h1 : ∀ i, t i < 1) (hinj : Function.Injective t)
    {L s : ℝ} (hL : 0 < L) (sides : ∀ i j, i ≠ j → dist (b i) (b j) = L)
    {T : Set Plane} (shape : IsEquilateralTriangle s T) (hsub : T ⊆ convexHull ℝ (range b))
    (hmiss : ∀ i, b i ∉ T) (nu : ¬ Nonempty (UpTriangle b T)) {P Q R : Plane}
    (cp : IsCut b t P) (cq : IsCut b t Q) (cr : IsCut b t R) (pq : P ≠ Q) (pr : P ≠ R) (qr : Q ≠ R)
    (mp : P ∈ T) (mq : Q ∈ T) (mr : R ∈ T) : False := by
  obtain ⟨i,zi⟩ := cut_face b t cp
  obtain ⟨j,zj⟩ := cut_face b t cq
  obtain ⟨k,zk⟩ := cut_face b t cr
  have nc (i : Fin 3) : ¬ FaceContact b T i := fun H => nu (upright_of_contact b hL sides shape hsub H)
  have ij : i ≠ j := by rintro rfl; exact nc i ⟨_,mp,_,mq,zi,zj,pq⟩
  have ik : i ≠ k := by rintro rfl; exact nc i ⟨_,mp,_,mr,zi,zk,pr⟩
  have jk : j ≠ k := by rintro rfl; exact nc j ⟨_,mq,_,mr,zj,zk,qr⟩
  let p (n : Fin 3) := if n=i then P else if n=j then Q else R
  have eqi : p i = P := by simp [p]
  have eqj : p j = Q := by simp [p,Ne.symm ij]
  have eqk : p k = R := by simp [p,Ne.symm ik,Ne.symm jk]
  have all (n : Fin 3) : n=i ∨ n=j ∨ n=k := by omega
  have mem (n : Fin 3) : p n ∈ T := by
    rcases all n with H|H|H <;> subst n <;> simp [eqi,eqj,eqk,mp,mq,mr]
  have zero (n : Fin 3) : b.coord n (p n) = 0 := by
    rcases all n with H|H|H <;> subst n <;> simp [eqi,eqj,eqk,zi,zj,zk]
  obtain ⟨_,_,eqd⟩ := nonup_support_points b hL sides shape hsub hmiss nu p mem zero
  have d1 := eqd i j ij
  have d2 := eqd j k jk
  have d3 := eqd k i (Ne.symm ik)
  rw [eqi,eqj] at d1
  rw [eqj,eqk] at d2
  rw [eqk,eqi] at d3
  obtain ⟨xy,yz⟩ := inscribed_equilateral b hL sides ij ik jk zi zj zk (d1.trans d2.symm) (d2.trans d3.symm)
  have x := cut_fraction b t h0 h1 cp ij ik jk zi
  have y := cut_fraction b t h0 h1 cq jk (Ne.symm ij) (Ne.symm ik) zj
  have z := cut_fraction b t h0 h1 cr (Ne.symm ik) (Ne.symm jk) ij zk
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    first | exact hinj.ne ij (by linarith) | exact hinj.ne ik (by linarith) | exact hinj.ne jk (by linarith)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem upright_counts {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L) :
    5 ≤ (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card ∧
    3 ≤ (Finset.univ.filter (fun i => ¬Nonempty (UpTriangle b (T i)))).card := by
  classical
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have h0 (i) := (corn i).1
  have sub (j) : T j ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ j
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  refine ⟨five_upright b t f T side shape sub L hL sides corn unique small pair inj res,?_⟩
  obtain ⟨v,vi,vc⟩ := five_distinct_cuts b t h0 small inj pair
  apply three_nonup_of_cut_capacity b t T v vi vc
  · intro i
    obtain ⟨j,k,hjk,he⟩ := vc i
    rw [he]
    exact cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis
      (fun z => ⟨h0 z,small z,(corn z).2.2⟩) j k hjk
  · intro z nu
    have miss (i) : b i ∉ T z := by
      intro h
      have e := unique i z h
      apply nu
      rw [e,(corn i).2.2]
      exact ⟨UpTriangle.corner _ _ _ (h0 i)⟩
    intro P Q R cp cq cr pq pr qr mp mq mr
    exact no_three_cuts_on_nonup b t h0 small inj hL sides (shape _) (sub _) miss nu cp cq cr pq pr qr mp mq mr

/-- Each perfect dissection has at least five upright and three other tiles. -/
theorem eight_le_of_dissection {n : ℕ} (hn : 2 ≤ n) (h : HasPerfectDissection n) : 8 ≤ n := by
  classical
  obtain ⟨b,side,T,f,t,shape,cov,dis,per,corn,un,L,hL,sides⟩ := dissection_corners_equilateral hn h
  obtain ⟨hu,hd⟩ := upright_counts b t f T side shape cov dis per corn un hL sides
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => Nonempty (UpTriangle b (T i)))
  simp only [Finset.card_univ,Fintype.card_fin] at total
  omega

theorem not_seven : ¬ HasPerfectDissection 7 := fun h => by
  have := eight_le_of_dissection (by decide : 2 ≤ 7) h
  omega

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- A boundary upright triangle containing the two cut points of a gap has exactly
the missing width and its two nonzero barycentric lower bounds are the adjacent scales. -/
theorem gap_owner_dimensions (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (h0 : ∀ i, 0 < t i) {T : Set Plane} (U : UpTriangle b T) (sub : T ⊆ convexHull ℝ (range b))
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (left : cutPoint b t j k ∈ T) (right : cutPoint b t k j ∈ T)
    (dis : ∀ n, Disjoint (interior T)
      (interior (homothety (b n) (t n) '' convexHull ℝ (range b)))) :
    U.a i = 0 ∧ U.a k = t j ∧ U.a j = t k ∧ U.g = 1-t j-t k := by
  have vg (n) : U.v n ∈ T :=
    (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self n))
  have coord_pos {p : Plane} (hp : p ∈ T) (n) : 0 ≤ b.coord n p := by
    have h := sub hp
    rw [b.convexHull_eq_nonneg_coord] at h
    exact h n
  have al (n) : 0 ≤ U.a n := by
    obtain ⟨m,hm⟩ : ∃ m : Fin 3, n ≠ m := by fin_cases n <;> decide
    simpa [U.coords,hm] using coord_pos (vg m) n
  have ai : U.a i = 0 := by
    have l := (U.mem_iff _).1 left i
    simp [cut_coord,ij,ik] at l
    exact le_antisymm l (al i)
  have r (j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (cut : cutPoint b t j k ∈ T) : U.a k = t j := by
    have su (x : Plane) : b.coord i x + b.coord j x + b.coord k x = 1 := by
      have u : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
        ext n; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]; omega
      have l := b.sum_coord_apply_eq_one x
      rw [u] at l
      simpa [ij,ik,jk,add_assoc] using l
    let C := UpTriangle.corner b j (t j) (h0 j)
    have ak : U.a k ≤ t j := by
      simpa [cut_coord,Ne.symm jk] using (U.mem_iff _).1 cut k
    have inC {p : Plane} (hp : p ∈ T) (jpos : 1-t j ≤ b.coord j p) :
        p ∈ homothety (b j) (t j) '' convexHull ℝ (range b) := by
      apply (C.mem_iff p).2
      intro n
      by_cases h : n = j
      · subst n; simpa [C,UpTriangle.corner] using jpos
      · simpa [C,UpTriangle.corner,h] using coord_pos hp n
    have X := inC cut (by simp [cut_coord,jk])
    have Y : U.v j ∈ homothety (b j) (t j) '' convexHull ℝ (range b) := by
      apply inC (vg j)
      have l := su (U.v j)
      simp [U.coords,ij,Ne.symm jk,ai] at l ⊢
      linarith
    have he := U.inter_subsingleton C (dis j) (show U.v j ∈ T ∩ _ from ⟨vg j,Y⟩) ⟨cut,X⟩
    simpa [U.coords,cut_coord,Ne.symm jk] using congrArg (b.coord k) he
  have ak := r j k ij ik jk left
  have aj := r k j ik ij (Ne.symm jk) right
  refine ⟨ai,ak,aj,?_⟩
  have u : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
    ext n; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]; omega
  have h := U.sum_lower
  rw [u] at h
  simp [ij,ik,jk,ai,aj,ak] at h
  linarith

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- If a boundary gap has just one tile contributing a nontrivial interval, that tile
contains both ends of the gap. -/
theorem unique_gap_owner_ends {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (e : {j : Fin n // j ∉ range f})
    (h0 : ∀ i, 0 < t i) (small : ∀ i, t i < 1) (pair : ∀ i j, i≠j → t i+t j ≤ 1)
    (cov : clipped b t = ⋃ j : {j : Fin n // j ∉ range f}, T j.val)
    (closed : IsClosed (T e.val)) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (gap : t j+t k < 1) (un : ∀ z : {j : Fin n // j ∉ range f}, z ≠ e → ¬ FaceContact b (T z.val) i) :
    cutPoint b t j k ∈ T e.val ∧ cutPoint b t k j ∈ T e.val := by
  let p := cutPoint b t j k
  let q := cutPoint b t k j
  have hpq : p ≠ q := by
    intro eq
    have h := congrArg (b.coord j) eq
    simp [p,q,cut_coord,jk] at h
    linarith
  let F : ℝ → Plane := lineMap p q
  let E := openSegment ℝ p q
  have sub : E ⊆ clipped b t := (clipped_convex b t).openSegment_subset
    (extremePoints_subset (cut_extreme b t h0 small pair jk))
    (extremePoints_subset (cut_extreme b t h0 small pair (Ne.symm jk)))
  have zero (s : ℝ) : b.coord i (F s) = 0 := by
    simp [F,p,q,apply_lineMap,cut_coord,ij,ik]
  let B := ⋃ z : {z : {z : Fin n // z ∉ range f} // z ≠ e},
    {x : Plane | x ∈ T z.val.val ∧ b.coord i x = 0}
  have fin : B.Finite := by
    apply finite_iUnion
    intro z
    apply Subsingleton.finite
    intro x hx y hy
    by_contra! ne
    exact un z.val z.property ⟨x,hx.1,y,hy.1,hx.2,hy.2,ne⟩
  have fi : Function.Injective F := lineMap_injective ℝ hpq
  have cnt := (fin.preimage fi.injOn).countable.dense_compl ℝ
  have op := cnt.open_subset_closure_inter (isOpen_Ioo (a:=(0:ℝ)) (b:=1))
  have cont : Continuous F := by dsimp [F]; fun_prop
  have D := closed.preimage cont
  have hh : Ioo (0:ℝ) 1 ∩ (F ⁻¹' B)ᶜ ⊆ F ⁻¹' T e.val := by
    rintro s ⟨hs,nb⟩
    have hE : F s ∈ E := by
      rw [show E=openSegment ℝ p q from rfl,openSegment_eq_image_lineMap]
      exact ⟨s,hs,rfl⟩
    obtain ⟨z,hz⟩ := mem_iUnion.mp (cov ▸ sub hE)
    by_cases he : z=e
    · exact he ▸ hz
    · exact False.elim (nb (mem_iUnion.mpr ⟨⟨z,he⟩,hz,zero s⟩))
  have all := closure_minimal (op.trans (closure_minimal hh D)) D
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at all
  have hp := all (show (0:ℝ) ∈ Icc 0 1 by simp)
  have hq := all (show (1:ℝ) ∈ Icc 0 1 by simp)
  simpa [F,p,q] using And.intro hp hq

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

structure StrictSevenOwners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) where
  p : Fin 3 → Fin n
  p_out : ∀ i, p i ∉ range f
  p_inj : Function.Injective p
  U : ∀ i, UpTriangle b (T (p i))
  contact : ∀ i, FaceContact b (T (p i)) i
  e : Fin n
  E : UpTriangle b (T e)
  eout : e ∉ range f
  eother : e ∉ range p
  dims : ∀ i j k, i≠j → i≠k → j≠k → 0<E.a i →
    (U i).a i=0 ∧ (U i).a k=t j ∧ (U i).a j=t k ∧ (U i).g=1-t j-t k
  strict : ∀ i j, i≠j → t i+t j<1
  exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z∈range f ∨ z∈range p ∨ z=e

open Classical in
theorem strict_seven_owners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    (strict : ∀ i j, i≠j → t i+t j<1)
    (upCard : (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card = 7) : Nonempty (StrictSevenOwners b t f T) := by
  classical
  let G := Finset.univ.filter (fun i : Fin n => Nonempty (UpTriangle b (T i)))
  have card : G.card = 7 := upCard
  obtain ⟨_,small,pair⟩ := corner_scales b T f t dis per corn
  have h0 (i) := (corn i).1
  have sub (z) : T z ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ z
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  have rise {z : Fin n} {i : Fin 3} (hz : FaceContact b (T z) i) :=
    upright_of_contact b hL sides (shape z) (sub z) hz
  have sep (z : {z : Fin n // z ∉ range f}) {i j : Fin 3} (ij : i≠j) (h : FaceContact b (T z.val) i) :
      ¬ FaceTouch b (T z.val) j := contact_excludes_other_face b hL sides (shape _) (sub _)
        (fun i H => z.property ⟨i,(unique i _ H).symm⟩) ij h
  have touch {D : Set Plane} {i : Fin 3} (h : FaceContact b D i) : FaceTouch b D i := by
    obtain ⟨x,hx,_,_,xz,_,_⟩ := h
    exact ⟨x,hx,xz⟩
  have owners (i : Fin 3) : ∃ z : {z : Fin n // z ∉ range f}, FaceContact b (T z.val) i := by
    obtain ⟨j,k,ij,ik,jk⟩ : ∃ j k : Fin 3, i≠j ∧ i≠k ∧ j≠k := by fin_cases i <;> decide
    exact gap_owner b t f T h0 small pair res ij ik jk (strict j k jk)
  choose owner contact using owners
  let p (i : Fin 3) : Fin n := (owner i).val
  have inj : Function.Injective p := by
    intro i j eq
    by_contra h
    have Q : owner i = owner j := Subtype.ext eq
    exact sep (owner i) h (contact i) (Q ▸ touch (contact j))
  have nu (i) : Nonempty (UpTriangle b (T (p i))) := rise (contact i)
  let U (i : Fin 3) := Classical.choice (nu i)
  have fc (i) : Nonempty (UpTriangle b (T (f i))) := by
    rw [(corn i).2.2]; exact ⟨UpTriangle.corner b i _ (h0 i)⟩
  let F := Finset.univ.image f
  let P := Finset.univ.image p
  have disj : Disjoint F P := by
    apply Finset.disjoint_left.mpr
    intro z hz hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact (owner i).property (by simpa [F] using hz)
  have Fcard : F.card=3 := by simp [F,Finset.card_image_of_injective _ f.injective]
  have Pcard : P.card=3 := by simp [P,Finset.card_image_of_injective _ inj]
  have fpcard : (F ∪ P).card=6 := by rw [Finset.card_union_of_disjoint disj,Fcard,Pcard]
  have inc : F ∪ P ⊆ G := by
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact fc i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨U i⟩
  obtain ⟨e,eg,egap⟩ := Finset.exists_mem_notMem_of_card_lt_card (show (F∪P).card<G.card by omega)
  have ee : Nonempty (UpTriangle b (T e)) := (Finset.mem_filter.mp eg).2
  let E := ee.some
  have ef : e∉range f := by intro h; exact egap (Finset.mem_union_left _ (by simpa [F] using h))
  have ep : e∉range p := by intro h; exact egap (Finset.mem_union_right _ (by simpa [P] using h))
  have full : insert e (F∪P)=G := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset eg inc)
    rw [Finset.card_insert_of_notMem egap,fpcard,card]
  have exhaust (z) (h : Nonempty (UpTriangle b (T z))) : z∈range f ∨ z∈range p ∨ z=e := by
    have hz : z∈G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [←full] at hz
    rcases Finset.mem_insert.mp hz with rfl|hh
    · exact Or.inr (Or.inr rfl)
    · have H : z∈range f ∨ z∈range p := by simpa [F,P] using hh
      tauto
  refine ⟨⟨p,fun i => (owner i).property,inj,U,contact,e,E,ef,ep,?_,strict,exhaust⟩⟩
  intro i j k ij ik jk interior
  have uniq (z : {z : Fin n // z ∉ range f}) (ne : z≠owner i) (hz : FaceContact b (T z.val) i) : False := by
    rcases (exhaust z.val (rise hz)).resolve_left z.property with ⟨l,le⟩ | ze
    · have eq : owner l = z := Subtype.ext le
      have li : l ≠ i := fun h => ne (h ▸ eq.symm)
      exact sep (owner l) li (contact l) (eq ▸ touch hz)
    · obtain ⟨x,hx,zx⟩ := touch hz
      have bound := (E.mem_iff x).mp (ze ▸ hx) i
      linarith
  have ends := unique_gap_owner_ends b t f T (owner i) h0 small pair res (equilateral_closed (shape _))
    ij ik jk (strict j k jk) uniq
  apply gap_owner_dimensions b t h0 (U i) (sub _) ij ik jk ends.1 ends.2
  intro a
  rw [←(corn a).2.2]
  exact dis _ _ fun eq => (owner i).property ⟨a,eq.symm⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

structure AnyStrictBoundaryConfig {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) where
  p : Fin 3 → Fin n
  p_out : ∀ i, p i ∉ range f
  p_inj : Function.Injective p
  U : ∀ i, UpTriangle b (T (p i))
  contact : ∀ i, FaceContact b (T (p i)) i
  dims : ∀ i j k, i≠j → i≠k → j≠k →
    (U i).a i=0 ∧ (U i).a k=t j ∧ (U i).a j=t k ∧ (U i).g=1-t j-t k
  strict : ∀ i j, i≠j → t i+t j<1
  exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z∈range f ∨ z∈range p

open Classical in
theorem any_strict_boundary_config {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    (strict : ∀ i j, i≠j → t i+t j<1)
    (upCard : (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card ≤ 6) : Nonempty (AnyStrictBoundaryConfig b t f T) := by
  classical
  let G := Finset.univ.filter (fun i : Fin n => Nonempty (UpTriangle b (T i)))
  have card : G.card ≤ 6 := upCard
  obtain ⟨_,small,pair⟩ := corner_scales b T f t dis per corn
  have h0 (i) := (corn i).1
  have sub (z) : T z ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ z
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  have rise {z : Fin n} {i : Fin 3} (hz : FaceContact b (T z) i) :=
    upright_of_contact b hL sides (shape z) (sub z) hz
  have sep (z : {z : Fin n // z ∉ range f}) {i j : Fin 3} (ij : i≠j) (h : FaceContact b (T z.val) i) :
      ¬ FaceTouch b (T z.val) j := contact_excludes_other_face b hL sides (shape _) (sub _)
        (fun i H => z.property ⟨i,(unique i _ H).symm⟩) ij h
  have touch {D : Set Plane} {i : Fin 3} (h : FaceContact b D i) : FaceTouch b D i := by
    obtain ⟨x,hx,_,_,xz,_,_⟩ := h
    exact ⟨x,hx,xz⟩
  have owners (i : Fin 3) : ∃ z : {z : Fin n // z ∉ range f}, FaceContact b (T z.val) i := by
    obtain ⟨j,k,ij,ik,jk⟩ : ∃ j k : Fin 3, i≠j ∧ i≠k ∧ j≠k := by fin_cases i <;> decide
    exact gap_owner b t f T h0 small pair res ij ik jk (strict j k jk)
  choose owner contact using owners
  let p (i : Fin 3) : Fin n := (owner i).val
  have inj : Function.Injective p := by
    intro i j eq
    by_contra h
    have Q : owner i = owner j := Subtype.ext eq
    exact sep (owner i) h (contact i) (Q ▸ touch (contact j))
  have nu (i) : Nonempty (UpTriangle b (T (p i))) := rise (contact i)
  let U (i : Fin 3) := Classical.choice (nu i)
  have fc (i) : Nonempty (UpTriangle b (T (f i))) := by
    rw [(corn i).2.2]; exact ⟨UpTriangle.corner b i _ (h0 i)⟩
  let F := Finset.univ.image f
  let P := Finset.univ.image p
  have disj : Disjoint F P := by
    apply Finset.disjoint_left.mpr
    intro z hz hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact (owner i).property (by simpa [F] using hz)
  have Fcard : F.card=3 := by simp [F,Finset.card_image_of_injective _ f.injective]
  have Pcard : P.card=3 := by simp [P,Finset.card_image_of_injective _ inj]
  have fpcard : (F ∪ P).card=6 := by rw [Finset.card_union_of_disjoint disj,Fcard,Pcard]
  have inc : F ∪ P ⊆ G := by
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact fc i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨U i⟩
  have full := Finset.eq_of_subset_of_card_le inc (by rw [fpcard]; exact card)
  have exhaust (z) (h : Nonempty (UpTriangle b (T z))) : z∈range f ∨ z∈range p := by
    have hz : z∈G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [←full] at hz
    simpa [F,P] using hz
  refine ⟨⟨p,fun i => (owner i).property,inj,U,contact,?_,strict,exhaust⟩⟩
  intro i j k ij ik jk
  have uniq (z : {z : Fin n // z ∉ range f}) (ne : z≠owner i) (hz : FaceContact b (T z.val) i) : False := by
    obtain ⟨l,le⟩ := (exhaust z.val (rise hz)).resolve_left z.property
    have eq : owner l = z := Subtype.ext le
    have li : l ≠ i := fun h => ne (h ▸ eq.symm)
    exact sep (owner l) li (contact l) (eq ▸ touch hz)
  have ends := unique_gap_owner_ends b t f T (owner i) h0 small pair res (equilateral_closed (shape _))
    ij ik jk (strict j k jk) uniq
  apply gap_owner_dimensions b t h0 (U i) (sub _) ij ik jk ends.1 ends.2
  intro a
  rw [←(corn a).2.2]
  exact dis _ _ fun eq => (owner i).property ⟨a,eq.symm⟩

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

private theorem dense_compl_line (y z : Plane) : Dense ((line[ℝ,y,z] : Set Plane)ᶜ) := by
  rw [dense_iff_closure_eq,closure_compl]
  suffices hempty : interior (line[ℝ,y,z] : Set Plane) = ∅ by rw [hempty,compl_empty]
  apply not_nonempty_iff_eq_empty.mp
  intro hn
  have ha := (line[ℝ,y,z]).convex.interior_nonempty_iff_affineSpan_eq_top.1 hn
  rw [AffineSubspace.affineSpan_coe] at ha
  have hv := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ Plane Plane ha
  have hd := (collinear_pair ℝ y z).finrank_le_one
  rw [hv] at hd
  norm_num [Plane] at hd

private theorem line_closed (y z : Plane) : IsClosed (line[ℝ,y,z] : Set Plane) :=
  (line[ℝ,y,z]).isClosed_direction_iff.mp (line[ℝ,y,z]).direction.closed_of_finiteDimensional

/-- A convex planar region cannot be split into two closed regions with only countably many contacts. -/
theorem uncountable_inter_of_convex_union {U V : Set Plane} (hU : IsClosed U) (hV : IsClosed V)
    (hc : Convex ℝ (U ∪ V)) (ho : (interior U).Nonempty) {y : Plane} (hy : y ∈ V) (hyu : y ∉ U) :
    ¬ (U ∩ V).Countable := by
  intro hn
  let := hn.to_subtype
  let C (z : ↥(U ∩ V)) : Set Plane := (line[ℝ,y,z.val] : Set Plane)ᶜ
  have dense : Dense (⋂ z, C z) := dense_iInter_of_isOpen
    (fun z => (line_closed y z.val).isOpen_compl) (fun z => dense_compl_line y z.val)
  obtain ⟨x,hx,hxu⟩ := dense.exists_mem_open isOpen_interior ho
  have hsub := hc.segment_subset (x := y) (y := x) (Or.inr hy) (Or.inl (interior_subset hxu))
  obtain ⟨z,hz,hu,hv⟩ := isPreconnected_closed_iff.mp (convex_segment (𝕜 := ℝ) y x).isPreconnected
    U V hU hV hsub ⟨x,right_mem_segment ..,interior_subset hxu⟩ ⟨y,left_mem_segment ..,hy⟩
  have hzline : z ∈ line[ℝ,y,x] := (line[ℝ,y,x]).convex.segment_subset
    (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..) hz
  have hne : z ≠ y := fun e => hyu (e ▸ hu)
  have hw := affineSpan_pair_eq_of_right_mem_of_ne hzline hne
  apply (mem_iInter.mp hx (⟨z,hu,hv⟩ : ↥(U ∩ V)))
  change x ∈ line[ℝ,y,z]
  rw [hw]
  exact right_mem_affineSpan_pair ..

/-- Any property propagated by two distinct common points holds throughout a finite triangular tiling. -/
theorem propagate_across_sides {n : ℕ} {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i))
    (hc : Convex ℝ (⋃ i,T i))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (P : Fin n → Prop) (start : ∃ i, P i)
    (step : ∀ i j, P i → (∃ x ∈ T i ∩ T j, ∃ y ∈ T i ∩ T j, x ≠ y) → P j) :
    ∀ i, P i := by
  classical
  intro j
  by_contra hj
  let A := {i : Fin n // P i}
  let B := {i : Fin n // ¬ P i}
  let U := ⋃ i : A, T i.val
  let V := ⋃ i : B, T i.val
  have hu : IsClosed U := isClosed_iUnion_of_finite fun i => equilateral_closed (shape i.val)
  have hv : IsClosed V := isClosed_iUnion_of_finite fun i => equilateral_closed (shape i.val)
  have eq : (⋃ i, T i) = U ∪ V := by
    ext x
    constructor
    · rintro hx
      obtain ⟨m,hm⟩ := mem_iUnion.mp hx
      by_cases hh : P m
      · exact Or.inl (mem_iUnion.mpr ⟨⟨m,hh⟩,hm⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨m,hh⟩,hm⟩)
    · rintro (h | h) <;> obtain ⟨m,hm⟩ := mem_iUnion.mp h <;> exact mem_iUnion.mpr ⟨m.val,hm⟩
  obtain ⟨a,ha⟩ := start
  have hop : (interior U).Nonempty := (equilateral_interior_nonempty (shape a)).mono
    (interior_mono (subset_iUnion (fun i : A => T i.val) ⟨a,ha⟩))
  obtain ⟨y,hy⟩ := equilateral_interior_nonempty (shape j)
  have hyV : y ∈ V := mem_iUnion.mpr ⟨⟨j,hj⟩,interior_subset hy⟩
  have hyU : y ∉ U := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have hd := (dis i.val j (fun e => hj (e ▸ i.property))).closure_left isOpen_interior
    have cv : Convex ℝ (T i.val) := by
      obtain ⟨_,x,y,z,_,_,_,hull⟩ := shape i.val
      rw [hull]
      exact convex_convexHull _ _
    rw [cv.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty (shape i.val))] at hd
    exact disjoint_left.mp hd (subset_closure hi) hy
  apply uncountable_inter_of_convex_union hu hv (eq ▸ hc) hop hyV hyU
  have hf (a : A) (b : B) : (T a.val ∩ T b.val).Finite := by
    apply Subsingleton.finite
    by_contra! h
    exact b.property (step a.val b.val a.property h)
  apply ((finite_iUnion (fun a : A => finite_iUnion (fun b : B => hf a b))).subset ?_).countable
  rintro x ⟨hxA,hxB⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp hxA
  obtain ⟨b,hb⟩ := mem_iUnion.mp hxB
  exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,ha,hb⟩⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem triangle_coordinate_face (b : AffineBasis (Fin 3) ℝ Plane) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    convexHull ℝ (range b) ∩ {x | b.coord i x = 0} = segment ℝ (b j) (b k) := by
  ext x
  have hcoord (n : Fin 3) (t : ℝ) : b.coord n (lineMap (b j) (b k) t) =
      (1-t) * (if n = j then 1 else 0) + t * (if n = k then 1 else 0) := by
    simp [apply_lineMap, lineMap_apply_ring, b.coord_apply]
  constructor
  · rintro ⟨hx,h0⟩
    change b.coord i x = 0 at h0
    rw [b.convexHull_eq_nonneg_coord] at hx
    have hsum := b.sum_coord_apply_eq_one x
    rw [Fin.sum_univ_three] at hsum
    have h : b.coord j x + b.coord k x = 1 := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith
    rw [segment_eq_image_lineMap]
    refine ⟨b.coord k x, ⟨hx k, by linarith [hx j]⟩, b.ext_elem ?_⟩
    intro n
    rw [hcoord]
    have hn : n = i ∨ n = j ∨ n = k := by omega
    rcases hn with hn | hn | hn
    · rw [hn]
      simp [hij,hik,h0]
    · rw [hn]
      simp [hjk]
      linarith
    · rw [hn]
      simp [Ne.symm hjk]
  · intro hx
    refine ⟨(convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ _ (mem_range_self j)) (subset_convexHull ℝ _ (mem_range_self k)) hx,?_⟩
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t,_,rfl⟩ := hx
    change b.coord i (lineMap (b j) (b k) t) = 0
    simp [hcoord,hij,hik]

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem full_side_on_common_line {s t : ℝ} {U V : Set Plane}
    (hU : IsEquilateralTriangle s U) (hV : IsEquilateralTriangle t V)
    (dis : Disjoint (interior U) (interior V)) {x y : Plane}
    (hx : x ∈ U ∩ V) (hy : y ∈ U ∩ V) (hne : x ≠ y) :
    ∃ A ∈ U, ∃ B ∈ U, dist A B = s ∧ line[ℝ,x,y] = line[ℝ,A,B] := by
  have cv : Convex ℝ V := by
    obtain ⟨_,a,b,c,_,_,_,rfl⟩ := hV
    exact convex_convexHull _ _
  have reg : V ⊆ closure (interior V) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty hV)]
    exact subset_closure
  have d := (dis.closure_right isOpen_interior).mono_right reg
  obtain ⟨hs,P,Q,R,hPQ,hQR,hRP,hu⟩ := hU
  let b := triangleBasis (equilateral_independent hs hPQ hQR hRP)
  have hull : U = convexHull ℝ (range b) := by simpa only [b,triangleBasis_range] using hu
  let m := lineMap x y (1/2:ℝ)
  have hmV : m ∈ V := cv.segment_subset hx.2 hy.2 (lineMap_mem_segment ℝ _ _ (by norm_num))
  have hi : m ∉ interior U := fun h => disjoint_left.mp d h hmV
  have hex : ∃ i, b.coord i m ≤ 0 := by
    by_contra! h
    apply hi
    rwa [hull,b.interior_convexHull]
  obtain ⟨i,hi⟩ := hex
  have hxU := hull ▸ hx.1
  have hyU := hull ▸ hy.1
  have pos (z) (h : z ∈ convexHull ℝ (range b)) : 0 ≤ b.coord i z := by
    rw [b.convexHull_eq_nonneg_coord] at h
    exact h i
  have hx0 := pos x hxU
  have hy0 := pos y hyU
  have cm : b.coord i m = (b.coord i x + b.coord i y)/2 := by
    simp [m,apply_lineMap,lineMap_apply_ring]; ring
  obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    fin_cases i <;> decide
  have he := triangle_coordinate_face b hij hik hjk
  have on {p} (hp : p ∈ convexHull ℝ (range b)) (c : b.coord i p=0) : p ∈ line[ℝ,b j,b k] := by
    have h : p ∈ segment ℝ (b j) (b k) := he ▸ (show p ∈ _ ∩ {z | b.coord i z = 0} from ⟨hp,c⟩)
    exact (line[ℝ,b j,b k]).convex.segment_subset (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..) h
  have hv (l : Fin 3) : b l ∈ U := hull ▸ subset_convexHull ℝ (range b) (mem_range_self l)
  refine ⟨b j,hv j,b k,hv k,?_,affineSpan_pair_eq_of_mem_of_mem_of_ne (on hxU (by linarith))
    (on hyU (by linarith)) hne⟩
  have ac := (dist_comm P R).trans hRP
  fin_cases j <;> fin_cases k <;> simp_all [b,dist_comm]

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- A diameter presented as two points of an equilateral triangle is one of its sides. -/
theorem full_edge_frame {s : ℝ} {T : Set Plane} (hs : IsEquilateralTriangle s T)
    {A B : Plane} (hA : A ∈ T) (hB : B ∈ T) (hAB : dist A B = s) :
    ∃ C, dist C A = s ∧ dist C B = s ∧ T = convexHull ℝ {A,B,C} := by
  obtain ⟨h,p,q,r,hpq,hqr,hrp,rfl⟩ := hs
  have hpa := corner_of_full_distance h hpq hqr hrp hA hB hAB
  have hpb := corner_of_full_distance h hpq hqr hrp hB hA ((dist_comm _ _).trans hAB)
  have ne : A ≠ B := dist_pos.mp (hAB ▸ h)
  have rot (x y z : Plane) : ({x,y,z} : Set Plane) = {y,z,x} := by
    ext w; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  have swap (x y z : Plane) : ({x,y,z} : Set Plane) = {y,x,z} := by
    ext w; simp only [mem_insert_iff,mem_singleton_iff]; tauto
  simp only [mem_insert_iff,mem_singleton_iff] at hpa hpb
  rcases hpa with ep|ep|ep <;> rcases hpb with eq|eq|eq <;> subst A <;> subst B <;> first
    | contradiction
    | exact ⟨r,hrp,(dist_comm _ _).trans hqr,rfl⟩
    | exact ⟨r,(dist_comm _ _).trans hqr,hrp,congrArg (convexHull ℝ) (swap _ _ _)⟩
    | exact ⟨p,hpq,(dist_comm _ _).trans hrp,congrArg (convexHull ℝ) (rot _ _ _)⟩
    | exact ⟨p,(dist_comm _ _).trans hrp,hpq,congrArg (convexHull ℝ) ((rot _ _ _).trans (swap _ _ _))⟩
    | exact ⟨q,hqr,(dist_comm _ _).trans hpq,congrArg (convexHull ℝ) (rot _ _ _).symm⟩
    | exact ⟨q,(dist_comm _ _).trans hpq,hqr,congrArg (convexHull ℝ) ((rot _ _ _).symm.trans (swap _ _ _))⟩

theorem other_apex {s : ℝ} {A B C D : Plane} (h : 0 < s) (hab : dist A B = s)
    (hca : dist C A = s) (hcb : dist C B = s) (hda : dist D A = s) (hdb : dist D B = s) :
    D = C ∨ D = A+B-C := by
  have hab' : A ≠ B := dist_pos.mp (hab ▸ h)
  have hne : C ≠ A+B-C := by
    intro e
    have v : A-B = (2:ℝ) • (C-B) := by
      calc
        A-B = (A+B-C) + C - B - B := by abel
        _ = _ := by rw [←e,two_smul]; abel
    rw [dist_eq_norm,v,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2),
      ← dist_eq_norm,hcb] at hab
    linarith
  have hA : dist (A+B-C) A = s := by
    rw [dist_eq_norm,show A+B-C-A=B-C by abel,← dist_eq_norm, dist_comm,hcb]
  have hB : dist (A+B-C) B = s := by
    rw [dist_eq_norm,show A+B-C-B=A-C by abel,← dist_eq_norm, dist_comm,hca]
  exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp [Plane])
    hab' hne hca hA hda hcb hB hdb

/-- Two different equilateral tiles sharing a full edge are point reflections of each other. -/
theorem full_edge_reflection {s : ℝ} {U V : Set Plane} (hu : IsEquilateralTriangle s U)
    (hv : IsEquilateralTriangle s V) (hne : U ≠ V) {A B : Plane} (ha : A ∈ U ∩ V)
    (hb : B ∈ U ∩ V) (hab : dist A B = s) : V = (fun x => A+B-x) '' U := by
  obtain ⟨C,hca,hcb,hU⟩ := full_edge_frame hu ha.1 hb.1 hab
  obtain ⟨D,hda,hdb,hV⟩ := full_edge_frame hv ha.2 hb.2 hab
  have apex := (other_apex hu.1 hab hca hcb hda hdb).resolve_left
    (fun e => hne (hU.trans (e ▸ hV.symm)))
  let g : Plane →ᵃ[ℝ] Plane :=
    { toFun := fun x => A+B-x, linear := -LinearMap.id
      map_vadd' := by intro p v; change A+B-(v+p) = -v+(A+B-p); abel }
  change V = g '' U
  rw [hU,hV,AffineMap.image_convexHull]
  simp only [image_insert_eq,image_singleton]
  change convexHull ℝ {A,B,D} = convexHull ℝ {A+B-A,A+B-B,A+B-C}
  rw [show A+B-A=B by abel, show A+B-B=A by abel, ← apex]
  congr 1
  exact Set.insert_comm _ _ _

/-- The two distinct full-edge neighbors of a single equal-sized tile differ by a translation. -/
theorem neighbors_translate {s : ℝ} {U V W : Set Plane}
    (hu : IsEquilateralTriangle s U) (hv : IsEquilateralTriangle s V) (hw : IsEquilateralTriangle s W)
    (huv : U ≠ V) (huw : U ≠ W) {A B C D : Plane}
    (hA : A ∈ U ∩ V) (hB : B ∈ U ∩ V) (hab : dist A B = s)
    (hC : C ∈ U ∩ W) (hD : D ∈ U ∩ W) (hcd : dist C D = s) :
    ∃ v : Plane, W = (fun x => x+v) '' V := by
  refine ⟨(C+D)-(A+B),?_⟩
  rw [full_edge_reflection hu hv huv hA hB hab,full_edge_reflection hu hw huw hC hD hcd,
    Set.image_image]
  apply Set.image_congr
  intro x _
  abel

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

def IsAligned (U V : Set Plane) : Prop :=
  ∃ (r : ℝ) (w : Plane), r ≠ 0 ∧ V = (fun x => r • x + w) '' U

theorem IsAligned.refl (S : Set Plane) : IsAligned S S := ⟨1,0,by norm_num,by simp⟩

theorem IsAligned.trans {S U V : Set Plane} (h : IsAligned S U) (g : IsAligned U V) :
    IsAligned S V := by
  obtain ⟨r,w,hr,rfl⟩ := h
  obtain ⟨a,v,ha,rfl⟩ := g
  refine ⟨a*r,a • w+v,mul_ne_zero ha hr,?_⟩
  rw [image_image]
  apply image_congr
  intro x _
  simp [smul_add,mul_smul,add_assoc]

def scaleAt (r : ℝ) (w : Plane) : Plane →ᵃ[ℝ] Plane where
  toFun x := r • x+w
  linear := r • LinearMap.id
  map_vadd' p v := by
    change r • (v+p)+w=r • v+(r • p+w)
    rw [smul_add, add_assoc]

theorem aligned_of_two_contacts {s t : ℝ} {U V : Set Plane}
    (hU : IsEquilateralTriangle s U) (hV : IsEquilateralTriangle t V)
    (dis : Disjoint (interior U) (interior V)) {x y : Plane}
    (hx : x ∈ U ∩ V) (hy : y ∈ U ∩ V) (hne : x ≠ y) : IsAligned U V := by
  obtain ⟨A,hA,B,hB,hab,lineU⟩ := full_side_on_common_line hU hV dis hx hy hne
  obtain ⟨P,hP,Q,hQ,hpq,lineV⟩ := full_side_on_common_line hV hU dis.symm ⟨hx.2,hx.1⟩ ⟨hy.2,hy.1⟩ hne
  have eq := lineV.symm.trans lineU
  have pL : P ∈ line[ℝ,A,B] := eq ▸ left_mem_affineSpan_pair ℝ P Q
  have qL : Q ∈ line[ℝ,A,B] := eq ▸ right_mem_affineSpan_pair ℝ P Q
  obtain ⟨a,ha⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp pL
  obtain ⟨c,hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp qL
  let r := c-a
  have hr : r ≠ 0 := by
    intro e
    have h : c=a := sub_eq_zero.mp e
    have pq : P=Q := ha.symm.trans (h ▸ hc)
    exact (dist_pos.mp (hpq ▸ hV.1)) pq
  let w := P - r • A
  let F := scaleAt r w
  have fa : F A = P := by change r • A + (P-r • A) = P; abel
  have fb : F B = Q := by
    change r • B + (P-r • A) = Q
    rw [←ha,←hc,lineMap_apply_module,lineMap_apply_module]
    dsimp [r]; module
  have distF (p q : Plane) : dist (F p) (F q) = |r| * dist p q := by
    simp only [dist_eq_norm]
    change ‖(r • p+w)-(r • q+w)‖ = |r| * ‖p-q‖
    rw [add_sub_add_right_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs]
  obtain ⟨C,hca,hcb,hullU⟩ := full_edge_frame hU hA hB hab
  obtain ⟨R,hrp,hrq,hullV⟩ := full_edge_frame hV hP hQ hpq
  have scl := distF A B
  rw [fa,fb,hpq,hab] at scl
  have fcp : dist (F C) P=t := by rw [←fa,distF,hca,←scl]
  have fcq : dist (F C) Q=t := by rw [←fb,distF,hcb,←scl]
  rcases other_apex hV.1 hpq fcp fcq hrp hrq with tip | tip
  · refine ⟨r,w,hr,?_⟩
    change V = F '' U
    rw [hullU,hullV,AffineMap.image_convexHull,image_insert_eq,image_insert_eq,image_singleton,fa,fb,tip]
  · let v := P+Q-w
    let G := scaleAt (-r) v
    have flip (p : Plane) : G p = P+Q-F p := by
      change (-r) • p + (P+Q-w) = P+Q-(r • p+w)
      rw [neg_smul]
      abel
    have ga : G A=Q := by rw [flip,fa]; abel
    have gb : G B=P := by rw [flip,fb]; abel
    have gc : G C=R := (flip C).trans tip.symm
    refine ⟨-r,v,neg_ne_zero.mpr hr,?_⟩
    change V = G '' U
    rw [hullU,hullV,AffineMap.image_convexHull,image_insert_eq,image_insert_eq,image_singleton,ga,gb,gc,Set.insert_comm Q P]

theorem alignment_propagates {n : ℕ} {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i))
    (hc : Convex ℝ (⋃ i,T i))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    {S : Set Plane} (start : ∃ i, IsAligned S (T i)) : ∀ j, IsAligned S (T j) := by
  apply propagate_across_sides shape hc dis _ start
  intro i j hi hxy
  by_cases hij : i=j
  · exact hij ▸ hi
  obtain ⟨x,hx,y,hy,hne⟩ := hxy
  exact hi.trans (aligned_of_two_contacts (shape i) (shape j) (dis i j hij) hx hy hne)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653

namespace TriLower

/-- An inverted triangle with one upper bound on each of the three barycentric coordinates. -/
structure DownTriangle (b : AffineBasis (Fin 3) ℝ Plane) (T : Set Plane) where
  v : Fin 3 → Plane
  a : Fin 3 → ℝ
  g : ℝ
  pos : 0 < g
  hull : T = convexHull ℝ (range v)
  coords : ∀ i j, b.coord i (v j) = a i + if i=j then -g else 0

theorem orientations_of_aligned (b : AffineBasis (Fin 3) ℝ Plane) {T : Set Plane}
    (h : IsAligned (convexHull ℝ (range b)) T) :
    Nonempty (UpTriangle b T) ∨ Nonempty (DownTriangle b T) := by
  obtain ⟨r,w,hr,he⟩ := h
  let F := scaleAt r w
  let a (i : Fin 3) := b.coord i w - r*b.coord i 0
  let v (i : Fin 3) := F (b i)
  have hull : T = convexHull ℝ (range v) := by
    calc
      T = F '' convexHull ℝ (range b) := he
      _ = _ := by rw [image_convexHull,←Set.range_comp]; rfl
  have c (i j : Fin 3) : b.coord i (v j) = a i + if i=j then r else 0 := by
    have hv := (b.coord i).map_vadd w (r • (b j -ᵥ (0:Plane)))
    rw [LinearMap.map_smul, (b.coord i).linearMap_vsub] at hv
    change b.coord i (r • (b j-0)+w) = r*(b.coord i (b j)-b.coord i 0)+b.coord i w at hv
    change b.coord i (r • b j+w) = _
    rw [sub_zero,b.coord_apply] at hv
    rw [hv]
    dsimp [a]
    split_ifs <;> ring
  rcases lt_or_gt_of_ne hr with neg|pos
  · right
    exact ⟨⟨v,a,-r,neg_pos.mpr neg,hull,fun i j => by simpa using c i j⟩⟩
  · left
    exact ⟨⟨v,a,r,pos,hull,c⟩⟩

theorem orientations_of_tiling {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    {T : Fin n → Set Plane} {s : Fin n → ℝ} (shape : ∀ i, IsEquilateralTriangle (s i) (T i))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    {e : Fin n} {h : ℝ} {p : Plane} (hh : h ≠ 0)
    (corner : T e = homothety p h '' convexHull ℝ (range b)) (j : Fin n) :
    Nonempty (UpTriangle b (T j)) ∨ Nonempty (DownTriangle b (T j)) := by
  have hal : IsAligned (convexHull ℝ (range b)) (T e) := by
    refine ⟨h,p-h • p,hh,corner.trans ?_⟩
    apply Set.image_congr
    intro x _
    simp only [homothety_apply,vsub_eq_sub,vadd_eq_add,smul_sub]
    abel
  exact orientations_of_aligned b ((alignment_propagates shape (cov ▸ convex_convexHull _ _)
    dis ⟨e,hal⟩) j)

namespace DownTriangle
variable {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane} (D : DownTriangle b T)

theorem sum_upper : ∑ i, D.a i = 1+D.g := by
  have s := b.sum_coord_apply_eq_one (D.v 0)
  simp [D.coords,Finset.sum_add_distrib] at s
  linarith

theorem mem_iff (p : Plane) : p ∈ T ↔ ∀ i, b.coord i p ≤ D.a i := by
  conv_lhs => rw [D.hull]
  constructor
  · intro hp i
    apply convexHull_min _ (Convex.affine_preimage (b.coord i) (convex_Iic (D.a i))) hp
    rintro _ ⟨j,rfl⟩
    change b.coord i (D.v j) ≤ D.a i
    rw [D.coords]
    split_ifs <;> linarith [D.pos]
  · intro hp
    let w (i : Fin 3) := (D.a i-b.coord i p)/D.g
    have hw : ∑ i,w i=1 := by
      simp only [w,←Finset.sum_div, Finset.sum_sub_distrib,b.sum_coord_apply_eq_one,D.sum_upper]
      field_simp [D.pos.ne']
      ring
    have h := affineCombination_mem_convexHull (v:=D.v) (fun i _ => div_nonneg (sub_nonneg.mpr (hp i)) D.pos.le) hw
    let q := Finset.univ.affineCombination ℝ D.v w
    have he : q = p := by
      apply b.ext_elem
      intro i
      change b.coord i (Finset.univ.affineCombination ℝ D.v w) = _
      rw [Finset.univ.map_affineCombination D.v w hw, Finset.univ.affineCombination_eq_linear_combination _ _ hw]
      simp only [Function.comp_apply,D.coords,smul_eq_mul,mul_add,Finset.sum_add_distrib,
        ←Finset.sum_mul,hw,one_mul,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
      dsimp [w]
      field_simp [D.pos.ne']
      ring
    exact he ▸ h

theorem interior_of_lt {p : Plane} (hp : ∀ i, b.coord i p < D.a i) : p ∈ interior T := by
  let O := ⋂ i : Fin 3, (b.coord i) ⁻¹' Iio (D.a i)
  have hopen : IsOpen O := isOpen_iInter_of_finite fun i =>
    isOpen_Iio.preimage (continuous_barycentric_coord b i)
  exact interior_maximal (fun x hx => (D.mem_iff x).2 fun i => (mem_iInter.mp hx i).le)
    hopen (mem_iInter.mpr hp)

end DownTriangle
end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem tile_along_ray {n : ℕ} {T : Fin n → Set Plane}
    (ht : ∀ i, IsClosed (T i)) {x y : Plane} (hc : openSegment ℝ x y ⊆ ⋃ i, T i) :
    ∃ i, x ∈ T i ∧ ∃ z ∈ openSegment ℝ x y, z ∈ T i := by
  classical
  let I := {i : Fin n // (openSegment ℝ x y ∩ T i).Nonempty}
  let R := ⋃ i : I, T i.val
  have hR : IsClosed R := isClosed_iUnion_of_finite fun i => ht i.val
  have incl : openSegment ℝ x y ⊆ R := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hz)
    exact mem_iUnion.mpr ⟨⟨i,z,hz,hi⟩,hi⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (closure_minimal incl hR
    (segment_subset_closure_openSegment (left_mem_segment ℝ x y)))
  obtain ⟨z,hz,hzT⟩ := i.property
  exact ⟨i.val,hi,z,hz,hzT⟩

theorem below_at_strict_base {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    {k : Fin 3} {x : Plane} (U : UpTriangle b S) {s : ℝ} (hT : IsEquilateralTriangle s T)
    (dis : Disjoint (interior S) (interior T)) (hx : x ∈ T)
    (hk : b.coord k x = U.a k) (hs : ∀ i, i ≠ k → U.a i < b.coord i x)
    (p : Plane) (hp : p ∈ T) : b.coord k p ≤ U.a k := by
  have cv : Convex ℝ T := by
    obtain ⟨_,a,c,d,_,_,_,ht⟩ := hT
    rw [ht]; exact convex_convexHull _ _
  have reg : T ⊆ closure (interior T) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty hT)]
    exact subset_closure
  let O := ⋂ i : {i : Fin 3 // i ≠ k}, {z | U.a i.val < b.coord i.val z}
  have op : IsOpen O := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_barycentric_coord b i.val)
  have xin : x ∈ O := mem_iInter.mpr fun i => hs i.val i.property
  have xc := segment_subset_closure_openSegment (left_mem_segment ℝ x p)
  obtain ⟨z,hzO,hz⟩ := (mem_closure_iff.mp xc) O op xin
  by_contra! hgt
  apply disjoint_left.mp ((dis.closure_right isOpen_interior).mono_right reg) (U.interior_of_lt ?_)
    (cv.openSegment_subset hx hp hz)
  intro i
  by_cases he : i=k
  · subst i
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    rw [apply_lineMap,lineMap_apply_ring,hk]
    nlinarith [mul_pos ht.1 (sub_pos.mpr hgt)]
  · exact mem_iInter.mp hzO ⟨i,he⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem up_at_boundary {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3)
    {T : Fin n → Set Plane} (cl : ∀ j, IsClosed (T j))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (orient : ∀ j, Nonempty (UpTriangle b (T j)) ∨ Nonempty (DownTriangle b (T j)))
    {x : Plane} (zer : b.coord k x = 0) (pos : ∀ j, j ≠ k → 0 < b.coord j x)
    (nodown : ∀ j, Nonempty (DownTriangle b (T j)) → x ∉ T j) :
    ∃ j, ∃ U : UpTriangle b (T j), U.a k = 0 ∧ ∀ i, i ≠ k → U.a i < b.coord i x := by
  have hx : x ∈ convexHull ℝ (range b) := by
    rw [b.convexHull_eq_nonneg_coord]
    intro j
    by_cases h : j=k
    · exact h ▸ zer.ge
    · exact (pos j h).le
  have hv := subset_convexHull ℝ (range b) (mem_range_self k)
  obtain ⟨j,hxj,z,hz,hzj⟩ := tile_along_ray cl (cov ▸ (convex_convexHull ℝ _).openSegment_subset hx hv)
  obtain ⟨U⟩ := (orient j).resolve_right (fun h => nodown j h hxj)
  rw [openSegment_eq_image_lineMap] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have low : 0 ≤ U.a k := by
    obtain ⟨l,hl⟩ := exists_ne k
    have hv' : U.v l ∈ T j := (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self l))
    have hs := (cov ▸ subset_iUnion T j : T j ⊆ convexHull ℝ (range b)) hv'
    rw [b.convexHull_eq_nonneg_coord] at hs
    simpa [U.coords,Ne.symm hl] using hs k
  refine ⟨j,U,le_antisymm (zer ▸ (U.mem_iff x).1 hxj k) low, ?_⟩
  intro i hi
  have h := (U.mem_iff _).1 hzj i
  rw [apply_lineMap,lineMap_apply_ring,b.coord_apply,if_neg hi,mul_zero,add_zero] at h
  nlinarith [mul_pos ht.1 (pos i hi)]

theorem single_open_owner {D : Type*} (O : D → Set ℝ) (op : ∀ d, IsOpen (O d))
    (dis : ∀ i j, i ≠ j → Disjoint (O i) (O j)) {a b : ℝ} (h : a < b)
    (cover : Ioo a b ⊆ ⋃ i,O i) : ∃ i, Ioo a b ⊆ O i := by
  obtain ⟨x,hx⟩ := (Set.nonempty_Ioo.mpr h)
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
  let R := ⋃ j : {j : D // j ≠ i}, O j.val
  have opR : IsOpen R := isOpen_iUnion fun j => op j.val
  have dr : Disjoint (O i) R := by
    apply Set.disjoint_left.mpr
    intro z hzi hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact Set.disjoint_left.mp (dis i j.val j.property.symm) hzi hj
  have cov : Ioo a b ⊆ O i ∪ R := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cover hz)
    by_cases h : j=i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)
  exact ⟨i, (convex_Ioo a b).isPreconnected.subset_left_of_subset_union (op i) opR dr cov ⟨x,hx,hi⟩⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem one_tile_of_local_coverage {D : Type*} (T : D → Set Plane) {F : ℝ → Plane}
    (hF : Function.Injective F) (hs : ∀ i j, i ≠ j → (T i ∩ T j).Subsingleton)
    (hc : Ioo (0:ℝ) 1 ⊆ ⋃ i, interior (F ⁻¹' T i)) : ∃ i, Ioo (0:ℝ) 1 ⊆ F ⁻¹' T i := by
  let O i := interior (F ⁻¹' T i)
  have dis (i j : D) (hne : i ≠ j) : Disjoint (O i) (O j) := by
    by_contra! h
    obtain ⟨a,c,hac,hsub⟩ := (show IsOpen (O i ∩ O j) from isOpen_interior.inter isOpen_interior).exists_Ioo_subset
      (Set.not_disjoint_iff_nonempty_inter.mp h)
    have bound : F '' Ioo a c ⊆ T i ∩ T j := by
      rintro _ ⟨r,hr,rfl⟩
      exact ⟨(interior_subset (s := F ⁻¹' T i) (hsub hr).1), (interior_subset (s := F ⁻¹' T j) (hsub hr).2)⟩
    exact (Ioo_infinite hac).image hF.injOn ((hs i j hne).finite.subset bound)
  obtain ⟨d,hd⟩ := single_open_owner O (fun _ => isOpen_interior) dis (by norm_num) hc
  exact ⟨d,hd.trans interior_subset⟩

/-- If a boundary segment has no inverted tile at any interior point, one upright tile contains both ends. -/
theorem one_upright_on_clear_boundary {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3)
    {T : Fin n → Set Plane} (cl : ∀ j, IsClosed (T j))
    (cov : (⋃ j,T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (orient : ∀ j, Nonempty (UpTriangle b (T j)) ∨ Nonempty (DownTriangle b (T j)))
    {p q : Plane} (hpq : p ≠ q) (pk : b.coord k p=0) (qk : b.coord k q=0)
    (hpos : ∀ x ∈ openSegment ℝ p q, ∀ i, i ≠ k → 0 < b.coord i x)
    (clear : ∀ x ∈ openSegment ℝ p q, ∀ j, Nonempty (DownTriangle b (T j)) → x ∉ T j) :
    ∃ j, Nonempty (UpTriangle b (T j)) ∧ segment ℝ p q ⊆ T j := by
  classical
  let D := {i : Fin n // Nonempty (UpTriangle b (T i))}
  let F : ℝ → Plane := lineMap p q
  have fz (t : ℝ) : b.coord k (F t)=0 := by
    simp [F,apply_lineMap,pk,qk]
  have hi (u v : D) (h : u≠v) : (T u.val ∩ T v.val).Subsingleton := by
    exact u.property.some.inter_subsingleton v.property.some (dis u.val v.val (fun e => h (Subtype.ext e)))
  have cover : Ioo (0:ℝ) 1 ⊆ ⋃ i : D, interior (F ⁻¹' T i.val) := by
    intro t ht
    have hopen : F t ∈ openSegment ℝ p q := lineMap_mem_openSegment _ _ _ ht
    obtain ⟨j,U,uk,hs⟩ := up_at_boundary b k cl cov orient (fz t) (hpos _ hopen) (clear _ hopen)
    let O := ⋂ i : {i : Fin 3 // i ≠ k}, {r : ℝ | U.a i.val < b.coord i.val (F r)}
    have op : IsOpen O := isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      ((continuous_barycentric_coord b i.val).comp (lineMap p q : ℝ →ᵃ[ℝ] Plane).continuous_of_finiteDimensional)
    have sub : O ⊆ F ⁻¹' T j := by
      intro r hr
      apply (U.mem_iff _).2
      intro i
      by_cases eq : i=k
      · simp [eq,uk,fz]
      · exact (mem_iInter.mp hr ⟨i,eq⟩).le
    exact mem_iUnion.mpr ⟨⟨j,⟨U⟩⟩,interior_maximal sub op (mem_iInter.mpr fun i => hs i.val i.property)⟩
  obtain ⟨d,h⟩ := one_tile_of_local_coverage (fun j : D => T j.val) (AffineMap.lineMap_injective ℝ hpq) hi cover
  have sub : openSegment ℝ p q ⊆ T d.val := by
    rw [openSegment_eq_image_lineMap]
    rintro _ ⟨r,hr,rfl⟩
    exact h hr
  exact ⟨d.val,d.property,segment_subset_closure_openSegment.trans (closure_minimal sub (cl d.val))⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- If inverted tiles can meet an outside side only at its two corner cut points,
the whole gap between them belongs to one noncorner upright tile. -/
theorem only_gap_owner_from_down_points {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3 → ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane)
    (cl : ∀ j, IsClosed (T j)) (cov : (⋃ j,T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (orient : ∀ e, Nonempty (UpTriangle b (T e)) ∨ Nonempty (DownTriangle b (T e)))
    (h0 : ∀ i,0<t i) (h1 : ∀ i,t i<1)
    (corn : ∀ i, T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) (gap : t j+t k<1)
    (points : ∀ e, Nonempty (DownTriangle b (T e)) → ∀ x ∈ T e, b.coord i x=0 →
      x=cutPoint b t j k ∨ x=cutPoint b t k j) :
    ∃ e, ∃ U : UpTriangle b (T e), e ∉ range f ∧
      U.a i=0 ∧ U.a k=t j ∧ U.a j=t k ∧ U.g=1-t j-t k := by
  let p := cutPoint b t j k
  let q := cutPoint b t k j
  have pi : b.coord i p=0 := by simp [p,cut_coord,ij,ik]
  have qi : b.coord i q=0 := by simp [q,cut_coord,ij,ik]
  have pj : b.coord j p=1-t j := by simp [p,cut_coord,jk]
  have qj : b.coord j q=t k := by simp [q,cut_coord,jk]
  have pk : b.coord k p=t j := by simp [p,cut_coord,Ne.symm jk]
  have qk : b.coord k q=1-t k := by simp [q,cut_coord,Ne.symm jk]
  have pq : p≠q := by intro h; have u := congrArg (b.coord k) h; linarith
  have pos (x) (hx : x ∈ openSegment ℝ p q) (l : Fin 3) (hl : l≠i) : 0<b.coord l x := by
    rw [openSegment_eq_image_lineMap] at hx
    obtain ⟨r,hr,rfl⟩ := hx
    rw [apply_lineMap,lineMap_apply_ring]
    have u : l=j ∨ l=k := by omega
    rcases u with rfl|rfl
    · rw [pj,qj]
      exact add_pos (mul_pos (sub_pos.mpr hr.2) (sub_pos.mpr (h1 _))) (mul_pos hr.1 (h0 _))
    · rw [pk,qk]
      exact add_pos (mul_pos (sub_pos.mpr hr.2) (h0 _)) (mul_pos hr.1 (sub_pos.mpr (h1 _)))
  have clear (x) (hx : x ∈ openSegment ℝ p q) (e) (he : Nonempty (DownTriangle b (T e))) :
      x ∉ T e := by
    intro hxT
    have cx : b.coord i x=0 := by
      rw [openSegment_eq_image_lineMap] at hx
      obtain ⟨r,_,rfl⟩ := hx
      simp [apply_lineMap,pi,qi]
    rcases points e he x hxT cx with hp|hq
    · change x=p at hp
      rw [hp] at hx
      exact pq (left_mem_openSegment_iff.mp hx)
    · change x=q at hq
      rw [hq] at hx
      exact pq (right_mem_openSegment_iff.mp hx)
  obtain ⟨e,⟨U⟩,owner⟩ := one_upright_on_clear_boundary b i cl cov dis orient pq pi qi pos clear
  have hp := owner (left_mem_segment ℝ p q)
  have hq := owner (right_mem_segment ℝ p q)
  have ho : e ∉ range f := by
    rintro ⟨a,rfl⟩
    have lp := corner_lower b a (h0 a).le (corn a ▸ hp)
    have lq := corner_lower b a (h0 a).le (corn a ▸ hq)
    have cases : a=i ∨ a=j ∨ a=k := by omega
    rcases cases with rfl|rfl|rfl <;> linarith [h1 a]
  refine ⟨e,U,ho, gap_owner_dimensions b t h0 U (cov ▸ subset_iUnion T e) ij ik jk hp hq ?_⟩
  intro a
  rw [←corn a]
  exact dis e (f a) (fun h => ho ⟨a,h.symm⟩)

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

theorem DownTriangle.eq_tip_of_min {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) (k : Fin 3) {p : Plane} (hp : p ∈ T)
    (hm : b.coord k p ≤ b.coord k (D.v k)) : p = D.v k := by
  let d (i : Fin 3) := b.coord i (D.v k)-b.coord i p
  have nn (i : Fin 3) : 0 ≤ d i := by
    apply sub_nonneg.mpr
    by_cases h : i=k
    · exact h ▸ hm
    · simpa [D.coords,h] using (D.mem_iff p).1 hp i
  have zero : ∑ i,d i=0 := by simp only [d,Finset.sum_sub_distrib,b.sum_coord_apply_eq_one,sub_self]
  apply b.ext_elem
  intro i
  exact (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).1 zero i (Finset.mem_univ i))).symm

theorem DownTriangle.outer_face {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) (sub : T ⊆ convexHull ℝ (range b)) (k : Fin 3) :
    T ∩ {p | b.coord k p=0} ⊆ {D.v k} := by
  rintro p ⟨hp,h0⟩
  have hv : D.v k ∈ T := (Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self k))
  have hc := sub hv
  rw [b.convexHull_eq_nonneg_coord] at hc
  apply D.eq_tip_of_min k hp
  exact (show b.coord k p=0 from h0) ▸ hc k

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower.DownTriangle

variable {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}

theorem width_le_cap (D : DownTriangle b T) (sub : T ⊆ convexHull ℝ (range b)) (i : Fin 3) :
    D.g ≤ D.a i := by
  have mem : D.v i ∈ T := (Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
  have nn := sub mem
  rw [b.convexHull_eq_nonneg_coord] at nn
  have v := nn i
  rw [D.coords] at v
  simp at v
  linarith

theorem boundary_caps (D : DownTriangle b T) (sub : T ⊆ convexHull ℝ (range b)) {z : Plane}
    (mem : z ∈ T) {i : Fin 3} (h0 : b.coord i z = 0) :
    D.a i = D.g ∧ ∀ k, k ≠ i → D.a k = b.coord k z := by
  let w (k : Fin 3) : ℝ := if k=i then D.g else 0
  have sum : ∑ k, w k = ∑ k, (D.a k - b.coord k z) := by
    rw [Finset.sum_sub_distrib,D.sum_upper,b.sum_coord_apply_eq_one]
    simp [w]
  have le (k) : w k ≤ D.a k - b.coord k z := by
    by_cases hi : k=i
    · simpa [w,hi,h0] using D.width_le_cap sub i
    · simpa [w,hi] using (D.mem_iff z).mp mem k
  have eq (k) := (Finset.sum_eq_sum_iff_of_le (fun k _ => le k)).mp sum k (Finset.mem_univ _)
  constructor
  · simpa [w,h0] using (eq i).symm
  · intro k kneq
    have v := eq k
    simp [w,kneq] at v
    linarith

theorem translate_of_equal_width {S : Set Plane} (D : DownTriangle b T) (E : DownTriangle b S)
    (eq : D.g = E.g) : ∃ w : Plane, S = (fun x => x+w) '' T := by
  let w := E.v 0 - D.v 0
  have move (i : Fin 3) (x : Plane) : b.coord i (x+w) = b.coord i x + (E.a i - D.a i) := by
    have vv := (b.coord i).map_vadd x (E.v 0 -ᵥ D.v 0)
    rw [(b.coord i).linearMap_vsub] at vv
    change b.coord i ((E.v 0-D.v 0)+x) = (b.coord i (E.v 0) - b.coord i (D.v 0))+b.coord i x at vv
    rw [show x+w = (E.v 0-D.v 0)+x by dsimp [w]; abel,vv,D.coords,E.coords,eq]
    ring
  refine ⟨w,?_⟩
  ext y
  constructor
  · intro hy
    refine ⟨y-w,(D.mem_iff _).mpr ?_,sub_add_cancel _ _⟩
    intro i
    have m := move i (y-w)
    rw [sub_add_cancel] at m
    linarith [(E.mem_iff y).mp hy i]
  · rintro ⟨x,hx,rfl⟩
    apply (E.mem_iff _).mpr
    intro i
    rw [move]
    linarith [(D.mem_iff x).mp hx i]

end TriLower.DownTriangle
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

/-- The three inverted tiles at the cut points of a sealed side. The larger sealed-side
corner is `i`, the smaller is `j`, and `k` is opposite the sealed side. -/
structure SealedDownProfile {E : Type*} {b : AffineBasis (Fin 3) ℝ Plane} {S : E → Set Plane}
    (W : ∀ e, DownTriangle b (S e)) (t : Fin 3 → ℝ) (i j k : Fin 3) where
  atA : E
  atB : E
  atC : E
  ab : atA ≠ atB
  ac : atA ≠ atC
  bc : atB ≠ atC
  exhaust : ∀ e, e = atA ∨ e = atB ∨ e = atC
  aCaps : (W atA).a i = t j ∧ (W atA).a j = (W atA).g ∧ (W atA).a k = t i
  aWidth : (W atA).g < t j
  bCaps : (W atB).a i = t j ∧ (W atB).a j = t i ∧ (W atB).a k = t j ∧ (W atB).g = t j
  cCaps : (W atC).a i = t k ∧ (W atC).a j = t k ∧ (W atC).a k = 1-t k ∧ (W atC).g = t k

theorem sealed_down_profile {E : Type*} [Fintype E] (card : Fintype.card E=3)
    (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (S : E → Set Plane)
    (W : ∀ e, DownTriangle b (S e)) (sub : ∀ e, S e ⊆ convexHull ℝ (range b))
    (per : ∀ e d, e ≠ d → ∀ v : Plane, S d ≠ (fun x => x+v) '' S e)
    (hit : ∀ i j, i ≠ j → ∃ e, cutPoint b t i j ∈ S e) (i j k : Fin 3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (sealed : t i+t j=1) (larger : t j<t i)
    (gik : t i+t k<1) (gjk : t j+t k<1) : Nonempty (SealedDownProfile W t i j k) := by
  classical
  have data (x y z : Fin 3) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
      ∃ e, (W e).a z = (W e).g ∧ (W e).a x = 1-t x ∧ (W e).a y = t x := by
    obtain ⟨e,he⟩ := hit x y xy
    obtain ⟨w,c⟩ := (W e).boundary_caps (sub e) he (by simp [cut_coord,xz.symm,yz.symm] : b.coord z (cutPoint b t x y)=0)
    exact ⟨e,w,by simpa [cut_coord,xy] using c x xz,by simpa [cut_coord,xy.symm] using c y yz⟩
  obtain ⟨A,Ag,Ai,Ak⟩ := data i k j ik ij jk.symm
  obtain ⟨B,Bg,Bj,Bk⟩ := data j k i jk ij.symm ik.symm
  obtain ⟨C,Cg,Ck,Ci⟩ := data k i j ik.symm jk.symm ij
  have ab : A ≠ B := by intro e; have E := congrArg (fun d => (W d).a k) e; linarith
  have ac : A ≠ C := by intro e; have E := congrArg (fun d => (W d).a k) e; linarith
  have bc : B ≠ C := by intro e; have E := congrArg (fun d => (W d).a k) e; linarith
  let g : Fin 3 → E := ![A,B,C]
  have inj : Function.Injective g := by intro x y he; fin_cases x <;> fin_cases y <;> simp_all [g]
  have sur : Function.Surjective g := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simp [card]⟩).2
  have all (d : E) : d = A ∨ d = B ∨ d = C := by
    obtain ⟨m,rfl⟩ := sur d
    fin_cases m <;> simp [g]
  have hb : (W B).g = t j := by
    obtain ⟨e,ew,ei,ej⟩ := data i j k ij ik jk
    rcases all e with rfl|rfl|rfl
    · have h := (W e).width_le_cap (sub e) i
      linarith
    · linarith
    · linarith
  have hc : (W C).g = t k := by
    obtain ⟨e,ew,ek,ej⟩ := data k j i jk.symm ik.symm ij.symm
    rcases all e with rfl|rfl|rfl <;> linarith
  have ha : (W A).g < t j := by
    have ub := (W A).width_le_cap (sub A) i
    have diff : (W A).g ≠ (W B).g := by
      intro eq
      obtain ⟨v,hv⟩ := (W A).translate_of_equal_width (W B) eq
      exact per A B ab v hv
    rw [hb] at diff
    exact lt_of_le_of_ne (by linarith) diff
  exact ⟨⟨A,B,C,ab,ac,bc,all,⟨by linarith,Ag,Ak⟩,ha,⟨by linarith,by linarith,Bk,hb⟩,
    ⟨Ci,by linarith,Ck,hc⟩⟩⟩

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

private theorem eq_cut_of_coords {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {x : Plane}
    (hi : b.coord i x = 1 - t i) (hj : b.coord j x = t i) (hk : b.coord k x = 0) :
    x = cutPoint b t i j := by
  apply b.ext_elem
  intro u
  have cases : u=i ∨ u=j ∨ u=k := by omega
  rcases cases with h|h|h <;> subst u <;> simp [cut_coord,ij,ij.symm,ik.symm,jk.symm,hi,hj,hk]

theorem SealedDownProfile.side_cuts {E : Type*} {b : AffineBasis (Fin 3) ℝ Plane}
    {t : Fin 3 → ℝ} {S : E → Set Plane} {W : ∀ e, DownTriangle b (S e)} {i j k : Fin 3}
    (G : SealedDownProfile W t i j k) (sub : ∀ e, S e ⊆ convexHull ℝ (range b))
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (sealed : t i+t j=1) (larger : t j<t i) :
    (∀ e x, x ∈ S e → b.coord j x=0 → x=cutPoint b t i k ∨ x=cutPoint b t k i) ∧
    (∀ e x, x ∈ S e → b.coord i x=0 → x=cutPoint b t j k ∨ x=cutPoint b t k j) := by
  obtain ⟨ai,aj,ak⟩ := G.aCaps
  obtain ⟨bi,bj,bk,bg⟩ := G.bCaps
  obtain ⟨ci,cj,ck,_⟩ := G.cCaps
  constructor
  · intro e x hx h0
    obtain ⟨height,coords⟩ := (W e).boundary_caps (sub e) hx h0
    rcases G.exhaust e with rfl|rfl|rfl
    · exact Or.inl (eq_cut_of_coords ik ij jk.symm (by linarith [coords i ij]) (by linarith [coords k jk.symm]) h0)
    · exfalso; linarith
    · exact Or.inr (eq_cut_of_coords ik.symm jk.symm ij (by linarith [coords k jk.symm]) (by linarith [coords i ij]) h0)
  · intro e x hx h0
    obtain ⟨height,coords⟩ := (W e).boundary_caps (sub e) hx h0
    rcases G.exhaust e with rfl|rfl|rfl
    · exfalso; linarith [G.aWidth]
    · exact Or.inl (eq_cut_of_coords jk ij.symm ik.symm (by linarith [coords j ij.symm]) (by linarith [coords k ik.symm]) h0)
    · exact Or.inr (eq_cut_of_coords jk.symm ik.symm ij.symm (by linarith [coords k ik.symm]) (by linarith [coords j ij.symm]) h0)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem tiling_sealed_three_down {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i ≠ j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0 < t i ∧ t i < 1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (card : Fintype.card {j : Fin n // ¬ Nonempty (UpTriangle b (T j))} = 3)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (sealed : t i+t j=1) (larger : t j<t i) (gik : t i+t k<1) (gjk : t j+t k<1) :
    ∃ W : ∀ j : {j : Fin n // ¬ Nonempty (UpTriangle b (T j))}, DownTriangle b (T j.val),
      Nonempty (SealedDownProfile W t i j k) := by
  classical
  let D := {d : Fin n // ¬ Nonempty (UpTriangle b (T d))}
  have ex (d : D) : Nonempty (DownTriangle b (T d.val)) :=
    (orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2 d.val).resolve_left d.property
  let W (d : D) := Classical.choice (ex d)
  refine ⟨W,sealed_down_profile card b t (fun d : D => T d.val) W (fun d => cov ▸ subset_iUnion T d.val)
    (fun a b hab => per a.val b.val (fun e => hab (Subtype.ext e))) ?_ i j k ij ik jk sealed larger gik gjk⟩
  intro a c ac
  obtain ⟨d,nd,hd⟩ := cutPoint_in_nonup b t T f (fun v => equilateral_closed (shape v)) cov dis corn a c ac
  exact ⟨⟨d,nd⟩,hd⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

structure EightBoundaryConfig (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin 8) (T : Fin 8 → Set Plane) where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  sealed : t i+t j=1
  gapIK : t i+t k<1
  gapJK : t j+t k<1
  p : Fin 8
  q : Fin 8
  p_out : p ∉ range f
  q_out : q ∉ range f
  pq : p ≠ q
  U : UpTriangle b (T p)
  V : UpTriangle b (T q)
  p_contact : FaceContact b (T p) j
  q_contact : FaceContact b (T q) i
  p_coords : U.a j=0 ∧ U.a k=t i ∧ U.a i=t k ∧ U.g=1-t i-t k
  q_coords : V.a i=0 ∧ V.a k=t j ∧ V.a j=t k ∧ V.g=1-t j-t k
  exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z ∈ range f ∨ z=p ∨ z=q

open Classical in
private theorem five_exhaust (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin 8 → Set Plane)
    (f : Fin 3 ↪ Fin 8) (fc : ∀ i, Nonempty (UpTriangle b (T (f i))))
    (hc : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card ≤ 5)
    {e d : Fin 8} (en : e ∉ range f) (dn : d ∉ range f) (ed : e ≠ d)
    (eu : Nonempty (UpTriangle b (T e))) (du : Nonempty (UpTriangle b (T d))) :
    ∀ z, Nonempty (UpTriangle b (T z)) → z ∈ range f ∨ z=e ∨ z=d := by
  classical
  let F := Finset.univ.image f
  let G := Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))
  have en' : e ∉ F := by simpa [F] using en
  have dn' : d ∉ F := by simpa [F] using dn
  have card : (insert d (insert e F)).card = 5 := by
    simp [Finset.card_insert_of_notMem,Ne.symm ed,en',dn',F,Finset.card_image_of_injective _ f.injective]
  have sub : insert d (insert e F) ⊆ G := by
    intro z hz
    simp only [Finset.mem_insert] at hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    rcases hz with rfl|rfl|h
    · exact du
    · exact eu
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact fc i
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [card]; exact hc)
  intro z hz
  have h : z ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
  rw [←eq] at h
  simp only [Finset.mem_insert] at h
  rcases h with rfl|rfl|h
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (by simpa [F] using h)

theorem eight_boundary_config (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin 8) (T : Fin 8 → Set Plane) (side : Fin 8 → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L) :
    Nonempty (EightBoundaryConfig b t f T) := by
  classical
  have count := upright_counts b t f T side shape cov dis per corn unique hL sides
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 8)))
    (p := fun i => Nonempty (UpTriangle b (T i)))
  simp only [Finset.card_univ,Fintype.card_fin] at total
  have card : (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card ≤ 5 := by omega
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have h0 (i) := (corn i).1
  have sub (z) : T z ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ z
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  have fc (i) : Nonempty (UpTriangle b (T (f i))) := by
    rw [(corn i).2.2]; exact ⟨UpTriangle.corner b i _ (h0 i)⟩
  have rise {z : Fin 8} {n : Fin 3} (hz : FaceContact b (T z) n) := upright_of_contact b hL sides (shape z) (sub z) hz
  have sep (z : {z : Fin 8 // z ∉ range f}) {n m : Fin 3} (nm : n≠m) (h : FaceContact b (T z.val) n) :
      ¬ FaceTouch b (T z.val) m := contact_excludes_other_face b hL sides (shape _) (sub _)
        (fun i H => z.property ⟨i,(unique i _ H).symm⟩) nm h
  have touch {D : Set Plane} {i : Fin 3} (h : FaceContact b D i) : FaceTouch b D i := by
    obtain ⟨x,hx,_,_,xz,_,_⟩ := h
    exact ⟨x,hx,xz⟩
  have apart {e d : {z : Fin 8 // z ∉ range f}} {n m : Fin 3} (nm : n ≠ m)
      (hc : FaceContact b (T e.val) n) (hd : FaceContact b (T d.val) m) : e.val ≠ d.val := by
    intro h
    have eq : e=d := Subtype.ext h
    exact sep e nm hc (eq ▸ touch hd)
  have obtain_owner {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (g : t j + t k < 1) :=
    gap_owner b t f T h0 small pair res ij ik jk g
  have hasSealed : ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ t i+t j=1 := by
    by_cases ab : t 0+t 1=1
    · exact ⟨0,1,2,by decide,by decide,by decide,ab⟩
    by_cases bc : t 1+t 2=1
    · exact ⟨1,2,0,by decide,by decide,by decide,bc⟩
    by_cases ca : t 2+t 0=1
    · exact ⟨2,0,1,by decide,by decide,by decide,ca⟩
    obtain ⟨a,ha⟩ := obtain_owner (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
      (lt_of_le_of_ne (pair _ _ (by decide)) bc)
    obtain ⟨d,hd⟩ := obtain_owner (i:=1) (j:=2) (k:=0) (by decide) (by decide) (by decide)
      (lt_of_le_of_ne (pair _ _ (by decide)) ca)
    obtain ⟨c,hc⟩ := obtain_owner (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)
      (lt_of_le_of_ne (pair _ _ (by decide)) ab)
    have ad := apart (by decide : (0:Fin 3) ≠ 1) ha hd
    have ac := apart (by decide : (0:Fin 3) ≠ 2) ha hc
    have dc := apart (by decide : (1:Fin 3) ≠ 2) hd hc
    have g := five_exhaust b T f fc card a.property d.property ad (rise ha) (rise hd) c.val (rise hc)
    exact False.elim (g.elim c.property (fun h => h.elim ac.symm dc.symm))
  obtain ⟨i,j,k,ij,ik,jk,sat⟩ := hasSealed
  have gik : t i+t k<1 := by
    apply lt_of_le_of_ne (pair _ _ ik)
    intro h
    exact inj.ne jk (by linarith)
  have gjk : t j+t k<1 := by
    apply lt_of_le_of_ne (pair _ _ jk)
    intro h
    exact inj.ne ik (by linarith)
  obtain ⟨p,hp⟩ := obtain_owner (Ne.symm ij) jk ik gik
  obtain ⟨q,hq⟩ := obtain_owner ij ik jk gjk
  have pq := apart (Ne.symm ij) hp hq
  obtain ⟨U⟩ := rise hp
  obtain ⟨V⟩ := rise hq
  have ex := five_exhaust b T f fc card p.property q.property pq ⟨U⟩ ⟨V⟩
  have up {z : {z : Fin 8 // z ∉ range f}} (h : Nonempty (UpTriangle b (T z.val))) : z=p ∨ z=q := by
    rcases ex z.val h with a|a|a
    · exact (z.property a).elim
    · exact Or.inl (Subtype.ext a)
    · exact Or.inr (Subtype.ext a)
  have unP (z : {z : Fin 8 // z ∉ range f}) (ne : z≠p) (hz : FaceContact b (T z.val) j) : False := by
    have eq := (up (rise hz)).resolve_left ne
    exact sep q ij hq (touch (eq ▸ hz))
  have unQ (z : {z : Fin 8 // z ∉ range f}) (ne : z≠q) (hz : FaceContact b (T z.val) i) : False := by
    have eq := (up (rise hz)).resolve_right ne
    exact sep p (Ne.symm ij) hp (touch (eq ▸ hz))
  have pends := unique_gap_owner_ends b t f T p h0 small pair res (equilateral_closed (shape _))
    (Ne.symm ij) jk ik gik unP
  have qends := unique_gap_owner_ends b t f T q h0 small pair res (equilateral_closed (shape _))
    ij ik jk gjk unQ
  have disc (z : {z : Fin 8 // z ∉ range f}) (n : Fin 3) :
      Disjoint (interior (T z.val)) (interior (homothety (b n) (t n) '' convexHull ℝ (range b))) := by
    rw [←(corn n).2.2]
    exact dis _ _ fun e => z.property ⟨n,e.symm⟩
  have pc := gap_owner_dimensions b t h0 U (sub _) ij.symm jk ik pends.1 pends.2 (disc p)
  have qc := gap_owner_dimensions b t h0 V (sub _) ij ik jk qends.1 qends.2 (disc q)
  exact ⟨⟨i,j,k,ij,ik,jk,sat,gik,gjk,p.val,q.val,p.property,q.property,pq,U,V,hp,hq,pc,qc,ex⟩⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem affine_sum_sub (m : Plane →ᵃ[ℝ] ℝ) (x y z : Plane) :
    m (x+y-z) = m x + m y - m z := by
  have h := m.map_vadd x (y -ᵥ z)
  rw [m.linearMap_vsub] at h
  change m ((y-z)+x) = (m y-m z)+m x at h
  rw [show x+y-z=(y-z)+x by abel,h]
  ring

theorem UpTriangle.translate_of_equal_width {b : AffineBasis (Fin 3) ℝ Plane} {X Y : Set Plane}
    (U : UpTriangle b X) (V : UpTriangle b Y) (eq : U.g = V.g) :
    ∃ w : Plane, Y=(fun x => x+w) '' X := by
  let w := V.v 0-U.v 0
  have move (i : Fin 3) (x : Plane) : b.coord i (x+w) = b.coord i x + (V.a i-U.a i) := by
    rw [show x+w=x+V.v 0-U.v 0 by dsimp [w]; abel, affine_sum_sub, U.coords,V.coords,eq]
    ring
  refine ⟨w,?_⟩
  ext y
  constructor
  · intro hy
    refine ⟨y-w, (U.mem_iff _).mpr ?_,sub_add_cancel _ _⟩
    intro i
    have m := move i (y-w)
    rw [sub_add_cancel] at m
    linarith [(V.mem_iff y).mp hy i]
  · rintro ⟨x,hx,rfl⟩
    apply (V.mem_iff _).mpr
    intro i
    rw [move]
    linarith [(U.mem_iff x).mp hx i]

/-- Reflecting an upright tile across its base at height h places its lowest vertex
at height h-g, where g is the normalized side. -/
theorem level_eq_width_of_reflected_touch {b : AffineBasis (Fin 3) ℝ Plane} {X Y : Set Plane}
    (U : UpTriangle b X) (k : Fin 3) {A B : Plane}
    (hA : b.coord k A=U.a k) (hB : b.coord k B=U.a k)
    (reflect : Y=(fun x => A+B-x) '' X) (sub : Y ⊆ convexHull ℝ (range b))
    (touch : FaceTouch b Y k) : U.a k=U.g := by
  have vX : U.v k ∈ X := (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self _))
  have vY : A+B-U.v k ∈ Y := reflect ▸ ⟨_,vX,rfl⟩
  have low := sub vY
  rw [b.convexHull_eq_nonneg_coord] at low
  have non := low k
  rw [affine_sum_sub,hA,hB,U.coords,if_pos rfl] at non
  obtain ⟨p,hp,hz⟩ := touch
  rw [reflect] at hp
  obtain ⟨x,hx,rfl⟩ := hp
  rw [affine_sum_sub,hA,hB] at hz
  have bound : X ⊆ (b.coord k) ⁻¹' Iic (U.a k+U.g) := by
    apply (subset_of_eq U.hull).trans
    apply convexHull_min _ (Convex.affine_preimage (b.coord k) (convex_Iic _))
    rintro _ ⟨j,rfl⟩
    change b.coord k (U.v j) ≤ _
    rw [U.coords]
    split_ifs <;> linarith [U.pos]
  have ub : b.coord k x ≤ U.a k+U.g := bound hx
  linarith

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem UpTriangle.lower_unique {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (U V : UpTriangle b T) (k : Fin 3) : U.a k=V.a k := by
  obtain ⟨i,hi⟩ := exists_ne k
  have le (W X : UpTriangle b T) : W.a k ≤ X.a k := by
    have mem := (Set.ext_iff.mp X.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
    simpa [X.coords,Ne.symm hi] using (W.mem_iff _).mp mem k
  exact le_antisymm (le U V) (le V U)

noncomputable def UpTriangle.castSet {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : UpTriangle b S) (h : S=T) : UpTriangle b T := h ▸ U

theorem UpTriangle.castSet_a {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : UpTriangle b S) (h : S=T) (k : Fin 3) : (U.castSet h).a k=U.a k := by cases h; rfl

theorem UpTriangle.castSet_g {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : UpTriangle b S) (h : S=T) : (U.castSet h).g=U.g := by cases h; rfl

/-- The upright edges at positive height in the direction normal to the sealed side. -/
theorem eight_profile {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin 8} {T : Fin 8 → Set Plane} (G : EightBoundaryConfig b t f T)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i)=homothety (b i) (t i) '' convexHull ℝ (range b))
    (hi : Function.Injective t) (small : ∀ i, t i<1)
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i) :
    ∃ (z : Fin 3 → Fin 8) (W : ∀ r, UpTriangle b (T (z r))),
      (∀ r, 0 < (W r).a G.k ∧ (W r).a G.k < 1) ∧
      Function.Injective (fun r => (W r).a G.k) ∧
      (∀ r j (V : UpTriangle b (T j)), V.a G.k=(W r).a G.k → j=z r) ∧
      (∀ r, (W r).a G.k ≠ (W r).g) := by
  let C (i) := (UpTriangle.corner b i (t i) (corn i).1).castSet (corn i).2.2.symm
  have ca (i a) : (C i).a a=(1-t i)*(if a=i then 1 else 0) := UpTriangle.castSet_a ..
  have cg (i) : (C i).g=t i := UpTriangle.castSet_g ..
  let z : Fin 3 → Fin 8 := ![f G.k,G.p,G.q]
  let W : (r : Fin 3) → UpTriangle b (T (z r)) := Fin.cases (C G.k)
    (Fin.cases G.U (Fin.cases G.V (fun j => Fin.elim0 j)))
  have h0 : (W 0).a G.k=1-t G.k := by change (C G.k).a G.k=_; simp [ca]
  have h1 : (W 1).a G.k=t G.i := G.p_coords.2.1
  have h2 : (W 2).a G.k=t G.j := G.q_coords.2.1
  have w0 : (W 0).g=t G.k := cg G.k
  have gi := G.gapIK
  have gj := G.gapJK
  have eq := G.sealed
  have ti := (corn G.i).1
  have tj := (corn G.j).1
  have tk := (corn G.k).1
  have ij := hi.ne G.ij
  have vals (r : Fin 3) : r=0 ∨ r=1 ∨ r=2 := by omega
  have pos (r : Fin 3) : 0 < (W r).a G.k ∧ (W r).a G.k < 1 := by
    rcases vals r with rfl|rfl|rfl
    · exact h0 ▸ ⟨by linarith [small G.k],by linarith⟩
    · exact h1 ▸ ⟨ti,small G.i⟩
    · exact h2 ▸ ⟨tj,small G.j⟩
  have inject : Function.Injective (fun r => (W r).a G.k) := by
    intro r u hh
    rcases vals r with rfl|rfl|rfl <;> rcases vals u with rfl|rfl|rfl <;> first | rfl |
      (simp only [h0,h1,h2] at hh; exfalso; apply ij; linarith)
  refine ⟨z,W,pos,inject,?_,?_⟩
  · intro r j V he
    rcases G.exhaust j ⟨V⟩ with ⟨a,rfl⟩ | rfl | rfl
    · have hx := V.lower_unique (C a) G.k
      rw [ca] at hx
      by_cases h : G.k=a
      · subst a
        have rr : r=0 := inject (he.symm.trans (hx.trans (by simpa [h0])))
        exact rr ▸ rfl
      · simp [h] at hx
        linarith [(pos r).1]
    · have hh : r=1 := inject (he.symm.trans (V.lower_unique G.U G.k))
      exact hh ▸ rfl
    · have hh : r=2 := inject (he.symm.trans (V.lower_unique G.V G.k))
      exact hh ▸ rfl
  · intro r
    rcases vals r with rfl|rfl|rfl
    · rw [h0,w0]; intro e; linarith
    · intro h
      obtain ⟨v,hv⟩ := G.U.translate_of_equal_width (C G.i) (by
        rw [cg]
        change (W 1).g=t G.i
        exact h.symm.trans h1)
      exact per G.p (f G.i) (fun e => G.p_out ⟨_,e.symm⟩) v hv
    · intro h
      obtain ⟨v,hv⟩ := G.V.translate_of_equal_width (C G.j) (by
        rw [cg]
        change (W 2).g=t G.j
        exact h.symm.trans h2)
      exact per G.q (f G.j) (fun e => G.q_out ⟨_,e.symm⟩) v hv

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem DownTriangle.not_upright {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) : ¬ Nonempty (UpTriangle b T) := by
  rintro ⟨U⟩
  have d0 : D.v 0 ∈ T := (Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self 0))
  have mem (i) : U.v i ∈ T := (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
  have q (i : Fin 3) (hi : (0:Fin 3) ≠ i) : U.v i = D.v 0 := by
    apply D.eq_tip_of_min 0 (mem i)
    simpa [U.coords,hi] using (U.mem_iff (D.v 0)).mp d0 0
  have eq := (q 1 (by decide)).trans (q 2 (by decide)).symm
  have u := congrArg (b.coord 1) eq
  simp +decide [U.coords] at u
  linarith [U.pos]

/-- Exactly three inverted tiles force single upright owners of both open boundary gaps. -/
theorem sealed_three_gap_owners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l) = convexHull ℝ (range b))
    (dis : ∀ e d, e ≠ d → Disjoint (interior (T e)) (interior (T d)))
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (sealed : t i+t j=1)
    (larger : t j<t i) (gik : t i+t k<1) (gjk : t j+t k<1)
    (W : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    (G : SealedDownProfile W t i j k) :
    ∃ p q, ∃ U : UpTriangle b (T p), ∃ V : UpTriangle b (T q), p ∉ range f ∧ q ∉ range f ∧ p ≠ q ∧
      (U.a j=0 ∧ U.a k=t i ∧ U.a i=t k ∧ U.g=1-t i-t k) ∧
      (V.a i=0 ∧ V.a k=t j ∧ V.a j=t k ∧ V.g=1-t j-t k) := by
  classical
  have sub (d : Fin n) : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion T d
  obtain ⟨ac,bc⟩ := G.side_cuts (fun d => sub d.val) ij ik jk sealed larger
  have cl (d) := equilateral_closed (shape d)
  have o := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  obtain ⟨p,U,pout,pu⟩ := only_gap_owner_from_down_points b t f T cl cov dis o
    (fun d => (corn d).1) (fun d => (corn d).2.1) (fun d => (corn d).2.2)
    ij.symm jk ik gik (fun d dw => ac ⟨d,dw.some.not_upright⟩)
  obtain ⟨q,V,qout,qv⟩ := only_gap_owner_from_down_points b t f T cl cov dis o
    (fun d => (corn d).1) (fun d => (corn d).2.1) (fun d => (corn d).2.2)
    ij ik jk gjk (fun d dw => bc ⟨d,dw.some.not_upright⟩)
  refine ⟨p,q,U,V,pout,qout,?_,pu,qv⟩
  rintro rfl
  have e := U.lower_unique V j
  linarith [pu.1,qv.2.2.1,(corn k).1]

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

structure StrictDownProfile {E : Type*} {b : AffineBasis (Fin 3) ℝ Plane} {S : E → Set Plane}
    (W : ∀ e, DownTriangle b (S e)) (t : Fin 3 → ℝ) (i j k : Fin 3) where
  A : E
  B : E
  C : E
  ab : A ≠ B
  ac : A ≠ C
  bc : B ≠ C
  exhaust : ∀ e, e=A ∨ e=B ∨ e=C
  capA : (W A).a i=1-t i ∧ (W A).a j=t i ∧ (W A).a k=t i ∧ (W A).g=t i
  capB : (W B).a i=t j ∧ (W B).a j=1-t j ∧ (W B).a k=t j ∧ (W B).g=t j
  capC : (W C).a i=t k ∧ (W C).a j=t k ∧ (W C).a k=1-t k ∧ (W C).g=t k

theorem strict_down_profile {E : Type*} [Fintype E] (card : Fintype.card E=3)
    (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (S : E → Set Plane)
    (W : ∀ e, DownTriangle b (S e)) (sub : ∀ e, S e ⊆ convexHull ℝ (range b))
    (hit : ∀ i j, i ≠ j → ∃ e, cutPoint b t i j ∈ S e) (i j k : Fin 3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (ba : t j<t i) (cb : t k<t j)
    (strict : ∀ x y, x≠y → t x+t y<1) : Nonempty (StrictDownProfile W t i j k) := by
  classical
  have ij' := strict i j ij
  have ik' := strict i k ik
  have jk' := strict j k jk
  have data (x y z : Fin 3) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
      ∃ e, (W e).a z = (W e).g ∧ (W e).a x = 1-t x ∧ (W e).a y = t x := by
    obtain ⟨e,he⟩ := hit x y xy
    obtain ⟨w,c⟩ := (W e).boundary_caps (sub e) he (by simp [cut_coord,xz.symm,yz.symm] : b.coord z (cutPoint b t x y)=0)
    exact ⟨e,w,by simpa [cut_coord,xy] using c x xz,by simpa [cut_coord,xy.symm] using c y yz⟩
  obtain ⟨A,Ag,Ai,Aj⟩ := data i j k ij ik jk
  obtain ⟨B,Bg,Bj,Bi⟩ := data j i k ij.symm jk ik
  obtain ⟨C,Cg,Ck,Ci⟩ := data k i j ik.symm jk.symm ij
  have ab : A ≠ B := by intro e; have E := congrArg (fun d => (W d).a i) e; linarith
  have ac : A ≠ C := by intro e; have E := congrArg (fun d => (W d).a i) e; linarith
  have bc : B ≠ C := by intro e; have E := congrArg (fun d => (W d).a i) e; linarith
  let g : Fin 3 → E := ![A,B,C]
  have inj : Function.Injective g := by intro x y he; fin_cases x <;> fin_cases y <;> simp_all [g]
  have sur : Function.Surjective g := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,by simp [card]⟩).2
  have all (e : E) : e=A ∨ e=B ∨ e=C := by
    obtain ⟨m,rfl⟩ := sur e
    fin_cases m <;> simp [g]
  have ha : (W A).g=t i := by
    obtain ⟨e,ew,ei,ek⟩ := data i k j ik ij jk.symm
    rcases all e with rfl|rfl|rfl <;> linarith
  have hb : (W B).g=t j := by
    obtain ⟨e,ew,ej,ek⟩ := data j k i jk ij.symm ik.symm
    rcases all e with rfl|rfl|rfl <;> linarith
  have hc : (W C).g=t k := by
    obtain ⟨e,ew,ek,ej⟩ := data k j i jk.symm ik.symm ij.symm
    rcases all e with rfl|rfl|rfl <;> linarith
  exact ⟨⟨A,B,C,ab,ac,bc,all,⟨Ai,Aj,Ag.trans ha,ha⟩,⟨Bi,Bj,Bg.trans hb,hb⟩,⟨Ci,Cg.trans hc,Ck,hc⟩⟩⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem eq_of_two_coords (b : AffineBasis (Fin 3) ℝ Plane) {p q : Plane}
    {j k : Fin 3} (hjk : j ≠ k) (hj : b.coord j p = b.coord j q)
    (hk : b.coord k p = b.coord k q) : p = q := by
  apply b.ext_elem
  intro n
  have hp := b.sum_coord_apply_eq_one p
  have hq := b.sum_coord_apply_eq_one q
  rw [Fin.sum_univ_three] at hp hq
  fin_cases j <;> fin_cases k <;> fin_cases n <;> simp_all <;> linarith

/-- A triangle sharing two points on a lower edge of an upright tile is on its lower side. -/
theorem below_upright_edge {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : UpTriangle b S) {s : ℝ} (hT : IsEquilateralTriangle s T)
    (hd : Disjoint (interior S) (interior T)) {k : Fin 3} {p q : Plane}
    (hp : p ∈ S ∩ T) (hq : q ∈ S ∩ T) (hpq : p ≠ q)
    (hpk : b.coord k p = U.a k) (hqk : b.coord k q = U.a k) :
    ∀ z ∈ T, b.coord k z ≤ U.a k := by
  have ct : Convex ℝ T := by
    obtain ⟨_,A,B,C,_,_,_,rfl⟩ := hT
    exact convex_convexHull _ _
  have reg : T ⊆ closure (interior T) := by
    rw [ct.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty hT)]
    exact subset_closure
  have dis := (hd.closure_right isOpen_interior).mono_right reg
  let m := lineMap p q (1/2:ℝ)
  have hmT : m ∈ T := ct.segment_subset hp.2 hq.2 (lineMap_mem_segment ℝ _ _ (by norm_num))
  have cm (j) : b.coord j m = (b.coord j p + b.coord j q)/2 := by
    simp [m,apply_lineMap,lineMap_apply_ring]; ring
  have cmk : b.coord k m = U.a k := by rw [cm,hpk,hqk]; ring
  let O := ⋂ j : {j : Fin 3 // j ≠ k}, {x | U.a j.val < b.coord j.val x}
  have op : IsOpen O := isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (continuous_barycentric_coord b j.val)
  have hmO : m ∈ O := by
    apply mem_iInter.mpr
    intro j
    change U.a j.val < b.coord j.val m
    rw [cm]
    have l := (U.mem_iff p).1 hp.1 j.val
    have r := (U.mem_iff q).1 hq.1 j.val
    by_contra! h
    exact hpq (eq_of_two_coords b j.property (by linarith) (hpk.trans hqk.symm))
  intro z hz
  by_contra! hlt
  have hmcl := segment_subset_closure_openSegment (left_mem_segment ℝ m z)
  obtain ⟨w,hwO,hw⟩ := (mem_closure_iff.mp hmcl) O op hmO
  have hwt := ct.openSegment_subset hmT hz hw
  apply disjoint_left.mp dis (U.interior_of_lt ?_) hwt
  intro j
  by_cases hj : j = k
  · subst j
    rw [openSegment_eq_image_lineMap] at hw
    obtain ⟨t,ht,rfl⟩ := hw
    rw [apply_lineMap,lineMap_apply_ring,cmk]
    nlinarith [mul_pos ht.1 (sub_pos.mpr hlt)]
  · exact mem_iInter.mp hwO ⟨j,hj⟩

def UpperContact (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3) (T : Set Plane) (h : ℝ) : Prop :=
  (∀ x ∈ T, b.coord k x ≤ h) ∧
  ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ b.coord k p = h ∧ b.coord k q = h

theorem upperContact_unique {b : AffineBasis (Fin 3) ℝ Plane} {k : Fin 3} {T : Set Plane}
    {a d : ℝ} (ha : UpperContact b k T a) (hd : UpperContact b k T d) : a = d := by
  obtain ⟨p,hp,_,_,_,hs,_⟩ := ha.2
  obtain ⟨q,hq,_,_,_,ht,_⟩ := hd.2
  exact le_antisymm (hs ▸ hd.1 p hp) (ht ▸ ha.1 q hq)

theorem upperContact_of_edge_cover {D : Type*} [Finite D]
    {b : AffineBasis (Fin 3) ℝ Plane} {S : Set Plane} (U : UpTriangle b S)
    {T : D → Set Plane} {s : D → ℝ} (ht : ∀ d, IsEquilateralTriangle (s d) (T d))
    (hd : ∀ d, Disjoint (interior S) (interior (T d))) {k : Fin 3} {p q : Plane}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hpk : b.coord k p = U.a k) (hqk : b.coord k q = U.a k)
    (hcover : segment ℝ p q ⊆ ⋃ d, T d) : ∃ d, UpperContact b k (T d) (U.a k) := by
  let E := segment ℝ p q
  have hinf : E.Infinite := by
    rw [show E = segment ℝ p q from rfl, segment_eq_image_lineMap]
    exact ((Ioo_infinite (show (0:ℝ) < 1 by norm_num)).mono Ioo_subset_Icc_self).image
      (AffineMap.lineMap_injective ℝ hpq).injOn
  have hw : ∃ d, ¬ (E ∩ T d).Subsingleton := by
    by_contra! h
    have bound : E ⊆ ⋃ d, E ∩ T d := by
      intro x hx
      obtain ⟨d,hd⟩ := mem_iUnion.mp (hcover hx)
      exact mem_iUnion.mpr ⟨d,hx,hd⟩
    exact hinf ((finite_iUnion (fun d => (h d).finite)).subset bound)
  obtain ⟨d,hn⟩ := hw
  obtain ⟨x,hx,y,hy,hxy⟩ := Set.not_subsingleton_iff.mp hn
  have cs : Convex ℝ S := U.hull ▸ convex_convexHull ℝ _
  have zlev {z : Plane} (hz : z ∈ E) : b.coord k z = U.a k := by
    rw [show E = segment ℝ p q from rfl, segment_eq_image_lineMap] at hz
    obtain ⟨t,_,rfl⟩ := hz
    rw [apply_lineMap, lineMap_apply_ring,hpk,hqk]
    ring
  have xs := cs.segment_subset hp hq hx.1
  have ys := cs.segment_subset hp hq hy.1
  exact ⟨d,below_upright_edge U (ht d) (hd d) ⟨xs,hx.2⟩ ⟨ys,hy.2⟩ hxy
    (zlev hx.1) (zlev hy.1), x,hx.2,y,hy.2,hxy,zlev hx.1,zlev hy.1⟩

theorem upperContact_three_levels {D : Type*} [Fintype D] (hcard : Fintype.card D = 3)
    {b : AffineBasis (Fin 3) ℝ Plane} {k : Fin 3} {T : D → Set Plane} {level : Fin 3 → ℝ}
    (hinj : Function.Injective level) (hc : ∀ i, ∃ d, UpperContact b k (T d) (level i)) :
    ∃ e : Fin 3 ≃ D, ∀ i, UpperContact b k (T (e i)) (level i) := by
  choose e he using hc
  have hi : Function.Injective e := fun i j h => hinj (upperContact_unique (he i) (h ▸ he j))
  have hb : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2
    ⟨hi,by simpa using hcard.symm⟩
  exact ⟨Equiv.ofBijective e hb,he⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- An upright edge at a positive coordinate height is completely covered by non-upright tiles. -/
theorem up_edge_in_nonup {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin n → Set Plane)
    (side : Fin n → ℕ) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    {e : Fin n} (U : UpTriangle b (T e)) {k i j : Fin 3} (ak : 0 < U.a k)
    (ki : k≠i) (kj : k≠j) (ij : i≠j) :
    segment ℝ (U.v i) (U.v j) ⊆ ⋃ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, T d.val := by
  have vg (j) : U.v j ∈ T e :=
    (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self j))
  have sub : T e ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ e
  have al (m) : 0 ≤ U.a m := by
    obtain ⟨v,mv⟩ : ∃ v : Fin 3, m≠v := by fin_cases m <;> decide
    have h := sub (vg v)
    rw [b.convexHull_eq_nonneg_coord] at h
    simpa [U.coords,mv] using h m
  have ne : U.v i ≠ U.v j := by
    intro eq
    have h := congrArg (b.coord i) eq
    simp [U.coords,ij] at h
    linarith [U.pos]
  apply edge_in_nonup (fun z => equilateral_closed (shape z)) cov dis U ne
  intro s hs
  let x := lineMap (U.v i) (U.v j) s
  have c (m : Fin 3) : b.coord m x =
      (1-s)*(U.a m + if m=i then U.g else 0) + s*(U.a m + if m=j then U.g else 0) := by
    simp [x,apply_lineMap,lineMap_apply_ring,U.coords]
  have sz := hs.1
  have so := hs.2
  have cs (m : Fin 3) : U.a m ≤ b.coord m x := by
    rw [c]
    split_ifs <;> nlinarith [mul_pos sz U.pos, mul_pos (sub_pos.mpr so) U.pos,U.pos]
  refine ⟨(U.mem_iff x).2 cs,?_,?_⟩
  · rw [b.interior_convexHull]
    intro m
    change 0 < b.coord m x
    rw [c]
    have H : m=i ∨ m=j ∨ m=k := by omega
    rcases H with H|H|H <;> subst m <;>
      simp [ki,kj,ij,Ne.symm ij] <;>
      nlinarith only [ak,al i,al j,mul_pos sz U.pos,mul_pos (sub_pos.mpr so) U.pos]
  · intro hin
    have low : T e ⊆ (b.coord k) ⁻¹' Ici (U.a k) := fun p h => (U.mem_iff p).1 h k
    have below := (isOpenMap_barycentric_coord b k).interior_preimage_subset_preimage_interior
      (interior_mono low hin)
    rw [interior_Ici] at below
    change U.a k < b.coord k x at below
    simp [c,ki,kj] at below
    linarith

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

private theorem down_overlap_bound {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (D : DownTriangle b S) (E : DownTriangle b T) (dis : Disjoint (interior S) (interior T)) :
    ∑ i, min (D.a i) (E.a i) ≤ 1 := by
  by_contra! high
  let diff := (∑ i, min (D.a i) (E.a i) - 1)/3
  let w (i : Fin 3) := min (D.a i) (E.a i) - diff
  have pos : 0 < diff := by dsimp [diff]; linarith
  have hw : ∑ i, w i = 1 := by simp [w,diff,Finset.sum_sub_distrib]; ring
  let x := Finset.univ.affineCombination ℝ b w
  have coord (i) : b.coord i x = w i := b.coord_apply_combination_of_mem (Finset.mem_univ _) hw
  apply (disjoint_left.mp dis) (a:=x)
  · apply D.interior_of_lt
    intro i
    rw [coord]; dsimp [w]; linarith [min_le_left (D.a i) (E.a i)]
  · apply E.interior_of_lt
    intro i
    rw [coord]; dsimp [w]; linarith [min_le_right (D.a i) (E.a i)]

theorem strict_down_gap_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l) = convexHull ℝ (range b))
    (dis : ∀ e d, e ≠ d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e ≠ d → ∀ v : Plane, T d ≠ (fun x => x+v) '' T e)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (ba : t j<t i) (cb : t k<t j)
    (strict : ∀ l m, l≠m → t l+t m<1)
    (W : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    (G : StrictDownProfile W t i j k) : False := by
  classical
  let E := {d : Fin n // ¬Nonempty (UpTriangle b (T d))}
  have sub (e : Fin n) : T e ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion T e
  obtain ⟨ai,aj,ak,ag⟩ := G.capA
  obtain ⟨bi,bj,bk,bg⟩ := G.capB
  obtain ⟨ci,cj,ck,cg⟩ := G.capC
  have strictAC := strict i k ik
  have half := (W G.A).width_le_cap (sub G.A.val) i
  have gappts (e : Fin n) (down : Nonempty (DownTriangle b (T e))) (x : Plane) (hx : x ∈ T e)
      (zero : b.coord j x=0) : x=cutPoint b t i k ∨ x=cutPoint b t k i := by
    let d : E := ⟨e,down.some.not_upright⟩
    obtain ⟨hwidth,co⟩ := (W d).boundary_caps (sub e) hx zero
    have eqpts (a c : Fin 3) (ac : a ≠ c) (aj : a ≠ j) (cj : c ≠ j)
        (ha : b.coord a x = 1-t a) (hc : b.coord c x = t a) : x = cutPoint b t a c := by
      apply b.ext_elem
      intro r
      have h : r = a ∨ r = c ∨ r = j := by omega
      rcases h with h|h|h <;> subst r <;> simp [cut_coord,ac,ac.symm,aj.symm,cj.symm,ha,hc,zero]
    rcases G.exhaust d with h|h|h
    · rw [h] at co
      exact Or.inl (eqpts i k ik ij jk.symm (by linarith [co i ij]) (by linarith [co k jk.symm]))
    · rw [h] at hwidth; exfalso; linarith
    · rw [h] at co
      exact Or.inr (eqpts k i ik.symm jk.symm ij (by linarith [co k jk.symm]) (by linarith [co i ij]))
  let orient := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  obtain ⟨u,U,uout,hU⟩ := only_gap_owner_from_down_points b t f T (fun z => equilateral_closed (shape z))
    cov dis orient (fun z => (corn z).1) (fun z => (corn z).2.1) (fun z => (corn z).2.2)
    ij.symm jk ik strictAC gappts
  obtain ⟨uj,uk,ui,ug⟩ := hU
  have ub := down_overlap_bound (W G.A) (W G.C) (dis _ _ (fun h => G.ac (Subtype.ext h)))
  have sum3 (F : Fin 3 → ℝ) : ∑ m, F m = F i+F j+F k := by
    have hu : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
      ext m
      simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
      omega
    rw [hu]; simp [ij,ik,jk,add_assoc]
  rw [sum3,ai,aj,ak,ci,cj,ck,
    min_eq_right (by linarith : t k ≤ 1-t i), min_eq_right (by linarith : t k ≤ t i),
    min_eq_left (by linarith : t i ≤ 1-t k)] at ub
  let C := (UpTriangle.corner b k (t k) (corn k).1).castSet (corn k).2.2.symm
  have wc : C.g=t k := UpTriangle.castSet_g ..
  have ne : U.g ≠ t k := by
    intro eq
    obtain ⟨v,hv⟩ := U.translate_of_equal_width C (eq.trans wc.symm)
    exact per u (f k) (fun h => uout ⟨k,h.symm⟩) v hv
  have wide : t k < U.g := lt_of_le_of_ne (by linarith) ne.symm
  let r := (U.g - t k)/(2*U.g)
  have pos : 0 < 2*U.g := mul_pos (by norm_num) U.pos
  have rh : 0 < r := div_pos (sub_pos.mpr wide) pos
  have r1 : r < 1 := by apply (div_lt_one pos).mpr; linarith [(corn k).1,U.pos]
  have val : r*U.g = (U.g-t k)/2 := by dsimp [r]; field_simp [U.pos.ne']
  let y := lineMap (U.v j) (U.v k) r
  have yc (m : Fin 3) : b.coord m y = (1-r)*(U.a m + if m=j then U.g else 0) +
      r*(U.a m + if m=k then U.g else 0) := by simp [y,apply_lineMap,lineMap_apply_ring,U.coords]
  have yj : t k < b.coord j y := by rw [yc]; simp [uj,jk]; nlinarith only [val,wide]
  have yk : t i < b.coord k y := by rw [yc]; simp [uk,jk.symm]; nlinarith only [val,wide]
  have edge := up_edge_in_nonup b T side shape cov dis U (k:=i) (by linarith [(corn k).1]) ij ik jk
  obtain ⟨d,yd⟩ := mem_iUnion.mp (edge (lineMap_mem_segment ℝ (U.v j) (U.v k) ⟨rh.le,r1.le⟩))
  have ybound (m) : b.coord m y ≤ (W d).a m := ((W d).mem_iff _).mp yd m
  rcases G.exhaust d with h|h|h
  · have e := ybound k; rw [h,ak] at e; linarith
  · have e := ybound k; rw [h,bk] at e; linarith
  · have e := ybound j; rw [h,cj] at e; linarith

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem three_down_strict_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l) = convexHull ℝ (range b))
    (dis : ∀ e d, e ≠ d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e ≠ d → ∀ v : Plane, T d ≠ (fun x => x+v) '' T e)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=3)
    (tin : Function.Injective t) (strict : ∀ i j, i≠j → t i+t j<1) : False := by
  classical
  have sorted : ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ t j < t i ∧ t k < t j := by
    have h01 := lt_or_gt_of_ne (tin.ne (by decide : (0:Fin 3) ≠ 1))
    have h02 := lt_or_gt_of_ne (tin.ne (by decide : (0:Fin 3) ≠ 2))
    have h12 := lt_or_gt_of_ne (tin.ne (by decide : (1:Fin 3) ≠ 2))
    rcases h01 with h01|h01 <;> rcases h02 with h02|h02 <;> rcases h12 with h12|h12 <;>
      first | exact ⟨0,1,2,by decide,by decide,by decide,by linarith,by linarith⟩
            | exact ⟨0,2,1,by decide,by decide,by decide,by linarith,by linarith⟩
            | exact ⟨1,0,2,by decide,by decide,by decide,by linarith,by linarith⟩
            | exact ⟨1,2,0,by decide,by decide,by decide,by linarith,by linarith⟩
            | exact ⟨2,0,1,by decide,by decide,by decide,by linarith,by linarith⟩
            | exact ⟨2,1,0,by decide,by decide,by decide,by linarith,by linarith⟩
  obtain ⟨i,j,k,ij,ik,jk,ba,cb⟩ := sorted
  let D := {d : Fin n // ¬ Nonempty (UpTriangle b (T d))}
  have ex (d : D) : Nonempty (DownTriangle b (T d.val)) :=
    (orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2 d.val).resolve_left d.property
  let W (d : D) := Classical.choice (ex d)
  obtain ⟨G⟩ := strict_down_profile card b t (fun d : D => T d.val) W
    (fun d => cov ▸ subset_iUnion T d.val)
    (fun a c ac => by
      obtain ⟨d,nd,hd⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis corn a c ac
      exact ⟨⟨d,nd⟩,hd⟩) i j k ij ik jk ba cb strict
  exact strict_down_gap_impossible b t f T side shape cov dis per corn i j k ij ik jk ba cb strict W G

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

/-- The cross section at a fixed barycentric height, measured in a second coordinate. -/
def slice (b : AffineBasis (Fin 3) ℝ Plane) (i j : Fin 3) (h : ℝ) (T : Set Plane) : Set ℝ :=
  {u | ∃ p ∈ T, b.coord i p = h ∧ b.coord j p = u}

private theorem third_coord (b : AffineBasis (Fin 3) ℝ Plane) {i j k : Fin 3}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (p : Plane) :
    b.coord k p = 1-b.coord i p-b.coord j p := by
  have s := b.sum_coord_apply_eq_one p
  rw [Fin.sum_univ_three] at s
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith

private theorem coordinates_point (b : AffineBasis (Fin 3) ℝ Plane) {i j : Fin 3} (ij : i ≠ j)
    (x y : ℝ) : ∃ p : Plane, b.coord i p=x ∧ b.coord j p=y := by
  let w (t : Fin 3) := if t=i then x else if t=j then y else 1-x-y
  have total : ∑ t,w t = 1 := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp_all [w] <;> ring
  let p := Finset.univ.affineCombination ℝ b w
  have v (t) : b.coord t p = w t := b.coord_apply_combination_of_mem (Finset.mem_univ _) total
  exact ⟨p,by simp [v,w],by simp [v,w,ij.symm]⟩

theorem UpTriangle.slice_eq {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (U : UpTriangle b T) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) {h : ℝ}
    (hh : U.a i ≤ h) : slice b i j h T = Icc (U.a j) (1-h-U.a k) := by
  ext y
  constructor
  · rintro ⟨p,hp,hi,hj⟩
    have c := third_coord b ij ik jk p
    obtain h := (U.mem_iff p).1 hp
    exact ⟨hj ▸ h j, by linarith [h k]⟩
  · rintro ⟨hy0,hy1⟩
    obtain ⟨p,hi,hj⟩ := coordinates_point b ij h y
    have c := third_coord b ij ik jk p
    refine ⟨p,(U.mem_iff p).2 ?_,hi,hj⟩
    intro l
    have hl : l=i ∨ l=j ∨ l=k := by omega
    rcases hl with rfl|rfl|rfl <;> linarith

theorem DownTriangle.slice_eq {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) {h : ℝ}
    (hh : h ≤ D.a i) : slice b i j h T = Icc (1-h-D.a k) (D.a j) := by
  ext y
  constructor
  · rintro ⟨p,hp,hi,hj⟩
    have c := third_coord b ij ik jk p
    obtain h := (D.mem_iff p).1 hp
    exact ⟨by linarith [h k],hj ▸ h j⟩
  · rintro ⟨hy0,hy1⟩
    obtain ⟨p,hi,hj⟩ := coordinates_point b ij h y
    have c := third_coord b ij ik jk p
    refine ⟨p,(D.mem_iff p).2 ?_,hi,hj⟩
    intro l
    have hl : l=i ∨ l=j ∨ l=k := by omega
    rcases hl with rfl|rfl|rfl <;> linarith

theorem UpTriangle.slice_empty {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (U : UpTriangle b T) (i j : Fin 3) {h : ℝ} (hh : h < U.a i) : slice b i j h T = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨p,hp,hi,_⟩
  exact hh.not_ge (hi ▸ (U.mem_iff p).1 hp i)

theorem DownTriangle.slice_empty {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) (i j : Fin 3) {h : ℝ} (hh : D.a i < h) : slice b i j h T = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨p,hp,hi,_⟩
  exact hh.not_ge (hi ▸ (D.mem_iff p).1 hp i)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

def LevelContact (f : Plane →ᵃ[ℝ] ℝ) (h : ℝ) (T : Set Plane) : Prop :=
  ∃ p ∈ T, ∃ q ∈ T, f p = h ∧ f q = h ∧ p ≠ q

private theorem segment_level_finite (f : Plane →ᵃ[ℝ] ℝ) (h : ℝ) (A B : Plane)
    (hne : ¬ (f A=h ∧ f B=h)) : (segment ℝ A B ∩ {x | f x=h}).Finite := by
  apply Subsingleton.finite
  rintro p ⟨hp,fhp⟩ q ⟨hq,fhq⟩
  rw [segment_eq_image_lineMap] at hp hq
  obtain ⟨a,_,rfl⟩ := hp
  obtain ⟨c,_,rfl⟩ := hq
  change f (lineMap A B a) = h at fhp
  change f (lineMap A B c) = h at fhq
  rw [apply_lineMap,lineMap_apply_ring] at fhp fhq
  by_contra! hzz
  have ne : a ≠ c := fun H => hzz (H ▸ rfl)
  have zero : (a-c)*(f B-f A) = 0 := by linarith only [fhp,fhq]
  have eq : f B = f A := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ne))
  rw [eq] at fhp
  exact hne ⟨by linarith,by linarith⟩

/-- A triangle without a supporting side at the given height has only finitely many
boundary points at that height. -/
theorem triangle_level_finite (b : AffineBasis (Fin 3) ℝ Plane) (f : Plane →ᵃ[ℝ] ℝ) (h : ℝ)
    (none : ∀ i j, i ≠ j → ¬ (f (b i) = h ∧ f (b j) = h)) :
    (((convexHull ℝ (range b)) \ interior (convexHull ℝ (range b))) ∩ {x | f x=h}).Finite := by
  let G (i : Fin 3) := convexHull ℝ (range b) ∩ {x | b.coord i x=0}
  have finite (i : Fin 3) : (G i ∩ {x | f x=h}).Finite := by
    obtain ⟨j,k,hij,hik,hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by fin_cases i <;> decide
    dsimp [G]
    rw [triangle_coordinate_face b hij hik hjk]
    exact segment_level_finite f h _ _ (none j k hjk)
  apply (finite_iUnion finite).subset
  rintro p ⟨⟨hp,nh⟩,eq⟩
  rw [b.interior_convexHull] at nh
  have ex : ∃ i, ¬ 0 < b.coord i p := not_forall.mp nh
  obtain ⟨i,hi⟩ := ex
  have hp2 := hp
  rw [b.convexHull_eq_nonneg_coord] at hp2
  exact mem_iUnion.mpr ⟨i,⟨hp,by exact le_antisymm (le_of_not_gt hi) (hp2 i)⟩,eq⟩

theorem boundary_level_finite_of_no_side {s : ℝ} {T : Set Plane} (shape : IsEquilateralTriangle s T)
    (f : Plane →ᵃ[ℝ] ℝ) (h : ℝ)
    (hn : LevelContact f h T → ¬((∀ p ∈ T, f p ≤ h) ∨ (∀ p ∈ T, h ≤ f p))) :
    ((T \ interior T) ∩ {x | f x=h}).Finite := by
  obtain ⟨hs,A,B,C,hAB,hBC,hCA,hT⟩ := shape
  let b := triangleBasis (equilateral_independent hs hAB hBC hCA)
  have eqT : T = convexHull ℝ (range b) := hT.trans (congrArg (convexHull ℝ) (triangleBasis_range _)).symm
  rw [eqT]
  apply triangle_level_finite
  intro i j hij hh
  have mem (i : Fin 3) : b i ∈ T := eqT ▸ subset_convexHull ℝ _ (mem_range_self i)
  have neq : b i ≠ b j := by
    intro he
    have v := congrArg (b.coord i) he
    simp [b.coord_apply,hij] at v
  have bad := hn ⟨b i,mem i,b j,mem j,hh.1,hh.2,neq⟩
  obtain ⟨k,hki,hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by fin_cases i <;> fin_cases j <;> decide
  apply bad
  rcases le_total (f (b k)) h with hk|hk
  · left
    rw [eqT]
    apply convexHull_min _ ((convex_Iic h).affine_preimage f)
    rintro _ ⟨m,rfl⟩
    have all : m=i ∨ m=j ∨ m=k := by omega
    rcases all with rfl|rfl|rfl <;> first | exact hh.1.le | exact hh.2.le | exact hk
  · right
    rw [eqT]
    apply convexHull_min _ ((convex_Ici h).affine_preimage f)
    rintro _ ⟨m,rfl⟩
    have all : m=i ∨ m=j ∨ m=k := by omega
    rcases all with rfl|rfl|rfl <;> first | exact hh.1.ge | exact hh.2.ge | exact hk

end TriLower
end

section
open Set MeasureTheory OMA.S_oeis_a290653
namespace TriLower

theorem slice_image (b : AffineBasis (Fin 3) ℝ Plane) (i j : Fin 3) (h : ℝ) (T : Set Plane) :
    slice b i j h T = b.coord j '' (T ∩ (b.coord i) ⁻¹' {h}) := by
  ext y
  constructor
  · rintro ⟨p,hp,hi,hj⟩
    exact ⟨p,⟨hp,hi⟩,hj⟩
  · rintro ⟨p,⟨hp,hi⟩,hj⟩
    exact ⟨p,hp,hi,hj⟩

theorem isCompact_slice {s : ℝ} {T : Set Plane} (shape : IsEquilateralTriangle s T)
    (b : AffineBasis (Fin 3) ℝ Plane) (i j : Fin 3) (h : ℝ) : IsCompact (slice b i j h T) := by
  obtain ⟨_,A,B,C,_,_,_,rfl⟩ := shape
  rw [slice_image]
  exact ((((finite_singleton C).insert B |>.insert A).isCompact_convexHull ℝ).inter_right
    (isClosed_singleton.preimage (continuous_barycentric_coord b i))).image (continuous_barycentric_coord b j)

private theorem coords_unique (b : AffineBasis (Fin 3) ℝ Plane) {i j : Fin 3} (ij : i ≠ j)
    {p q : Plane} (hi : b.coord i p=b.coord i q) (hj : b.coord j p=b.coord j q) : p=q := by
  apply b.ext_elem
  intro k
  have s := b.sum_coord_apply_eq_one p
  have t := b.sum_coord_apply_eq_one q
  rw [Fin.sum_univ_three] at s t
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith

theorem regular_slice_total {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) {i j : Fin 3} (ij : i≠j)
    {T : Fin n → Set Plane} {s : Fin n → ℝ} (shape : ∀ v, IsEquilateralTriangle (s v) (T v))
    (cov : (⋃ v,T v) = convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v))) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ h, h ∉ E →
      ∑ v, volume.real (slice b i j h (T v)) = volume.real (slice b i j h (convexHull ℝ (range b))) := by
  classical
  have hs (u : Fin n) : ∃ f : AffineBasis (Fin 3) ℝ Plane, T u = convexHull ℝ (range f) := by
    obtain ⟨h,A,B,C,ab,bc,ca,ht⟩ := shape u
    exact ⟨triangleBasis (equilateral_independent h ab bc ca), by rwa [triangleBasis_range]⟩
  choose f hf using hs
  let E := ⋃ u, range (fun k => b.coord i (f u k))
  refine ⟨E,finite_iUnion (fun _ => finite_range _),?_⟩
  intro h hn
  have faces (u : Fin n) : ((T u \ interior (T u)) ∩ {p | b.coord i p=h}).Finite := by
    rw [hf]
    apply triangle_level_finite
    rintro l k hl ⟨he,_⟩
    exact hn (mem_iUnion.mpr ⟨u,l,he⟩)
  have regular (v : Fin n) : T v ⊆ closure (interior (T v)) := by
    have cv : Convex ℝ (T v) := hf v ▸ convex_convexHull ℝ _
    rw [cv.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty (shape v))]
    exact subset_closure
  let S (v : Fin n) := slice b i j h (T v)
  have finite (u v : Fin n) (ne : u≠v) : (S u ∩ S v).Finite := by
    apply ((faces u).image (b.coord j)).subset
    rintro x ⟨⟨p,hp,cpi,cpj⟩,⟨q,hq,cqi,cqj⟩⟩
    have pq := coords_unique b ij (cpi.trans cqi.symm) (cpj.trans cqj.symm)
    subst q
    have hd := ((dis u v ne).closure_right isOpen_interior).mono_right (regular v)
    exact ⟨p,⟨⟨hp,fun inz => disjoint_left.mp hd inz hq⟩,cpi⟩,cpj⟩
  have eq : (⋃ u, S u) = slice b i j h (convexHull ℝ (range b)) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨u,p,hp,ci,cj⟩ := mem_iUnion.mp hx
      exact ⟨p,cov ▸ mem_iUnion.mpr ⟨u,hp⟩,ci,cj⟩
    · rintro ⟨p,hp,ci,cj⟩
      obtain ⟨u,hu⟩ := mem_iUnion.mp (cov ▸ hp)
      exact mem_iUnion.mpr ⟨u,p,hu,ci,cj⟩
  have add := measureReal_biUnion_finset₀ (μ := (volume : Measure ℝ)) (s := Finset.univ) (f := S)
    (fun u _ v _ ne => (finite u v ne).measure_zero _) (fun u _ => (isCompact_slice (shape u) b i j h).measurableSet.nullMeasurableSet)
    (fun u _ => (isCompact_slice (shape u) b i j h).measure_lt_top.ne)
  simpa only [Finset.mem_univ,iUnion_true,eq,S] using add.symm

end TriLower
end

section
open Set Filter
open scoped Topology
namespace TriLower

noncomputable def sectionWidth (up : Bool) (a g x : ℝ) : ℝ :=
  if up then (if a ≤ x then max (a+g-x) 0 else 0) else (if x ≤ a then max (x-a+g) 0 else 0)

noncomputable def leftWidth (up : Bool) (a g h : ℝ) : ℝ :=
  if up then (if a < h then max (a+g-h) 0 else 0) else (if h ≤ a then max (h-a+g) 0 else 0)

noncomputable def rightWidth (up : Bool) (a g h : ℝ) : ℝ :=
  if up then (if a ≤ h then max (a+g-h) 0 else 0) else (if h < a then max (h-a+g) 0 else 0)

theorem sectionWidth_left (u : Bool) (a g h : ℝ) :
    Tendsto (sectionWidth u a g) (𝓝[<] h) (𝓝 (leftWidth u a g h)) := by
  have small : ∀ᶠ x in 𝓝[<] h, x<h := self_mem_nhdsWithin
  have con1 : Continuous (fun x : ℝ => max (a+g-x) 0) := by fun_prop
  have con2 : Continuous (fun x : ℝ => max (x-a+g) 0) := by fun_prop
  by_cases lt : a<h
  · have gt : ∀ᶠ x in 𝓝[<] h,a<x := (lt_mem_nhds lt).filter_mono nhdsWithin_le_nhds
    cases u
    · simp only [leftWidth, Bool.false_eq_true,if_false,not_le.mpr lt]
      apply tendsto_const_nhds.congr'
      filter_upwards [gt] with x hx
      simp [sectionWidth,not_le.mpr hx]
    · simp only [leftWidth,if_true,lt]
      apply con1.continuousAt.continuousWithinAt.tendsto.congr'
      filter_upwards [gt] with x hx
      simp [sectionWidth,hx.le]
  · cases u
    · simp only [leftWidth,Bool.false_eq_true,if_false,le_of_not_gt lt,if_true]
      apply con2.continuousAt.continuousWithinAt.tendsto.congr'
      filter_upwards [small] with x hx
      simp [sectionWidth,(hx.trans_le (le_of_not_gt lt)).le]
    · simp only [leftWidth,if_true,lt,if_false]
      apply tendsto_const_nhds.congr'
      filter_upwards [small] with x hx
      simp [sectionWidth,not_le.mpr (hx.trans_le (le_of_not_gt lt))]

theorem sectionWidth_right (u : Bool) (a g h : ℝ) :
    Tendsto (sectionWidth u a g) (𝓝[>] h) (𝓝 (rightWidth u a g h)) := by
  have large : ∀ᶠ x in 𝓝[>] h, h<x := self_mem_nhdsWithin
  have con1 : Continuous (fun x : ℝ => max (a+g-x) 0) := by fun_prop
  have con2 : Continuous (fun x : ℝ => max (x-a+g) 0) := by fun_prop
  by_cases lt : h<a
  · have low : ∀ᶠ x in 𝓝[>] h,x<a := (gt_mem_nhds lt).filter_mono nhdsWithin_le_nhds
    cases u
    · simp only [rightWidth,Bool.false_eq_true,if_false,lt,if_true]
      apply con2.continuousAt.continuousWithinAt.tendsto.congr'
      filter_upwards [low] with x hx
      simp [sectionWidth,hx.le]
    · simp only [rightWidth,if_true,not_le.mpr lt,if_false]
      apply tendsto_const_nhds.congr'
      filter_upwards [low] with x hx
      simp [sectionWidth,not_le.mpr hx]
  · cases u
    · simp only [rightWidth,Bool.false_eq_true,if_false,lt]
      apply tendsto_const_nhds.congr'
      filter_upwards [large] with x hx
      simp [sectionWidth,not_le.mpr ((le_of_not_gt lt).trans_lt hx)]
    · simp only [rightWidth,if_true,le_of_not_gt lt]
      apply con1.continuousAt.continuousWithinAt.tendsto.congr'
      filter_upwards [large] with x hx
      simp [sectionWidth,((le_of_not_gt lt).trans_lt hx).le]

theorem sectionWidth_jump (u : Bool) (a g h : ℝ) (hg : 0 ≤ g) :
    rightWidth u a g h - leftWidth u a g h = if a=h then (if u then g else -g) else 0 := by
  rcases lt_trichotomy a h with lt|rfl|lt
  · cases u <;> simp [rightWidth,leftWidth,lt,lt.le,lt.ne,not_lt.mpr lt.le,not_le.mpr lt]
  · cases u <;> simp [rightWidth,leftWidth,hg]
  · cases u <;> simp [rightWidth,leftWidth,lt,lt.le,lt.ne',not_lt.mpr lt.le,not_le.mpr lt]

private theorem finite_avoid {E : Set ℝ} (hE : E.Finite) (h : ℝ) :
    (∀ᶠ x in 𝓝[<] h, x ∉ E) ∧ ∀ᶠ x in 𝓝[>] h, x ∉ E := by
  have reg : ∀ᶠ x in 𝓝 h, x ∉ (E \ {h}) := (show (E \ {h}).Finite from hE.sdiff).isClosed.isOpen_compl.mem_nhds
    (show h ∈ (E \ {h})ᶜ by simp)
  constructor
  · filter_upwards [reg.filter_mono (nhdsWithin_le_nhds (s := Iio h)), self_mem_nhdsWithin] with x hx hlt
    exact fun he => hx ⟨he,ne_of_lt hlt⟩
  · filter_upwards [reg.filter_mono (nhdsWithin_le_nhds (s := Ioi h)), self_mem_nhdsWithin] with x hx hgt
    exact fun he => hx ⟨he,ne_of_gt hgt⟩

theorem width_balance_of_regular_sum {n : ℕ} (up : Fin n → Bool) (a g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i) {E : Set ℝ} (hE : E.Finite)
    (sum : ∀ x, x ∉ E → ∑ i, sectionWidth (up i) (a i) (g i) x = sectionWidth true 0 1 x)
    (h : ℝ) :
    (∑ i, if a i=h then (if up i then g i else -(g i)) else 0) = if h=0 then 1 else 0 := by
  have sl := tendsto_finsetSum Finset.univ (fun i _ => sectionWidth_left (up i) (a i) (g i) h)
  have sr := tendsto_finsetSum Finset.univ (fun i _ => sectionWidth_right (up i) (a i) (g i) h)
  have L := tendsto_nhds_unique (sl.congr' ((finite_avoid hE h).1.mono sum)) (sectionWidth_left true 0 1 h)
  have R := tendsto_nhds_unique (sr.congr' ((finite_avoid hE h).2.mono sum)) (sectionWidth_right true 0 1 h)
  calc
    _ = ∑ i,(rightWidth (up i) (a i) (g i) h-leftWidth (up i) (a i) (g i) h) := by
      apply Finset.sum_congr rfl
      exact fun i _ => (sectionWidth_jump _ _ _ _ (hg i)).symm
    _ = _ := by rw [Finset.sum_sub_distrib,R,L,sectionWidth_jump _ _ _ _ (by norm_num)]; simp [eq_comm]

end TriLower
end

section
open Set MeasureTheory OMA.S_oeis_a290653
namespace TriLower

abbrev OrientedTile (b : AffineBasis (Fin 3) ℝ Plane) (T : Set Plane) :=
  UpTriangle b T ⊕ DownTriangle b T

namespace OrientedTile
variable {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
def upright : OrientedTile b T → Bool := Sum.elim (fun _ => true) (fun _ => false)
def width : OrientedTile b T → ℝ := Sum.elim UpTriangle.g DownTriangle.g
def level (t : OrientedTile b T) (i : Fin 3) : ℝ := t.elim (fun U => U.a i) (fun D => D.a i)

theorem width_pos (t : OrientedTile b T) : 0 < t.width := by
  cases t with
  | inl U => exact U.pos
  | inr D => exact D.pos

private theorem sum_three (f : Fin 3 → ℝ) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∑ x,f x = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

theorem volume_slice (t : OrientedTile b T) {i j : Fin 3} (ij : i≠j) (h : ℝ) :
    volume.real (slice b i j h T) = sectionWidth t.upright (t.level i) t.width h := by
  obtain ⟨k,ik,jk⟩ : ∃ k : Fin 3, i≠k ∧ j≠k := by fin_cases i <;> fin_cases j <;> decide
  cases t with
  | inl U =>
    change _ = if U.a i ≤ h then max (U.a i+U.g-h) 0 else 0
    by_cases hh : U.a i ≤ h
    · rw [if_pos hh,U.slice_eq ij ik jk hh,Real.volume_real_Icc]
      have eq := U.sum_lower
      rw [sum_three U.a ij ik jk] at eq
      congr 1
      linarith
    · rw [if_neg hh,U.slice_empty i j (lt_of_not_ge hh)]
      simp
  | inr D =>
    change _ = if h ≤ D.a i then max (h-D.a i+D.g) 0 else 0
    by_cases hh : h ≤ D.a i
    · rw [if_pos hh,D.slice_eq ij ik jk hh,Real.volume_real_Icc]
      have eq := D.sum_upper
      rw [sum_three D.a ij ik jk] at eq
      congr 1
      linarith
    · rw [if_neg hh,D.slice_empty i j (lt_of_not_ge hh)]
      simp

end OrientedTile

/-- Across every positive internal level, the total width of upward bases equals the
total width of downward bases. At level zero the excess upward width is one. -/
theorem signed_edge_balance {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ v, IsEquilateralTriangle (s v) (T v)) (cov : (⋃ v,T v) = convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (tiles : ∀ v, OrientedTile b (T v)) (i : Fin 3) (h : ℝ) :
    (∑ v, if (tiles v).level i=h then
        (if (tiles v).upright then (tiles v).width else -(tiles v).width) else 0) =
      if h=0 then 1 else 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨E,hE,hs⟩ := regular_slice_total b hj.symm shape cov dis
  let outer : UpTriangle b (convexHull ℝ (range b)) :=
    ⟨b,fun _ => 0,1,by norm_num,rfl,by intro k l; simp [b.coord_apply]⟩
  let O : OrientedTile b (convexHull ℝ (range b)) := Sum.inl outer
  apply width_balance_of_regular_sum _ _ _ (fun v => (tiles v).width_pos.le) hE
  intro x hx
  have e := hs x hx
  simp_rw [OrientedTile.volume_slice (tiles _) hj.symm,OrientedTile.volume_slice O hj.symm] at e
  exact e

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower.OrientedTile
variable {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}

def signedWidth (t : OrientedTile b S) : ℝ := if t.upright then t.width else -t.width

def vertex (t : OrientedTile b S) (i : Fin 3) : Plane := t.elim (fun U => U.v i) (fun D => D.v i)

theorem hull (t : OrientedTile b S) : S = convexHull ℝ (range t.vertex) := by
  cases t with
  | inl U => exact U.hull
  | inr D => exact D.hull

theorem vertex_coord (t : OrientedTile b S) (i j : Fin 3) :
    b.coord i (t.vertex j) = t.level i + if i=j then t.signedWidth else 0 := by
  cases t with
  | inl U => exact U.coords i j
  | inr D => exact D.coords i j

theorem signed_ne_zero (t : OrientedTile b S) : t.signedWidth ≠ 0 := by
  cases t with
  | inl U => exact U.pos.ne'
  | inr D => exact neg_ne_zero.mpr D.pos.ne'

theorem level_sum (t : OrientedTile b S) : t.signedWidth + ∑ i,t.level i = 1 := by
  cases t with
  | inl U => change U.g + ∑ i,U.a i = 1; rw [U.sum_lower]; ring
  | inr D => change -D.g + ∑ i,D.a i = 1; rw [D.sum_upper]; ring

theorem level_nonneg (t : OrientedTile b S) (sub : S ⊆ convexHull ℝ (range b)) (i : Fin 3) :
    0 ≤ t.level i := by
  obtain ⟨j,hj⟩ := exists_ne i
  have hm : t.vertex j ∈ S := (Set.ext_iff.mp t.hull _).mpr (subset_convexHull ℝ _ (mem_range_self _))
  have h := sub hm
  rw [b.convexHull_eq_nonneg_coord] at h
  simpa [t.vertex_coord,Ne.symm hj] using h i

theorem vertex_bounds (t : OrientedTile b S) (sub : S ⊆ convexHull ℝ (range b)) (i j : Fin 3) :
    b.coord i (t.vertex j) ∈ Icc (0:ℝ) 1 := by
  have hm : t.vertex j ∈ S := (Set.ext_iff.mp t.hull _).mpr (subset_convexHull ℝ _ (mem_range_self j))
  have hc := sub hm
  rw [b.convexHull_eq_nonneg_coord] at hc
  have total := b.sum_coord_apply_eq_one (t.vertex j)
  rw [Fin.sum_univ_three] at total
  exact ⟨hc i, by fin_cases i <;> dsimp <;> linarith [hc 0,hc 1,hc 2]⟩

theorem level_bounds (t : OrientedTile b S) (sub : S ⊆ convexHull ℝ (range b)) (i : Fin 3) :
    t.level i ∈ Icc (0:ℝ) 1 ∧ t.level i+t.signedWidth ∈ Icc (0:ℝ) 1 := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨by simpa [t.vertex_coord,Ne.symm hj] using t.vertex_bounds sub i j,
    by simpa [t.vertex_coord] using t.vertex_bounds sub i i⟩

theorem corner_iff (t : OrientedTile b S) (sub : S ⊆ convexHull ℝ (range b)) (i : Fin 3) :
    b i ∈ S ↔ ∀ j, j≠i → t.level j=0 := by
  have bounds (j) := t.level_bounds sub j
  cases t with
  | inl U =>
    change b i ∈ S ↔ ∀ j,j≠i → U.a j=0
    rw [U.mem_iff]
    constructor
    · intro h j ne
      exact le_antisymm (by simpa [b.coord_apply,ne] using h j) (bounds j).1.1
    · intro h j
      by_cases ne : j=i
      · simpa [ne,b.coord_apply] using (show U.a i ≤ 1 from (bounds i).1.2)
      · simp [h j ne,b.coord_apply,ne]
  | inr D =>
    change b i ∈ S ↔ ∀ j,j≠i → D.a j=0
    obtain ⟨j,k,ji,ki,jk⟩ : ∃ j k : Fin 3,j≠i ∧ k≠i ∧ j≠k := by fin_cases i <;> decide
    have non (o) : D.g≤D.a o := by
      have H : 0≤ D.a o + -D.g := (bounds o).2.1
      linarith
    have sum : D.a i+D.a j+D.a k=1+D.g := by
      have e := D.sum_upper
      rw [Fin.sum_univ_three] at e
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> linarith
    constructor
    · intro h
      have hi := (D.mem_iff _).1 h i
      rw [b.coord_apply,if_pos rfl] at hi
      exfalso
      linarith [non j,non k,D.pos]
    · intro h
      exfalso
      linarith [h j ji,non j,D.pos]

theorem translate_of_equal_signed_width (u : OrientedTile b S) (t : OrientedTile b T)
    (eq : u.signedWidth = t.signedWidth) : ∃ w : Plane, T=(fun x=>x+w) '' S := by
  let w := t.vertex 0 - u.vertex 0
  have move (j : Fin 3) : u.vertex j+w=t.vertex j := by
    apply b.ext_elem
    intro i
    have m := (b.coord i).map_vadd (u.vertex j) (t.vertex 0 -ᵥ u.vertex 0)
    rw [AffineMap.linearMap_vsub] at m
    change b.coord i (w+u.vertex j) = (b.coord i (t.vertex 0)-b.coord i (u.vertex 0))+b.coord i (u.vertex j) at m
    rw [add_comm _ w,m,t.vertex_coord,t.vertex_coord,u.vertex_coord,u.vertex_coord,eq]
    ring
  refine ⟨w,?_⟩
  let F := scaleAt 1 w
  have fe : (fun x : Plane => x+w) = F := by funext x; change _=(1:ℝ) • x+w; simp
  rw [fe,t.hull,u.hull,image_convexHull,←range_comp]
  congr 1
  apply congrArg range
  funext j
  change t.vertex j=(1:ℝ) • u.vertex j+w
  simpa using (move j).symm

end TriLower.OrientedTile
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem base_widths {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : UpTriangle b S) (D : DownTriangle b T) {k j : Fin 3} (jk : j≠k)
    (height : U.a k=D.a k)
    (eq : S ∩ {x | b.coord k x=U.a k} = T ∩ {x | b.coord k x=U.a k}) :
    U.a j=D.a j-D.g ∧ U.a j+U.g=D.a j := by
  obtain ⟨m,mj,mk⟩ : ∃ m : Fin 3, m≠j ∧ m≠k := by fin_cases j <;> fin_cases k <;> decide
  have u (r : Fin 3) (rk : r≠k) : U.v r ∈ T := by
    have h : U.v r ∈ S ∩ {x | b.coord k x=U.a k} :=
      ⟨(Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self r)),by simp [U.coords,Ne.symm rk]⟩
    exact (eq ▸ h).1
  have d (r : Fin 3) (rk : r≠k) : D.v r ∈ S := by
    have h : D.v r ∈ T ∩ {x | b.coord k x=U.a k} :=
      ⟨(Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self r)),by simp [D.coords,Ne.symm rk,height]⟩
    exact (eq.symm ▸ h).1
  have lower : T ⊆ (b.coord j) ⁻¹' Ici (D.a j-D.g) := by
    apply (subset_of_eq D.hull).trans (convexHull_min _ (Convex.affine_preimage _ (convex_Ici _)))
    rintro _ ⟨r,rfl⟩
    change _ ≤ b.coord j (D.v r)
    rw [D.coords]; split_ifs <;> linarith [D.pos]
  have upper : S ⊆ (b.coord j) ⁻¹' Iic (U.a j+U.g) := by
    apply (subset_of_eq U.hull).trans (convexHull_min _ (Convex.affine_preimage _ (convex_Iic _)))
    rintro _ ⟨r,rfl⟩
    change b.coord j (U.v r) ≤ _
    rw [U.coords]; split_ifs <;> linarith [U.pos]
  have a := (U.mem_iff _).mp (d j jk) j
  have c : D.a j-D.g ≤ b.coord j (U.v m) := lower (u m mk)
  have e := (D.mem_iff _).mp (u j jk) j
  have f : b.coord j (D.v m) ≤ U.a j+U.g := upper (d m mk)
  simp [U.coords,D.coords,Ne.symm mj] at a c e f
  exact ⟨by linarith,by linarith⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

structure SealedInteriorConfig {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (i j k : Fin 3) where
  p : Fin n
  q : Fin n
  e : Fin n
  P : UpTriangle b (T p)
  Q : UpTriangle b (T q)
  U : UpTriangle b (T e)
  pout : p ∉ range f
  qout : q ∉ range f
  eout : e ∉ range f
  pq : p ≠ q
  pe : p ≠ e
  qe : q ≠ e
  Pcoords : P.a i=t k ∧ P.a j=0 ∧ P.a k=t i ∧ P.g=1-t i-t k
  Qcoords : Q.a i=0 ∧ Q.a j=t k ∧ Q.a k=t j ∧ Q.g=1-t j-t k
  inward : ∀ l, 0 < U.a l
  exhaust : ∀ v, Nonempty (UpTriangle b (T v)) → v∈range f ∨ v=p ∨ v=q ∨ v=e

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

def ThreeLevelRow {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin n → Set Plane) (l k : Fin 3) : Prop :=
  ∃ (z : Fin 3→Fin n) (W : ∀ r, UpTriangle b (T (z r))),
    (∀ r, 0<(W r).a l ∧ (W r).a l<1) ∧ Function.Injective (fun r => (W r).a l) ∧
    ∃ bad : Fin 3, ∀ r, l≠k ∨ r≠bad →
      ∀ j (V : UpTriangle b (T j)), V.a l=(W r).a l → j=z r

theorem weak_three_of_classification {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n → Set Plane} {l k : Fin 3}
    {x y z : Fin n} (X : UpTriangle b (T x)) (Y : UpTriangle b (T y)) (Z : UpTriangle b (T z))
    (xp : 0<X.a l ∧ X.a l<1) (yp : 0<Y.a l ∧ Y.a l<1) (zp : 0<Z.a l ∧ Z.a l<1)
    (xy : X.a l≠Y.a l) (xz : X.a l≠Z.a l) (yz : Y.a l≠Z.a l) (h : ℝ)
    (ex : ∀ v (V : UpTriangle b (T v)), 0<V.a l → v=x ∨ v=y ∨ v=z ∨ l=k ∧ V.a l=h) :
    ThreeLevelRow b T l k := by
  classical
  let p : Fin 3 → Fin n := ![x,y,z]
  let W : ∀ r, UpTriangle b (T (p r)) :=
    Fin.cases X (Fin.cases Y (Fin.cases Z (fun v => Fin.elim0 v)))
  have z0 : (W 0).a l=X.a l := rfl
  have z1 : (W 1).a l=Y.a l := rfl
  have z2 : (W 2).a l=Z.a l := rfl
  have pos (r : Fin 3) : 0<(W r).a l ∧ (W r).a l<1 := by
    fin_cases r <;> first | exact xp | exact yp | exact zp
  have inj : Function.Injective (fun r => (W r).a l) := by
    intro u v eq
    fin_cases u <;> fin_cases v <;> first | rfl |
      (simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,z0,z1,z2] at eq; solve_by_elim [Ne.symm])
  obtain ⟨bad,hbad⟩ : ∃ bad : Fin 3, ∀ u, (W u).a l=h → u=bad := by
    by_cases e : ∃ u, (W u).a l=h
    · exact ⟨e.choose,fun u H => inj (H.trans e.choose_spec.symm)⟩
    · exact ⟨0,fun u H => (e ⟨u,H⟩).elim⟩
  refine ⟨p,W,pos,inj,bad,?_⟩
  intro r good v V eq
  rcases ex v V (eq ▸ (pos r).1) with rfl|rfl|rfl|⟨kl,H⟩
  · have rr : r=0 := inj (eq.symm.trans (V.lower_unique X l))
    exact rr ▸ rfl
  · have rr : r=1 := inj (eq.symm.trans (V.lower_unique Y l))
    exact rr ▸ rfl
  · have rr : r=2 := inj (eq.symm.trans (V.lower_unique Z l))
    exact rr ▸ rfl
  · exact (good.elim (fun q => q kl) (fun q => q (hbad _ (eq.symm.trans H)))).elim

theorem sealed_interior_levels {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n→Set Plane}
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) (ba : t j<t i) (cb : t k<t j)
    (sealed : t i+t j=1) (G : SealedInteriorConfig b t f T i j k)
    (si : G.U.a i≠t k) (sj : G.U.a j≠t k) (l : Fin 3) : ThreeLevelRow b T l k := by
  classical
  let C (r) := (UpTriangle.corner b r (t r) (corn r).1).castSet (corn r).2.2.symm
  have ca (r m) : (C r).a m=(1-t r)*(if m=r then 1 else 0) := UpTriangle.castSet_a ..
  have self (r) : (C r).a r=1-t r := by simp [ca]
  have ceil (r) : G.U.a r < 1-t r := by
    have h : G.U.v r ∈ T G.e := (Set.ext_iff.mp G.U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self r))
    have hc : G.U.v r ∈ clipped b t := res ▸ mem_iUnion.mpr ⟨⟨G.e,G.eout⟩,h⟩
    have hh := (hc r).2
    simp [G.U.coords] at hh
    linarith [G.U.pos]
  obtain ⟨pi,pj,pk,pw⟩ := G.Pcoords
  obtain ⟨qi,qj,qk,qw⟩ := G.Qcoords
  have owner (r v) (V : UpTriangle b (T v)) (pos : 0<V.a r) : v=f r ∨ v=G.p ∨ v=G.q ∨ v=G.e := by
    rcases G.exhaust v ⟨V⟩ with ⟨a,eq⟩|p|q|e
    · by_cases h : r=a
      · exact Or.inl (h ▸ eq.symm)
      · have s := V.lower_unique ((C a).castSet (congrArg T eq)) r
        rw [UpTriangle.castSet_a,ca,if_neg h,mul_zero] at s
        linarith
    · exact Or.inr (Or.inl p)
    · exact Or.inr (Or.inr (Or.inl q))
    · exact Or.inr (Or.inr (Or.inr e))
  have cases : l=i ∨ l=j ∨ l=k := by omega
  rcases cases with rfl|rfl|rfl
  · refine weak_three_of_classification (C l) G.P G.U ?_ ?_ ?_ ?_ ?_ ?_ 0 ?_
    · rw [self]; exact ⟨by linarith [(corn l).2.1],by linarith [(corn l).1]⟩
    · rw [pi]; exact ⟨(corn k).1,(corn k).2.1⟩
    · exact ⟨G.inward l,by linarith [ceil l,(corn l).1]⟩
    · rw [self,pi]; linarith
    · rw [self]; linarith [ceil l]
    · rw [pi]; exact si.symm
    · intro v V pos
      rcases owner l v V pos with H|H|H|H
      · exact Or.inl H
      · exact Or.inr (Or.inl H)
      · have hh := V.lower_unique (G.Q.castSet (congrArg T H.symm)) l
        rw [UpTriangle.castSet_a,qi] at hh; linarith
      · exact Or.inr (Or.inr (Or.inl H))
  · refine weak_three_of_classification (C l) G.Q G.U ?_ ?_ ?_ ?_ ?_ ?_ 0 ?_
    · rw [self]; exact ⟨by linarith [(corn l).2.1],by linarith [(corn l).1]⟩
    · rw [qj]; exact ⟨(corn k).1,(corn k).2.1⟩
    · exact ⟨G.inward l,by linarith [ceil l,(corn l).1]⟩
    · rw [self,qj]; linarith
    · rw [self]; linarith [ceil l]
    · rw [qj]; exact sj.symm
    · intro v V pos
      rcases owner l v V pos with H|H|H|H
      · exact Or.inl H
      · have hh := V.lower_unique (G.P.castSet (congrArg T H.symm)) l
        rw [UpTriangle.castSet_a,pj] at hh; linarith
      · exact Or.inr (Or.inl H)
      · exact Or.inr (Or.inr (Or.inl H))
  · refine weak_three_of_classification (C l) G.P G.Q ?_ ?_ ?_ ?_ ?_ ?_ (G.U.a l) ?_
    · rw [self]; exact ⟨by linarith [(corn l).2.1],by linarith [(corn l).1]⟩
    · rw [pk]; exact ⟨(corn i).1,(corn i).2.1⟩
    · rw [qk]; exact ⟨(corn j).1,(corn j).2.1⟩
    · rw [self,pk]; linarith
    · rw [self,qk]; linarith
    · rw [pk,qk]; linarith
    · intro v V pos
      rcases owner l v V pos with H|H|H|H
      · exact Or.inl H
      · exact Or.inr (Or.inl H)
      · exact Or.inr (Or.inr (Or.inl H))
      · have hh := V.lower_unique (G.U.castSet (congrArg T H.symm)) l
        rw [UpTriangle.castSet_a] at hh
        exact Or.inr (Or.inr (Or.inr ⟨rfl,hh⟩))

end TriLower
end

section
open Set
namespace TriLower

/-- Four objects realizing three distinct values give two values with exactly one witness. -/
theorem two_single_levels {E : Type*} [Fintype E] (card : Fintype.card E=4)
    (v : E→ℝ) (l : Fin 3→ℝ) (linj : Function.Injective l) (hit : ∀ i, ∃ d, v d=l i) :
    ∃ a c : Fin 3, a≠c ∧ ∃ d e : E, d≠e ∧ v d=l a ∧ v e=l c ∧
      (∀ x, v x=l a → x=d) ∧ ∀ x, v x=l c → x=e := by
  classical
  choose f hf using hit
  have fi : Function.Injective f := fun i j h => linj ((hf i).symm.trans ((congrArg v h).trans (hf j)))
  let F := Finset.univ.image f
  have cf : F.card=3 := by simp [F,Finset.card_image_of_injective _ fi]
  have allcard : (Finset.univ : Finset E).card=4 := by simpa using card
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card (show F.card < Finset.univ.card by omega)
  have tot : insert z F = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_insert_of_notMem hz,cf,allcard]
  obtain ⟨r,hr⟩ : ∃ r : Fin 3, ∀ a, v z=l a → a=r := by
    by_cases H : ∃ a, v z=l a
    · obtain ⟨r,hr⟩ := H
      exact ⟨r,fun a ha => linj (ha.symm.trans hr)⟩
    · exact ⟨0,fun a ha => (H ⟨a,ha⟩).elim⟩
  obtain ⟨a,c,ar,cr,ac⟩ : ∃ a c : Fin 3, a≠r ∧ c≠r ∧ a≠c := by fin_cases r <;> decide
  have un (i : Fin 3) (ir : i≠r) (x : E) (hx : v x=l i) : x=f i := by
    have mem : x ∈ insert z F := tot ▸ Finset.mem_univ _
    rcases Finset.mem_insert.mp mem with h|h
    · exact (ir (hr _ (h ▸ hx))).elim
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact congrArg f (linj ((hf j).symm.trans hx))
  exact ⟨a,c,ac,f a,f c,fi.ne ac,hf a,hf c,un a ar,un c cr⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem strict_levels_every_axis {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} (G : AnyStrictBoundaryConfig b t f T)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i)=homothety (b i) (t i) '' convexHull ℝ (range b))
    (hi : Function.Injective t) (small : ∀ i, t i<1) (k : Fin 3) :
    ∃ (z : Fin 3 → Fin n) (W : ∀ r, UpTriangle b (T (z r))),
      (∀ r, 0<(W r).a k ∧ (W r).a k<1) ∧ Function.Injective (fun r => (W r).a k) ∧
      (∀ r j (V : UpTriangle b (T j)), V.a k=(W r).a k → j=z r) := by
  obtain ⟨i,j,hki,hkj,hij⟩ : ∃ i j : Fin 3, k ≠ i ∧ k ≠ j ∧ i ≠ j := by fin_cases k <;> decide
  let p := G.p
  let U := G.U
  have lower (l m n : Fin 3) (lm : l≠m) (ln : l≠n) (mn : m≠n) : (U l).a l=0 ∧ (U l).a n=t m := ⟨(G.dims l m n lm ln mn).1,(G.dims l m n lm ln mn).2.1⟩
  have strict := G.strict
  have exhaust := G.exhaust
  let C (i) := (UpTriangle.corner b i (t i) (corn i).1).castSet (corn i).2.2.symm
  have ca (i a) : (C i).a a=(1-t i)*(if a=i then 1 else 0) := UpTriangle.castSet_a ..
  have cg (i) : (C i).g=t i := UpTriangle.castSet_g ..
  let z : Fin 3 → Fin n := ![f k,p j,p i]
  let W : (r : Fin 3) → UpTriangle b (T (z r)) := Fin.cases (C k)
    (Fin.cases (U j) (Fin.cases (U i) (fun r => Fin.elim0 r)))
  have h0 : (W 0).a k=1-t k := by change (C k).a k=_; simp [ca]
  have h1 : (W 1).a k=t i := (lower j i k hij.symm hkj.symm hki.symm).2
  have h2 : (W 2).a k=t j := (lower i j k hij hki.symm hkj.symm).2

  have vals (r : Fin 3) : r=0 ∨ r=1 ∨ r=2 := by omega
  have pos (r : Fin 3) : 0<(W r).a k ∧ (W r).a k<1 := by
    rcases vals r with rfl|rfl|rfl
    · exact h0 ▸ ⟨by linarith [small k],by linarith [(corn k).1]⟩
    · exact h1 ▸ ⟨(corn i).1,small i⟩
    · exact h2 ▸ ⟨(corn j).1,small j⟩
  have a := strict i k hki.symm
  have c := strict j k hkj.symm
  have ij := hi.ne hij
  have uniq : Function.Injective (fun r => (W r).a k) := by
    intro u r eq
    rcases vals u with rfl|rfl|rfl <;> rcases vals r with rfl|rfl|rfl <;> first | rfl |
      (simp only [h0,h1,h2] at eq; exfalso; apply ij; linarith)
  refine ⟨z,W,pos,uniq,?_⟩
  · intro r v V eq
    rcases exhaust v ⟨V⟩ with ⟨m,rfl⟩ | ⟨m,rfl⟩
    · have hh := V.lower_unique (C m) k
      rw [ca] at hh
      by_cases h : k=m
      · subst m
        have rr : r=0 := uniq (eq.symm.trans (hh.trans (by simpa [h0])))
        exact rr ▸ rfl
      · simp [h] at hh
        linarith [(pos r).1]
    · have hh := V.lower_unique (U m) k
      have cases : m=k ∨ m=i ∨ m=j := by omega
      rcases cases with rfl|rfl|rfl
      · have z0 := (lower m i j hki hkj hij).1
        linarith [(pos r).1]
      · have rr : r=2 := uniq (eq.symm.trans hh)
        exact rr ▸ rfl
      · have rr : r=1 := uniq (eq.symm.trans hh)
        exact rr ▸ rfl

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem face_subset_other {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3) (h : ℝ)
    (h0 : 0 < h) (h1 : h < 1) {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i)) (cov : (⋃ i, T i) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (u v : Fin n)
    (hc : LevelContact (b.coord k) h (T u))
    (side : (∀ x ∈ T u, b.coord k x ≤ h) ∨ (∀ x ∈ T u, h ≤ b.coord k x))
    (finit : ∀ j, j ≠ u → j ≠ v → ((T j \ interior (T j)) ∩ {z | b.coord k z=h}).Finite) :
    T u ∩ {z | b.coord k z=h} ⊆ T v := by
  classical
  let S := convexHull ℝ (range b)
  let H := {z : Plane | b.coord k z=h}
  let B := (S \ interior S) ∩ H ∪ ⋃ j : {j : Fin n // j ≠ u ∧ j ≠ v}, (T j.val \ interior (T j.val)) ∩ H
  have hfin : B.Finite := by
    dsimp only [B]
    apply Finite.union _ (finite_iUnion fun j : {d : Fin n // d ≠ u ∧ d ≠ v} => finit j.val j.property.1 j.property.2)
    apply triangle_level_finite b (b.coord k) h
    intro i j _ hpair
    have hk := hpair.1
    rw [b.coord_apply] at hk
    split_ifs at hk <;> linarith
  have cv : Convex ℝ (T u) := by obtain ⟨_,_,_,_,_,_,_,hh⟩ := shape u; rw [hh]; exact convex_convexHull ..
  have reg : T u ⊆ closure (interior (T u)) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty (shape u))]
    exact subset_closure
  have ni (z : Plane) (hz : z ∈ H) : z ∉ interior (T u) := by
    intro hzu
    change b.coord k z = h at hz
    rcases side with low|up
    · have sub : T u ⊆ (b.coord k) ⁻¹' Iic h := low
      have hi := (isOpenMap_barycentric_coord b k).interior_preimage_subset_preimage_interior (interior_mono sub hzu)
      rw [interior_Iic] at hi
      exact (ne_of_lt hi) hz
    · have sub : T u ⊆ (b.coord k) ⁻¹' Ici h := up
      have hi := (isOpenMap_barycentric_coord b k).interior_preimage_subset_preimage_interior (interior_mono sub hzu)
      rw [interior_Ici] at hi
      exact (ne_of_gt hi) hz
  rintro p ⟨hpu,hpH⟩
  obtain ⟨q,hqu,hqH,hpq⟩ : ∃ q ∈ T u, b.coord k q=h ∧ p ≠ q := by
    obtain ⟨a,ha,c,hc,fa,fc,ac⟩ := hc
    by_cases pa : p=a
    · exact ⟨c,hc,fc,pa ▸ ac⟩
    · exact ⟨a,ha,fa,pa⟩
  let F : ℝ → Plane := lineMap p q
  have fi : Function.Injective F := lineMap_injective ℝ hpq
  have fin : (F ⁻¹' B).Finite := hfin.preimage fi.injOn
  have op := (fin.countable.dense_compl ℝ).open_subset_closure_inter (isOpen_Ioo (a:=(0:ℝ)) (b:=1))
  have cont : Continuous F := by dsimp [F]; fun_prop
  have cl := (equilateral_closed (shape v)).preimage cont
  have hh : Ioo (0:ℝ) 1 ∩ (F ⁻¹' B)ᶜ ⊆ F ⁻¹' T v := by
    rintro y ⟨hy,nb⟩
    have zu : F y ∈ T u := cv.segment_subset hpu hqu (lineMap_mem_segment ℝ _ _ ⟨hy.1.le,hy.2.le⟩)
    have zH : F y ∈ H := by
      change b.coord k (lineMap p q y) = h
      change b.coord k p = h at hpH
      rw [apply_lineMap,lineMap_apply_ring,hpH,hqH]; ring
    have zS : F y ∈ S := (show F y ∈ convexHull ℝ (range b) from cov ▸ mem_iUnion.mpr ⟨u,zu⟩)
    have zint : F y ∈ interior S := by by_contra hn; exact nb (Or.inl ⟨⟨zS,hn⟩,zH⟩)
    obtain ⟨j,ju,zj⟩ := other_tile_at_interior_edge (fun i => equilateral_closed (shape i)) cov u zint (ni _ zH)
    by_cases jv : j = v
    · exact jv ▸ zj
    · have nin : F y ∉ interior (T j) :=
        Set.disjoint_left.mp (((dis u j ju.symm).closure_left isOpen_interior).mono_left reg) zu
      exact (nb (Or.inr (mem_iUnion.mpr ⟨⟨j,ju,jv⟩,⟨zj,nin⟩,zH⟩))).elim
  have all := closure_minimal (op.trans (closure_minimal hh cl)) cl
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at all
  simpa [F] using all (show (0:ℝ) ∈ Icc 0 1 by simp)

/-- At an interior height with exactly one supported nondegenerate tile edge on each side,
the two complete faces coincide. -/
theorem unique_level_faces {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3)
    {h : ℝ} (h0 : 0 < h) (h1 : h < 1) {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i)) (cov : (⋃ i, T i) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (u v : Fin n)
    (uc : LevelContact (b.coord k) h (T u)) (vc : LevelContact (b.coord k) h (T v))
    (us : ∀ x ∈ T u, h ≤ b.coord k x) (vs : ∀ x ∈ T v, b.coord k x ≤ h)
    (uu : ∀ j, LevelContact (b.coord k) h (T j) → (∀ x ∈ T j, h ≤ b.coord k x) → j = u)
    (vu : ∀ j, LevelContact (b.coord k) h (T j) → (∀ x ∈ T j, b.coord k x ≤ h) → j = v) :
    T u ∩ {z | b.coord k z=h} = T v ∩ {z | b.coord k z=h} := by
  have hf (j : Fin n) (ju : j ≠ u) (jv : j ≠ v) : ((T j \ interior (T j)) ∩ {z | b.coord k z=h}).Finite := by
    apply boundary_level_finite_of_no_side (shape j) _ _
    exact fun c d => d.elim (fun a => jv (vu j c a)) (fun a => ju (uu j c a))
  apply Subset.antisymm
  · exact fun x hx => ⟨face_subset_other b k h h0 h1 shape cov dis u v uc (Or.inr us) hf hx,hx.2⟩
  · exact fun x hx => ⟨face_subset_other b k h h0 h1 shape cov dis v u vc (Or.inl vs) (fun j a c => hf j c a) hx,hx.2⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem upper_excludes_lower {b : AffineBasis (Fin 3) ℝ Plane} {k : Fin 3} {l h s : ℝ}
    {T : Set Plane} (ht : IsEquilateralTriangle s T) (up : UpperContact b k T l)
    (low : ∀ p ∈ T, h ≤ b.coord k p) (con : LevelContact (b.coord k) h T) : False := by
  have hne := equilateral_interior_nonempty ht
  obtain ⟨_,A,B,C,_,_,_,hh⟩ := ht
  let w : Fin 3 → Plane := ![A,B,C]
  have hw : T = convexHull ℝ (range w) := by
    simpa only [w, Matrix.range_cons,Matrix.range_empty,Set.singleton_union,insert_empty_eq] using hh
  let f := AffineMap.const ℝ Plane l - b.coord k
  let g := b.coord k - AffineMap.const ℝ Plane h
  have wg (i) : w i ∈ T := hw ▸ subset_convexHull ℝ _ (mem_range_self i)
  have hf (i) : 0 ≤ f (w i) := sub_nonneg.mpr (up.1 _ (wg i))
  have hg (i) : 0 ≤ g (w i) := sub_nonneg.mpr (low _ (wg i))
  obtain ⟨a,ha,d,hd,ad,fa,fd⟩ := up.2
  obtain ⟨p,hp,q,hq,fp,fq,pq⟩ := con
  obtain ⟨r,fr,gr⟩ := TriangleLower.common_vertex_of_two_contacts w f g hf hg
    ⟨a,hw ▸ ha,d,hw ▸ hd,sub_eq_zero.mpr fa.symm,sub_eq_zero.mpr fd.symm,ad⟩
    ⟨p,hw ▸ hp,q,hw ▸ hq,sub_eq_zero.mpr fp,sub_eq_zero.mpr fq,pq⟩
  have heq : l = h := (sub_eq_zero.mp fr).trans (sub_eq_zero.mp gr)
  obtain ⟨z,hz⟩ := hne
  have sub : T ⊆ (b.coord k) ⁻¹' Ici h := low
  have chi := (isOpenMap_barycentric_coord b k).interior_preimage_subset_preimage_interior (interior_mono sub hz)
  rw [interior_Ici] at chi
  have that := up.1 z (interior_subset hz)
  change h < b.coord k z at chi
  linarith

private theorem upright_lower {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (W : UpTriangle b T) (k : Fin 3) :
    (∀ x ∈ T, W.a k ≤ b.coord k x) ∧ LevelContact (b.coord k) (W.a k) T := by
  obtain ⟨i,j,hki,hkj,hij⟩ : ∃ i j : Fin 3, k ≠ i ∧ k ≠ j ∧ i ≠ j := by fin_cases k <;> decide
  have wg (i) : W.v i ∈ T := (Set.ext_iff.mp W.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
  refine ⟨fun x hx => (W.mem_iff x).mp hx k,W.v i,wg i,W.v j,wg j,by simp [W.coords,hki],
    by simp [W.coords,hkj],?_⟩
  intro eq
  have ze := congrArg (b.coord i) eq
  simp [W.coords,hij] at ze
  linarith [W.pos]

theorem match_upright_level {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3) {h : ℝ}
    (h0 : 0 < h) (h1 : h < 1) {T : Fin n → Set Plane} {s : Fin n → ℝ}
    (shape : ∀ i, IsEquilateralTriangle (s i) (T i)) (cov : (⋃ i, T i) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) (u v : Fin n)
    (U : UpTriangle b (T u)) (hu : U.a k = h) (vc : UpperContact b k (T v) h)
    (uniqueUp : ∀ j (W : UpTriangle b (T j)), W.a k = h → j = u)
    (hasUpper : ∀ j, ¬ Nonempty (UpTriangle b (T j)) → ∃ l, UpperContact b k (T j) l)
    (uniqueUpper : ∀ j, ¬ Nonempty (UpTriangle b (T j)) → UpperContact b k (T j) h → j = v) :
    T u ∩ {z | b.coord k z=h} = T v ∩ {z | b.coord k z=h} := by
  obtain ⟨low,lc⟩ := upright_lower U k
  rw [hu] at low lc
  obtain ⟨p,hp,q,hq,pq,cp,cq⟩ := vc.2
  apply unique_level_faces b k h0 h1 shape cov dis u v lc ⟨p,hp,q,hq,cp,cq,pq⟩ low vc.1
  · intro j cc lower
    by_cases hw : Nonempty (UpTriangle b (T j))
    · obtain ⟨W⟩ := hw
      obtain ⟨wl,x,wx,_,_,cx,_,_⟩ := upright_lower W k
      obtain ⟨y,hy,_,_,cy,_,_⟩ := cc
      exact uniqueUp j W (le_antisymm (cy ▸ wl y hy) (cx ▸ lower x wx))
    · obtain ⟨l,upper⟩ := hasUpper j hw
      exact (upper_excludes_lower (shape j) upper lower cc).elim
  · intro j cc high
    obtain ⟨x,hx,y,hy,fx,fy,ne⟩ := cc
    have upper : UpperContact b k (T j) h := ⟨high,x,hx,y,hy,ne,fx,fy⟩
    apply uniqueUpper j _ upper
    rintro ⟨W⟩
    obtain ⟨low,lc⟩ := upright_lower W k
    exact upper_excludes_lower (shape j) upper low lc

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- A positive lower level for an upright tile is the upper level of one of its neighbors. -/
theorem up_opposite_exists {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin n → Set Plane)
    (side : Fin n → ℕ) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    {e : Fin n} (U : UpTriangle b (T e)) {k : Fin 3} (ak : 0 < U.a k) :
    ∃ z : {z : Fin n // ¬Nonempty (UpTriangle b (T z))}, UpperContact b k (T z.val) (U.a k) := by
  obtain ⟨i,j,ki,kj,ij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
  have vg (j) : U.v j ∈ T e :=
    (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self j))
  have sub : T e ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ e
  have al (m) : 0 ≤ U.a m := by
    obtain ⟨v,mv⟩ : ∃ v : Fin 3, m≠v := by fin_cases m <;> decide
    have h := sub (vg v)
    rw [b.convexHull_eq_nonneg_coord] at h
    simpa [U.coords,mv] using h m
  have ne : U.v i ≠ U.v j := by
    intro eq
    have h := congrArg (b.coord i) eq
    simp [U.coords,ij] at h
    linarith [U.pos]
  apply upperContact_of_edge_cover (D:={z : Fin n // ¬Nonempty (UpTriangle b (T z))}) (k:=k)
    (T:=fun z => T z.val) (s:=fun z => (side z.val:ℝ)) U (fun z => shape z.val)
    (fun z => dis _ _ (fun he => z.property (he ▸ Nonempty.intro U))) (vg i) (vg j) ne
    (by simp [U.coords,ki]) (by simp [U.coords,kj])
  apply edge_in_nonup (fun z => equilateral_closed (shape z)) cov dis U ne
  intro s hs
  let x := lineMap (U.v i) (U.v j) s
  have c (m : Fin 3) : b.coord m x =
      (1-s)*(U.a m + if m=i then U.g else 0) + s*(U.a m + if m=j then U.g else 0) := by
    simp [x,apply_lineMap,lineMap_apply_ring,U.coords]
  have sz := hs.1
  have so := hs.2
  have cs (m : Fin 3) : U.a m ≤ b.coord m x := by
    rw [c]
    split_ifs <;> nlinarith [mul_pos sz U.pos, mul_pos (sub_pos.mpr so) U.pos,U.pos]
  refine ⟨(U.mem_iff x).2 cs,?_,?_⟩
  · rw [b.interior_convexHull]
    intro m
    change 0 < b.coord m x
    rw [c]
    have H : m=i ∨ m=j ∨ m=k := by omega
    rcases H with H|H|H <;> subst m <;>
      simp [ki,kj,ij,Ne.symm ij] <;>
      nlinarith only [ak,al i,al j,mul_pos sz U.pos,mul_pos (sub_pos.mpr so) U.pos]
  · intro hin
    have low : T e ⊆ (b.coord k) ⁻¹' Ici (U.a k) := fun p h => (U.mem_iff p).1 h k
    have below := (isOpenMap_barycentric_coord b k).interior_preimage_subset_preimage_interior
      (interior_mono low hin)
    rw [interior_Ici] at below
    change U.a k < b.coord k x at below
    simp [c,ki,kj] at below
    linarith

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem DownTriangle.low_coord {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) (k : Fin 3) : ∀ p ∈ T, D.a k - D.g ≤ b.coord k p := by
  have hh : convexHull ℝ (range D.v) ⊆ (b.coord k) ⁻¹' Ici (D.a k-D.g) := by
    apply convexHull_min _ ((convex_Ici _).affine_preimage _)
    rintro _ ⟨j,rfl⟩
    change D.a k - D.g ≤ b.coord k (D.v j)
    rw [D.coords]
    split_ifs <;> linarith [D.pos]
  exact fun p h => hh ((Set.ext_iff.mp D.hull p).mp h)

theorem DownTriangle.upper_inside {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) (sub : T ⊆ convexHull ℝ (range b)) (k : Fin 3) : 0<D.a k ∧ D.a k<1 := by
  have lo (j : Fin 3) : D.g ≤ D.a j := by
    have h := sub ((Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self j)))
    rw [b.convexHull_eq_nonneg_coord] at h
    have hh := h j
    rw [D.coords,if_pos rfl] at hh
    linarith
  have su := D.sum_upper
  rw [Fin.sum_univ_three] at su
  exact ⟨D.pos.trans_le (lo k),by fin_cases k <;> dsimp <;> linarith [lo 0,lo 1,lo 2,D.pos]⟩

private theorem above_at_strict_top {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    {k : Fin 3} {x : Plane} (D : DownTriangle b S) {s : ℝ} (hT : IsEquilateralTriangle s T)
    (dis : Disjoint (interior S) (interior T)) (hx : x ∈ T)
    (hk : b.coord k x = D.a k) (hs : ∀ i, i ≠ k → b.coord i x < D.a i)
    (p : Plane) (hp : p ∈ T) : D.a k ≤ b.coord k p := by
  have cv : Convex ℝ T := by
    obtain ⟨_,a,c,d,_,_,_,ht⟩ := hT
    rw [ht]; exact convex_convexHull _ _
  have reg : T ⊆ closure (interior T) := by
    rw [cv.closure_interior_eq_closure_of_nonempty_interior (equilateral_interior_nonempty hT)]
    exact subset_closure
  let O := ⋂ i : {i : Fin 3 // i ≠ k}, {z | b.coord i.val z < D.a i.val}
  have op : IsOpen O := isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_barycentric_coord b i.val) continuous_const
  have xin : x ∈ O := mem_iInter.mpr fun i => hs i.val i.property
  have xc := segment_subset_closure_openSegment (left_mem_segment ℝ x p)
  obtain ⟨z,hO,hz⟩ := (mem_closure_iff.mp xc) O op xin
  by_contra! hlt
  apply disjoint_left.mp ((dis.closure_right isOpen_interior).mono_right reg) (D.interior_of_lt ?_)
    (cv.openSegment_subset hx hp hz)
  intro i
  by_cases eq : i=k
  · subst i
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    rw [apply_lineMap,lineMap_apply_ring,hk]
    nlinarith [mul_pos ht.1 (sub_pos.mpr hlt)]
  · exact mem_iInter.mp hO ⟨i,eq⟩

private theorem down_low_singleton {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (D : DownTriangle b T) (k : Fin 3) :
    (T ∩ {x | b.coord k x=D.a k-D.g}).Subsingleton := by
  let A : Plane →ᵃ[ℝ] ℝ := b.coord k - AffineMap.const ℝ Plane (D.a k-D.g)
  have hA (x) : A x=b.coord k x-(D.a k-D.g) := rfl
  have only := TriangleLower.supporting_point A D.v (D.v k) (by
    intro j
    rw [hA,D.coords]
    by_cases eq : k=j
    · subst j; simp
    · simp [eq,D.pos.ne',D.pos.le])
  intro x hx y hy
  have use {p : Plane} (hh : p∈T ∩ {x | b.coord k x=D.a k-D.g}) : p=D.v k := by
    apply only p ((Set.ext_iff.mp D.hull _).mp hh.1)
    rw [hA,hh.2,sub_self]
  exact (use hx).trans (use hy).symm

/-- Each complete upper edge of an inverted triangle is covered by upright triangles whose
lower edge has the same level. -/
theorem down_edge_covered {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane}
    {T : Fin n → Set Plane} {s : Fin n → ℝ} (shape : ∀ i, IsEquilateralTriangle (s i) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (orient : ∀ i, Nonempty (UpTriangle b (T i)) ∨ Nonempty (DownTriangle b (T i)))
    {d : Fin n} (D : DownTriangle b (T d)) {k i j : Fin 3} (ki : k≠i) (kj : k≠j) (ij : i≠j) :
    segment ℝ (D.v i) (D.v j) ⊆ ⋃ z : {z // ∃ U : UpTriangle b (T z), U.a k=D.a k}, T z.val := by
  classical
  let R := ⋃ z : {z // ∃ U : UpTriangle b (T z), U.a k=D.a k}, T z.val
  have closed := isClosed_iUnion_of_finite (fun z : {z // ∃ U : UpTriangle b (T z), U.a k=D.a k} =>
    equilateral_closed (shape z.val))
  let dn := {z : Fin n // Nonempty (DownTriangle b (T z))}
  let inv (z : dn) := Classical.choice z.property
  let B := ⋃ z : dn, T z.val ∩ {x | b.coord k x=(inv z).a k-(inv z).g}
  have fin : B.Finite := finite_iUnion (fun z : dn => ((down_low_singleton (inv z) k)).finite)
  have dv (m) : D.v m ∈ T d := (Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self m))
  have sub : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ d
  have h1 := (D.upper_inside sub k).2
  have ne : D.v i ≠ D.v j := by
    intro eq
    have h := congrArg (b.coord i) eq
    simp [D.coords,ij] at h; linarith [D.pos]
  let F : ℝ → Plane := lineMap (D.v i) (D.v j)
  have fi : Function.Injective F := lineMap_injective ℝ ne
  have cnt := (fin.preimage fi.injOn).countable.dense_compl ℝ
  have op := cnt.open_subset_closure_inter (isOpen_Ioo (a:=(0:ℝ)) (b:=1))
  have cont : Continuous F := by dsimp [F]; fun_prop
  have Dcl : IsClosed (F ⁻¹' R) := closed.preimage cont
  have hh : Ioo (0:ℝ) 1 ∩ (F ⁻¹' B)ᶜ ⊆ F ⁻¹' R := by
    rintro u ⟨hu,nb⟩
    have vmem : F u ∈ convexHull ℝ (range b) := (convex_convexHull ℝ _).segment_subset
      (sub (dv i)) (sub (dv j)) (lineMap_mem_segment ℝ _ _ ⟨hu.1.le,hu.2.le⟩)
    have C (m) : b.coord m (F u) =
        (1-u)*(D.a m+if m=i then -D.g else 0)+u*(D.a m+if m=j then -D.g else 0) := by
      simp [F,apply_lineMap,lineMap_apply_ring,D.coords]
    have hk : b.coord k (F u)=D.a k := by rw [C]; simp [ki,kj]; ring
    have strict (m) (mk : m≠k) : b.coord m (F u)<D.a m := by
      have alt : m=i ∨ m=j := by omega
      rw [C]
      rcases alt with h|h <;> subst m <;> simp [ij,Ne.symm ij] <;>
        nlinarith [mul_pos hu.1 D.pos,mul_pos (sub_pos.mpr hu.2) D.pos]
    have ray : openSegment ℝ (F u) (b k) ⊆ ⋃ i, T i := by
      rw [cov]
      exact (convex_convexHull ℝ _).openSegment_subset vmem (subset_convexHull ℝ _ (mem_range_self k))
    obtain ⟨z,xz,y,rayy,yz⟩ := tile_along_ray (fun z => equilateral_closed (shape z)) ray
    have ygt : D.a k < b.coord k y := by
      rw [openSegment_eq_image_lineMap] at rayy
      obtain ⟨v,hv,rfl⟩ := rayy
      rw [apply_lineMap,lineMap_apply_ring,hk,b.coord_apply_eq]
      nlinarith [mul_pos hv.1 (sub_pos.mpr h1)]
    have zd : d≠z := fun he => ygt.not_ge ((D.mem_iff y).1 (he ▸ yz) k)
    have low := above_at_strict_top D (shape z) (dis _ _ zd) xz hk strict
    rcases orient z with up | den
    · obtain ⟨U⟩ := up
      have vm : U.v i∈T z := (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
      have h := low _ vm
      simp [U.coords,ki] at h
      have eq := le_antisymm (hk ▸ (U.mem_iff _).1 xz k) h
      exact mem_iUnion.mpr ⟨⟨z,U,eq⟩,xz⟩
    · let z' : dn := ⟨z,den⟩
      let V := inv z'
      have vm : V.v k∈T z := (Set.ext_iff.mp V.hull _).mpr (subset_convexHull ℝ _ (mem_range_self k))
      have h := low _ vm
      simp [V.coords] at h
      have eq : b.coord k (F u) = V.a k-V.g := by linarith [V.low_coord k _ xz]
      exact False.elim (nb (mem_iUnion.mpr ⟨z',xz,eq⟩))
  have all := closure_minimal (op.trans (closure_minimal hh Dcl)) Dcl
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at all
  rw [segment_eq_image_lineMap]
  rintro _ ⟨u,hu,rfl⟩
  exact all hu

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem DownTriangle.capContact {b : AffineBasis (Fin 3) ℝ Plane} {S : Set Plane}
    (D : DownTriangle b S) (k : Fin 3) : UpperContact b k S (D.a k) := by
  obtain ⟨i,j,ki,kj,ij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
  have v (m) : D.v m ∈ S := (Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self m))
  refine ⟨fun x hx => (D.mem_iff _).mp hx k,_,v i,_,v j,?_,by simp [D.coords,ki],by simp [D.coords,kj]⟩
  intro e
  have h := congrArg (b.coord i) e
  simp [D.coords,ij] at h
  linarith [D.pos]

theorem at_most_one {n : ℕ} (F A : Finset (Fin n)) (hf : F.card=5) (ha : A.card≤6) (sub : F⊆A)
    {x y : Fin n} (hx : x∈A) (hy : y∈A) (xf : x∉F) (yf : y∉F) : x=y := by
  by_contra ne
  have h := Finset.card_le_card (show insert x (insert y F) ⊆ A from
    Finset.insert_subset hx (Finset.insert_subset hy sub))
  rw [Finset.card_insert_of_notMem (by simp [ne,xf]),Finset.card_insert_of_notMem yf,hf] at h
  omega

theorem sealed_six_up_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i ≠ j → ∀ v : Plane, T j ≠ (fun x => x+v) '' T i)
    (corn : ∀ i, 0<t i ∧ t i<1 ∧ T (f i)=homothety (b i) (t i) '' convexHull ℝ (range b))
    (num : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card≤6)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (sealed : t i+t j=1) (larger : t j<t i)
    (W : ∀ e : {z : Fin n // ¬Nonempty (UpTriangle b (T z))}, DownTriangle b (T e.val))
    (G : SealedDownProfile (S:=fun e : {z : Fin n // ¬Nonempty (UpTriangle b (T z))} => T e.val) W t i j k)
    {p q : Fin n} (pn : p ∉ range f) (qn : q ∉ range f) (pq : p≠q)
    (P : UpTriangle b (T p)) (Q : UpTriangle b (T q))
    (pj : P.a j=0) (pw : P.g=1-t i-t k) (qj : Q.a j=t k) : False := by
  classical
  let D := W G.atA
  let w := D.g
  have hi : D.a i=t j := G.aCaps.1
  have hj : D.a j=w := G.aCaps.2.1
  have hp : 0<w := D.pos
  have lt : w<t j := G.aWidth
  have wk : w≠t k := by
    intro h
    obtain ⟨v,ev⟩ := D.translate_of_equal_width (W G.atC) (h.trans G.cCaps.2.2.2.symm)
    exact per G.atA.val G.atC.val (fun e => G.ac (Subtype.ext e)) v ev
  let F := insert p (insert q (Finset.univ.image f))
  let A := Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))
  let C (i) := (UpTriangle.corner b i (t i) (corn i).1).castSet (corn i).2.2.symm
  have cardF : F.card=5 := by
    dsimp [F]
    rw [Finset.card_insert_of_notMem (by simpa [pq] using pn),
      Finset.card_insert_of_notMem (by simpa using qn), Finset.card_image_of_injective _ f.injective]
    decide
  have Fclass {u} (uF : u∈F) : u=p ∨ u=q ∨ u∈range f := by simpa [F] using uF
  have Fsub : F⊆A := by
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Fclass hz with rfl|rfl|⟨a,rfl⟩
    · exact ⟨P⟩
    · exact ⟨Q⟩
    · exact ⟨C a⟩
  have out (u) (V : UpTriangle b (T u)) (vv : V.a j=w) : u∉F := by
    intro uf
    rcases Fclass uf with rfl | rfl | ⟨a,rfl⟩
    · linarith [V.lower_unique P j]
    · exact wk (vv.symm.trans ((V.lower_unique Q j).trans qj))
    · have ca : (C a).a j=(1-t a)*(if j=a then 1 else 0) := UpTriangle.castSet_a ..
      have m := V.lower_unique (C a) j
      by_cases ja : j=a
      · subst a; rw [ca,if_pos rfl,mul_one] at m; linarith
      · rw [ca,if_neg ja,mul_zero] at m; linarith
  have orient (z) := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2 z
  have cover := down_edge_covered shape cov dis orient D (k:=j) (Ne.symm ij) jk ik
  obtain ⟨z,hz⟩ := mem_iUnion.mp (cover (left_mem_segment ..))
  obtain ⟨U,uh⟩ := z.property
  have uh' : U.a j=w := uh.trans hj
  have uniqueU (l) (V : UpTriangle b (T l)) (vh : V.a j=w) : l=z.val :=
    at_most_one F A cardF num Fsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨V⟩⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨U⟩⟩) (out _ V vh) (out _ U uh')
  have upperAll (l : Fin n) (h : ¬ Nonempty (UpTriangle b (T l))) :
      ∃ a, UpperContact b j (T l) a := ⟨_,(W ⟨l,h⟩).capContact j⟩
  have upperOne (l : Fin n) (h : ¬ Nonempty (UpTriangle b (T l)))
      (con : UpperContact b j (T l) w) : l=G.atA.val := by
    let e := (⟨l,h⟩ : {z : Fin n // ¬Nonempty (UpTriangle b (T z))})
    have ce : (W e).a j=w := upperContact_unique ((W e).capContact j) con
    rcases G.exhaust e with h|h|h
    · exact congrArg Subtype.val h
    · rw [h,G.bCaps.2.1] at ce; linarith
    · rw [h,G.cCaps.2.1] at ce; exact (wk ce.symm).elim
  have uc : UpperContact b j (T G.atA.val) w := hj ▸ D.capContact j
  have face := match_upright_level b j hp (lt.trans (corn j).2.1) shape cov dis
    z.val G.atA.val U uh' uc uniqueU upperAll upperOne
  rw [← uh'] at face
  obtain ⟨low,high⟩ := base_widths U D ij (uh'.trans hj.symm) face
  have upos : 0<U.a i := by linarith
  obtain ⟨e,ce⟩ := up_opposite_exists b T side shape cov dis U upos
  have eh : (W e).a i=U.a i := upperContact_unique ((W e).capContact i) ce
  have emit : U.a i=t k := by
    rcases G.exhaust e with rfl|rfl|rfl
    · rw [G.aCaps.1] at eh; linarith [D.pos]
    · rw [G.bCaps.1] at eh; linarith [D.pos]
    · exact eh.symm.trans G.cCaps.1
  have gw : U.g=P.g := by linarith
  obtain ⟨v,ve⟩ := U.translate_of_equal_width P gw
  have xp : z.val≠p := fun e => out _ U uh' (by simp [F,e])
  exact per z.val p xp v ve

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

/-- Two axes with three singly supplied levels, and one axis with at most one
exceptional level, require more than four inverted triangles. -/
theorem four_inverted_six_levels {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (T : Fin n → Set Plane) (side : Fin n → ℕ) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4)
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (levels : ∀ l : Fin 3, ∃ (z : Fin 3→Fin n) (W : ∀ r, UpTriangle b (T (z r))),
      (∀ r, 0<(W r).a l ∧ (W r).a l<1) ∧ Function.Injective (fun r => (W r).a l) ∧
      ∃ bad : Fin 3, ∀ r, l≠k ∨ r≠bad →
        ∀ j (V : UpTriangle b (T j)), V.a l=(W r).a l → j=z r) : False := by
  classical
  let E := {d : Fin n // ¬Nonempty (UpTriangle b (T d))}
  let M (k : Fin 3) (d : E) := ∃ j, ∃ U : UpTriangle b (T j), U.a k=(D d).a k ∧
    T j ∩ {x | b.coord k x=U.a k} = T d.val ∩ {x | b.coord k x=U.a k}
  have sameWidth (k) (d : E) {j} (U : UpTriangle b (T j)) (h : U.a k=(D d).a k)
      (face : T j ∩ {x | b.coord k x=U.a k} = T d.val ∩ {x | b.coord k x=U.a k}) : U.g=(D d).g := by
    obtain ⟨l,lk⟩ := exists_ne k
    obtain ⟨a,c⟩ := base_widths U (D d) lk h face
    linarith
  have axis (k l : Fin 3) (d : E) (a : M k d) (c : M l d) : k=l := by
    by_contra ne
    obtain ⟨j,U,uk,uc⟩ := a
    obtain ⟨m,V,vl,vc⟩ := c
    have e := (sameWidth k d U uk uc).trans (sameWidth l d V vl vc).symm
    have jm : j=m := by
      by_contra je
      obtain ⟨v,eq⟩ := U.translate_of_equal_width V e
      exact per j m je v eq
    subst m
    have low := (base_widths U (D d) (Ne.symm ne) uk uc).1
    have eq := U.lower_unique V l
    linarith [(D d).pos]
  have row (l : Fin 3) : (∃ d : E, M l d) ∧ (l≠k → ∃ d e : E, d≠e ∧ M l d ∧ M l e) := by
    obtain ⟨z,W,pos,inj,bad,uniq⟩ := levels l
    have hit (r : Fin 3) : ∃ d : E, (D d).a l=(W r).a l := by
      obtain ⟨d,h⟩ := up_opposite_exists b T side shape cov dis (W r) (pos r).1
      exact ⟨d,upperContact_unique ((D d).capContact l) h⟩
    obtain ⟨a,c,ac,d,e,de,hd,he,ud,ue⟩ :=
      two_single_levels card (fun (d : E) => (D d).a l) (fun r => (W r).a l) inj hit
    have one (r) (d : E) (h : (D d).a l=(W r).a l) (good : l≠k ∨ r≠bad) (un : ∀ e : E,(D e).a l=(W r).a l → e=d) : M l d := by
      refine ⟨z r,W r,h.symm,?_⟩
      apply match_upright_level b l (pos r).1 (pos r).2 shape cov dis _ _ (W r) rfl
        (h ▸ (D d).capContact l) (uniq r good)
      · intro j nu
        exact ⟨_,(D ⟨j,nu⟩).capContact l⟩
      · intro j nu ce
        let e : E := ⟨j,nu⟩
        exact congrArg Subtype.val (un e (upperContact_unique ((D e).capContact l) ce))
    constructor
    · by_cases h : a=bad
      · exact ⟨e,one c e he (Or.inr (fun H => ac (h.trans H.symm))) ue⟩
      · exact ⟨d,one a d hd (Or.inr h) ud⟩
    · intro h
      exact ⟨d,e,de,one a d hd (Or.inl h) ud,one c e he (Or.inl h) ue⟩
  obtain ⟨d,e,de,md,me⟩ := (row i).2 ik
  obtain ⟨p,q,pq,mp,mq⟩ := (row j).2 jk
  obtain ⟨u,mu⟩ := (row k).1
  have diff {l m : Fin 3} {v w : E} (ne : l≠m) (a : M l v) (c : M m w) : v≠w := by
    rintro rfl
    exact ne (axis l m v a c)
  have dp := diff ij md mp
  have dq := diff ij md mq
  have ep := diff ij me mp
  have eq := diff ij me mq
  have du := diff ik md mu
  have eu := diff ik me mu
  have pu := diff jk mp mu
  have qu := diff jk mq mu
  have c5 : ({d,e,p,q,u} : Finset E).card=5 := by
    simp [de,dp,dq,du,ep,eq,eu,pq,pu,qu]
  have H := Finset.card_le_univ ({d,e,p,q,u} : Finset E)
  have ce : Fintype.card E=4 := card
  omega

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

def SingleLevelRow {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin n → Set Plane) (l : Fin 3) (m : ℕ) : Prop :=
  ∃ (z : Fin m → Fin n) (W : ∀ r, UpTriangle b (T (z r))),
    (∀ r, 0<(W r).a l ∧ (W r).a l<1) ∧ Function.Injective (fun r => (W r).a l) ∧
    ∀ r j (V : UpTriangle b (T j)), V.a l=(W r).a l → j=z r

/-- Each level with one tile of either orientation on its two sides gives a full matched edge.
Counting all such edges over different directions gives distinct inverted tiles. -/
theorem single_levels_dominate {n m : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (T : Fin n → Set Plane) (side : Fin n → ℕ) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=m)
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    {k l : Fin 3} (kl : k≠l) (main : SingleLevelRow b T k m)
    (other : ∃ u d, ∃ V : UpTriangle b (T u), 0<V.a l ∧ V.a l<1 ∧ (D d).a l=V.a l ∧
      (∀ v (W : UpTriangle b (T v)), W.a l=V.a l → v=u) ∧ ∀ e, (D e).a l=V.a l → e=d) : False := by
  classical
  let E := {d : Fin n // ¬Nonempty (UpTriangle b (T d))}
  let M (k : Fin 3) (d : E) := ∃ j, ∃ U : UpTriangle b (T j), U.a k=(D d).a k ∧
    T j ∩ {x | b.coord k x=U.a k} = T d.val ∩ {x | b.coord k x=U.a k}
  have sameWidth (k) (d : E) {j} (U : UpTriangle b (T j)) (h : U.a k=(D d).a k)
      (face : T j ∩ {x | b.coord k x=U.a k} = T d.val ∩ {x | b.coord k x=U.a k}) : U.g=(D d).g := by
    obtain ⟨l,lk⟩ := exists_ne k
    obtain ⟨a,c⟩ := base_widths U (D d) lk h face
    linarith
  have axis (k l : Fin 3) (d : E) (a : M k d) (c : M l d) : k=l := by
    by_contra ne
    obtain ⟨j,U,uk,uc⟩ := a
    obtain ⟨m,V,vl,vc⟩ := c
    have e := (sameWidth k d U uk uc).trans (sameWidth l d V vl vc).symm
    have jm : j=m := by
      by_contra je
      obtain ⟨v,eq⟩ := U.translate_of_equal_width V e
      exact per j m je v eq
    subst m
    have low := (base_widths U (D d) (Ne.symm ne) uk uc).1
    have eq := U.lower_unique V l
    linarith [(D d).pos]
  have matchOne (l : Fin 3) (u : Fin n) (d : E) (V : UpTriangle b (T u)) (hp : 0<V.a l)
      (hs : V.a l<1) (dh : (D d).a l=V.a l)
      (un : ∀ v (W : UpTriangle b (T v)), W.a l=V.a l → v=u)
      (dn : ∀ e, (D e).a l=V.a l → e=d) : M l d := by
    refine ⟨u,V,dh.symm,?_⟩
    apply match_upright_level b l hp hs shape cov dis _ _ V rfl (dh ▸ (D d).capContact l) un
    · intro j nu; exact ⟨_,(D ⟨j,nu⟩).capContact l⟩
    · intro j nu hc
      exact congrArg Subtype.val (dn ⟨j,nu⟩ (upperContact_unique ((D ⟨j,nu⟩).capContact l) hc))
  obtain ⟨z,W,pos,inj,uniq⟩ := main
  have hit (r : Fin m) : ∃ d : E, (D d).a k=(W r).a k := by
    obtain ⟨d,h⟩ := up_opposite_exists b T side shape cov dis (W r) (pos r).1
    exact ⟨d,upperContact_unique ((D d).capContact k) h⟩
  choose g gh using hit
  have gi : Function.Injective g := fun p q h => inj ((gh p).symm.trans ((congrArg (fun d:E => (D d).a k) h).trans (gh q)))
  have gs : Function.Surjective g := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨gi,by rw [Fintype.card_fin]; exact card.symm⟩).2
  obtain ⟨u,d,V,hp,hs,dh,un,dn⟩ := other
  obtain ⟨r,hr⟩ := gs d
  have alone (e : E) (he : (D e).a k=(W r).a k) : e=d := by
    obtain ⟨q,rfl⟩ := gs e
    exact (congrArg g (inj ((gh q).symm.trans he))).trans hr
  exact kl (axis k l d (matchOne k _ d (W r) (pos r).1 (pos r).2 (hr ▸ gh r) (uniq r) alone)
    (matchOne l _ d V hp hs dh un dn))

theorem four_with_weak_three {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (T : Fin n → Set Plane) (side : Fin n → ℕ) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4)
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    {k l : Fin 3} (kl : k≠l) (main : SingleLevelRow b T k 4) (other : ThreeLevelRow b T l l) : False := by
  apply single_levels_dominate b T side shape cov dis per card D kl main
  obtain ⟨z,W,pos,inj,bad,uniq⟩ := other
  have hit (r : Fin 3) : ∃ d, (D d).a l=(W r).a l := by
    obtain ⟨d,h⟩ := up_opposite_exists b T side shape cov dis (W r) (pos r).1
    exact ⟨d,upperContact_unique ((D d).capContact l) h⟩
  obtain ⟨a,c,ac,d,e,de,hd,he,ud,ue⟩ := two_single_levels card (fun d => (D d).a l) (fun r => (W r).a l) inj hit
  by_cases ab : a=bad
  · exact ⟨_,e,W c,(pos c).1,(pos c).2,he,uniq c (Or.inr (fun cb => ac (ab.trans cb.symm))),ue⟩
  · exact ⟨_,d,W a,(pos a).1,(pos a).2,hd,uniq a (Or.inr ab),ud⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

structure FourCandidates {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin n→Set Plane) (l : Fin 3) where
  x : Fin n
  y : Fin n
  z : Fin n
  e : Fin n
  X : UpTriangle b (T x)
  Y : UpTriangle b (T y)
  Z : UpTriangle b (T z)
  E : UpTriangle b (T e)
  px : 0<X.a l ∧ X.a l<1
  py : 0<Y.a l ∧ Y.a l<1
  pz : 0<Z.a l ∧ Z.a l<1
  xy : X.a l≠Y.a l
  xz : X.a l≠Z.a l
  yz : Y.a l≠Z.a l
  ex : ∀ v (V : UpTriangle b (T v)), 0<V.a l → v=x ∨ v=y ∨ v=z ∨ v=e

namespace FourCandidates
variable {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n→Set Plane} {l : Fin 3}

theorem weak (F : FourCandidates b T l) : ThreeLevelRow b T l l := by
  apply weak_three_of_classification F.X F.Y F.Z F.px F.py F.pz F.xy F.xz F.yz (F.E.a l)
  intro v V pos
  rcases F.ex v V pos with h|h|h|rfl
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,V.lower_unique F.E l⟩))

theorem strong (F : FourCandidates b T l) (pos : 0<F.E.a l ∧ F.E.a l<1)
    (ex : F.E.a l≠F.X.a l) (ey : F.E.a l≠F.Y.a l) (ez : F.E.a l≠F.Z.a l) :
    SingleLevelRow b T l 4 := by
  let z : Fin 4 → Fin n := ![F.x,F.y,F.z,F.e]
  let W : ∀ m, UpTriangle b (T (z m)) :=
    Fin.cases F.X (Fin.cases F.Y (Fin.cases F.Z (Fin.cases F.E (fun r => Fin.elim0 r))))
  have h0 : (W 0).a l=F.X.a l := rfl
  have h1 : (W 1).a l=F.Y.a l := rfl
  have h2 : (W 2).a l=F.Z.a l := rfl
  have h3 : (W 3).a l=F.E.a l := rfl
  have p (m : Fin 4) : 0<(W m).a l ∧ (W m).a l<1 := by
    fin_cases m <;> first | exact F.px | exact F.py | exact F.pz | exact pos
  have inj : Function.Injective (fun r => (W r).a l) := by
    intro u v eq
    have xy := F.xy; have xz := F.xz; have yz := F.yz
    fin_cases u <;> fin_cases v <;> first | rfl |
      (simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,h0,h1,h2,h3] at eq; solve_by_elim [Ne.symm])
  refine ⟨z,W,p,inj,?_⟩
  intro r v V h
  rcases F.ex v V (h ▸ (p r).1) with rfl|rfl|rfl|rfl
  · have rr : r=0 := inj (h.symm.trans (V.lower_unique F.X l))
    exact rr ▸ rfl
  · have rr : r=1 := inj (h.symm.trans (V.lower_unique F.Y l))
    exact rr ▸ rfl
  · have rr : r=2 := inj (h.symm.trans (V.lower_unique F.Z l))
    exact rr ▸ rfl
  · have rr : r=3 := inj (h.symm.trans (V.lower_unique F.E l))
    exact rr ▸ rfl

end FourCandidates
end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem lower_max_sum {b : AffineBasis (Fin 3) ℝ Plane} {S T : Set Plane}
    (U : UpTriangle b S) (V : UpTriangle b T) (hd : Disjoint (interior S) (interior T)) :
    1 ≤ ∑ i, max (U.a i) (V.a i) := by
  by_contra! lt
  let m i := max (U.a i) (V.a i)
  let w i := m i + (1-∑ j,m j)/3
  have hw : ∑ i,w i=1 := by simp [w,Finset.sum_add_distrib]; ring
  let p := Finset.univ.affineCombination ℝ b w
  have h (i) : m i < b.coord i p := by
    rw [show b.coord i p=w i from b.coord_apply_combination_of_mem (Finset.mem_univ _) hw]
    change m i < m i + (1 - ∑ j,max (U.a j) (V.a j))/3
    linarith
  exact disjoint_left.mp hd (U.interior_of_lt (fun i => lt_of_le_of_lt (le_max_left _ _) (h i)))
    (V.interior_of_lt (fun i => lt_of_le_of_lt (le_max_right _ _) (h i)))

theorem sum_at_three (w : Fin 3 → ℝ) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ∑ a,w a = w i+w j+w k := by
  have set : (Finset.univ : Finset (Fin 3))={i,j,k} := by
    ext n; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]; omega
  rw [set]; simp [ij,ik,jk]; ring

private theorem extra_vector {a b c w x y z : ℝ} (ba : b<a) (_cb : c<b) (cp : 0<c)
    (xb : x<b) (ya : y<a) (zc : z<1-c) (xz : b≤x+z) (s : x+y+z<1)
    (xyz : x=0 ∨ x=b ∨ x=c) (yy : y=0 ∨ y=w ∨ y=a ∨ y=c)
    (zz : z=0 ∨ z=a ∨ z=b ∨ z=1-c) (yx : 0≤y)
    (pp : 1 ≤ max x c+max y 0+max z a) (qq : 1 ≤ max x 0+max y c+max z b)
    (ac : a+c<1) :
    x=c ∧ y=w ∧ z=b := by
  have X : x=c := by
    rcases xyz with hx|hx|hx
    · rw [hx,max_self] at qq
      have bz : b≤z := by linarith
      rw [max_eq_left bz] at qq
      rcases le_total y c with yc | cy
      · rw [max_eq_right yc] at qq; linarith
      · rw [max_eq_left cy] at qq; linarith
    · linarith
    · exact hx
  have Z : z=b := by
    rcases zz with h|h|h|h
    · linarith
    · rw [X,h,max_self,max_self,max_eq_left yx] at pp; linarith
    · exact h
    · linarith
  have Y : y=w := by
    rcases yy with h|h|h|h
    · rw [X,h,Z,max_self,max_self,max_eq_right ba.le] at pp; linarith
    · exact h
    · linarith
    · rw [X,h,Z,max_self,max_self,max_eq_left cp.le] at qq; linarith
  exact ⟨X,Y,Z⟩

/-- When a pair of corners fills its common outer side, three inverted tiles cannot suffice,
regardless of how many upright tiles the dissection has. -/
theorem sealed_three_inverted_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l) = convexHull ℝ (range b))
    (dis : ∀ e d, e ≠ d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (pair : ∀ i j, i≠j → t i+t j≤1)
    (card : Fintype.card {z : Fin n // ¬Nonempty (UpTriangle b (T z))}=3)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (sat : t i+t j=1)
    (larger : t j<t i) (gik : t i+t k<1) (gjk : t j+t k<1) : False := by
  classical
  obtain ⟨W,⟨G⟩⟩ := tiling_sealed_three_down b t f T side shape cov dis per corn card i j k ij ik jk sat larger gik gjk
  obtain ⟨p,q,P,Q,pn,qn,pq,pc,qc⟩ := sealed_three_gap_owners b t f T side shape cov dis corn
    i j k ij ik jk sat larger gik gjk W G
  let F := insert p (insert q (Finset.univ.image f))
  let A := Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))
  have fcard : F.card=5 := by
    dsimp [F]
    rw [Finset.card_insert_of_notMem (by simpa [pq] using pn),
      Finset.card_insert_of_notMem (by simpa using qn), Finset.card_image_of_injective _ f.injective]
    decide
  have res := clipped_eq_residual b t f T side shape cov dis (fun h => ⟨(corn h).1,(corn h).2.1.le,(corn h).2.2⟩)
    (fun h => (corn h).2.1) pair
  have levels {u : Fin n} (U : UpTriangle b (T u)) (a : Fin 3) (h : U.a a > 0) :
      ∃ d : {d : Fin n // ¬ Nonempty (UpTriangle b (T d))}, U.a a=(W d).a a := by
    obtain ⟨d,h⟩ := up_opposite_exists b T side shape cov dis U h
    exact ⟨d,upperContact_unique h ((W d).capContact a)⟩
  have frame {u : Fin n} (U : UpTriangle b (T u)) (uf : u ∉ F) :
      U.a i=t k ∧ U.a j=(W G.atA).g ∧ U.a k=t j := by
    have out : u∉range f := fun h => uf (by obtain ⟨r,hr⟩ := h; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,hr⟩)))
    have np : u≠p := fun e => uf (by simp [F,e])
    have nq : u≠q := fun e => uf (by simp [F,e])
    have v (m : Fin 3) : U.v m∈clipped b t := by
      rw [res]
      exact mem_iUnion.mpr ⟨⟨u,out⟩,(Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self m))⟩
    have nonneg (a : Fin 3) : 0≤U.a a := by
      obtain ⟨m,ma⟩ := exists_ne a
      simpa [U.coords,Ne.symm ma] using ((v m) a).1
    have bound (a : Fin 3) : U.a a+U.g≤1-t a := by simpa [U.coords] using ((v a) a).2
    have strict (a : Fin 3) : U.a a<1-t a := by linarith [bound a,U.pos]
    have su := U.sum_lower
    rw [sum_at_three _ ij ik jk] at su
    have lX : U.a i=0 ∨ U.a i=t j ∨ U.a i=t k := by
      rcases (nonneg i).eq_or_lt with h|h
      · exact Or.inl h.symm
      obtain ⟨d,e⟩ := levels U i h
      rcases G.exhaust d with rfl|rfl|rfl
      · exact Or.inr (Or.inl (e.trans G.aCaps.1))
      · exact Or.inr (Or.inl (e.trans G.bCaps.1))
      · exact Or.inr (Or.inr (e.trans G.cCaps.1))
    have lY : U.a j=0 ∨ U.a j=(W G.atA).g ∨ U.a j=t i ∨ U.a j=t k := by
      rcases (nonneg j).eq_or_lt with h|h
      · exact Or.inl h.symm
      obtain ⟨d,e⟩ := levels U j h
      rcases G.exhaust d with rfl|rfl|rfl
      · exact Or.inr (Or.inl (e.trans G.aCaps.2.1))
      · exact Or.inr (Or.inr (Or.inl (e.trans G.bCaps.2.1)))
      · exact Or.inr (Or.inr (Or.inr (e.trans G.cCaps.2.1)))
    have lZ : U.a k=0 ∨ U.a k=t i ∨ U.a k=t j ∨ U.a k=1-t k := by
      rcases (nonneg k).eq_or_lt with h|h
      · exact Or.inl h.symm
      obtain ⟨d,e⟩ := levels U k h
      rcases G.exhaust d with rfl|rfl|rfl
      · exact Or.inr (Or.inl (e.trans G.aCaps.2.2))
      · exact Or.inr (Or.inr (Or.inl (e.trans G.bCaps.2.2.1)))
      · exact Or.inr (Or.inr (Or.inr (e.trans G.cCaps.2.2.1)))
    have pp := lower_max_sum U P (dis _ _ np)
    have qq := lower_max_sum U Q (dis _ _ nq)
    rw [sum_at_three _ ij ik jk,pc.1,pc.2.1,pc.2.2.1] at pp
    rw [sum_at_three _ ij ik jk,qc.1,qc.2.1,qc.2.2.1] at qq
    exact extra_vector larger (by linarith) (corn k).1 (by linarith [strict i]) (by linarith [strict j])
      (strict k) (by linarith [bound j]) (by linarith [U.pos]) lX lY lZ (nonneg j) pp qq gik
  have one : (↑(A \ F) : Set (Fin n)).Subsingleton := by
    intro x hx y hy
    obtain ⟨xa,nx⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨ya,ny⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨X⟩ := (Finset.mem_filter.mp xa).2
    obtain ⟨Y⟩ := (Finset.mem_filter.mp ya).2
    have xs := frame X nx
    have ys := frame Y ny
    have lower (m) : X.a m=Y.a m := by
      have e : m=i ∨ m=j ∨ m=k := by omega
      rcases e with e|e|e <;> subst m <;> grind
    have gX := X.sum_lower
    have gY := Y.sum_lower
    simp_rw [lower] at gX
    have eq : X.g=Y.g := by linarith
    by_contra ne
    obtain ⟨v,h⟩ := X.translate_of_equal_width Y eq
    exact per x y ne v h
  have num : A.card≤6 := by
    have h := Finset.card_le_one.mpr (fun x hx y hy => one hx hy)
    have l := Finset.card_sdiff_add_card_inter A F
    have bound := Finset.card_le_card (show A ∩ F ⊆ F from Finset.inter_subset_right)
    omega
  exact sealed_six_up_impossible b t f T side shape cov dis per corn num ij ik jk sat larger W G
    pn qn pq P Q pc.1 pc.2.2.2 qc.2.2.1

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

structure SealedSixOwners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (f : Fin 3 ↪ Fin n)
    (T : Fin n → Set Plane) (i j : Fin 3) where
  p : Fin n
  q : Fin n
  r : Fin n
  P : UpTriangle b (T p)
  Q : UpTriangle b (T q)
  R : UpTriangle b (T r)
  pout : p ∉ range f
  qout : q ∉ range f
  rout : r ∉ range f
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r
  pface : P.a j=0
  qface : Q.a i=0
  exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z∈range f ∨ z=p ∨ z=q ∨ z=r

set_option maxHeartbeats 1200000 in
theorem sealed_six_owners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (gik : t i+t k<1) (gjk : t j+t k<1)
    (num : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=6) :
    Nonempty (SealedSixOwners b f T i j) := by
  classical
  obtain ⟨_,small,pair⟩ := corner_scales b T f t dis per corn
  have h0 (i) := (corn i).1
  have sub (z) : T z ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ z
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  obtain ⟨p,hp⟩ := gap_owner b t f T h0 small pair res ij.symm jk ik gik
  obtain ⟨q,hq⟩ := gap_owner b t f T h0 small pair res ij ik jk gjk
  obtain ⟨P⟩ := upright_of_contact b hL sides (shape _) (sub _) hp
  obtain ⟨Q⟩ := upright_of_contact b hL sides (shape _) (sub _) hq
  have zero {z : Fin n} {l : Fin 3} (V : UpTriangle b (T z)) (contact : FaceContact b (T z) l) : V.a l=0 := by
    obtain ⟨x,hx,_,_,hz,_,_⟩ := contact
    have ge := (V.mem_iff x).mp hx l
    obtain ⟨m,hm⟩ := exists_ne l
    have mem := sub z ((Set.ext_iff.mp V.hull _).mpr (subset_convexHull ℝ _ (mem_range_self m)))
    rw [b.convexHull_eq_nonneg_coord] at mem
    have le : 0≤V.a l := by simpa [V.coords,Ne.symm hm] using mem l
    linarith
  have pq : p.val ≠ q.val := by
    intro eq
    have se := contact_excludes_other_face b hL sides (shape p.val) (sub _)
      (fun l h => p.property ⟨l,(unique l _ h).symm⟩) ij.symm hp
    obtain ⟨x,hx,_,_,xz,_,_⟩ := hq
    exact se ⟨x,eq ▸ hx,xz⟩
  let F := insert p.val (insert q.val (Finset.univ.image f))
  let A := Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))
  have fcard : F.card=5 := by
    dsimp [F]
    rw [Finset.card_insert_of_notMem (by simpa [pq] using p.property),
      Finset.card_insert_of_notMem (by simpa using q.property), Finset.card_image_of_injective _ f.injective]
    decide
  have inc : F ⊆ A := by
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hz with e|hz
    · exact e ▸ ⟨P⟩
    rcases Finset.mem_insert.mp hz with e|hz
    · exact e ▸ ⟨Q⟩
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hz
    rw [(corn l).2.2]
    exact ⟨UpTriangle.corner b l _ (h0 l)⟩
  have one : (A \ F).card=1 := by rw [Finset.card_sdiff_of_subset inc,fcard,show A.card=6 from num]
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp one
  have rmem : r ∈ A \ F := by rw [hr]; simp
  obtain ⟨ra,rf⟩ := Finset.mem_sdiff.mp rmem
  obtain ⟨R⟩ := (Finset.mem_filter.mp ra).2
  have rst : r≠p.val ∧ r≠q.val ∧ r∉range f := by simpa [F,not_or] using rf
  refine ⟨⟨p.val,q.val,r,P,Q,R,p.property,q.property,rst.2.2,pq,rst.1.symm,rst.2.1.symm,
    zero P hp,zero Q hq,?_⟩⟩
  intro z hu
  by_cases mem : z∈F
  · have := (show z=p.val ∨ z=q.val ∨ z∈range f by simpa [F] using mem)
    tauto
  · have zm : z∈A \ F := Finset.mem_sdiff.mpr (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ z) hu)) mem)
    rw [hr] at zm
    exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp zm)))

theorem clipped_up_bounds {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane}
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    {v : Fin n} (out : v ∉ range f) (U : UpTriangle b (T v)) (l : Fin 3) :
    0≤U.a l ∧ U.a l+U.g≤1-t l := by
  have vertex (m : Fin 3) : U.v m∈clipped b t := by
    rw [res]
    exact mem_iUnion.mpr ⟨⟨v,out⟩,(Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self m))⟩
  obtain ⟨m,hm⟩ := exists_ne l
  exact ⟨by simpa [U.coords,Ne.symm hm] using ((vertex m) l).1,
    by simpa [U.coords] using ((vertex l) l).2⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem strict_seven_interior_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3→ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    (inj : Function.Injective t) (G : StrictSevenOwners b t f T) (inward : ∀ l, 0<G.E.a l)
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4) : False := by
  classical
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have ca (l m) : (C l).a m=(1-t l)*(if m=l then 1 else 0) := UpTriangle.castSet_a ..
  have ce (l) : (C l).a l=1-t l := by simp [ca]
  have row (l m q : Fin 3) (lm : l≠m) (lq : l≠q) (mq : m≠q) :
      ∃ F : FourCandidates b T l, F.E.a l=G.E.a l ∧ F.X.a l=1-t l ∧ F.Y.a l=t q ∧ F.Z.a l=t m := by
    have dim := G.dims
    have my := (dim m q l mq lm.symm lq.symm (inward _)).2.1
    have qz := (dim q m l mq.symm lq.symm lm.symm (inward _)).2.1
    have ls := (dim l m q lm lq mq (inward _)).1
    have H (v) (V : UpTriangle b (T v)) (pos : 0<V.a l) : v=f l ∨ v=G.p m ∨ v=G.p q ∨ v=G.e := by
      rcases G.exhaust v ⟨V⟩ with ⟨a,eq⟩|⟨a,eq⟩|h
      · by_cases h : l=a
        · exact Or.inl (h ▸ eq.symm)
        · have e := V.lower_unique ((C a).castSet (congrArg T eq)) l
          rw [UpTriangle.castSet_a,ca,if_neg h,mul_zero] at e
          linarith
      · have cases : a=l ∨ a=m ∨ a=q := by omega
        rcases cases with rfl|rfl|rfl
        · have e := V.lower_unique ((G.U a).castSet (congrArg T eq)) a
          rw [UpTriangle.castSet_a,ls] at e; linarith
        · exact Or.inr (Or.inl eq.symm)
        · exact Or.inr (Or.inr (Or.inl eq.symm))
      · exact Or.inr (Or.inr (Or.inr h))
    refine ⟨⟨f l,G.p m,G.p q,G.e,C l,G.U m,G.U q,G.E,?_,?_,?_,?_,?_,?_,H⟩,rfl,ce l,my,qz⟩
    · rw [ce]; exact ⟨by linarith [(corn l).2.1],by linarith [(corn l).1]⟩
    · rw [my]; exact ⟨(corn q).1,(corn q).2.1⟩
    · rw [qz]; exact ⟨(corn m).1,(corn m).2.1⟩
    · rw [ce,my]; linarith [G.strict l q lq]
    · rw [ce,qz]; linarith [G.strict l m lm]
    · rw [my,qz]; exact inj.ne mq.symm
  let D (d : {v : Fin n // ¬Nonempty (UpTriangle b (T v))}) :=
    ((orientations_of_tiling b shape cov dis (corn 0).1.ne' (corn 0).2.2 d.val).resolve_left d.property).some
  have options (l m q : Fin 3) (lm : l≠m) (lq : l≠q) (mq : m≠q) : G.E.a l=t m ∨ G.E.a l=t q := by
    by_contra! h
    obtain ⟨F,fe,fx,fy,fz⟩ := row l m q lm lq mq
    obtain ⟨V,_⟩ := row m l q lm.symm mq lq
    have eh := (clipped_up_bounds res G.eout G.E l).2
    have full := F.strong (by rw [fe]; exact ⟨inward l,by linarith [G.E.pos,(corn l).1]⟩)
      (by rw [fe,fx]; linarith [G.E.pos]) (by rw [fe,fy]; tauto) (by rw [fe,fz]; tauto)
    exact four_with_weak_three b T side shape cov dis per card D lm full V.weak
  obtain ⟨i,_,maxi⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  obtain ⟨j,k,ij,ik,jk⟩ : ∃ j k : Fin 3, i≠j ∧ i≠k ∧ j≠k := by fin_cases i <;> decide
  have ej : t k ≤ G.E.a j := by
    rcases options j i k ij.symm jk ik with h|h <;> linarith [maxi k (Finset.mem_univ _)]
  have ek : t j ≤ G.E.a k := by
    rcases options k i j ik.symm jk.symm ij with h|h <;> linarith [maxi j (Finset.mem_univ _)]
  obtain ⟨zi,zk,zj,_⟩ := G.dims i j k ij ik jk (inward i)
  have sub : T G.e ⊆ T (G.p i) := by
    intro p hp
    apply ((G.U i).mem_iff _).mpr
    intro r
    have h := (G.E.mem_iff _).mp hp r
    have cases : r=i ∨ r=j ∨ r=k := by omega
    rcases cases with rfl|rfl|rfl <;> linarith [inward r]
  obtain ⟨x,hx⟩ := equilateral_interior_nonempty (shape G.e)
  exact disjoint_left.mp (dis _ _ (fun eq => G.eother ⟨i,eq.symm⟩)) hx (interior_mono sub hx)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem boundary_seven_balance {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) {s : Fin n → ℝ}
    (shape : ∀ v, IsEquilateralTriangle (s v) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (small : ∀ l,t l<1) {p q r u : Fin n}
    (P : UpTriangle b (T p)) (Q : UpTriangle b (T q)) (R : UpTriangle b (T r)) (U : UpTriangle b (T u))
    (pout : p∉range f) (qout : q∉range f) (rout : r∉range f) (uout : u∉range f)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (pu : p≠u) (qu : q≠u) (ru : r≠u)
    (exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z∈range f ∨ z=p ∨ z=q ∨ z=r ∨ z=u)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    (if P.a i=0 then P.g else 0)+(if Q.a i=0 then Q.g else 0)+(if R.a i=0 then R.g else 0)+(if U.a i=0 then U.g else 0)
      = 1-t j-t k := by
  classical
  have orient (v) := orientations_of_tiling b shape cov dis (e:=f 0) (corn 0).1.ne' (corn 0).2.2 v
  let tile (v : Fin n) : OrientedTile b (T v) :=
    if h : Nonempty (UpTriangle b (T v)) then Sum.inl h.some else Sum.inr ((orient v).resolve_left h).some
  let c (v : Fin n) := if (tile v).level i=0 then (tile v).signedWidth else 0
  have total : ∑ v,c v=1 := by simpa [c,OrientedTile.signedWidth] using signed_edge_balance b shape cov dis tile i 0
  have up {v : Fin n} (U : UpTriangle b (T v)) : c v=if U.a i=0 then U.g else 0 := by
    have h : Nonempty (UpTriangle b (T v)) := ⟨U⟩
    let V := h.some
    have ha : V.a=U.a := funext (V.lower_unique U)
    have hg : V.g=U.g := by linarith [V.sum_lower,ha ▸ U.sum_lower]
    change (if (tile v).level i=0 then (tile v).signedWidth else 0)=_
    rw [show tile v=Sum.inl V by simp [tile,h,V]]
    change (if V.a i=0 then V.g else 0)=_
    rw [ha,hg]
  have corner (l : Fin 3) : c (f l)=if i=l then 0 else t l := by
    let C := UpTriangle.corner b l _ (corn l).1
    rw [up (C.castSet (corn l).2.2.symm),UpTriangle.castSet_a,UpTriangle.castSet_g]
    change (if (1-t l)*(if i=l then 1 else 0)=0 then t l else 0)=_
    by_cases eq : i=l
    · simp [eq,sub_ne_zero.mpr (small l).ne']
    · simp [eq]
  let S := insert p (insert q (insert r (insert u (Finset.univ.image f))))
  have toS : ∑ v ∈ S,c v=∑ v,c v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ h
    have down : ¬Nonempty (UpTriangle b (T v)) := by
      intro uv
      apply h
      rcases exhaust v uv with ⟨l,rfl⟩|rfl|rfl|rfl|rfl <;> simp [S]
    let D := ((orient v).resolve_left down).some
    have le := (OrientedTile.level_bounds (S:=T v) (Sum.inr D) (cov ▸ subset_iUnion _ v) i).2.1
    change 0≤D.a i + -D.g at le
    have nz : D.a i≠0 := by linarith [D.pos]
    change (if (tile v).level i=0 then (tile v).signedWidth else 0)=0
    rw [show tile v=Sum.inr D by simp [tile,down,D]]
    exact if_neg nz
  rw [←toS] at total
  dsimp only [S] at total
  rw [Finset.sum_insert (by simpa [pq,pr,pu] using pout),
    Finset.sum_insert (by simpa [qr,qu] using qout),Finset.sum_insert (by simpa [ru] using rout),Finset.sum_insert (by simpa using uout),
    Finset.sum_image (fun a _ b _ h => f.injective h),up P,up Q,up R,up U] at total
  simp_rw [corner] at total
  have e : ∑ l : Fin 3, (if i=l then 0 else t l) = t j+t k := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
  rw [e] at total
  linarith

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

/-- Side ik has one gap owner; the two owners on jk are ordered from j toward k. -/
structure SealedSplitConfig {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (i j k : Fin 3) where
  p : Fin n
  q : Fin n
  r : Fin n
  p_out : p∉range f
  q_out : q∉range f
  r_out : r∉range f
  pq : p≠q
  pr : p≠r
  qr : q≠r
  P : UpTriangle b (T p)
  Q : UpTriangle b (T q)
  R : UpTriangle b (T r)
  p_base : P.a k=t i
  p_side : P.a j=0
  p_width : P.g=1-t i-t k
  q_base : Q.a k=t j
  q_side : Q.a i=0
  r_base : R.a k=t j+Q.g
  r_side : R.a i=0
  r_end : R.a k+R.g=1-t k
  exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z∈range f ∨ z=p ∨ z=q ∨ z=r

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

theorem boundary_interval_geometry {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {T : Set Plane} (U : UpTriangle b T) {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (clip : ∀ l, 0≤U.a l ∧ U.a l+U.g≤1-t l) (face : U.a i=0) :
    t j≤U.a k ∧ U.a k+U.g≤1-t k ∧ U.a j=1-U.a k-U.g := by
  have s := U.sum_lower
  rw [sum_at_three _ ij ik jk,face] at s
  exact ⟨by linarith [(clip j).2],(clip k).2,by linarith⟩

theorem boundary_split_numeric {x y w v lo hi : ℝ} (xl : lo≤x) (yl : lo≤y)
    (xh : x+w≤hi) (yh : y+v≤hi) (wp : 0<w) (vp : 0<v) (fill : w+v=hi-lo)
    (apart : 1 ≤ max (1-x-w) (1-y-v)+max x y) :
    (x=lo ∧ y=lo+w ∧ y+v=hi) ∨ (y=lo ∧ x=lo+v ∧ x+w=hi) := by
  rcases le_total x y with xy|yx
  · left
    rw [max_eq_right xy] at apart
    rcases le_total (1-x-w) (1-y-v) with h|h
    · rw [max_eq_right h] at apart; linarith
    · rw [max_eq_left h] at apart; exact ⟨by linarith,by linarith,by linarith⟩
  · right
    rw [max_eq_left yx] at apart
    rcases le_total (1-x-w) (1-y-v) with h|h
    · rw [max_eq_right h] at apart; exact ⟨by linarith,by linarith,by linarith⟩
    · rw [max_eq_left h] at apart; linarith

theorem two_boundary_intervals {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (G : SealedSixOwners b f T i j)
    (dis : ∀ x y, x≠y → Disjoint (interior (T x)) (interior (T y)))
    (clip : ∀ v, v∉range f → ∀ U : UpTriangle b (T v), ∀ l, 0≤U.a l ∧ U.a l+U.g≤1-t l)
    (rside : G.R.a i=0) (pwidth : G.P.g=1-t i-t k) (split : G.Q.g+G.R.g=1-t j-t k) :
    Nonempty (SealedSplitConfig b t f T i j k) := by
  have pc := boundary_interval_geometry G.P ij.symm jk ik (clip _ G.pout _) G.pface
  have qc := boundary_interval_geometry G.Q ij ik jk (clip _ G.qout _) G.qface
  have rc := boundary_interval_geometry G.R ij ik jk (clip _ G.rout _) rside
  have ap := lower_max_sum G.Q G.R (dis _ _ G.qr)
  rw [sum_at_three _ ij ik jk,G.qface,rside,max_self,zero_add,qc.2.2,rc.2.2] at ap
  rcases boundary_split_numeric qc.1 rc.1 qc.2.1 rc.2.1 G.Q.pos G.R.pos (by linarith : G.Q.g+G.R.g=(1-t k)-t j) ap with s|s
  · exact ⟨⟨G.p,G.q,G.r,G.pout,G.qout,G.rout,G.pq,G.pr,G.qr,G.P,G.Q,G.R,
      by linarith [pc.1,pc.2.1],G.pface,pwidth,s.1,G.qface,s.2.1,rside,s.2.2,G.exhaust⟩⟩
  · refine ⟨⟨G.p,G.r,G.q,G.pout,G.rout,G.qout,G.pr,G.pq,G.qr.symm,G.P,G.R,G.Q,
      by linarith [pc.1,pc.2.1],G.pface,pwidth,s.1,rside,s.2.1,G.qface,s.2.2,?_⟩⟩
    intro z hz
    rcases G.exhaust z hz with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))

def SealedSixOwners.swap {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {i j : Fin 3} (G : SealedSixOwners b f T i j) :
    SealedSixOwners b f T j i where
  p := G.q
  q := G.p
  r := G.r
  P := G.Q
  Q := G.P
  R := G.R
  pout := G.qout
  qout := G.pout
  rout := G.rout
  pq := G.pq.symm
  pr := G.qr
  qr := G.pr
  pface := G.qface
  qface := G.pface
  exhaust := by
    intro z h
    rcases G.exhaust z h with e|e|e|e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inr e))

theorem classify_sealed_six {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (G : SealedSixOwners b f T i j)
    (dis : ∀ x y, x≠y → Disjoint (interior (T x)) (interior (T y)))
    (clip : ∀ v, v∉range f → ∀ U : UpTriangle b (T v), ∀ l, 0≤U.a l ∧ U.a l+U.g≤1-t l)
    (h0 : ∀ l,0<t l) (sat : t i+t j=1)
    (bal : ∀ a c d : Fin 3, a≠c → a≠d → c≠d →
      (if G.P.a a=0 then G.P.g else 0)+(if G.Q.a a=0 then G.Q.g else 0)+
      (if G.R.a a=0 then G.R.g else 0)=1-t c-t d) :
    Nonempty (SealedInteriorConfig b t f T i j k) ∨ Nonempty (SealedSplitConfig b t f T i j k) ∨
      Nonempty (SealedSplitConfig b t f T j i k) := by
  classical
  have pc := boundary_interval_geometry G.P ij.symm jk ik (clip _ G.pout _) G.pface
  have qc := boundary_interval_geometry G.Q ij ik jk (clip _ G.qout _) G.qface
  have posP : G.P.a i≠0 := by linarith [pc.2.1, pc.2.2,h0 k]
  have posQ : G.Q.a j≠0 := by linarith [qc.2.1, qc.2.2,h0 k]
  have bi := bal i j k ij ik jk
  have bj := bal j i k ij.symm jk ik
  simp only [if_neg posP,G.qface,if_true,zero_add] at bi
  simp only [G.pface,if_true,if_neg posQ,add_zero] at bj
  have rr := G.R.sum_lower
  rw [sum_at_three _ ij ik jk] at rr
  have rk : 0<G.R.a k := by linarith [(clip _ G.rout G.R i).2,(clip _ G.rout G.R j).2,G.R.pos]
  by_cases ri : G.R.a i=0
  · have rj : G.R.a j≠0 := by linarith [(clip _ G.rout G.R k).2,h0 k]
    simp only [if_pos ri] at bi
    simp only [if_neg rj,add_zero] at bj
    exact Or.inr (Or.inl (two_boundary_intervals ij ik jk G dis clip ri bj bi))
  by_cases rj : G.R.a j=0
  · simp only [if_neg ri,add_zero] at bi
    simp only [if_pos rj] at bj
    exact Or.inr (Or.inr (two_boundary_intervals ij.symm jk ik G.swap dis clip rj bi bj))
  simp only [if_neg ri,add_zero] at bi
  simp only [if_neg rj,add_zero] at bj
  refine Or.inl ⟨⟨G.p,G.q,G.r,G.P,G.Q,G.R,G.pout,G.qout,G.rout,G.pq,G.pr,G.qr,
    ⟨by linarith [pc.1,pc.2.1,pc.2.2],G.pface,by linarith [pc.1,pc.2.1],bj⟩,
    ⟨G.qface,by linarith [qc.1,qc.2.1,qc.2.2],by linarith [qc.1,qc.2.1],bi⟩,?_,G.exhaust⟩⟩
  intro l
  have hs : l=i ∨ l=j ∨ l=k := by omega
  rcases hs with rfl|rfl|rfl
  · exact lt_of_le_of_ne (clip _ G.rout G.R l).1 (Ne.symm ri)
  · exact lt_of_le_of_ne (clip _ G.rout G.R l).1 (Ne.symm rj)
  · exact rk
end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

structure StrictSevenSplitConfig {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3→ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (i j k : Fin 3) where
  p : Fin n
  q : Fin n
  r : Fin n
  s : Fin n
  P : UpTriangle b (T p)
  Q : UpTriangle b (T q)
  R : UpTriangle b (T r)
  S : UpTriangle b (T s)
  pr : p≠r
  qr : q≠r
  pc : P.a i=0 ∧ P.a j=t k ∧ P.a k=t j ∧ P.g=1-t j-t k
  qc : Q.a i=t k ∧ Q.a j=0 ∧ Q.a k=t i ∧ Q.g=1-t i-t k
  rc : R.a i=t j+S.g ∧ R.a j=t i ∧ R.a k=0
  sc : S.a i=t j ∧ S.a j=t i+R.g ∧ S.a k=0
  total : R.g+S.g=1-t i-t j
  exhaust : ∀ v, Nonempty (UpTriangle b (T v)) → v∈range f ∨ v=p ∨ v=q ∨ v=r ∨ v=s

theorem strict_seven_split_config {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3→ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    (G : StrictSevenOwners b t f T) (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ek : G.E.a k=0) : Nonempty (StrictSevenSplitConfig b t f T i j k) := by
  classical
  have ub := clipped_up_bounds res G.eout G.E
  have er := G.E.sum_lower
  rw [sum_at_three _ ij ik jk,ek] at er
  have ei : 0<G.E.a i := by linarith [(ub j).2,(corn j).1]
  have ej : 0<G.E.a j := by linarith [(ub i).2,(corn i).1]
  obtain ⟨pi,pk,pj,pw⟩ := G.dims i j k ij ik jk ei
  obtain ⟨qj,qk,qi,qw⟩ := G.dims j i k ij.symm jk ik ej
  have base : (G.U k).a k=0 := by
    obtain ⟨x,hx,_,_,zero,_,_⟩ := G.contact k
    have h := ((G.U k).mem_iff _).mp hx k
    exact le_antisymm (by linarith) (clipped_up_bounds res (G.p_out k) (G.U k) k).1
  have rest (v) (h : Nonempty (UpTriangle b (T v))) : v∈range f ∨ v=G.p i ∨ v=G.p j ∨ v=G.p k ∨ v=G.e := by
    rcases G.exhaust _ h with h|⟨l,rfl⟩|rfl
    · exact Or.inl h
    · have cases : l=i ∨ l=j ∨ l=k := by omega
      rcases cases with rfl|rfl|rfl <;> simp
    · simp
  have pne (l) : G.p l ≠ G.e := fun e => G.eother ⟨l,e⟩
  have sumw := boundary_seven_balance b t f T shape cov dis
    (fun l => ⟨(corn l).1,(corn l).2.1.le,(corn l).2.2⟩) (fun l => (corn l).2.1)
    (G.U i) (G.U j) (G.U k) G.E (G.p_out _) (G.p_out _) (G.p_out _) G.eout
    (G.p_inj.ne ij) (G.p_inj.ne ik) (G.p_inj.ne jk) (pne i) (pne j) (pne k) rest ik.symm jk.symm ij
  simp [pk,qk,(corn i).1.ne',(corn j).1.ne',base,ek] at sumw
  let R := G.U k
  have rc := boundary_interval_geometry R ik.symm jk.symm ij (clipped_up_bounds res (G.p_out k) R) base
  have sc := boundary_interval_geometry G.E ik.symm jk.symm ij ub ek
  have ap := lower_max_sum R G.E (dis _ _ (pne k))
  rw [sum_at_three _ ij ik jk,base,ek,max_self,add_zero,rc.2.2,sc.2.2] at ap
  rcases boundary_split_numeric rc.1 sc.1 rc.2.1 sc.2.1 R.pos G.E.pos
    (by linarith : R.g+G.E.g=(1-t j)-t i) ap with h|h
  · refine ⟨⟨G.p i,G.p j,G.p k,G.e,G.U i,G.U j,R,G.E,G.p_inj.ne ik,G.p_inj.ne jk,
      ⟨pi,pj,pk,pw⟩,⟨qi,qj,qk,qw⟩,⟨?_,h.1,base⟩,⟨?_,h.2.1,ek⟩,sumw,rest⟩⟩ <;> linarith
  · refine ⟨⟨G.p i,G.p j,G.e,G.p k,G.U i,G.U j,G.E,R,pne i,pne j,
      ⟨pi,pj,pk,pw⟩,⟨qi,qj,qk,qw⟩,⟨?_,h.1,ek⟩,⟨?_,h.2.1,base⟩,by linarith,?_⟩⟩
    · linarith
    · linarith
    · intro v hv; have hh := rest v hv; tauto

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem strict_seven_split_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3→ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (inj : Function.Injective t) (strict : ∀ a c, a≠c → t a+t c<1)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (G : StrictSevenSplitConfig b t f T i j k)
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4) : False := by
  classical
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have ca (l m) : (C l).a m=(1-t l)*(if m=l then 1 else 0) := UpTriangle.castSet_a ..
  have ce (l) : (C l).a l=1-t l := by simp [ca]
  obtain ⟨pi,pj,pk,pw⟩ := G.pc
  obtain ⟨qi,qj,qk,qw⟩ := G.qc
  obtain ⟨ri,rj,rk⟩ := G.rc
  obtain ⟨si,sj,sk⟩ := G.sc
  have sw := G.total
  have cp (l) : 0<(C l).a l ∧ (C l).a l<1 := by rw [ce]; exact ⟨by linarith [(corn l).2.1],by linarith [(corn l).1]⟩
  have apart {u v l} (V : UpTriangle b (T v)) (U : UpTriangle b (T u)) (h : 0<V.a l) (h0 : U.a l=0) : v≠u := by
    rintro rfl; linarith [V.lower_unique U l]
  have ex (l v) (V : UpTriangle b (T v)) (h : 0<V.a l) : v=f l ∨ v=G.p ∨ v=G.q ∨ v=G.r ∨ v=G.s := by
    rcases G.exhaust v ⟨V⟩ with ⟨m,eq⟩|H
    · by_cases e : l=m
      · exact Or.inl (e ▸ eq.symm)
      · have hV := V.lower_unique ((C m).castSet (congrArg T eq)) l
        rw [UpTriangle.castSet_a,ca,if_neg e,mul_zero] at hV; linarith
    · exact Or.inr H
  let D (d : {v : Fin n // ¬Nonempty (UpTriangle b (T v))}) :=
    ((orientations_of_tiling b shape cov dis (corn 0).1.ne' (corn 0).2.2 d.val).resolve_left d.property).some
  have W : ThreeLevelRow b T k k := by
    refine weak_three_of_classification (C k) G.P G.Q (cp k) (pk ▸ ⟨(corn j).1,(corn j).2.1⟩)
      (qk ▸ ⟨(corn i).1,(corn i).2.1⟩) ?_ ?_ ?_ 0 ?_
    · rw [ce,pk]; linarith [strict k j jk.symm]
    · rw [ce,qk]; linarith [strict k i ik.symm]
    · rw [pk,qk]; exact inj.ne ij.symm
    · intro v V h
      have opt := ex k v V h
      have noR := apart V G.R h rk
      have noS := apart V G.S h sk
      tauto
  have allX (h : t j+G.S.g≠t k) : SingleLevelRow b T i 4 := by
    let F : FourCandidates b T i := ⟨f i,G.q,G.s,G.r,C i,G.Q,G.S,G.R,cp i,
      qi ▸ ⟨(corn k).1,(corn k).2.1⟩,si ▸ ⟨(corn j).1,(corn j).2.1⟩,
      by rw [ce,qi]; linarith [strict i k ik],by rw [ce,si]; linarith [strict i j ij],
      by rw [qi,si]; exact inj.ne jk.symm,fun v V hv => by
        have opt := ex i v V hv
        have noP := apart V G.P hv pi
        tauto⟩
    apply F.strong
    · change 0<G.R.a i ∧ G.R.a i<1
      rw [ri]; exact ⟨by linarith [G.S.pos,(corn j).1],by linarith [G.R.pos,(corn i).1]⟩
    · change G.R.a i≠(C i).a i
      rw [ri,ce]; linarith [G.R.pos]
    · change G.R.a i≠G.Q.a i
      rw [ri,qi]; exact h
    · change G.R.a i≠G.S.a i
      rw [ri,si]; linarith [G.S.pos]
  by_cases h : t j+G.S.g=t k
  · have sep : t i+G.R.g≠t k := by
      intro h'
      have eq : G.Q.g=G.R.g := by linarith
      obtain ⟨w,hw⟩ := G.Q.translate_of_equal_width G.R eq
      exact per G.q G.r G.qr w hw
    let F : FourCandidates b T j := ⟨f j,G.p,G.r,G.s,C j,G.P,G.R,G.S,cp j,
      pj ▸ ⟨(corn k).1,(corn k).2.1⟩,rj ▸ ⟨(corn i).1,(corn i).2.1⟩,
      by rw [ce,pj]; linarith [strict j k jk],by rw [ce,rj]; linarith [strict j i ij.symm],
      by rw [pj,rj]; exact inj.ne ik.symm,fun v V hv => by
        have opt := ex j v V hv
        have noQ := apart V G.Q hv qj
        tauto⟩
    apply four_with_weak_three b T side shape cov dis per card D jk _ W
    apply F.strong
    · change 0<G.S.a j ∧ G.S.a j<1
      rw [sj]; exact ⟨by linarith [G.R.pos,(corn i).1],by linarith [G.S.pos,(corn j).1]⟩
    · change G.S.a j≠(C j).a j
      rw [sj,ce]; linarith [G.S.pos]
    · change G.S.a j≠G.P.a j
      rw [sj,pj]; exact sep
    · change G.S.a j≠G.R.a j
      rw [sj,rj]; linarith [G.R.pos]
  · exact four_with_weak_three b T side shape cov dis per card D ik (allX h) W

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem strict_seven_upright_four_inverted {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3→ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l,0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    (strict : ∀ i j, i≠j → t i+t j<1)
    (up : (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card=7)
    (down : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4) : False := by
  obtain ⟨G⟩ := strict_seven_owners b t f T side shape cov dis per corn unique hL sides strict up
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  have cc (l) := And.intro (corn l).1 (And.intro (small l) (corn l).2.2)
  by_cases inward : ∀ k, 0<G.E.a k
  · exact strict_seven_interior_impossible b t f T side shape cov dis per cc res inj G inward down
  · push Not at inward
    obtain ⟨k,nonpos⟩ := inward
    have zero := le_antisymm nonpos (clipped_up_bounds res G.eout G.E k).1
    obtain ⟨i,j,ki,kj,ij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
    obtain ⟨H⟩ := strict_seven_split_config b t f T side shape cov dis cc res G i j k ij ki.symm kj.symm zero
    exact strict_seven_split_impossible b t f T side shape cov dis per cc inj strict i j k ij ki.symm kj.symm H down

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

structure FiveBoundaryConfig {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  sealed : t i+t j=1
  gapIK : t i+t k<1
  gapJK : t j+t k<1
  p : Fin n
  q : Fin n
  p_out : p ∉ range f
  q_out : q ∉ range f
  pq : p ≠ q
  U : UpTriangle b (T p)
  V : UpTriangle b (T q)
  p_contact : FaceContact b (T p) j
  q_contact : FaceContact b (T q) i
  p_coords : U.a j=0 ∧ U.a k=t i ∧ U.a i=t k ∧ U.g=1-t i-t k
  q_coords : V.a i=0 ∧ V.a k=t j ∧ V.a j=t k ∧ V.g=1-t j-t k
  exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z ∈ range f ∨ z=p ∨ z=q

open Classical in
private theorem five_up_exhaust {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (T : Fin n → Set Plane)
    (f : Fin 3 ↪ Fin n) (fc : ∀ i, Nonempty (UpTriangle b (T (f i))))
    (hc : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card ≤ 5)
    {e d : Fin n} (en : e ∉ range f) (dn : d ∉ range f) (ed : e ≠ d)
    (eu : Nonempty (UpTriangle b (T e))) (du : Nonempty (UpTriangle b (T d))) :
    ∀ z, Nonempty (UpTriangle b (T z)) → z ∈ range f ∨ z=e ∨ z=d := by
  classical
  let F := Finset.univ.image f
  let G := Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))
  have en' : e ∉ F := by simpa [F] using en
  have dn' : d ∉ F := by simpa [F] using dn
  have card : (insert d (insert e F)).card = 5 := by
    simp [Finset.card_insert_of_notMem,Ne.symm ed,en',dn',F,Finset.card_image_of_injective _ f.injective]
  have sub : insert d (insert e F) ⊆ G := by
    intro z hz
    simp only [Finset.mem_insert] at hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    rcases hz with rfl|rfl|h
    · exact du
    · exact eu
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact fc i
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [card]; exact hc)
  intro z hz
  have h : z ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
  rw [←eq] at h
  simp only [Finset.mem_insert] at h
  rcases h with rfl|rfl|h
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (by simpa [F] using h)

open Classical in
theorem five_boundary_config {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L) :
    (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card ≤ 5 →
    Nonempty (FiveBoundaryConfig b t f T) := by
  classical
  intro card
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have h0 (i) := (corn i).1
  have sub (z) : T z ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ z
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  have fc (i) : Nonempty (UpTriangle b (T (f i))) := by
    rw [(corn i).2.2]; exact ⟨UpTriangle.corner b i _ (h0 i)⟩
  have rise {z : Fin n} {n : Fin 3} (hz : FaceContact b (T z) n) := upright_of_contact b hL sides (shape z) (sub z) hz
  have sep (z : {z : Fin n // z ∉ range f}) {n m : Fin 3} (nm : n≠m) (h : FaceContact b (T z.val) n) :
      ¬ FaceTouch b (T z.val) m := contact_excludes_other_face b hL sides (shape _) (sub _)
        (fun i H => z.property ⟨i,(unique i _ H).symm⟩) nm h
  have touch {D : Set Plane} {i : Fin 3} (h : FaceContact b D i) : FaceTouch b D i := by
    obtain ⟨x,hx,_,_,xz,_,_⟩ := h
    exact ⟨x,hx,xz⟩
  have apart {e d : {z : Fin n // z ∉ range f}} {n m : Fin 3} (nm : n ≠ m)
      (hc : FaceContact b (T e.val) n) (hd : FaceContact b (T d.val) m) : e.val ≠ d.val := by
    intro h
    have eq : e=d := Subtype.ext h
    exact sep e nm hc (eq ▸ touch hd)
  have obtain_owner {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (g : t j + t k < 1) :=
    gap_owner b t f T h0 small pair res ij ik jk g
  have hasSealed : ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ t i+t j=1 := by
    by_cases ab : t 0+t 1=1
    · exact ⟨0,1,2,by decide,by decide,by decide,ab⟩
    by_cases bc : t 1+t 2=1
    · exact ⟨1,2,0,by decide,by decide,by decide,bc⟩
    by_cases ca : t 2+t 0=1
    · exact ⟨2,0,1,by decide,by decide,by decide,ca⟩
    obtain ⟨a,ha⟩ := obtain_owner (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
      (lt_of_le_of_ne (pair _ _ (by decide)) bc)
    obtain ⟨d,hd⟩ := obtain_owner (i:=1) (j:=2) (k:=0) (by decide) (by decide) (by decide)
      (lt_of_le_of_ne (pair _ _ (by decide)) ca)
    obtain ⟨c,hc⟩ := obtain_owner (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)
      (lt_of_le_of_ne (pair _ _ (by decide)) ab)
    have ad := apart (by decide : (0:Fin 3) ≠ 1) ha hd
    have ac := apart (by decide : (0:Fin 3) ≠ 2) ha hc
    have dc := apart (by decide : (1:Fin 3) ≠ 2) hd hc
    have g := five_up_exhaust b T f fc card a.property d.property ad (rise ha) (rise hd) c.val (rise hc)
    exact False.elim (g.elim c.property (fun h => h.elim ac.symm dc.symm))
  obtain ⟨i,j,k,ij,ik,jk,sat⟩ := hasSealed
  have gik : t i+t k<1 := by
    apply lt_of_le_of_ne (pair _ _ ik)
    intro h
    exact inj.ne jk (by linarith)
  have gjk : t j+t k<1 := by
    apply lt_of_le_of_ne (pair _ _ jk)
    intro h
    exact inj.ne ik (by linarith)
  obtain ⟨p,hp⟩ := obtain_owner (Ne.symm ij) jk ik gik
  obtain ⟨q,hq⟩ := obtain_owner ij ik jk gjk
  have pq := apart (Ne.symm ij) hp hq
  obtain ⟨U⟩ := rise hp
  obtain ⟨V⟩ := rise hq
  have ex := five_up_exhaust b T f fc card p.property q.property pq ⟨U⟩ ⟨V⟩
  have up {z : {z : Fin n // z ∉ range f}} (h : Nonempty (UpTriangle b (T z.val))) : z=p ∨ z=q := by
    rcases ex z.val h with a|a|a
    · exact (z.property a).elim
    · exact Or.inl (Subtype.ext a)
    · exact Or.inr (Subtype.ext a)
  have unP (z : {z : Fin n // z ∉ range f}) (ne : z≠p) (hz : FaceContact b (T z.val) j) : False := by
    have eq := (up (rise hz)).resolve_left ne
    exact sep q ij hq (touch (eq ▸ hz))
  have unQ (z : {z : Fin n // z ∉ range f}) (ne : z≠q) (hz : FaceContact b (T z.val) i) : False := by
    have eq := (up (rise hz)).resolve_right ne
    exact sep p (Ne.symm ij) hp (touch (eq ▸ hz))
  have pends := unique_gap_owner_ends b t f T p h0 small pair res (equilateral_closed (shape _))
    (Ne.symm ij) jk ik gik unP
  have qends := unique_gap_owner_ends b t f T q h0 small pair res (equilateral_closed (shape _))
    ij ik jk gjk unQ
  have disc (z : {z : Fin n // z ∉ range f}) (n : Fin 3) :
      Disjoint (interior (T z.val)) (interior (homothety (b n) (t n) '' convexHull ℝ (range b))) := by
    rw [←(corn n).2.2]
    exact dis _ _ fun e => z.property ⟨n,e.symm⟩
  have pc := gap_owner_dimensions b t h0 U (sub _) ij.symm jk ik pends.1 pends.2 (disc p)
  have qc := gap_owner_dimensions b t h0 V (sub _) ij ik jk qends.1 qends.2 (disc q)
  exact ⟨⟨i,j,k,ij,ik,jk,sat,gik,gjk,p.val,q.val,p.property,q.property,pq,U,V,hp,hq,pc,qc,ex⟩⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem five_boundary_profile {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} (G : FiveBoundaryConfig b t f T)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i)=homothety (b i) (t i) '' convexHull ℝ (range b))
    (hi : Function.Injective t) (small : ∀ i, t i<1)
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (res : clipped b t = ⋃ j : {z : Fin n // z ∉ range f}, T j.val) :
    ∃ (z : Fin 3 → Fin n) (W : ∀ r, UpTriangle b (T (z r))),
      (∀ r, 0 < (W r).a G.k ∧ (W r).a G.k < 1) ∧
      Function.Injective (fun r => (W r).a G.k) ∧
      (∀ r j (V : UpTriangle b (T j)), V.a G.k=(W r).a G.k → j=z r) ∧
      (∀ r, (W r).g < (W r).a G.k) ∧
      (∀ j (V : UpTriangle b (T j)), 0<V.a G.k → ∃ r, j=z r) := by
  let C (i) := (UpTriangle.corner b i (t i) (corn i).1).castSet (corn i).2.2.symm
  have ca (i a) : (C i).a a=(1-t i)*(if a=i then 1 else 0) := UpTriangle.castSet_a ..
  have cg (i) : (C i).g=t i := UpTriangle.castSet_g ..
  let z : Fin 3 → Fin n := ![f G.k,G.p,G.q]
  let W : (r : Fin 3) → UpTriangle b (T (z r)) := Fin.cases (C G.k)
    (Fin.cases G.U (Fin.cases G.V (fun j => Fin.elim0 j)))
  have h0 : (W 0).a G.k=1-t G.k := by change (C G.k).a G.k=_; simp [ca]
  have h1 : (W 1).a G.k=t G.i := G.p_coords.2.1
  have h2 : (W 2).a G.k=t G.j := G.q_coords.2.1
  have w0 : (W 0).g=t G.k := cg G.k
  have gi := G.gapIK
  have gj := G.gapJK
  have eq := G.sealed
  have ti := (corn G.i).1
  have tj := (corn G.j).1
  have tk := (corn G.k).1
  have ij := hi.ne G.ij
  have vals (r : Fin 3) : r=0 ∨ r=1 ∨ r=2 := by omega
  have pos (r : Fin 3) : 0 < (W r).a G.k ∧ (W r).a G.k < 1 := by
    rcases vals r with rfl|rfl|rfl
    · exact h0 ▸ ⟨by linarith [small G.k],by linarith⟩
    · exact h1 ▸ ⟨ti,small G.i⟩
    · exact h2 ▸ ⟨tj,small G.j⟩
  have inject : Function.Injective (fun r => (W r).a G.k) := by
    intro r u hh
    rcases vals r with rfl|rfl|rfl <;> rcases vals u with rfl|rfl|rfl <;> first | rfl |
      (simp only [h0,h1,h2] at hh; exfalso; apply ij; linarith)
  refine ⟨z,W,pos,inject,?_,?_,?_⟩
  · intro r j V he
    rcases G.exhaust j ⟨V⟩ with ⟨a,rfl⟩ | rfl | rfl
    · have hx := V.lower_unique (C a) G.k
      rw [ca] at hx
      by_cases h : G.k=a
      · subst a
        have rr : r=0 := inject (he.symm.trans (hx.trans (by simpa [h0])))
        exact rr ▸ rfl
      · simp [h] at hx
        linarith [(pos r).1]
    · have hh : r=1 := inject (he.symm.trans (V.lower_unique G.U G.k))
      exact hh ▸ rfl
    · have hh : r=2 := inject (he.symm.trans (V.lower_unique G.V G.k))
      exact hh ▸ rfl
  · have upper {z : Fin n} (h : z ∉ range f) (V : UpTriangle b (T z)) (a : Fin 3) : V.a a+V.g ≤ 1-t a := by
      have mem := (Set.ext_iff.mp V.hull _).mpr (subset_convexHull ℝ _ (mem_range_self a))
      have hc : V.v a ∈ clipped b t := res ▸ mem_iUnion.mpr ⟨⟨z,h⟩,mem⟩
      simpa [V.coords] using (hc a).2
    intro r
    rcases vals r with rfl|rfl|rfl
    · rw [h0,w0]; linarith
    · change G.U.g < (W 1).a G.k
      rw [h1]
      apply lt_of_le_of_ne
      · have u := upper G.p_out G.U G.j
        rw [G.p_coords.1] at u
        linarith
      · intro h
        obtain ⟨v,hv⟩ := G.U.translate_of_equal_width (C G.i) (h.trans (cg _).symm)
        exact per G.p (f G.i) (fun e => G.p_out ⟨_,e.symm⟩) v hv
    · change G.V.g < (W 2).a G.k
      rw [h2]
      apply lt_of_le_of_ne
      · have u := upper G.q_out G.V G.i
        rw [G.q_coords.1] at u
        linarith
      · intro h
        obtain ⟨v,hv⟩ := G.V.translate_of_equal_width (C G.j) (h.trans (cg _).symm)
        exact per G.q (f G.j) (fun e => G.q_out ⟨_,e.symm⟩) v hv
  · intro j V hp
    rcases G.exhaust j ⟨V⟩ with ⟨a,rfl⟩ | rfl | rfl
    · have hx := V.lower_unique (C a) G.k
      rw [ca] at hx
      by_cases h : G.k=a
      · subst a; exact ⟨0,rfl⟩
      · simp [h] at hx
        linarith
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem UpTriangle.upper_bound {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane}
    (U : UpTriangle b T) (k : Fin 3) : ∀ p∈T, b.coord k p ≤ U.a k+U.g := by
  have hh : convexHull ℝ (range U.v) ⊆ (b.coord k) ⁻¹' Iic (U.a k+U.g) := by
    apply convexHull_min _ ((convex_Iic _).affine_preimage _)
    rintro _ ⟨j,rfl⟩
    change b.coord k (U.v j) ≤ U.a k+U.g
    rw [U.coords]
    split_ifs <;> linarith [U.pos]
  exact fun p h => hh ((Set.ext_iff.mp U.hull _).mp h)

/-- A perfect equilateral tiling uses at least six tiles in the orientation of the outer triangle. -/
theorem six_uprights_required {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L) :
    6 ≤ (Finset.univ.filter (fun i => Nonempty (UpTriangle b (T i)))).card := by
  classical
  by_contra! less
  obtain ⟨G⟩ := five_boundary_config b t f T side shape cov dis per corn unique hL sides (by omega)
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  obtain ⟨idx,W,pos,_,uniq,width,all⟩ := five_boundary_profile G corn inj small per res
  have orien := orientations_of_tiling b shape cov dis (corn 0).1.ne' (corn 0).2.2
  obtain ⟨d,nu,hd⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis
    (fun i => ⟨(corn i).1,small i,(corn i).2.2⟩) G.i G.j G.ij
  obtain ⟨D⟩ := (orien d).resolve_left nu
  have sub : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ d
  have dv (i) : D.v i ∈ T d := (Set.ext_iff.mp D.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
  have level : D.a G.k=D.g := by
    have h := D.low_coord G.k _ hd
    simp [cut_coord,G.ik.symm,G.jk.symm] at h
    have h' := sub (dv G.k)
    rw [b.convexHull_eq_nonneg_coord] at h'
    have l := h' G.k
    rw [D.coords,if_pos rfl] at l
    linarith
  have cover := down_edge_covered shape cov dis orien D G.ik.symm G.jk.symm G.ij
  obtain ⟨z,hz⟩ := mem_iUnion.mp (cover (left_mem_segment ℝ _ _))
  obtain ⟨V,vh⟩ := z.property
  obtain ⟨r,ridx⟩ := all z.val V (by rw [vh]; exact (D.upper_inside sub G.k).1)
  have wh : (W r).a G.k=D.a G.k := by
    have ww := V.lower_unique ((W r).castSet (congrArg T ridx.symm)) G.k
    exact ((UpTriangle.castSet_a ..).symm.trans ww.symm).trans vh
  have covered {x : Plane} (hx : x∈segment ℝ (D.v G.i) (D.v G.j)) : x ∈ T (idx r) := by
    obtain ⟨l,hl⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨S,sh⟩ := l.property
    exact uniq r l.val S (sh.trans wh.symm) ▸ hl
  have l := ((W r).mem_iff _).1 (covered (left_mem_segment ℝ _ _)) G.i
  have u := (W r).upper_bound G.i _ (covered (right_mem_segment ℝ _ _))
  rw [D.coords,if_pos rfl] at l
  rw [D.coords,if_neg G.ij] at u
  have w := width r
  linarith

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem sealed_interior_ab_constraints {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (ba : t j<t i) (cb : t k<t j)
    (sealed : t i+t j=1) (G : SealedInteriorConfig b t f T i j k) :
    G.U.a i+G.U.g=t j ∧ G.U.a k≤t j ∧ (G.U.a k<t j → G.U.a j+G.U.g=t i) := by
  classical
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have ca (l r) : (C l).a r=(1-t l)*(if r=l then 1 else 0) := UpTriangle.castSet_a ..
  have cg (l) : (C l).g=t l := UpTriangle.castSet_g ..
  have distinct {u v} (ne : u≠v) (U : UpTriangle b (T u)) (V : UpTriangle b (T v)) : U.g≠V.g := by
    intro eq
    obtain ⟨w,hw⟩ := U.translate_of_equal_width V eq
    exact per u v ne w hw
  have ub {v} (out : v ∉ range f) (V : UpTriangle b (T v)) (l) : V.a l+V.g≤1-t l := by
    have vmem : V.v l ∈ T v := (Set.ext_iff.mp V.hull _).mpr (subset_convexHull ℝ _ (mem_range_self l))
    have hm : V.v l ∈ clipped b t := res ▸ mem_iUnion.mpr ⟨⟨v,out⟩,vmem⟩
    simpa [V.coords] using (hm l).2
  obtain ⟨pi,pj,pk,pw⟩ := G.Pcoords
  obtain ⟨qi,qj,qk,qw⟩ := G.Qcoords
  have qsmall : G.Q.g<t j := by
    have ne := distinct (u:=G.q) (v:=f j) (fun h => G.qout ⟨j,h.symm⟩) G.Q (C j)
    rw [cg] at ne
    exact lt_of_le_of_ne (by linarith [ub G.qout G.Q i]) ne
  obtain ⟨d,hnd,hit⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis corn i j ij
  have orient (v) := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2 v
  obtain ⟨D⟩ := (orient d).resolve_left hnd
  have sub : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion T _
  obtain ⟨dk,cap⟩ := D.boundary_caps sub hit (by simp [cut_coord,ik.symm,jk.symm] : b.coord k (cutPoint b t i j)=0)
  have di : D.a i=t j := by have := cap i ik; simp [cut_coord,ij] at this; linarith
  have dj : D.a j=t i := by simpa [cut_coord,ij.symm] using cap j jk
  have le : D.g≤t j := di ▸ D.width_le_cap sub i
  have cover := down_edge_covered shape cov dis orient D ik.symm jk.symm ij
  have owner {x : Plane} (hx : x ∈ segment ℝ (D.v i) (D.v j))
      (noQ : x ∉ T G.q ∨ D.g<t j) : x ∈ T G.e ∧ G.U.a k=D.g := by
    obtain ⟨v,hv⟩ := mem_iUnion.mp (cover hx)
    obtain ⟨V,hk⟩ := v.property
    rcases G.exhaust v.val ⟨V⟩ with ⟨l,hl⟩ | hl | hl | hl
    · have h := V.lower_unique ((C l).castSet (congrArg T hl)) k
      rw [UpTriangle.castSet_a,ca] at h
      by_cases kl : k=l
      · subst l; simp at h; linarith [D.pos]
      · simp [kl] at h; linarith [D.pos]
    · have h := V.lower_unique (G.P.castSet (congrArg T hl.symm)) k
      rw [UpTriangle.castSet_a,pk] at h
      linarith
    · have h := V.lower_unique (G.Q.castSet (congrArg T hl.symm)) k
      rw [UpTriangle.castSet_a,qk] at h
      rcases noQ with no | lt
      · exact (no (hl ▸ hv)).elim
      · linarith
    · have h := V.lower_unique (G.U.castSet (congrArg T hl.symm)) k
      rw [UpTriangle.castSet_a] at h
      exact ⟨hl ▸ hv,by linarith⟩
  have noc : D.v j ∉ T G.q := by
    intro h; have H := G.Q.upper_bound i _ h
    simp [D.coords,ij,di,qi] at H
    linarith
  obtain ⟨xe,ez⟩ := owner (right_mem_segment ..) (Or.inl noc)
  have ex : G.U.a i+G.U.g=t j := by
    have h := G.U.upper_bound i _ xe
    simp [D.coords,ij,di] at h
    linarith [ub G.eout G.U i]
  refine ⟨ex,ez ▸ le,?_⟩
  intro lt
  obtain ⟨ye,_⟩ := owner (left_mem_segment ..) (Or.inr (ez ▸ lt))
  have h := G.U.upper_bound j _ ye
  simp [D.coords,ij.symm,dj] at h
  linarith [ub G.eout G.U j]

theorem sealed_interior_unique_sides {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k) (ba : t j<t i) (cb : t k<t j)
    (sealed : t i+t j=1) (G : SealedInteriorConfig b t f T i j k) :
    G.U.a i ≠ t k ∧ G.U.a j ≠ t k := by
  obtain ⟨ex,le,strict⟩ := sealed_interior_ab_constraints b t f T side shape cov dis per corn res i j k ij ik jk ba cb sealed G
  obtain ⟨pi,pj,pk,pw⟩ := G.Pcoords
  obtain ⟨qi,qj,qk,qw⟩ := G.Qcoords
  have distinct {u v} (ne : u≠v) (U : UpTriangle b (T u)) (V : UpTriangle b (T v)) : U.g≠V.g := by
    intro eq
    obtain ⟨w,hw⟩ := U.translate_of_equal_width V eq
    exact per u v ne w hw
  let C := (UpTriangle.corner b j (t j) (corn j).1).castSet (corn j).2.2.symm
  have cwidth : C.g=t j := UpTriangle.castSet_g ..
  have qsmall : G.Q.g<t j := by
    have vmem : G.Q.v i ∈ T G.q := (Set.ext_iff.mp G.Q.hull _).mpr (subset_convexHull ℝ _ (mem_range_self i))
    have hm : G.Q.v i ∈ clipped b t := res ▸ mem_iUnion.mpr ⟨⟨G.q,G.qout⟩,vmem⟩
    have hh := (hm i).2
    simp [G.Q.coords,qi] at hh
    have ne := distinct (u:=G.q) (v:=f j) (fun h => G.qout ⟨j,h.symm⟩) G.Q C
    rw [cwidth] at ne
    exact lt_of_le_of_ne (by linarith) ne
  have er := distinct (Ne.symm G.pe) G.U G.P
  have es := distinct (Ne.symm G.qe) G.U G.Q
  refine ⟨fun h => er (by linarith),?_⟩
  intro ey
  rcases lt_or_eq_of_le le with lt|eq
  · exact es (by linarith [strict lt])
  · have sm := G.U.sum_lower
    have univ : (Finset.univ : Finset (Fin 3))={i,j,k} := by
      ext v; simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]; omega
    rw [univ] at sm
    simp [ij,ik,jk] at sm
    linarith

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- The junction on a filled outer side forces an interior upright. Its farthest
vertex reaches the side of the larger corner tile. The inverted tile below it
has a vertex at the junction. -/
theorem sealed_interior_witness {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (sat : t i+t j=1) (ba : t j<t i) (gik : t i+t k<1) :
    ∃ (d v : Fin n) (D : DownTriangle b (T d)) (V : UpTriangle b (T v)),
      D.a i=t j ∧ D.a j=t i ∧ D.a k=D.g ∧ V.a k=D.g ∧ V.a i+V.g=t j ∧
      V.a j=t i-D.g ∧ (∀ l, 0<V.a l) := by
  classical
  obtain ⟨d,hnd,hit⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis corn i j ij
  have ori (v) := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2 v
  obtain ⟨D⟩ := (ori d).resolve_left hnd
  have sub : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion T _
  obtain ⟨dk,cap⟩ := D.boundary_caps sub hit (by simp [cut_coord,ik.symm,jk.symm] : b.coord k (cutPoint b t i j)=0)
  have di : D.a i=t j := by have := cap i ik; simp [cut_coord,ij] at this; linarith
  have dj : D.a j=t i := by simpa [cut_coord,ij.symm] using cap j jk
  have le : D.g≤t j := di ▸ D.width_le_cap sub i
  have cover := down_edge_covered shape cov dis ori D ik.symm jk.symm ij
  obtain ⟨v,hv⟩ := mem_iUnion.mp (cover (right_mem_segment ..))
  obtain ⟨V,hk⟩ := v.property
  have vk : V.a k=D.g := by linarith
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have ca (l r) : (C l).a r=(1-t l)*(if r=l then 1 else 0) := UpTriangle.castSet_a ..
  have out : v.val∉range f := by
    rintro ⟨l,eq⟩
    have h := V.lower_unique ((C l).castSet (congrArg T eq)) k
    rw [UpTriangle.castSet_a,ca] at h
    by_cases kl : k=l
    · subst l; simp at h; linarith
    · simp [kl] at h; linarith [D.pos]
  have clip := clipped_up_bounds res out V i
  have vi : V.a i+V.g=t j := by
    have h := V.upper_bound i _ hv
    simp [D.coords,ij,di] at h
    linarith
  have vs := V.sum_lower
  rw [sum_at_three _ ij ik jk] at vs
  have vj : V.a j=t i-D.g := by linarith
  have ip : 0<V.a i := by
    apply lt_of_le_of_ne clip.1
    intro eq
    have width : V.g=(C j).g := by rw [show (C j).g=t j from UpTriangle.castSet_g ..]; linarith
    obtain ⟨w,hw⟩ := V.translate_of_equal_width (C j) width
    exact per _ _ (fun h => out ⟨j,h.symm⟩) w hw
  refine ⟨d,v.val,D,V,di,dj,by linarith,vk,vi,vj,?_⟩
  intro l
  have hs : l=i ∨ l=j ∨ l=k := by omega
  rcases hs with rfl|rfl|rfl
  · exact ip
  · linarith
  · linarith [D.pos]
end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

structure SealedSevenOwners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (f : Fin 3 ↪ Fin n)
    (T : Fin n → Set Plane) (i j : Fin 3) where
  p : Fin n
  q : Fin n
  r : Fin n
  e : Fin n
  P : UpTriangle b (T p)
  Q : UpTriangle b (T q)
  R : UpTriangle b (T r)
  E : UpTriangle b (T e)
  inward : ∀ l, 0<E.a l
  pout : p ∉ range f
  qout : q ∉ range f
  rout : r ∉ range f
  eout : e ∉ range f
  pq : p ≠ q
  pr : p ≠ r
  qr : q ≠ r
  pe : p ≠ e
  qe : q ≠ e
  re : r ≠ e
  pface : P.a j=0
  qface : Q.a i=0
  exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z∈range f ∨ z=p ∨ z=q ∨ z=r ∨ z=e

set_option maxHeartbeats 1200000 in
theorem sealed_seven_owners {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (gik : t i+t k<1) (gjk : t j+t k<1) (sat : t i+t j=1) (ba : t j<t i)
    (num : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=7) :
    ∃ G : SealedSevenOwners b f T i j, ∃ (d : Fin n) (D : DownTriangle b (T d)), D.a i=t j ∧ D.a j=t i ∧ D.a k=D.g ∧ G.E.a k=D.g ∧ G.E.a i+G.E.g=t j ∧ G.E.a j=t i-D.g := by
  classical
  obtain ⟨_,small,pair⟩ := corner_scales b T f t dis per corn
  have h0 (i) := (corn i).1
  have sub (z) : T z ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ z
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  obtain ⟨p,hp⟩ := gap_owner b t f T h0 small pair res ij.symm jk ik gik
  obtain ⟨q,hq⟩ := gap_owner b t f T h0 small pair res ij ik jk gjk
  obtain ⟨P⟩ := upright_of_contact b hL sides (shape _) (sub _) hp
  obtain ⟨Q⟩ := upright_of_contact b hL sides (shape _) (sub _) hq
  have zero {z : Fin n} {l : Fin 3} (V : UpTriangle b (T z)) (contact : FaceContact b (T z) l) : V.a l=0 := by
    obtain ⟨x,hx,_,_,hz,_,_⟩ := contact
    have ge := (V.mem_iff x).mp hx l
    obtain ⟨m,hm⟩ := exists_ne l
    have mem := sub z ((Set.ext_iff.mp V.hull _).mpr (subset_convexHull ℝ _ (mem_range_self m)))
    rw [b.convexHull_eq_nonneg_coord] at mem
    have le : 0≤V.a l := by simpa [V.coords,Ne.symm hm] using mem l
    linarith
  have pq : p.val ≠ q.val := by
    intro eq
    have se := contact_excludes_other_face b hL sides (shape p.val) (sub _)
      (fun l h => p.property ⟨l,(unique l _ h).symm⟩) ij.symm hp
    obtain ⟨x,hx,_,_,xz,_,_⟩ := hq
    exact se ⟨x,eq ▸ hx,xz⟩
  obtain ⟨d,e,D,E,hdi,hdj,hdk,hek,hei,hej,inward⟩ := sealed_interior_witness b t f T side shape cov dis per
    (fun l => ⟨(corn l).1,small l,(corn l).2.2⟩) res ij ik jk sat ba gik
  have eout : e ∉ range f := by
    rintro ⟨l,eq⟩
    obtain ⟨m,ml⟩ := exists_ne l
    let C := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
    have ew := E.lower_unique (C.castSet (congrArg T eq)) m
    rw [UpTriangle.castSet_a,show C.a m=(1-t l)*(if m=l then 1 else 0) from UpTriangle.castSet_a ..,if_neg ml,mul_zero] at ew
    linarith [inward m]
  have pe : p.val≠e := by
    intro h
    have eq := (P.castSet (congrArg T h)).lower_unique E j
    rw [UpTriangle.castSet_a,zero P hp] at eq
    linarith [inward j]
  have qe : q.val≠e := by
    intro h
    have eq := (Q.castSet (congrArg T h)).lower_unique E i
    rw [UpTriangle.castSet_a,zero Q hq] at eq
    linarith [inward i]
  let F := insert p.val (insert q.val (insert e (Finset.univ.image f)))
  let A := Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))
  have fcard : F.card=6 := by
    dsimp [F]
    rw [Finset.card_insert_of_notMem (by simpa [pq,pe] using p.property),
      Finset.card_insert_of_notMem (by simpa [qe] using q.property), Finset.card_insert_of_notMem (by simpa using eout), Finset.card_image_of_injective _ f.injective]
    decide
  have inc : F ⊆ A := by
    intro z hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hz with e|hz
    · exact e ▸ ⟨P⟩
    rcases Finset.mem_insert.mp hz with e|hz
    · exact e ▸ ⟨Q⟩
    rcases Finset.mem_insert.mp hz with h|hz
    · exact h ▸ ⟨E⟩
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hz
    rw [(corn l).2.2]
    exact ⟨UpTriangle.corner b l _ (h0 l)⟩
  have one : (A \ F).card=1 := by rw [Finset.card_sdiff_of_subset inc,fcard,show A.card=7 from num]
  obtain ⟨r,hr⟩ := Finset.card_eq_one.mp one
  have rmem : r ∈ A \ F := by rw [hr]; simp
  obtain ⟨ra,rf⟩ := Finset.mem_sdiff.mp rmem
  obtain ⟨R⟩ := (Finset.mem_filter.mp ra).2
  have rst : r≠p.val ∧ r≠q.val ∧ r≠e ∧ r∉range f := by simpa [F,not_or] using rf
  refine ⟨⟨p.val,q.val,r,e,P,Q,R,E,inward,p.property,q.property,rst.2.2.2,eout,pq,rst.1.symm,rst.2.1.symm,pe,qe,rst.2.2.1,
    zero P hp,zero Q hq,?_⟩,d,D,hdi,hdj,hdk,hek,hei,hej⟩
  intro z hu
  by_cases mem : z∈F
  · have := (show z=p.val ∨ z=q.val ∨ z=e ∨ z∈range f by simpa [F] using mem)
    rcases this with h|h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inl h
  · have zm : z∈A \ F := Finset.mem_sdiff.mpr (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ z) hu)) mem)
    rw [hr] at zm
    exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp zm))))

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

/-- Side ik has one gap owner; the two owners on jk are ordered from j toward k. -/
structure SealedSevenSplitConfig {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (i j k : Fin 3) where
  p : Fin n
  q : Fin n
  r : Fin n
  e : Fin n
  p_out : p∉range f
  q_out : q∉range f
  r_out : r∉range f
  e_out : e∉range f
  pq : p≠q
  pr : p≠r
  qr : q≠r
  pe : p≠e
  qe : q≠e
  re : r≠e
  P : UpTriangle b (T p)
  Q : UpTriangle b (T q)
  R : UpTriangle b (T r)
  E : UpTriangle b (T e)
  inward : ∀ l, 0<E.a l
  p_base : P.a k=t i
  p_side : P.a j=0
  p_width : P.g=1-t i-t k
  q_base : Q.a k=t j
  q_side : Q.a i=0
  r_base : R.a k=t j+Q.g
  r_side : R.a i=0
  r_end : R.a k+R.g=1-t k
  exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z∈range f ∨ z=p ∨ z=q ∨ z=r ∨ z=e

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

structure SealedTwoInteriorConfig {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (i j k : Fin 3) where
  p : Fin n
  q : Fin n
  e : Fin n
  r : Fin n
  P : UpTriangle b (T p)
  Q : UpTriangle b (T q)
  U : UpTriangle b (T e)
  R : UpTriangle b (T r)
  pout : p ∉ range f
  qout : q ∉ range f
  eout : e ∉ range f
  rout : r ∉ range f
  pq : p ≠ q
  pe : p ≠ e
  qe : q ≠ e
  pr : p ≠ r
  qr : q ≠ r
  er : e ≠ r
  Pcoords : P.a i=t k ∧ P.a j=0 ∧ P.a k=t i ∧ P.g=1-t i-t k
  Qcoords : Q.a i=0 ∧ Q.a j=t k ∧ Q.a k=t j ∧ Q.g=1-t j-t k
  inward : ∀ l, 0 < U.a l
  rinward : ∀ l, 0 < R.a l
  witness : ∃ (d : Fin n) (D : DownTriangle b (T d)), D.a i=t j ∧ D.a j=t i ∧ D.a k=D.g ∧ U.a k=D.g ∧ U.a i+U.g=t j ∧ U.a j=t i-D.g
  exhaust : ∀ v, Nonempty (UpTriangle b (T v)) → v∈range f ∨ v=p ∨ v=q ∨ v=e ∨ v=r

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

theorem seven_two_boundary_intervals {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (G : SealedSevenOwners b f T i j)
    (dis : ∀ x y, x≠y → Disjoint (interior (T x)) (interior (T y)))
    (clip : ∀ v, v∉range f → ∀ U : UpTriangle b (T v), ∀ l, 0≤U.a l ∧ U.a l+U.g≤1-t l)
    (rside : G.R.a i=0) (pwidth : G.P.g=1-t i-t k) (split : G.Q.g+G.R.g=1-t j-t k) :
    Nonempty (SealedSevenSplitConfig b t f T i j k) := by
  have pc := boundary_interval_geometry G.P ij.symm jk ik (clip _ G.pout _) G.pface
  have qc := boundary_interval_geometry G.Q ij ik jk (clip _ G.qout _) G.qface
  have rc := boundary_interval_geometry G.R ij ik jk (clip _ G.rout _) rside
  have ap := lower_max_sum G.Q G.R (dis _ _ G.qr)
  rw [sum_at_three _ ij ik jk,G.qface,rside,max_self,zero_add,qc.2.2,rc.2.2] at ap
  rcases boundary_split_numeric qc.1 rc.1 qc.2.1 rc.2.1 G.Q.pos G.R.pos (by linarith : G.Q.g+G.R.g=(1-t k)-t j) ap with s|s
  · exact ⟨⟨G.p,G.q,G.r,G.e,G.pout,G.qout,G.rout,G.eout,G.pq,G.pr,G.qr,G.pe,G.qe,G.re,G.P,G.Q,G.R,G.E,G.inward,
      by linarith [pc.1,pc.2.1],G.pface,pwidth,s.1,G.qface,s.2.1,rside,s.2.2,G.exhaust⟩⟩
  · refine ⟨⟨G.p,G.r,G.q,G.e,G.pout,G.rout,G.qout,G.eout,G.pr,G.pq,G.qr.symm,G.pe,G.re,G.qe,G.P,G.R,G.Q,G.E,G.inward,
      by linarith [pc.1,pc.2.1],G.pface,pwidth,s.1,rside,s.2.1,G.qface,s.2.2,?_⟩⟩
    intro z hz
    have hh := G.exhaust z hz
    clear * - hh
    tauto

def SealedSevenOwners.swap {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {i j : Fin 3} (G : SealedSevenOwners b f T i j) :
    SealedSevenOwners b f T j i where
  p := G.q
  q := G.p
  r := G.r
  e := G.e
  P := G.Q
  Q := G.P
  R := G.R
  E := G.E
  inward := G.inward
  pout := G.qout
  qout := G.pout
  rout := G.rout
  eout := G.eout
  pq := G.pq.symm
  pr := G.qr
  qr := G.pr
  pe := G.qe
  qe := G.pe
  re := G.re
  pface := G.qface
  qface := G.pface
  exhaust := by
    intro z h
    have hh := G.exhaust z h
    clear * - hh
    tauto

theorem classify_sealed_seven {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (G : SealedSevenOwners b f T i j)
    (dis : ∀ x y, x≠y → Disjoint (interior (T x)) (interior (T y)))
    (clip : ∀ v, v∉range f → ∀ U : UpTriangle b (T v), ∀ l, 0≤U.a l ∧ U.a l+U.g≤1-t l)
    (h0 : ∀ l,0<t l) (sat : t i+t j=1)
    (witness : ∃ (d : Fin n) (D : DownTriangle b (T d)), D.a i=t j ∧ D.a j=t i ∧ D.a k=D.g ∧ G.E.a k=D.g ∧ G.E.a i+G.E.g=t j ∧ G.E.a j=t i-D.g)
    (bal : ∀ a c d : Fin 3, a≠c → a≠d → c≠d →
      (if G.P.a a=0 then G.P.g else 0)+(if G.Q.a a=0 then G.Q.g else 0)+
      (if G.R.a a=0 then G.R.g else 0)=1-t c-t d) :
    Nonempty (SealedTwoInteriorConfig b t f T i j k) ∨ Nonempty (SealedSevenSplitConfig b t f T i j k) ∨
      Nonempty (SealedSevenSplitConfig b t f T j i k) := by
  classical
  have pc := boundary_interval_geometry G.P ij.symm jk ik (clip _ G.pout _) G.pface
  have qc := boundary_interval_geometry G.Q ij ik jk (clip _ G.qout _) G.qface
  have posP : G.P.a i≠0 := by linarith [pc.2.1, pc.2.2,h0 k]
  have posQ : G.Q.a j≠0 := by linarith [qc.2.1, qc.2.2,h0 k]
  have bi := bal i j k ij ik jk
  have bj := bal j i k ij.symm jk ik
  simp only [if_neg posP,G.qface,if_true,zero_add] at bi
  simp only [G.pface,if_true,if_neg posQ,add_zero] at bj
  have rr := G.R.sum_lower
  rw [sum_at_three _ ij ik jk] at rr
  have rk : 0<G.R.a k := by linarith [(clip _ G.rout G.R i).2,(clip _ G.rout G.R j).2,G.R.pos]
  by_cases ri : G.R.a i=0
  · have rj : G.R.a j≠0 := by linarith [(clip _ G.rout G.R k).2,h0 k]
    simp only [if_pos ri] at bi
    simp only [if_neg rj,add_zero] at bj
    exact Or.inr (Or.inl (seven_two_boundary_intervals ij ik jk G dis clip ri bj bi))
  by_cases rj : G.R.a j=0
  · simp only [if_neg ri,add_zero] at bi
    simp only [if_pos rj] at bj
    exact Or.inr (Or.inr (seven_two_boundary_intervals ij.symm jk ik G.swap dis clip rj bi bj))
  simp only [if_neg ri,add_zero] at bi
  simp only [if_neg rj,add_zero] at bj
  have ri' (l) : 0<G.R.a l := by
    have hs : l=i ∨ l=j ∨ l=k := by omega
    rcases hs with rfl|rfl|rfl
    · exact lt_of_le_of_ne (clip _ G.rout G.R l).1 (Ne.symm ri)
    · exact lt_of_le_of_ne (clip _ G.rout G.R l).1 (Ne.symm rj)
    · exact rk
  refine Or.inl ⟨⟨G.p,G.q,G.e,G.r,G.P,G.Q,G.E,G.R,G.pout,G.qout,G.eout,G.rout,G.pq,G.pe,G.qe,G.pr,G.qr,G.re.symm,
    ⟨by linarith [pc.1,pc.2.1,pc.2.2],G.pface,by linarith [pc.1,pc.2.1],bj⟩,
    ⟨G.qface,by linarith [qc.1,qc.2.1,qc.2.2],by linarith [qc.1,qc.2.1],bi⟩,G.inward,ri',witness,?_⟩⟩
  intro z hz
  have hh := G.exhaust z hz
  clear * - hh
  tauto
end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem normalized_sealed_seven {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ j, T j)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (corn : ∀ i, 0<t i ∧ t i≤1 ∧ T (f i) = homothety (b i) (t i) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i ∈ T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (gik : t i+t k<1) (gjk : t j+t k<1) (sat : t i+t j=1) (ba : t j<t i)
    (num : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=7) :
    Nonempty (SealedTwoInteriorConfig b t f T i j k) ∨
    Nonempty (SealedSevenSplitConfig b t f T i j k) ∨ Nonempty (SealedSevenSplitConfig b t f T j i k) := by
  obtain ⟨G,witness⟩ := sealed_seven_owners b t f T side shape cov dis per corn unique hL sides ij ik jk gik gjk sat ba num
  obtain ⟨_,small,pair⟩ := corner_scales b T f t dis per corn
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  apply classify_sealed_seven ij ik jk G dis (fun _ out V l => clipped_up_bounds res out V l) (fun i => (corn i).1) sat witness
  intro a c d ac ad cd
  have H := boundary_seven_balance b t f T shape cov dis corn small G.P G.Q G.R G.E G.pout G.qout G.rout G.eout
    G.pq G.pr G.qr G.pe G.qe G.re G.exhaust ac ad cd
  simpa [(G.inward a).ne'] using H

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

theorem unique_caps_on_levels {m : ℕ} {D : Type*} [Fintype D]
    (card : Fintype.card D=m) {levels : Fin m → ℝ} (inj : Function.Injective levels)
    (v : D → ℝ) (hit : ∀ r,∃ d,v d=levels r) :
    ∃ g : Fin m ≃ D, (∀ r,v (g r)=levels r) ∧ ∀ r d,v d=levels r → d=g r := by
  classical
  choose g hg using hit
  have gi : Function.Injective g := fun r s h => inj ((hg r).symm.trans ((congrArg v h).trans (hg s)))
  have gs := (Fintype.bijective_iff_injective_and_card g).2 ⟨gi,by simpa using card.symm⟩
  refine ⟨Equiv.ofBijective g gs,hg,?_⟩
  intro r d dh
  obtain ⟨s,rfl⟩ := gs.2 d
  exact congrArg g (inj ((hg s).symm.trans dh))

theorem two_up_one_down {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) {T : Fin n → Set Plane}
    {s : Fin n → ℝ} (shape : ∀ v,IsEquilateralTriangle (s v) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b)) (dis : ∀ u v,u≠v → Disjoint (interior (T u)) (interior (T v)))
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    {k : Fin 3} {h : ℝ} (hp : 0<h) {p q : Fin n} (pq : p≠q) (P : UpTriangle b (T p)) (Q : UpTriangle b (T q))
    (pk : P.a k=h) (qk : Q.a k=h) (ups : ∀ z (U : UpTriangle b (T z)),U.a k=h → z=p ∨ z=q)
    (d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}) (dk : (D d).a k=h)
    (alone : ∀ e, (D e).a k=h → e=d) : P.g+Q.g=(D d).g := by
  classical
  let tile (v : Fin n) : OrientedTile b (T v) :=
    if h : Nonempty (UpTriangle b (T v)) then Sum.inl h.some else Sum.inr (D ⟨v,h⟩)
  let val (v : Fin n) := if (tile v).level k=h then (tile v).signedWidth else 0
  have total : ∑ v,val v=0 := by simpa [val,OrientedTile.signedWidth,hp.ne'] using signed_edge_balance b shape cov dis tile k h
  have u {z : Fin n} (U : UpTriangle b (T z)) : val z=if U.a k=h then U.g else 0 := by
    have hu : Nonempty (UpTriangle b (T z)) := ⟨U⟩
    let V := hu.some
    have ha : V.a=U.a := funext (V.lower_unique U)
    have hg : V.g=U.g := by linarith [V.sum_lower,ha ▸ U.sum_lower]
    dsimp only [val]
    rw [show tile z=Sum.inl V by simp [tile,hu,V]]
    change (if V.a k=h then V.g else 0)=_
    rw [ha,hg]
  have dn (e : {z : Fin n // ¬Nonempty (UpTriangle b (T z))}) : val e.val=if (D e).a k=h then -(D e).g else 0 := by
    dsimp only [val]
    rw [show tile e.val=Sum.inr (D e) by simp [tile,e.property]]
    rfl
  have pd : p≠d.val := fun eq => d.property (eq ▸ (show Nonempty (UpTriangle b (T p)) from ⟨P⟩))
  have qd : q≠d.val := fun eq => d.property (eq ▸ (show Nonempty (UpTriangle b (T q)) from ⟨Q⟩))
  have eq : ∑ z ∈ ({p,q,d.val} : Finset (Fin n)),val z=∑ z,val z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ zout
    by_cases hu : Nonempty (UpTriangle b (T z))
    · rw [u hu.some,if_neg]
      intro hh
      rcases ups z hu.some hh with hh|hh <;> exact zout (by simp [hh])
    · let e : {z : Fin n // ¬Nonempty (UpTriangle b (T z))} := ⟨z,hu⟩
      rw [show val z=val e.val from rfl,dn,if_neg]
      exact fun hh => zout (by simp [show z=d.val from congrArg Subtype.val (alone e hh)])
  simp [pq,pd,qd,u P,u Q,pk,qk,dn d,dk,total] at eq
  linarith

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem full_side_on_affine_face {s : ℝ} {T : Set Plane} (hT : IsEquilateralTriangle s T)
    (f : Plane →ᵃ[ℝ] ℝ) (hn : ∀ p ∈ T, 0 ≤ f p) {x y : Plane}
    (hx : x ∈ T) (hy : y ∈ T) (hfx : f x = 0) (hfy : f y = 0) (hxy : x ≠ y) :
    ∃ A ∈ T, ∃ B ∈ T, f A = 0 ∧ f B = 0 ∧ dist A B = s := by
  obtain ⟨hs,P,Q,R,hPQ,hQR,hRP,rfl⟩ := hT
  let w : Fin 3 → Plane := ![P,Q,R]
  have hr : range w = {P,Q,R} := by
    simp only [w, Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq]
  rw [←hr] at hn hx hy ⊢
  have hv (j : Fin 3) := subset_convexHull ℝ (range w) (mem_range_self j)
  obtain ⟨j,k,hjk,hj,hk⟩ := TriangleLower.two_generators_on_face f w (fun n => hn _ (hv n)) hx hy hfx hfy hxy
  refine ⟨w j,hv j,w k,hv k,hj,hk,?_⟩
  have ac : dist P R = s := (dist_comm _ _).trans hRP
  fin_cases j <;> fin_cases k <;> simp_all [w,dist_comm] <;> exact ac

theorem UpperContact.full_side {b : AffineBasis (Fin 3) ℝ Plane} {k : Fin 3} {T : Set Plane}
    {h s : ℝ} (hc : UpperContact b k T h) (hT : IsEquilateralTriangle s T) :
    ∃ A ∈ T, ∃ B ∈ T, b.coord k A = h ∧ b.coord k B = h ∧ dist A B = s := by
  obtain ⟨x,hx,y,hy,hxy,cx,cy⟩ := hc.2
  let f := AffineMap.const ℝ Plane h - b.coord k
  have hf (x : Plane) : f x = h-b.coord k x := rfl
  obtain ⟨A,hA,B,hB,zA,zB,hd⟩ := full_side_on_affine_face hT f
    (fun q hq => by rw [hf]; exact sub_nonneg.mpr (hc.1 q hq))
    hx hy (by rw [hf,cx,sub_self]) (by rw [hf,cy,sub_self]) hxy
  rw [hf] at zA zB
  exact ⟨A,hA,B,hB,by linarith,by linarith,hd⟩

theorem reflect_of_equal_faces {b : AffineBasis (Fin 3) ℝ Plane} {k : Fin 3} {S T : Set Plane}
    {h s t : ℝ} (hS : IsEquilateralTriangle s S) (hT : IsEquilateralTriangle t T)
    (hc : UpperContact b k T h) (hl : ∀ p ∈ S, h ≤ b.coord k p) (hne : S ≠ T)
    (eq : S ∩ {p | b.coord k p=h} = T ∩ {p | b.coord k p=h}) :
    s=t ∧ ∃ A ∈ S ∩ T, ∃ B ∈ S ∩ T,
      b.coord k A=h ∧ b.coord k B=h ∧ dist A B=s ∧ T=(fun x => A+B-x) '' S := by
  obtain ⟨A,hA,B,hB,ca,cb,hab⟩ := hc.full_side hT
  have into {p} (hp : p ∈ T) (he : b.coord k p=h) : p ∈ S :=
    (show p ∈ S ∩ {p | b.coord k p=h} by rw [eq]; exact ⟨hp,he⟩).1
  have ia := into hA ca
  have ib := into hB cb
  have ab : A ≠ B := dist_pos.mp (hab ▸ hT.1)
  let f := b.coord k - AffineMap.const ℝ Plane h
  have hf (q : Plane) : f q = b.coord k q - h := rfl
  obtain ⟨C,hC,D,hD,zC,zD,hcd⟩ := full_side_on_affine_face hS f
    (fun q hq => by rw [hf]; exact sub_nonneg.mpr (hl q hq)) ia ib
    (by rw [hf,ca,sub_self]) (by rw [hf,cb,sub_self]) ab
  have out {q} (hq : q ∈ S) (he : f q=0) : q ∈ T :=
    (show q ∈ T ∩ {p | b.coord k p=h} by rw [←eq]; exact ⟨hq,sub_eq_zero.mp he⟩).1
  have bound {l : ℝ} {X : Set Plane} (ht : IsEquilateralTriangle l X) {p q : Plane}
      (hp : p ∈ X) (hq : q ∈ X) : dist p q ≤ l := by
    obtain ⟨hl,p',q',r',a,d,c,rfl⟩ := ht
    exact dist_le_side hl.le a d c hp hq
  have hst : s=t := le_antisymm (hcd ▸ bound hT (out hC zC) (out hD zD)) (hab ▸ bound hS ia ib)
  rw [←hst] at hT hab
  exact ⟨hst,A,⟨ia,hA⟩,B,⟨ib,hB⟩,ca,cb,hab,full_edge_reflection hS hT hne ⟨ia,hA⟩ ⟨ib,hB⟩ hab⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

/-- Three different base heights force a unique reflected neighbor at each height.
A reflected neighbor that touches the outer side must have width equal to its base height. -/
theorem three_levels_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (k : Fin 3)
    (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ j, IsEquilateralTriangle (side j : ℝ) (T j))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (hc : Fintype.card {j : Fin n // ¬ Nonempty (UpTriangle b (T j))}=3)
    (touch : ∃ d : {j : Fin n // ¬ Nonempty (UpTriangle b (T j))}, FaceTouch b (T d.val) k)
    (z : Fin 3 → Fin n) (W : ∀ r, UpTriangle b (T (z r)))
    (h01 : ∀ r, 0 < (W r).a k ∧ (W r).a k < 1)
    (inj : Function.Injective (fun r => (W r).a k))
    (uniqueUp : ∀ r j (V : UpTriangle b (T j)), V.a k=(W r).a k → j=z r)
    (neq : ∀ r, (W r).a k ≠ (W r).g) : False := by
  classical
  let D := {j : Fin n // ¬ Nonempty (UpTriangle b (T j))}
  let level (r : Fin 3) := (W r).a k
  obtain ⟨e,he⟩ := upperContact_three_levels (D:=D) hc
    (T:=fun d => T d.val) (level:=level) inj
    (fun r => up_opposite_exists b T side shape cov dis (W r) (h01 r).1)
  obtain ⟨d,ht⟩ := touch
  obtain ⟨r,rfl⟩ := e.surjective d
  have hasU (j : Fin n) (hn : ¬ Nonempty (UpTriangle b (T j))) :
      ∃ h, UpperContact b k (T j) h := by
    obtain ⟨w,hw⟩ := e.surjective (⟨j,hn⟩ : D)
    have jv : (e w).val=j := congrArg Subtype.val hw
    exact ⟨level w, jv ▸ he w⟩
  have unU (j : Fin n) (hn : ¬ Nonempty (UpTriangle b (T j)))
      (c : UpperContact b k (T j) (level r)) : j=(e r).val := by
    obtain ⟨w,hw⟩ := e.surjective (⟨j,hn⟩ : D)
    have jv : (e w).val=j := congrArg Subtype.val hw
    have wr : w=r := inj (upperContact_unique (jv ▸ he w) c)
    exact jv.symm.trans (congrArg (fun x => (e x).val) wr)
  have eq := match_upright_level b k (h01 r).1 (h01 r).2 shape cov dis
    (z r) (e r).val (W r) rfl (he r) (uniqueUp r) hasU unU
  have ne : T (z r) ≠ T (e r).val := fun h => (e r).property ((congrArg (fun S => Nonempty (UpTriangle b S)) h).mp ⟨W r⟩)
  obtain ⟨_,A,_,B,_,hA,hB,_,ref⟩ := reflect_of_equal_faces (shape (z r)) (shape (e r).val)
    (he r) (fun x hx => ((W r).mem_iff x).mp hx k) ne eq
  exact neq r (level_eq_width_of_reflected_touch (W r) k hA hB ref
    (cov ▸ subset_iUnion _ (e r).val) ht)

/-- Every outer side contains an endpoint of a corner cut and therefore meets a non-upright tile. -/
theorem nonup_touches_face {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (T : Fin n → Set Plane) (f : Fin 3 ↪ Fin n) (closed : ∀ j, IsClosed (T j))
    (cov : (⋃ j, T j) = convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (corn : ∀ i, 0<t i ∧ t i<1 ∧ T (f i)=homothety (b i) (t i) '' convexHull ℝ (range b))
    (k : Fin 3) : ∃ d : {j : Fin n // ¬ Nonempty (UpTriangle b (T j))}, FaceTouch b (T d.val) k := by
  obtain ⟨i,j,hki,hkj,hij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
  obtain ⟨d,hd,hm⟩ := cutPoint_in_nonup b t T f closed cov dis corn i j hij
  exact ⟨⟨d,hd⟩,_,hm,by simp [cut_coord,hki,hkj]⟩

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

theorem cap_formula_at_single {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n → Set Plane}
    {s : Fin n → ℝ} (shape : ∀ v, IsEquilateralTriangle (s v) (T v)) (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    {k : Fin 3} {u : Fin n} (U : UpTriangle b (T u)) (pos : 0<U.a k) (small : U.a k<1)
    (d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}) (cap : (D d).a k=U.a k)
    (uniq : ∀ v (V : UpTriangle b (T v)),V.a k=U.a k → v=u)
    (alone : ∀ e, (D e).a k=U.a k → e=d) {l : Fin 3} (lk : l≠k) : (D d).a l=U.a l+U.g := by
  have matched : T u ∩ {x | b.coord k x=U.a k} = T d.val ∩ {x | b.coord k x=U.a k} := by
    apply match_upright_level b k pos small shape cov dis _ _ U rfl (cap ▸ (D d).capContact k) uniq
    · intro j nu; exact ⟨_,(D ⟨j,nu⟩).capContact k⟩
    · intro j nu ce
      let e : {d : Fin n // ¬Nonempty (UpTriangle b (T d))} := ⟨j,nu⟩
      exact congrArg Subtype.val (alone e (upperContact_unique ((D e).capContact k) ce))
  exact (base_widths U (D d) lk cap.symm matched).2.symm
end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

set_option maxHeartbeats 1600000 in
theorem sealed_split_row_data {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {side : Fin n → ℕ}
    (shape : ∀ z,IsEquilateralTriangle (side z : ℝ) (T z)) (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ x y,x≠y → Disjoint (interior (T x)) (interior (T y)))
    (per : ∀ x y,x≠y → ∀ w : Plane,T y≠(fun x=>x+w) '' T x)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (inj : Function.Injective t) (gik : t i+t k<1) (gjk : t j+t k<1)
    (G : SealedSevenSplitConfig b t f T i j k) (card : Fintype.card {v : Fin n // ¬Nonempty (UpTriangle b (T v))}=4)
    (D : ∀ d : {v : Fin n // ¬Nonempty (UpTriangle b (T v))},DownTriangle b (T d.val)) :
    ∃ (g : Fin 4 ≃ {v : Fin n // ¬Nonempty (UpTriangle b (T v))})
      (z : Fin 4 → Fin n) (U : ∀ r,UpTriangle b (T (z r))),
      z=![f k,G.p,G.q,G.r] ∧ (∀ r,(U r).a k=(![1-t k,t i,t j,t j+G.Q.g] : Fin 4→ℝ) r) ∧
      (∀ r, (D (g r)).a k=(U r).a k) ∧
      (∀ r,∀ e,(D e).a k=(U r).a k → e=g r) ∧
      (∀ r v (V : UpTriangle b (T v)), V.a k=(U r).a k → v=z r ∨ v=G.e) ∧
      (∀ r l,l≠k → G.E.a k≠(U r).a k → (D (g r)).a l=(U r).a l+(U r).g) := by
  classical
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have ca (l r) : (C l).a r=(1-t l)*(if r=l then 1 else 0) := UpTriangle.castSet_a ..
  let z : Fin 4 → Fin n := ![f k,G.p,G.q,G.r]
  let U : ∀ r : Fin 4,UpTriangle b (T (z r)) := Fin.cases (C k)
    (Fin.cases G.P (Fin.cases G.Q (Fin.cases G.R (fun v => Fin.elim0 v))))
  let H : Fin 4 → ℝ := ![1-t k,t i,t j,t j+G.Q.g]
  have levels (r : Fin 4) : (U r).a k=H r := by
    fin_cases r
    · change (C k).a k=1-t k
      simpa using ca k k
    · exact G.p_base
    · exact G.q_base
    · exact G.r_base
  have last : t j+G.Q.g<1-t k := by linarith [G.r_base,G.r_end,G.R.pos]
  have ne : t i ≠ t j+G.Q.g := by
    intro h
    have e : G.P.g=G.R.g := by linarith [G.r_base,G.r_end,G.p_width]
    obtain ⟨w,hw⟩ := G.P.translate_of_equal_width G.R e
    exact per _ _ G.pr w hw
  have hi : Function.Injective H := by
    intro r s h
    have tn := inj.ne ij
    fin_cases r <;> fin_cases s <;> first | rfl | (exfalso; simp [H] at h; grind [G.Q.pos])
  have pos (r : Fin 4) : 0<H r ∧ H r<1 := by
    fin_cases r <;> simp [H] <;> constructor <;> linarith [(corn i).1,(corn j).1,(corn k).1,(corn k).2.1,G.Q.pos]
  have hit (r : Fin 4) : ∃ d, (D d).a k=H r := by
    obtain ⟨d,hd⟩ := up_opposite_exists b T side shape cov dis (U r) (by rw [levels]; exact (pos r).1)
    exact ⟨d,(upperContact_unique ((D d).capContact k) hd).trans (levels r)⟩
  obtain ⟨g,caps,alone⟩ := unique_caps_on_levels card hi (fun d => (D d).a k) hit
  have only (r v) (V : UpTriangle b (T v)) (hv : V.a k=(U r).a k) : v=z r ∨ v=G.e := by
    rw [levels] at hv
    rcases G.exhaust v ⟨V⟩ with ⟨l,rfl⟩|rfl|rfl|rfl|eq
    · have h := V.lower_unique (C l) k
      rw [ca] at h
      by_cases eq : k=l
      · subst l; simp at h
        have r0 := hi (show H r=H 0 by simpa [H] using hv.symm.trans h)
        exact Or.inl (by subst r; rfl)
      · simp [eq] at h; linarith [(pos r).1]
    · have h := hi (show H r=H 1 from hv.symm.trans ((V.lower_unique G.P k).trans G.p_base))
      exact Or.inl (by subst r; rfl)
    · have h := hi (show H r=H 2 from hv.symm.trans ((V.lower_unique G.Q k).trans G.q_base))
      exact Or.inl (by subst r; rfl)
    · have h := hi (show H r=H 3 from hv.symm.trans ((V.lower_unique G.R k).trans G.r_base))
      exact Or.inl (by subst r; rfl)
    · exact Or.inr eq
  refine ⟨g,z,U,rfl,levels,fun r => (caps r).trans (levels r).symm,
    fun r e h => alone r e (h.trans (levels r)),only,?_⟩
  intro r l lk good
  apply cap_formula_at_single shape cov dis D (U r) (by rw [levels]; exact (pos r).1)
    (by rw [levels]; exact (pos r).2) (g r) ((caps r).trans (levels r).symm) _ (fun e h => alone r e (h.trans (levels r))) lk
  intro v V hv
  rcases only r v V hv with eq|rfl
  · exact eq
  · exact (good ((G.E.lower_unique V k).trans hv)).elim
end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem split_meeting_owner {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {side : Fin n → ℕ}
    (shape : ∀ v,IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v,u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v,u≠v → ∀ w : Plane,T v≠(fun x=>x+w) '' T u)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t=⋃ z : {z : Fin n // z∉range f},T z.val)
    {i j k hi lo : Fin 3} (lh : hi≠lo) (hk : hi≠k) (lk : lo≠k)
    (sat : t hi+t lo=1) (big : t lo<t hi) (gap : t hi+t k<1)
    (G : SealedSevenSplitConfig b t f T i j k)
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))},DownTriangle b (T d.val)) :
    ∃ d, (D d).a hi=t lo ∧ (D d).a k=(D d).g ∧ G.E.a k=(D d).g ∧
       G.E.a hi+G.E.g=t lo ∧ (D d).g≤t lo := by
  obtain ⟨d,v,B,V,bh,_,bk,vk,vh,_,vp⟩ := sealed_interior_witness b t f T side shape cov dis per corn res lh hk lk sat big gap
  have eq : v=G.e := by
    rcases G.exhaust v ⟨V⟩ with ⟨l,rfl⟩|rfl|rfl|rfl|e
    · let C := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
      obtain ⟨m,hm⟩ := exists_ne l
      have h := V.lower_unique C m
      have a : C.a m=(1-t l)*(if m=l then 1 else 0) := UpTriangle.castSet_a ..
      rw [a,if_neg hm,mul_zero] at h
      exact (ne_of_gt (vp m) h).elim
    · exact (ne_of_gt (vp j) ((V.lower_unique G.P j).trans G.p_side)).elim
    · exact (ne_of_gt (vp i) ((V.lower_unique G.Q i).trans G.q_side)).elim
    · exact (ne_of_gt (vp i) ((V.lower_unique G.R i).trans G.r_side)).elim
    · exact e
  subst v
  let e : {d : Fin n // ¬Nonempty (UpTriangle b (T d))} := ⟨d,B.not_upright⟩
  have upper (x) : (D e).a x=B.a x := upperContact_unique ((D e).capContact x) (B.capContact x)
  have low (x) := V.lower_unique G.E x
  have vs := V.sum_lower
  have ds := (D e).sum_upper
  simp_rw [upper] at ds
  simp_rw [low] at vs
  have widths : B.g=(D e).g := by linarith [B.sum_upper]
  have uw : V.g=G.E.g := by linarith [G.E.sum_lower]
  refine ⟨e,(upper hi).trans bh,(upper k).trans (bk.trans widths),(low k).symm.trans (vk.trans widths),?_,?_⟩
  · simpa only [low,uw] using vh
  · rw [←widths,←bh]
    exact B.width_le_cap (cov ▸ subset_iUnion T d) hi
end TriLower
end

section
open Set OMA.S_oeis_a290653 Classical
namespace TriLower

theorem split_row_projection {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane}
    {T : Fin n → Set Plane} {s : Fin n → ℕ} (shape : ∀ v,IsEquilateralTriangle (s v : ℝ) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b)) (dis : ∀ u v,u≠v → Disjoint (interior (T u)) (interior (T v)))
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))},DownTriangle b (T d.val))
    (g : Fin 4 ≃ {d : Fin n // ¬Nonempty (UpTriangle b (T d))})
    {e : Fin n} (E : UpTriangle b (T e)) (z : Fin 4 → Fin n) (U : ∀ r,UpTriangle b (T (z r)))
    {k hi : Fin 3} (hk : hi≠k) (eh : 0<E.a hi) (caps : ∀ r,(D (g r)).a k=(U r).a k)
    (alone : ∀ r d,(D d).a k=(U r).a k → d=g r)
    (only : ∀ r v (V : UpTriangle b (T v)),V.a k=(U r).a k → v=z r ∨ v=e)
    (refl : ∀ r l,l≠k → E.a k≠(U r).a k → (D (g r)).a l=(U r).a l+(U r).g)
    {h : ℝ} (r0 : Fin 4) (base : (U r0).a k=h) (least : ∀ r,r≠r0 → h<(U r).a k)
    (distinct : z r0≠e)
    (d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}) (dh : (D d).a hi=h)
    (dk : (D d).a k=(D d).g) (mu : E.a k=(D d).g) (reach : E.a hi+E.g=h) (le : (D d).g≤h) :
    E.a hi=(U r0).g ∧ (E.a hi=h ∨ ∃ r,r≠r0 ∧ E.a hi=(U r).a hi+(U r).g) := by
  obtain ⟨r,hr⟩ := g.surjective d
  have eq : r=r0 := by
    by_contra neq
    have c := caps r
    rw [hr,dk] at c
    linarith [least r neq]
  subst r
  have de : (D d).g=h := by have c := caps r0; rw [hr,dk,base] at c; exact c
  have width := two_up_one_down b shape cov dis D (by linarith [(D d).pos] : 0<h)
    distinct (U r0) E base (mu.trans de)
    (fun v V hv => only r0 v V (hv.trans base.symm)) d (dk.trans de)
    (fun v hv => (alone r0 v (hv.trans base.symm)).trans hr)
  refine ⟨by linarith,?_⟩
  obtain ⟨x,hx⟩ := up_opposite_exists b T s shape cov dis E eh
  have edge := upperContact_unique ((D x).capContact hi) hx
  obtain ⟨r,rfl⟩ := g.surjective x
  by_cases e0 : r=r0
  · subst r; exact Or.inl (edge.symm.trans (hr ▸ dh))
  · apply Or.inr
    refine ⟨r,e0,edge.symm.trans (refl r hi hk ?_)⟩
    linarith [least r e0]
end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem unequal_up_width {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n→Set Plane}
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u) {u v : Fin n} (uv : u≠v)
    (U : UpTriangle b (T u)) (V : UpTriangle b (T v)) : U.g≠V.g := by
  intro h
  obtain ⟨w,hw⟩ := U.translate_of_equal_width V h
  exact per u v uv w hw

private theorem unequal_corner_width {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3→ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n→Set Plane}
    (corn : ∀ l,0<t l ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    {v : Fin n} (out : v∉range f) (V : UpTriangle b (T v)) (l : Fin 3) : V.g ≠ t l := by
  let C := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.symm
  have w : C.g=t l := UpTriangle.castSet_g ..
  exact w ▸ unequal_up_width per (fun h => out ⟨l,h.symm⟩) V C

theorem sealed_split_big_i {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3→ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n→Set Plane} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (G : SealedSevenSplitConfig b t f T i j k)
    (corn : ∀ l,0<t l ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (sealed : t i+t j=1) (width : G.E.a i=G.Q.g)
    (opt : G.E.a i=t j ∨ G.E.a i=G.R.a i+G.R.g ∨ G.E.a i=G.P.a i+G.P.g ∨ G.E.a i=t k) : False := by
  have P := G.P.sum_lower
  rw [sum_at_three _ ij ik jk,G.p_side,G.p_base] at P
  have Qj := unequal_corner_width corn per G.q_out G.Q j
  have Qk := unequal_corner_width corn per G.q_out G.Q k
  have qr := unequal_up_width per G.qr G.Q G.R
  rcases opt with h|h|h|h
  · exact Qj (by linarith)
  · exact qr (by linarith [G.r_side])
  · exact Qj (by linarith)
  · exact Qk (by linarith)

theorem sealed_split_big_j {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3→ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n→Set Plane} {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (G : SealedSevenSplitConfig b t f T i j k)
    (corn : ∀ l,0<t l ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (sealed : t i+t j=1) (reach : G.E.a j+G.E.g=t i) (width : G.E.a j=G.P.g)
    (opt : G.E.a j=t i ∨ G.E.a j=G.Q.a j+G.Q.g ∨ G.E.a j=G.R.a j+G.R.g ∨ G.E.a j=t k) : False := by
  have Q := G.Q.sum_lower
  rw [sum_at_three _ ij ik jk,G.q_side,G.q_base] at Q
  have R := G.R.sum_lower
  rw [sum_at_three _ ij ik jk,G.r_side,G.r_base] at R
  have Pi := unequal_corner_width corn per G.p_out G.P i
  have Pk := unequal_corner_width corn per G.p_out G.P k
  have qe := unequal_up_width per G.qe G.Q G.E
  rcases opt with h|h|h|h
  · exact Pi (by linarith)
  · exact Pi (by linarith)
  · exact qe (by linarith)
  · exact Pk (by linarith)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

private theorem up_width_eq {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane} (U V : UpTriangle b T) : U.g=V.g := by
  have s := U.sum_lower
  simp_rw [U.lower_unique V] at s
  linarith [V.sum_lower]

set_option maxHeartbeats 1250000 in
theorem sealed_seven_one_interior_impossible {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} {side : Fin n → ℕ}
    (shape : ∀ v,IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v,u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v,u≠v → ∀ w : Plane,T v≠(fun x=>x+w) '' T u)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t=⋃ z : {z : Fin n // z∉range f},T z.val)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (inj : Function.Injective t) (sat : t i+t j=1) (gik : t i+t k<1) (gjk : t j+t k<1)
    (G : SealedSevenSplitConfig b t f T i j k) (card : Fintype.card {v : Fin n // ¬Nonempty (UpTriangle b (T v))}=4) : False := by
  classical
  have ori (v) := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2 v
  let D (v : {v : Fin n // ¬Nonempty (UpTriangle b (T v))}) := ((ori v.val).resolve_left v.property).some
  obtain ⟨g,z,U,zz,levels,caps,alone,only,refl⟩ := sealed_split_row_data shape cov dis per corn ij ik jk inj gik gjk G card D
  subst z
  let C := (UpTriangle.corner b k (t k) (corn k).1).castSet (corn k).2.2.symm
  have width0 : (U 0).g=t k := (up_width_eq (U 0) C).trans (UpTriangle.castSet_g ..)
  have edge0 (l) (lk : l≠k) : (U 0).a l+(U 0).g=t k := by
    have lc := (U 0).lower_unique C l
    have cc : C.a l=(1-t k)*(if l=k then 1 else 0) := UpTriangle.castSet_a ..
    simp [lc,cc,lk,width0]
  have H1 (l) : (U 1).a l+(U 1).g=G.P.a l+G.P.g := by rw [(U 1).lower_unique G.P, up_width_eq (U 1) G.P]
  have H2 (l) : (U 2).a l+(U 2).g=G.Q.a l+G.Q.g := by rw [(U 2).lower_unique G.Q, up_width_eq (U 2) G.Q]
  have H3 (l) : (U 3).a l+(U 3).g=G.R.a l+G.R.g := by rw [(U 3).lower_unique G.R, up_width_eq (U 3) G.R]
  have corn' (l) := And.intro (corn l).1 (corn l).2.2
  rcases lt_or_gt_of_ne (inj.ne ij) with big|big
  · obtain ⟨d,dh,dk,mu,reach,le⟩ := split_meeting_owner shape cov dis per corn res ij.symm jk ik
      (by linarith) big gjk G D
    have least (r : Fin 4) (ne : r≠1) : t i<(U r).a k := by
      rw [levels]; fin_cases r <;> simp_all <;> linarith [G.Q.pos]
    obtain ⟨eq,opts⟩ := split_row_projection shape cov dis D g G.E _ U jk (G.inward j) caps alone only refl
      1 (levels 1) least G.pe d dh dk mu reach le
    apply sealed_split_big_j ij ik jk G corn' per sat reach (eq.trans (up_width_eq (U 1) G.P))
    rcases opts with opt|⟨r,ne,opt⟩
    · exact Or.inl opt
    fin_cases r
    · exact Or.inr (Or.inr (Or.inr (opt.trans (edge0 j jk))))
    · exact (ne rfl).elim
    · exact Or.inr (Or.inl (opt.trans (H2 j)))
    · exact Or.inr (Or.inr (Or.inl (opt.trans (H3 j))))
  · obtain ⟨d,dh,dk,mu,reach,le⟩ := split_meeting_owner shape cov dis per corn res ij ik jk sat big gik G D
    have least (r : Fin 4) (ne : r≠2) : t j<(U r).a k := by
      rw [levels]; fin_cases r <;> simp_all <;> linarith [G.Q.pos]
    obtain ⟨eq,opts⟩ := split_row_projection shape cov dis D g G.E _ U ik (G.inward i) caps alone only refl
      2 (levels 2) least G.qe d dh dk mu reach le
    apply sealed_split_big_i ij ik jk G corn' per sat (eq.trans (up_width_eq (U 2) G.Q))
    rcases opts with opt|⟨r,ne,opt⟩
    · exact Or.inl opt
    fin_cases r
    · exact Or.inr (Or.inr (Or.inr (opt.trans (edge0 i ik))))
    · exact Or.inr (Or.inr (Or.inl (opt.trans (H1 i))))
    · exact (ne rfl).elim
    · exact Or.inr (Or.inl (opt.trans (H3 i)))

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem seven_four_level_balance {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3→ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v)) (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (corn : ∀ z, 0<t z ∧ T (f z)=homothety (b z) (t z) '' convexHull ℝ (range b))
    {i j k : Fin 3} (G : SealedTwoInteriorConfig b t f T i j k)
    (W : ∀ d : {v : Fin n // ¬Nonempty (UpTriangle b (T v))}, DownTriangle b (T d.val))
    (A B C H : {v : Fin n // ¬Nonempty (UpTriangle b (T v))})
    (ab : A≠B) (ac : A≠C) (ah : A≠H) (bc : B≠C) (bh : B≠H) (ch : C≠H)
    (all : ∀ d, d=A ∨ d=B ∨ d=C ∨ d=H) (l : Fin 3) (h : ℝ) (hp : 0<h) :
    let w (lev width : ℝ) := if lev=h then width else 0
    w (1-t l) (t l)+w (G.P.a l) G.P.g+w (G.Q.a l) G.Q.g+w (G.U.a l) G.U.g+w (G.R.a l) G.R.g =
      w ((W A).a l) (W A).g+w ((W B).a l) (W B).g+w ((W C).a l) (W C).g+w ((W H).a l) (W H).g := by
  classical
  let z (lev width : ℝ) := if lev=h then width else 0
  let tile (v : Fin n) : OrientedTile b (T v) :=
    if uv : Nonempty (UpTriangle b (T v)) then Sum.inl uv.some else Sum.inr (W ⟨v,uv⟩)
  let c (v : Fin n) := z ((tile v).level l) (tile v).signedWidth
  have total : ∑ v,c v=0 := by
    simpa [c,z,OrientedTile.signedWidth,hp.ne'] using signed_edge_balance b shape cov dis tile l h
  have up {v} (U : UpTriangle b (T v)) : c v=z (U.a l) U.g := by
    have yes : Nonempty (UpTriangle b (T v)) := ⟨U⟩
    let V := yes.some
    have va : V.a=U.a := funext (V.lower_unique U)
    have vw : V.g=U.g := by linarith [V.sum_lower,va ▸ U.sum_lower]
    change z ((tile v).level l) (tile v).signedWidth=_
    rw [show tile v = Sum.inl V by simp [tile,yes,V]]
    change z (V.a l) V.g=_
    rw [va,vw]
  have dn (d : {v : Fin n // ¬Nonempty (UpTriangle b (T v))}) : c d.val= -z ((W d).a l) (W d).g := by
    change z ((tile d.val).level l) (tile d.val).signedWidth=_
    rw [show tile d.val = Sum.inr (W d) by simp [tile,d.property]]
    change z ((W d).a l) (-(W d).g)=_
    by_cases H : (W d).a l=h <;> simp [z,H]
  have corner (a : Fin 3) : c (f a)=if a=l then z (1-t l) (t l) else 0 := by
    let X := (UpTriangle.corner b a (t a) (corn a).1).castSet (corn a).2.symm
    have ax : X.a l=(1-t a)*(if l=a then 1 else 0) := UpTriangle.castSet_a ..
    have wx : X.g=t a := UpTriangle.castSet_g ..
    rw [up X,ax,wx]
    by_cases e : a=l
    · simp [e]
    · simp [z,e,Ne.symm e,hp.ne]
  let F := insert G.p (insert G.q (insert G.e (insert G.r (Finset.univ.image f))))
  let N : Finset (Fin n) := {A.val,B.val,C.val,H.val}
  have uf (v) (uv : Nonempty (UpTriangle b (T v))) : v∈F := by
    rcases G.exhaust v uv with ⟨a,rfl⟩|rfl|rfl|rfl|rfl <;> simp [F]
  have fu (v) (hv : v∈F) : Nonempty (UpTriangle b (T v)) := by
    have hh : v=G.p ∨ v=G.q ∨ v=G.e ∨ v=G.r ∨ v∈range f := by simpa [F] using hv
    rcases hh with rfl|rfl|rfl|rfl|⟨a,rfl⟩
    · exact ⟨G.P⟩
    · exact ⟨G.Q⟩
    · exact ⟨G.U⟩
    · exact ⟨G.R⟩
    · rw [(corn a).2]; exact ⟨UpTriangle.corner b a _ (corn a).1⟩
  have sep : Disjoint F N := by
    apply Finset.disjoint_left.mpr
    intro v vf vn
    have hu := fu v vf
    have hh : v=A.val ∨ v=B.val ∨ v=C.val ∨ v=H.val := by simpa [N] using vn
    rcases hh with rfl|rfl|rfl|rfl <;> first | exact A.property hu | exact B.property hu | exact C.property hu | exact H.property hu
  have full : F∪N=Finset.univ := by
    ext v
    simp only [Finset.mem_univ,iff_true,Finset.mem_union]
    by_cases uv : Nonempty (UpTriangle b (T v))
    · exact Or.inl (uf v uv)
    · right
      have hh := all ⟨v,uv⟩
      simpa [N,Subtype.ext_iff] using hh
  rw [←full,Finset.sum_union sep] at total
  have sF : ∑ a∈F,c a=c G.p+(c G.q+(c G.e+(c G.r+z (1-t l) (t l)))) := by
    dsimp only [F]
    rw [Finset.sum_insert (by simpa [G.pq,G.pe,G.pr] using G.pout),Finset.sum_insert (by simpa [G.qe,G.qr] using G.qout),
      Finset.sum_insert (by simpa [G.er] using G.eout),Finset.sum_insert (by simpa using G.rout),
      Finset.sum_image (fun a _ b _ eq => f.injective eq)]
    simp [corner]
  have sN : ∑ a∈N,c a=c A.val+(c B.val+(c C.val+c H.val)) := by
    have vne {a e : {v : Fin n // ¬Nonempty (UpTriangle b (T v))}} (ne : a≠e) : a.val≠e.val := fun eq => ne (Subtype.ext eq)
    simp [N,vne ab,vne ac,vne ah,vne bc,vne bh,vne ch]
  rw [sF,sN,up G.P,up G.Q,up G.U,up G.R,dn A,dn B,dn C,dn H] at total
  change z _ _+z _ _+z _ _+z _ _+z _ _=z _ _+z _ _+z _ _+z _ _
  linarith only [total]

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

theorem sole_supplier_bounds_width {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane}
    {T : Fin n → Set Plane} {side : Fin n→ℕ} (shape : ∀ z, IsEquilateralTriangle (side z : ℝ) (T z))
    (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (ori : ∀ z, Nonempty (UpTriangle b (T z)) ∨ Nonempty (DownTriangle b (T z)))
    {v u : Fin n} (D : DownTriangle b (T v)) (U : UpTriangle b (T u)) (k : Fin 3)
    (only : ∀ z (V : UpTriangle b (T z)), V.a k=D.a k → z=u) : D.g≤U.g := by
  obtain ⟨i,j,ki,kj,ij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
  have cov := down_edge_covered shape cov dis ori D ki kj ij
  have incl {x} (h : x∈segment ℝ (D.v i) (D.v j)) : x∈T u := by
    obtain ⟨z,hz⟩ := mem_iUnion.mp (cov h)
    obtain ⟨V,ve⟩ := z.property
    exact only _ V ve ▸ hz
  have l := (U.mem_iff _).1 (incl (left_mem_segment ℝ _ _)) i
  have h := U.upper_bound i _ (incl (right_mem_segment ℝ _ _))
  rw [D.coords,if_pos rfl] at l
  rw [D.coords,if_neg ij] at h
  linarith

theorem some_supplier_at_cap {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane}
    {T : Fin n → Set Plane} {side : Fin n→ℕ} (shape : ∀ z, IsEquilateralTriangle (side z : ℝ) (T z))
    (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (ori : ∀ z, Nonempty (UpTriangle b (T z)) ∨ Nonempty (DownTriangle b (T z)))
    {v : Fin n} (D : DownTriangle b (T v)) (k : Fin 3) :
    ∃ u, ∃ U : UpTriangle b (T u), U.a k=D.a k := by
  obtain ⟨i,j,ki,kj,ij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
  have cov := down_edge_covered shape cov dis ori D ki kj ij
  obtain ⟨z,_⟩ := mem_iUnion.mp (cov (left_mem_segment ℝ _ _))
  exact ⟨z.val,z.property⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem sole_supplier_caps {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {T : Fin n→Set Plane} {side : Fin n→ℕ}
    (shape : ∀ z,IsEquilateralTriangle (side z : ℝ) (T z)) (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ x y,x≠y → Disjoint (interior (T x)) (interior (T y)))
    (ori : ∀ z, Nonempty (UpTriangle b (T z)) ∨ Nonempty (DownTriangle b (T z)))
    {x y : Fin n} (D : DownTriangle b (T x)) (U : UpTriangle b (T y))
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (only : ∀ z (V : UpTriangle b (T z)),V.a i=D.a i → z=y) (eq : U.g=D.g) :
    D.a j=U.a j+D.g ∧ D.a k=U.a k+D.g := by
  have hit := down_edge_covered shape cov dis ori D ij ik jk
  have incl (p) (hp : p∈segment ℝ (D.v j) (D.v k)) : p∈T y := by
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hit hp)
    obtain ⟨V,he⟩ := z.property
    exact only _ V he ▸ hz
  have left := incl _ (left_mem_segment ..)
  have right := incl _ (right_mem_segment ..)
  have le1 := (U.mem_iff _).mp left j
  have ge1 := U.upper_bound j _ right
  have le2 := (U.mem_iff _).mp right k
  have ge2 := U.upper_bound k _ left
  simp [D.coords,jk,jk.symm] at le1 ge1 le2 ge2
  exact ⟨by linarith,by linarith⟩

theorem two_interior_only_x_level {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3→ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n→Set Plane} {i j k : Fin 3}
    (G : SealedTwoInteriorConfig b t f T i j k)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (ab : t i+t j=1) (ex : G.U.a i≠t j) (ec : G.U.a i≠t k) (rx : G.R.a i≠G.U.a i)
    (z : Fin n) (V : UpTriangle b (T z)) (he : V.a i=G.U.a i) : z=G.e := by
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  rcases G.exhaust z ⟨V⟩ with ⟨l,rfl⟩|rfl|rfl|rfl|rfl
  · have v := V.lower_unique (C l) i
    rw [show (C l).a i=(1-t l)*(if i=l then 1 else 0) from UpTriangle.castSet_a ..] at v
    by_cases hh : i=l
    · subst l; simp at v; exact (ex (by linarith)).elim
    · simp [hh] at v; linarith [G.inward i]
  · have v := V.lower_unique G.P i; rw [G.Pcoords.1] at v; exact (ec (by linarith)).elim
  · have v := V.lower_unique G.Q i; rw [G.Qcoords.1] at v; linarith [G.inward i]
  · rfl
  · have v := V.lower_unique G.R i; exact (rx (by linarith)).elim

end TriLower
end

section
namespace TriLower

noncomputable def levelWidth (lev width z : ℝ) : ℝ := if lev = z then width else 0

structure TwoInteriorProfile where
  a : ℝ
  b : ℝ
  c : ℝ
  v : ℝ
  u : ℝ
  w : ℝ
  h : ℝ
  m : ℝ
  n : ℝ
  s : ℝ
  e : ℝ
  f : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
  X : ℝ
  Y : ℝ
  Z : ℝ
  sealed : a+b = 1
  ba : b < a
  cb : c < b
  pos : 0 < c ∧ 0 < v ∧ 0 < u ∧ 0 < w ∧ 0 < h ∧ 0 < e ∧ 0 < f
  caps : u ≤ b ∧ w ≤ c ∧ h ≤ m ∧ h ≤ n ∧ h ≤ s
  order : b-c < c ∧ a-b < c
  xlims : 0 < x ∧ x < b ∧ 0 < X ∧ X < b
  ylims : 0 < y ∧ y < a ∧ 0 < Y ∧ Y < a
  zlims : 0 < z ∧ z < 1-c ∧ 0 < Z ∧ Z < 1-c
  une : v ≠ u ∧ v ≠ w ∧ v ≠ h ∧ u ≠ w ∧ u ≠ h ∧ w ≠ h
  upne : e ≠ b-c ∧ f ≠ b-c ∧ f ≠ a-c ∧ e ≠ a-c ∧ e ≠ f
  cornerAB : (u = b ∧ z = b) ∨ (m = b ∧ n = a ∧ s = h ∧ z = h)
  cornerC : w = c ∨ (n = c ∧ s = 1-c ∧ m = h)
  witness : x+e = b ∧ y = a-z
  ix : ∀ l, 0 < l →
    levelWidth b a l + levelWidth c (b-c) l + levelWidth x e l + levelWidth X f l =
    levelWidth b v l + levelWidth u u l + levelWidth c w l + levelWidth m h l
  jy : ∀ l, 0 < l →
    levelWidth a b l + levelWidth c (a-c) l + levelWidth y e l + levelWidth Y f l =
    levelWidth v v l + levelWidth a u l + levelWidth w w l + levelWidth n h l
  kz : ∀ l, 0 < l →
    levelWidth (1-c) c l + levelWidth a (b-c) l + levelWidth b (a-c) l +
    levelWidth z e l + levelWidth Z f l =
    levelWidth a v l + levelWidth b u l + levelWidth (1-c) w l + levelWidth s h l
  full : m = x → u ≠ x → X ≠ x → e = h → n = y+h ∧ s = z+h

private theorem iw0 {r v l : ℝ} (neq : r ≠ l) : levelWidth r v l = 0 := if_neg neq
@[simp] private theorem iw1 (r v : ℝ) : levelWidth r v r = v := if_pos rfl

private theorem off_support {x v l : ℝ} (h : levelWidth x v l ≠ 0) : x = l := by
  by_contra hh; exact h (iw0 hh)

theorem twoInteriorProfile_impossible (D : TwoInteriorProfile) : False := by
  rcases D with ⟨a,b,c,v,u,w,h,m,n,s,e,f,x,y,z,X,Y,Z,ab,ba,cb,pos,caps,ord,xl,yl,zl,
    une,upne,AB,C,win,ix,jy,kz,full⟩
  obtain ⟨cp,vp,up,wp,hp,ep,fp⟩ := pos
  obtain ⟨ub,wc,hm,hn,hs⟩ := caps
  obtain ⟨pc,dc⟩ := ord
  obtain ⟨xp,xb,Xp,Xb⟩ := xl
  obtain ⟨yp,ya,Yp,Ya⟩ := yl
  obtain ⟨zp,zc,Zp,Zc⟩ := zl
  obtain ⟨vu,vw,vh,uw,uh,wh⟩ := une
  obtain ⟨epc,fpc,fqc,eqc,ef⟩ := upne
  obtain ⟨xe,yz⟩ := win
  have bp : 0 < b := lt_trans cp cb
  have ap : 0 < a := lt_trans bp ba
  have cx : c ≠ x := fun hh => epc (by linarith)
  have bx : b ≠ x := (ne_of_lt xb).symm
  have xc := Ne.symm cx
  have bc := (ne_of_lt cb).symm
  have ac : a ≠ c := (ne_of_lt (lt_trans cb ba)).symm
  have bx' := ne_of_lt xb
  have Bx := ne_of_lt Xb
  have cy := ne_of_lt ya
  have cY := ne_of_lt Ya
  have zA : a < 1-c := by linarith
  have zB : b < 1-c := by linarith
  have cornerA := ix b bp
  simp only [iw1,iw0 (ne_of_lt cb),iw0 bx',iw0 Bx,add_zero] at cornerA
  have cornerB := jy a ap
  have va : v < a := by
    by_contra bad
    have hv : 0 ≤ levelWidth u u b := by unfold levelWidth; split <;> linarith
    have hh : 0 ≤ levelWidth m h b := by unfold levelWidth; split <;> linarith
    have : v ≤ a := by linarith
    have ve : v = a := by linarith
    have cc := jy a ap
    simp only [iw0 ac.symm,iw0 cy,iw0 cY,ve,iw1,add_zero] at cc
    have ss : 0 ≤ levelWidth w w a := by unfold levelWidth; split <;> linarith
    have tt : 0 ≤ levelWidth n h a := by unfold levelWidth; split <;> linarith
    linarith
  have wa : w < a := by linarith
  simp only [iw1,iw0 ac.symm,iw0 cy,iw0 cY,iw0 (ne_of_lt va),iw0 (ne_of_lt wa),add_zero,zero_add] at cornerB
  have cornerC := kz (1-c) (by linarith)
  simp only [iw1,iw0 (ne_of_lt zA),iw0 (ne_of_lt zB),iw0 (ne_of_lt zc),iw0 (ne_of_lt Zc),add_zero,zero_add] at cornerC
  have xat := ix x xp
  simp only [iw0 bx,iw0 cx,iw1,zero_add,add_zero] at xat
  have cat := ix c cp
  simp only [iw0 bc,iw0 xc,iw1,zero_add,add_zero] at cat
  have nn (r g l : ℝ) (hg : 0 ≤ g) : 0 ≤ levelWidth r g l := by unfold levelWidth; split <;> linarith
  by_cases ub' : u = b
  · subst u
    by_cases wc' : w = c
    · subst w
      have mx : m = x := by
        apply off_support (v:=h)
        intro hh
        rw [iw0 bx,hh] at xat
        linarith [nn X f x fp.le]
      subst m
      rw [iw1,iw0 xb.ne,add_zero] at cornerA
      have vc : v < c := by linarith
      rw [iw0 bc,iw0 xc] at cat
      have Xc : X = c := off_support (v:=f) (by intro hh; rw [hh] at cat; linarith)
      subst X
      rw [iw0 cx,iw0 bx,iw1] at xat
      have eh : e = h := by linarith
      have zb : z = b := by rcases AB with h|h <;> grind
      obtain ⟨ny,sz⟩ := full rfl bx cx eh
      have yv : y = v := by linarith
      have vv := jy v vp
      have nv : n ≠ v := by linarith
      simp only [iw0 (ne_of_lt va).symm,iw0 (ne_of_lt vc).symm,yv,iw1,iw0 nv,add_zero,zero_add] at vv
      have hv : h < v := lt_of_le_of_ne (by linarith [nn Y f v fp.le]) vh.symm
      have sb : b < s := by linarith
      have sa : s < a := by linarith
      have ss := kz s (lt_trans bp sb)
      simp only [iw0 (ne_of_lt (lt_trans sa zA)).symm,iw0 (ne_of_lt sa).symm,
        iw0 (ne_of_lt sb),zb,iw1,zero_add,add_zero] at ss
      exact ef (by unfold levelWidth at ss; split at ss <;> linarith)
    · obtain ⟨nc,sc,mh⟩ := C.resolve_left wc'
      have hv : h < c := by rw [sc,iw1] at cornerC; linarith
      have mx : m = x := off_support (v:=h) (by
        intro hh; rw [iw0 bx,hh] at xat; linarith [nn X f x fp.le])
      have mb : m ≠ b := by linarith
      rw [iw1,iw0 mb] at cornerA
      have vd : v = a-b := by linarith
      have vc : v < c := by linarith
      have zb : z = b := by rcases AB with hh|hh <;> grind
      have yv : y = v := by linarith
      have vv := jy v vp
      simp only [iw0 (ne_of_lt va).symm,iw0 (ne_of_lt vc).symm,yv,iw1,iw0 vw.symm,nc,zero_add,add_zero] at vv
      have ww := jy w wp
      simp only [iw0 (ne_of_lt wa).symm,yv,iw0 vw,iw1,nc,iw0 (Ne.symm wc'),zero_add,add_zero] at ww
      have Yw : Y = w := off_support (v:=f) (by intro hh; rw [hh] at ww; linarith)
      rw [Yw,iw1] at ww
      rw [Yw,iw0 vw.symm] at vv
      have ev : e = v := by linarith
      have hh := ix h hp
      have bh : b ≠ h := by linarith
      have ch : c ≠ h := by linarith
      have xh : x = h := by linarith
      simp only [iw0 bh,iw0 ch,xh,mh,iw1,zero_add,add_zero] at hh
      have Xh : X = h := off_support (v:=f) (by intro ht; rw [ht] at hh; exact vh (by linarith))
      rw [Xh,iw0 ch.symm,iw0 bc,mh,iw0 ch.symm] at cat
      exact fpc (by linarith)
  · obtain ⟨mb,na,sh,zh⟩ := AB.resolve_left (fun hh => ub' hh.1)
    rw [na,iw1] at cornerB
    have wc' : w = c := by
      rcases C with h|h
      · exact h
      · linarith [h.1]
    subst w
    have ux : u = x := by
      apply off_support (v:=u); intro hh; rw [hh,mb,iw0 bx] at xat
      linarith [nn X f x fp.le]
    have uc : u ≠ c := uw
    rw [iw0 uc,mb,iw0 bc] at cat
    have Xc : X = c := off_support (v:=f) (by intro hh; rw [hh] at cat; linarith)
    rw [Xc,iw0 cx,←ux,iw1,mb,iw0 (Ne.symm ub')] at xat
    exact uh (by linarith)

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

theorem same_down_parameters {b : AffineBasis (Fin 3) ℝ Plane} {S : Set Plane}
    (D E : DownTriangle b S) : D.a=E.a ∧ D.g=E.g := by
  have le (A B : DownTriangle b S) (r : Fin 3) : A.a r≤B.a r := by
    obtain ⟨l,hl⟩ := exists_ne r
    have mem : A.v l∈S := (Set.ext_iff.mp A.hull _).mpr (subset_convexHull ℝ _ (mem_range_self _))
    simpa [A.coords,Ne.symm hl] using (B.mem_iff _).mp mem r
  have eq : D.a=E.a := funext fun r => le_antisymm (le D E r) (le E D r)
  exact ⟨eq,by linarith [D.sum_upper,eq ▸ E.sum_upper]⟩

structure FourSealedDown {E : Type*} {b : AffineBasis (Fin 3) ℝ Plane} {S : E → Set Plane}
    (W : ∀ e,DownTriangle b (S e)) (t : Fin 3 → ℝ) (i j k : Fin 3) where
  A : E
  B : E
  C : E
  H : E
  ab : A≠B
  ac : A≠C
  ah : A≠H
  bc : B≠C
  bh : B≠H
  ch : C≠H
  all : ∀ d,d=A ∨ d=B ∨ d=C ∨ d=H
  aCaps : (W A).a i=t j ∧ (W A).a j=(W A).g ∧ (W A).a k=t i
  bCaps : (W B).a i=(W B).g ∧ (W B).a j=t i ∧ (W B).a k=t j
  cCaps : (W C).a i=t k ∧ (W C).a j=(W C).g ∧ (W C).a k=1-t k
  cornerC : (W C).g=t k ∨ ((W H).a j=t k ∧ (W H).a k=1-t k ∧ (W H).a i=(W H).g)

theorem four_sealed_down {E : Type*} [Fintype E] (card : Fintype.card E=4)
    (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ) (S : E→Set Plane)
    (W : ∀ d,DownTriangle b (S d)) (sub : ∀ d, S d⊆convexHull ℝ (range b))
    (hit : ∀ i j,i≠j → ∃ d,cutPoint b t i j ∈ S d)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ba : t j<t i) (cb : t k<t j) (sealed : t i+t j=1) : Nonempty (FourSealedDown W t i j k) := by
  classical
  have data (x y z : Fin 3) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
      ∃ e, (W e).a z=(W e).g ∧ (W e).a x=1-t x ∧ (W e).a y=t x := by
    obtain ⟨e,he⟩ := hit x y xy
    obtain ⟨w,c⟩ := (W e).boundary_caps (sub e) he (by simp [cut_coord,xz.symm,yz.symm] : b.coord z (cutPoint b t x y)=0)
    exact ⟨e,w,by simpa [cut_coord,xy] using c x xz,by simpa [cut_coord,xy.symm] using c y yz⟩
  obtain ⟨A,Ag,Ai,Ak⟩ := data i k j ik ij jk.symm
  obtain ⟨B,Bg,Bj,Bk⟩ := data j k i jk ij.symm ik.symm
  obtain ⟨C,Cg,Ck,Ci⟩ := data k i j ik.symm jk.symm ij
  have ab : A≠B := by rintro rfl; linarith
  have ac : A≠C := by rintro rfl; linarith
  have bc : B≠C := by rintro rfl; linarith
  let s : Finset E := {A,B,C}
  have scrd : s.card=3 := by simp [s,ab,ac,bc]
  have ex : ∃ H,H∉s := by
    by_contra! ha
    have e : s=Finset.univ := Finset.eq_univ_iff_forall.mpr ha
    rw [e,Finset.card_univ,card] at scrd
    contradiction
  obtain ⟨H,hH⟩ := ex
  have ah : A≠H := by rintro rfl; simp [s] at hH
  have bh : B≠H := by rintro rfl; simp [s] at hH
  have ch : C≠H := by rintro rfl; simp [s] at hH
  have all (d : E) : d=A ∨ d=B ∨ d=C ∨ d=H := by
    have su : ({A,B,C,H} : Finset E)=Finset.univ := Finset.eq_univ_of_card _ (by simp [ab,ac,bc,ah,bh,ch,card])
    have mem : d∈({A,B,C,H} : Finset E) := su ▸ Finset.mem_univ _
    simpa using mem
  refine ⟨⟨A,B,C,H,ab,ac,ah,bc,bh,ch,all,⟨by linarith,Ag,Ak⟩,⟨Bg,by linarith,Bk⟩,⟨Ci,Cg,Ck⟩,?_⟩⟩
  obtain ⟨e,ew,ek,ej⟩ := data k j i jk.symm ik.symm ij.symm
  rcases all e with rfl|rfl|rfl|rfl
  · exfalso; linarith
  · exfalso; linarith
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨ej,ek,ew⟩

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem sealed_two_numeric_obstruction {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3→ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ z,IsEquilateralTriangle (side z : ℝ) (T z))
    (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ x y,x≠y → Disjoint (interior (T x)) (interior (T y)))
    (per : ∀ x y,x≠y → ∀ w : Plane,T y≠(fun p=>p+w) '' T x)
    (corn : ∀ l,0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t=⋃ z : {z : Fin n // z∉range f}, T z.val)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ba : t j<t i) (cb : t k<t j) (sealed : t i+t j=1)
    (G : SealedTwoInteriorConfig b t f T i j k)
    (W : ∀ d : {z : Fin n // ¬Nonempty (UpTriangle b (T z))},DownTriangle b (T d.val))
    (F : FourSealedDown W t i j k)
    (ix : ∀ l,0<l →
      levelWidth (t j) (t i) l + levelWidth (t k) (t j-t k) l +
      levelWidth (G.U.a i) G.U.g l + levelWidth (G.R.a i) G.R.g l =
      levelWidth (t j) (W F.A).g l + levelWidth (W F.B).g (W F.B).g l +
      levelWidth (t k) (W F.C).g l + levelWidth ((W F.H).a i) (W F.H).g l)
    (jy : ∀ l,0<l →
      levelWidth (t i) (t j) l + levelWidth (t k) (t i-t k) l +
      levelWidth (G.U.a j) G.U.g l + levelWidth (G.R.a j) G.R.g l =
      levelWidth (W F.A).g (W F.A).g l + levelWidth (t i) (W F.B).g l +
      levelWidth (W F.C).g (W F.C).g l + levelWidth ((W F.H).a j) (W F.H).g l)
    (kz : ∀ l,0<l →
      levelWidth (1-t k) (t k) l + levelWidth (t i) (t j-t k) l + levelWidth (t j) (t i-t k) l +
      levelWidth (G.U.a k) G.U.g l + levelWidth (G.R.a k) G.R.g l =
      levelWidth (t i) (W F.A).g l + levelWidth (t j) (W F.B).g l +
      levelWidth (1-t k) (W F.C).g l + levelWidth ((W F.H).a k) (W F.H).g l) : False := by
  classical
  have sub (z : Fin n) : T z ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ z
  have un {u v : Fin n} (ne : u≠v) (P : UpTriangle b (T u)) (Q : UpTriangle b (T v)) : P.g≠Q.g := by
    intro eq; obtain ⟨w,he⟩ := P.translate_of_equal_width Q eq; exact per u v ne w he
  have dn {u v : {z : Fin n // ¬Nonempty (UpTriangle b (T z))}} (ne : u≠v) : (W u).g≠(W v).g := by
    intro eq; obtain ⟨w,he⟩ := (W u).translate_of_equal_width (W v) eq; exact per _ _ (fun h => ne (Subtype.ext h)) w he
  have ori := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  have ub (l) := (clipped_up_bounds res G.eout G.U l).2
  have rb (l) := (clipped_up_bounds res G.rout G.R l).2
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have cg (l) : (C l).g=t l := UpTriangle.castSet_g ..
  obtain ⟨pi,pj,pk,pw⟩ := G.Pcoords
  obtain ⟨qi,qj,qk,qw⟩ := G.Qcoords
  have pp : G.P.g=t j-t k := by linarith
  have qq : G.Q.g=t i-t k := by linarith
  have wpc := un (u:=G.p) (v:=f k) (fun h => G.pout ⟨k,h.symm⟩) G.P (C k)
  have wqb := un (u:=G.q) (v:=f j) (fun h => G.qout ⟨j,h.symm⟩) G.Q (C j)
  rw [pp,cg] at wpc
  rw [qq,cg] at wqb
  have pqm := lower_max_sum G.P G.Q (dis _ _ G.pq)
  rw [sum_at_three _ ij ik jk] at pqm
  simp only [pi,pj,pk,qi,qj,qk,max_eq_left (corn k).1.le,max_eq_right (corn k).1.le,
    max_eq_left ba.le] at pqm
  have psmall : t j-t k<t k := lt_of_le_of_ne (by linarith) wpc
  have qsmall : t i-t k<t j := lt_of_le_of_ne (by linarith [(clipped_up_bounds res G.qout G.Q i).2]) wqb
  obtain ⟨ai,aj,ak⟩ := F.aCaps
  obtain ⟨bi,bj,bk⟩ := F.bCaps
  obtain ⟨ci,cj,ck⟩ := F.cCaps
  obtain ⟨d,D,di,dj,dk,uz,ux,uy⟩ := G.witness
  let d0 : {z : Fin n // ¬Nonempty (UpTriangle b (T z))} := ⟨d,D.not_upright⟩
  obtain ⟨da,dg⟩ := same_down_parameters (W d0) D
  have wi : (W d0).a i=t j := da ▸ di
  have wj : (W d0).a j=t i := da ▸ dj
  have wk : (W d0).a k=(W d0).g := by rw [da,dg,dk]
  have wz : G.U.a k=(W d0).g := uz.trans dg.symm
  have ab : ((W F.B).g=t j ∧ G.U.a k=t j) ∨
      ((W F.H).a i=t j ∧ (W F.H).a j=t i ∧ (W F.H).a k=(W F.H).g ∧ G.U.a k=(W F.H).g) := by
    rcases F.all d0 with dh|dh|dh|dh
    · rw [dh] at wi wj wk wz
      have cap := (W F.A).width_le_cap (sub _) i
      exfalso; linarith
    · rw [dh] at wi wj wk wz
      exact Or.inl ⟨by linarith,by linarith⟩
    · rw [dh] at wi wj wk wz; exfalso; linarith
    · rw [dh] at wi wj wk wz; exact Or.inr ⟨wi,wj,wk,wz⟩
  have ep := un G.pe.symm G.U G.P
  have rp := un G.pr.symm G.R G.P
  have eq := un G.qe.symm G.U G.Q
  have rq := un G.qr.symm G.R G.Q
  rw [pp] at ep rp
  rw [qq] at eq rq
  apply twoInteriorProfile_impossible
  refine { a := t i, b := t j, c := t k, v := (W F.A).g, u := (W F.B).g, w := (W F.C).g,
           h := (W F.H).g, m := (W F.H).a i, n := (W F.H).a j, s := (W F.H).a k,
           e := G.U.g, f := G.R.g, x := G.U.a i, y := G.U.a j, z := G.U.a k,
           X := G.R.a i, Y := G.R.a j, Z := G.R.a k, sealed := sealed, ba := ba, cb := cb,
           pos := ⟨(corn k).1,(W F.A).pos,(W F.B).pos,(W F.C).pos,(W F.H).pos,G.U.pos,G.R.pos⟩,
           caps := ⟨bk ▸ (W F.B).width_le_cap (sub _) k,ci ▸ (W F.C).width_le_cap (sub _) i,
             (W F.H).width_le_cap (sub _) i,(W F.H).width_le_cap (sub _) j,(W F.H).width_le_cap (sub _) k⟩,
           order := ⟨psmall,by linarith⟩,
           xlims := ⟨G.inward i,by linarith [ub i,G.U.pos],G.rinward i,by linarith [rb i,G.R.pos]⟩,
           ylims := ⟨G.inward j,by linarith [ub j,G.U.pos],G.rinward j,by linarith [rb j,G.R.pos]⟩,
           zlims := ⟨G.inward k,by linarith [ub k,G.U.pos],G.rinward k,by linarith [rb k,G.R.pos]⟩,
           une := ⟨dn F.ab,dn F.ac,dn F.ah,dn F.bc,dn F.bh,dn F.ch⟩,
           upne := ⟨ep,rp,rq,eq,un G.er G.U G.R⟩,cornerAB := ab,cornerC := F.cornerC,
           witness := ⟨ux,by linarith⟩,ix := ix,jy := jy,kz := kz,full := ?_ }
  intro mx _ rx eh
  apply sole_supplier_caps shape cov dis ori (W F.H) G.U ij ik jk _ eh
  intro z V vz
  apply two_interior_only_x_level G corn sealed (by linarith [G.U.pos]) (fun h => ep (by linarith)) rx z V
  exact vz.trans mx

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem sealed_two_interior_four_down_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3→ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n→Set Plane) (side : Fin n→ℕ)
    (shape : ∀ z,IsEquilateralTriangle (side z : ℝ) (T z))
    (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ x y,x≠y → Disjoint (interior (T x)) (interior (T y)))
    (per : ∀ x y,x≠y → ∀ w : Plane,T y≠(fun p=>p+w) '' T x)
    (corn : ∀ l,0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ba : t j<t i) (cb : t k<t j) (sealed : t i+t j=1)
    (G : SealedTwoInteriorConfig b t f T i j k)
    (card : Fintype.card {z : Fin n // ¬Nonempty (UpTriangle b (T z))}=4) : False := by
  classical
  let E := {z : Fin n // ¬Nonempty (UpTriangle b (T z))}
  have sub (z : Fin n) : T z ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ z
  have ori := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  let W (d : E) := Classical.choice ((ori d.val).resolve_left d.property)
  obtain ⟨_,small,pair⟩ := corner_scales b T f t dis per corn
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  have corn' (l) := And.intro (corn l).1 (And.intro (small l) (corn l).2.2)
  have hit (u v) (h : u≠v) : ∃ d : E,cutPoint b t u v ∈ T d.val := by
    obtain ⟨d,hd,pt⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis corn' u v h
    exact ⟨⟨d,hd⟩,pt⟩
  obtain ⟨F⟩ := four_sealed_down card b t (fun e : E => T e.val) W (fun e => sub e.val) hit ij ik jk ba cb sealed
  have bal := seven_four_level_balance b t f T side shape cov dis (fun l => ⟨(corn l).1,(corn l).2.2⟩) G W F.A F.B F.C F.H
    F.ab F.ac F.ah F.bc F.bh F.ch F.all
  obtain ⟨pi,pj,pk,pw⟩ := G.Pcoords
  obtain ⟨qi,qj,qk,qw⟩ := G.Qcoords
  obtain ⟨ai,aj,ak⟩ := F.aCaps
  obtain ⟨bi,bj,bk⟩ := F.bCaps
  obtain ⟨ci,cj,ck⟩ := F.cCaps
  have p : G.P.g=t j-t k := by linarith
  have q : G.Q.g=t i-t k := by linarith
  have I : 1-t i=t j := by linarith
  have J : 1-t j=t i := by linarith
  apply sealed_two_numeric_obstruction b t f T side shape cov dis per corn' res ij ik jk ba cb sealed G W F
  · intro l h; simpa [levelWidth,I,pi,qi,p,q,ai,bi,ci,h.ne] using bal i l h
  · intro l h; simpa [levelWidth,J,pj,qj,p,q,aj,bj,cj,h.ne] using bal j l h
  · intro l h; simpa [levelWidth,pk,qk,p,q,ak,bk,ck] using bal k l h

end TriLower
end

section
open Set OMA.S_oeis_a290653
namespace TriLower

/-- If an inverted tile reaches an outer side, some upright at the level of its opposite
edge must be at least that wide, or two upright tiles must share the level. -/
theorem narrow_uprights_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (T : Fin n → Set Plane) (side : Fin n → ℕ) (shape : ∀ z, IsEquilateralTriangle (side z : ℝ) (T z))
    (cov : (⋃ z,T z)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (ori : ∀ z, Nonempty (UpTriangle b (T z)) ∨ Nonempty (DownTriangle b (T z)))
    {k : Fin 3} {d : Fin n} (D : DownTriangle b (T d)) (touch : FaceTouch b (T d) k)
    (unique : ∀ z (V : UpTriangle b (T z)), 0<V.a k → ∀ e (U : UpTriangle b (T e)), U.a k=V.a k → e=z)
    (narrow : ∀ z (V : UpTriangle b (T z)), 0<V.a k → V.g<V.a k) : False := by
  have sub : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ d
  obtain ⟨x,hx,hz⟩ := touch
  have width := (D.boundary_caps sub hx hz).1
  obtain ⟨i,j,ki,kj,ij⟩ : ∃ i j : Fin 3, k≠i ∧ k≠j ∧ i≠j := by fin_cases k <;> decide
  have cover := down_edge_covered shape cov dis ori D ki kj ij
  obtain ⟨u,_⟩ := mem_iUnion.mp (cover (left_mem_segment ℝ _ _))
  obtain ⟨U,uh⟩ := u.property
  have pos : 0<U.a k := by rw [uh,width]; exact D.pos
  have full {p : Plane} (hp : p∈segment ℝ (D.v i) (D.v j)) : p∈T u.val := by
    obtain ⟨e,he⟩ := mem_iUnion.mp (cover hp)
    obtain ⟨V,vh⟩ := e.property
    exact unique u.val U pos e.val V (vh.trans uh.symm) ▸ he
  have low := (U.mem_iff _).1 (full (left_mem_segment ℝ _ _)) i
  have upper := U.upper_bound i _ (full (right_mem_segment ℝ _ _))
  rw [D.coords,if_pos rfl] at low
  rw [D.coords,if_neg ij] at upper
  have violated := narrow _ U pos
  linarith

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

private theorem equal_width {b : AffineBasis (Fin 3) ℝ Plane} {T : Set Plane} (U V : UpTriangle b T) : U.g=V.g := by
  have h := U.sum_lower
  simp_rw [U.lower_unique V] at h
  linarith [V.sum_lower]

theorem sealed_split_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l,T l)=convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (inj : Function.Injective t) (pair : ∀ i j, i≠j → t i+t j≤1)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (sat : t i+t j=1) (gik : t i+t k<1) (gjk : t j+t k<1)
    (G : SealedSplitConfig b t f T i j k) : False := by
  have ori := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  obtain ⟨d,nu,hd⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis corn i j ij
  obtain ⟨D⟩ := (ori d).resolve_left nu
  have touch : FaceTouch b (T d) k := ⟨_,hd,by simp [cut_coord,ik.symm,jk.symm]⟩
  let C (x) := (UpTriangle.corner b x (t x) (corn x).1).castSet (corn x).2.2.symm
  have ca (x u) : (C x).a u=(1-t x)*(if u=x then 1 else 0) := UpTriangle.castSet_a ..
  have cg (x) : (C x).g=t x := UpTriangle.castSet_g ..
  have res := clipped_eq_residual b t f T side shape cov dis (fun l => ⟨(corn l).1,(corn l).2.1.le,(corn l).2.2⟩)
    (fun l => (corn l).2.1) pair
  have bound {z : Fin n} (nz : z∉range f) (U : UpTriangle b (T z)) (l : Fin 3) : U.a l+U.g≤1-t l := by
    have vm := (Set.ext_iff.mp U.hull _).mpr (subset_convexHull ℝ _ (mem_range_self l))
    have clippedM : U.v l∈clipped b t := res ▸ mem_iUnion.mpr ⟨⟨z,nz⟩,vm⟩
    simpa [U.coords] using (clippedM l).2
  have pWidth : G.P.g<t i := by
    apply lt_of_le_of_ne
    · have h := bound G.p_out G.P j; rw [G.p_side] at h; linarith
    · intro h
      obtain ⟨v,vh⟩ := G.P.translate_of_equal_width (C i) (h.trans (cg _).symm)
      exact per G.p _ (fun e => G.p_out ⟨_,e.symm⟩) v vh
  have qWidth : G.Q.g<t j := by
    apply lt_of_le_of_ne
    · have h := bound G.q_out G.Q i; rw [G.q_side] at h; linarith
    · intro h
      obtain ⟨v,vh⟩ := G.Q.translate_of_equal_width (C j) (h.trans (cg _).symm)
      exact per G.q _ (fun e => G.q_out ⟨_,e.symm⟩) v vh
  have rWidth : G.R.g<t j+G.Q.g := by
    have h := bound G.r_out G.R i; rw [G.r_side] at h; linarith [G.Q.pos]
  have separate : t i≠t j+G.Q.g := by
    intro h
    have gw : G.P.g=G.R.g := by linarith [G.r_end,G.r_base,G.p_width]
    obtain ⟨v,hv⟩ := G.P.translate_of_equal_width G.R gw
    exact per _ _ G.pr v hv
  let z : Fin 4→Fin n := ![f k,G.p,G.q,G.r]
  let hts : Fin 4→ℝ := ![1-t k,t i,t j,t j+G.Q.g]
  let widths : Fin 4→ℝ := ![t k,G.P.g,G.Q.g,G.R.g]
  have injh : Function.Injective hts := by
    intro a c h
    have ti := inj.ne ij
    have ht : t j+G.Q.g<1-t k := by linarith [G.r_end,G.r_base,G.R.pos]
    fin_cases a <;> fin_cases c <;> first | rfl |
      (exfalso; simp [hts] at h; grind [G.Q.pos])
  have less (r : Fin 4) : widths r<hts r := by fin_cases r <;> simp [widths,hts] <;> linarith
  have classes (u) (V : UpTriangle b (T u)) (vp : 0<V.a k) :
      ∃ r : Fin 4, u=z r ∧ V.a k=hts r ∧ V.g=widths r := by
    rcases G.exhaust u ⟨V⟩ with ⟨l,rfl⟩|rfl|rfl|rfl
    · have v := V.lower_unique (C l) k
      rw [ca] at v
      by_cases eq : k=l
      · subst l; exact ⟨0,rfl,by simpa [hts] using v,(equal_width V (C k)).trans (cg _)⟩
      · simp [eq] at v; linarith
    · exact ⟨1,rfl,(V.lower_unique G.P k).trans G.p_base,equal_width V G.P⟩
    · exact ⟨2,rfl,(V.lower_unique G.Q k).trans G.q_base,equal_width V G.Q⟩
    · exact ⟨3,rfl,(V.lower_unique G.R k).trans G.r_base,equal_width V G.R⟩
  apply narrow_uprights_impossible b T side shape cov dis ori D touch
  · intro u V vu e U uh
    obtain ⟨a,az,ah,_⟩ := classes u V vu
    obtain ⟨m,mz,mh,_⟩ := classes e U (by rw [uh]; exact vu)
    have am := injh ((ah.symm.trans uh.symm).trans mh)
    exact mz.trans ((congrArg z am.symm).trans az.symm)
  · intro u V vu
    obtain ⟨r,_,rh,rw⟩ := classes u V vu
    simpa [rw,rh] using less r

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

theorem boundary_six_balance {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) {s : Fin n → ℝ}
    (shape : ∀ v, IsEquilateralTriangle (s v) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (small : ∀ l,t l<1) {p q r : Fin n}
    (P : UpTriangle b (T p)) (Q : UpTriangle b (T q)) (R : UpTriangle b (T r))
    (pout : p∉range f) (qout : q∉range f) (rout : r∉range f)
    (pq : p≠q) (pr : p≠r) (qr : q≠r)
    (exhaust : ∀ z, Nonempty (UpTriangle b (T z)) → z∈range f ∨ z=p ∨ z=q ∨ z=r)
    {i j k : Fin 3} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    (if P.a i=0 then P.g else 0)+(if Q.a i=0 then Q.g else 0)+(if R.a i=0 then R.g else 0)
      = 1-t j-t k := by
  classical
  have orient (v) := orientations_of_tiling b shape cov dis (e:=f 0) (corn 0).1.ne' (corn 0).2.2 v
  let tile (v : Fin n) : OrientedTile b (T v) :=
    if h : Nonempty (UpTriangle b (T v)) then Sum.inl h.some else Sum.inr ((orient v).resolve_left h).some
  let c (v : Fin n) := if (tile v).level i=0 then (tile v).signedWidth else 0
  have total : ∑ v,c v=1 := by simpa [c,OrientedTile.signedWidth] using signed_edge_balance b shape cov dis tile i 0
  have up {v : Fin n} (U : UpTriangle b (T v)) : c v=if U.a i=0 then U.g else 0 := by
    have h : Nonempty (UpTriangle b (T v)) := ⟨U⟩
    let V := h.some
    have ha : V.a=U.a := funext (V.lower_unique U)
    have hg : V.g=U.g := by linarith [V.sum_lower,ha ▸ U.sum_lower]
    change (if (tile v).level i=0 then (tile v).signedWidth else 0)=_
    rw [show tile v=Sum.inl V by simp [tile,h,V]]
    change (if V.a i=0 then V.g else 0)=_
    rw [ha,hg]
  have corner (l : Fin 3) : c (f l)=if i=l then 0 else t l := by
    let C := UpTriangle.corner b l _ (corn l).1
    rw [up (C.castSet (corn l).2.2.symm),UpTriangle.castSet_a,UpTriangle.castSet_g]
    change (if (1-t l)*(if i=l then 1 else 0)=0 then t l else 0)=_
    by_cases eq : i=l
    · simp [eq,sub_ne_zero.mpr (small l).ne']
    · simp [eq]
  let S := insert p (insert q (insert r (Finset.univ.image f)))
  have toS : ∑ v ∈ S,c v=∑ v,c v := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ h
    have down : ¬Nonempty (UpTriangle b (T v)) := by
      intro uv
      apply h
      rcases exhaust v uv with ⟨l,rfl⟩|rfl|rfl|rfl <;> simp [S]
    let D := ((orient v).resolve_left down).some
    have le := (OrientedTile.level_bounds (S:=T v) (Sum.inr D) (cov ▸ subset_iUnion _ v) i).2.1
    change 0≤D.a i + -D.g at le
    have nz : D.a i≠0 := by linarith [D.pos]
    change (if (tile v).level i=0 then (tile v).signedWidth else 0)=0
    rw [show tile v=Sum.inr D by simp [tile,down,D]]
    exact if_neg nz
  rw [←toS] at total
  dsimp only [S] at total
  rw [Finset.sum_insert (by simpa [pq,pr] using pout),
    Finset.sum_insert (by simpa [qr] using qout),Finset.sum_insert (by simpa using rout),
    Finset.sum_image (fun a _ b _ h => f.injective h),up P,up Q,up R] at total
  simp_rw [corner] at total
  have e : ∑ l : Fin 3, (if i=l then 0 else t l) = t j+t k := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
  rw [e] at total
  linarith

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

private theorem source_on_strict_side {n : ℕ} {b : AffineBasis (Fin 3) ℝ Plane} {t : Fin 3 → ℝ}
    {f : Fin 3 ↪ Fin n} {T : Fin n → Set Plane} (G : AnyStrictBoundaryConfig b t f T)
    (corn : ∀ m, 0<t m ∧ t m≤1 ∧ T (f m)=homothety (b m) (t m) '' convexHull ℝ (range b))
    {m u v : Fin 3} (mu : m≠u) (mv : m≠v) (uv : u≠v) {e : Fin n} (U : UpTriangle b (T e))
    (pos : 0<U.a m) :
    (e=f m ∧ U.a m=1-t m) ∨ (e=G.p u ∧ U.a m=t v) ∨ (e=G.p v ∧ U.a m=t u) := by
  rcases G.exhaust e ⟨U⟩ with ⟨l,rfl⟩|⟨l,rfl⟩
  · let C := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
    have ca : C.a m=(1-t l)*(if m=l then 1 else 0) := UpTriangle.castSet_a ..
    have e := U.lower_unique C m
    by_cases ml : m=l
    · subst l; exact Or.inl ⟨rfl,by simpa [ca] using e⟩
    · simp [ca,ml] at e; linarith
  · have e := U.lower_unique (G.U l) m
    have alt : l=m ∨ l=u ∨ l=v := by omega
    rcases alt with h|h|h <;> subst l
    · have z := (G.dims m u v mu mv uv).1; linarith
    · exact Or.inr (Or.inl ⟨rfl,e.trans (G.dims u v m uv mu.symm mv.symm).2.1⟩)
    · exact Or.inr (Or.inr ⟨rfl,e.trans (G.dims v u m uv.symm mv.symm mu.symm).2.1⟩)

/-- Six upright triangles cannot fill three strict boundary gaps in a perfect dissection,
independently of the number of inverted tiles. -/
theorem strict_six_uprights_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l,T l)=convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i∈T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    (strict : ∀ i j, i≠j → t i+t j<1)
    (card : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card≤6) : False := by
  classical
  obtain ⟨G⟩ := any_strict_boundary_config b t f T side shape cov dis per corn unique hL sides strict card
  obtain ⟨inj,small,_⟩ := corner_scales b T f t dis per corn
  have rank : ∃ i j k : Fin 3, t i<t j ∧ t j<t k := by
    have n01 := inj.ne (show (0:Fin 3)≠1 by decide)
    have n12 := inj.ne (show (1:Fin 3)≠2 by decide)
    have n02 := inj.ne (show (0:Fin 3)≠2 by decide)
    rcases lt_or_gt_of_ne n01 with h|h <;> rcases lt_or_gt_of_ne n12 with g|g <;>
      rcases lt_or_gt_of_ne n02 with e|e <;>
      first | exact ⟨0,1,2,by linarith,by linarith⟩ | exact ⟨0,2,1,by linarith,by linarith⟩
            | exact ⟨1,0,2,by linarith,by linarith⟩ | exact ⟨1,2,0,by linarith,by linarith⟩
            | exact ⟨2,0,1,by linarith,by linarith⟩ | exact ⟨2,1,0,by linarith,by linarith⟩
  obtain ⟨i,j,k,lessIJ,lessJK⟩ := rank
  have ij : i≠j := fun h => lessIJ.ne (congrArg t h)
  have jk : j≠k := fun h => lessJK.ne (congrArg t h)
  have ik : i≠k := fun h => (lessIJ.trans lessJK).ne (congrArg t h)
  have ori := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  obtain ⟨d,nu,hx⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis
    (fun a => ⟨(corn a).1,small a,(corn a).2.2⟩) i k ik
  obtain ⟨D⟩ := (ori d).resolve_left nu
  have sub : T d ⊆ convexHull ℝ (range b) := cov ▸ subset_iUnion _ d
  obtain ⟨jcap,caps⟩ := D.boundary_caps sub hx (show b.coord j (cutPoint b t i k)=0 by simp [cut_coord,ij.symm,jk])
  have dc : D.a k=t i := by simpa [cut_coord,ik.symm] using caps k jk.symm
  have dg : D.g=t i := by
    have wle := (D.width_le_cap sub k).trans_eq dc
    have cover := down_edge_covered shape cov dis ori D ij.symm jk ik
    obtain ⟨z,_⟩ := mem_iUnion.mp (cover (left_mem_segment ℝ _ _))
    obtain ⟨V,vh⟩ := z.property
    have pos : 0<V.a j := by rw [vh,jcap]; exact D.pos
    rcases source_on_strict_side G corn ij.symm jk ik V pos with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;>
      linarith [strict i j ij]
  have cover := down_edge_covered shape cov dis ori D ik.symm jk.symm ij
  have entire {x : Plane} (h : x∈segment ℝ (D.v i) (D.v j)) : x∈T (G.p j) := by
    obtain ⟨z,hm⟩ := mem_iUnion.mp (cover h)
    obtain ⟨U,uh⟩ := z.property
    have eq : U.a k=t i := uh.trans dc
    rcases source_on_strict_side G corn ik.symm jk.symm ij U (eq ▸ (corn i).1)
      with ⟨_,hh⟩ | ⟨_,hh⟩ | ⟨e,_⟩
    · exfalso; linarith [strict i k ik]
    · exfalso; linarith
    · exact e ▸ hm
  have L := ((G.U j).mem_iff _).1 (entire (left_mem_segment ℝ _ _)) i
  have H := (G.U j).upper_bound i _ (entire (right_mem_segment ℝ _ _))
  rw [D.coords,if_pos rfl] at L
  rw [D.coords,if_neg ij] at H
  have le : t i ≤ (G.U j).g := by linarith
  have gap : t i < (G.U j).g := by
    apply lt_of_le_of_ne le
    intro e
    let C := (UpTriangle.corner b i (t i) (corn i).1).castSet (corn i).2.2.symm
    have w : C.g=t i := UpTriangle.castSet_g ..
    obtain ⟨v,hv⟩ := C.translate_of_equal_width (G.U j) (w.trans e)
    exact per _ _ (fun he => G.p_out j ⟨i,he⟩) v hv
  have low := lower_max_sum (G.U j) (G.U k) (dis _ _ (G.p_inj.ne jk))
  have I := G.dims j i k ij.symm jk ik
  have K := G.dims k i j ik.symm jk.symm ij
  rw [sum_at_three _ ij ik jk,I.1,I.2.1,I.2.2.1,K.1,K.2.1,K.2.2.1] at low
  rw [max_eq_left lessJK.le,max_eq_right (corn i).1.le,max_eq_left (corn i).1.le] at low
  linarith [I.2.2.2]

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

/-- When each of three directions has three distinct, singly supplied upright edge levels,
four inverted tiles cannot cover all the matching sides. -/
theorem four_inverted_three_single_levels {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (T : Fin n → Set Plane) (side : Fin n → ℕ) (shape : ∀ i, IsEquilateralTriangle (side i : ℝ) (T i))
    (cov : (⋃ i,T i)=convexHull ℝ (range b))
    (dis : ∀ i j, i≠j → Disjoint (interior (T i)) (interior (T j)))
    (per : ∀ i j, i≠j → ∀ w : Plane, T j ≠ (fun x => x+w) '' T i)
    (card : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4)
    (D : ∀ d : {d : Fin n // ¬Nonempty (UpTriangle b (T d))}, DownTriangle b (T d.val))
    (levels : ∀ k : Fin 3, ∃ (z : Fin 3→Fin n) (W : ∀ r, UpTriangle b (T (z r))),
      (∀ r, 0<(W r).a k ∧ (W r).a k<1) ∧ Function.Injective (fun r => (W r).a k) ∧
      ∀ r j (V : UpTriangle b (T j)), V.a k=(W r).a k → j=z r) : False := by
  classical
  let E := {d : Fin n // ¬Nonempty (UpTriangle b (T d))}
  let M (k : Fin 3) (d : E) := ∃ j, ∃ U : UpTriangle b (T j), U.a k=(D d).a k ∧
    T j ∩ {x | b.coord k x=U.a k} = T d.val ∩ {x | b.coord k x=U.a k}
  have sameWidth (k) (d : E) {j} (U : UpTriangle b (T j)) (h : U.a k=(D d).a k)
      (face : T j ∩ {x | b.coord k x=U.a k} = T d.val ∩ {x | b.coord k x=U.a k}) : U.g=(D d).g := by
    obtain ⟨l,lk⟩ := exists_ne k
    obtain ⟨a,c⟩ := base_widths U (D d) lk h face
    linarith
  have axis (k l : Fin 3) (d : E) (a : M k d) (c : M l d) : k=l := by
    by_contra ne
    obtain ⟨j,U,uk,uc⟩ := a
    obtain ⟨m,V,vl,vc⟩ := c
    have e := (sameWidth k d U uk uc).trans (sameWidth l d V vl vc).symm
    have jm : j=m := by
      by_contra je
      obtain ⟨v,eq⟩ := U.translate_of_equal_width V e
      exact per j m je v eq
    subst m
    have low := (base_widths U (D d) (Ne.symm ne) uk uc).1
    have eq := U.lower_unique V l
    linarith [(D d).pos]
  have row (k : Fin 3) : ∃ d e : E, d≠e ∧ M k d ∧ M k e := by
    obtain ⟨z,W,pos,inj,uniq⟩ := levels k
    have hit (r : Fin 3) : ∃ d : E, (D d).a k=(W r).a k := by
      obtain ⟨d,h⟩ := up_opposite_exists b T side shape cov dis (W r) (pos r).1
      exact ⟨d,upperContact_unique ((D d).capContact k) h⟩
    obtain ⟨a,c,_,d,e,de,hd,he,ud,ue⟩ :=
      two_single_levels card (fun (d : E) => (D d).a k) (fun r => (W r).a k) inj hit
    have one (r) (d : E) (h : (D d).a k=(W r).a k) (un : ∀ e : E,(D e).a k=(W r).a k → e=d) : M k d := by
      refine ⟨z r,W r,h.symm,?_⟩
      apply match_upright_level b k (pos r).1 (pos r).2 shape cov dis _ _ (W r) rfl
        (h ▸ (D d).capContact k) (uniq r)
      · intro j nu
        exact ⟨_,(D ⟨j,nu⟩).capContact k⟩
      · intro j nu ce
        let e : E := ⟨j,nu⟩
        exact congrArg Subtype.val (un e (upperContact_unique ((D e).capContact k) ce))
    exact ⟨d,e,de,one a d hd ud,one c e he ue⟩
  choose d e de hd he using row
  let F (p : Fin 3 × Bool) := if p.2 then d p.1 else e p.1
  have fm (p) : M p.1 (F p) := by
    rcases p with ⟨k,s⟩
    cases s <;> simp [F,hd,he]
  have fi : Function.Injective F := by
    rintro ⟨k,a⟩ ⟨l,c⟩ h
    have kl := axis k l (F (k,a)) (fm (k,a)) (h ▸ fm (l,c))
    subst l
    cases a <;> cases c <;> first | rfl | exact (de k h).elim | exact (de k h.symm).elim
  have bound := Fintype.card_le_of_injective F fi
  have ce : Fintype.card E=4 := card
  simp [ce] at bound

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

/-- Three open outer-side gaps cannot occur with six upright and four inverted tiles. -/
theorem strict_six_up_four_down_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l)=convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j, b i∈T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    (strict : ∀ i j, i≠j → t i+t j<1)
    (upCard : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card ≤ 6)
    (dnCard : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4) : False := by
  classical
  obtain ⟨G⟩ := any_strict_boundary_config b t f T side shape cov dis per corn unique hL sides strict upCard
  obtain ⟨inj,small,_⟩ := corner_scales b T f t dis per corn
  let E := {d : Fin n // ¬Nonempty (UpTriangle b (T d))}
  have ori := orientations_of_tiling b shape cov dis (corn 0).1.ne' (corn 0).2.2
  let D (d : E) := Classical.choice ((ori d.val).resolve_left d.property)
  exact four_inverted_three_single_levels b T side shape cov dis per dnCard D
    (strict_levels_every_axis G corn inj small)

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem ordered_filled_side {t : Fin 3 → ℝ} (inj : Function.Injective t)
    (pair : ∀ i j,i≠j → t i+t j≤1) (h : ¬∀ i j,i≠j → t i+t j<1) :
    ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ t i+t j=1 ∧ t j<t i ∧ t i+t k<1 ∧ t j+t k<1 := by
  push Not at h
  obtain ⟨x,y,ne,ge⟩ := h
  have sat := le_antisymm (pair x y ne) ge
  obtain ⟨i,j,ij,eq,lt⟩ : ∃ i j : Fin 3, i≠j ∧ t i+t j=1 ∧ t j<t i := by
    rcases lt_or_gt_of_ne (inj.ne ne) with h|h
    · exact ⟨y,x,ne.symm,by linarith,h⟩
    · exact ⟨x,y,ne,sat,h⟩
  obtain ⟨k,ki,kj⟩ : ∃ k : Fin 3,k≠i ∧ k≠j := by fin_cases i <;> fin_cases j <;> decide
  refine ⟨i,j,k,ij,ki.symm,kj.symm,eq,lt,?_,?_⟩
  · apply lt_of_le_of_ne (pair i k ki.symm)
    intro h; exact inj.ne kj (by linarith)
  · apply lt_of_le_of_ne (pair j k kj.symm)
    intro h; exact inj.ne ki (by linarith)

theorem four_inverted_required {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l) = convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j,b i∈T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L) :
    4≤Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))} := by
  classical
  have three := (upright_counts b t f T side shape cov dis per corn unique hL sides).2
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have cs (l) := And.intro (corn l).1 (And.intro (small l) (corn l).2.2)
  apply Nat.le_of_not_gt
  intro lt
  have exactCard : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=3 := by
    rw [Fintype.card_subtype] at lt ⊢
    omega
  by_cases h : ∀ i j,i≠j → t i+t j<1
  · exact three_down_strict_impossible b t f T side shape cov dis per cs exactCard inj h
  · obtain ⟨i,j,k,ij,ik,jk,sat,larger,gik,gjk⟩ := ordered_filled_side inj pair h
    exact sealed_three_inverted_impossible b t f T side shape cov dis per cs pair exactCard i j k ij ik jk sat larger gik gjk

theorem ten_configuration (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin 10) (T : Fin 10 → Set Plane) (side : Fin 10 → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l) = convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j,b i∈T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L) :
    (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=6 ∧
    Fintype.card {d : Fin 10 // ¬Nonempty (UpTriangle b (T d))}=4 ∧
    ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ t i+t j=1 ∧ t j<t i ∧ t i+t k<1 ∧ t j+t k<1 := by
  classical
  have six := six_uprights_required b t f T side shape cov dis per corn unique hL sides
  have four := four_inverted_required b t f T side shape cov dis per corn unique hL sides
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 10)))
    (p := fun i => Nonempty (UpTriangle b (T i)))
  simp only [Finset.card_univ,Fintype.card_fin] at total
  rw [Fintype.card_subtype] at four
  have sixEq : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=6 := by omega
  have fourEq : Fintype.card {d : Fin 10 // ¬Nonempty (UpTriangle b (T d))}=4 := by
    rw [Fintype.card_subtype]; omega
  refine ⟨sixEq,fourEq,?_⟩
  obtain ⟨inj,_,pair⟩ := corner_scales b T f t dis per corn
  apply ordered_filled_side inj pair
  intro h
  exact strict_six_up_four_down_impossible b t f T side shape cov dis per corn unique hL sides h sixEq.le fourEq

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

/-- Six upright tiles force a completely filled side and an interior upright tile. -/
theorem six_only_interior {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l)=convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j,b i∈T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L)
    (num : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=6) :
    ∃ i j k : Fin 3, i≠j ∧ i≠k ∧ j≠k ∧ t i+t j=1 ∧ t j<t i ∧ t i+t k<1 ∧ t j+t k<1 ∧
      Nonempty (SealedInteriorConfig b t f T i j k) := by
  classical
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have cs (l) := And.intro (corn l).1 (And.intro (small l) (corn l).2.2)
  have strict := fun h => strict_six_uprights_impossible b t f T side shape cov dis per corn unique hL sides h num.le
  obtain ⟨i,j,k,ij,ik,jk,sat,gt,gik,gjk⟩ := ordered_filled_side inj pair strict
  obtain ⟨G⟩ := sealed_six_owners b t f T side shape cov dis per corn unique hL sides ij ik jk gik gjk num
  have bal (a c d : Fin 3) (ac : a≠c) (ad : a≠d) (cd : c≠d) := boundary_six_balance b t f T
    shape cov dis corn small G.P G.Q G.R G.pout G.qout G.rout G.pq G.pr G.qr G.exhaust ac ad cd
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  refine ⟨i,j,k,ij,ik,jk,sat,gt,gik,gjk,?_⟩
  rcases classify_sealed_six ij ik jk G dis (fun _ out U l => clipped_up_bounds res out U l)
    (fun l => (corn l).1) sat bal with h|h|h
  · exact h
  · exact (sealed_split_impossible b t f T side shape cov dis per cs inj pair ij ik jk sat gik gjk h.some).elim
  · exact (sealed_split_impossible b t f T side shape cov dis per cs inj pair ij.symm jk ik
      (by linarith) gjk gik h.some).elim

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653
namespace TriLower

/-- With six upright tiles, the first and last cuts on the two open sides already
exclude the remaining strictly interior upright. -/
theorem all_interior_six_constraints_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3 → ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ba : t j<t i) (cb : t k<t j) (sat : t i+t j=1)
    (G : SealedInteriorConfig b t f T i j k)
    (i_ab : G.U.a i+G.U.g=t j) (k_ab : G.U.a k≤t j) (j_ab : G.U.a k<t j → G.U.a j+G.U.g=t i) :
    False := by
  classical
  let C (l) := (UpTriangle.corner b l (t l) (corn l).1).castSet (corn l).2.2.symm
  have ca (l r) : (C l).a r=(1-t l)*(if r=l then 1 else 0) := UpTriangle.castSet_a ..
  have cg (l) : (C l).g=t l := UpTriangle.castSet_g ..
  have neq {a c : Fin n} (ac : a≠c) (A : UpTriangle b (T a)) (B : UpTriangle b (T c)) : A.g≠B.g := by
    intro e
    obtain ⟨v,hv⟩ := A.translate_of_equal_width B e
    exact per _ _ ac v hv
  obtain ⟨pi,pj,pk,pw⟩ := G.Pcoords
  obtain ⟨qi,qj,qk,qw⟩ := G.Qcoords
  have cp := (corn k).1
  have ub {v} (out : v∉range f) (V : UpTriangle b (T v)) (l) : V.a l+V.g≤1-t l := by
    have vm := (Set.ext_iff.mp V.hull _).mpr (subset_convexHull ℝ _ (mem_range_self l))
    have h : V.v l∈clipped b t := res ▸ mem_iUnion.mpr ⟨⟨v,out⟩,vm⟩
    simpa [V.coords] using (h l).2
  obtain ⟨xnc,ync⟩ := sealed_interior_unique_sides b t f T side shape cov dis per corn res i j k ij ik jk ba cb sat G
  have gr : 1 ≤ max (G.P.a i) (G.Q.a i)+max (G.P.a j) (G.Q.a j)+max (G.P.a k) (G.Q.a k) :=
    by have o := lower_max_sum G.P G.Q (dis _ _ G.pq); rwa [sum_at_three _ ij ik jk] at o
  rw [pi,pj,pk,qi,qj,qk,max_eq_left cp.le,max_eq_right cp.le,max_eq_left ba.le] at gr
  have psmall : G.P.g<t k := by
    apply lt_of_le_of_ne (by linarith)
    intro e
    exact neq (fun h => G.pout ⟨k,h.symm⟩) G.P (C k) (e.trans (cg k).symm)
  let nodes : Fin 6→Fin n := ![f i,f j,f k,G.p,G.q,G.e]
  let Hx : Fin 6→ℝ := ![t j,0,0,t k,0,G.U.a i]
  let Hy : Fin 6→ℝ := ![0,t i,0,0,t k,G.U.a j]
  let Hz : Fin 6→ℝ := ![0,0,1-t k,t i,t j,G.U.a k]
  have tags (v) (V : UpTriangle b (T v)) :
      ∃ r : Fin 6, v=nodes r ∧ V.a i=Hx r ∧ V.a j=Hy r ∧ V.a k=Hz r := by
    rcases G.exhaust v ⟨V⟩ with ⟨l,rfl⟩|rfl|rfl|rfl
    · have a (m) := (V.lower_unique (C l) m).trans (ca l m)
      have cl : l=i ∨ l=j ∨ l=k := by omega
      rcases cl with h|h|h <;> subst l
      · exact ⟨0,rfl,by simpa [Hx,sat,show 1-t i=t j by linarith] using a i,
          by simpa [Hy,ij.symm] using a j,by simpa [Hz,ik.symm] using a k⟩
      · exact ⟨1,rfl,by simpa [Hx,ij] using a i,by simpa [Hy,show 1-t j=t i by linarith] using a j,
          by simpa [Hz,jk.symm] using a k⟩
      · exact ⟨2,rfl,by simpa [Hx,ik] using a i,by simpa [Hy,jk] using a j,by simpa [Hz] using a k⟩
    · exact ⟨3,rfl,(V.lower_unique G.P i).trans pi,(V.lower_unique G.P j).trans pj,(V.lower_unique G.P k).trans pk⟩
    · exact ⟨4,rfl,(V.lower_unique G.Q i).trans qi,(V.lower_unique G.Q j).trans qj,(V.lower_unique G.Q k).trans qk⟩
    · exact ⟨5,rfl,V.lower_unique G.U i,V.lower_unique G.U j,V.lower_unique G.U k⟩
  have ori := orientations_of_tiling b shape cov dis (corn i).1.ne' (corn i).2.2
  have cut {r s : Fin 3} (rs : r≠s) : ∃ d, ∃ D : DownTriangle b (T d), cutPoint b t r s ∈T d := by
    obtain ⟨d,nu,h⟩ := cutPoint_in_nonup b t T f (fun z => equilateral_closed (shape z)) cov dis corn r s rs
    exact ⟨d,(ori d).resolve_left nu |>.some,h⟩
  have sub (d): T d⊆convexHull ℝ (range b) := cov ▸ subset_iUnion _ d
  -- At the cut next to C on BC, the inverted width cannot equal C's corner scale.
  obtain ⟨d,D,cd⟩ := cut jk.symm
  obtain ⟨dx,dc⟩ := D.boundary_caps (sub d) cd (show b.coord i (cutPoint b t k j)=0 by simp [cut_coord,ik,ij])
  have dy : D.a j=t k := by simpa [cut_coord,jk] using dc j ij.symm
  have wle := (D.width_le_cap (sub d) j).trans_eq dy
  have wlt : D.g<t k := by
    apply lt_of_le_of_ne wle
    intro h
    have bound := sole_supplier_bounds_width shape cov dis ori D G.P i (by
      intro v V hl
      obtain ⟨r,eq,rh,_,_⟩ := tags v V
      fin_cases r <;> simp [nodes,Hx] at eq rh <;> first | exact eq | (exfalso; linarith only [hl,rh,dx,h,cp,cb]) | exact (xnc (by linarith only [hl,rh,dx,h])).elim)
    linarith
  obtain ⟨u,U,du⟩ := some_supplier_at_cap shape cov dis ori D i
  have onlyE (v) (V : UpTriangle b (T v)) (vh : V.a i=D.a i) : v=G.e ∧ V.a i=G.U.a i := by
    obtain ⟨r,eq,rh,_,_⟩ := tags v V
    fin_cases r <;> simp [nodes,Hx] at eq rh <;> first | exact ⟨eq,rh⟩ | (exfalso; linarith only [vh,rh,dx,wlt,D.pos,cb])
  have xeq := (onlyE u U du).2
  have XE := sole_supplier_bounds_width shape cov dis ori D G.U i (fun v V h => (onlyE v V h).1)
  have xlt : G.U.a i<t k := by linarith
  have xwidth : G.U.a i≤G.U.g := by linarith
  -- On AC the cut next to A has cap a; the single gap owner spans that level.
  obtain ⟨z,Z,hit⟩ := cut ik
  obtain ⟨zy,zc⟩ := Z.boundary_caps (sub z) hit (show b.coord j (cutPoint b t i k)=0 by simp [cut_coord,ij.symm,jk])
  have zcap : Z.a k=t i := by simpa [cut_coord,ik.symm] using zc k jk.symm
  have zp := sole_supplier_bounds_width shape cov dis ori Z G.P k (by
    intro v V vh
    obtain ⟨r,eq,_,_,rh⟩ := tags v V
    fin_cases r <;> simp [nodes,Hz] at eq rh <;> first | exact eq | (exfalso; linarith only [vh,rh,zcap,sat,ba,cb,k_ab,cp]))
  obtain ⟨v,V,vh⟩ := some_supplier_at_cap shape cov dis ori Z j
  obtain ⟨r,_,_,rh,_⟩ := tags v V
  have yz : G.U.a j=Z.g := by fin_cases r <;> simp [Hy] at rh <;> linarith only [rh,vh,zy,zp,psmall,ba,cb,Z.pos]
  have ylt : G.U.a j<t k := by linarith
  have lp := lower_max_sum G.U G.P (dis _ _ G.pe.symm)
  have lq := lower_max_sum G.U G.Q (dis _ _ G.qe.symm)
  rw [sum_at_three _ ij ik jk,pi,pj,pk,max_eq_right xlt.le,max_eq_left (G.inward j).le,
    max_eq_right (le_trans k_ab ba.le)] at lp
  rw [sum_at_three _ ij ik jk,qi,qj,qk,max_eq_left (G.inward i).le,max_eq_right ylt.le,max_eq_right k_ab] at lq
  have y : G.U.a j=t j-t k := by linarith
  have x : t i-t k≤G.U.a i := by linarith
  have base : G.U.a k=t j := by
    apply k_ab.antisymm
    by_contra! h
    have je := j_ab h
    linarith
  have su := G.U.sum_lower
  rw [sum_at_three _ ij ik jk] at su
  have eqq : G.U.g=G.Q.g := by
    have hi := ub G.eout G.U k
    linarith
  exact neq (Ne.symm G.qe) G.U G.Q eqq

theorem sealed_interior_six_impossible {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane)
    (t : Fin 3 → ℝ) (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ v, IsEquilateralTriangle (side v : ℝ) (T v))
    (cov : (⋃ v,T v)=convexHull ℝ (range b))
    (dis : ∀ u v, u≠v → Disjoint (interior (T u)) (interior (T v)))
    (per : ∀ u v, u≠v → ∀ w : Plane, T v ≠ (fun x=>x+w) '' T u)
    (corn : ∀ l, 0<t l ∧ t l<1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (res : clipped b t = ⋃ z : {z : Fin n // z ∉ range f}, T z.val)
    (i j k : Fin 3) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ba : t j<t i) (cb : t k<t j) (sat : t i+t j=1)
    (G : SealedInteriorConfig b t f T i j k)
    : False := by
  obtain ⟨hi,hk,hj⟩ := sealed_interior_ab_constraints b t f T side shape cov dis per corn res i j k ij ik jk ba cb sat G
  exact all_interior_six_constraints_impossible b t f T side shape cov dis per corn res i j k ij ik jk ba cb sat G hi hk hj

end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem seven_uprights_required {n : ℕ} (b : AffineBasis (Fin 3) ℝ Plane) (t : Fin 3 → ℝ)
    (f : Fin 3 ↪ Fin n) (T : Fin n → Set Plane) (side : Fin n → ℕ)
    (shape : ∀ l, IsEquilateralTriangle (side l : ℝ) (T l))
    (cov : (⋃ l, T l)=convexHull ℝ (range b))
    (dis : ∀ e d, e≠d → Disjoint (interior (T e)) (interior (T d)))
    (per : ∀ e d, e≠d → ∀ w : Plane, T d ≠ (fun x => x+w) '' T e)
    (corn : ∀ l, 0<t l ∧ t l≤1 ∧ T (f l)=homothety (b l) (t l) '' convexHull ℝ (range b))
    (unique : ∀ i j,b i∈T j → j=f i)
    {L : ℝ} (hL : 0<L) (sides : ∀ i j, i≠j → dist (b i) (b j)=L) :
    7≤(Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card := by
  classical
  have six := six_uprights_required b t f T side shape cov dis per corn unique hL sides
  apply Nat.le_of_not_gt
  intro lt
  have num : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=6 := by omega
  obtain ⟨i,j,k,ij,ik,jk,sat,ba,gik,_,⟨G⟩⟩ := six_only_interior b t f T side shape cov dis per corn unique hL sides num
  obtain ⟨_,small,pair⟩ := corner_scales b T f t dis per corn
  exact sealed_interior_six_impossible b t f T side shape cov dis per
    (fun l => ⟨(corn l).1,small l,(corn l).2.2⟩) (clipped_eq_residual b t f T side shape cov dis corn small pair)
    i j k ij ik jk ba (by linarith) sat G
end TriLower
end

section
open Set AffineMap OMA.S_oeis_a290653 Classical
namespace TriLower

theorem twelve_le_of_dissection {n : ℕ} (hn : 2≤n) (d : HasPerfectDissection n) : 12≤n := by
  classical
  obtain ⟨b,side,T,f,t,shape,cov,dis,per,corn,unique,L,hL,sides⟩ := dissection_corners_equilateral hn d
  have seven := seven_uprights_required b t f T side shape cov dis per corn unique hL sides
  have four := four_inverted_required b t f T side shape cov dis per corn unique hL sides
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => Nonempty (UpTriangle b (T i)))
  simp only [Finset.card_univ,Fintype.card_fin] at total
  rw [Fintype.card_subtype] at four
  apply Nat.le_of_not_gt
  intro lt
  have up : (Finset.univ.filter (fun z => Nonempty (UpTriangle b (T z)))).card=7 := by omega
  have dn : Fintype.card {d : Fin n // ¬Nonempty (UpTriangle b (T d))}=4 := by rw [Fintype.card_subtype]; omega
  by_cases h : ∀ i j,i≠j → t i+t j<1
  · exact strict_seven_upright_four_inverted b t f T side shape cov dis per corn unique hL sides h up dn
  obtain ⟨inj,small,pair⟩ := corner_scales b T f t dis per corn
  have cs (l) := And.intro (corn l).1 (And.intro (small l) (corn l).2.2)
  have res := clipped_eq_residual b t f T side shape cov dis corn small pair
  obtain ⟨i,j,k,ij,ik,jk,sat,ba,gik,gjk⟩ := ordered_filled_side inj pair h
  rcases normalized_sealed_seven b t f T side shape cov dis per corn unique hL sides ij ik jk gik gjk sat ba up with two|one|one
  · exact sealed_two_interior_four_down_impossible b t f T side shape cov dis per corn ij ik jk ba (by linarith) sat two.some dn
  · exact sealed_seven_one_interior_impossible shape cov dis per cs res ij ik jk inj sat gik gjk one.some dn
  · exact sealed_seven_one_interior_impossible shape cov dis per cs res ij.symm jk ik inj (by linarith) gjk gik one.some dn

end TriLower
end

theorem OMA.solution : OMA.R_oeis_a290653_R1_H2_R1.H1 := by
  intro n hn hmax candidate
  have bound := TriLower.twelve_le_of_dissection (by omega) candidate
  omega
