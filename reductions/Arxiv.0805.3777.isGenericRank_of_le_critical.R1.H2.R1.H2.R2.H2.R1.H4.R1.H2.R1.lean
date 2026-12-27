import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! The seven-slice seeds reduce to finite tangent blocks. For the other
slice counts a rounding condition removes widths where the preceding
width already supplies the tangent witness. -/



namespace TangentGrid

open MvPolynomial Matrix Finset

private abbrev Row (a b c : ℕ) := Fin a × Fin b × Fin c
private abbrev Col (a b c r : ℕ) := Fin r × (Fin a ⊕ (Fin b ⊕ Fin c))

private def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k, T i j k = ∑ t,
        (u t i * (y t j * z t k) + x t i * (v t j * z t k) + x t i * (y t j * w t k))

private def tangent {K : Type} [Semiring K] {a b c r : ℕ}
    (p : Col a b c r → K) : Matrix (Row a b c) (Col a b c r) K :=
  fun (i,j,k) (t,l) => match l with
    | .inl l => if i = l then p (t,.inr (.inl j)) * p (t,.inr (.inr k)) else 0
    | .inr (.inl l) => if j = l then p (t,.inl i) * p (t,.inr (.inr k)) else 0
    | .inr (.inr l) => if k = l then p (t,.inl i) * p (t,.inr (.inl j)) else 0

theorem spans_of_surjective {a b c r : ℕ} {p : Col a b c r → ℂ}
    (hp : Function.Surjective (tangent p).mulVec) : Spans a b c r := by
  refine ⟨fun t i => p (t,.inl i), fun t j => p (t,.inr (.inl j)),
    fun t k => p (t,.inr (.inr k)), ?_⟩
  intro T
  obtain ⟨v,hv⟩ := hp (fun (i,j,k) => T i j k)
  refine ⟨fun t i => v (t,.inl i), fun t j => v (t,.inr (.inl j)),
    fun t k => v (t,.inr (.inr k)), ?_⟩
  intro i j k
  have he : (tangent p).mulVec v (i,j,k) = T i j k := congrFun hv (i,j,k)
  rw [← he]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  simp [tangent, Fintype.sum_sum_type, ite_mul, Finset.sum_ite_eq]
  ring

private structure Layout (a b c r d e f : ℕ) where
  x : Fin a → Fin d
  y : Fin b → Fin e
  z : Fin c → Fin f
  point : Fin r → Row d e f

variable {a b c r d e f : ℕ}

private def Layout.row (L : Layout a b c r d e f) : Row a b c → Row d e f :=
  fun (i,j,k) => (L.x i,L.y j,L.z k)

private def Layout.col (L : Layout a b c r d e f) : Col a b c r → Row d e f :=
  fun (t,l) => match l with
    | .inl i => (L.x i,(L.point t).2.1,(L.point t).2.2)
    | .inr (.inl j) => ((L.point t).1,L.y j,(L.point t).2.2)
    | .inr (.inr k) => ((L.point t).1,(L.point t).2.1,L.z k)

private def Layout.restrict {K : Type} [Zero K] (L : Layout a b c r d e f)
    (p : Col a b c r → K) (j : Col a b c r) : K :=
  if L.col j = L.point j.1 then p j else 0

private abbrev Layout.BlockRow (L : Layout a b c r d e f) (s : Row d e f) :=
  {i // L.row i = s}

private abbrev Layout.BlockCol (L : Layout a b c r d e f) (s : Row d e f) :=
  {j // L.col j = s}

private def Layout.block {K : Type} [Semiring K] (L : Layout a b c r d e f) (s : Row d e f)
    (p : Col a b c r → K) : Matrix (L.BlockRow s) (L.BlockCol s) K :=
  (tangent (L.restrict p)).submatrix Subtype.val Subtype.val

theorem Layout.map_block {K K' : Type} [Semiring K] [Semiring K'] (F : K →+* K')
    (L : Layout a b c r d e f) (s : Row d e f) (p : Col a b c r → K) :
    (L.block s p).map F = L.block s (F ∘ p) := by
  ext x y
  obtain ⟨⟨i,j,k⟩,hi⟩ := x
  obtain ⟨⟨t,l⟩,ht⟩ := y
  rcases l with l | l | l <;>
    simp only [Layout.block, Matrix.submatrix_apply, Matrix.map_apply, tangent] <;>
    split <;> simp only [Layout.restrict, apply_ite, Function.comp_apply, map_mul, map_zero] <;>
    split <;> split <;> simp_all

theorem Layout.zero_off {K : Type} [Semiring K]
    (L : Layout a b c r d e f) (p : Col a b c r → K)
    (row : Row a b c) (col : Col a b c r) (h : L.row row ≠ L.col col) :
    tangent (L.restrict p) row col = 0 := by
  obtain ⟨i,j,k⟩ := row
  obtain ⟨t,l⟩ := col
  rcases l with l | l | l <;>
    simp only [tangent] <;> split <;> (try rfl) <;> subst l <;>
    simp_all [Layout.restrict, Layout.row, Layout.col, Prod.ext_iff] <;> grind

private theorem Layout.simultaneous (L : Layout a b c r d e f)
    (h : ∀ s, ∃ p : Col a b c r → ℂ, Function.Surjective (L.block s p).mulVec) :
    ∃ p : Col a b c r → ℂ, ∀ s, Function.Surjective (L.block s p).mulVec := by
  classical
  have localMinor (s : Row d e f) :
      ∃ P : MvPolynomial (Col a b c r) ℂ, P ≠ 0 ∧ ∀ p, eval p P ≠ 0 →
        Function.Surjective (L.block s p).mulVec := by
    obtain ⟨p,hp⟩ := h s
    obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hp
    let M := L.block s (X : Col a b c r → MvPolynomial (Col a b c r) ℂ)
    let D := M * B.map (C : ℂ →+* MvPolynomial (Col a b c r) ℂ)
    have specialize (q : Col a b c r → ℂ) : eval q D.det = (L.block s q * B).det := by
      have hM : M.map (eval q) = L.block s q := by
        simpa only [M, MvPolynomial.eval_X, Function.comp_def] using
          L.map_block (eval q) s (X : Col a b c r → MvPolynomial (Col a b c r) ℂ)
      have hB' : (B.map (C : ℂ →+* MvPolynomial (Col a b c r) ℂ)).map (eval q) = B := by
        ext i j
        simp [Matrix.map_apply]
      rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hM, hB']
    have hv : eval p D.det = 1 := by rw [specialize, hB, Matrix.det_one]
    refine ⟨D.det, ?_, ?_⟩
    · intro hD
      rw [hD, map_zero] at hv
      exact zero_ne_one hv
    intro q hq
    rw [specialize] at hq
    have hs : Function.Surjective (L.block s q * B).mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hq))
    intro y
    obtain ⟨z,hz⟩ := hs y
    exact ⟨B.mulVec z, (Matrix.mulVec_mulVec _ _ _).trans hz⟩
  choose P hP hgood using localMinor
  have hn : (∏ s, P s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hP s
  obtain ⟨p,hp⟩ : ∃ p, eval p (∏ s, P s) ≠ 0 := by
    by_contra! hz
    exact hn (MvPolynomial.funext (by simpa only [map_zero] using hz))
  have hp' : (∏ s, eval p (P s)) ≠ 0 := by simpa only [map_prod] using hp
  exact ⟨p, fun s => hgood s p (Finset.prod_ne_zero_iff.mp hp' s (Finset.mem_univ _))⟩

theorem Layout.spans (L : Layout a b c r d e f)
    (h : ∀ s, ∃ p : Col a b c r → ℂ, Function.Surjective (L.block s p).mulVec) :
    Spans a b c r := by
  classical
  obtain ⟨p,hp⟩ := L.simultaneous h
  apply spans_of_surjective (p := L.restrict p)
  intro T
  choose v hv using fun s => hp s (fun i => T i.val)
  refine ⟨fun j => v (L.col j) ⟨j,rfl⟩, ?_⟩
  funext i
  let g (j : Col a b c r) := tangent (L.restrict p) i j * v (L.col j) ⟨j,rfl⟩
  change (∑ j, g j) = T i
  have hsum : (∑ j ∈ Finset.univ.filter (fun j => L.col j = L.row i), g j) = ∑ j, g j := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro j _ hj
    have hn : L.col j ≠ L.row i := by simpa using hj
    simp [g, L.zero_off p i j (Ne.symm hn)]
  rw [← hsum, Finset.sum_subtype (p := fun j => L.col j = L.row i) _ (by simp)]
  have hi := congrFun (hv (L.row i)) ⟨i,rfl⟩
  change (∑ j : L.BlockCol (L.row i), _ ) = _
  rw [← hi]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨j,hj⟩ := j
  simp only [g, Matrix.submatrix_apply, Layout.block]
  congr 1
  generalize L.row i = s at hj ⊢
  subst s
  rfl


private theorem Layout.relabel (L : Layout a b c r d e f)
    (ex : Fin a ≃ Fin a) (ey : Fin b ≃ Fin b) (ez : Fin c ≃ Fin c)
    (ep : Fin r ≃ Fin r) (es : Row d e f ≃ Row d e f)
    (s : Row d e f)
    (hrow : ∀ (i : Row a b c),
      L.row (ex i.1, ey i.2.1, ez i.2.2) = es (L.row i))
    (hcol : ∀ (j : Col a b c r),
      L.col (ep j.1, (Equiv.sumCongr ex (Equiv.sumCongr ey ez)) j.2) = es (L.col j))
    (hpoint : ∀ t, L.point (ep t) = es (L.point t))
    (h : ∃ p : Col a b c r → ℂ, Function.Surjective (L.block (es s) p).mulVec) :
    ∃ p : Col a b c r → ℂ, Function.Surjective (L.block s p).mulVec := by
  obtain ⟨p,hp⟩ := h
  let er := Equiv.prodCongr ex (Equiv.prodCongr ey ez)
  let ec := Equiv.prodCongr ep (Equiv.sumCongr ex (Equiv.sumCongr ey ez))
  have hr (i : Row a b c) : L.row (er i) = es (L.row i) := hrow i
  have hc (j : Col a b c r) : L.col (ec j) = es (L.col j) := hcol j
  let R : L.BlockRow s ≃ L.BlockRow (es s) := Equiv.subtypeEquiv er
    (fun i => by simp only [hr, Equiv.apply_eq_iff_eq])
  let C : L.BlockCol s ≃ L.BlockCol (es s) := Equiv.subtypeEquiv ec
    (fun j => by simp only [hc, Equiv.apply_eq_iff_eq])
  have hres (j : Col a b c r) : L.restrict (p ∘ ec) j = L.restrict p (ec j) := by
    have he : L.point (ec j).1 = es (L.point j.1) := hpoint j.1
    simp only [Layout.restrict, hc, he, Function.comp_apply, Equiv.apply_eq_iff_eq]
  have ht (row : Row a b c) (col : Col a b c r) :
      tangent (L.restrict (p ∘ ec)) row col = tangent (L.restrict p) (er row) (ec col) := by
    obtain ⟨i,j,k⟩ := row
    obtain ⟨t,l⟩ := col
    rcases l with l | l | l <;>
      simp only [tangent, hres] <;> simp [er, ec]
  refine ⟨p ∘ ec, ?_⟩
  intro T
  obtain ⟨v,hv⟩ := hp (T ∘ R.symm)
  refine ⟨v ∘ C, ?_⟩
  funext i
  change (∑ j, tangent (L.restrict (p ∘ ec)) i.val j.val * v (C j)) = T i
  rw [← C.symm.sum_comp]
  simp only [ht, Equiv.apply_symm_apply]
  have hC (j : L.BlockCol (es s)) : ec (C.symm j).val = j.val :=
    congrArg Subtype.val (C.apply_symm_apply j)
  simp only [hC]
  have hR : (R i).val = er i.val := rfl
  simpa only [Matrix.mulVec, dotProduct, Layout.block, Matrix.submatrix_apply, Function.comp_apply, hR,
    Equiv.symm_apply_apply] using congrFun hv (R i)

end TangentGrid


namespace UniformTangentGrid

open MvPolynomial Matrix Finset

private abbrev Group (g : ℕ) := Fin g
private abbrev Slot := Fin 5
private abbrev Slice := Fin 7
private abbrev Label := Slice ⊕ (Slot ⊕ Slot)
private abbrev Point (g n : ℕ) := Group g × Group g × Fin n
private abbrev Param (g n : ℕ) := Point g n × Label
private abbrev Row := Slice × Slot × Slot
private abbrev Col (g n : ℕ) := (Fin n × Slice) ⊕ ((Group g × Fin n × Slot) ⊕ (Group g × Fin n × Slot))

variable {g n : ℕ}

private def first {K : Type} (f : Param g n → K) (p q : Group g) (s : Fin n) (i : Slice) : K :=
  f ((p,q,s),.inl i)

private def second {K : Type} (f : Param g n → K) (p q : Group g) (s : Fin n) (j : Slot) : K :=
  f ((p,q,s),.inr (.inl j))

private def third {K : Type} (f : Param g n → K) (p q : Group g) (s : Fin n) (k : Slot) : K :=
  f ((p,q,s),.inr (.inr k))

private def block {K : Type} [Semiring K] (p q : Group g) (f : Param g n → K) : Matrix Row (Col g n) K :=
  fun (i,j,k) c =>
    match c with
    | .inl (s,l) => if i = l then second f p q s j * third f p q s k else 0
    | .inr (.inl (u,s,l)) => if j = l then first f u q s i * third f u q s k else 0
    | .inr (.inr (v,s,l)) => if k = l then first f p v s i * second f p v s j else 0

theorem map_block {K K' : Type} [Semiring K] [Semiring K'] (F : K →+* K')
    (p q : Group g) (f : Param g n → K) :
    (block p q f).map F = block p q (F ∘ f) := by
  ext r c
  obtain ⟨i,j,k⟩ := r
  rcases c with ⟨s,l⟩ | ⟨u,s,l⟩ | ⟨v,s,l⟩ <;>
    simp only [block, Matrix.map_apply] <;> split <;> simp_all [first, second, third]

private lemma block_action (p q : Group g) (f : Param g n → ℂ) (v : Col g n → ℂ)
    (i : Slice) (j k : Slot) :
    (block p q f).mulVec v (i,j,k) =
      (∑ s, v (.inl (s,i)) * (second f p q s j * third f p q s k)) +
        (∑ u, ∑ s, first f u q s i * (v (.inr (.inl (u,s,j))) * third f u q s k)) +
        (∑ w, ∑ s, first f p w s i * (second f p w s j * v (.inr (.inr (w,s,k))))) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    block, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [add_assoc]
  congr 1
  · apply Finset.sum_congr rfl
    intro s _
    ring
  · congr 1 <;> apply Finset.sum_congr rfl <;> intro _ _ <;>
      apply Finset.sum_congr rfl <;> intro _ _ <;> ring

private lemma permuteBlock (p q p₀ q₀ : Group g) {f : Param g n → ℂ}
    (hf : Function.Surjective (block p₀ q₀ f).mulVec) :
    ∃ f' : Param g n → ℂ, Function.Surjective (block p q f').mulVec := by
  let e := Equiv.swap p p₀
  let d := Equiv.swap q q₀
  have hp : e p = p₀ := Equiv.swap_apply_left _ _
  have hq : d q = q₀ := Equiv.swap_apply_left _ _
  let f' : Param g n → ℂ := fun ((u,v,s),l) => f ((e u,d v,s),l)
  let c : Col g n ≃ Col g n := Equiv.sumCongr (Equiv.refl _)
    (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl _))
      (Equiv.prodCongr d (Equiv.refl _)))
  refine ⟨f', ?_⟩
  intro T
  obtain ⟨v,hv⟩ := hf T
  refine ⟨v ∘ c, ?_⟩
  funext ⟨i,j,k⟩
  change (∑ s, block p q f' (i,j,k) s * v (c s)) = T (i,j,k)
  have same (s : Col g n) : block p q f' (i,j,k) s = block p₀ q₀ f (i,j,k) (c s) := by
    rcases s with ⟨s,l⟩ | ⟨u,s,l⟩ | ⟨v,s,l⟩ <;>
      simp [block, first, second, third, c, f', hp, hq]
  rw [← c.symm.sum_comp]
  simp only [same, Equiv.apply_symm_apply]
  exact congrFun hv (i,j,k)

private lemma nonvanishing {p q : Group g} (f : Param g n → ℂ)
    (hf : Function.Surjective (block p q f).mulVec) :
    ∃ P : MvPolynomial (Param g n) ℂ, P ≠ 0 ∧ ∀ f', eval f' P ≠ 0 →
      Function.Surjective (block p q f').mulVec := by
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hf
  let M := block p q (X : Param g n → MvPolynomial (Param g n) ℂ)
  let D := M * B.map (C : ℂ →+* MvPolynomial (Param g n) ℂ)
  have specialize (f' : Param g n → ℂ) : eval f' D.det = (block p q f' * B).det := by
    have hM : M.map (eval f') = block p q f' := by
      simpa only [M, MvPolynomial.eval_X, Function.comp_def] using
        map_block (eval f') p q (X : Param g n → MvPolynomial (Param g n) ℂ)
    have hB' : (B.map (C : ℂ →+* MvPolynomial (Param g n) ℂ)).map (eval f') = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hM, hB']
  have hv : eval f D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro h
    rw [h, map_zero] at hv
    exact zero_ne_one hv
  intro f' hg
  rw [specialize] at hg
  have hs : Function.Surjective (block p q f' * B).mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hg))
  intro y
  obtain ⟨z,hz⟩ := hs y
  exact ⟨B.mulVec z,(Matrix.mulVec_mulVec _ _ _).trans hz⟩

private lemma common {p₀ q₀ : Group g} {f : Param g n → ℂ}
    (h : Function.Surjective (block p₀ q₀ f).mulVec) :
    ∃ f' : Param g n → ℂ, ∀ p q, Function.Surjective (block p q f').mulVec := by
  classical
  have each (s : Group g × Group g) := permuteBlock s.1 s.2 p₀ q₀ h
  choose φ hφ using each
  choose P hP hgood using fun s => nonvanishing (φ s) (hφ s)
  have hn : (∏ s, P s) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hP s
  obtain ⟨f',hf'⟩ : ∃ f', eval f' (∏ s, P s) ≠ 0 := by
    by_contra! hz
    exact hn (MvPolynomial.funext (by simpa only [map_zero] using hz))
  have hv : (∏ s, eval f' (P s)) ≠ 0 := by simpa only [map_prod] using hf'
  exact ⟨f', fun p q => hgood (p,q) f' (Finset.prod_ne_zero_iff.mp hv _ (Finset.mem_univ _))⟩

theorem extend (p₀ q₀ : Group g)
    (h : ∃ f : Param g n → ℂ, Function.Surjective (block p₀ q₀ f).mulVec) :
    ∃ x : Fin (g * (g * n)) → Slice → ℂ, ∃ y z : Fin (g * (g * n)) → Fin (g * 5) → ℂ,
      ∀ T : Slice → Fin (g * 5) → Fin (g * 5) → ℂ,
        ∃ u : Fin (g * (g * n)) → Slice → ℂ, ∃ v w : Fin (g * (g * n)) → Fin (g * 5) → ℂ,
          ∀ i j k, T i j k = ∑ t, (u t i * (y t j * z t k) +
            x t i * (v t j * z t k) + x t i * (y t j * w t k)) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨φ,hφ⟩ := common hf
  let pt : Fin (g * (g * n)) ≃ Point g n :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  let ax : Fin (g * 5) ≃ Group g × Slot := finProdFinEquiv.symm
  refine ⟨fun t => first φ (pt t).1 (pt t).2.1 (pt t).2.2,
    fun t j => if (pt t).1 = (ax j).1 then second φ (pt t).1 (pt t).2.1 (pt t).2.2 (ax j).2 else 0,
    fun t k => if (pt t).2.1 = (ax k).1 then third φ (pt t).1 (pt t).2.1 (pt t).2.2 (ax k).2 else 0, ?_⟩
  intro T
  choose v hv using fun p q => hφ p q (fun (i,j,k) => T i (ax.symm (p,j)) (ax.symm (q,k)))
  refine ⟨fun t i => v (pt t).1 (pt t).2.1 (.inl ((pt t).2.2,i)),
    fun t j => v (ax j).1 (pt t).2.1 (.inr (.inl ((pt t).1,(pt t).2.2,(ax j).2))),
    fun t k => v (pt t).1 (ax k).1 (.inr (.inr ((pt t).2.1,(pt t).2.2,(ax k).2))), ?_⟩
  intro i j k
  have he := congrFun (hv (ax j).1 (ax k).1) (i,(ax j).2,(ax k).2)
  rw [block_action] at he
  have hj : ax.symm ((ax j).1, (ax j).2) = j := ax.symm_apply_apply j
  have hk : ax.symm ((ax k).1, (ax k).2) = k := ax.symm_apply_apply k
  simp only [hj, hk] at he
  rw [← pt.symm.sum_comp]
  simp only [Equiv.apply_symm_apply, Finset.sum_add_distrib, Fintype.sum_prod_type,
    mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  exact he.symm

end UniformTangentGrid

namespace SquareSeedArithmetic

private def rank (a m : ℕ) : ℕ := a * m * m ⌈/⌉ (a + m + m - 2)

private def bound (a : ℕ) : ℕ := (a * (a - 2) ^ 2 - a + 3) / 2 + 1

private def offset (a m : ℕ) : ℕ := a * (2 * m + 2 - a)

private def correction (a : ℕ) : ℕ := a * (a - 2) ^ 2

private def den (a m : ℕ) : ℕ := a + m + m - 2

private theorem rank_eq (a m : ℕ) (ha : 7 ≤ a) (hm : a ≤ m)
    (h : correction a ≤ (4 - offset a m % 4) * den a m) :
    rank a m = offset a m / 4 + 1 := by
  have hd : 0 < den a m := by unfold den; omega
  have hpos : 0 < correction a := by
    exact Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have heq : 4 * (a * m * m) = offset a m * den a m + correction a := by
    unfold offset den correction
    zify [show 2 ≤ a by omega, show a ≤ 2 * m + 2 by omega, show 2 ≤ a + m + m by omega]
    ring
  let q := offset a m / 4
  let z := offset a m % 4
  have hz : z ≤ 4 := by dsimp [z]; omega
  have hq : offset a m = 4 * q + z := by dsimp [q, z]; omega
  have hcap := calc
    4 * (a * m * m) ≤ (4 * q + z) * den a m + (4 - z) * den a m := by
      rw [heq, hq]
      exact Nat.add_le_add_left h _
    _ = 4 * (den a m * (q + 1)) := by
      rw [← Nat.add_mul]
      have hz' : 4 * q + z + (4 - z) = 4 * (q + 1) := by omega
      rw [hz']
      ring
  have hstrict : 4 * (den a m * q) < 4 * (a * m * m) := by
    rw [heq, hq, Nat.add_mul]
    calc
      _ = 4 * q * den a m := by ring
      _ < _ := by omega
  have hu : rank a m ≤ q + 1 := (ceilDiv_le_iff_le_mul hd).2 (by omega)
  have hl : q < rank a m := by
    by_contra! hn
    have hn' := (ceilDiv_le_iff_le_mul hd).1 hn
    omega
  omega

theorem plateau (a m : ℕ) (ha : 7 ≤ a) (hm : a + 2 ≤ m)
    (h : correction a ≤ (4 - offset a (m-2) % 4) * den a (m-2)) :
    rank a (m-2) + a = rank a m := by
  have hbase : offset a m = offset a (m-2) + 4 * a := by
    unfold offset
    have he : 2 * m + 2 - a = (2 * (m-2) + 2 - a) + 4 := by omega
    rw [he]
    ring
  have hz : offset a m % 4 = offset a (m-2) % 4 := by omega
  have hd : den a (m-2) ≤ den a m := by unfold den; omega
  have h' : correction a ≤ (4 - offset a m % 4) * den a m := by
    rw [hz]
    exact h.trans (Nat.mul_le_mul_left _ hd)
  rw [rank_eq a (m-2) ha (by omega) h, rank_eq a m ha (by omega) h']
  omega

private def Seed (a m : ℕ) : Prop :=
  7 ≤ a ∧ a < m ∧ m ≤ bound a ∧ (a, m) ≠ (7, 9) ∧
    (a, m) ≠ (7, 8) ∧ (a, m) ≠ (7, 85) ∧
    (m ≤ a + 2 ∨ (a, m) = (7, 11) ∨ rank a (m - 2) + a ≠ rank a m)

private instance seedDecidable (a m : ℕ) : Decidable (Seed a m) := by
  unfold Seed
  infer_instance

private def SevenSeed (m : ℕ) : Prop := m = 10 ∨ m = 11 ∨ m = 15 ∨ m = 28

private instance sevenSeedDecidable (m : ℕ) : Decidable (SevenSeed m) := by
  unfold SevenSeed
  infer_instance

theorem seed_seven (m : ℕ) (h : Seed 7 m) : SevenSeed m := by
  have hm : m < 87 := (Nat.lt_succ_of_le h.2.2.1)
  let P (v : ℕ) := Seed 7 v → SevenSeed v
  have h0 : ∀ i : Fin 16, P i.val := by decide +kernel
  have h1 : ∀ i : Fin 16, P (16 + i.val) := by decide +kernel
  have h2 : ∀ i : Fin 16, P (32 + i.val) := by decide +kernel
  have h3 : ∀ i : Fin 16, P (48 + i.val) := by decide +kernel
  have h4 : ∀ i : Fin 16, P (64 + i.val) := by decide +kernel
  have h5 : ∀ i : Fin 7, P (80 + i.val) := by decide +kernel
  have range : ∀ {q n : ℕ}, (∀ i : Fin n, P (q+i.val)) →
      q ≤ m → m < q+n → P m := by
    intro q n hq hle hlt
    have he : q + (m-q) = m := by omega
    simpa only [he] using hq ⟨m-q, by omega⟩
  apply (show P m from ?_) h
  by_cases hm0 : m < 16
  · exact h0 ⟨m,hm0⟩
  by_cases hm1 : m < 32
  · exact range h1 (by omega) (by omega)
  by_cases hm2 : m < 48
  · exact range h2 (by omega) (by omega)
  by_cases hm3 : m < 64
  · exact range h3 (by omega) (by omega)
  by_cases hm4 : m < 80
  · exact range h4 (by omega) (by omega)
  exact range h5 (by omega) (by omega)

theorem narrow {a m : ℕ} (ha : 8 ≤ a) (h : Seed a m) :
    m ≤ a+2 ∨ correction a > (4 - offset a (m-2) % 4) * den a (m-2) := by
  obtain ⟨_, _, _, _, _, _, hs⟩ := h
  by_contra! hfalse
  rcases hs with he | he | he
  · omega
  · have he' := congrArg Prod.fst he
    change a = 7 at he'
    omega
  · exact he (plateau a m (by omega) (by omega) hfalse.2)

end SquareSeedArithmetic
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1

open SquareSeedArithmetic TangentGrid

private def halfLayout : Layout 7 28 28 90 1 2 1 where
  x := fun _ => 0
  y := fun j => if j.val < 14 then 0 else 1
  z := fun _ => 0
  point := fun t => (0, if t.val < 45 then 0 else 1, 0)

private def flip : Row 1 2 1 ≃ Row 1 2 1 :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl _))

private theorem y_flip (j : Fin 28) :
    halfLayout.y (finAddFlip (m := 14) (n := 14) j) = Equiv.swap 0 1 (halfLayout.y j) := by
  revert j
  decide +kernel

private theorem point_flip (t : Fin 90) :
    halfLayout.point (finAddFlip (m := 45) (n := 45) t) = flip (halfLayout.point t) := by
  have left : ∀ i : Fin 45, halfLayout.point (finAddFlip (m := 45) (n := 45)
      (Fin.castAdd 45 i)) = flip (halfLayout.point (Fin.castAdd 45 i)) := by decide +kernel
  have right : ∀ i : Fin 45, halfLayout.point (finAddFlip (m := 45) (n := 45)
      (Fin.natAdd 45 i)) = flip (halfLayout.point (Fin.natAdd 45 i)) := by decide +kernel
  exact Fin.addCases (m := 45) (n := 45) (motive := fun t => halfLayout.point (finAddFlip t) =
    flip (halfLayout.point t)) left right t

private theorem half_common
    (h : ∃ p : Col 7 28 28 90 → ℂ,
      Function.Surjective (halfLayout.block (0,0,0) p).mulVec) :
    ∀ s, ∃ p : Col 7 28 28 90 → ℂ, Function.Surjective (halfLayout.block s p).mulVec := by
  intro ⟨i,j,k⟩
  have hi : i = 0 := Subsingleton.elim _ _
  have hk : k = 0 := Subsingleton.elim _ _
  subst i
  subst k
  fin_cases j
  · exact h
  · apply halfLayout.relabel (Equiv.refl _) (finAddFlip (m := 14) (n := 14)) (Equiv.refl _)
      (finAddFlip (m := 45) (n := 45)) flip
    · intro ⟨i,j,k⟩
      change (0, halfLayout.y (finAddFlip (m := 14) (n := 14) j), 0) = (0, Equiv.swap 0 1 (halfLayout.y j), 0)
      rw [y_flip]
    · rintro ⟨t,i|j|k⟩ <;>
        simp [Layout.col, flip, point_flip, y_flip, Prod.map]
    · exact point_flip
    · exact h

/-- The two uniform grids reduce the width-ten and width-fifteen tests
to tangent blocks with 175 rows each. -/
def H1 : Prop :=
  (∃ p : UniformTangentGrid.Param 2 7 → ℂ,
    Function.Surjective (UniformTangentGrid.block 0 0 p).mulVec) ∧
  (∃ p : UniformTangentGrid.Param 3 5 → ℂ,
    Function.Surjective (UniformTangentGrid.block 0 0 p).mulVec)

/-- Width eleven is an exceptional seed because the previous odd width is excluded. -/
def H2 : Prop := TangentGrid.Spans 7 11 11 (rank 7 11)

/-- Split the middle axis into two width-fourteen blocks. Each receives
45 full tangents and the middle-factor variations of the other 45 points. -/
def H3 : Prop :=
  ∃ p : TangentGrid.Col 7 28 28 90 → ℂ,
    Function.Surjective (halfLayout.block (0,0,0) p).mulVec

/-- If the positive correction fits within the rounding gap at the previous
width, the increase is exactly the number of slices. Only the other seed
widths and the initial widths need a separate spanning witness. -/
def H4 : Prop :=
  ∀ a m, 8 ≤ a → Seed a m →
    (m ≤ a+2 ∨ correction a > (4 - offset a (m-2) % 4) * den a (m-2)) →
    TangentGrid.Spans a m m (rank a m)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1.H2 := by
  intro hgrid h11 h28 hlarge a m ha ham hbound h79 h78 h785 hseed
  change TangentGrid.Spans a m m (rank a m)
  have hs : Seed a m := ⟨ha,ham,hbound,h79,h78,h785,hseed⟩
  by_cases h7 : a = 7
  · subst a
    have hh := seed_seven m hs
    unfold SevenSeed at hh
    rcases hh with rfl | rfl | rfl | rfl
    · exact UniformTangentGrid.extend 0 0 hgrid.1
    · exact h11
    · exact UniformTangentGrid.extend 0 0 hgrid.2
    · exact halfLayout.spans (half_common h28)
  · exact hlarge a m (by omega) hs (narrow (by omega) hs)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1_H2_R1
