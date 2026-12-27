import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1
import Mathlib

/-! Minimal width-two borders from finite spanning matrices.

A block of four first-axis rows uses one of four finite configurations.
The final block has four to seven rows. Adding one right coordinate and two
regular points preserves each block's span. A product of nonzero minors lets
the blocks share the regular factors. Each finite configuration has a right
inverse modulo five, checked across all rows by packed arithmetic.
-/

-- Credit: @bigdegenenergy

namespace BorderGroups
variable {Regular I I' I₁ I₂ Regular' D D' B B' B₁ B₂ K L : Type}
variable {m n d b : ℕ}

private abbrev E (D : Type) := Fin 2 ⊕ D
private abbrev left (j : Fin 2) : E D := Sum.inl j

private def BorderIndex (D : Type) := {jk : E D × E D // jk.1.isLeft = true ∨ jk.2.isLeft = true}
private instance [Fintype D] : Fintype (BorderIndex D) := inferInstanceAs (Fintype (Subtype _))
private instance [DecidableEq D] : DecidableEq (BorderIndex D) := inferInstanceAs (DecidableEq (Subtype _))

private abbrev Col (I Regular D B : Type) := (Regular × I) ⊕ ((I × (E D ⊕ E D)) ⊕ (B × (Fin 2 ⊕ Fin 2)))

private def extendZero [Zero K] (v : D → K) : E D → K := Sum.elim (fun _ => 0) v
private def extendLeft [Zero K] (v : Fin 2 → K) : E D → K := Sum.elim v (fun _ => 0)

private def mat [CommRing K] [DecidableEq I] [DecidableEq D] (e : I → Regular)
    (Y Z : Regular → E D → K) (x : B → I → K) (y z : B → D → K) :
    Matrix (I × BorderIndex D) (Col I Regular D B) K := fun (i, jk) s =>
  let (j, k) := jk.val
  match s with
  | .inl (t, l) => if l = i then Y t j * Z t k else 0
  | .inr (.inl (l, .inl v)) => if l = i ∧ v = j then Z (e i) k else 0
  | .inr (.inl (l, .inr w)) => if l = i ∧ w = k then Y (e i) j else 0
  | .inr (.inr (t, .inl v)) => if j = left v then x t i * extendZero (z t) k else 0
  | .inr (.inr (t, .inr w)) => if k = left w then x t i * extendZero (y t) j else 0

private def Local [DecidableEq I] [DecidableEq D] [Fintype I] [Fintype Regular] [Fintype D] [Fintype B]
    (e : I → Regular) : Prop :=
  ∃ Y Z : Regular → E D → ℂ, ∃ x : B → I → ℂ, ∃ y z : B → D → ℂ,
    (∀ i, Y (e i) (left 0) ≠ 0 ∧ Z (e i) (left 0) ≠ 0) ∧
    Function.Surjective (mat e Y Z x y z).mulVec

private theorem action [CommRing K] [DecidableEq I] [DecidableEq D]
    [Fintype I] [Fintype Regular] [Fintype D] [Fintype B]
    (e : I → Regular) (Y Z : Regular → E D → K) (x : B → I → K) (y z : B → D → K)
    (u : Regular → I → K) (V W : I → E D → K) (v w : B → Fin 2 → K)
    (i : I) (j k : E D) (h : j.isLeft = true ∨ k.isLeft = true) :
    (mat e Y Z x y z).mulVec
      (Sum.elim (fun p => u p.1 p.2)
        (Sum.elim (fun p => p.2.elim (V p.1) (W p.1)) (fun p => p.2.elim (v p.1) (w p.1))))
      (i, ⟨(j,k), h⟩) =
      (∑ t, u t i * (Y t j * Z t k)) + V i j * Z (e i) k + Y (e i) j * W i k +
      ∑ t, x t i * (extendLeft (v t) j * extendZero (z t) k +
        extendZero (y t) j * extendLeft (w t) k) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    mat, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul]
  have hfirst (t : Regular) :
      (∑ l : I, (if l = i then Y t j * Z t k * u t l else 0)) =
        u t i * (Y t j * Z t k) := by simp [Finset.sum_ite_eq', mul_comm]
  simp_rw [hfirst]
  have hmid (l : I) :
      ((∑ v' : E D, if l = i ∧ v' = j then Z (e i) k * V l v' else 0) +
       ∑ w' : E D, if l = i ∧ w' = k then Y (e i) j * W l w' else 0) =
      if l = i then V i j * Z (e i) k + Y (e i) j * W i k else 0 := by
    by_cases hl : l = i
    · subst l
      simp [Finset.sum_ite_eq', mul_comm]
    · simp [hl]
  simp_rw [Fintype.sum_sum_type] at hmid
  simp_rw [hmid]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
  have hbase (t : B) :
      ((∑ a : Fin 2, if j = left a then x t i * extendZero (z t) k * v t a else 0) +
       ∑ a : Fin 2, if k = left a then x t i * extendZero (y t) j * w t a else 0) =
        x t i * (extendLeft (v t) j * extendZero (z t) k + extendZero (y t) j * extendLeft (w t) k) := by
    cases j <;> cases k <;>
      simp [left, extendZero, extendLeft, Finset.sum_ite_eq, Finset.sum_ite_eq'] <;> ring
  simp_rw [hbase]
  ring

private def Span [DecidableEq I] [DecidableEq D] [Fintype I] [Fintype Regular] [Fintype D] [Fintype B]
    (e : I → Regular) (Y Z : Regular → E D → ℂ) (x : B → I → ℂ) (y z : B → D → ℂ) : Prop :=
  Function.Surjective (mat e Y Z x y z).mulVec

theorem span_iff [DecidableEq I] [DecidableEq D] [Fintype I] [Fintype Regular]
    [Fintype D] [Fintype B]
    (e : I → Regular) (Y Z : Regular → E D → ℂ) (x : B → I → ℂ) (y z : B → D → ℂ) :
    Span e Y Z x y z ↔
    ∀ T : I → E D → E D → ℂ,
      ∃ u : Regular → I → ℂ, ∃ V W : I → E D → ℂ, ∃ v w : B → Fin 2 → ℂ,
        ∀ i j k, (j.isLeft = true ∨ k.isLeft = true) →
          T i j k = (∑ t, u t i * (Y t j * Z t k)) + V i j * Z (e i) k + Y (e i) j * W i k +
            ∑ t, x t i * (extendLeft (v t) j * extendZero (z t) k +
              extendZero (y t) j * extendLeft (w t) k) := by
  classical
  constructor
  · intro hs T
    obtain ⟨q, hq⟩ := hs fun (i,jk) => T i jk.val.1 jk.val.2
    let u : Regular → I → ℂ := fun t i => q (.inl (t,i))
    let V : I → E D → ℂ := fun i j => q (.inr (.inl (i,.inl j)))
    let W : I → E D → ℂ := fun i j => q (.inr (.inl (i,.inr j)))
    let v : B → Fin 2 → ℂ := fun t j => q (.inr (.inr (t,.inl j)))
    let w : B → Fin 2 → ℂ := fun t j => q (.inr (.inr (t,.inr j)))
    refine ⟨u,V,W,v,w,?_⟩
    intro i j k hk
    rw [← action e Y Z x y z u V W v w i j k hk]
    have he : (Sum.elim (fun p => u p.1 p.2)
        (Sum.elim (fun p => p.2.elim (V p.1) (W p.1)) (fun p => p.2.elim (v p.1) (w p.1)))) = q := by
      funext s
      rcases s with ⟨t,l⟩ | (⟨l,j' | k'⟩ | ⟨t,j' | k'⟩) <;> rfl
    rw [he, hq]
  · intro hs T
    obtain ⟨u,V,W,v,w,h⟩ := hs fun i j k =>
      if hk : j.isLeft = true ∨ k.isLeft = true then T (i,⟨(j,k),hk⟩) else 0
    refine ⟨Sum.elim (fun p => u p.1 p.2)
      (Sum.elim (fun p => p.2.elim (V p.1) (W p.1)) (fun p => p.2.elim (v p.1) (w p.1))), ?_⟩
    funext ⟨i,⟨⟨j,k⟩,hk⟩⟩
    rw [action e Y Z x y z u V W v w i j k hk]
    simpa only [dif_pos hk] using (h i j k hk).symm

theorem reindex [DecidableEq I] [DecidableEq I'] [DecidableEq D] [DecidableEq D']
    [Fintype I] [Fintype I'] [Fintype Regular] [Fintype Regular'] [Fintype D] [Fintype D']
    [Fintype B] [Fintype B']
    (iE : I' ≃ I) (rE : Regular' ≃ Regular) (dE : D' ≃ D) (bE : B' ≃ B)
    (e : I → Regular) (e' : I' → Regular') (he : ∀ i, rE (e' i) = e (iE i))
    (h : Local (D := D) (B := B) e) :
    Local (D := D') (B := B') e' := by
  classical
  obtain ⟨Y,Z,x,y,z,hn,hs⟩ := h
  let f : E D' ≃ E D := Equiv.sumCongr (Equiv.refl _) dE
  refine ⟨fun t j => Y (rE t) (f j), fun t j => Z (rE t) (f j),
    fun t i => x (bE t) (iE i), fun t j => y (bE t) (dE j),
    fun t j => z (bE t) (dE j), ?_, ?_⟩
  · intro i
    simpa [f, he i] using hn (iE i)
  apply (span_iff ..).mpr
  intro T
  obtain ⟨u,V,W,v,w,hT⟩ := (span_iff ..).mp hs
    (fun i j k => T (iE.symm i) (f.symm j) (f.symm k))
  refine ⟨fun t i => u (rE t) (iE i), fun i j => V (iE i) (f j),
    fun i j => W (iE i) (f j), fun t j => v (bE t) j, fun t j => w (bE t) j, ?_⟩
  intro i j k hk
  have hleft (s : E D') : (f s).isLeft = s.isLeft := by cases s <;> rfl
  have hh := hT (iE i) (f j) (f k) (by simpa only [hleft] using hk)
  have hr := rE.sum_comp (fun t => u t (iE i) * (Y t (f j) * Z t (f k)))
  rw [hr]
  simp only [Equiv.symm_apply_apply, he] at hh ⊢
  have hbase := bE.sum_comp (fun t => x t (iE i) *
    (extendLeft (v t) (f j) * extendZero (z t) (f k) +
      extendZero (y t) (f j) * extendLeft (w t) (f k)))
  cases j <;> cases k <;>
    simp [extendZero, extendLeft, f] at hbase hh ⊢ <;> first | exact hh | rwa [hbase]
private def enlarge (f : E D → K) (c : K) : E (D ⊕ Unit) → K :=
  Sum.elim (fun l => f (.inl l)) (Sum.elim (fun l => f (.inr l)) (fun _ => c))

private def extra [Zero K] [One K] (c : K) : E (D ⊕ Unit) → K :=
  Sum.elim (fun l => if l = 0 then 0 else 1) (Sum.elim (fun _ => 0) (fun _ => c))

-- The two new regular points provide the second left coordinate in the
-- new border strips. The marked regular point supplies the first.
theorem extend [DecidableEq I] [DecidableEq D] [Fintype I] [Fintype Regular] [Fintype D] [Fintype B]
    {e : I → Regular} (h : Local (D := D) (B := B) e) :
    Local (D := D ⊕ Unit) (B := B) (Sum.inl ∘ e : I → Regular ⊕ Fin 2) := by
  classical
  obtain ⟨Y,Z,x,y,z,hn,hs⟩ := h
  let Y' : Regular ⊕ Fin 2 → E (D ⊕ Unit) → ℂ :=
    Sum.elim (fun t => enlarge (Y t) 0) (fun t => extra (if t = 0 then 0 else 1))
  let Z' : Regular ⊕ Fin 2 → E (D ⊕ Unit) → ℂ :=
    Sum.elim (fun t => enlarge (Z t) 0) (fun t => extra (if t = 0 then 1 else 0))
  refine ⟨Y', Z', x, fun t => Sum.elim (y t) 0, fun t => Sum.elim (z t) 0, hn, ?_⟩
  apply (span_iff ..).mpr
  intro T
  let extCoord : E (D ⊕ Unit) := Sum.inr (Sum.inr ())
  let inc : E D → E (D ⊕ Unit) := Sum.map id Sum.inl
  let vE (i : I) := T i extCoord (left 0) / Z (e i) (left 0)
  let wE (i : I) := T i (left 0) extCoord / Y (e i) (left 0)
  let c (i : I) := T i (left 1) extCoord - Y (e i) (left 1) * wE i
  let d (i : I) := T i extCoord (left 1) - vE i * Z (e i) (left 1)
  obtain ⟨u,V,W,v,w,he⟩ := (span_iff ..).mp hs fun i j k =>
    T i (inc j) (inc k) -
      (c i + d i) * (extra (D := D) (0 : ℂ) (inc j) * extra (D := D) (0 : ℂ) (inc k))
  refine ⟨Sum.elim u (fun t i => if t = 0 then c i else d i),
    fun i => enlarge (V i) (vE i), fun i => enlarge (W i) (wE i), v,w,?_⟩
  intro i j k hjk
  rcases j with j | (j | ⟨⟩) <;> rcases k with k | (k | ⟨⟩)
  · have hh := he i (.inl j) (.inl k) (by simp)
    simp [inc, extra, extendZero] at hh
    simp [Y', Z', extra, enlarge, extendZero, extendLeft, Fintype.sum_sum_type, Fin.sum_univ_two]
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj,hk] at hh ⊢ <;> first | exact hh | linear_combination hh
  · have hh := he i (.inl j) (.inr k) (by simp)
    simpa [inc, extra, extendZero, extendLeft, Y', Z', enlarge, Fintype.sum_sum_type, Fin.sum_univ_two] using hh
  · fin_cases j
    · simpa [extCoord, Y', Z', extra, enlarge, extendZero, extendLeft, Fintype.sum_sum_type,
        Fin.sum_univ_two, wE, mul_div_cancel₀, (hn i).1] using
        (show T i (left 0) extCoord = T i (left 0) extCoord by rfl)
    · simp [extCoord, Y', Z', extra, enlarge, extendZero, extendLeft, Fintype.sum_sum_type, Fin.sum_univ_two, c]
  · have hh := he i (.inr j) (.inl k) (by simp)
    simpa [inc, extra, extendZero, extendLeft, Y', Z', enlarge, Fintype.sum_sum_type, Fin.sum_univ_two] using hh
  · simp at hjk
  · simp at hjk
  · fin_cases k
    · simp [extCoord, Y', Z', extra, enlarge, extendZero, extendLeft, Fintype.sum_sum_type,
        Fin.sum_univ_two, vE, div_mul_cancel₀, (hn i).2]
    · simp [extCoord, Y', Z', extra, enlarge, extendZero, extendLeft, Fintype.sum_sum_type, Fin.sum_univ_two, d]
  · simp at hjk
  · simp at hjk
open MvPolynomial in
private theorem goodPolynomial [DecidableEq I] [DecidableEq D] [Fintype I] [Fintype Regular]
    [Fintype D] [Fintype B] (e : I → Regular)
    (x : B → I → ℂ) (y z : B → D → ℂ)
    (Y₀ Z₀ : Regular → E D → ℂ) (h : Span e Y₀ Z₀ x y z) :
    ∃ P : MvPolynomial (Bool × Regular × E D) ℂ, P ≠ 0 ∧
      ∀ p, eval p P ≠ 0 →
        Span e (fun t j => p (false,t,j)) (fun t j => p (true,t,j)) x y z := by
  classical
  let M := mat e ((fun t j => X (false,t,j)) : Regular → E D → MvPolynomial (Bool × Regular × E D) ℂ)
    (fun t j => X (true,t,j)) (fun t i => C (x t i)) (fun t j => C (y t j)) (fun t j => C (z t j))
  have hm (p : Bool × Regular × E D → ℂ) : M.map (eval p) =
      mat e (fun t j => p (false,t,j)) (fun t j => p (true,t,j)) x y z := by
    ext ⟨i,⟨⟨j,k⟩,hj⟩⟩ s
    rcases s with ⟨t,l⟩ | (⟨l,v | w⟩ | ⟨t,v | w⟩) <;>
      cases j <;> cases k <;>
      simp [M, mat, Matrix.map_apply, extendZero, apply_ite] <;> split <;> simp_all
  let p₀ : Bool × Regular × E D → ℂ := fun (b,t,j) => if b then Z₀ t j else Y₀ t j
  obtain ⟨B₀, hB₀⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
  let L := M * B₀.map (C : ℂ →+* MvPolynomial (Bool × Regular × E D) ℂ)
  have specialize (p : Bool × Regular × E D → ℂ) : eval p L.det = (M.map (eval p) * B₀).det := by
    have hconst : (B₀.map (C : ℂ →+* MvPolynomial (Bool × Regular × E D) ℂ)).map (eval p) = B₀ := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show L = _ from rfl, Matrix.map_mul, hconst]
  have hval : eval p₀ L.det = 1 := by
    rw [specialize, hm]
    simp only [p₀, Bool.false_eq_true, ↓reduceIte, hB₀, Matrix.det_one]
  refine ⟨L.det, ?_, ?_⟩
  · intro hzero
    rw [hzero, map_zero] at hval
    exact zero_ne_one hval
  · intro p hp
    rw [specialize] at hp
    have hsur := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp))
    unfold Span
    rw [← hm]
    intro T
    obtain ⟨q,hq⟩ := hsur T
    exact ⟨B₀.mulVec q, (Matrix.mulVec_mulVec _ _ _).trans hq⟩

open MvPolynomial in
theorem join [DecidableEq I₁] [DecidableEq I₂] [DecidableEq D]
    [Fintype I₁] [Fintype I₂] [Fintype Regular] [Fintype D] [Fintype B₁] [Fintype B₂]
    (e₁ : I₁ → Regular) (e₂ : I₂ → Regular)
    (h₁ : Local (D := D) (B := B₁) e₁) (h₂ : Local (D := D) (B := B₂) e₂) :
    Local (D := D) (B := B₁ ⊕ B₂) (Sum.elim e₁ e₂) := by
  classical
  obtain ⟨Y₁,Z₁,x₁,y₁,z₁,_,hs₁⟩ := h₁
  obtain ⟨Y₂,Z₂,x₂,y₂,z₂,_,hs₂⟩ := h₂
  obtain ⟨P,hP,hgood₁⟩ := goodPolynomial e₁ x₁ y₁ z₁ Y₁ Z₁ hs₁
  obtain ⟨Q,hQ,hgood₂⟩ := goodPolynomial e₂ x₂ y₂ z₂ Y₂ Z₂ hs₂
  let N : MvPolynomial (Bool × Regular × E D) ℂ := ∏ t : Regular, X (false,t,left 0) * X (true,t,left 0)
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ => mul_ne_zero (X_ne_zero _) (X_ne_zero _)
  obtain ⟨p,hp⟩ : ∃ p, eval p ((P * Q) * N) ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero (mul_ne_zero hP hQ) hN) (MvPolynomial.funext fun p => by simpa using h p)
  rw [map_mul,map_mul,mul_ne_zero_iff,mul_ne_zero_iff] at hp
  let Y (t : Regular) (j : E D) := p (false,t,j)
  let Z (t : Regular) (j : E D) := p (true,t,j)
  let x : B₁ ⊕ B₂ → I₁ ⊕ I₂ → ℂ :=
    Sum.elim (fun t => Sum.elim (x₁ t) 0) (fun t => Sum.elim 0 (x₂ t))
  refine ⟨Y,Z,x,Sum.elim y₁ y₂,Sum.elim z₁ z₂,?_,?_⟩
  · intro i
    have hprod : (∏ t : Regular, Y t (left 0) * Z t (left 0)) ≠ 0 := by
      simpa [N, Y, Z, map_prod] using hp.2
    exact mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hprod _ (Finset.mem_univ _))
  apply (span_iff ..).mpr
  intro T
  obtain ⟨u₁,V₁,W₁,v₁,w₁,ht₁⟩ := (span_iff ..).mp (hgood₁ p hp.1.1) (fun i => T (.inl i))
  obtain ⟨u₂,V₂,W₂,v₂,w₂,ht₂⟩ := (span_iff ..).mp (hgood₂ p hp.1.2) (fun i => T (.inr i))
  refine ⟨fun t => Sum.elim (u₁ t) (u₂ t), Sum.elim V₁ V₂, Sum.elim W₁ W₂,
    Sum.elim v₁ v₂, Sum.elim w₁ w₂, ?_⟩
  intro i j k hk
  cases i with
  | inl i => simpa [x,Y,Z,Fintype.sum_sum_type] using ht₁ i j k hk
  | inr i => simpa [x,Y,Z,Fintype.sum_sum_type] using ht₂ i j k hk
private def embed {m n : ℕ} (h : m ≤ n) : Fin m → Fin n := Fin.castLE h

theorem growFin {m n d b q : ℕ} (h : m ≤ n)
    (hs : Local (D := Fin d) (B := Fin b) (embed h)) :
    Local (D := Fin (d + q)) (B := Fin b) (embed (show m ≤ n + 2 * q by omega)) := by
  induction q with
  | zero => simpa using hs
  | succ q ih =>
    have he := extend ih
    let dE : Fin (d + (q+1)) ≃ Fin (d+q) ⊕ Unit :=
      (finCongr (by omega : d+(q+1) = (d+q)+1)).trans
        ((finSumFinEquiv (m := d+q) (n := 1)).symm.trans (Equiv.sumCongr (Equiv.refl _) finOneEquiv))
    let rE : Fin (n + 2 * (q+1)) ≃ Fin (n+2*q) ⊕ Fin 2 :=
      (finCongr (by omega)).trans finSumFinEquiv.symm
    apply reindex (Equiv.refl _) rE dE (Equiv.refl _) _ _ ?_ he
    all_goals intro i
    all_goals apply finSumFinEquiv.injective
    all_goals simp [rE, embed]
    all_goals exact Fin.ext rfl

private def Seed (m k : ℕ) : Prop :=
  Local (D := Fin ((m + (m+k)%2 + k - 2) / 2))
    (B := Fin ((m*k+3)/4)) (embed (show m ≤ m+(m+k)%2 by omega))

theorem assemble
    (h₁ : ∀ k < 4, Seed 4 k)
    (h₂ : ∀ m k : ℕ, 5 ≤ m → m ≤ 7 → k < 4 → (m+k)%2 = 0 → Seed m k)
    (k : ℕ) (hk : k < 4) (a : ℕ) (ha : 4 ≤ a) (hp : (a+k)%2 = 0) :
    Local (D := Fin ((a+k-2)/2)) (B := Fin ((a*k+3)/4)) (id : Fin a → Fin a) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hsmall : a ≤ 7
    · have hseed : Seed a k := by
        by_cases ha4 : a = 4
        · subst a
          exact h₁ k hk
        · exact h₂ a k (by omega) hsmall hk hp
      have hR : a = a+(a+k)%2 := by omega
      have hD : (a+k-2)/2 = (a+(a+k)%2+k-2)/2 := by omega
      exact reindex (Equiv.refl _) (finCongr hR) (finCongr hD) (Equiv.refl _) _ _
        (fun i => Fin.ext rfl) hseed
    let n := a-4
    let d := (a+k-2)/2
    let d' := (n+k-2)/2
    let b := (n*k+3)/4
    have han : a = 4+n := by omega
    have hna : n+4 = a := by omega
    have hnd : d = d'+2 := by dsimp [d,d',n]; omega
    have hb : (a*k+3)/4 = k+b := by
      rw [han, Nat.add_mul, show 4*k+n*k+3 = n*k+3+k*4 by ring,
        Nat.add_mul_div_right _ _ (by decide : 0 < 4)]
      omega
    have hs := h₁ k hk
    unfold Seed at hs
    let m₀ := 4+(4+k)%2
    let d₀ := (m₀+k-2)/2
    have hs' : Local (D := Fin d₀) (B := Fin k) (embed (show 4 ≤ m₀ by dsimp [m₀]; omega)) := by
      have hb₀ : (4*k+3)/4 = k := by omega
      exact reindex (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (finCongr hb₀.symm)
        _ _ (fun i => Fin.ext rfl) hs
    let q := (a-m₀)/2
    have hq : m₀+2*q = a := by dsimp [q,m₀]; omega
    have hdq : d₀+q = d := by dsimp [d₀,d]; omega
    have hL := growFin (q := q) _ hs'
    have hL' : Local (D := Fin d) (B := Fin k) (embed (show 4 ≤ a by omega)) := by
      apply reindex (Equiv.refl _) (finCongr hq.symm) (finCongr hdq.symm) (Equiv.refl _) _ _ ?_ hL
      all_goals intro i
      all_goals exact Fin.ext rfl
    have hR : Local (D := Fin (d'+2)) (B := Fin b) (embed (show n ≤ n+2*2 by omega)) :=
      growFin (q := 2) (Nat.le_refl n) (ih n (by omega) (by omega) (by dsimp [n]; omega))
    let idx : Fin n → Fin a := fun i => finCongr han.symm ((finSumFinEquiv (m := 4)) (.inr i))
    let rot : Fin a ≃ Fin (n+2*2) :=
      ((finCongr han).trans (finSumFinEquiv (m := 4) (n := n)).symm).trans
        ((Equiv.sumComm (Fin 4) (Fin n)).trans finSumFinEquiv)
    have hR' : Local (D := Fin d) (B := Fin b) idx := by
      apply reindex (Equiv.refl _) rot (finCongr hnd) (Equiv.refl _) _ _ ?_ hR
      all_goals intro i
      all_goals simp [rot, idx, embed, finSumFinEquiv_apply_left]
      all_goals exact Fin.ext rfl
    have hJ := join _ _ hL' hR'
    let sE : Fin a ≃ Fin 4 ⊕ Fin n := (finCongr han).trans finSumFinEquiv.symm
    let bE : Fin ((a*k+3)/4) ≃ Fin k ⊕ Fin b := (finCongr hb).trans finSumFinEquiv.symm
    apply reindex sE (Equiv.refl _) (Equiv.refl _) bE _ _ ?_ hJ
    intro i
    obtain ⟨u, rfl⟩ := sE.symm.surjective i
    rw [Equiv.apply_symm_apply]
    rcases u with u | u
    · apply Fin.ext
      rfl
    · rfl

end BorderGroups
open BorderGroups
open scoped BigOperators

private theorem finish
    (h₁ : ∀ k < 4, Seed 4 k)
    (h₂ : ∀ m k : ℕ, 5 ≤ m → m ≤ 7 → k < 4 → (m+k)%2 = 0 → Seed m k) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1.H3 := by
  classical
  intro a d ha hd
  dsimp only
  let k := 2*d+2-a
  have hc : a ≤ 2*d+2 := by rcases hd with hd | hd <;> omega
  have hk : k < 4 := by dsimp [k]; rcases hd with hd | hd <;> omega
  have hp : (a+k)%2 = 0 := by dsimp [k]; omega
  have he : (a+k-2)/2 = d := by dsimp [k]; omega
  have hs := assemble h₁ h₂ k hk a (by omega) hp
  rw [he] at hs
  obtain ⟨Y,Z,x,y,z,_,hs⟩ := hs
  refine ⟨fun t i => if t=i then 1 else 0, Y,Z,x,y,z,?_⟩
  intro T
  obtain ⟨u,V,W,v,w,h⟩ := (span_iff ..).mp hs T
  refine ⟨u,V,W,v,w,?_⟩
  intro i j l hj
  rw [h i j l hj]
  simp only [Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, id_eq]
  cases j <;> cases l <;> simp [extendZero, extendLeft, mul_zero, zero_mul, k] <;> ring

namespace BorderGroups
variable {Regular I I' I₁ I₂ Regular' D D' B B' B₁ B₂ K L : Type}
variable {m n d b : ℕ}

private def axisCode (j : E (Fin d)) : ℕ := j.elim Fin.val (fun l => 2+l.val)

private def tab (data : Array ℕ) (p width q : ℕ) : ℤ := data[p*width+q]?.getD 0

private def rowCode (q : Fin m × BorderIndex (Fin d)) : ℕ :=
  let (j,k) := q.2.val
  (q.1.val*(d+2)+axisCode j)*(d+2)+axisCode k

private def colCode (s : Col (Fin m) (Fin n) (Fin d) (Fin b)) : ℕ :=
  match s with
  | .inl (t,i) => t.val*m+i.val
  | .inr (.inl (i,.inl j)) => n*m+i.val*(2*(d+2))+axisCode j
  | .inr (.inl (i,.inr k)) => n*m+i.val*(2*(d+2))+(d+2)+axisCode k
  | .inr (.inr (t,.inl j)) => n*m+m*(2*(d+2))+t.val*4+j.val
  | .inr (.inr (t,.inr k)) => n*m+m*(2*(d+2))+t.val*4+2+k.val


-- Each bit position represents a separate residue modulo five.
private structure Packed where
  lo : ℕ
  mid : ℕ
  hi : ℕ
  deriving DecidableEq

private def packZero : Packed := ⟨0,0,0⟩

private def bitVal (b : Bool) : ℕ := if b then 1 else 0

private def decode (p : Packed) (i : ℕ) : ℕ :=
  bitVal (p.lo.testBit i) + 2*bitVal (p.mid.testBit i) + 4*bitVal (p.hi.testBit i)

-- Subtract five on the lanes where the four-bit value is at least five.
private def reduce (p : Packed) (top : ℕ) : Packed × ℕ :=
  let ge := top ||| (p.hi &&& (p.lo ||| p.mid))
  let borrow₁ := ge ^^^ (ge &&& p.lo)
  let borrow₂ := borrow₁ ^^^ (borrow₁ &&& p.mid)
  let borrow₃ := borrow₂ ||| (ge ^^^ (ge &&& p.hi))
  (⟨p.lo ^^^ ge, p.mid ^^^ borrow₁, p.hi ^^^ (ge ^^^ borrow₂)⟩, top ^^^ borrow₃)

private def packAdd (p q : Packed) : Packed :=
  let carry₁ := p.lo &&& q.lo
  let mid := p.mid ^^^ q.mid
  let carry₂ := (p.mid &&& q.mid) ||| (mid &&& carry₁)
  let hi := p.hi ^^^ q.hi
  let top := (p.hi &&& q.hi) ||| (hi &&& carry₂)
  let rest := reduce ⟨p.lo ^^^ q.lo, mid ^^^ carry₁, hi ^^^ carry₂⟩ top
  (reduce rest.1 rest.2).1

private theorem decode_add (p q : Packed) (i : ℕ) :
    (decode (packAdd p q) i : ZMod 5) = (decode p i : ZMod 5) + (decode q i : ZMod 5) := by
  simp only [decode,packAdd,reduce,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
  cases p.lo.testBit i <;> cases p.mid.testBit i <;> cases p.hi.testBit i <;>
    cases q.lo.testBit i <;> cases q.mid.testBit i <;> cases q.hi.testBit i <;> decide

private def packScale : ℕ → Packed → Packed
  | 0, _ => packZero
  | n+1, p => packAdd p (packScale n p)

private theorem decode_scale (n : ℕ) (p : Packed) (i : ℕ) :
    (decode (packScale n p) i : ZMod 5) = n * (decode p i : ZMod 5) := by
  induction n with
  | zero => simp [packScale,packZero,decode,bitVal]
  | succ n ih =>
    rw [packScale,decode_add,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

private def packSum (n : ℕ) : (Fin n → Packed) → Packed :=
  match n with
  | 0 => fun _ => packZero
  | n+1 => fun f => packAdd (f 0) (packSum n (fun j => f j.succ))

private theorem decode_sum (n : ℕ) (f : Fin n → Packed) (i : ℕ) :
    (decode (packSum n f) i : ZMod 5) = ∑ t, (decode (f t) i : ZMod 5) := by
  induction n with
  | zero => simp [packSum,packZero,decode,bitVal]
  | succ n ih => rw [packSum,decode_add,Fin.sum_univ_succ,ih]

private def coeff (ws : Array Packed)
    (q : Fin m × BorderIndex (Fin d)) (s : Col (Fin m) (Fin n) (Fin d) (Fin b)) : ℤ :=
  decode (ws[(colCode s)]?.getD packZero) (rowCode q)

private theorem map_mat [CommRing K] [CommRing L] [DecidableEq I] [DecidableEq D]
    (f : K →+* L) (e : I → R)
    (Y Z : R → E D → K) (x : B → I → K) (y z : B → D → K) :
    (mat e Y Z x y z).map f =
      mat e (fun t j => f (Y t j)) (fun t j => f (Z t j))
        (fun t i => f (x t i)) (fun t j => f (y t j)) (fun t j => f (z t j)) := by
  ext ⟨i,⟨⟨j,k⟩,hk⟩⟩ s
  rcases s with ⟨t,l⟩ | (⟨l,v | w⟩ | ⟨t,v | w⟩) <;>
    cases j <;> cases k <;>
    simp [mat, Matrix.map_apply, extendZero, apply_ite] <;> split <;> simp_all

private theorem integral_surjectivity {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℤ) (B : Matrix J I ℤ)
    (hab : A.map (Int.castRingHom (ZMod 5)) * B.map (Int.castRingHom (ZMod 5)) = 1) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  let C := A * B
  have h2 : ((C.det : ℤ) : ZMod 5) = 1 := by
    change (Int.castRingHom (ZMod 5)) C.det = 1
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show C = A * B from rfl, Matrix.map_mul, hab,
      Matrix.det_one]
  have hne : C.det ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at h2
    exact (by decide +kernel : (0 : ZMod 5) ≠ 1) h2
  have hu : IsUnit (C.map (Int.castRingHom ℂ)).det := by
    apply isUnit_iff_ne_zero.mpr
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    change (C.det : ℂ) ≠ 0
    exact_mod_cast hne
  have hsurj : Function.Surjective (C.map (Int.castRingHom ℂ)).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
  intro y
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨(B.map (Int.castRingHom ℂ)).mulVec x, ?_⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  exact hx

private def evalCert {m n d b : ℕ} (h : m ≤ n) (X Y Z Yb Zb : Array ℕ) (ws : Array Packed)
    (i : Fin m) (jk : BorderIndex (Fin d)) (q : Fin m × BorderIndex (Fin d)) : ZMod 5 :=
  let (j,k) := jk.val
  let cf (s : Col (Fin m) (Fin n) (Fin d) (Fin b)) : ZMod 5 := coeff ws q s
  let y (t : Fin n) (j : E (Fin d)) : ZMod 5 := tab Y t.val (d+2) (axisCode j)
  let z (t : Fin n) (j : E (Fin d)) : ZMod 5 := tab Z t.val (d+2) (axisCode j)
  let x (t : Fin b) : ZMod 5 := tab X t.val m i.val
  let yy (t : Fin b) (k : Fin d) : ZMod 5 := tab Yb t.val d k.val
  let zz (t : Fin b) (k : Fin d) : ZMod 5 := tab Zb t.val d k.val
  (∑ t, cf (.inl (t,i)) * (y t j * z t k)) +
    cf (.inr (.inl (i,.inl j))) * z (embed h i) k + y (embed h i) j * cf (.inr (.inl (i,.inr k))) +
    ∑ t, x t * (extendLeft (fun v => cf (.inr (.inr (t,.inl v)))) j * extendZero (zz t) k +
      extendZero (yy t) j * extendLeft (fun w => cf (.inr (.inr (t,.inr w)))) k)

private theorem certify {m n d b : ℕ} (h : m ≤ n) (X Y Z Yb Zb : Array ℕ) (ws : Array Packed)
    (hn : ∀ i : Fin m, tab Y (embed h i).val (d+2) 0 = 1 ∧ tab Z (embed h i).val (d+2) 0 = 1)
    (hc : ∀ (i : Fin m) (jk : BorderIndex (Fin d)) (q : Fin m × BorderIndex (Fin d)),
      evalCert (b := b) h X Y Z Yb Zb ws i jk q = if (i,jk) = q then 1 else 0) :
    Local (D := Fin d) (B := Fin b) (embed h) := by
  let Y₀ (t : Fin n) (j : E (Fin d)) := tab Y t.val (d+2) (axisCode j)
  let Z₀ (t : Fin n) (j : E (Fin d)) := tab Z t.val (d+2) (axisCode j)
  let x₀ (t : Fin b) (i : Fin m) := tab X t.val m i.val
  let y₀ (t : Fin b) (k : Fin d) := tab Yb t.val d k.val
  let z₀ (t : Fin b) (k : Fin d) := tab Zb t.val d k.val
  refine ⟨fun t j => Y₀ t j,fun t j => Z₀ t j,fun t i => x₀ t i,fun t j => y₀ t j,
    fun t j => z₀ t j,?_,?_⟩
  · intro i
    obtain ⟨hy,hz⟩ := hn i
    change (Y₀ (embed h i) (left 0) : ℂ) ≠ 0 ∧ (Z₀ (embed h i) (left 0) : ℂ) ≠ 0
    simp [Y₀,Z₀,axisCode,hy,hz]
  let f := Int.castRingHom ℂ
  change Function.Surjective (mat (embed h) (fun t j => f (Y₀ t j)) (fun t j => f (Z₀ t j))
    (fun t i => f (x₀ t i)) (fun t j => f (y₀ t j)) (fun t j => f (z₀ t j))).mulVec
  rw [← map_mat f (embed h) Y₀ Z₀ x₀ y₀ z₀]
  let B : Matrix (Col (Fin m) (Fin n) (Fin d) (Fin b)) (Fin m × BorderIndex (Fin d)) ℤ :=
    fun s q => coeff ws q s
  apply integral_surjectivity _ B
  ext ⟨i,jk⟩ q
  rw [Matrix.one_apply, map_mat]
  change (mat _ _ _ _ _ _).mulVec (fun s => ((B s q : ℤ) : ZMod 5)) (i,jk) = _
  obtain ⟨⟨j,k⟩,hk⟩ := jk
  let cf (s : Col (Fin m) (Fin n) (Fin d) (Fin b)) : ZMod 5 := coeff ws q s
  let u (t : Fin n) (i : Fin m) := cf (.inl (t,i))
  let V (i : Fin m) (j : E (Fin d)) := cf (.inr (.inl (i,.inl j)))
  let W (i : Fin m) (k : E (Fin d)) := cf (.inr (.inl (i,.inr k)))
  let v (t : Fin b) (j : Fin 2) := cf (.inr (.inr (t,.inl j)))
  let w (t : Fin b) (k : Fin 2) := cf (.inr (.inr (t,.inr k)))
  have hfun : (fun s => ((B s q : ℤ) : ZMod 5)) =
      Sum.elim (fun p => u p.1 p.2)
        (Sum.elim (fun p => p.2.elim (V p.1) (W p.1)) (fun p => p.2.elim (v p.1) (w p.1))) := by
    funext s
    rcases s with ⟨t,l⟩ | (⟨l,j' | k'⟩ | ⟨t,j' | k'⟩) <;> rfl
  rw [hfun, action]
  exact hc i ⟨(j,k),hk⟩ q

private def packedEval {m n d b : ℕ} (h : m ≤ n) (X Y Z Yb Zb : Array ℕ)
    (ws : Array Packed) (i : Fin m) (jk : BorderIndex (Fin d)) : Packed :=
  let (j,k) := jk.val
  let cf (s : Col (Fin m) (Fin n) (Fin d) (Fin b)) := ws[(colCode s)]?.getD packZero
  let y (t : Fin n) (q : E (Fin d)) := Y[t.val*(d+2)+axisCode q]?.getD 0
  let z (t : Fin n) (q : E (Fin d)) := Z[t.val*(d+2)+axisCode q]?.getD 0
  let x (t : Fin b) := X[t.val*m+i.val]?.getD 0
  let yy (t : Fin b) (q : Fin d) := Yb[t.val*d+q.val]?.getD 0
  let zz (t : Fin b) (q : Fin d) := Zb[t.val*d+q.val]?.getD 0
  packAdd (packAdd (packAdd
    (packSum n fun t => packScale ((y t j * z t k)%5) (cf (.inl (t,i))))
    (packScale (z (embed h i) k) (cf (.inr (.inl (i,.inl j))))))
    (packScale (y (embed h i) j) (cf (.inr (.inl (i,.inr k))))))
    (packSum b fun t => packAdd
      (match j,k with
       | .inl v,.inr l => packScale ((x t * zz t l)%5) (cf (.inr (.inr (t,.inl v))))
       | _,_ => packZero)
      (match j,k with
       | .inr l,.inl w => packScale ((x t * yy t l)%5) (cf (.inr (.inr (t,.inr w))))
       | _,_ => packZero))

private theorem decode_zero (i : ℕ) : decode packZero i = 0 := by
  simp [packZero,decode,bitVal]

set_option maxHeartbeats 2500000 in
private theorem packedEval_sound {m n d b : ℕ} (h : m ≤ n) (X Y Z Yb Zb : Array ℕ)
    (ws : Array Packed) (i : Fin m) (jk : BorderIndex (Fin d)) (q : Fin m × BorderIndex (Fin d)) :
    (decode (packedEval (b := b) h X Y Z Yb Zb ws i jk) (rowCode q) : ZMod 5) =
      evalCert (b := b) h X Y Z Yb Zb ws i jk q := by
  obtain ⟨⟨j,k⟩,hk⟩ := jk
  cases j <;> cases k <;>
    simp only [packedEval,evalCert,coeff,tab,extendLeft,extendZero,Sum.elim_inl,Sum.elim_inr,
      decode_add,decode_sum,decode_scale,decode_zero,ZMod.natCast_mod,Nat.cast_mul,
      Int.cast_natCast,Nat.cast_zero,mul_zero,zero_mul,add_zero,zero_add,Finset.sum_const_zero,
      mul_assoc,mul_comm,mul_left_comm]

private theorem rowCode_injective : Function.Injective (@rowCode m d) := by
  have hc (j : E (Fin d)) : axisCode j < d+2 := by
    cases j with
    | inl j => change j.val < d+2; omega
    | inr j => change 2+j.val < d+2; omega
  have hci : Function.Injective (@axisCode d) := by
    intro j k h
    cases j <;> cases k <;> simp [axisCode] at h ⊢
    all_goals first | exact Fin.ext h | omega
  rintro ⟨i,⟨⟨j,k⟩,hj⟩⟩ ⟨i',⟨⟨j',k'⟩,hj'⟩⟩ he
  change (i.val*(d+2)+axisCode j)*(d+2)+axisCode k =
         (i'.val*(d+2)+axisCode j')*(d+2)+axisCode k' at he
  have hm (s t : ℕ) (ht : t < d+2) : (s*(d+2)+t)%(d+2) = t := by simp [Nat.mod_eq_of_lt ht]
  have hdiv (s t : ℕ) (ht : t < d+2) : (s*(d+2)+t)/(d+2) = s := by
    rw [Nat.mul_comm s, Nat.mul_add_div (by omega : 0 < d+2), Nat.div_eq_of_lt ht, Nat.add_zero]
  have hk := congrArg (fun r => r % (d+2)) he
  rw [hm _ _ (hc k), hm _ _ (hc k')] at hk
  have hjm := congrArg (fun r => r / (d+2)) he
  rw [hdiv _ _ (hc k), hdiv _ _ (hc k')] at hjm
  have hjj := congrArg (fun r => r % (d+2)) hjm
  rw [hm _ _ (hc j), hm _ _ (hc j')] at hjj
  have hi := congrArg (fun r => r / (d+2)) hjm
  rw [hdiv _ _ (hc j), hdiv _ _ (hc j')] at hi
  cases Fin.ext hi
  cases hci hk
  cases hci hjj
  rfl

private theorem certifyPacked {m n d b : ℕ} (h : m ≤ n) (X Y Z Yb Zb : Array ℕ)
    (ws : Array Packed)
    (hn : ∀ i : Fin m, tab Y (embed h i).val (d+2) 0 = 1 ∧ tab Z (embed h i).val (d+2) 0 = 1)
    (hc : ∀ (i : Fin m) (jk : BorderIndex (Fin d)),
      packedEval (b := b) h X Y Z Yb Zb ws i jk = ⟨2^rowCode (i,jk),0,0⟩) :
    Local (D := Fin d) (B := Fin b) (embed h) := by
  apply certify h X Y Z Yb Zb ws hn
  intro i jk q
  rw [← packedEval_sound, hc]
  by_cases hq : (i,jk) = q
  · subst q
    simp [decode,bitVal,Nat.testBit_two_pow]
  · have hnq : rowCode (i,jk) ≠ rowCode q := fun he => hq (rowCode_injective he)
    have hnq' := Ne.symm hnq
    simp [decode,bitVal,Nat.testBit_two_pow,hq,hnq,hnq']

set_option maxHeartbeats 0 in
private theorem seed40 : Seed 4 0 := by
  apply certifyPacked (m := 4) (n := 4) (d := 1) (b := 0) (by decide)
    (Array.mk []) (Array.mk [1, 0, 3, 1, 0, 2, 1, 1, 3, 1, 2, 1]) (Array.mk [1, 1, 3, 1, 3, 4, 1, 4, 1, 1, 4, 0]) (Array.mk []) (Array.mk [])
    (Array.mk [⟨0x83,0xa5,0x50⟩, ⟨0x400,0x14200,0xa000⟩, ⟨0x3000000,0x3600000,0xc0000⟩, ⟨0x600000000,0x600000000,0xd8000000⟩, ⟨0x51,0xc8,0x22⟩, ⟨0x8000,0x8000,0x5a00⟩, ⟨0x3000000,0xc0000,0x0⟩, ⟨0x6c0000000,0x18000000,0x0⟩, ⟨0x38,0x0,0x0⟩, ⟨0x4000,0x0,0x3000⟩, ⟨0x2cc0000,0x26c0000,0x0⟩, ⟨0xc0000000,0xe0000000,0x700000000⟩, ⟨0x18,0x30,0x0⟩, ⟨0x2000,0x4000,0x1000⟩, ⟨0x3580000,0x200000,0x800000⟩, ⟨0x300000000,0x700000000,0xf8000000⟩, ⟨0x90,0x4a,0x21⟩, ⟨0x18,0x18,0x0⟩, ⟨0x0,0x0,0x0⟩, ⟨0x47,0x27,0x88⟩, ⟨0x16,0x4,0x8⟩, ⟨0x0,0x0,0x0⟩, ⟨0x16400,0x4600,0x8000⟩, ⟨0x0,0x0,0x3000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x5e00,0x15200,0x8000⟩, ⟨0x3c00,0x2800,0x0⟩, ⟨0x0,0x0,0x0⟩, ⟨0x500000,0x12c0000,0x2800000⟩, ⟨0x200000,0x26c0000,0x0⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3d80000,0x3780000,0x0⟩, ⟨0x400000,0x3580000,0xa00000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x108000000,0x100000000,0x220000000⟩, ⟨0x80000000,0x498000000,0x40000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0xc0000000,0xc0000000,0x0⟩, ⟨0x0,0x0,0x0⟩, ⟨0x7c0000000,0x600000000,0x20000000⟩])
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem seed41 : Seed 4 1 := by
  apply certifyPacked (m := 4) (n := 5) (d := 2) (b := 1) (by decide)
    (Array.mk [4, 2, 4, 2]) (Array.mk [1, 2, 3, 2, 1, 4, 3, 3, 1, 1, 1, 0, 1, 3, 1, 4, 1, 0, 2, 2]) (Array.mk [1, 1, 2, 1, 1, 2, 1, 2, 1, 3, 2, 3, 1, 4, 4, 4, 1, 4, 4, 3]) (Array.mk [0, 2]) (Array.mk [2, 2])
    (Array.mk [⟨0x24200e31a910c4,0x3035124712cf1014,0x342019000000008⟩, ⟨0x324921aa225e,0x219822993085,0x610000100⟩, ⟨0x301100500246225e,0x342220012cf3085,0x24112621200100⟩, ⟨0x300200e0000225e,0x3060124700003085,0x15019000000100⟩, ⟨0x36613d110892018,0x3421247212030a0,0x3011200802460001⟩, ⟨0x30110000028b0000,0x342000002a00000,0x24000031000000⟩, ⟨0x24800000000,0x10000000000,0xb500000000⟩, ⟨0x1200e0000225e,0x3361124700003085,0x16019000000100⟩, ⟨0x24019631a91289,0x3035219812cf0339,0x342124100002002⟩, ⟨0x13d1023012db,0x124712fe035a,0x200821002004⟩, ⟨0x18e10891181,0x207721203085,0x10000246025a⟩, ⟨0x315019600002104,0x32521980000035a,0x3040124100001081⟩, ⟨0x3353324902462233,0x3035219812cf0007,0x621201140⟩, ⟨0x200e32b82104,0x12471200035a,0x19001021081⟩, ⟨0x33532143108912db,0x303511452120035a,0x21002462004⟩, ⟨0x201813d102460000,0x3389124712cf0000,0x22200821200000⟩, ⟨0x335332490246210e,0x3035219812cf03f2,0x621201001⟩, ⟨0x13d102cc12db,0x12471245035a,0x200821022004⟩, ⟨0x36632c131a91181,0x342219812cf3085,0x301100240000025a⟩, ⟨0x335113d100001181,0x3097124700003085,0x820080000025a⟩, ⟨0x3011200e1089028c,0x34212472120104a,0x24019002460101⟩, ⟨0x36613d1000002a3,0x342124700000384,0x3011200800002058⟩, ⟨0x3011200e0000237e,0x3421247000003b6,0x24019000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x200e31a922ef,0x124712cf03bf,0x19000001000⟩, ⟨0x3660000236612fb,0x3420000212003fa,0x3011000010892004⟩, ⟨0x200e31a92004,0x124712cf0020,0x19000001093⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3011000010231181,0x342000010223085,0x2400000044025a⟩, ⟨0x36600000200225e,0x342000012893085,0x3011000001640100⟩, ⟨0x335313d111100000,0x3035124700b90000,0x200820440000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3353324903442104,0x303521981108035a,0x620101081⟩, ⟨0x3011000010292104,0x34200002180035a,0x24000002461081⟩, ⟨0x24019633db12db,0x303521981169035a,0x342124100042004⟩, ⟨0x0,0x0,0x0⟩, ⟨0x301101820246225e,0x342231212cf3085,0x24100821200100⟩, ⟨0x33532068108912db,0x303510ab2120035a,0x11402462004⟩, ⟨0x0,0x0,0x0⟩, ⟨0x24138431a92104,0x303502b912cf035a,0x342004000001081⟩, ⟨0x301100a510892104,0x342004c2120035a,0x24000202461081⟩, ⟨0x3353002031a9225e,0x3035000012cf3085,0x8000000100⟩, ⟨0x301110e831a90000,0x34210aa12cf0000,0x24200000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x104c200e1089225e,0x36b124721203085,0x90019002460100⟩, ⟨0x8a13d131a91181,0x2082124712cf3085,0x31120080000025a⟩, ⟨0x1043249108912db,0x8621982120035a,0x2069000602462004⟩, ⟨0x0,0x0,0x0⟩, ⟨0x307601960246225e,0xf2219812cf3085,0x301124121200100⟩, ⟨0x33d3000031a9225e,0x3095000012cf3085,0x20000000000100⟩, ⟨0x33d03249000012db,0x3f621980000035a,0x1000600002004⟩, ⟨0x0,0x0,0x0⟩, ⟨0x366200e02460000,0x342124712cf0000,0x3011019021200000⟩, ⟨0x3011000010892104,0x34200002120035a,0x24000002461081⟩, ⟨0x24019610892104,0x303521982120035a,0x342124102461081⟩, ⟨0x36613d123661181,0x342124721203085,0x301120081089025a⟩])
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem seed42 : Seed 4 2 := by
  apply certifyPacked (m := 4) (n := 4) (d := 2) (b := 2) (by decide)
    (Array.mk [4, 4, 3, 4, 2, 4, 4, 0]) (Array.mk [1, 3, 0, 4, 1, 3, 1, 1, 1, 1, 4, 4, 1, 4, 0, 1]) (Array.mk [1, 1, 0, 0, 1, 4, 2, 0, 1, 4, 2, 4, 1, 2, 0, 4]) (Array.mk [3, 1, 0, 1]) (Array.mk [1, 3, 1, 1])
    (Array.mk [⟨0x11130303070019a,0x2bb003330243380,0x44030003020021⟩, ⟨0x30330000000,0x3300000000,0x300000030000⟩, ⟨0x330000030000,0x30003330000,0x330000000⟩, ⟨0x147000000000000,0x1267000000000000,0x2088000000000000⟩, ⟨0x1113003030001a1,0x2bb33003041030b,0x44003000240010⟩, ⟨0x22670340238d2221,0x228a032123860373,0x1100300410301004⟩, ⟨0x32de00a500000055,0x121200ff000000f0,0x12000000000000a⟩, ⟨0x2023000000000000,0x218a000000000000,0x1244000000000000⟩, ⟨0x2300a1,0x61000b,0x140010⟩, ⟨0x8a0055,0xc200f0,0x24000a⟩, ⟨0x30b9109e33461156,0x1089204e03400373,0x2000112000⟩, ⟨0x2003000000000000,0x2111000000000000,0x1220000000000000⟩, ⟨0x230091,0x610038,0x140002⟩, ⟨0x0,0x300000,0x30000⟩, ⟨0x33300000,0x30303330000,0x303000000000⟩, ⟨0x130030030330005a,0x115433003000000f,0x20290030000300a0⟩, ⟨0x33000243012,0x330003243080,0x330410028⟩, ⟨0x303003060002,0x33302400a3,0x30000503018⟩, ⟨0x303000030300,0x3303330300,0x30030000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3aa030333150220,0x1440033030500b0,0x11300000620108⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3aa0063307002ea,0x1443001302400f4,0x11001403020101⟩, ⟨0x20cc304203670096,0x21ec30123072008f,0x1212032400000060⟩, ⟨0x3aa0303130a112e,0x14400331348030c,0x11300020a520d1⟩, ⟨0x2ee033000a812d6,0x2bb330020a03078,0x100000313100101⟩, ⟨0x2ee033022411189,0x2bb330001270380,0x100000300002002⟩, ⟨0x0,0x0,0x0⟩, ⟨0x133230140063005a,0x21ec30013001000f,0x62031400a0⟩, ⟨0x20cc0340332500a5,0x21ec03210021000f,0x1212300400400050⟩, ⟨0x0,0x0,0x0⟩, ⟨0x1203326008000aa,0x12120364038800f0,0x20cc001030030005⟩, ⟨0x21982059002422ae,0x2203200103240387,0x104410a630411050⟩, ⟨0x330203b63006225c,0x116503cd30170378,0x88200003401080⟩, ⟨0x3aa010030701189,0x144030330240380,0x11100003022002⟩, ⟨0x0,0x0,0x0⟩, ⟨0x540000,0x9000610000,0x900020000⟩, ⟨0x33b900110000,0x3a303400000,0x30060000⟩, ⟨0x333b0024005a,0x34b0324000f,0x84304100a0⟩, ⟨0x0,0x0,0x0⟩, ⟨0x20cf033030030000,0x118b330030000000,0x220000303300000⟩, ⟨0x10ef300303300000,0x198330030000000,0x200003000030000⟩, ⟨0x30333300000,0x300003303330000,0x300000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x900000000000a5,0x900000000000f,0x50⟩, ⟨0x1312000000000055,0x21b10000000000f0,0x800000000000a⟩, ⟨0x1370000000000055,0x21150000000000f0,0x200000000000a⟩, ⟨0x0,0x0,0x0⟩, ⟨0x120000000000055,0x12120000000000f0,0x20cc00000000000a⟩, ⟨0x13320000000000aa,0x21ec0000000000f0,0x5⟩, ⟨0x55300303300000,0x144330030000000,0x2aa003000030000⟩, ⟨0x3aa303000030000,0x144003303330000,0x11030030000000⟩, ⟨0x1332332600540000,0x21ec036403520000,0x1030200000⟩, ⟨0x32de3042036700aa,0x12123012307200f0,0x120032400000005⟩, ⟨0x3062202,0x30240380,0x501009⟩, ⟨0x3511189,0x30170380,0x2002⟩])
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem seed43 : Seed 4 3 := by
  apply certifyPacked (m := 4) (n := 5) (d := 3) (b := 3) (by decide)
    (Array.mk [3, 4, 0, 4, 2, 2, 1, 3, 4, 2, 1, 3]) (Array.mk [1, 4, 3, 4, 2, 1, 0, 1, 3, 4, 1, 2, 2, 4, 3, 1, 2, 0, 4, 4, 1, 1, 2, 4, 0]) (Array.mk [1, 2, 0, 3, 3, 1, 3, 3, 1, 2, 1, 4, 0, 2, 0, 1, 2, 4, 3, 0, 1, 0, 1, 2, 0]) (Array.mk [2, 3, 4, 2, 4, 2, 1, 3, 1]) (Array.mk [4, 4, 1, 1, 2, 3, 2, 3, 3])
    (Array.mk [⟨0x846640003f40431b42310fee,0x1082c98c006442210420107cc,0x1020000030000404008001⟩, ⟨0x18846100001d0230480008eb6,0x8846d8063aa0220100010632,0x43820c00408400040000040⟩, ⟨0x3668000e8c000000200c61,0x845a30000f04000000200422,0x1080180000070000000100000⟩, ⟨0x846e20000400000000000843,0x10828b8000444000000100841,0x10400008a0000000200420⟩, ⟨0x1845620000970230500200232,0x8852300636c42201002001ae,0x2088c00008400200100040⟩, ⟨0x10c0c00060820010f2400039d,0x1042c80003c18210d6400071b,0x805178c00340421080000860⟩, ⟨0x846c580005b4000000000843,0x10825c8000324000000100841,0x1220000008000000200420⟩, ⟨0x846018000000000000000843,0x1082108000000000000100841,0x200000000000000200420⟩, ⟨0x1804118000000000000218402,0x844208000000000000208822,0x82000000000000000100041⟩, ⟨0xc10b80006346301803002f6,0x404c80600f442100410833a,0x800000908000a02010001⟩, ⟨0x10000c8463a00601744000000,0x1043820063a80420a82100718,0x8846108004500100002008c6⟩, ⟨0xc6080c6368c4002003009ac,0x8430280636c422010010898e,0x1000500000930010400010650⟩, ⟨0x40ac8003720600f82008251,0x81068c00220400e82110042,0x500000094001044200128⟩, ⟨0x18059b0c6368c400400300840,0x804d880636c4220500100b7a,0x2040000930010240000485⟩, ⟨0x10813a0003990000000300420,0x10825c8000a00000000100841,0x844810c0004c000000000002⟩, ⟨0x8c2c380030a0630282108401,0x44220c60454420302210a33,0x1000100000a0800040400018c⟩, ⟨0x1000088c6368c4002000009ec,0x10430380636c42201001089ec,0x884500000930010400210611⟩, ⟨0x1001778000210401846000000,0x10039280031d0201044000000,0x804080c00800000080000000⟩, ⟨0x10813a000081c000000300420,0x10825c8000b80000000100841,0x844810000040000000000002⟩, ⟨0x846100000000000000000843,0x1082200000000000000100841,0x200420⟩, ⟨0x430b0000a90001940210a32,0x8845800608300010c4010a30,0x10000080005480004020084c4⟩, ⟨0x18052e8c008100304040000a7,0x804e88c00a00020402200085,0x20000031c0000180100000⟩, ⟨0x430b0003b246003802008a5,0x884580c00e84421340208021,0x1000008000050010c0001075a⟩, ⟨0x18c408806054c211144110cc6,0x845068063d8421098211077b,0x2f10c00020420200000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3668c63a68400200008f9d,0x845a3006364022010011078d,0x1080180000114010400200060⟩, ⟨0x18c4088000400000000100200,0x845068000444000000200662,0x2f100008a0000000000811⟩, ⟨0x8860100000000000003080e0,0x10822480000000000001104a1,0x40900000000000000000806⟩, ⟨0x18c4280063b700104000000a4,0x845128c00558410600108420,0x2400000080220100210912⟩, ⟨0x0,0x0,0x0⟩, ⟨0x846640c63e280003460007bf,0x1082c98063aa0420502100b7a,0x1020000150010000200000⟩, ⟨0x18c4990c007e40319063002f6,0x845a30c60b2402100410833a,0x2448003018000240010001⟩, ⟨0x8078a0c605240114803103fd,0x1042e90c00068411e44110611,0x80140003880020102008800⟩, ⟨0x148c6016021018020033a,0x818c00c88001204200485,0x200003000400c42100840⟩, ⟨0x0,0x0,0x0⟩, ⟨0x81470c03398021446000251,0x818300030b8010822108087,0x40088060404000100210000⟩, ⟨0x18c4280000400000024100002,0x845128000444000480200422,0x24000008a0000000000841⟩, ⟨0x10818b80602042111ec2180c7,0x1082c9800032c2109422084e4,0x844240000490420000100a10⟩, ⟨0x270006349c000550310c62,0x804490c60704021764110671,0x1001020000020010802008084⟩, ⟨0x0,0x0,0x0⟩, ⟨0xc2200000cac000000100002,0x8442084008bc000000200422,0x1000110800240000000000841⟩, ⟨0x8c7460800e08000000100002,0x1043920800e08000000200422,0x2804001f0000000000841⟩, ⟨0x806880802840000000000000,0x100392880205c000000000000,0x650401380000000000000⟩, ⟨0x886908020808230500018652,0x10828084038b422010010898e,0x40040000640400200200020⟩, ⟨0x0,0x0,0x0⟩, ⟨0x1884450c0340003088200039d,0x884c80c6011c420a8200071b,0x43328000200201544000860⟩, ⟨0x8060d80636b0601744300840,0x1003a380600d8420a82100b7a,0x500000800010000000485⟩, ⟨0x430b0c60200000400008840,0x88458006318c021444010a10,0x100000800001001088200058f⟩, ⟨0x0,0x0,0x0⟩, ⟨0x1040b48c00250620300100e30,0x1082248c0005c4106002084e4,0x804010063800000000010003⟩, ⟨0x846380000ca06012c03186d5,0x8830480008a0400a04108a30,0x100081000004400040200010a⟩, ⟨0xc55d0000ca0400602308738,0x844d800008a02014c21109ac,0x2028000044000804000002⟩, ⟨0x3480c00c702018c4010886,0x8427c0c002e02014c21109ac,0x1084830003104400200208610⟩, ⟨0x10415e8c0000c6012c0218e94,0x802ab0c0019c400a04208612,0x4000063200000402100128⟩, ⟨0x0,0x0,0x0⟩, ⟨0x804188003720600f82010270,0x1005930c00220400e821104a5,0x244000009400104420890a⟩, ⟨0x1000148003468221dc60100a4,0x1000148c008ac2115440101ed,0x800810060100400200008210⟩, ⟨0x580003720600f8221892a,0x3150c00220400e82208b5a,0x4228000094001044100485⟩, ⟨0x0,0x0,0x0⟩, ⟨0x88716806018c0018c6100023,0x1083c08060050421244200338,0x40000000a00210100000084⟩, ⟨0x600c634f4611bc60100a4,0x404d0003aa84112440101ed,0x81928000000020400008210⟩, ⟨0x18042580034444316441182f7,0x844910c60c10220d82208673,0x820000002a8000000000908⟩, ⟨0x88600806349c600a06210610,0x1082110c60704420b042108a4,0x402000000200110c0108148⟩, ⟨0x618c038a0631fc4000020,0x40798063d844217c2008422,0x81020000048000000010909⟩, ⟨0xc2050000a906303003186d5,0x844a00060830421244108a30,0x100000000054800088200010a⟩, ⟨0x823c00005b8420a82008b7b,0x88582000032c21098211098c,0x1040408060000001044200400⟩, ⟨0x8060d80002b401040001039c,0x1003a38003594410600110252,0x500c00000220100208021⟩, ⟨0x40190003ce4620300008840,0x81370c600f4410600010a10,0xc0000020800000000058f⟩, ⟨0x10813a8000a54401ec6318929,0x1082680003170201144108863,0x844000c00480000000000400⟩, ⟨0x10818f0c00034001044308000,0x10824c0c00644400e82110548,0x844100003900200100000801⟩, ⟨0x18c4280000ca040020000018d,0x8451280008a022010010858c,0x2400000044010400210a32⟩, ⟨0x3528063710230500318e32,0x845128c005d822010010858c,0x1080280000824400200000001⟩])
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem seed51 : Seed 5 1 := by
  apply certifyPacked (m := 5) (n := 5) (d := 2) (b := 2) (by decide)
    (Array.mk [2, 2, 1, 2, 4, 2, 0, 3, 1, 2]) (Array.mk [1, 3, 3, 4, 1, 0, 1, 1, 1, 3, 1, 2, 1, 2, 0, 3, 1, 2, 1, 1]) (Array.mk [1, 2, 2, 0, 1, 1, 2, 4, 1, 4, 1, 1, 1, 2, 2, 1, 1, 0, 2, 2]) (Array.mk [1, 3, 0, 3]) (Array.mk [4, 3, 4, 2])
    (Array.mk [⟨0x2ac1001000d00000040,0x26b2115002d000000c1,0x2010024200d20000101c⟩, ⟨0x11e10000,0x30700000,0x2020000⟩, ⟨0x2053000030b811810004,0x26b0000009030800014,0x840000000102320041⟩, ⟨0x2ac105000df12b20010,0x26b216800d203330041,0x20100284002020000004⟩, ⟨0x22e9024300f222320004,0x20781242002d30800014,0x42114000001010041⟩, ⟨0x22380000002021011274,0x2094000000d203332270,0x430000000d10800102⟩, ⟨0x2030e00045,0xd230e30041,0xd00180010⟩, ⟨0xc70000035012b20051,0x20940000332603330014,0x2280000000020000000⟩, ⟨0x2ac102200f222320004,0x26b2122002d30800014,0x20100211000001010041⟩, ⟨0x6a3114002021010045,0x20e2124200d203330041,0x2040001000d10800010⟩, ⟨0xc7000000df12b22210,0x2094000000d203332240,0x2280000002020001107⟩, ⟨0x12e20000,0x3730000,0x20000000⟩, ⟨0xc7235623be21010004,0x20942115033c03330014,0x2281000104010800041⟩, ⟨0x20532303000d11810051,0x26b2101002d30800014,0x84100000d202320000⟩, ⟨0x82311400df12b20010,0x2081124200d203330041,0x2380001002020000004⟩, ⟨0x2238000000002101124c,0x2094000000000333226a,0x430000000010800181⟩, ⟨0x11610000,0x3800000,0x20120000⟩, ⟨0xc70000039012b20045,0x20940000332a03330041,0x2280000000020000010⟩, ⟨0x22380165002022320010,0x209402af00d230800041,0x433000000d01010004⟩, ⟨0x206e2356002021010045,0x87211500d203330041,0x2101000000d10800010⟩, ⟨0x22380000002021011265,0x2094000000d203332251,0x430000000d10800100⟩, ⟨0x1a20000,0x800000,0x2510000⟩, ⟨0xc70000032512b20000,0x20940000338503330000,0x2280000004820000000⟩, ⟨0x2ac133100f222320004,0x26b2112002d30800014,0x20100000000001010041⟩, ⟨0x3066235600df21010051,0x224211500d203330014,0x811000002010800000⟩, ⟨0xdf00001108,0xd20000021b,0x20000000a0⟩, ⟨0x2000001390,0xd200001118,0xd00000020⟩, ⟨0xdf0000123a,0xd20000121a,0x2000000081⟩, ⟨0x0,0x0,0x0⟩, ⟨0x235600f222323353,0x2115002d30801112,0x1000000001010004⟩, ⟨0x3114002021011017,0x124200d203332047,0x1000d10800000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x2053100100f22232238f,0x26b2115002d3080210f,0x840242000001011070⟩, ⟨0x31930000,0x20830000,0x2600000⟩, ⟨0x11310000,0x3700000,0x20820000⟩, ⟨0x33910000,0x23800000,0x620000⟩, ⟨0x0,0x0,0x0⟩, ⟨0xdf121b0010,0xd203d30041,0x2020000004⟩, ⟨0xdf216b0010,0xd203630041,0x2010800004⟩, ⟨0x22060000,0x30480000,0x1810000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x33100000000,0x103000000000,0x0⟩, ⟨0x13ab00000051,0x3e300000014,0x1400000000⟩, ⟨0x3000000000,0x103300000000,0x20000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x2053100100e100000045,0x26b211533a500000041,0x840242001000000010⟩, ⟨0x2ac235630e700000004,0x26b211530f900000014,0x20101000000000000041⟩, ⟨0x20532356038000000045,0x26b211503c300000041,0x841000000000000010⟩, ⟨0x0,0x0,0x0⟩, ⟨0x2ac03e6000000000000,0x26b21a6000000000000,0x20101018000000000000⟩, ⟨0x2053201b000000000000,0x26b2085000000000000,0x840040000000000000⟩, ⟨0x2ac10c4000000000000,0x26b2385000000000000,0x2010000a000000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x1b0000d00000010,0x238002d00000041,0x200d200000004⟩, ⟨0x23100df00000004,0x28100d200000014,0x10a002000000041⟩, ⟨0x36000d00000051,0x196002d00000014,0x24900d200000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x20540243000000000000,0x20161242000000000000,0x10002114000000000000⟩, ⟨0x12100000000000000000,0x12000000000000000000,0x220000000000000000⟩, ⟨0x21540243000000000000,0x22141242000000000000,0x10012114000000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x20ec0243000d00000010,0x20951242002d00000041,0x211400d200000004⟩, ⟨0x233114000000000000,0x20361242000000000000,0x400001000000000000⟩, ⟨0x20d12356000000000045,0x292115000000000041,0x41000000000000010⟩, ⟨0x0,0x0,0x0⟩, ⟨0x2022320045,0xd230800041,0xd01010010⟩, ⟨0x12b20000,0x3330000,0x20000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x0,0x0,0x0⟩, ⟨0x2ac100100df11810000,0x26b211500d230800000,0x20100242002002320000⟩, ⟨0xc73114000021010051,0x20941242000003330014,0x2280001000010800000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x20530000000d11810051,0x26b0000002d30800014,0x84000000d202320000⟩])
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem seed53 : Seed 5 3 := by
  apply certifyPacked (m := 5) (n := 5) (d := 3) (b := 4) (by decide)
    (Array.mk [3, 0, 3, 1, 3, 3, 4, 1, 1, 4, 1, 3, 0, 4, 1, 4, 1, 2, 4, 4]) (Array.mk [1, 0, 2, 0, 0, 1, 2, 1, 0, 2, 1, 4, 1, 4, 4, 1, 4, 0, 4, 2, 1, 2, 1, 3, 0]) (Array.mk [1, 0, 4, 4, 2, 1, 4, 2, 0, 4, 1, 2, 3, 0, 0, 1, 4, 0, 2, 3, 1, 3, 0, 0, 3]) (Array.mk [0, 4, 2, 4, 3, 4, 4, 2, 2, 1, 4, 4]) (Array.mk [4, 2, 3, 2, 3, 3, 2, 0, 0, 3, 3, 4])
    (Array.mk [⟨0x9cd00016a88002180304e8200d10,0x41f00c7180801bd0630160200c30,0x20018000004024240000040102c3⟩, ⟨0x300c8000014a80419cc600344210942,0x2108ca0000008442840631b84010062,0x812500c0950820210000018000280⟩, ⟨0x11051400c709884073c6018a6000880,0x1087a118c062884100863040a0108e0,0x2008480000100422840000100000102⟩, ⟨0x18b2918c79d08608c4031c84210180,0x21060d00c76b88212106304160003a0,0x1000900000000402108000260000000⟩, ⟨0x20887c1800b40800d6c600388000160,0x10878118c1190821d646302a8210162,0x100000006008442080001c14000800⟩, ⟨0x110c160007280403f7060000e2003a0,0x108aa818c0848801a5c000130010322,0x2001410000530000080031ec0000800⟩, ⟨0x1816f1801ac8040428201f9a010b40,0x2108ca1800a58040c68231838010840,0x1004000006100020004000000200022⟩, ⟨0x318000000000000,0x420000000000000,0x840000000000000⟩, ⟨0x20827118c118880008c031ff0010a82,0x10887018c14b8801a5c0001300102a2,0x10400000600040252060000e200040⟩, ⟨0x1089c40001ac8423f74600730000920,0x10851400c0a40841634631936000820,0x2102090000100000088000008200242⟩, ⟨0x18ab70001cf8800d6c031806200022,0x21045500c6438821d64000006010aa0,0x10000018003004420806000c0000000⟩, ⟨0x2089a500c0958860a5060035a0102c2,0x10852500c1df082139c00005a200b80,0x1004a0000000402000031804000020⟩, ⟨0x110ece0006208c601146006000001e0,0x108b661800200c2018c631e08200220,0x2000110000c70000a400001f6010000⟩, ⟨0x8d318012908608c40302ac2101a0,0x6c300c06308210840007002000c2,0x40000000402210601850000a00⟩, ⟨0x2088cc1800b40800d6c6005d4000160,0x10852418c1190821d64630744210162,0x10000000600844208000182a000800⟩, ⟨0x1103c50000528800ce86000c6210b62,0x108b6400017b8821cec6318c0000082,0x20041a0000840442210000000000000⟩, ⟨0x1822100c0950c222100319c20002a0,0x210a0400000084428406319b4010062,0x10049200014a000118c000608200900⟩, ⟨0x30049418c6530863f700002f4000220,0x21060d00077a8821000001c520003a0,0x8920000084040000c000000210000⟩, ⟨0x1816f0000c60403e78000592000000,0x2108ca10c06a88018c0001f86010180,0x1004000006000000000000028200060⟩, ⟨0x300d4800c1ad0021008030664210002,0x2108190006a48442088001ae0000800,0x82021800100800d64600012000160⟩, ⟨0x300a0100c672040318c031ec0200822,0x21060118c1bd882139c631ece210002,0x80700000000040840000130000280⟩, ⟨0x18b290001ac88608c4030442210180,0x21060d00077a88212106004540003a0,0x10009018c0010402108001a20000000⟩, ⟨0x208ae918007204238c0030508010162,0x1087a118c0628841a5863040a0108e0,0x1001400070900001000018a4000000⟩, ⟨0x11029900c7080c22108030664000180,0x1089b01800a484429cc001ae0210000,0x2004040000430001210600012000220⟩, ⟨0x100f3500c072000084c6000c0200b42,0x108b820001bc0020100000006000202,0x20000800000180406b00318000100a0⟩, ⟨0x1104000006c60061738031ec0010b03,0x1084791800210422730631ece210542,0x200b0200c0000800004000130000080⟩, ⟨0x180a218067388000806007f6000840,0x21009200c7bd88018c00001f6000820,0x1002440000000402638031808200282⟩, ⟨0x0,0x0,0x0⟩, ⟨0x30020100c18c080008c60031c008082,0x210a0800c7bd8801a5c00185e200820,0x85721800420402520030080010340⟩, ⟨0x30075e00014a8443180600444100b22,0x21049b0000008841398001c50010302,0x882000c0950020420030220000080⟩, ⟨0x300f0218070808205206001020108c1,0x210b0200c66308411040019a40009d0,0x80790000108402088030408200002⟩, ⟨0xce1800e68800f70000000210a40,0x1161800c68821c60000000010a80,0x20000c601044200c000000000100⟩, ⟨0x30008318018d8001b54030528010b96,0x2108c218c1bd840273000003c010392,0x84240006420800000600242200040⟩, ⟨0x20842c0007280041b5860026a000bd8,0x1085b118c0848442b58630742010810,0x10a020000530820000000014000002⟩, ⟨0x0,0x0,0x0⟩, ⟨0x30098900c01000008402304b6010140,0x2104c900c0a40020004031a2e210102,0x80260001088040428400140000a00⟩, ⟨0x20802700c108804042843014a010b00,0x1088b80001188040c68600068000a40,0x107000000a40020004001c00200002⟩, ⟨0x30019d180673882073400125e010200,0x210a0e00c7bd884100c401114010342,0x84200000000402000200800000880⟩, ⟨0x2080a400c6728800218020292000a42,0x10802c1800628801bd00100302000c2,0x101400001080402424001c04010120⟩, ⟨0x0,0x0,0x0⟩, ⟨0x180a21800c700614246005c4200902,0x21009218002004224a86019c2010002,0x1002440006008800100000028000080⟩, ⟨0x11010218c7288c02104601b0a2100a2,0x10817200068484225a4631e0c210820,0x2002080000520041210000010000240⟩, ⟨0x11091f18c0210423ce000048c010802,0x1086ab18002108415200318502102a2,0x2000400006c60000000000202000100⟩, ⟨0x300e5c1806e70403de4000720000a02,0x21099000c6c60801bd0001be02102c2,0x8023000000000000800000e000100⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3004401806008440efc6018142003c0,0x2104550006c78041ef86302240101c0,0x8aa20000200022100000440000020⟩, ⟨0x50a18c0948840000601b420008c2,0x4091801de8441a50630380010082,0x800000600002200400001c200200⟩, ⟨0x180a20000d608615a0600102200902,0x21009200068480210840019a4010002,0x10024418c1280402848030408000080⟩, ⟨0x20842c00c010840284003180e0100a0,0x1085b10007190062008631936000202,0x10a021800620801314000600200940⟩, ⟨0x0,0x0,0x0⟩, ⟨0x61218076b0000f70030528200040,0x41f000719040062400003c200000,0x9c000c0008800080600242000380⟩, ⟨0x2080271806008c201140302922101c0,0x1088b80006c78440ef063007a2102c2,0x107000000200000000001d00000800⟩, ⟨0x0,0x0,0x0⟩, ⟨0x30089f0007280003c48030290200082,0x21070718c08480210280018ba200a20,0x80200000530040004600544000000⟩, ⟨0x187200000b40c01560001a2c010b40,0x2107070001188402de8001f86010840,0x10089800c0000000214000010200022⟩, ⟨0x50a18000080014206005d4200180,0x40908c07384228c0630744200082,0x80000018c084010000182a000860⟩, ⟨0x300e5c18c14a8c02188601d50200920,0x21099010c64304224a8000700200b80,0x802300008400410040300ac010042⟩, ⟨0x2084a6000442044331400061e010162,0x10842500c4300841210000512010b20,0x1084000038d80204a0001860200080⟩, ⟨0x188a11880a40001428000000010ba2,0x21049b1087288422a54000000000322,0x1003440040420840080000000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x208ee200071900210046018a6210862,0x108aa200c784044221063040a200322,0x100150000208800ce8000100000000⟩, ⟨0x20812e18005200606b4031800000362,0x1080ba18013180202906318c0010b40,0x1020000008c0000940000006200080⟩, ⟨0x1103c500c1cd8c629c0601d68000862,0x108b6400003384228c063007a200082,0x20041a0006000001420000280000100⟩, ⟨0x50a1806ca0403210001a2c000a42,0x40900c7eb0821084001f862000c2,0x8000000040040840000010010120⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3084250006528403318031d12000220,0x2004b918c17a0821210001f800003a0,0x10b0200008400408c4600068210000⟩, ⟨0x1cc1806738c0221800046a210b22,0x85c00c7bd8422420001920000062,0x186010000000041180000080000080⟩, ⟨0x8c2000c0300c026b8031806010a82,0x20843500064204026380000060102a2,0x10028218018d80018406000c0200040⟩, ⟨0x0,0x0,0x0⟩, ⟨0x318c1318000080015a00005920000c2,0x110a0b18c0c60422848001f862009e0,0x1200006200840214000028000200⟩, ⟨0x1002641800c70c025a0031c84200902,0x110ab018002004024a4630416010002,0x2084010006008001848000260000080⟩, ⟨0x1108040007ce00210046001a4210200,0x10868a1800420442210000550010082,0x2001210000300800ce803020a000840⟩, ⟨0x815400c18c0000bd4030064000880,0x8b4500c7bd802010c00048c0108e0,0x104881800420040420600100000102⟩, ⟨0x300d5400c14b0800310600730000000,0x210bc10007df0801844631936010180,0x80001800000402420000008200060⟩, ⟨0x0,0x0,0x0⟩, ⟨0x18e220001ac840318c000000200180,0x210a0e00077a882139c000000200082,0x10019118c0010040840000000000860⟩, ⟨0x3002541806108c026b8601bca000920,0x2100920006a48402638000268000820,0x802000c1090001840030410200242⟩, ⟨0x182b518c16b08608c460042c010060,0x21085c18011888210846301a2000102,0x1005000006000402210001840000880⟩, ⟨0x20827100c03000419cc031ff0010a82,0x10887000064204428400001300102a2,0x1040018018d882021060000e200040⟩, ⟨0x1102c60001090000294031d12200242,0x1082640007180000294001f80000820,0x2000101800a48000108600068000100⟩, ⟨0x20d18c0210c2200000061e200a80,0xbc01800210442b58000512010b20,0x4120006c60001000001860000042⟩, ⟨0x182211801ac80615a0601e9c000300,0x210a041800a58422420001d14200322,0x1004920006100800218030020010840⟩, ⟨0x2088330006c60020844600138000302,0x10866f1800210040c68000608000900,0x1018000c00000000000318062100c0⟩, ⟨0x20813118c0d7880008c031ff0010a82,0x108b6618c0848801a5c0001300102a2,0x10488000728040252060000e200040⟩, ⟨0x186be18c7ac8c0252c60013e2102c2,0x21055700077b04025a0631ece200840,0x1008000000000001a50000000000020⟩, ⟨0x30049400c6e60860a50000050010102,0x21060d18c0c6082139c0002a4000ac0,0x89200000008402000001c02000020⟩, ⟨0x2087720006528c2218c0000c8000322,0x10857318c17a04428c40001f0010880,0x108080000840001000000606000000⟩, ⟨0x20802700061100406b0031b58200802,0x1088b81800a58040efc630058200102,0x107000001080020100000002010220⟩, ⟨0x208e700001cf8403f7060181e000000,0x10887800c6438801a5c631b04010180,0x101031800300000080000080200060⟩, ⟨0x208d240006d60041ad4000050210220,0x1089b018c08504429cc0002a4210000,0x102090001288820000001c02000180⟩, ⟨0x0,0x0,0x0⟩])
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem seed60 : Seed 6 0 := by
  apply certifyPacked (m := 6) (n := 6) (d := 2) (b := 0) (by decide)
    (Array.mk []) (Array.mk [1, 4, 4, 2, 1, 2, 0, 0, 1, 1, 1, 4, 1, 2, 0, 4, 1, 0, 1, 0, 1, 3, 4, 3]) (Array.mk [1, 1, 0, 4, 1, 1, 2, 2, 1, 4, 4, 3, 1, 0, 2, 0, 1, 3, 0, 1, 1, 2, 3, 3]) (Array.mk []) (Array.mk [])
    (Array.mk [⟨0x2291,0x1000,0x146⟩, ⟨0xb00000,0xb40000,0x4b0000⟩, ⟨0x30a600000000,0x32000000000,0x5800000000⟩, ⟨0x201000000000000,0x16000000000000,0x60000000000000⟩, ⟨0x20030000000000000000,0x12220000000000000000,0x1c00000000000000000⟩, ⟨0x106d00000000000000000000,0x215900000000000000000000,0x28000000000000000000000⟩, ⟨0x1099,0x9a,0x2044⟩, ⟨0x1010000,0x3960000,0x680000⟩, ⟨0x30a600000000,0x4500000000,0x30800000000⟩, ⟨0x20f4000000000000,0x94000000000000,0xb000000000000⟩, ⟨0x20400000000000000000,0x10200000000000000000,0x100000000000000000⟩, ⟨0x103a00000000000000000000,0x200800000000000000000000,0x8100000000000000000000⟩, ⟨0x10ed,0x30de,0x0⟩, ⟨0x10d0000,0xd00000,0x2000000⟩, ⟨0x205800000000,0x307e00000000,0x38000000000⟩, ⟨0x68000000000000,0xe1000000000000,0x16000000000000⟩, ⟨0x10c00000000000000000,0x10900000000000000000,0x20000000000000000000⟩, ⟨0x101500000000000000000000,0x201500000000000000000000,0x4200000000000000000000⟩, ⟨0x2122,0x3030,0x201⟩, ⟨0x21e00000,0x3e00000,0x100e0000⟩, ⟨0x306a00000000,0x35700000000,0x8000000000⟩, ⟨0x28a000000000000,0x238000000000000,0x1040000000000000⟩, ⟨0x13400000000000000000,0x12620000000000000000,0x20110000000000000000⟩, ⟨0x311900000000000000000000,0x121900000000000000000000,0x8200000000000000000000⟩, ⟨0x10ed,0xed,0x2000⟩, ⟨0x1120000,0x3300000,0x10000⟩, ⟨0x309700000000,0x33dd00000000,0x0⟩, ⟨0x62000000000000,0x43000000000000,0x14000000000000⟩, ⟨0x308a0000000000000000,0x22420000000000000000,0x100000000000000000⟩, ⟨0x20a100000000000000000000,0x206b00000000000000000000,0x100400000000000000000000⟩, ⟨0x2203,0x332,0x10cc⟩, ⟨0xcd0000,0x1e0000,0x200000⟩, ⟨0x330400000000,0x305600000000,0x0⟩, ⟨0x74000000000000,0x3c000000000000,0x283000000000000⟩, ⟨0x20230000000000000000,0x12820000000000000000,0x1400000000000000000⟩, ⟨0x216500000000000000000000,0x26800000000000000000000,0x0⟩, ⟨0x244,0x1374,0x88⟩, ⟨0x1220,0x2399,0x0⟩, ⟨0x23cf,0x1323,0x10⟩, ⟨0x0,0x0,0x0⟩, ⟨0x11a,0x9a,0x264⟩, ⟨0x20a3,0x3091,0x8⟩, ⟨0x251,0x343,0x24⟩, ⟨0x0,0x0,0x0⟩, ⟨0x2650000,0x340000,0x1020000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x480000,0x1c00000,0x2040000⟩, ⟨0x22880000,0xc0000,0x1400000⟩, ⟨0x11320000,0x20000,0x22890000⟩, ⟨0x650000,0x1c0000,0x20000⟩, ⟨0x21780000,0x30700000,0x2830000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x20c100000000,0x109a00000000,0x30400000000⟩, ⟨0x209400000000,0x23de00000000,0x102100000000⟩, ⟨0x227000000000,0x116600000000,0x100000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x36300000000,0x306700000000,0x9800000000⟩, ⟨0xfa00000000,0x307400000000,0x30000000000⟩, ⟨0x336500000000,0x3e500000000,0x0⟩, ⟨0x0,0x0,0x0⟩, ⟨0x128b000000000000,0x8000000000000,0x2020000000000000⟩, ⟨0x2210000000000000,0x3020000000000000,0x2000000000000⟩, ⟨0x129000000000000,0xb4000000000000,0x42000000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x202000000000000,0x39000000000000,0xc4000000000000⟩, ⟨0x29d000000000000,0x4b000000000000,0x2020000000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x20b5000000000000,0x2063000000000000,0x208000000000000⟩, ⟨0x20830000000000000000,0x11910000000000000000,0x2000000000000000000⟩, ⟨0x10700000000000000000,0x10500000000000000000,0x20000000000000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x23100000000000000000,0x32020000000000000000,0xc10000000000000000⟩, ⟨0x220000000000000000,0x2a30000000000000000,0x1180000000000000000⟩, ⟨0x32810000000000000000,0x21c90000000000000000,0x200000000000000000⟩, ⟨0x23540000000000000000,0x12820000000000000000,0x210000000000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x30200000000000000000000,0x211200000000000000000000,0x102000000000000000000000⟩, ⟨0x36300000000000000000000,0x18600000000000000000000,0x100800000000000000000000⟩, ⟨0x5400000000000000000000,0x135100000000000000000000,0x2000000000000000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x136600000000000000000000,0x21e800000000000000000000,0x1100000000000000000000⟩, ⟨0x201400000000000000000000,0x200600000000000000000000,0x10c800000000000000000000⟩, ⟨0x110500000000000000000000,0x222800000000000000000000,0x9000000000000000000000⟩, ⟨0x0,0x0,0x0⟩])
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem seed62 : Seed 6 2 := by
  apply certifyPacked (m := 6) (n := 6) (d := 3) (b := 3) (by decide)
    (Array.mk [2, 2, 3, 1, 0, 4, 1, 4, 1, 3, 4, 3, 2, 1, 1, 1, 0, 2]) (Array.mk [1, 2, 3, 0, 1, 1, 2, 2, 1, 3, 1, 4, 4, 2, 2, 1, 2, 2, 1, 4, 1, 1, 4, 0, 3, 1, 4, 1, 4, 4]) (Array.mk [1, 0, 0, 0, 1, 1, 3, 0, 1, 2, 1, 2, 2, 1, 0, 1, 2, 3, 2, 0, 1, 1, 3, 3, 4, 1, 4, 3, 1, 2]) (Array.mk [0, 2, 2, 4, 4, 2, 4, 2, 4]) (Array.mk [4, 0, 1, 3, 0, 2, 2, 0, 4])
    (Array.mk [⟨0x60018a0086a90084b28001ce8000090100203,0x3190c0002310084c0042284000028a000006,0x63001090600420508402140001442100f0⟩, ⟨0x601e342101140000520840c6c0107900108a9,0x601e3400000200420e8841e70011510000191,0x300821082a90085a0042210002082a000246⟩, ⟨0x3063000000000c6a5804208c0215a8010840,0x63000000000000422e0442104010828010808,0x1080000000001400821840000002000102⟩, ⟨0x31e341082a90080440c625a4000000000285,0x3190c3183bd0080d98422634000000000264,0x6000820000020041020001000000000010812⟩, ⟨0x2109150000000000000000000000000,0x1090000000000000000000000000,0x1086e20000000000000000000000000⟩, ⟨0x6302d621011400c7940423310031d80010872,0x6304260000020043160841e70021582000264,0x18001082a9000069000000c000028000081⟩, ⟨0x601e342101160000280840c6c00002a200a03,0x601e343183bd0001208841e7002158221022c,0x3008200000000001104221000108000001d0⟩, ⟨0x2101140000520840c6c2301540001ab,0x200420e8841e7042034400009b,0x1082a90085a00422100000488010a04⟩, ⟨0x18041082a900005204024a0031d800109e1,0x318043183bd00420e8802ef00215820109d1,0x7ba0000020085a0000100800002800020c⟩, ⟨0x601e341082a900c4828840c6c00002a0000a3,0x601e343183bd0844c00841e700215820000d9,0x300820000021002250422100010800000304⟩, ⟨0x2100140000000000000000000000000,0x3000400000000000000000000000000,0x82830000000000000000000000000⟩, ⟨0x1d681082ab00006b084039000002a000285,0x6304240000020043160841180021582000264,0x2922101140084800422424010800010812⟩, ⟨0x1118000000000000000210,0x1208000000000000000019,0x80000000000000000120⟩, ⟨0x28000000000053c00035c,0x12080000000002a80000d9,0x110000000000000000022⟩, ⟨0x631eb621011400437d08218680215a80000a3,0x300820000020084e90c420000108280000d9,0x1082a90000020000394000002000304⟩, ⟨0x11a800000000000000007a,0x498000000000000000326,0x200000000000000000081⟩, ⟨0x2100140000000000000000000000000,0x3002b70000000000000000000000000,0x80400000000000000000000000000⟩, ⟨0x67421011600425c8c62008010802000130,0x2503183bd0085f00422088010828010b24,0x190a000000000002000194402158000008b⟩, ⟨0x300002101140000520423ad000002a2009bc,0x7ba00000200420e884100802158220022c,0x18041082a90085a00000520010800000003⟩, ⟨0x2101160084b2800121c220a680000e1,0x300823183bd0084c0042210c210f42010893,0x601e340000000042050840c60401014000204⟩, ⟨0x3000021011400425c8c00e78010802000030,0x7ba0000020085f0040100001082800022c,0x18041082a900000200021800215800109c1⟩, ⟨0x188600000008458a0001ce8000000000130,0x63018a0000000084ed0422840000000010b24,0x630000000100210884021400000000008b⟩, ⟨0x10043e0000000000000000000000000,0x3000600000000000000000000000000,0xb810000000000000000000000000⟩, ⟨0x63010a21011400c794042394c031d80010872,0x6305a80000020043160841944021582000264,0x18441082a90000690000080000028000081⟩, ⟨0x28000000000000000006b,0x1208000000000000000113,0x110000000000000000200⟩, ⟨0x50000000,0x240000000,0x2000000⟩, ⟨0x6b22101160084820c62b50010802010a16,0x1e343183bd0084e90422634010828010893,0x6301080000000043140001000021580000060⟩, ⟨0x1aa800000000000000007a,0xf80000000000000000326,0x50000000000000000081⟩, ⟨0x631eb60005e10000310c62d6001084c0000a3,0x300822001ed000019042210c0109740000d9,0xa000001008001210021600000304⟩, ⟨0x2940000000000000000b58000000000000,0x8400000000000000008c4000000000000,0x1080000000000000000420000000000000⟩, ⟨0x8,0x102,0x40⟩, ⟨0x28000000000056800035c,0x12080000000000680000d9,0x110000000000002000022⟩, ⟨0x6b22101160001118803ad40108020109e1,0x1e343183bd00012088017bc0108280109d1,0x630108000000000008040000002158000020c⟩, ⟨0x18b000000000000000007a,0xe88000000000000000326,0x140000000000000000081⟩, ⟨0x2089740000000000000000000000000,0xc420000000000000000000000000,0x1102890000000000000000000000000⟩, ⟨0x25621011600011180000000214660001ab,0x18263183bd00012080000000108fe00009b,0x2004000000000000080000000000300010a04⟩, ⟨0x6000821082a9004245000039c0215a80008f0,0x60190c3183bd0084c00000738010828010aa0,0x20000328000840000002100006⟩, ⟨0x6000001082ab00014a0000b5800002a100a94,0x8200000200422e00008c4021582100017,0x190c2101140084818000420010800010000⟩, ⟨0x601e342101140042450840c6c00002a210d69,0x601e340000020084c00841e70021582110059,0x300821082a90000328422100010800000200⟩, ⟨0x63190c00000000010884234a80215a800812d,0x1e3400000000001908416bc0108280000db,0x820000000000200000840000002200200⟩, ⟨0x0,0x0,0x0⟩, ⟨0x630738100a2100c6a58c6200800034e0000ea,0x63018a00023100422e042208800028a0103a2,0x18042004020001400001944000010000004⟩, ⟨0x63190c1082ab00436404234a80000000003d4,0x1e340000020085c188416bc000000000115,0x8221011400000a000084000000001002a⟩, ⟨0x631eb6208aab000028084052800034e200100,0x3008201818e000120884100800028a010184,0x1004100000110422ad000001000084a⟩, ⟨0x73800000000437d0840390010802210000,0x6006b20000000084e9084118001082801090c,0x3180400000000000204224240215800000c0⟩, ⟨0x0,0x0,0x0⟩, ⟨0x18041082ab0042448001520411a04010bcd,0x318040000020084d88422ff041124000022c,0x7ba2101140001030840008220012000010⟩, ⟨0x1fbe21011600007288405286315a8000130,0x7ba3183bd004237884100822087a010b24,0x300000000000084800422ad000020000008b⟩, ⟨0x6b200000000c7ac8840a546008f8010a14,0x1e3400000000420e88416bc20070200009b,0x6301080000000000500422000000000000120⟩, ⟨0x60000000000000437d0000b584105e80001ab,0x820000000084e900008c440103a00009b,0x190c0000000000020000420200a00010a04⟩, ⟨0x0,0x0,0x0⟩, ⟨0x6001082101140042448c62ad84310d60002c7,0x6300000000020084d88422ff0220a82010a6e,0x6301082a90001030001000000420000110⟩, ⟨0x190c1082ab00c6a58c62214001f08010902,0x60190c00000200422e0422840421608000142,0x8221011400014000014a82100d6000008⟩, ⟨0x601e3421011400c6850840390601916000285,0x601e340000020042378841180421224000264,0x300821082a90000400422424010408010812⟩, ⟨0x7381082ab0085a200004a4020b0a010bcd,0x6006b20000020085f000008c441086c00022c,0x3180421011400420c8000318201090000010⟩, ⟨0x0,0x0,0x0⟩, ⟨0x60010821011600c7ac840194800002a00021c,0x6300003183bd00420e8c025a40215820109d1,0x6300000000000500000000010800000020⟩, ⟨0x6001081082a900437d040184c0215a80000e1,0x6300003183bd0084e90422520010828010893,0x6300000020000020040000000002000204⟩, ⟨0x60018a00000000848b8802214031d80000048,0x3190c0000000085c18c20218021582000142,0x6300000000042240041420000028010800⟩, ⟨0x6000821082a900c7940002730031d8000007a,0x60190c3183bd004316006273c021582000326,0x20000690401840000028000081⟩, ⟨0x0,0x0,0x0⟩, ⟨0x63190c1082a900437d00010800215a80000e1,0x1e343183bd0084e90422294010828010893,0x820000020000020840960000002000204⟩, ⟨0x18861082ab000031000286000002a000030,0x63018a000002000019040286002158200022c,0x63021011400010088013940108000109c1⟩, ⟨0x84b288612080001c40000a3,0x84c008222a80001540000d9,0x4205040051400020a000304⟩, ⟨0x0,0x0,0x0⟩, ⟨0xc6a58c2090c00021a000000,0x422e0441904000154000000,0x14000020c0000080000000⟩, ⟨0x301081082ab080437042394c010802010a16,0x7380000020804d80841944010828010893,0x6000002101141003008000080021580000060⟩, ⟨0x6001082101161806e400019c4031d80010a14,0x6300003183bd100264842208802158200009b,0x6300000000000120840000000028000120⟩, ⟨0x300821082ab1881110423310031d80000130,0x601e340000021087128841e70021582010b24,0x210114004048000000c00002800008b⟩, ⟨0x18042101160840130001520010802010a16,0x318043183bd0800480422ff0010828010893,0x7ba0000001001200840008021580000060⟩, ⟨0x0,0x0,0x0⟩, ⟨0x190c1082a91007000000c600108020108a9,0x60190c3183bd1043000000738010828000191,0x820000020880bd8000084021580000246⟩, ⟨0x2101140881b3800121c0215a8000385,0x30082000002108364042210c010828000326,0x601e341082a90044080840c60000002000058⟩, ⟨0x1fbe010b271804c18001ce8021466010902,0x7ba018d8e0804b004228400108fe000142,0x300000000100002020840214000300000008⟩, ⟨0x0,0x0,0x0⟩, ⟨0x1fbe2006230801420840c6c021730010872,0x7ba300c021002060841e70010974000264,0x300000000100004998422100000008000081⟩, ⟨0x2083e3000028000121c0215a800035c,0x30082118128000120842210c0108280000d9,0x601e340000140000110840c60000002000022⟩, ⟨0x200ba1000028000121c0215a800035c,0x30082200168000120842210c0108280000d9,0x601e340004140000110840c60000002000022⟩, ⟨0x30082210f810001088423310031d80000385,0x601e34218c000000190841e70021582000326,0x10001e000020000000c000028000058⟩, ⟨0x631eb601045e0001118c62d600108020000a3,0x3008200039f000120842210c0108280000d9,0x8200000080001210021580000304⟩, ⟨0x0,0x0,0x0⟩, ⟨0x1109c2000031000000000021a000000,0x300e840000190000000000154000000,0x80380001008000000000080000000⟩, ⟨0x1088d9000031000000000021a000000,0x181080000190000000000154000000,0x2004060001008000000000080000000⟩, ⟨0x105300001118000000000090000000,0x30c000120800000000028a000000,0x88820000080000000000144000000⟩, ⟨0x10538000028000000000034e000000,0x18f2a000120800000000028a000000,0x110000000000010000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x2006322101140000728840a540215a800007a,0x63042000000200423788416bc010828000326,0x198c1082a90084800422000000002000081⟩, ⟨0x20056e21011400859b0c62ad8000000000130,0x2002540000020084d88422ff0000000010b24,0x4318801082a9004204000100000000000008b⟩, ⟨0x20098e21011400859b042394c000000000130,0x1d2c0000020084d88841944000000010b24,0x302501082a9004204000008000000000008b⟩, ⟨0x421eb61082ab00c7940840080031d80000130,0x205aa0000020043160841944021582010b24,0x10000210114000069042200800002800008b⟩, ⟨0x0,0x0,0x0⟩, ⟨0x18801082a900848b8001520021730010840,0x203183bd0085c18422ff0010974010808,0x3180000020042240840008000008000102⟩, ⟨0x3181082ab00c69c08405280000e40108a9,0x1f1a00000200430708410080214d6000191,0x442101140000408422ad0010a00000246⟩, ⟨0x4841082ab00c794084039000002a010872,0x18a20000020043160841180021582000264,0x1402101140000690422424010800000081⟩, ⟨0x1b0e1082a900848b8001210021730010840,0x36c3183bd0085c18422634010974010808,0x900000020042240840180000008000102⟩, ⟨0x0,0x0,0x0⟩, ⟨0x18861107270001438840a540002b0000048,0x63018a30000200430708416bc02145c000142,0x6300088980084980422000010902010800⟩, ⟨0x6b210889a00848b8c622140108020109e1,0x1e34018fbd0085c184228400108280109d1,0x63010820000000422400014a802158000020c⟩, ⟨0x31e342101140084b28c625a400002a0000e1,0x3190c0000020084c00422634021582010893,0x6000821082a90042050001000010800000204⟩, ⟨0x198e1082a900436400004a400002a010840,0x823183bd0085c180008c4021582010808,0x60000000000200000a0000318010800000102⟩, ⟨0x208488000028000000000034e000000,0x31818c000120800000000028a000000,0x8000000110000000000010000000⟩, ⟨0x208888000028000000000034e000000,0xc00000120800000000028a000000,0x1101040000110000000000010000000⟩, ⟨0x28000121c0215a800035c,0x30082000000000120842210c0108280000d9,0x601e340000000000110840c60000002000022⟩, ⟨0x1082ab000028000121c0215a800035c,0x30082000002000120842210c0108280000d9,0x601e342101140000110840c60000002000022⟩, ⟨0x18861082ab00014a084039000002a000048,0x63018a00000200422e0841180021582000142,0x6302101140084818422424010800010800⟩, ⟨0x6b22101160084b28c625a40108020109e1,0x1e343183bd0084c004226340108280109d1,0x630108000000004205000100002158000020c⟩, ⟨0x63190c21011600c7ac84234a800002a00035c,0x1e343183bd00420e88416bc0215820000d9,0x820000000000500000840010800000022⟩, ⟨0x60018a00000000c7ac800121000002a00021c,0x3190c00000000420e84226340215820109d1,0x6300000000000500840180010800000020⟩])
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem seed71 : Seed 7 1 := by
  apply certifyPacked (m := 7) (n := 7) (d := 3) (b := 2) (by decide)
    (Array.mk [1, 2, 1, 4, 0, 0, 4, 3, 2, 3, 4, 2, 1, 3]) (Array.mk [1, 0, 1, 2, 4, 1, 0, 4, 1, 3, 1, 1, 1, 3, 1, 1, 2, 3, 1, 2, 1, 3, 4, 1, 3, 1, 0, 3, 0, 0, 1, 4, 4, 1, 3]) (Array.mk [1, 4, 3, 3, 0, 1, 2, 0, 2, 4, 1, 3, 2, 3, 2, 1, 0, 3, 1, 1, 1, 0, 4, 0, 1, 1, 3, 1, 4, 0, 1, 4, 1, 0, 1]) (Array.mk [4, 3, 4, 4, 1, 3]) (Array.mk [3, 3, 2, 1, 0, 3])
    (Array.mk [⟨0x602106011c00008000005190000000001606118ea1,0x180400f0400038200041f0000000201642200209,0x3c6000000220005c0000e08000000400800000042⟩, ⟨0x60390201ec420005c0000e680620b4410084300e20,0x63e702010c220085c00041f0841084420ec4300083,0x4001000003820001000400708201102000140⟩, ⟨0x3c600000002003de0004f9840399c001606300140,0x63e700000000003820001e084428c0201642000f60,0x1800000000008000000060820200400800000083⟩, ⟨0x3c604001020000001085280022828001606300140,0x63e702010c20000000004298821420201642000f60,0x180000e040000000000100440140400800000083⟩, ⟨0x602106011c021085c0005190040e00000000000ea3,0x180400f0420005e00041f00204ac000000000f60,0x3c600000020003800000e08000050000000300000⟩, ⟨0x3c606100022003de0004f98022828001606300140,0x63e704110020003820001e08821420201642000f60,0x1800208040008000000060440140400800000083⟩, ⟨0xc03c606011c02003de0000000000000000000300e20,0x3ce4400f040003820000000000000000000300083,0x20008000000000000000000000000140⟩, ⟨0x603906011c02003de0005190863260600840018303,0x63e70400f0400038200041f0442184201642000003,0x20008000000e08000c10000004300ce0⟩, ⟨0x3de0201ec4000b820004f988632600010c0000000,0x1802010c220085c0001e084421840110c4000000,0x602104001000000000000060000c10620c20000000⟩, ⟨0x603906011c000080000010608426a0600840000ea3,0x63e70400f040003820001e08421e50201642000f60,0x220005c0004190000004000004300000⟩, ⟨0x3de0201ec400080000051e8803a84001606300e20,0x1802010c20003821004c88402310201642300083,0x6021040010020005c0080200000048400800000140⟩, ⟨0x602106011c00002110005190040e00000000000ea3,0x180400f0400038100041f00204ac000000000f60,0x3c6000000201006e0000e08000050000000300000⟩, ⟨0x3c60400c062003de0004f98022828001606300140,0x63e702209040003820001e08821420201642000f60,0x1800112800008000000060440140400800000083⟩, ⟨0x37b8000e0620005c00051900620b4001606000000,0xc036b8400f0420085c00041f0841084201642000000,0x2010c00003820000e08400708400800000000⟩, ⟨0x60390201ec4000b820000000803a84401e02000083,0x63e702010c220085c0000000402310400804300063,0x4001000000000000000000048200040000f00⟩, ⟨0x3c6040010220005c0000000400158200644300e20,0x63e702010c220085c0000000402310400904300083,0x180000e040003820000000801884001082000140⟩, ⟨0x6011c02003de0000e68c6395c6008400001c3,0x400f0400038200041f0442a54201642300083,0x20008000001000000420000004000e20⟩, ⟨0x602100000002003de1004c10400158000000300e20,0x1800000000003821000c98402310000000300083,0x3c600000000008000001360801884000000000140⟩, ⟨0x60390201ec40008020001060060aac0000000001c3,0x63e702010c2000b800001e08040a50000000300083,0x40010000005c0004190000400000000000e20⟩, ⟨0x603902019840008000001060c41540600840000ea3,0x63e702011020003820001e08821420201642000f60,0x40044020005c0004190002808000004300000⟩, ⟨0x63c6c201ec42003de0004f9844078c401e02300e20,0xc60e702010c20003820001e08422738400804300083,0x1804001000008000000060801000200040000140⟩, ⟨0x60390201ec4000b820000000803a84401e02000263,0x63e702010c220085c0000000402310400804300243,0x4001000000000000000000048200040000c80⟩, ⟨0x3de0000e0620005c0001060040e00200744300e20,0x180400f0420085c0001e080204ac400ec4300083,0x602102010c00003820004190000050001002000140⟩, ⟨0x3de0000000000b820000e68002168401e020001c3,0x18000000020085c00041f084194c400804300083,0x602100000000000000001000420400200040000e20⟩, ⟨0x40010220005c1804180c41540200044300e20,0x2010c220085c0800258821420400804300083,0xe040003820080800002808001602000140⟩, ⟨0x602106011c02000a00005190040e00000000000ea3,0x180400f0400004500041f00204ac000000000f60,0x3c600000020008000000e08000050000000300000⟩, ⟨0x603902018040008000001060c41540600840000ea3,0x63e702010020003820001e08821420201642000f60,0x40000020005c0004190002808000004300000⟩, ⟨0x321c000e0620005c00051900620b4001606000ea3,0x6318c400f0420085c00041f0841084201642000f60,0xc602010c00003820000e08400708400800300000⟩, ⟨0x3de0000e062003de0000000c01994001606300380,0x180400f0400038200000008018cc201642000d20,0x602102010c00008000000000002200400800000043⟩, ⟨0x602106011c00008000000000002248600800000ea3,0x180400f0400038200000008018cc201402000f60,0x3c6000000220005c0000000400110000344300000⟩, ⟨0x40010200000000000004231b8000000000000,0x2010c20000000000000422798000000000000,0xe040000000000000840844000000000000⟩, ⟨0x603906011c020005c1004650002248401e02300140,0x63e70400f0420085c0080c808018cc400804000f60,0x20003820001020400110200040000083⟩, ⟨0x603906011c001011e0001060400d94401e02300e20,0x63e70400f043109050001e08442184400804300083,0x20000e00004190821260200040000140⟩, ⟨0x3de0000a06000b820000e68460160401e020001c3,0x180400e0420085c00041f0442948400804300083,0x602102011400000000001000801400200040000e20⟩, ⟨0xc600804001020008000001060823030200044300140,0xc601802010c20003820001e08422738400804000f60,0x3638000e0420005c0004190040084001602000083⟩, ⟨0x602100000002003de0001060022828000000000de0,0x1800000000003820001e08821420000000318da0,0x3c600000000008000004190440140000000000000⟩, ⟨0x3de06011c00008000004f98c415406216020001c3,0x180400f040003820001e08821420221704300083,0x6021000000220005c00000600028080108c0000e20⟩, ⟨0x3c60201ec40008000004f984008502000440001c3,0x63e702010c20003820001e08442804400804300083,0x18040010020005c00000608213a8001602000e20⟩, ⟨0x60210201ec42003de0080c10400158001606000ea3,0x1802010c20003820000c98402310201642000f60,0x3c604001000008001001360801884400800300000⟩, ⟨0x60390201ec42100020001060060aac0000000001c3,0x63e702010c2000b800001e08040a50000000300083,0x40010000005c0004190000400000000000e20⟩, ⟨0x30e8000000000000008434dc200044000ea3,0x215820000000000000422de4400804000f60,0x140000000000000000200001602300000⟩, ⟨0xdec6011c0000b820000e68c01708600840000000,0x63180400f0420085c00041f0841084201642000000,0xc002100000020000000001000022030000004000000⟩, ⟨0x3de0000e060008000004f98823030600840000d63,0x180400f040003820001e08422738201642000e20,0x602102010c020005c0000060040084000004300000⟩, ⟨0x2003de0000e68863260001446300140,0x38200041f0442184201102000f60,0x8000001000000c10400800000083⟩, ⟨0x3c604001022003de0004f98802360001606300140,0x63e702010c20003820001e08441d00201642000f60,0x180000e040008000000060020098400800000083⟩, ⟨0x3c604001020000001005080022828001606300140,0x63e702010c20000001004098821420201642000f60,0x180000e040000000000300440140400800000083⟩, ⟨0x3c604001020000300004f98000450000000300e20,0x63e702010c20008110001e08040a50000000300083,0x180000e0400024000000600200ac000000000140⟩, ⟨0x6021060120020005c0005190803c08200044300e20,0x180400e4420085c00041f0442948400804300083,0x3c600001820003820000e08020020001602000140⟩, ⟨0x63804000e060008000001060460160401e02000ea3,0x4002d0400f040003820001e08442948400804000f60,0x2010c020005c0004190801400200040300000⟩, ⟨0x60390201ec40008000001060823030001606100c82,0x63e702010c20003820001e08422738201642300282,0x40010020005c0004190040084400800018121⟩, ⟨0x60390201ec40000000004f98420b200000000001c0,0x63e702010c20000000001e08422de4000000000180,0x4001000000000000060841018000000000220⟩, ⟨0x3c60201ec400000000010608434dc001606100503,0x63e702010c20000000001e08422de4201642318103,0x18040010000000000041900002004008000002a0⟩, ⟨0x201ec40008000005190002248000000010000,0x2010c200038200041f08018cc000000210e60,0x40010020005c0000e08400110000000108003⟩, ⟨0x0,0x0,0x0⟩, ⟨0x603906011c02003de0000000000000000000300cc8,0x63e70400f040003820000000000000000000018c88,0x20008000000000000000000000000302⟩, ⟨0x4001022003de0000000803a84401e02300e41,0x2010c20003820000000402310400804318349,0xe040008000000000000048200040000082⟩, ⟨0x201ec42003de00010600200fc0016060180a7,0x2010c20003820001e080204ac201642018d00,0x4001000008000004190040a00400800300208⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3de00000000000000000000000000000000018190,0x18000000000000000000000000000000003000a0,0x602100000000000000000000000000000000000040⟩, ⟨0x2003de0000e68022828031742300140,0x38200041f08214200116c0000f60,0x8000001000440140400800000083⟩, ⟨0x3c6040010200000000010608434dc000740000000,0x63e702010c20000000001e08422de40004c0000000,0x180000e040000000004190000200000000000000⟩, ⟨0x3de0201ec4000b820000e680200fc0208420001c3,0x1802010c220085c00041f00204ac220004300083,0x602104001000000000001000040a00010600000e20⟩, ⟨0x60390201ec40008000001060c41540000800000ea3,0x63e702010c20003820001e08821420431002000f60,0x40010020005c0004190002808200004300000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3c606011c00008000005190000000000420300e20,0x63e70400f0400038200041f0000000200886300083,0x18000000220005c0000e08000000401340000140⟩, ⟨0x3c60201ec4000b8200000008230302200440001c3,0x63e702010c220085c0000000422738420d20300083,0x1804001000000000000000040084011280000e20⟩, ⟨0x60210201ec400000000051900026c463098c000ea3,0x1802010c200000000041f0841218211284000f60,0x3c604001000000000000e08420920000442300000⟩, ⟨0x201ec420005c0004f98c019940101d6300140,0x2010c220085c0001e088018cc220262000f60,0x4001000003820000060002200400400000083⟩, ⟨0x0,0x0,0x0⟩, ⟨0x201ec4000b8200000000211e0000000300e20,0x2010c220085c0000000421108000000300083,0x4001000000000000000842000000000000140⟩, ⟨0x3c604001022003de0004f9806001c200044000000,0x63e702010c20003820001e080408c0400804000000,0x180000e040008000000060400600001602000000⟩, ⟨0x603900000000000000001060043b08001606000000,0x63e700000000000000001e08021b98201642000000,0x4190400420400800000000⟩, ⟨0x3c606011c02003de0004f98022600200044000000,0x63e70400f040003820001e08401738400804000000,0x1800000020008000000060000084001602000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3c60201ec40000000001060400850000000000000,0x63e702010c20000000001e08402168000000000000,0x1804001000000000004190801280000000000000⟩, ⟨0x3c60000e0620005c0000000800a04200044300e20,0x63e70400f0420085c0000000400824400804300083,0x1802010c00003820000000000450001602000140⟩, ⟨0x60210000e060008000000000463024600840000ea3,0x180400f04000382000000044255c201642000f60,0x3c602010c020005c0000000800200000004300000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3c6000000020005c1080c28022828600840300e20,0x63e7000000020085c0884a28821420201642300083,0x1800000000003820000140440140000004000140⟩, ⟨0x3c606011c000080000803788632600000000001c3,0x63e70400f040003821000d10442184000000300083,0x18000000220005c0800000000c10000000000e20⟩, ⟨0xe0600000008070b00000002000440001c3,0x400f0400000000044d8000000400804300083,0x2010c00000000000b00000000001602000e20⟩, ⟨0x60210000e0620005c10c4eb80620b4001606000000,0x180400f0420085c1885b20841084201642000000,0x3c602010c00003820000040400708400800000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x4001020000000004f00000450401e02300140,0x2010c20000000000d10040a50400804000f60,0xe0400000010000e00200ac200040000083⟩, ⟨0xe062003de0001c88c61938401e02000000,0x400f040003820004d90841218400804000000,0x2010c000080010000600024c4200040000000⟩, ⟨0x3de0000000000b820004a70c01994200044300e20,0x18000000020085c00802408018cc400804300083,0x602100000000000001001080002200001602000140⟩, ⟨0x60390201ec42003de1085050022828401e02000ea3,0x63e702010c200038200802d0821420400804000f60,0x4001000008000000800440140200040300000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3c60000e061103640004f98c01994600840000000,0x63e70400f0410007f0001e088018cc201642000000,0x1802010c02008800000060002200000004000000⟩, ⟨0x602104001020101c00005190400158401e02000000,0x1802010c200006d00041f0402310400804000000,0x3c60000e041008020000e08801884200040000000⟩, ⟨0x602106011c0210c230005190040e00000000000ea3,0x180400f04310b2000041f00204ac000000000f60,0x3c600000020000180000e08000050000000300000⟩, ⟨0x602106011c03180230005190040e00000000000ea3,0x180400f0410032000041f00204ac000000000f60,0x3c600000020000180000e08000050000000300000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3de0000e060001800000e68c01708600840300e20,0x180400f0400087c00041f0841084201642300083,0x602102010c02002020001000022030000004000140⟩, ⟨0x60390201ec40009ad0001060060aac0000000001c3,0x63e702010c20009a00001e08040a50000000300083,0x4001000000020004190000400000000000e20⟩, ⟨0x3de0000e0600033b0000e68803a84200044000000,0x180400f0420093000041f0402310400804000000,0x602102010c00000840001000000048001602000000⟩, ⟨0x60390201ec4200a7c0001060060aac0000000001c3,0x63e702010c20002450001e08040a50000000300083,0x4001000000820004190000400000000000e20⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3c60030d842003de0004f988632602000440001c3,0x63e704202c60003820001e08442184400804300083,0x1802010000008000000060000c10001602000e20⟩, ⟨0x800000000000000000000000000000000,0x4c00000000000000000000000000000000,0x3000000000000000000000000000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x60210411a0420005c0005190c213e4600840300140,0x18020108220085c00041f0821e70201642000f60,0x3c600004000003820000e08042000000004000083⟩, ⟨0x3de0230200000b820000e680200fc000000300140,0x18002024020085c00041f00204ac000000000f60,0x602100005800000000001000040a00000000000083⟩, ⟨0x603904300500008000001060c41540600840000ea3,0x63e702216400003820001e08821420201642000f60,0x90620005c0004190002808000004300000⟩, ⟨0x3de0401e10000b820000e68460160401e020001c3,0x18022111620085c00041f0442948400804300083,0x602100100400000000001000801400200040000e20⟩, ⟨0x60390000a9e000b820001060002248001606000000,0x63e70420a0420085c0001e088018cc201642000000,0x2114000000000004190400110400800000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3c60400a260000000004f9844078c401e02000ea3,0x63e70220c840000000001e08422738400804000f60,0x1800110000000000000060801000200040300000⟩, ⟨0x400f706011c02003de0001060002248401e02300140,0x403e70400f040003820001e088018cc400804000f60,0x6000c0000020008000004190400110200040000083⟩, ⟨0x35244001022003de0001060060aac600840000ea3,0x8033942010c20003820001e08040a50201642000f60,0x400000000e040008000004190000400000004300000⟩, ⟨0x80010800000020005c0000e68c01708000000300140,0x80010800000020085c00041f0841084000000000f60,0x2e700000000003820001000022030000000000083⟩, ⟨0x4321800000000080000051900620b40016060001c3,0x440d6800000000038200041f0841084201642300083,0x82008000000020005c0000e08400708400800000e20⟩, ⟨0x0,0x0,0x0⟩, ⟨0xc032900000002003de0001060022828000000000ea3,0xc001000000000003820001e08821420000000000f60,0x46c0000000008000004190440140000000300000⟩, ⟨0x377c6011c02003de0005190863260600840000ea3,0x5a8400f0400038200041f0442184201642000f60,0xc000000000020008000000e08000c10000004300000⟩, ⟨0xea8201ec42003de0000e68022828600840300e20,0xc00eec2010c200038200041f0821420201642300083,0x631104001000008000001000440140000004000140⟩, ⟨0xc008606011c00008000000e68c415402000440001c3,0x60e70400f0400038200041f0821420400804300083,0x18c00000220005c0001000002808001602000e20⟩, ⟨0x0,0x0,0x0⟩, ⟨0x3c60201ec40008000001060803c08001606300e20,0x63e702010c20003820001e08442948201642300083,0x18040010020005c0004190020020400800000140⟩, ⟨0x3c6040010200000000010608434dc000000000000,0x63e702010c20000000001e08422de4000000000000,0x180000e040000000004190000200000000000000⟩, ⟨0x3c604001022003de0004f9844078c000000000000,0x63e702010c20003820001e08422738000000000000,0x180000e040008000000060801000000000000000⟩, ⟨0x6011c00000000000000000000401e020001c3,0x400f040000000000000000000400804300083,0x20000000000000000000200040000e20⟩, ⟨0x3c6040010220005c0004f98c01994600840000000,0x63e702010c220085c0001e088018cc201642000000,0x180000e040003820000060002200000004000000⟩, ⟨0x3de0000e06000b820000e68460160401e020001c3,0x180400f0420085c00041f0442948400804300083,0x602102010c00000000001000801400200040000e20⟩, ⟨0x6021040010220005c0005190400158401e02000000,0x1802010c220085c00041f0402310400804000000,0x3c60000e040003820000e08801884200040000000⟩, ⟨0x602106011c020005c0005190040e00000000000ea3,0x180400f0420085c00041f00204ac000000000f60,0x3c600000020003820000e08000050000000300000⟩])
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
private theorem seed73 : Seed 7 3 := by
  apply certifyPacked (m := 7) (n := 7) (d := 4) (b := 6) (by decide)
    (Array.mk [2, 0, 0, 4, 3, 1, 4, 1, 3, 4, 4, 1, 0, 0, 3, 4, 1, 1, 0, 1, 2, 1, 1, 3, 3, 1, 3, 1, 2, 1, 0, 2, 0, 2, 4, 1, 1, 1, 0, 3, 0, 4]) (Array.mk [1, 1, 2, 2, 1, 4, 1, 2, 4, 2, 4, 0, 1, 1, 2, 2, 1, 1, 1, 3, 2, 3, 4, 0, 1, 1, 2, 1, 3, 1, 1, 4, 1, 0, 3, 3, 1, 3, 0, 4, 3, 4]) (Array.mk [1, 0, 1, 4, 1, 3, 1, 4, 4, 0, 1, 3, 1, 2, 2, 0, 2, 3, 1, 4, 1, 4, 3, 3, 1, 0, 0, 4, 1, 4, 1, 2, 2, 3, 2, 2, 1, 0, 2, 1, 3, 4]) (Array.mk [2, 4, 3, 2, 2, 4, 0, 4, 3, 1, 2, 4, 0, 2, 2, 1, 0, 1, 2, 3, 1, 0, 1, 3]) (Array.mk [4, 3, 4, 2, 2, 1, 1, 2, 1, 1, 0, 4, 2, 4, 1, 0, 2, 1, 4, 1, 3, 4, 4, 3])
    (Array.mk [⟨0x4c30400c241200008218b0030c0865000002a44000000821000000075,0x2080b520810424d00000800800c00c0e470000028600000000a3080000505,0x2c00200110508200024400000011800000110b0000c3040040080080⟩, ⟨0x20804650400c30010000802640030c0422003041e460c3000107002000807,0x2080076080041185000080861003003270001082d350c30000f7000002926,0x98000000045008200218a0c0000808000000008000003c000000800c0⟩, ⟨0x29080430c32cb0020027600c00c3621003042c8d0c30c3f520000020fa,0x202c08104128a00008220800000313904108230c0030c0b530000020c1,0x82080282000000d3400000089500300084408000107200000002c000000e00⟩, ⟨0x82080dbf081000e3b002000409000003f8e0020c3998003003aa30000828dc,0x2d0908204192508008269a0030c33f00020413cd0c00002a600208234d,0x2400400820000000000400c00000010010004200000c0148000000420⟩, ⟨0x8208006c080000d340000026540c00c041c003040d090c30031a7002000721,0x20824ad08104128a002002218000000c0f0010806180030c085600208234d,0xb12042082041000080981000000320000000064000000400000000890⟩, ⟨0xdbf040000042082002c890c00003460000830fd003003c04002082a96,0x2080d0b081040450000082e7b0c0000149001081cb10c0003d00002080fbc,0x240002080081000000000003003000002040300000000033000000000⟩, ⟨0x4120400c3001082082274003000b200020c00bc0030001000000024ec,0x540080041185002000db4003000c0c0020409240c000011a000002cb0,0x800800850000004500000000090c00030100010006020000c3645002080303⟩, ⟨0x820824cb00204220a080080c09000003517000000b820c000090d002080fc0,0x820800da04208230d080080efb000003f020000018600c00c0a44002080249,0x20008100186000200200000300006800000200d003000020000000034⟩, ⟨0x20802880020408a20000802720030c09110020c21d20c20c39e2000000c85,0xb8004208169a000082e7b0c00000350020420420c00c3910000000106,0x26081002145082000080000003440001001405000000404002002070⟩, ⟨0x800024130400c01070020802a5000000a1500000103c0000c0349000002a95,0x800006010810418620020003cf00300007d0000028a0003000129000000618,0xc80020022080000008000000035020000007430c0000804002080160⟩, ⟨0x4c90420c2cb30820802b20c300078a0020c00780c00032820000826a4,0x800000d808204271e00200069a0c3003a150020418220c0000232002002820,0x2082200001001000000002800000000060001002600003000c0800000011a⟩, ⟨0x2ca083003a680000009d000300356a0000022200c3000824002082e06,0x2080603081041862002000d3400300007d00000220900300012900000071c,0x10040080105080080001000000a000000018800000c02400000000a0⟩, ⟨0x4130c30435940820807810000c000a00000394b0000c025600000240d,0xd810410811040020002490c000014800000130f0000c3760000080249,0x2080064000000003000002014003000204000000020000000808002000110⟩, ⟨0x82002000000000000082721000000000000000b4200000000000008242b,0x20800000000000000800809670000000000000009a6000000000002082208,0x80000000000000000002000098000000000000000009000000000000000850⟩, ⟨0x80000002000000000000082721000000000000000b42000000000000002429,0x20020000000000800809670000000000000009a6000000000000000208,0x20800000000000000020000980000000000000000090000000000820008d2⟩, ⟨0x80000002003002514000002c090030005160030415a80000009cd0020804ec,0x2002001002144082000080000000f00001082c30003003a47002080b6f,0x20800000000010030000802720000c30690000002450c0000020000002010⟩, ⟨0x820829240020408a2002000a140000c05150410020ac0000008130000803f0,0x80000b8004208169a000080514003003f010420020a0003003c0900000065b,0x8081002145000000028000000068080001b410c00c0260000000804⟩, ⟨0x206e0400c038d0800027230000004910000033220c00c0a61002002e85,0x24af0810407dd0800004d3000000d030000012c90c00c0272000002a28,0x80000b1000200082000000080c000000064000000804003003408000080152⟩, ⟨0x20804110400c0107000080270000000a150000013e20000c0349002000d09,0x208060308104186208008208000300007d00000238f003000129000000db4,0xc8002002208000000c0b0000035020000008000c0000804000002242⟩, ⟨0x80002dbd08300251400208003d0c00c04650000821390c00c31ef000000422,0x80000d0b081042000082002cb20c0000034001082d350c00c0ac7000000412,0x2080240040081249000000340000003902002041242003000000002002800⟩, ⟨0x20802920c1081965002080272003000a6800000306d0030c026000200203d,0x8208005a04208230d002000efb000003f020000018600c00c0a44002002249,0x2401000040002000000000000000015000000382000000109000080d82⟩, ⟨0x80000002000000000000080ec60000000000000002e40000000000000006a1,0x2002000000000000082618000000000000000249000000000000000cf1,0x208000000000000008200012100000000000000090200000000000000200a⟩, ⟨0x80000b3c003040000082080a130c000046400100046c0000c0494002082ccc,0x2082b50041080104082002e3a0c30000360020409650000c01f2002082000,0x481080000492000000040000000901000080210000003801000000333⟩, ⟨0x20800020000000000820807c200000000000000005200000000000000284c,0x820800000000000000820004530000000000000000c3000000000000002820,0x200000000000000000200c000000000000000400000000000000000303⟩, ⟨0x2ca0410c02c8002000c0f0c2000e06000002a440c30008240020801f2,0x20806030820413ce00008034d0c000301e000002860003000129000000104,0x100000028200800000300000c01a100000110b0000c0240000000c01⟩, ⟨0x20804110400c01070000824a7000000a150000018890000c03490000001b8,0x2080603081041862000082db400300007d00000220900300012900000071c,0xc80020022080020000400000035020000000200c0000804002082802⟩, ⟨0x2f4b001003822000080c860c000041f0000000ad000003c330000026a5,0x22f600200130e080082002000003c0f0000009a6003000037002002698,0x800000000000004110020001300030c03200000002400c0000100000000942⟩, ⟨0x208024a083003a68082082c0900300356a00000280d0c3000824000080274,0x260308104186200200200000300007d00000238f003000129000000d34,0x100400801050000002f2000000a000000010600000c024000200000b⟩, ⟨0x80000b3c0c008218400008095800300020c0000018890c0003c22000002591,0x2082b50040082450000082ef90030c02060000022090c00c046f0820008c3,0x4810000410010020000060c0000140000000020003000390000080024⟩, ⟨0x820829240c10804500000021390c3000344003040d090030c3de800008085a,0x80000b80042080820002000e790c00001480010806180000c0760000080c73,0x800004038d0800800060000c0002000000064000000016002002280⟩, ⟨0x800002400420c2cb30020827a10030006530000c30c30c0000133002080d08,0x2082d0908204271e0020021860c00c3c090010410410c0003d0000000030c,0xb4001001000080000858000000020002000000003000004000002032⟩, ⟨0x29260410c02c8002000272003003d350020c3ad10c30c0967000080216,0x2b820820413ce000080000003000f000020418230030c3075000080410,0x80000008000002820000000c8900000008a001000408000000480000002108⟩, ⟨0x820804c30c308230e042080a77000003514000000b820000c05c8002002d08,0x2b5004108279f0000000600000c0f020000018600000c07c300008238e,0x2c00004186000000050800000006800000200d000003014000000030⟩, ⟨0x820802ca0400838210020026a7000000a6b0030425680c000090d000000035,0x260108008134e000082ef90030c0f01001082df60c00c0a44002080514,0x10000040490000000100000000014000001201003000020000000842⟩, ⟨0x2002347080000f3d080000a9200000395c00000090b0000005880000826a4,0x8014a081040d340020008a000000013a000000249000000720002002820,0x800000000420800420000804080c30006010000000a40000c085500000011a⟩, ⟨0x20804c900204220a0800023110000035170000008cd0c000090d002082191,0xd804208230d00200230c000003f020000012c90c00c0a440020824d3,0x2020810018600000804c2003000068000002122003000020000000004⟩, ⟨0xf490430c2f7c0000822240c00c36200030404a80c3003f91000000372,0x820802f6081042d360000820000000c0139001081cf0000000b120000026d9,0x200000000108000200090a0000008460000022030000c006c000080804⟩, ⟨0x24cb00204220a002082952000003517000000a540c000090d00208003f,0x20820d804208230d082000d34000003f020000011840c00c0a440020802c9,0x80000200081001860000000001003000068000002428003000020000002d00⟩, ⟨0x800024c1000041cf10020800bf0c00c31460000802740c0000281000000684,0x80000b5204108279f0020001860000c05c20010806180c000029100008030e,0x208002c082000000080000e400000000100020409010030c0448000002010⟩, ⟨0x20804110400c01070000024a7000000a150000018890000c03490000001b8,0x2080603081041862000000db400300007d00000220900300012900000071c,0xc80020022080800000400000035020000000200c0000804002082802⟩, ⟨0x8000241308100161b002082a44000003514001000dc8000000515000080035,0x800006010020026b8082002b2e0000c0f020020402080000c007e002080596,0xc8000000904000000001000000068000080037000003a80000002840⟩, ⟨0x4110400c0107000080f00000000a150000010440000c0349000000b81,0x80080601081041862000082aa800300007d0000020c00030001290000023cd,0x4a0020022080820000140000035020000001020c0000804000080020⟩, ⟨0x820802ca083003a680000008c000300356a0000021eb0c300082400208007c,0x26010810418620820008e100300007d0000029260030001290000005d5,0x10040080105000080000000000a000000012000000c0240000000a00⟩, ⟨0x29080c008120800208090b0c0003a58000080b11000000cf0000002c4e,0x202c04108238c002000861003003270001081c32000000034000080f7d,0x820802820020408210800002040000c040200204200c0c30c0103002000080⟩, ⟨0x820802100c1081965080000425003000a68000003c4d0030c0260000002fc0,0x20820d804208230d082000d34000003f0200000134c0c00c0a440020802c9,0x4030000400020000820420000000150000000b2000000109000000036⟩, ⟨0x800004650000436590000024050c00008730000810d4000000db6000082118,0x20820740410812080000005550c00c3b920010824110000030bd00000230e,0x98008200082008000000200300040c002040100000000200000000400⟩, ⟨0x8008085a000000000000000000000000000000000000,0x82e79000000000000000000000000000000000000,0x2000080000000000000000000000000000000000000⟩, ⟨0x80000942001080eb9080080a850c00009250000000ad000003c33000000e40,0x2627002080d34000082041000000d410000009a6003000037000002e38,0x208001800004004000200012a0030000120000002400c0000100000080083⟩, ⟨0x82000e00080000f3d0000002b30c00031430020c00bc0c30c00c70000021a9,0x299a081040d340000008200000c0205002040924003003128002082106,0x40000005042080042000002448003000008001000602000000a00000000a40⟩, ⟨0xf490010026980020807a300300020c00000394b0000004310c20820fb,0x820802f600200220b0020024d30030c020600000130f0030008940800028c1,0x200000000186000000080c0c00001400000000200c00c0140000000200⟩, ⟨0x2080f9108200049100200089c003003422000000b820000c0d550c0002695,0x4ad082041860080080c320000c02730000018600000c08dd082080596,0x4204108230e0000003000c000080800000200d000000220000000828⟩, ⟨0x29260020033cf080000000003003450000001a040c300360b080001408,0x2b8200200171c082000000003000d4000000292600300042b042082c80,0x800000080010008200000820800c00c00260000000c90000c08d0000000232⟩, ⟨0x2082f650c20810c1000000c8700300300000000280d0c3000ea808004008b,0x295a0420820420020028e30000c300000000238f0030c04ea0c0080a4b,0x80000000001040000000080110000000003000001060000003011000000400⟩, ⟨0x20822c80810004920020824e60c00031430020c1a150c000310c041080d92,0x20826010820404920820000c30000c02050020429a50c0003205002002082,0x8000001004008010400000091000300000800100040a003000082080000004⟩, ⟨0x0,0x0,0x0⟩, ⟨0x820802a60c10800c20020800bf0000c35690000021eb0c3000710002002711,0x202c0420811070020001860030c307f0000029260030c03f0000002586,0x900000042410080000e40000000a0000000120000000080c080080008⟩, ⟨0x2100c108196508200244e003000a680000033220030c0260000002446,0x820800da04208230d00008238c000003f020000012c90c00c0a44080080453,0x2401000040002000000011000000015000000804000000109002000100⟩, ⟨0xf910410c3b6e0020008dc0c30c0141003040481000000882002002676,0x800004ad082041860000080a280000032040010804510000c38400820024d3,0x208204000000049108000050100000000a000000002000000021000080008⟩, ⟨0x80002940000003a68080002215000000b20003040f000000c0d55002080a1c,0x82080625001001cf00800005140000c3c0c001081cb10000c08dd080082aa8,0x1a0020000030000000480c300001300000204c000000220000000102⟩, ⟨0x0,0x0,0x0⟩, ⟨0x0,0x0,0x0⟩, ⟨0x80000f67083000c700000804850c3003810001001ec40c10c3707002000e06,0x295a0810407dd0000805d50c00033300020429640c30c0687002000c32,0x208000004008000000200200200000040c000080018000000018000000188⟩, ⟨0x20802420020033cf080002a13003000009000083a530010030600000006a4,0x80000d0b00200171c0820006db0c300314a001081cf00c00038d80020828a2,0x20b40010008200000800200000c02040020400080020c0600000000118⟩, ⟨0x800024c1083000c700020022b30000c000a0010034ac001001f4c000002002,0x80000b520810407dd0000808a00c0000148002041863001003c4d000082000,0x208002c0400800000800004480030002040000803100020c00b0000000080⟩, ⟨0x800004650420c0a290820002130030c395e0020c33730c2040652000080427,0x20820740820418210800820c10030c313a00204124a0c2000292000082db6,0x9800010021840000004080c0000600001000c04000003008000000040⟩, ⟨0x0,0x0,0x0⟩, ⟨0x29080800032490800804280c30c3a5a0020c02b5043000cf3002082205,0x202c08004130c08008282000300027200204138c0000c00f4002002208,0x820802820400808a2002000292000000401001002c02000000100000000142⟩, ⟨0x80002dbd08100130c00008290a0c00c3828000002220003000ca500208011b,0x80000d0b08204271e000082bae0c00c3c090000022090c0000581002000514,0x20802400400808a10820000000030002520000018800000030520000002c0⟩, ⟨0x80000f910430c1df50800802c40c00006200020c21380c00c0710000000856,0x24af0810422090800800800030c313a0020429640030033b0000000863,0x4000000000000200010b00000084400100168000000004f002080500⟩, ⟨0x800004c9082003926000000b110000c0515000082a550000c362f002082489,0x20da0820413ce080000b6d003003f01001082c300c3000c2c00200061a,0x200041080000000000482000000068002041188000000110000000040⟩, ⟨0x800020000420c169a0800001b90000035170010004030c0000672002000170,0x82080000082042288000002e79000003f02002040082003000853000002184,0x20010008210000000060030000680000800500000c3008000080c01⟩, ⟨0xb40400c038d0820822a40030c395e0020c0b110c0000608000002760,0x800002f40810407dd0020000800030c313a0020409650c3000c0c000002557,0x2082d0900200082000000090a0c00006000010004080000001e3000080888⟩, ⟨0x0,0x0,0x0⟩, ⟨0x800004c900204220a082080a140000035170000003120c000090d002000e84,0x20da04208230d082000514000003f0208000175c0c00c0a4400008071c,0x2000810018600000020a8003000068000002081003000020000000022⟩, ⟨0x2ca083003a6800200027200300356a000002c0f0c3000824000000191,0x208060308104186200008000000300007d080002a2b0030001290000004d1,0x10040080105000000c89000000a000000011d00000c0240002002004⟩, ⟨0x800022c8083003a680020009d200300356a0000020150c3000824000002540,0x80000603081041862000082d3400300007d000000515003000129002002186,0x2080010040080105080000001000000a000800010c00000c0240000080011⟩, ⟨0x22120c1081965002002225003000a68000083a550030c0260000080a15,0x20da04208230d08008034f000003f020000810400c00c0a4400008261a,0x800004010000400020000008800000000150800005aa0000001090020001e0⟩, ⟨0x20820000000000000020022250000000000020005a9000000000000000000,0x200200000000008008034f000000000082000924000000000000000000,0x80000000000000000000000880000000000000000252000000000000000000⟩, ⟨0x0,0x0,0x0⟩, ⟨0x800000b40c3080eb9002002c060000c372c0020419da000000000000000f01,0x22f60410809a60000800020c3000333002082127000000000000080410,0xd090000400400000001300000008000010006000000000000020020ec⟩, ⟨0x20b608300065a0800004e60000c35690830007c2000003c33002002a94,0x20822f408104124a0820000430030c307f081000a48003000037000080080,0x80000d090400828a0000082910000000a000400000340c0000100000000528⟩, ⟨0x9260820004910000024ae0030030000010414080000c0256000000030,0xb8008204186008200230c0000c30000420822ac0000c3760002002820,0x208000804108230e000080810000000003080000953000000808000000402⟩, ⟨0x80000f6700300028b000000c870c00031430000c1331003000100002080d42,0x295a00100034f0020028e30000c02050410421850c000011a002080514,0x2080000000000820000080110003000008082000c020000c3645000000021⟩, ⟨0x2080b3e0420c2cb3080000c86003000653003042c740c0000c81000000c85,0x80000b5208204271e0000000820c00c3c09041082d340c0000c8f000000106,0x2481001001000000002130000000020080001001003003330002002070⟩, ⟨0x0,0x0,0x0⟩, ⟨0x820804c30020033cf002002a920c0003c32001000fc00c300360b0000002f6,0x2b5000200171c0800828200c0003d010020418a000300042b000002d36,0x2c0010008200000004080020c000400008201e0000c08d0002080009⟩, ⟨0x63d0400c038d0800000000010c3a29001001ec40000c3061000080b03,0x6250810407dd0820000000010c3e000020429640000c38400000003cd,0x9400020008200000820800c0000050000080018000000082000000020⟩, ⟨0x22120400c0a2b0000029910c30016350000000290c000090d002002d08,0x20da080040c320020028a20c10c342c0000018a00c00c0a4400008238e,0x800004010000000c0080080444000000982000002200003000020000000030⟩, ⟨0xf910010031070800824250c20802110000000ad000003c330000802a6,0x800004ad002001413000082d3400008319a0000009a6003000037000000002,0x20820400000000400020000c20010404440000002400c0000100002000908⟩, ⟨0x0,0x0,0x0⟩, ⟨0x20822c80c20820410000804680430c093f000080274000003a9400000281d,0x2082601042082d75000082e3a0030c391b001080618000003f81000002555,0x8000001000104128a0020000810000006c00020409010000c006a0000002a0⟩, ⟨0x20820180c30834910000007000c30030e80030405410c30c0064000082d4a,0x295a0410814110000001060c30004aa0010815570030c09ca000002a2a,0x80000625000040146000002018000000211000002000000003200000000095⟩, ⟨0x24110410c02c808008072200300002a00100042a0c000063c000002427,0x26010820413ce080080c320c30c09090020418230c000091b000000d34,0x820800ca00000282000200008c0000002840000822d00030c30c00000800c0⟩, ⟨0x20804110020004500000027a10000c3261000082a550c30c30d8002000805,0x208060300200141300200010600000002a001082c300030c36e4000080926,0xc80010021040000808580c3000184002041188000000903000002040⟩, ⟨0xf650030004930820807c20c00c37950020c0b530000002b40000025aa,0x958001001cf00820004530000c07a8002041863000000f02002000fbe,0x220800000200c00300004200100248c000003009000000000⟩, ⟨0x6e0c10800c20000024e60c00005a5001003e020c000310c0000004ab,0x4ad0420811070000008220030c0db10020418220c000320500208028a,0x2080b10000042410080000111000003002000080058003000082000002850⟩, ⟨0x0,0x0,0x0⟩, ⟨0xf65000040146080000b000000004210010026a30000c05c8002082760,0x9580410809a6082000e0b00300027200204220b0000c07c3002080e79,0x820006190400800640c00c3808000081850000003014000000006⟩, ⟨0x2080b3c0c208024a0000805f900000320e0010004030000007840000008c6,0x2080b520420812c80000821650000032040020400820030006a6002080043,0x481001042d34042000a000c30c01410000800500c00c3858000000120⟩, ⟨0x208294008000324904200308f0c000071a0000821390c3003fb10000828d4,0x262708004130c0400824530c00c0e47001082d350030033300000808e1,0x800000180400808a200000032000300002000204124200000000e002000500⟩, ⟨0x9e400004034c0020408070030000090020c02b50c3000e0a0000801a9,0x80000d8104008175c0000009040c300314a00204138c003003c88002082184,0x20820100800028220c00824500000c0204001002c02000000030000000a40⟩, ⟨0x990081003184083082e740c00c08100000021820030034b9000000211,0x800000740820418210c00801340c00033330000020c00c0003a11000002041,0x240304008020800000000b00300040c0000010040000c004200208040a⟩, ⟨0x0,0x0,0x0⟩, ⟨0x8000290a08200071f0800808840000c000300100042a0c3003086002002ac6,0x8000002c0820406590000808a10000c300000204182300300018a002000104,0x2800410808a00000025400030000000000822d0000000201000080029⟩, ⟨0x20804110400c0107002080f00000000a150000010440000c0349000000b01,0x2080603081041862080002a2a00300007d0000020c000300012900008034d,0xc80020022080000000940000035020000001020c00008040000020a2⟩, ⟨0x208063f0c008059600008210b000003451000081330003000ca5000082372,0x820806250410801040020800300030c3d4000108279c0c00c056100008265b,0x2940002040000080000ec00c0000024002040843000000010000000804⟩, ⟨0x288080001863002082264000003451003041c090c3000710000000991,0x80000b800800426990000000100030c3d400010826d80030c03f00000000c3,0x2082024040080104000000d030c000002400000002200000080c000000424⟩, ⟨0x0,0x0,0x0⟩, ⟨0x0,0x0,0x0⟩, ⟨0x800020180c10834930820804ae0000c086600008185a00300018100000012b,0x8208095800208128a00200038c0c0003e460010826580c00001b8002000184,0x627000040924000000810000000119002040020000000e04000000a40⟩, ⟨0x208201804004082008200242e0000008640020c3ad10000c35d4000080913,0x295a0c108186208008030c0c0000e4400204182300000301c000082041,0x800006250020026980000008900030c311a0010004080000002030000004a4⟩, ⟨0x8208021000008065b002002a930000c3a160000002e400000000000000284c,0x20820d80000833ce000082e3a00000307c000000249000000000000002820,0x403080040820000000040000000500000000902000000000000000303⟩, ⟨0x800004c9001000082002002b100000000000010006a5000000515000002002,0x20da0020c104100008230c0000000000020402cb0000c007e000082000,0x200000002924000000422000000000000080910000003a80000000080⟩, ⟨0x2082940002043b6e000000f420c000341c000002220000003536000000211,0x26270000819a6000000c32003000c0c00000220900000081e000002041,0x8000001804100000100000208d0000003200000018800000c024000208040a⟩, ⟨0x0,0x0,0x0⟩, ⟨0x2080b3c0030c361b0020820bd0c000082a0000000ad003003c040020801f2,0x2080b520010419440020002c90c3003c080000009a60c0003d00000000104,0x481000000020000000d000000c0251000000240000000033000000c01⟩, ⟨0x80000b3c0c2080081080082c070c30034670000030840000c3745000082118,0x2082b500420801440800808e30c30c30350000011060030c364500000230e,0x4810010402280020001100000009000000000400c000001a000000400⟩, ⟨0x20802880c300188708208213900000072c00000306d0000c02560000001b8,0xb80041042926082002ef90c00033300000018600000c376000000071c,0x26000080410000000006003000800000000382000000808002082802⟩, ⟨0x8300090708008003c003000a160000021820c300082400208290a,0x81001d16080080a280030c307f0000020c0003000129002000b2e,0x400022e00020025800000005000000010040000c0240000000000⟩, ⟨0x20824c10800414a000000052800300372f000002a4400000081300000099b,0x2082b500800827af0000025940c0003333000002860003003c09000080104,0x8000002c040000810080000a000000c080000000110b0c00c0260002000660⟩, ⟨0x0,0x0,0x0⟩, ⟨0x420001a50c0081aaa0820822a40c30c0924000080b110000c05c8002002a94,0x7200400828e30020000800030c3d40001081c320000c07c3000080080,0x81a00004010400000090a00000001100204200c000003014000000528⟩, ⟨0x420022ce0820020800000007000030034500020c11fa000000f84002080370,0xc2000e860820421c6000000106003000d400020428e2003000e050020829e5,0x801300410814110000020180c00c00260010006040c0000038000000408⟩, ⟨0x200141a000001043000000a8500300095c0000800520030c0cdb00000240d,0x800024ca0010021440020028a00000031390010804510c00c3ad0000080249,0x20100200041008008014a0c00c0600002040080000000020002000110⟩, ⟨0x8004237f0420c0a290820822740030000090000000000000c0256000000429,0x82000370082041821002000db40c300314a0000000000000c3760002002288,0x40080c000010021840000000090000c0204000000000000000808000080852⟩, ⟨0x4108034d0400c09a60020007a10c00031430010004030000000100000808c6,0x42002b4208004130c0000809e70000c02050020400820030c04480020800c1,0x800000a00000020410000000180030000080000800500c0000281000002120⟩, ⟨0x0,0x0,0x0⟩, ⟨0x8200084000000000000208284000000000000000090b00000000000000014a,0x800008e1000000000002002000000000000000000249000000000002002208,0x20000000000000000a10000000000000000a4000000000000080005⟩, ⟨0x800004930400c0107002080f00000000a150000010440000c0349000082b81,0x2000681081041862002000a2800300007d0000020c000300012900008234f,0x800480020022080000000140000035020000001020c0000804000000020⟩, ⟨0x2082b48083003a6808208091300300356a0000021eb0c30008240020823d0,0x8008070508104186200200251400300007d000002926003000129000000249,0xb00400801050000000e0000000a000000012000000c0240000000406⟩, ⟨0x828120c108196508000016a003000a6800000306d0030c0260002000a14,0x8000287004208230d00000238e000003f020000018600c00c0a44002000fbe,0x689000040002000000801000000015000000382000000109000002000⟩, ⟨0x20022200c1081965082080a14003000a680000030840030c02600000001e0,0x800824c804208230d082000514000003f020000011060c00c0a440000829a4,0x8010000400020000020a8000000015000000040000000109002000001⟩, ⟨0x0,0x0,0x0⟩, ⟨0x2c80820020800020000bf003000a16001002c4c0c30c075100200095a,0x800006010820421c60000829e70030c307f00204234c003000313002002698,0x20120410814110000006000000005000000810b100000308c000000025⟩, ⟨0x2c8082002080080000c86003000a16001002c4c0c30c075100200095a,0x800006010820421c60000000820030c307f00204234c003000313002002698,0x20120410814110000021300000005000000810b100000308c000000025⟩, ⟨0x9400410c2451000082f830c00c0a59000000000000003c330000000b9,0x625082042c710000824120000c0273000000000003000037000082eb8,0x1800000120800200006c0030034000000000000c0000100000000042⟩, ⟨0x20804c900204220a0000001ea0000035170000002240c000090d0020025ea,0xd804208230d000002820000003f0200000130f0c00c0a4400008261a,0x202081001860080000205003000068000002840003000020000000805⟩, ⟨0x8208228a0c30808200800021b300300020c0030404a80c30c0064000000293,0x82080b820410812080020005550030c0206001081cf00030c09ca000080043,0x240000424510000808000c0000140000002203000003200002002408⟩, ⟨0x2413080002b6e00000216a00000095f003043e00000000821002080c00,0x2d830800428220000000c10000c0139001081c710000000a30020028a0,0x80000064040081410000000a040c000360000000008a0000c3040000000012⟩, ⟨0x82082f49001041fbe00000090b0c300062300000306d0c30c3f52002080c4e,0x800002f4042082d7508000086100000013a0000018600030c0b53002000082,0x8000000000000228400000384400000038200000002c000000331⟩, ⟨0x2ca083003a680800022a500300356a000002a440c3000824000002c0f,0x208060308104186200200234f00300007d0000028600030001290020009e5,0x10040080105000080800000000a0000000110b0000c0240000080210⟩, ⟨0x24650c208024a0020007420000004210020c3ad10c00c04e0002000890,0x20740420812c80000804d30030002720020418230c0000c0c000002490,0x82080982001042d3400000000c0c00c3808001000408003000310000080022⟩, ⟨0x800022a40400c30010000004a50030034500020c13b10000005880020804ad,0x8000002e080041185000000d34003000d4000204234c000000720002000555,0x20809000000004500000000420c00c0026001000c000000c0855000000a02⟩, ⟨0x20809080c00806190800001330c30c09240000008cd00300341a002082199,0x208002e0400802c90800025d50030c3d400000012c90c00c0272002082596,0x280000040822000000800000000011000002122000000801000000240⟩, ⟨0x22120c108196500000044e003000a680000033220030c0260002000444,0x20da04208230d00200030c000003f020000012c90c00c0a44000002453,0x80000401000040002000080091000000015000000804000000109000080100⟩, ⟨0x800002400030004930020001ab0030c3651001002c4c0000002a8002002352,0x2082d09001001cf0000080bae0c3003c0800204234c0000c08dd0000022cb,0xb40000022080800000400000000220000810b1000000500000080404⟩, ⟨0x82080411000041cf10020824870000c372c001001ec40c0000281000002c4e,0x2082d8104108279f0020020020c30003330020429640c0000291000080f7d,0x660820000000000001500000008000000800180030c0448002000080⟩, ⟨0x208041100100118408000042500000056800008085c0c30008240000007e0,0x20806030020029a4082000d3400000307c001081698003000129000002555,0xc80000006580000820420000c0a020020421200000c0240000000808⟩, ⟨0x2120c1081965082000528003000a680000030840030c026000008084c,0xd804208230d080080514000003f020000011060c00c0a440000028a2,0x2080401000040002000002a80000000015000000040000000109000000301⟩, ⟨0x4c10030004930800028400030000090010014050c300001a000000e81,0x80000b50001001cf00020000800c300314a0020420420030c3645000080041,0x202e0000022080000800210000c0204000080190000000100000000038⟩, ⟨0x800024c10030004930820807210030000090010014050c300001a000000237,0x80000b52001001cf00820009e70c300314a0020420420030c3645000080aa8,0x208002c0000022080000020180000c0204000080190000000100000002540⟩, ⟨0x82082f490c3080eb90800805c80c0000140003041760000003536002000e07,0x800002f40410809a608008259400000020500108275e00000081e000080aaa,0x400400020002010000c30080000008800000c0240000000150⟩, ⟨0x2100c1081965082080a05003000a6800000394b0030c0260000080a17,0x820800da04208230d082000820000003f0200000130f0c00c0a44000000618,0x240100004000200000214a000000015000000020000000109002002160⟩, ⟨0xf4b001040209000002c060000c09100000001420c300001a00008013a,0x2f404208024b0020020820c30c30350000011060030c3645002082cb0,0x2080000080000d34080080130000000442000002080000000100000000204⟩, ⟨0xf490010402090000025480000c09100000001420c300001a000080250,0x820802f604208024b0020025140c30c30350000011060030c3645002080698,0x2000080000d34000080281000000442000002080000000100000000001⟩, ⟨0x2a60420c2cb30020000bf0000c320d0000001420000c0a48002000d89,0x208002e08204271e0000829e700000020500000110600000081e000082d34,0x9000010010000000006000c0000140000002080000003520000000240⟩, ⟨0x0,0x0,0x0⟩])
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel

private theorem allSmall (k : ℕ) (hk : k < 4) : Seed 4 k := by
  interval_cases k
  · exact seed40
  · exact seed41
  · exact seed42
  · exact seed43

private theorem allRemainders (m k : ℕ) (hm : 5 ≤ m) (hm' : m ≤ 7)
    (hk : k < 4) (hp : (m+k)%2 = 0) : Seed m k := by
  interval_cases m <;> interval_cases k <;> norm_num at hp
  all_goals first | exact seed51 | exact seed53 | exact seed60 | exact seed62 | exact seed71 | exact seed73

end BorderGroups

theorem OMA.solution :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H2_R2_H2_R1_H4_R1.H3 :=
  finish BorderGroups.allSmall BorderGroups.allRemainders
