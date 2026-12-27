import OMAReductions.R_mo_365710_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H4

open MvPolynomial
open scoped Matrix
open OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1

abbrev L (K : Type) [Field K] (n : ℕ) := LieAlgebra.Symplectic.sp (Fin n) K
abbrev U (K : Type) [Field K] (n : ℕ) := UniversalEnvelopingAlgebra K (L K n)
abbrev P (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n) K
abbrev ι {K : Type} [Field K] {n : ℕ} : L K n → U K n :=
  fun a => UniversalEnvelopingAlgebra.ι K a

def positive {K : Type} [Field K] {n : ℕ} (a : L K n) : Prop :=
  (∀ i j : Fin n, j ≤ i → a.val (.inl i) (.inl j) = 0) ∧
  (∀ i j : Fin n, a.val (.inr i) (.inl j) = 0)

def shifted {K : Type} [Field K] {n : ℕ} (e : P K n →ₐ[K] U K n) : Prop :=
  ∀ i, ∃ h : L K n, h.val = Matrix.diagonal
      (Sum.elim (fun j => if i = j then 1 else 0) (fun j => if i = j then -1 else 0)) ∧
    e (X i) = ι h + algebraMap K (U K n) ((n : K) - i.val)

def verma {K : Type} [Field K] {n : ℕ} (e : P K n →ₐ[K] U K n)
    (x : Fin n → K) : Ideal (U K n) :=
  Ideal.span ({a | ∃ b : L K n, positive b ∧ a = ι b} ∪
    Set.range (fun i => e (X i) - algebraMap K (U K n) (x i)))

section LongRoot

variable {K : Type} [Field K] {n : ℕ}

/-- A positive element whose `(p, q)` entry vanishes. -/
def good (p q : Fin n ⊕ Fin n) (t : L K n) : Prop := positive t ∧ t.val p q = 0

noncomputable def longRoot (j : Fin n) : L K n :=
  ⟨Matrix.fromBlocks 0 0 (Matrix.single j j 1) 0, by
    simp [symplectic_blocks, Matrix.transpose_single]⟩

noncomputable def shortRoot (i j : Fin n) : L K n :=
  ⟨Matrix.fromBlocks (Matrix.single j i 1) 0 0 (-Matrix.single i j 1), by
    simp [symplectic_blocks, Matrix.transpose_single]⟩

private theorem longRoot_eq (j : Fin n) :
    (longRoot (K := K) j).val = Matrix.single (.inr j) (.inl j) 1 := by
  ext (a | a) (b | b) <;> simp [longRoot, Matrix.single]

private theorem bottomRight (a : L K n) (i j : Fin n) :
    a.val (.inr i) (.inr j) = -a.val (.inl j) (.inl i) := by
  have ha := a.property
  nth_rw 1 [← Matrix.fromBlocks_toBlocks a.val] at ha
  have h := ((symplectic_blocks _ _ _ _).mp ha).2.2
  exact congrFun (congrFun h i) j

private theorem diagonal_single (d : Fin n ⊕ Fin n → K) (u v : Fin n ⊕ Fin n) :
    Matrix.diagonal d * Matrix.single u v 1 - Matrix.single u v 1 * Matrix.diagonal d =
      (d u - d v) • Matrix.single u v 1 := by
  ext a b
  by_cases hu : u = a <;> by_cases hv : v = b <;>
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single, hu, hv]

private theorem single_comm (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    (u v s t : Fin n ⊕ Fin n) :
    (M * Matrix.single u v (1 : K) - Matrix.single u v (1 : K) * M) s t =
      (if t = v then M s u else 0) - (if s = u then M v t else 0) := by
  rw [Matrix.sub_apply]
  by_cases hs : s = u <;> by_cases ht : t = v <;>
    simp [hs, ht, Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne]

private theorem cartan_long (i j : Fin n) (h : L K n)
    (hh : h.val = Matrix.diagonal
      (Sum.elim (fun s => if i = s then 1 else 0) (fun s => if i = s then -1 else 0))) :
    ⁅h, longRoot (K := K) j⁆ = (if i = j then (-2 : K) else 0) • longRoot (K := K) j := by
  apply Subtype.ext
  change h.val * (longRoot (K := K) j).val - (longRoot (K := K) j).val * h.val =
    _ • (longRoot (K := K) j).val
  rw [longRoot_eq, hh, diagonal_single]
  simp only [Sum.elim_inl, Sum.elim_inr]
  split_ifs <;> norm_num

-- The `(inl j, inr j)` component of `⁅a, longRoot j⁆` is cancelled by the coroot.
private theorem long_deviation (j : Fin n) (hj : ∀ i : Fin n, i ≤ j) (h : L K n)
    (hh : h.val = Matrix.diagonal
      (Sum.elim (fun s => if j = s then 1 else 0) (fun s => if j = s then -1 else 0)))
    (a : L K n) (ha : positive a) :
    good (.inl j) (.inr j) (⁅a, longRoot j⁆ - a.val (.inl j) (.inr j) • h) := by
  refine ⟨⟨fun i k hk => ?_, fun i k => ?_⟩, ?_⟩ <;>
    change (a.val * (longRoot (K := K) j).val - (longRoot (K := K) j).val * a.val) _ _ -
      _ * h.val _ _ = _ <;>
    rw [longRoot_eq, single_comm, hh]
  · by_cases he : k = j
    · subst he
      obtain rfl := le_antisymm (hj i) hk
      simp
    · simp [he, Matrix.diagonal_apply]
      aesop
  · simp [bottomRight, fun b => ha.1 j b (hj b)]
  · simp

private theorem shortRoot_eq (i j : Fin n) :
    (shortRoot (K := K) i j).val =
      Matrix.single (.inl j) (.inl i) 1 - Matrix.single (.inr i) (.inr j) 1 := by
  ext (a | a) (b | b) <;> simp [shortRoot, Matrix.single]

private theorem short_apply (i j : Fin n) (a : L K n) (s b : Fin n ⊕ Fin n) :
    (⁅a, shortRoot (K := K) i j⁆ : L K n).val s b =
      ((if b = .inl i then a.val s (.inl j) else 0) -
        (if s = .inl j then a.val (.inl i) b else 0)) -
      ((if b = .inr j then a.val s (.inr i) else 0) -
        (if s = .inr i then a.val (.inr j) b else 0)) := by
  change (a.val * (shortRoot (K := K) i j).val - (shortRoot (K := K) i j).val * a.val) s b = _
  rw [shortRoot_eq, Matrix.mul_sub, Matrix.sub_mul, sub_sub_sub_comm, Matrix.sub_apply,
    single_comm, single_comm]

private theorem cartan_short (i j k : Fin n) (h : L K n)
    (hh : h.val = Matrix.diagonal
      (Sum.elim (fun s => if k = s then 1 else 0) (fun s => if k = s then -1 else 0))) :
    ⁅h, shortRoot (K := K) i j⁆ =
      (((if k = j then 1 else 0) - if k = i then 1 else 0 : K)) • shortRoot i j := by
  apply Subtype.ext
  change h.val * (shortRoot (K := K) i j).val - (shortRoot (K := K) i j).val * h.val =
    _ • (shortRoot (K := K) i j).val
  rw [shortRoot_eq, hh, Matrix.mul_sub, Matrix.sub_mul, sub_sub_sub_comm, diagonal_single,
    diagonal_single, smul_sub]
  simp only [Sum.elim_inl, Sum.elim_inr]
  split_ifs <;> norm_num

private theorem short_deviation (i j : Fin n) (hij : i < j)
    (hne₁ : ∀ k : Fin n, k < j → k ≤ i) (hne₂ : ∀ k : Fin n, i < k → j ≤ k)
    (hi hj : L K n)
    (hhi : hi.val = Matrix.diagonal
      (Sum.elim (fun s => if i = s then 1 else 0) (fun s => if i = s then -1 else 0)))
    (hhj : hj.val = Matrix.diagonal
      (Sum.elim (fun s => if j = s then 1 else 0) (fun s => if j = s then -1 else 0)))
    (a : L K n) (ha : positive a) :
    good (.inl i) (.inl j) (⁅a, shortRoot i j⁆ - a.val (.inl i) (.inl j) • (hi - hj)) := by
  let c := a.val (.inl i) (.inl j)
  let t := ⁅a, shortRoot i j⁆ - c • (hi - hj)
  have ht (s b : Fin n ⊕ Fin n) :
      t.val s b = (⁅a, shortRoot i j⁆ : L K n).val s b - c * (hi.val s b - hj.val s b) := rfl
  have hfirst (u v : Fin n) (hvu : v ≤ u) :
      (if v = i then a.val (.inl u) (.inl j) else 0) = if u = i ∧ v = i then c else 0 := by
    by_cases hv : v = i
    · subst v
      by_cases hu : u = i
      · simp [hu, c]
      · simp [hu, ha.1 u j (hne₂ u (hvu.lt_of_ne' hu))]
    · simp [hv]
  have hsecond (u v : Fin n) (hvu : v ≤ u) :
      (if u = j then a.val (.inl i) (.inl v) else 0) = if u = j ∧ v = j then c else 0 := by
    by_cases hu : u = j
    · subst u
      by_cases hv : v = j
      · simp [hv, c]
      · simp [hv, ha.1 i v (hne₁ v (hvu.lt_of_ne hv))]
    · simp [hu]
  refine ⟨⟨fun u v hvu => ?_, fun u v => ?_⟩, ?_⟩ <;> rw [ht, short_apply, hhi, hhj]
  · simp only [Sum.inl.injEq, reduceCtorEq, ↓reduceIte, sub_zero, hfirst _ _ hvu,
      hsecond _ _ hvu, Matrix.diagonal_apply, Sum.elim_inl]
    by_cases huv : u = v
    · subst v
      simp [eq_comm]
      split_ifs <;> ring
    · simp [huv, show ¬(u = i ∧ v = i) by aesop, show ¬(u = j ∧ v = j) by aesop]
  · simp [ha.2]
  · simp [hij.ne, hij.ne.symm]

end LongRoot

section Powers

variable {K R : Type} [Field K] [Ring R] [Algebra K R]

private theorem cartan_power_mem (J : Ideal R) (f h : R) (d a : K)
    (hh : h * f = f * h + d • f) (ha : h - algebraMap K R a ∈ J) (r : ℕ) :
    (h - algebraMap K R (a + (r : K) * d)) * f ^ r ∈ J := by
  induction r with
  | zero => simpa using ha
  | succ r ih =>
    convert J.mul_mem_left f ih using 1
    simp only [Algebra.algebraMap_eq_smul_one, pow_succ', ← mul_assoc, sub_mul, mul_sub, hh,
      add_mul, smul_mul_assoc, mul_smul_comm, one_mul, Nat.cast_succ]
    module

private theorem raising_power_mod (J : Ideal R) (f h a t : R) (c w : K)
    (hh : h * f = f * h + (-2 : K) • f)
    (ha : a * f = f * a + t + c • h)
    (haJ : a ∈ J) (htJ : ∀ k : ℕ, t * f ^ k ∈ J) (hJ : h - algebraMap K R w ∈ J)
    (r : ℕ) :
    a * f ^ (r + 1) - (c * ((r : K) + 1) * (w - (r : K))) • f ^ r ∈ J := by
  induction r with
  | zero =>
    convert J.add_mem (J.add_mem (J.mul_mem_left f haJ) (htJ 0)) (J.smul_of_tower_mem c hJ)
      using 1
    simp only [zero_add, pow_one, ha, pow_zero, mul_one, Nat.cast_zero,
      Algebra.algebraMap_eq_smul_one]
    module
  | succ r ih =>
    convert J.add_mem (J.add_mem (J.mul_mem_left f ih) (htJ (r + 1)))
      (J.smul_of_tower_mem c (cartan_power_mem J f h _ w hh hJ (r + 1))) using 1
    rw [pow_succ' f (r + 1), ← mul_assoc a f _, ha, add_mul, add_mul, mul_assoc,
      smul_mul_assoc]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ← pow_succ' f, Nat.cast_add,
      Nat.cast_one, Algebra.algebraMap_eq_smul_one, one_mul]
    module

end Powers


section Singular

variable {K : Type} [Field K] {n : ℕ}

private theorem env_bracket (a b : L K n) :
    ι ⁅a, b⁆ = ι a * ι b - ι b * ι a := by
  let : LieRing (U K n) := LieRing.ofAssociativeRing
  exact (UniversalEnvelopingAlgebra.ι K).map_lie a b

private theorem env_smul (c : K) (a : L K n) : ι (c • a) = c • ι a :=
  (UniversalEnvelopingAlgebra.ι K).map_smul c a

private theorem env_sub (a b : L K n) : ι (a - b) = ι a - ι b :=
  (UniversalEnvelopingAlgebra.ι K).map_sub a b

private theorem cartan_in_verma (e : P K n →ₐ[K] U K n) (x : Fin n → K)
    (h : Fin n → L K n)
    (he : ∀ i, e (X i) = ι (h i) + algebraMap K (U K n) ((n : K) - i.val)) (i : Fin n) :
    ι (h i) - algebraMap K (U K n) (x i - ((n : K) - i.val)) ∈ verma e x := by
  have ht : e (X i) - algebraMap K (U K n) (x i) ∈ verma e x :=
    Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  rw [map_sub]
  convert ht using 1
  rw [he]
  abel

private theorem positive_in_verma (e : P K n →ₐ[K] U K n) (x : Fin n → K) (a : L K n)
    (ha : positive a) : ι a ∈ verma e x :=
  Ideal.subset_span (Or.inl ⟨a, ha, rfl⟩)

private theorem root_singular (e : P K n →ₐ[K] U K n) (x y : Fin n → K)
    (m : ℕ) (F H : L K n) (h : Fin n → L K n) (d : Fin n → K) (p q : Fin n ⊕ Fin n)
    (he : ∀ i, e (X i) = ι (h i) + algebraMap K (U K n) ((n : K) - i.val))
    (hy : ∀ i, y i = x i + ((m + 1 : ℕ) : K) * d i)
    (hCartan : ∀ i, ⁅h i, F⁆ = d i • F) (hH : ⁅H, F⁆ = (-2 : K) • F)
    (hHm : ι H - algebraMap K (U K n) (m : K) ∈ verma e x)
    (hdev : ∀ a : L K n, positive a → good p q (⁅a, F⁆ - a.val p q • H)) :
    ∀ b ∈ verma e y, b * ι F ^ (m + 1) ∈ verma e x := by
  let J := verma e x
  have order (a : L K n) : ι a * ι F = ι F * ι a + ι ⁅a, F⁆ := by
    rw [env_bracket]
    abel
  have hzero (r : ℕ) : ∀ t, good p q t → ι t * ι F ^ r ∈ J := by
    induction r with
    | zero => exact fun t ht => by simpa using positive_in_verma e x t ht.1
    | succ r ih =>
      intro t ht
      rw [pow_succ', ← mul_assoc, order, add_mul, mul_assoc]
      exact J.add_mem (J.mul_mem_left _ (ih t ht)) (ih _ (by simpa [ht.2] using hdev t ht.1))
  suffices hle : verma e y ≤ Submodule.comap (LinearMap.mulRight (U K n) (ι F ^ (m + 1))) J from
    fun b hb => hle hb
  apply Ideal.span_le.mpr
  rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
  · simpa using raising_power_mod J _ (ι H) (ι a) _ (a.val p q) m (by rw [order, hH, env_smul])
      (by rw [order, env_sub, env_smul, add_assoc, sub_add_cancel]) (positive_in_verma e x a ha)
      (fun r => hzero r _ (hdev a ha)) hHm m
  · change (e (X i) - _) * ι F ^ (m + 1) ∈ J
    rw [hy]
    refine cartan_power_mem J _ (e (X i)) (d i) (x i) ?_ (Ideal.subset_span (Or.inr ⟨i, rfl⟩)) _
    rw [he, add_mul, mul_add, order, hCartan, env_smul, Algebra.commutes, add_right_comm]

end Singular

section Walls

variable {K : Type} [Field K] {n : ℕ}

private theorem long_singular (e : P K (n + 1) →ₐ[K] U K (n + 1))
    (he : shifted e) (x : Fin (n + 1) → K) (m : ℕ)
    (hx : x (Fin.last n) = ((m + 1 : ℕ) : K)) :
    ∀ b ∈ verma e (fun j => if Fin.last n = j then -x j else x j),
      b * ι (longRoot (Fin.last n)) ^ (m + 1) ∈ verma e x := by
  choose h hh heq using he
  refine root_singular e x _ m _ _ h _ _ _ heq (fun k => ?_) (fun k => cartan_long k _ _ (hh k))
    (by rw [cartan_long _ _ _ (hh _), if_pos rfl]) ?_ (long_deviation _ Fin.le_last _ (hh _))
  · rcases eq_or_ne k (Fin.last n) with rfl | hk
    · rw [if_pos rfl, if_pos rfl, hx]
      ring
    · simp [hk, hk.symm]
  · convert cartan_in_verma e x h heq (Fin.last n) using 3
    simp [hx]

private theorem short_singular (e : P K (n + 1) →ₐ[K] U K (n + 1))
    (he : shifted e) (s : Fin n) (x : Fin (n + 1) → K) (m : ℕ)
    (hx : x s.castSucc = x s.succ + ((m + 1 : ℕ) : K)) :
    ∀ b ∈ verma e (x ∘ Equiv.swap s.castSucc s.succ),
      b * ι (shortRoot s.castSucc s.succ) ^ (m + 1) ∈ verma e x := by
  choose h hh heq using he
  have hij := s.castSucc_lt_succ
  refine root_singular e x _ m _ _ h _ _ _ heq (fun k => ?_)
    (fun k => cartan_short _ _ k _ (hh k)) ?_ ?_ (short_deviation _ _ hij
      (fun _ => Fin.le_castSucc_iff.2) (fun _ => Fin.castSucc_lt_iff_succ_le.1) _ _ (hh _) (hh _))
  · rcases eq_or_ne k s.castSucc with rfl | h1
    · simp [hij.ne, hx]
      ring
    rcases eq_or_ne k s.succ with rfl | h2
    · simp [hij.ne', hx]
    simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [sub_lie, cartan_short _ _ _ _ (hh _), cartan_short _ _ _ _ (hh _), ← sub_smul]
    norm_num [hij.ne, hij.ne']
  · have := (verma e x).sub_mem (cartan_in_verma e x h heq s.castSucc)
      (cartan_in_verma e x h heq s.succ)
    rw [sub_sub_sub_comm, ← env_sub, ← map_sub] at this
    convert this using 3
    simp [hx]
    ring

end Walls

end OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H1_R1_H2_R1.H4 := by
  exact fun K _ _ _ n _ e he x m =>
    ⟨fun i => OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H4.short_singular e he i x m,
      OMA.P_mo_365710_R1_H4_R1_H1_R1_H2_R1_H4.long_singular e he x m⟩
