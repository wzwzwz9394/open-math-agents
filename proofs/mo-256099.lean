import OMAStatements.S_mo_256099
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_256099 Matrix Finset
open List hiding product

namespace OMA.P_mo_256099

lemma bar_sub {V : Type} (m : V → V → V) (f g : List V → ℂ) (xs : List V) :
    bar m (fun ys => f ys - g ys) xs = bar m f xs - bar m g xs := by
  induction xs generalizing f g with
  | nil => simp [bar]
  | cons a xs ih =>
    cases xs with
    | nil => simp [bar]
    | cons b xs =>
      simp only [bar]
      rw [ih]
      ring

lemma bar_sq {V : Type} (m : V → V → V) (ha : IsAssociative m)
    (f : List V → ℂ) (xs : List V) : bar m (bar m f) xs = 0 := by
  induction xs generalizing f with
  | nil => simp [bar]
  | cons a xs ih =>
    cases xs with
    | nil => simp [bar]
    | cons b xs =>
      cases xs with
      | nil => simp [bar]
      | cons c xs =>
        simp only [bar]
        rw [bar_sub]
        have h := ih (fun ys => f (a :: ys))
        simp only [bar] at h
        rw [ha]
        linear_combination h

lemma bar_congr_len {V : Type} (m : V → V → V) (f g : List V → ℂ) (xs : List V)
    (h : ∀ ys : List V, ys.length + 1 = xs.length → f ys = g ys) :
    bar m f xs = bar m g xs := by
  induction xs generalizing f g with
  | nil => simp [bar]
  | cons a xs ih =>
    cases xs with
    | nil => simp [bar]
    | cons b xs =>
      simp only [bar]
      rw [h _ (by simp), ih]
      intro ys hy
      apply h
      simp at hy ⊢
      omega

lemma bar_mul {V : Type} (m : V → V → V) (s : ℂ) (f : List V → ℂ) (xs : List V) :
    bar m (fun ys => s * f ys) xs = s * bar m f xs := by
  induction xs generalizing f with
  | nil => simp [bar]
  | cons a xs ih =>
    cases xs with
    | nil => simp [bar]
    | cons b xs =>
      simp only [bar]
      rw [ih]
      ring

lemma bar_snoc {V : Type} (m : V → V → V) (e : V) (he : ∀ x, m x e = x)
    (f : List V → ℂ) (xs : List V) (hn : xs ≠ []) :
    bar m f (xs ++ [e]) =
      bar m (fun ys => f (ys ++ [e])) xs - (-1 : ℂ)^xs.length * f xs := by
  induction xs generalizing f with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => simp [bar, he]
    | cons b xs =>
      simp only [cons_append, bar, length_cons]
      have hh := ih (fun ys => f (a::ys)) (by simp)
      simp only [cons_append, length_cons] at hh
      rw [hh, pow_succ]
      ring

lemma diff_snoc {V : Type} (m : V → V → V) (e : V) (hl : ∀ x, m e x = x)
    (hr : ∀ x, m x e = x) (f : List V → ℂ) (xs : List V) (hn : xs ≠ []) :
    differential m f (xs ++ [e]) = bar m (fun ys => f (ys ++ [e])) xs := by
  rw [differential, bar_snoc m e hr f xs hn]
  cases xs with
  | nil => contradiction
  | cons a xs => simp [cyclic, hl]

lemma ofFn_default {V : Type} [Zero V] {n : ℕ} (xs : List V) (h : xs.length = n) :
    ofFn (fun i : Fin n => xs[i.val]?.getD 0) = xs := by
  subst n
  conv_rhs => rw [← ofFn_getElem (xs := xs)]
  congr 1
  funext i
  simp

lemma no_unit {k : ℕ} (hk : 2 ≤ k) (m : Vec (k+1) → Vec (k+1) → Vec (k+1))
    (e : Vec (k+1)) (hm : Bilinear m) (ha : IsAssociative m)
    (hl : ∀ x, m e x = x) (hr : ∀ x, m x e = x)
    (f : Cochain (k+1) k)
    (h : ∀ x : Fin (k+1) → Vec (k+1), differential m (liftCochain f) (ofFn x) = det x) :
    False := by
  classical
  let F := liftCochain f
  have hz (ys : List (Vec (k+1))) (hy : ys.length + 1 = k) :
      differential m F (ys ++ [e,e]) = 0 := by
    let z := ys ++ [e,e]
    have hlen : z.length = k+1 := by simp [z]; omega
    let x : Fin (k+1) → Vec (k+1) := fun i => z[i.val]?.getD 0
    have hx : ofFn x = z := ofFn_default z hlen
    have hdet : det x = 0 := by
      apply det_zero_of_row_eq (i := ⟨ys.length, by omega⟩) (j := ⟨ys.length+1, by omega⟩)
      · intro hj
        have := congrArg Fin.val hj
        simp at this
      · dsimp [x, z]
        rw [getElem?_append_right (by omega), getElem?_append_right (by omega)]
        simp
    rw [← show ofFn x = ys ++ [e,e] from hx, h x, hdet]
  have hf (ys : List (Vec (k+1))) (hy : ys.length + 1 = k) :
      bar m (fun zs => F (zs ++ [e,e])) ys =
        (-1 : ℂ)^(k-1) * F (ys ++ [e]) := by
    have hn : ys ≠ [] := by intro hh; simp [hh] at hy; omega
    have hzero := hz ys hy
    rw [show ys ++ [e,e] = (ys ++ [e]) ++ [e] by simp, diff_snoc m e hl hr _ _ (by simp),
      bar_snoc m e hr _ ys hn] at hzero
    simp only [append_assoc, cons_append, nil_append] at hzero
    rw [show ys.length = k-1 by omega] at hzero
    exact sub_eq_zero.mp hzero
  have hvan (xs : List (Vec (k+1))) (hx : xs.length = k) :
      differential m F (xs ++ [e]) = 0 := by
    have hn : xs ≠ [] := by intro hh; simp [hh] at hx; omega
    rw [diff_snoc m e hl hr _ xs hn]
    have h0 := bar_sq m ha (fun zs => F (zs ++ [e,e])) xs
    rw [bar_congr_len m _ (fun ys => (-1 : ℂ)^(k-1) * F (ys ++ [e])) xs
      (fun ys hy => hf ys (hy.trans hx)), bar_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (by norm_num))
  have he : e ≠ 0 := by
    intro he
    have hzero : m 0 (1 : Vec (k+1)) = 0 := by
      simpa using hm.1 0 0 (1 : Vec (k+1))
    have := hl (1 : Vec (k+1))
    rw [he, hzero] at this
    exact zero_ne_one this
  obtain ⟨j, hj⟩ : ∃ j : Fin (k+1), e j ≠ 0 := by
    by_contra! h
    exact he (funext h)
  let A : Matrix (Fin (k+1)) (Fin (k+1)) ℂ := (1 : Matrix _ _ ℂ).updateRow j e
  have hA : A.det = e j := by
    have hre : (∑ i : Fin (k+1), e i • (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) i) = e := by
      ext i
      simp [one_apply, Pi.smul_apply, sum_ite_eq', smul_eq_mul]
    have hd := det_updateRow_sum (1 : Matrix (Fin (k+1)) (Fin (k+1)) ℂ) j e
    rw [hre] at hd
    simpa [A, smul_eq_mul] using hd
  let σ := Equiv.swap (Fin.last k) j
  let B := A.submatrix σ id
  have hB : B.det ≠ 0 := by
    rw [show B.det = _ from det_permute σ A, hA]
    exact mul_ne_zero (by simp) hj
  have hlast : B (Fin.last k) = e := by
    ext l
    simp [B, A, σ, submatrix]
  have hlist : ofFn (fun i => B i) = ofFn (fun i : Fin k => B i.castSucc) ++ [e] := by
    rw [ofFn_succ', hlast, concat_eq_append]
  have h1 := h (fun i => B i)
  rw [hlist, hvan _ (by simp)] at h1
  exact hB h1.symm

def lap {k : ℕ} (f : List (Vec (k+1)) → ℂ) : List (Vec (k+1)) → ℂ
  | [] => 0
  | a :: xs => a 0 * f xs - lap (fun ys => f (a :: ys)) xs

lemma lap_bar {k : ℕ} (f : List (Vec (k+1)) → ℂ)
    (H : ∀ p a b ys, f (p ++ product a b :: ys) = a 0 * f (p ++ b :: ys))
    (xs : List (Vec (k+1))) (hn : xs ≠ []) :
    lap f xs = bar product f xs +
      (-1 : ℂ)^(xs.length-1) * (xs.getLast hn) 0 * f xs.dropLast := by
  induction xs generalizing f with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => simp [lap, bar]
    | cons b xs =>
      have hs := H [] a b xs
      simp only [nil_append] at hs
      have hH : ∀ p u v ys, f (a :: (p ++ product u v :: ys)) = u 0 * f (a :: (p ++ v :: ys)) := by
        intro p u v ys
        exact H (a::p) u v ys
      rw [lap, bar, hs, ih (fun ys => f (a::ys)) hH (by simp)]
      simp only [length_cons, Nat.add_sub_cancel, getLast_cons (by simp : b::xs ≠ []),
        dropLast_cons_of_ne_nil (by simp : b::xs ≠ []), pow_succ]
      ring

lemma lap_sum {k n : ℕ} (f : List (Vec (k+1)) → ℂ) (x : Fin (n+1) → Vec (k+1)) :
    lap f (ofFn x) = ∑ i : Fin (n+1), (-1 : ℂ)^i.val * x i 0 *
      f (ofFn (fun j => x (i.succAbove j))) := by
  induction n generalizing f with
  | zero => simp [ofFn_succ, lap]
  | succ n ih =>
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [ofFn_succ, lap, ih]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, Fin.val_succ]
    rw [sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ]
    have hlist : ofFn (fun j => x (i.succ.succAbove j)) =
        x 0 :: ofFn (fun j => x (i.succAbove j).succ) := by
      rw [ofFn_succ]
      simp
    rw [hlist]
    ring

lemma prim_eq {k : ℕ} (xs : List (Vec (k+1))) :
    liftCochain (primitive k) xs =
      det (fun (i : Fin k) (j : Fin k) => (xs[i.val]?.getD 0) j.succ) := rfl

lemma product_scale {k : ℕ} (p : List (Vec (k+1))) (a b : Vec (k+1))
    (ys : List (Vec (k+1))) (h : (p ++ b :: ys).length = k) :
    liftCochain (primitive k) (p ++ product a b :: ys) =
      a 0 * liftCochain (primitive k) (p ++ b :: ys) := by
  classical
  rw [prim_eq, prim_eq]
  let M : Matrix (Fin k) (Fin k) ℂ :=
    fun i j => ((p ++ b :: ys)[i.val]?.getD 0) j.succ
  let i : Fin k := ⟨p.length, by simp at h; omega⟩
  have hr : (fun (u : Fin k) (v : Fin k) => ((p ++ product a b :: ys)[u.val]?.getD 0) v.succ) =
      M.updateRow i (a 0 • M i) := by
    ext u v
    by_cases hu : u = i
    · subst u
      simp [M, i, updateRow, product]
    · have hne : u.val ≠ p.length := fun hh => hu (Fin.ext hh)
      rw [updateRow_ne hu]
      dsimp [M]
      by_cases hh : u.val < p.length
      · rw [getElem?_append_left hh, getElem?_append_left hh]
      · rw [getElem?_append_right (by omega), getElem?_append_right (by omega)]
        obtain ⟨q, hq⟩ : ∃ q, u.val - p.length = q+1 := ⟨u.val-p.length-1, by omega⟩
        simp [hq]
  rw [hr, det_updateRow_smul, updateRow_eq_self]

lemma prod_diff (k : ℕ) (hk : 1 ≤ k) (x : Fin (k+1) → Vec (k+1)) :
    differential product (liftCochain (primitive k)) (ofFn x) = det x := by
  classical
  let F : List (Vec (k+1)) → ℂ := fun ys =>
    if ys.length = k then liftCochain (primitive k) ys else 0
  have HF (p : List (Vec (k+1))) (a b : Vec (k+1)) (ys : List (Vec (k+1))) :
      F (p ++ product a b :: ys) = a 0 * F (p ++ b :: ys) := by
    by_cases h : (p ++ b :: ys).length = k
    · have h' : (p ++ product a b :: ys).length = k := by simpa using h
      simp only [F, h, h', if_true, product_scale p a b ys h]
    · have h' : (p ++ product a b :: ys).length ≠ k := by simpa using h
      simp only [F, h, h', if_false, mul_zero]
  have hb : bar product (liftCochain (primitive k)) (ofFn x) =
      bar product F (ofFn x) := by
    apply bar_congr_len
    intro ys hy
    have : ys.length = k := by simpa using hy
    simp [F, this]
  have hcy : cyclic product (liftCochain (primitive k)) (ofFn x) =
      (-1 : ℂ)^k * x (Fin.last k) 0 * F ((ofFn x).dropLast) := by
    obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
    rw [ofFn_succ]
    rw [ofFn_succ' (fun i : Fin (n+1) => x i.succ)]
    simp only [concat_eq_append, cyclic, getLast?_append, getLast?_singleton,
      Option.some_or, length_append, length_ofFn, length_singleton]
    rw [dropLast_cons_of_ne_nil (by simp)]
    simp only [dropLast_append_of_ne_nil (by simp : [x (Fin.last n).succ] ≠ []),
      dropLast_singleton, append_nil]
    have hs := product_scale [] (x (Fin.last n).succ) (x 0)
      (ofFn (fun i : Fin n => x i.castSucc.succ)) (by simp)
    simp only [nil_append] at hs
    rw [hs]
    simp [F, mul_assoc]
  have hLap := lap_bar F HF (ofFn x) (by simp)
  simp only [length_ofFn, Nat.add_sub_cancel, getLast_ofFn_succ] at hLap
  rw [differential, hb, hcy, ← hLap, lap_sum]
  change _ = det (of x)
  rw [det_succ_column_zero]
  apply sum_congr rfl
  intro i hi
  simp only [F, length_ofFn, if_true, prim_eq, List.getElem?_ofFn]
  congr 1
  apply congrArg det
  ext j l
  simp [submatrix]

end OMA.P_mo_256099

open OMA.P_mo_256099

theorem OMA.solution : type_of% @OMA.S_mo_256099.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro k hk m e hm ha hl hr ⟨f,h⟩
    exact no_unit hk m e hm ha hl hr f h
  · intro k hk
    refine ⟨?_, ?_, prod_diff k hk⟩
    · refine ⟨?_,?_,?_,?_⟩ <;> intro a b c <;> ext i <;>
        refine Fin.cases ?_ (fun j => ?_) i <;> simp [product] <;> ring
    · intro ha
      let j : Fin k := ⟨0, by omega⟩
      have h := congrFun (ha (1 : Vec (k+1)) 1 1) j.succ
      simp [product] at h
  · intro m ⟨f,h⟩
    have hh := h (fun _ _ => 1)
    rw [show ofFn (fun _ : Fin 1 => fun _ : Fin 1 => (1 : ℂ)) = [fun _ => 1] from rfl] at hh
    simp [differential, bar, cyclic] at hh
    change 0 = det (of (fun _ : Fin 1 => fun _ : Fin 1 => (1 : ℂ))) at hh
    rw [det_fin_one] at hh
    exact zero_ne_one hh
