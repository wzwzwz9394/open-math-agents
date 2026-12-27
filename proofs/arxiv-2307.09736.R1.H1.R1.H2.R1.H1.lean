import OMAReductions.R_arxiv_2307_09736_R1_H1_R1_H2_R1

/-!
Symmetric matrices for the 23 residual orders n = 3 mod 4 up to 300.
Construct a symmetric Hadamard matrix of order n+1 and delete one index.

The deletion, doubling and Propus lemmas, seven Propus triples and the
finite classification method adapt @para1lel's companion proof of
arxiv-2307.09736.R1.H1.R1.H1.R1.H1 (Apache-2.0, upstream Git blob
485b6291c793c4b75ef83388b2e9b301af9c531b). Additional triples come
from arXiv:1708.05098 (v=23,29,35), arXiv:1803.08787 (v=43,73) and
arXiv:2101.05429 (v=59). The kernel checks all their periodic correlations.

Two matrices are verified directly. Order 260 uses the bordered array
from Verma's pair (arXiv:2609.25573), symmetric/260 in vatskishan03/Hadamard
at d885022144ba6bf4efa8315e14871a3736947527 (Apache-2.0), repacked here.
Order 284 uses the quadratic residues mod 283 with a reversed column index.
-/

namespace OMA.P_arxiv_2307_09736_R1_H1_R1_H2_R1_H1

open scoped BigOperators

private def SymmHadamard (m : ℕ) : Prop :=
  ∃ M : Matrix (Fin m) (Fin m) ℤ,
    M.IsSymm ∧ (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      ∀ i j, i ≠ j → ∑ k : Fin m, M i k * M j k = 0

/- Section 1: Deleting up to 3 rows/columns from a symmetric Hadamard matrix. -/

private theorem exists_of_symmHadamard {n m : ℕ} (hnm : n ≤ m) (hmn : m ≤ n + 3)
    (hM : SymmHadamard m) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k : Fin n, H i k * H j k| ≤ (3 : ℤ) := by
  obtain ⟨M, hsym, hpm, horth⟩ := hM
  set d := m - n
  have hnd : n + d = m := Nat.add_sub_cancel' hnm
  let e : Fin (n + d) ≃ Fin m := finCongr hnd
  let H : Matrix (Fin n) (Fin n) ℤ := fun i j =>
    M (e (Fin.castAdd d i)) (e (Fin.castAdd d j))
  refine ⟨H, ?_, fun i j => hpm _ _, ?_⟩
  · ext i j
    exact hsym.apply (e (Fin.castAdd d i)) (e (Fin.castAdd d j))
  · intro i j hij
    have hij' : e (Fin.castAdd d i) ≠ e (Fin.castAdd d j) := by
      intro heq
      exact hij (Fin.castAdd_injective n d (e.injective heq))
    have hzero : ∑ k : Fin m, M (e (Fin.castAdd d i)) k * M (e (Fin.castAdd d j)) k = 0 :=
      horth _ _ hij'
    rw [← Equiv.sum_comp e, Fin.sum_univ_add] at hzero
    have hsum : ∑ k : Fin n, H i k * H j k =
        -(∑ k : Fin d, M (e (Fin.castAdd d i)) (e (Fin.natAdd n k)) *
          M (e (Fin.castAdd d j)) (e (Fin.natAdd n k))) := by
      linarith
    rw [hsum, abs_neg]
    calc |∑ k : Fin d, M (e (Fin.castAdd d i)) (e (Fin.natAdd n k)) *
            M (e (Fin.castAdd d j)) (e (Fin.natAdd n k))|
        ≤ ∑ k : Fin d, |M (e (Fin.castAdd d i)) (e (Fin.natAdd n k)) *
            M (e (Fin.castAdd d j)) (e (Fin.natAdd n k))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, (1 : ℤ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rcases hpm (e (Fin.castAdd d i)) (e (Fin.natAdd n k)) with h1 | h1 <;>
            rcases hpm (e (Fin.castAdd d j)) (e (Fin.natAdd n k)) with h2 | h2 <;>
            simp [h1, h2]
      _ = (d : ℤ) := by simp
      _ ≤ 3 := by omega

/- Section 2: Doubling a symmetric Hadamard matrix via `H_2 ⊗ M`. -/

private def h2 (a b : Fin 2) : ℤ :=
  if a = 1 ∧ b = 1 then -1 else 1

private theorem symmHadamard_double {m : ℕ} (hM : SymmHadamard m) :
    SymmHadamard (2 * m) := by
  obtain ⟨M, hsym, hpm, horth⟩ := hM
  let e : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
  let H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := fun x y =>
    h2 (e.symm x).1 (e.symm y).1 * M (e.symm x).2 (e.symm y).2
  refine ⟨H, ?_, ?_, ?_⟩
  · ext x y
    change H y x = H x y
    simp only [H, h2, and_comm, hsym.apply]
  · intro x y
    simp only [H, h2]
    split_ifs <;> rcases hpm (e.symm x).2 (e.symm y).2 with h | h <;> simp [h]
  · intro x y hxy
    have hxy' : e.symm x ≠ e.symm y := fun h => hxy (e.symm.injective h)
    rw [← Equiv.sum_comp e]
    simp only [H, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hfac : ∑ a : Fin 2, ∑ b : Fin m,
        (h2 (e.symm x).1 a * M (e.symm x).2 b) * (h2 (e.symm y).1 a * M (e.symm y).2 b) =
        (∑ a : Fin 2, h2 (e.symm x).1 a * h2 (e.symm y).1 a) *
        (∑ b : Fin m, M (e.symm x).2 b * M (e.symm y).2 b) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hfac]
    by_cases h1 : (e.symm x).1 = (e.symm y).1
    · have h2ne : (e.symm x).2 ≠ (e.symm y).2 := fun h2eq =>
        hxy' (Prod.ext h1 h2eq)
      rw [horth _ _ h2ne, mul_zero]
    · have hzero2 : ∑ a : Fin 2, h2 (e.symm x).1 a * h2 (e.symm y).1 a = 0 := by
        revert h1
        generalize (e.symm x).1 = u
        generalize (e.symm y).1 = v
        fin_cases u <;> fin_cases v <;> decide
      rw [hzero2, zero_mul]

/- Section 3: Propus construction of symmetric Hadamard matrices of order `4v`. -/

private def bitSign (mask i : ℕ) : ℤ :=
  if mask.testBit i then -1 else 1

private def pafFold (mask v s : ℕ) : ℤ :=
  (List.range v).foldl
    (fun acc i => acc + bitSign mask i * bitSign mask ((i + s) % v)) 0

private def checkPropus (v ma mb md : ℕ) : Bool :=
  (List.range v).all (fun i => ma.testBit i == ma.testBit ((v - i) % v)) &&
  (List.range (v - 1)).all (fun s =>
    pafFold ma v (s + 1) + 2 * pafFold mb v (s + 1) + pafFold md v (s + 1) == 0)

private theorem foldl_add_list {α : Type} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

private theorem list_sum_range_eq (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private theorem pafFold_eq_sum {v : ℕ} [NeZero v] (mask : ℕ) (s : ZMod v) :
    pafFold mask v s.val =
      ∑ k : ZMod v, bitSign mask k.val * bitSign mask (k + s).val := by
  unfold pafFold
  rw [foldl_add_list, zero_add, list_sum_range_eq]
  rw [← Equiv.sum_comp (ZMod.finEquiv v).toEquiv]
  have hcast : ∀ k : Fin v, (ZMod.finEquiv v).toEquiv k = (k.val : ZMod v) := by
    intro k
    apply ZMod.val_injective v
    rw [ZMod.val_natCast_of_lt k.isLt]
    cases v with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ n => rfl
  simp_rw [hcast]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    bitSign mask (i : ZMod v).val * bitSign mask ((i : ZMod v) + s).val) v]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiv : i < v := Finset.mem_range.mp hi
  have hval : (i : ZMod v).val = i := ZMod.val_natCast_of_lt hiv
  have hadd : ((i : ZMod v) + s).val = (i + s.val) % v := by
    rw [ZMod.val_add, hval]
  rw [hval, hadd]

private theorem sum_shift_sub {v : ℕ} [NeZero v] (f g : ZMod v → ℤ) (i j : ZMod v) :
    ∑ k : ZMod v, f (k - i) * g (k - j) = ∑ k : ZMod v, f k * g (k + (i - j)) := by
  rw [← Equiv.sum_comp (Equiv.addRight i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  change f ((k + i) - i) * g ((k + i) - j) = f k * g (k + (i - j))
  congr 1 <;> ring_nf

private theorem sum_shift_neg {v : ℕ} [NeZero v] (f g : ZMod v → ℤ) (i j : ZMod v) :
    ∑ k : ZMod v, f (-i - k) * g (-j - k) = ∑ k : ZMod v, f k * g (k + (i - j)) := by
  rw [← Equiv.sum_comp (Equiv.subLeft (-i))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change f (-i - (-i - k)) * g (-j - (-i - k)) = f k * g (k + (i - j))
  congr 1 <;> ring_nf

private theorem sum_shift_add {v : ℕ} [NeZero v] (f g : ZMod v → ℤ) (i j : ZMod v) :
    ∑ k : ZMod v, f (i + k) * g (j + k) = ∑ k : ZMod v, f k * g (k + (j - i)) := by
  rw [← Equiv.sum_comp (Equiv.subRight i)]
  refine Finset.sum_congr rfl fun k _ => ?_
  change f (i + (k - i)) * g (j + (k - i)) = f k * g (k + (j - i))
  congr 1 <;> ring_nf

private theorem sum_paf_neg {v : ℕ} [NeZero v] (f : ZMod v → ℤ) (s : ZMod v) :
    ∑ k : ZMod v, f k * f (k + (-s)) = ∑ k : ZMod v, f k * f (k + s) := by
  rw [← Equiv.sum_comp (Equiv.addRight s)]
  refine Finset.sum_congr rfl fun k _ => ?_
  change f (k + s) * f ((k + s) + (-s)) = f k * f (k + s)
  rw [mul_comm]
  congr 2
  ring

private theorem sum_cross_circ_back {v : ℕ} [NeZero v] (a b : ZMod v → ℤ)
    (i j : ZMod v) :
    ∑ k : ZMod v, a (k - i) * b (-j - k) = ∑ k : ZMod v, b (-i - k) * a (k - j) := by
  rw [← Equiv.sum_comp (Equiv.addRight (i - j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change a ((k + (i - j)) - i) * b (-j - (k + (i - j))) = b (-i - k) * a (k - j)
  rw [mul_comm]
  have h1 : k + (i - j) - i = k - j := by ring
  have h2 : -j - (k + (i - j)) = -i - k := by ring
  rw [h1, h2]

private theorem sum_cross_circ_backT {v : ℕ} [NeZero v] (a b : ZMod v → ℤ)
    (i j : ZMod v) :
    ∑ k : ZMod v, a (k - i) * b (j + k) = ∑ k : ZMod v, b (i + k) * a (k - j) := by
  rw [← Equiv.sum_comp (Equiv.addRight (i - j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change a ((k + (i - j)) - i) * b (j + (k + (i - j))) = b (i + k) * a (k - j)
  rw [mul_comm]
  have h1 : k + (i - j) - i = k - j := by ring
  have h2 : j + (k + (i - j)) = i + k := by ring
  rw [h1, h2]

private theorem sum_cross_back_backT {v : ℕ} [NeZero v] (b d : ZMod v → ℤ) (i j : ZMod v) :
    ∑ k : ZMod v, b (-i - k) * d (j + k) = ∑ k : ZMod v, d (-i - k) * b (j + k) := by
  rw [← Equiv.sum_comp (Equiv.subLeft (-i - j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change b (-i - (-i - j - k)) * d (j + (-i - j - k)) = d (-i - k) * b (j + k)
  rw [mul_comm]
  have h1 : -i - (-i - j - k) = j + k := by ring
  have h2 : j + (-i - j - k) = -i - k := by ring
  rw [h1, h2]

private theorem sum_cross_add_neg {v : ℕ} [NeZero v] (f g : ZMod v → ℤ) (i j : ZMod v) :
    ∑ k : ZMod v, f (i + k) * g (j + k) = ∑ k : ZMod v, g (-i - k) * f (-j - k) := by
  rw [sum_shift_add, sum_shift_neg]
  rw [← Equiv.sum_comp (Equiv.addRight (i - j))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change f (k + (i - j)) * g ((k + (i - j)) + (j - i)) = g k * f (k + (i - j))
  rw [mul_comm]
  congr 2
  ring

private theorem symmHadamard_of_propus {v : ℕ} [NeZero v] (ma mb md : ℕ)
    (hchk : checkPropus v ma mb md = true) : SymmHadamard (4 * v) := by
  unfold checkPropus at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
  obtain ⟨hsymA_b, hpaf_b⟩ := hchk
  let a : ZMod v → ℤ := fun x => bitSign ma x.val
  let b : ZMod v → ℤ := fun x => bitSign mb x.val
  let d : ZMod v → ℤ := fun x => bitSign md x.val
  have hasym : ∀ x : ZMod v, a (-x) = a x := by
    intro x
    simp only [a, bitSign]
    have hxv : x.val < v := x.val_lt
    have hbit := hsymA_b x.val hxv
    have hneg : (-x).val = (v - x.val) % v := ZMod.neg_val' x
    rw [hneg, ← hbit]
  have hpaf : ∀ s : ZMod v, s ≠ 0 →
      (∑ k : ZMod v, a k * a (k + s)) +
      2 * (∑ k : ZMod v, b k * b (k + s)) +
      (∑ k : ZMod v, d k * d (k + s)) = 0 := by
    intro s hs
    have hspos : 0 < s.val := Nat.pos_of_ne_zero (fun h => hs ((ZMod.val_eq_zero s).mp h))
    have hslt : s.val - 1 < v - 1 := by have := s.val_lt; omega
    have h0 := hpaf_b (s.val - 1) hslt
    have hss : s.val - 1 + 1 = s.val := by omega
    rw [hss] at h0
    rw [pafFold_eq_sum ma s, pafFold_eq_sum mb s, pafFold_eq_sum md s] at h0
    exact h0
  let Bmat : Matrix (Fin 4 × ZMod v) (Fin 4 × ZMod v) ℤ := fun x y =>
    match x.1, y.1 with
    | 0, 0 => a (y.2 - x.2)
    | 0, 1 => b (-x.2 - y.2)
    | 0, 2 => b (-x.2 - y.2)
    | 0, 3 => d (-x.2 - y.2)
    | 1, 0 => b (-x.2 - y.2)
    | 1, 1 => -d (x.2 + y.2)
    | 1, 2 => -a (y.2 - x.2)
    | 1, 3 => b (x.2 + y.2)
    | 2, 0 => b (-x.2 - y.2)
    | 2, 1 => -a (y.2 - x.2)
    | 2, 2 => d (x.2 + y.2)
    | 2, 3 => -b (x.2 + y.2)
    | 3, 0 => d (-x.2 - y.2)
    | 3, 1 => b (x.2 + y.2)
    | 3, 2 => -b (x.2 + y.2)
    | 3, 3 => -a (y.2 - x.2)
  have hBsym : ∀ x y, Bmat y x = Bmat x y := by
    rintro ⟨p1, i⟩ ⟨p2, j⟩
    have ha_swap : a (i - j) = a (j - i) := by rw [← hasym (j - i)]; congr 1; ring
    have hneg_swap : -j - i = -i - j := by ring
    have hadd_swap : j + i = i + j := by ring
    fin_cases p1 <;> fin_cases p2 <;> simp only [Bmat, ha_swap, hneg_swap, hadd_swap]
  have hBpm : ∀ x y, Bmat x y = 1 ∨ Bmat x y = -1 := by
    have hpmSign : ∀ m i, bitSign m i = 1 ∨ bitSign m i = -1 := fun m i => by
      unfold bitSign; split_ifs <;> simp
    have hpmNeg : ∀ x : ℤ, (x = 1 ∨ x = -1) → (-x = 1 ∨ -x = -1) := by
      intro x hx; rcases hx with rfl | rfl <;> simp
    rintro ⟨p1, i⟩ ⟨p2, j⟩
    fin_cases p1 <;> fin_cases p2 <;> simp only [Bmat]
    all_goals first | exact hpmSign _ _ | exact hpmNeg _ (hpmSign _ _)
  have hBorth : ∀ x y, x ≠ y → ∑ z : Fin 4 × ZMod v, Bmat x z * Bmat y z = 0 := by
    rintro ⟨p1, i⟩ ⟨p2, j⟩ hne
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    fin_cases p1 <;> fin_cases p2
    · -- (0, 0)
      have hij : i - j ≠ 0 := sub_ne_zero.mpr (fun h => hne (by rw [h]))
      simp only [Bmat, sum_shift_sub, sum_shift_neg]
      have hp := hpaf (i - j) hij
      linarith
    · -- (0, 1)
      simp only [Bmat, mul_neg, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_back a b i j
      have h2 := sum_cross_back_backT b d i j
      linarith
    · -- (0, 2)
      simp only [Bmat, mul_neg, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_back a b i j
      have h2 := sum_cross_back_backT b d i j
      linarith
    · -- (0, 3)
      simp only [Bmat, mul_neg, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_back a d i j
      have h2 := sum_cross_back_backT b b i j
      linarith
    · -- (1, 0)
      simp only [Bmat, neg_mul, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_back a b j i
      have h2 := sum_cross_back_backT b d j i
      have hs1 : ∑ k : ZMod v, b (-i - k) * a (k - j) = ∑ k : ZMod v, a (k - j) * b (-i - k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs2 : ∑ k : ZMod v, d (i + k) * b (-j - k) = ∑ k : ZMod v, b (-j - k) * d (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs3 : ∑ k : ZMod v, a (k - i) * b (-j - k) = ∑ k : ZMod v, b (-j - k) * a (k - i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs4 : ∑ k : ZMod v, b (i + k) * d (-j - k) = ∑ k : ZMod v, d (-j - k) * b (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    · -- (1, 1)
      have hij : i - j ≠ 0 := sub_ne_zero.mpr (fun h => hne (by rw [h]))
      simp only [Bmat, neg_mul_neg, sum_shift_sub, sum_shift_neg, sum_shift_add]
      have hd : ∑ k : ZMod v, d k * d (k + (j - i)) = ∑ k : ZMod v, d k * d (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      have hb : ∑ k : ZMod v, b k * b (k + (j - i)) = ∑ k : ZMod v, b k * b (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      have hp := hpaf (i - j) hij
      linarith
    · -- (1, 2)
      simp only [Bmat, mul_neg, neg_mul, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_backT a d i j
      have h2 : ∑ k : ZMod v, d (i + k) * a (k - j) = ∑ k : ZMod v, a (k - i) * d (j + k) := h1.symm
      have h3 : ∑ k : ZMod v, b (-i - k) * b (-j - k) = ∑ k : ZMod v, b k * b (k + (i - j)) :=
        sum_shift_neg b b i j
      have h4 : ∑ k : ZMod v, b (i + k) * b (j + k) = ∑ k : ZMod v, b k * b (k + (j - i)) :=
        sum_shift_add b b i j
      have h5 : ∑ k : ZMod v, b k * b (k + (j - i)) = ∑ k : ZMod v, b k * b (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      linarith
    · -- (1, 3)
      simp only [Bmat, mul_neg, neg_mul, Finset.sum_neg_distrib]
      have h2 := sum_cross_circ_backT a b i j
      have hs1 := sum_cross_add_neg d b i j
      have hs2 : ∑ k : ZMod v, b (i + k) * a (k - j) = ∑ k : ZMod v, a (k - i) * b (j + k) := h2.symm
      linarith
    · -- (2, 0)
      simp only [Bmat, neg_mul, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_back a b j i
      have h2 := sum_cross_back_backT b d j i
      have hs1 : ∑ k : ZMod v, b (-i - k) * a (k - j) = ∑ k : ZMod v, a (k - j) * b (-i - k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs2 : ∑ k : ZMod v, a (k - i) * b (-j - k) = ∑ k : ZMod v, b (-j - k) * a (k - i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs3 : ∑ k : ZMod v, d (i + k) * b (-j - k) = ∑ k : ZMod v, b (-j - k) * d (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs4 : ∑ k : ZMod v, b (i + k) * d (-j - k) = ∑ k : ZMod v, d (-j - k) * b (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    · -- (2, 1)
      simp only [Bmat, mul_neg, neg_mul, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_backT a d j i
      have hs1 : ∑ k : ZMod v, a (k - i) * d (j + k) = ∑ k : ZMod v, d (j + k) * a (k - i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs2 : ∑ k : ZMod v, d (i + k) * a (k - j) = ∑ k : ZMod v, a (k - j) * d (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have h3 : ∑ k : ZMod v, b (-i - k) * b (-j - k) = ∑ k : ZMod v, b k * b (k + (i - j)) :=
        sum_shift_neg b b i j
      have h4 : ∑ k : ZMod v, b (i + k) * b (j + k) = ∑ k : ZMod v, b k * b (k + (j - i)) :=
        sum_shift_add b b i j
      have h5 : ∑ k : ZMod v, b k * b (k + (j - i)) = ∑ k : ZMod v, b k * b (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      linarith
    · -- (2, 2)
      have hij : i - j ≠ 0 := sub_ne_zero.mpr (fun h => hne (by rw [h]))
      simp only [Bmat, neg_mul_neg, sum_shift_sub, sum_shift_neg, sum_shift_add]
      have hd : ∑ k : ZMod v, d k * d (k + (j - i)) = ∑ k : ZMod v, d k * d (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      have hb : ∑ k : ZMod v, b k * b (k + (j - i)) = ∑ k : ZMod v, b k * b (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      have hp := hpaf (i - j) hij
      linarith
    · -- (2, 3)
      simp only [Bmat, mul_neg, neg_mul, Finset.sum_neg_distrib]
      have h2 := sum_cross_circ_backT a b i j
      have hs1 := sum_cross_add_neg d b i j
      linarith
    · -- (3, 0)
      simp only [Bmat, neg_mul, Finset.sum_neg_distrib]
      have h1 := sum_cross_circ_back a d j i
      have hs1 : ∑ k : ZMod v, d (-i - k) * a (k - j) = ∑ k : ZMod v, a (k - j) * d (-i - k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs2 : ∑ k : ZMod v, a (k - i) * d (-j - k) = ∑ k : ZMod v, d (-j - k) * a (k - i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    · -- (3, 1)
      simp only [Bmat, mul_neg, neg_mul, Finset.sum_neg_distrib]
      have h2 := sum_cross_circ_backT a b j i
      have hs1 := sum_cross_add_neg b d i j
      have hs2 : ∑ k : ZMod v, b (i + k) * a (k - j) = ∑ k : ZMod v, a (k - j) * b (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs3 : ∑ k : ZMod v, a (k - i) * b (j + k) = ∑ k : ZMod v, b (j + k) * a (k - i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    · -- (3, 2)
      simp only [Bmat, mul_neg, neg_mul, Finset.sum_neg_distrib]
      have h2 := sum_cross_circ_backT a b j i
      have hs1 := sum_cross_add_neg b d i j
      have hs2 : ∑ k : ZMod v, b (i + k) * a (k - j) = ∑ k : ZMod v, a (k - j) * b (i + k) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hs3 : ∑ k : ZMod v, a (k - i) * b (j + k) = ∑ k : ZMod v, b (j + k) * a (k - i) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      linarith
    · -- (3, 3)
      have hij : i - j ≠ 0 := sub_ne_zero.mpr (fun h => hne (by rw [h]))
      simp only [Bmat, neg_mul_neg, sum_shift_sub, sum_shift_neg, sum_shift_add]
      have hb : ∑ k : ZMod v, b k * b (k + (j - i)) = ∑ k : ZMod v, b k * b (k + (i - j)) := by
        rw [show j - i = -(i - j) by ring, sum_paf_neg]
      have hp := hpaf (i - j) hij
      linarith
  let e : Fin 4 × ZMod v ≃ Fin (4 * v) :=
    (Equiv.prodCongr (Equiv.refl (Fin 4)) (ZMod.finEquiv v).toEquiv.symm).trans finProdFinEquiv
  refine ⟨fun x y => Bmat (e.symm x) (e.symm y), ?_, fun x y => hBpm _ _, ?_⟩
  · ext x y
    exact hBsym (e.symm x) (e.symm y)
  · intro x y hxy
    rw [← Equiv.sum_comp e]
    simp only [Equiv.symm_apply_apply]
    exact hBorth (e.symm x) (e.symm y) (fun h => hxy (e.symm.injective h))

/- Section 4. Direct certificates for the two remaining base orders. -/

/- Check a symmetric matrix supplied as a row-major bit string.
   In a widened row each bit occupies a separate base-512 digit. Reducing
   the XOR modulo 511 counts unequal entries, since the width is < 511. -/
private def wide (n u : ℕ) : ℕ :=
  Nat.rec 0 (fun k a => 512 * a + (u.testBit k).toNat) n

private theorem xor_digit (a b : ℕ) (x y : Bool) :
    (512 * a + x.toNat) ^^^ (512 * b + y.toNat) =
    512 * (a ^^^ b) + (x ^^ y).toNat := by
  have sm (z : Bool) : z.toNat < 2 ^ 9 := lt_of_le_of_lt (Bool.toNat_le z) (by decide)
  change (2 ^ 9 * a + x.toNat) ^^^ (2 ^ 9 * b + y.toNat) = 2 ^ 9 * (a ^^^ b) + _
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ (sm x),
      Nat.testBit_two_pow_mul_add _ (sm y), Nat.testBit_two_pow_mul_add _ (sm _)]
  split
  · have ee : (x ^^ y).toNat = x.toNat ^^^ y.toNat := by cases x <;> cases y <;> rfl
    rw [ee, Nat.testBit_xor]
  · rw [Nat.testBit_xor]

private theorem corr (u v n : ℕ) (hn : n < 511) :
    (wide n u ^^^ wide n v) % 511 ≤ n ∧
    ∑ k ∈ Finset.range n, bitSign u k * bitSign v k =
      (n : ℤ) - 2 * (((wide n u ^^^ wide n v) % 511 : ℕ) : ℤ) := by
  induction n with
  | zero => simp [wide]
  | succ n ih =>
    obtain ⟨hb, he⟩ := ih (by omega)
    have hw (a : ℕ) : wide (n + 1) a = 512 * wide n a + (a.testBit n).toNat := rfl
    rw [hw, hw, xor_digit, Finset.sum_range_succ, he]
    have hm (x : Bool) :
        (512 * (wide n u ^^^ wide n v) + x.toNat) % 511 =
        (wide n u ^^^ wide n v) % 511 + x.toNat := by
      have := Bool.toNat_le x
      omega
    rw [hm]
    unfold bitSign
    cases u.testBit n <;> cases v.testBit n <;> norm_num <;> omega

private def rowBits (n t i : ℕ) : ℕ :=
  (t >>> (n * i)) &&& (Nat.pow 2 n - 1)

private def pairOK (n t i j : ℕ) : Bool :=
  let u := rowBits n t i
  let v := rowBits n t j
  (u.testBit j == v.testBit i) &&
    (Nat.beq i j || Nat.beq (2 * ((wide n u ^^^ wide n v) % 511)) n)

private def matrixOK (n t : ℕ) : Bool :=
  (List.range n).all fun i => (List.range n).all (pairOK n t i)

private theorem from_bits {n : ℕ} (hn : n < 511) (t : ℕ) (h : matrixOK n t = true) :
    SymmHadamard n := by
  let H : Matrix (Fin n) (Fin n) ℤ := fun i j => bitSign (rowBits n t i.val) j.val
  have good (i j : Fin n) : pairOK n t i.val j.val = true :=
    List.all_eq_true.mp (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
      j.val (List.mem_range.mpr j.isLt)
  refine ⟨H, Matrix.IsSymm.ext ?_, ?_, ?_⟩
  · intro i j
    have e := (Bool.and_eq_true _ _ |>.mp (good j i)).1
    simp only [beq_iff_eq] at e
    unfold H bitSign
    rw [e]
  · intro i j
    unfold H bitSign
    split <;> simp
  · intro i j hij
    have eq := good i j
    simp only [pairOK, Bool.and_eq_true, Bool.or_eq_true] at eq
    have hz := Nat.eq_of_beq_eq_true (eq.2.resolve_left (fun h => hij (Fin.ext (Nat.eq_of_beq_eq_true h))))
    let u := rowBits n t i.val
    let v := rowBits n t j.val
    change ∑ k : Fin n, bitSign u k.val * bitSign v k.val = 0
    rw [Fin.sum_univ_eq_sum_range (fun k => bitSign u k * bitSign v k), (corr u v n hn).2]
    change 2 * ((wide n u ^^^ wide n v) % 511) = n at hz
    omega


private def bits260 : ℕ := 2153576724325240185064189118241434696089850369707412409830491120450131429469706596246519052109103956153872883564399772490841774536046053473641366497251315009170261349104682530937172993634127610416039149296466143021235373785530361803486223129499683714094039350908188367395349690350058989684676966308095664558277516494346582215565130121815726003328053118143662614136701495684455807284397136180698573367724643687149116308609878413203654487006084691636581612093518350270047417422953843462939773855655385838293023555644426534629762243388659641020760648680863325209370048547473562498961158068481805866682260166951612370705577365744052621172656570873886546696359789960923789375414707864546103228108686958306927962443794699842231438826839669480305127560836969566695927627025446728716510500135920184318968277376126248266580211574169687149686859117193159857164840271763048971099063142108550257882624422649046756439011670413809583407742901822120815891042423406188153580733229980058862217374384239817122017038907114393882847435381328558945102766451670421369628503169491782629656986249921520946822272835922746534410302570111745258373927314695464269650475259262763287116685650188476282362108573228402560520195575897774674309568418953614095361567772793920591965135633336337349641141889571384712551241615005727954867857227142528776071581940220556198476422064140958157461417240293829969082837872901548584603338277538359998470697950345339432368825429156692278259381758747267042832351905724777125890605733999837505238511359363021205438024546495293469782094333611994059067028485391760851709669643339817756272421756389768060318164138655135228657205226300754555096119316143999216619624780881283658400286961719631892200485890301723733132263621540129323473450728708185560118526584812106878199157591072179189098288310959786346845689517122095377503556908298965804029738424541609165765807737971642000930636694482523174258515188960612839679731019588122563380831121817111448864331564802499179382784215109743487239868083212271921191017543910258116590344293222121727481257489347547097122091772831059094557086049015804204643937024247491553595747607505024792243598833375379396535391941965294325765472986597911095975991511172232025503099698777534338988434154129128618306447748968101523632658205422072150975877695669440870485378786466880759579378607840086482513661763647093731370562350988908375412535276315709332012362037539085295677441295457002107857995074530617622696425190412929330514000466363437172459558642279138392986106888474385881600129455290883026686336567314358499323369680005041159220237168905676760829196938278800615550945763690563587489791904418426201186872810676490039100890143447155227286849496394057818292682905298857985710105510621553260852864666090279628352309129774618416512000942852055119933890213926597342845869235947967919666139745756686393204812188684756779116370889009286687070616461443745841944334610583411581829217014474268671472360190020224310284867083634765926848976051185794386884651049054869326771192779871046781314655465252292294315931852446114093585138067571279181574677788639473458883746410917525760273665154946768410118685847672189620204595613115736013919305057441123850425046539364309817162657457679675781508869664757408626525731946943842680412013405231439943176776239226425145581004687932244493081507373467213998060915866278322569420095538869521687897934944866118508977554372108364380425517386701332183696865877954646217117333008513692016046928469576113104534237225025596065617551061656919974945069748400169433422384061519264250867204990809741218855948362298555684362421012012505983478832895990738156937216833709590103410888968516109815879318296549624325915747330018490811059023462519323711046549246668355942830158090795003751882378568111685092059031239733176019985076475444058632257275392567424030342884070518921533994216078189662457540361407745911085427329879750204240294130308606961188242211015683620437847806450659405156555929787440417574969983037042123328315705626289062140790809912246717061055439259896066421709267804664400634825801716567651266081144207913371211074871609302084705796912057709676574701168554696922261970921447803273686054229484304082534040064162530041814747912790121937316771951279668825822414928664150909101723391073802567455817016787390882795668484199297448041445807223414406494531214395947796483112746268828918734088189135489333081138183587197783898729778092356486529162815815628298109187157033791526036371822877907760178042786653313023597073058560063669319817585251928271336991180857284159624372305669467387182333345814658983748414952950881809455523283339134291605480477233022156166833063217383473102371081916332833468965666675905390258078474997243422996417214833561422429871423818429194085771882865655922693355654699327229533842464323829995646252657207948669226000781675270534671060950064704506140166133532415427637698057546993534398127911465081753894336397634236830085603842918030495707972440750549370697691998105814906846746247978576700338847618528860122985946415654250936832267275808764229766684205754281449803958087130449818348888600666902288710137654819680898062888817970668558823258217968725597127955171334537161808513120917246150771528756233109305041148764056406339277043750726021868335303399912467185592616644069841983087186243118870388693347447012518821015227145113561318294984342277338629210756038682700656759985625318148733042026739290460816281995322147732164198854520240652831271958626517105950549672700409352021786201489368619597183451573778780662369349118027285206628923464859173592808065839462832368748255955189874545859482022095626810152158298660036936499364897368515749357062250219887640006795128825925279330187833163312673059188726982926019586600279431009415901497838856295316518368122232174810729662987301283154524788995004965363648526662190557462005233230278787187728005272856644341860016090750593261247755954943321432371109099785385698341158164080881534965155734729675362479196376192285343792540903036013087844964032361316694522144145576336144517292912580274474741996115870384368956568129534653333769213190299683570666608366819128826740093755265176916773649813209921763653210462211833014191034025968768713872975446485672913506531901995502074334679068504552308236080222334915717607891822814814012762732234406614387876074914698242921959450531482485679970531351492366935321977437231249865429609120775363912832158646556266209430633392108102640854239980647247944820963889083739400589270424646810175541082755208890852572060802073658239784014013563521032750924572816976790275032302446265465623793372506050287767438061460570863964807694620637137265991303178517874308040913370724431637271412595869600000273735947695203168013619419444965300328538399330484049178052393458096585947590486828407677267357066360073720156017845813414021147174131495227611760317826490673927570241896319369065100986044308879724437294012532218386720298866493475402175440875682893732434213459772051284575318549628048821438556811648628805065992411197619369080883420790807229120784296120390572121771216671546650613834333208938118478696854348261876365137754889717069280583657426160804274972084658573407835161040783369447578888983622806304296645631534765831261645551598711688792318536458671299553081275355036141106641497502076646831770906903024819499516573206670097259173428673026127733293748104603661955996099272429091100798604274047699147762101447974916240780105851418800849095068870017862383548272845299300531256184222310607604570737137707566301244320579259263388834566882690015590748110943900945663596754586278250687162737095670093322946785637651327454154374549259968413272902830175610471555335814963129928634641914997039288367732768891872033888296788764134741896744419301695659765514835785669482077550839620653688966827695388110603802148660508256699234263776604081085940674599240335290197124386127127934191380483711775081137908194968713464709646566823276062737749131376124335892778391140268068888130761053411479419029578465098177122366598615962585083039420703481939007225232817431669674190607698469816553822016415922363822882710817674799632328051123840178963880634119511877406174111803442659383787140105828962388557914792996335102008110768782189723904775610318607176414676412276821081805145489236409631659898092606534933305464537573082717633156676544275746180353230771510685319925598725582688612473605133617682847910257162242727747316849051987322866204753459055018599690046255169849135626429487053648094089846359949410060565351332088979261637672536660153030864162050604554814000438000793987529804682991186298531274074302247027671903065150407017199357753097664743153695155636023169775412685000645107940858392772235563885026919506347548020966678750382749063104799239148751263597459327037101417832391546431243579970491169495797356511467294141666415006269348734985230723363323197714057900533876424778849343517873440017994722096440956602282672780086155080591837960714029228447251906836265607111117633024011170030557820238230325566562809838307918137029308893321791035214637762127319728280994775720156517951419488964227280198749937778175077708399793091329874241479008592445559611143226114520183153561639088229270136032393302469959644646889630943551937670409670759744912073430807141047491251123037070295488748961583841477423901406498032321770491062179465554005837703034870847304947901289572847698707721739520334656040350173131314242709843353544293241155613763806939934510125094529679544882995014992731161522760380220204229799664812323634131095891004100893491934968933147498982830089078293581587881583690524008407680884565771403850880417949322023154757426121020080797587919871489867424733388646841642355255955850324900573899389924517504057369220095870265150210151092577314351424928334315622222177414957736636061756917670655759878986565480968476508662191331765912764284501786361695156215010667945328214636474254354968757544024242772666326928663476452519957204223919317710753264538445060378077710005435869662404384607789608564887263315953749098454836748347095653145682871842974259806705259148196246142820469230790570615213327906869074146348586898684836935127265413662280769217909052340565695462518278699985433008932050345026286318368641858608010704367166195824454409674218827871241434047088221513743414590276848803246928751093257588693576685728240172236869186651009737576846274642310248111120633150373234517404603453586829621462951451945092147012083977085962020382037093758346086055331345438714477919091637917782537819799499450160040892509748209621158834279261341444821242457669478195441310483162989491544393680705455180668199960599657524367920570147569649073273174704756541071826584035318212469736485540261620765700838611301850382829104310489831632461367343598368159827359186175272760471216678930018773440482307575500141109480117470931052089302717547306082271834487758951595566538100608152709561486188200672481290640932574163222967807481381281240242631116263126056607595100977867207146978167479101179002320396930797462381214138597232021497317709644738465577708273155493709387591814927622486495035511753000752839734595676447266691531837017862442569191914370430767414374986458581070936713558384024308381751133554381356574520782241673291465466338356480947217860215195862855311436362179394272691038881630701365247372117356708805385674271090121174583385121961292194910749463564988128072999210249777911834756473605806484994656070607034102088382471698836903429856121380251918611459338139721467328332116843856143353561089235116444841716719023738901749563980007400756771501563217772397812461408570892967944340736171059727988735806982792144424696258521016874180640550102340040928420176340780855324562018959938785164843956342432035126451323859336641377963127477913500403682187118105222992688876436152201904812114685215865155545487869928877360973626256638043285693085235746147417887258392806961461933751335229293706582254978017455501400680939956954207980660730901079296902209431214305881804794064944871191244676191971881446418060590621026611898135110420271076279703430769971266814514802199676732350813765133956492817040263022721108470344705129570157612662294584644203751991720698003461909178446181117363316395779499138683118142957383376320268000279891577236478337796107342117550494829534624517236667643408361130974400595685071025407397872515140341089180710561260804423289537877008798938358500363522626577184540282480503388568674020461156466129742629722153594265638642248351897211189622462107749852439978928153398130159131988258343624533784527920582190201343262081921061792313938686831263849212030892782664505330938190823383027775075822215067971500212419157405179145080273518781055110025922742807415253501794841989368375126949858463676861680580930409086741227257232605998126612351323610591922052869966292798646321711660501656318177072212520257876373762943528970200635346983539603508566002930975717192819458576281384581224338289963253449141529697293030949085630815523195876348041066624131389911642378108636118863449086546707855443523508759289951804840318487713967624918232359666480303776530279240645732892448096978436480870281478335631950806247356133375470156226335661451747121477620510923899874027450923855404761030562326517270547163527178145284781421304378016238049615997636972133963871826756513741244683232401199150358740932222673998891711970999049399631577565950951182065444740698608649467202190132824526101668271361541998876707346842175987135581981335966742151699015304039973602176867681941276047848312001683089090094434020259001831844617733544702345620451921456602765596059421762823414878972256889244129072762217914510469002793145653191332976377311705894149288844891649005500025157848671616526252691218188944410514275401671048388401244927704310811332632012656395511514520839556619217042735606689782522986584386123259028018765800480286499566637731064012352321073676007391081664124090775405755359150715940195549570260879482724017275240742152997647750836669655837498813422201865193995719076830734383782666347493953477704941700284626831798591919565915442462276675128881787488395403950269148020364883496243553918269745091284381585576430403727833360811903215963498830816811750580536652965916960902742883356914744144797031165499620675395092584708540042992363374632434207843645027517269774251573069508836369199676116049460194072473092989487161584322968017227604914540525660398441019127129263865119923360865089783518004790564135268251012899997728838898996972097785552619848773724339903423364522673842785763811287973078486048772400517181118940349258893938369735360746563335608376211621502612207901815798150828858644870365622681561553523811053282140592806477114167504475741388312606048771597615766421117801080923879964408738545265793378855816729193517786545847109660573517025034576729483546305823733876789231886536495376713399838979596129999958235185739093185994556289101276948050385724288206420546051468897376912283953308749975635234775128335265530739672430987093426135772028077130931717453071934928800100115103845311271203678132161397343507103203745946155953875130756852680350414170070454047461913187964544492218344188788715445608599338235061261369728106747777841829763002417151103354714184712502018808939208221834381225879898715090866562721315909497245508302031402423062907299244921252325717173465651295999193800823138567971558460197043986098637132290323254530951352091290730110870717496988902924478477202842850805028470071378100432605336575923643691772010371973977138813617052217633851887578800885716729869133379531140253904820708581772686287178997992818094952921008904132633182124160052301190227623629756686926177273418373836766983026380278244572391935929081478958309123008886026184856398610516560809715897580689283725000490157695072250156326232162168053349605682054267398275966392047506074049253569816906119338874339044418991358497601283682668862753518461182573570750485242630214332223959019136269381832861066303380006027344117528436537256916650613119310934508281786839013233403923677808875000820248366566102607187833176328134725787215316155295741711139830339088865835046289102794731772783845460084039147079422148180161413926821653941392581713002584850200504232834094049824130810324189756594344953769502293873176821400105065406684296152469887238687742686336731673399008659129400160225259573808756329354952490346319046864976056336253390420709796781477078597718279038318333142011958080796111377455419912530758687915922714149286657541247559322982653035370728850449573891154001262400754112764166998334541565773570573131446442202241736822351419226582407719019553344847579566239179260397976929662982973655600261204639381329412432482751665342426075471220181981373400823112533117613207530525679611775086059946084872400263377941433244540352645034525564365944426069706512813207218822640725502924804435124156169433371582387881894342407483750100099706012251117888363968493873939962038942426131691352937212084714527352741269447699746776646759483108369560031755989295602392942035190867765706410545579401622970462151108856039881294610281554239866455610488439128891312916211646637489369424744037288644108191943152578881257687573593741289852856283669500321618644762993598359267108318602675931460752423665423907972389360953085439990473104985495211176010488035792128302571170360110365103758676399079337048921364278040301335498674779054983227294562476629510407645638271222134781467619038886657204111948326788779815128259536066310282245507338319696895180731801384206793649586580909109851810194953554813486645097133085644307689444799372833456461437973620664701987127355687170076734979501740843535967953043427376217537012048197380781643213286308409002075726002004519095175810963067334803981755983758304677197507433793043621801583316458452791549682023744290857903818590863962817387770587639999210265848294401346722694038588418622606128371678226518872125290303719032382920440466797628691256611288885233735607364031312234488370846649963567250570362666705233919565200196412972933695039979973154675915068523257939957420087067540727263061608504188831339953222032132924052628583375040106559557358030523799178071203100557131634537357329222025183287058350121225314070623510645175789055462347871286440068294529127542047976318704747855027466761137433920261523241799570176445243222805783034945434684036884142235822245041095022450921838225424566333312241060017939873895549271292835283947057011472863275218515549416401462973918998625247896883725272944510131858493491502030349835515134762285480351354715726843717243280240165104150811699924686210605086541165903256556667058036730058005202997734300303534781138298009382391069745744864793133918662485123264855378406142893270185598465568409419559330806086192047911541814532689287137882499241757088103563064192999367957835257605856970915241144903702973106695737646759841129698647018599980473509568827345979137595913669308821031280934386587864425863446780163077085218153967357756626758506726179126751950433614438237424220833639484610871513059183041955499051774015424945662014027287559118537720389511986981332795213611230991678430485671484422498605967544693404484259251633038087179470316457919332182549638401857923018605826721750455024375748320729771436544491625380450895931683862284180398162384885299729185455569266907133801580602587833051768491245506295495068814111611582310000824574283898192617171793623122436201587864204214054643629436628399285559434204472085132022212583306732119881885297270744030263546230481895346061735687267495873742084632398791017217902618550231065484798492255246995471315391966154916852168148692905472125976237719862155853560088664775080035193063960075357736884971623496595114006926632821149718545205842133794537368434084142185650832804536398993865514609607453257061296873187337759959625681610998351405516651108610694862684779538670384743304761570514900829360674308804234680609597132228353149861570308159981994802493409877852979646750948404986453664155102885703067978694618912086230706816106619793914760431967852759180065323050003206360831130136876268258311732129514636378766502041894518898511723064585226210093480102988420771336576583250814320660514951818133902369032997900389278764516755360389001410525089970342266102788019802311801341868750051307826680609322985647109295523913035469284171269918340610969346952814694363629638099547657842427693036957970139297604040396546511722850437804690824017332676067997055791670560065639967435246551577011989629262369045876231651185400199073983936905083587328050768704559514650645100494862

set_option maxHeartbeats 9600000 in
private theorem had_260 : SymmHadamard 260 :=
  from_bits (by decide) bits260 (by decide +kernel)

private def bits284 : ℕ := 1343684993279042787213805964042044213085537390264025280225556343631496585276033876908442840273405487585527224872635398117468740207112329543786131169968003147329806448423785064694546601249846031169824078495199507469522692395632935079822212339463182567923552702670208256585218315387022523717791659282777618603379262483818206547447773631642697115281868393800330837503877597982376634321595308945798891349585693508208950719049580392523347185713798135964290873043826102199150697072348043909383810341206505161017011747660596473613976198829809707689280797450903074201321133712589840011985035862277296453911073218235573064673079869298695664524219405120321581521226757840340432074715519390106896988905001813420631805932241232125566380009862575990637309673001411938376741610170940869735428457875746276119944254638012849341438616178404824413020352532115825032330514427409822459270557586179058150642368348570376871802170393792272995136894257446968613421449952219718486956903539123772308950101863355845874716974904040092967913783146903332348338911028486071963852678640735917846518124546225807615432586645867503188318217915388061151675062249548678465096770255990035934969933615975729116219759168746948002916688797688041474545764540018933814027557334395474047372183341009322294060979472739613831070345069370290535785785639518352039192603028377557877583804257560236738673660605134151516368586828918307438123314138945519757395090992906729565391131867429217193878752904270193023732572971521232895387838098603629886161007383574060318067223928714113019823583333964392879253236930710421772581588405498103978467339468813112341277374566774688930421516862441443877579673991525637991261126327758655776930650783694006313768185790104629623601562762797042048418332168110963319610245763740747062303508796903015884407744100359279477363761452835845894280788586576385170172861447298467769790703223772045701186615750893946370535360099403786852026219702662834094500842349240449874261658194962185572886811482618115923349105637387336852837770390386964165176182830164397225356248897096062471023620677469712280937585985573826275792235320908156769869238505566354131519909729880365788888687356501725833484939698638032609146653916093222397807983380032191360000475037370374717829565258985303463622304543222965886632351882350078881428538609256686076873805218051881378722261885332867765868955195520114754431115984893453449334692275347162650847874944723093176534228481463973571066580169749574884824276812735854055387760059954254539095521311335138913973706412239083302981730449828885435996733498585241220961988079179418176022781988299300924391804907893340888615096550272965631653184183328170312738340916702935099709716094304424532870205587275631332172160431309984724399587462252054947083083291164228792504218241859425903459785128647932085153403857422231888907554835999434453368967367119546071633202741793779156258379263496305943700188392259548226827501296838442464997750691788157812590986986990048134248324252819544695635406475600580930576534723778387380185591885804700801910960593330299933242858823254011806664168636301423158034393505156148034918169822925357121066851145889973893578323017926356643840947959634541124045388115456271024230601776807975257187389431082487831417527571259493131901548277916925903621370912113011394535675066943586019563746511420560760164231658563363830399139239307761089874084775344339929980252788079627177288798999507857152289244898961191388172320051639527115681752498089201323829156316936432755088629901413337645034461016215728661188580135558247692860796351120638212901129760447251019649110076986920119947049859216648695686851155128544865681155651526109795074831213463206186869965841168887372455971822123697852501536493867992134580199778953526856200789643443227201350324098228668119872531067037421228011243444151355898849919428029139356778720999808755649392375436140674545155952695381203725200011656090978129322217891281294812658535903872255990736392323164675779827202809141819758880936207517421803493334500850429888103203203368193182930451764012039732192908807036630931789431021324928801867425297723563322571961006942940617902210756547801177867612764775416928971195069621846886155077901276606049510813392243564249380527256740222754559492077400886236280620698761466741111672521151186039062740313619610240077270543787574465427534573329794065731074054027414838194753025475863353252682078581898620176337167232044344306180511100019259215899444485914235606535763654923567824761804445329897954283290128359811226978661094586102944907814014019256269197305894251216257345514861552650144991474447043212096245733464280983631008258292508055269666237458856286072282075631847080863251474977263738267227970199256014925834602091463031664856337459020726935598972923005211626595905734100834716107148975317214516124946121816835779567985290618077061662338984565166004857223746817663376923510359591440866189570789970907268816493042596666573235963132026911928533222816554326295604951449671422530475591615997363207294536182545214463980252265329687485897027973480818563248465350981125418616659591180643523827050667387242352470948150050152478750712996009170404832783145163717834671476276990019697206204617337650993435351509150334555608568286324839579465535256331399062264570285803458502152752302784443222808008049362842948142547844444398099325273104871722448482624982559551961763189272715884072383070666695813737627597993470314653470049189432198026034661775531218477626433699397886558598635472629661520734264090061857660702506665140008640484861332995740957927501116423291224454351510032035189334582500339631831019613133386793819352897354599121425323678630404291474541408086429189281655183873380427724980020451560149698227950658547091686291224721514828206624127967579413598576579246855196146789739735480158257331979768939152181193716353338626190569906713852133646849221930327406878045654731529613109983209085280312443243306184769840487191981410084451426802859010525621518449082414975529363395223090366894739349629892505891290607778948127761071785603583239545284263356405973136462823953494842832064852703545700171862774604865649537844533021484479714366125317984749849057982473264762641944947625373736941163388394351944866114101088584331160883383522849006472410727546624500246258000974740973829284950524229100677121048966976551129999460652452170949655494826044867320459046361755683333556514479047382455341190345727384856085403849334494529287941993509380376289757577292076850644483137076685729198178777747623493680918410775734655165338252021579066103966010457910879210651962198587280085626069635444151015403070522514318879718493020596341560124415184130438548991820506217222771271367892128075724167661466516887335559978248377073819004365339568899211268739102182126971951990996101038609018153378586872740309068218603420014484847543709485003925075066838768823622865107561613762705164669985153490802212875894399233881529232474112357213311087366542672295607896729067912146207459523674615007361041276572649194282043829967706982273705023297828321512813704215806988791351125942832589750958971113898364498199729755352010702251113157402637296914596072475456299759363069933676641323903452330267707958726087966625452404683365137807249587967436747070759203143025528040046617334808387359042633519423573297208226006228494165661031874732799565173744283789201238199273976060158735156599264186526069610105908937852459076430216468258351895543174014134987136044793499611629665797527394535955578600205983273521246467478790740764606656446368749620046854222035845842073693074456146842149109206990820773909624462583178638922279603009485738548901391672557513436749271258046976479613364806639785666182629778326591414892950166559185820582425846649973613782736970540626917224279393624080471662286911080985146704963312317872923738707269330275807080782832447333852239577816804901335921079953483553020864146304455216087166398950186228224158768815556486079339438977981136897187920714085847354359488635331787245041345430331036201756346308604093778920373186275498391439441509355652452564347786298356592883035619232138264094151035615965127506168690138418294933063916494879887593768068821625436444952577702978080178555313534656512128329325657643231250785762392111043947121476969268222939882818979987937414943454099593198082928302010673909513277287748134356103479680216042482563135136266269352725543782884422467776966608480651675868719406178185318606391511982712278579750973782764049695355885645444928142783914479740938541533494073586059503557755419857583826824786504226797322135318871197022443840357963255935183198657313777363776439691431908655625723719494332598877631064698094247845512563244721966141959244697953889839716009280881595396701176696873135238945226002431714861737494663581160209738762513916673761385484003260033895049721007636819028932988452125685545897784657893128763463565263593220031719376908763908948113028422069640623215100957216533030058074249765605369256567213943395476709118833589751195671249345232447125656648024647555801197170964668531069708161234904190991934660599063029327618896135589267607132774449522598679804760280863145894180796496164704717864417881152280162784458294510880341475086095472932428981818092746419445721785447344699623266891155835332767957349006577666472663423238257960507026186350987424809163358252699362270167226402099961690788246205171645888708137324983432551195641943236339003958370060071203726477281993437942105719227670586167754090345607450015171221483923309815249677005487706189948324123728726687271328799001062521791853166464203666866200150914041536325351625147803438231525702428144391775595275344296157726081655588337388042357463183789679740973092870805466147675040781200448987988001138068102427299652711996191258253686429411353279143812667347245155585974903431915201039995364991773208787588401537881168597826948505885876843791844731702550563344558016964635473104775329735668972627647216327199039871183668056523659423780467778217580297267431613580250743059386642925159437310115419894673888620540120948644815727113622164532387003691368086960569979648430182882413888492005427911187540953256293379492461765325530029469638646783087347379346096624979104860844780169517477775779003922114166869520188498853986388705078833680067974699760193841067335539116806538142955160552790408435404902244932628608403147976769092793188485290973605265010454988261906174864774516290673810410543177092457344252134886369351653185499224956228368039495396553575069886692882782650354039555386523541932367231165082930902862243640664200611652585309895729717713845948082281018965482404922980314575949420161417147841313300463900028037769562022301021801389651943674057867978242600269324148703873927209051247746759767070024447875189032842377476458516585573227980651141700872319797306475990993840971419008171606820992058410022616586208577595806814958965594663724362603337107263603808496403447138085112079326148276578066384105028908016490536475740875286638959826817224249519860270200071675754783248052290333473121528349417940527528781633562886018326226941351274851450593903356169196185036675321306515951571013051846845693428401023337900821495283452128050302364000073178719534212495619896024099409860592428835986820784448627392504164717584500916302817470797156786634015569650348735138768562169181769089706295796328800946791455784301105288671800574583088201068390803012590261968364142547294796572053033139298516200081845285993434454818729373311887403134314843224178412744408304611274113136887973828353227035803144480169046436437850491143029025484690192710180510099472441608418323630552483827759804613743719077716322669499896454549709642282021527174801661044135202189005757135032115408450288067143068387791067359769075281148614564029483146696833617000145825578700681036592708868287157472722382302884807548176477571402459808112643331036378447000769068617651804331502348507681375769124566383042253118436854799857787238093157298941714396315693409159890202261664936395318369417513209338002425147300882040325176628416907896706956544393794854092445921981195382097976741352034507678389684197871581485599012856104809897836922071383895509310341159625968280835453165484463465286930066551233016490617798374667411720036134246950275112456088209468577832189662393233451813210794354982878468273442917142715798725431984001529248503034662884646375830722852165746770313039275999969992439485410553383750378420235785966525104098461875838083056627953965614137865247743013372396105752402433582747971452842315722375485744250319630806051958395633838884115228526260558421942742428412489758414714538552795258474683373967928817706247842981760830582153887595879360428459558027917894485280659506910116719636952634124663893902820049799403058945822255926087823522152352489824162384608725831294249824993432472421144888694054607991093193231938512618763182106923207988598573969465661058363713895591629776857774460390108329403011605701450176031695041479104296859166525812557956197201323507594593168015181926327468663622886351545937797741230047786992528082652899755366256635612384964934841188747820069841421877689641991532032938421018223562584074077214282162056465932434864062146799010728095478479124386122465397390305946830227785451410991075967986626432887321030544364654411470407681165321714333009021623227061812755509686674435841450763383033491693445828579035481801403998507623427208342696090571439240310376398128843304442452199101491861675413423632315262422002237717529179595659267367805334858611267970845782197854437302743299977599416847423546227570690999029263965467634097010366180528131927924516281258751299987500604053697398339359704092478369191274118233294705279449410470423527776186782181771274008116676642756881354924528972048791260818162871279609578011447514299843364566057335283776988401726914531884363410546178380669784751810910151775466185075768627424565019246685686007047812982995445538762559454619315460909279726049378134434878442286222641667785333500384976004004853340307291959826415432126073053804722825635498311468504128036538001768584522086463683666685672784120587904419492471477977800246259317558628032703231736153658595529772186091406992661065820008178545815319170373129116993289675385387640694530926117156284883032221397539699144106665392267931521503950168707324251661713365600801199591564644224294997028849227962262507998388970011521737540146067618384689811002859368551439959984981872281479059039096647343268209317746526867847580508809406163059469200027695410958920649190349715912270090180815882520883375884265291789910254861292543390010772553250000611582738472196216856252346593601522139769916715928169041414529621566620721194980779741942613044600991720033763071780832636897476315976499403947329458306451591112146956794968539531864284946866146983303927466861644494586315820536673512145687233452986919489657435896678426042909083202143752004419589385356252100300872740457923386629293288757361452100147300770722961856911293361148744893512462287492451538488754817473315645025996507609574014757542858110194922337977613693664154502062128835452080535818726242801692284730907446453218765267899404154962724686031269563461740303621848292424708295153594102255489142443169914128301273248680387647097471880943636437109600454801902144912645150748119624165927513449632227726586637493607120450238786169999654567506312777671919804270043280738028675631696832486339637445141017068356870479943672984005952556571530811375881210650367024854049353445993924777626019829902527642716869002521433446685121377661510220921325001212314760590688955642850451351266617939659631911197134904742382903731346326983289583353907590930507149989315520120505874146210958927260635830787880798985086474592844874528641919129888145638502044433848382361122304100836050642585965789699635357378138959697548271207733582649262344174108629083329020688277801542844080698124163104635762003558906586452919564653605240787420764604183416340792204672754398135538781173629434782353981940923451361266370134315195895650743227934574299358842798021769690686089798723153095565769842339435664604134467056898639353610874234646007283184281409989687115310937117322915471474645519564372471685735665775562704560299759722670683903023115916329262906425807708034930763511910753126411874870097391280387172727691054726221447827670901703067833012468583026983423477177621976229921658082180851480640708651330901087994863698711857205356576202141717675649789258302558466911378387642624614044764525210934908850107999769604783982310843475858588281118982373544287858516044164558618127767715273228542941613614329177640100278332632648597410552857557782504518227208281684240944190410263554822376849341338362403795803353156381928935551832560450953155025335844092008352926464904532138878789813809077583531409524695722220373553461826972724918339533642270858248543563993310360553238356796634212428246328127551269775749519857522647600522803347367729909335350626402983855583276379517916746849601083374824751976270611389875603277701939000736816412598702612740826228069959983498546696497580800371344556792058780637603438827570601823012057927621005285129620634683083475823449045816959759849420476655830515429039869091435417233686214291595673629611166453707739126232345302385049463954459688024584974327542869246448140386381503922670269936639527329895364885161450092114957212812990497446591520467081522244649214035658981767511858304416328375854546357554193067431659236607093824247771486008788408088894767715470669604522967723906934929198085861584186074628244541393556170785467447057155588750677321336639690064255493107495666706421809938768886314310505493295259533631020951035381110005428143538241954497036129951635373524775054554227109466561775622388703253688138147017059064271491474927714572329998606159691490366746881422639869435346894627007033416420908321586737168108121900496322682399140624793777401030251775997347381444299764874388254552031838836949439664011674484513189128558003164050496564808308982278059558454432364628066768327755487930830717388905180285621380371682926352250259890120401147186999978498981195465100602422808853259439766233871387787316825821550490470224662345387479211757586287687764622329152173214890376472418234439032291857045395376322945655275667255425523029110314811623012029153901981729753798140654042096519963501821854141934593055081730500521790882674392232192398497249737521408387154886245693661983765737557520245238801408900269647114399391347077102270227899961978325491504454429692223092303820388382312052008514571954656057251491184485422945284115802331196648138217209874021143611862387910222021888574387863228594217126225290893068791536081353322623201791618333855285619835785223942443551105606410192280315360429791818647360189394815136099106767287247578315457041133756585470314029354474536772449109211199957006697485243117560418722265205457684389319880200957169025835746722098528844340546628676294446550788615772743561644358471285809406314370547295307633340278098877548839393725550916741369362495711890138640990017785184929013039033416225412019476099289452379417626581429785229580400000069126196717099281978910357793717714734690004208920720956809505562539807002883556150563448433598085664898306879119983879501021620138418463294175887806875281237067154546008082373813069450795789682588757521624349851955987886389123665616040844798623835743578225086822577547436193961101174788421404764573425146300349169151677452833627791313846268830662520771265185307312258208286118798442641735104051909246101517998559787037771186048734074620625605321036465996863294787857713478016138809754585353848283653774271416177611976146815603675604997122367788321089658641424246075974783923829893314224905778639657973178560563682786274080738134992610674712030294510352029698564929332100036118983697921871192369606441218410527927083977811757217380318293767357752722598393636461233088769798381640958748826888820721806683342839691190657125427406538949837350084648595017292972130426278579803746829107995308110841906337069277375797831776015413455133339033133273251842557859701077481432428817185728179310198044646770314940486517009771212613258745726930159166775486846965603688703640317217057617212402340351556091824858380390602125346109439476845396051629835802516728367821024034508018426231597440157133155975860305270619287137924151858850963643553676598460169457266782758484318572448178425920662977102190355840277032753535187146315455258767038607616305681877530704081677079924456971629082995735120064121891121226768629515345380114351442620810913078784860950180231304626624072268301824536192659015798136153679411008803120491794779111730256591148017805157081663848839689390342718755360285670957676908783889379486942153746550903229095475341014604939054967370335527845179700794433971740620962277820174521365291521474836739150816546004008248710462393944083570239856959346111092925499634325510604225510065071157844410465592388351631117315495386387787597458441909368533185518351972399297912993531405171733104058640100571787354205655774679501443165332366877869218416384899170581147822447860829506809902633021753791686251424206715667501870164411328557254031192626116221581170591059039212016547385842024156844040072641618184000772614357524069566718574174623720785658760581132871110903346335424560692502982265651303326291965586433708635926683335567063768921501053338273854559685324272758187023440985716440070284122822691763112386154662491007345673128942136789475151656890176845715699701484576518606764680513351923905584597692927365206874469479740116857585406095971006597577553710003963063584465761182166404419213958993566259099774962939994555380789271878541559107705577401125791664818134385542900689290523011863748026654502490267566150637577972596576598110316373850348410185329083981365400447409879480609431424615249906698914660316021299295086712965191089486048673668284312769668972664126141621869631150616608297755817553046218189800676285677730976354630305904654237513396493890440847080841839020158850614791130920824099234910572051947647624325342743496251472163152371018155196693867104571013946052480878784003091297339099768142027565113693301811307571916304076845988569397247328004143717024830168623964679841643303288406344594823068175810588680692365338018502772750380610152277311926874270617223564940223383297394246633393628424444963748052372129065411881021446611810301916621069089256944302089961999694011094272205499781198673212582375089188286522200783964580193698744513863331161553855195980953560296518976627189767761517419271398870751471306401263588561713442580277415415271809119186628786069688583759259724847279405723428828968844912751982214533373566681806375172586578585299647927498113364348420144239382583825120047076814003538545307787416871593924329861636844900006362187296424241822020307295474576321959042161317913513146506813050685826705153010078958358340865003207175236145501487934440998260846380628329491137799202093539702853834967436052399376099259699205388399205871449244017577877469261706772349506738560346354246230752875808309164988084231660248893128101862971948216572803084051209609116579135898128748526708399787494356608646755337700740673661845281057322651568019634623663301203355068629800935230086008269254061596552074548413396709535675076408229409325454270413057740119821940603619964909970963292292516028565751992697744352079229587656313442849609788597385341927697658777292197914706992672144339140200645274330586648955260409872094158737977890826311982359313096471449911262352385823286128199824359557003774479699584523249583637962262367885580206641607648287599096476014171389393599810046603806835871048983910633039575988203786234238216446977406717316568793964348832701841115240186604403971596540152523874538782208372895607379496249047387711862244927252149060647491683843361705450082853634635079640774347483411306226700484466000472006858640475754363229730698898603631217436715520327499954054241161161062427544163336833193843456036839824119139018016644110656217824736762085298326614009205662754155506318353217984099036760018028766758479078852185727561058623249407455005002330747632533150234332379219872730291851675600223469468695863216717621096002771413253796076497100383532145111548872110138951131830475865402844560313861371318574147185672911831815460394056007761337140842225300808637583278761863057065850763688136013294207249135108007803933477979462561081996144607729408159616609650038251035052666184440058183182417208664022546407963718605564313094586368

set_option maxHeartbeats 9600000 in
private theorem had_284 : SymmHadamard 284 :=
  from_bits (by decide) bits284 (by decide +kernel)

/- Section 5. The remaining orders by Propus triples and doubling. -/

private theorem had_44 : SymmHadamard 44 :=
  symmHadamard_of_propus (v := 11) 1266 1112 1018 (by decide +kernel)

private theorem had_68 : SymmHadamard 68 :=
  symmHadamard_of_propus (v := 17) 120750 42179 6652 (by decide +kernel)

private theorem had_88 : SymmHadamard 88 :=
  symmHadamard_double had_44

private theorem had_92 : SymmHadamard 92 :=
  symmHadamard_of_propus (v := 23) 3286093 2371829 120908 (by decide +kernel)

private theorem had_116 : SymmHadamard 116 :=
  symmHadamard_of_propus (v := 29) 155312293 72771528 281186843 (by decide +kernel)

private theorem had_132 : SymmHadamard 132 :=
  symmHadamard_of_propus (v := 33) 7049072791 4388189774 4565166130 (by decide +kernel)

private theorem had_136 : SymmHadamard 136 :=
  symmHadamard_double had_68

private theorem had_140 : SymmHadamard 140 :=
  symmHadamard_of_propus (v := 35) 24009281178 30871014085 6249677851 (by decide +kernel)

private theorem had_156 : SymmHadamard 156 :=
  symmHadamard_of_propus (v := 39) 231325842349 165846453128 547300209324 (by decide +kernel)

private theorem had_172 : SymmHadamard 172 :=
  symmHadamard_of_propus (v := 43) 2773233490453 340046328844 1430282282008 (by decide +kernel)

private theorem had_176 : SymmHadamard 176 :=
  symmHadamard_double had_88

private theorem had_184 : SymmHadamard 184 :=
  symmHadamard_double had_92

private theorem had_188 : SymmHadamard 188 :=
  symmHadamard_of_propus (v := 47) 108899495891142 75579949344415 48955590218759 (by decide +kernel)

private theorem had_212 : SymmHadamard 212 :=
  symmHadamard_of_propus (v := 53) 5658852726101515 6564213856406031 4065682484665442 (by decide +kernel)

private theorem had_232 : SymmHadamard 232 :=
  symmHadamard_double had_116

private theorem had_236 : SymmHadamard 236 :=
  symmHadamard_of_propus (v := 59) 381496322813963562 344545146234845067 135671497544679865 (by decide +kernel)

private theorem had_264 : SymmHadamard 264 :=
  symmHadamard_double had_132

private theorem had_268 : SymmHadamard 268 :=
  symmHadamard_of_propus (v := 67) 80784808594132142178 135830410670804924053 61234474366642895648 (by decide +kernel)

private theorem had_272 : SymmHadamard 272 :=
  symmHadamard_double had_136

private theorem had_280 : SymmHadamard 280 :=
  symmHadamard_double had_140

private theorem had_292 : SymmHadamard 292 :=
  symmHadamard_of_propus (v := 73) 1630546234518666778728 7212549808030225941016 2826045978093264577923 (by decide +kernel)

/- Section 6. Every admissible n uses one of those orders. -/

private def pp1Mod4 : List (ℕ × ℕ) :=
  [(5, 1), (3, 2), (13, 1), (17, 1), (5, 2), (29, 1), (37, 1), (41, 1), (7, 2), (53, 1),
   (61, 1), (73, 1), (3, 4), (89, 1), (97, 1), (101, 1), (109, 1), (113, 1), (11, 2),
   (5, 3), (137, 1), (149, 1), (157, 1), (13, 2), (173, 1), (181, 1), (193, 1), (197, 1),
   (229, 1), (233, 1), (241, 1), (257, 1), (269, 1), (277, 1), (281, 1), (17, 2), (293, 1)]

private theorem pp1Mod4_valid :
    ∀ pe ∈ pp1Mod4, pe.1.Prime ∧ 1 ≤ pe.2 ∧ pe.1 ^ pe.2 % 4 = 1 := by
  decide +kernel

private def survivingList : List ℕ :=
  [43, 67, 87, 91, 115, 131, 135, 139, 155, 171, 175, 183, 187, 211, 231, 235, 259, 263, 267, 271, 279, 283, 291]

private def isCovered (n : ℕ) : Bool :=
  survivingList.elem n ||
  (List.range 10).any (fun k => n ≤ 2 ^ k && 2 ^ k ≤ n + 3) ||
  (List.range 9).any (fun a0 =>
    let a := a0 + 1
    pp1Mod4.any (fun pe =>
      let m := 2 ^ a * (pe.1 ^ pe.2 + 1)
      n ≤ m && m ≤ n + 3))

private theorem all_n_covered :
    ∀ n : Fin 301, n.val % 4 = 3 → isCovered n.val = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem main_proof : OMA.R_arxiv_2307_09736_R1_H1_R1_H2_R1.H1 := by
  intro n _ hle hmod4 hpow2 hpaley
  have hcov := all_n_covered ⟨n, by omega⟩ hmod4
  unfold isCovered at hcov
  simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, Bool.and_eq_true] at hcov
  rcases hcov with (hsurv | ⟨k, _, hk1, hk2⟩) | ⟨a0, _, pe, hpe, hm1, hm2⟩
  · simp only [survivingList, List.mem_cons, List.not_mem_nil, or_false] at hsurv
    rcases hsurv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_of_symmHadamard (by omega) (by omega) had_44
    · exact exists_of_symmHadamard (by omega) (by omega) had_68
    · exact exists_of_symmHadamard (by omega) (by omega) had_88
    · exact exists_of_symmHadamard (by omega) (by omega) had_92
    · exact exists_of_symmHadamard (by omega) (by omega) had_116
    · exact exists_of_symmHadamard (by omega) (by omega) had_132
    · exact exists_of_symmHadamard (by omega) (by omega) had_136
    · exact exists_of_symmHadamard (by omega) (by omega) had_140
    · exact exists_of_symmHadamard (by omega) (by omega) had_156
    · exact exists_of_symmHadamard (by omega) (by omega) had_172
    · exact exists_of_symmHadamard (by omega) (by omega) had_176
    · exact exists_of_symmHadamard (by omega) (by omega) had_184
    · exact exists_of_symmHadamard (by omega) (by omega) had_188
    · exact exists_of_symmHadamard (by omega) (by omega) had_212
    · exact exists_of_symmHadamard (by omega) (by omega) had_232
    · exact exists_of_symmHadamard (by omega) (by omega) had_236
    · exact exists_of_symmHadamard (by omega) (by omega) had_260
    · exact exists_of_symmHadamard (by omega) (by omega) had_264
    · exact exists_of_symmHadamard (by omega) (by omega) had_268
    · exact exists_of_symmHadamard (by omega) (by omega) had_272
    · exact exists_of_symmHadamard (by omega) (by omega) had_280
    · exact exists_of_symmHadamard (by omega) (by omega) had_284
    · exact exists_of_symmHadamard (by omega) (by omega) had_292
  · exact absurd (hpow2 k hk1) (by omega)
  · obtain ⟨hp, he, hpm⟩ := pp1Mod4_valid pe hpe
    exact absurd ⟨a0 + 1, pe.1, pe.2, by omega, hp, he, hpm, hm1, hm2⟩ hpaley

end OMA.P_arxiv_2307_09736_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2307_09736_R1_H1_R1_H2_R1.H1 :=
  OMA.P_arxiv_2307_09736_R1_H1_R1_H2_R1_H1.main_proof
