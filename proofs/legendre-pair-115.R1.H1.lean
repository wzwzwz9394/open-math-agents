import OMAReductions.R_legendre_pair_115_R1

/-!
# Proof of legendre-pair-115.R1.H1

Credit: @ordinarybob

Proves two elementary properties of periodic autocorrelation for binary sequences:
1. Symmetry `paf a (n - s) = paf a s` for `0 < s < n` via the cyclic shift bijection on `Fin n`.
2. For any binary Legendre pair `(a, b)` of length 115, the row-sum identity
   `sum_s paf a s = (sum_i a i)^2` gives `(sum a)^2 + (sum b)^2 = 230 - 2 * 114 = 2`,
   forcing both sums to lie in `{-1, 1}`.
-/

namespace OMA.P_legendre_pair_115_R1_H1

open OMA.S_legendre_pair_115

private def shiftEquiv (n s : ℕ) (hs : s ≤ n) : Fin n ≃ Fin n where
  toFun i := ⟨(i.val + s) % n, Nat.mod_lt _ (Fin.pos i)⟩
  invFun j := ⟨(j.val + (n - s)) % n, Nat.mod_lt _ (Fin.pos j)⟩
  left_inv i := by
    ext
    have hlt : i.val < n := i.isLt
    calc ((i.val + s) % n + (n - s)) % n
        = (i.val + s + (n - s)) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (i.val + n) % n := by congr 1; omega
      _ = i.val % n := Nat.add_mod_right i.val n
      _ = i.val := Nat.mod_eq_of_lt hlt
  right_inv j := by
    ext
    have hlt : j.val < n := j.isLt
    calc ((j.val + (n - s)) % n + s) % n
        = (j.val + (n - s) + s) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      _ = (j.val + n) % n := by congr 1; omega
      _ = j.val % n := Nat.add_mod_right j.val n
      _ = j.val := Nat.mod_eq_of_lt hlt

private lemma paf_symm (n : ℕ) (a : Fin n → ℤ) (s : ℕ) (_hs0 : 0 < s) (hsn : s < n) :
    paf a (n - s) = paf a s := by
  let e := shiftEquiv n s (le_of_lt hsn)
  unfold paf
  symm
  calc ∑ i : Fin n, a i * a ⟨(i.val + s) % n, Nat.mod_lt _ (Fin.pos i)⟩
      = ∑ i : Fin n, a (e.symm (e i)) * a (e i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [e.symm_apply_apply]
          rfl
    _ = ∑ j : Fin n, a (e.symm j) * a j :=
          Fintype.sum_equiv e (fun i => a (e.symm (e i)) * a (e i)) (fun j => a (e.symm j) * a j) (fun _ => rfl)
    _ = ∑ j : Fin n, a j * a ⟨(j.val + (n - s)) % n, Nat.mod_lt _ (Fin.pos j)⟩ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm]
          rfl

private lemma sum_paf_eq_sq {n : ℕ} (a : Fin n → ℤ) :
    ∑ s : Fin n, paf a s.val = (∑ i : Fin n, a i) ^ 2 := by
  unfold paf
  rw [Finset.sum_comm, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  let e := shiftEquiv n i.val (le_of_lt i.isLt)
  calc ∑ s : Fin n, a i * a ⟨(i.val + s.val) % n, Nat.mod_lt _ (Fin.pos i)⟩
      = ∑ s : Fin n, a i * a (e s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          congr 2
          ext
          dsimp [e, shiftEquiv]
          rw [Nat.add_comm]
    _ = ∑ j : Fin n, a i * a j :=
          Fintype.sum_equiv e (fun s => a i * a (e s)) (fun j => a i * a j) (fun _ => rfl)

private lemma paf_zero_pm1 {n : ℕ} (a : Fin n → ℤ) (ha : ∀ i, a i = 1 ∨ a i = -1) :
    paf a 0 = (n : ℤ) := by
  unfold paf
  have hterm : ∀ i : Fin n, a i * a ⟨(i.val + 0) % n, Nat.mod_lt _ (Fin.pos i)⟩ = 1 := by
    intro i
    have hidx : (⟨(i.val + 0) % n, Nat.mod_lt _ (Fin.pos i)⟩ : Fin n) = i := by
      ext
      simp [Nat.mod_eq_of_lt i.isLt]
    rw [hidx]
    rcases ha i with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp

private lemma sq_add_sq_eq_two {x y : ℤ} (h : x ^ 2 + y ^ 2 = 2) :
    (x = 1 ∨ x = -1) ∧ (y = 1 ∨ y = -1) := by
  have hx1 : -1 ≤ x := by nlinarith
  have hx2 : x ≤ 1 := by nlinarith
  have hy1 : -1 ≤ y := by nlinarith
  have hy2 : y ≤ 1 := by nlinarith
  interval_cases x <;> interval_cases y <;> norm_num at h <;> decide

end OMA.P_legendre_pair_115_R1_H1

theorem OMA.solution : OMA.R_legendre_pair_115_R1.H1 := by
  refine ⟨OMA.P_legendre_pair_115_R1_H1.paf_symm, ?_⟩
  intro a b ⟨ha, hb, hpaf⟩
  have hsum_a := OMA.P_legendre_pair_115_R1_H1.sum_paf_eq_sq a
  have hsum_b := OMA.P_legendre_pair_115_R1_H1.sum_paf_eq_sq b
  have h0a := OMA.P_legendre_pair_115_R1_H1.paf_zero_pm1 a ha
  have h0b := OMA.P_legendre_pair_115_R1_H1.paf_zero_pm1 b hb
  have hnz : ∀ s : Fin 115, s ≠ 0 →
      OMA.S_legendre_pair_115.paf a s.val + OMA.S_legendre_pair_115.paf b s.val = -2 := by
    intro s hs
    have hspos : 0 < s.val := Nat.pos_of_ne_zero (fun h => hs (Fin.ext h))
    have hslt : s.val < 115 := s.isLt
    by_cases hle : s.val ≤ 57
    · exact hpaf s.val hspos hle
    · have hsym_a := OMA.P_legendre_pair_115_R1_H1.paf_symm 115 a s.val hspos hslt
      have hsym_b := OMA.P_legendre_pair_115_R1_H1.paf_symm 115 b s.val hspos hslt
      rw [← hsym_a, ← hsym_b]
      exact hpaf (115 - s.val) (by omega) (by omega)
  have htot : (∑ i : Fin 115, a i) ^ 2 + (∑ i : Fin 115, b i) ^ 2 = 2 := by
    rw [← hsum_a, ← hsum_b, ← Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 115))]
    have h0val : OMA.S_legendre_pair_115.paf a (0 : Fin 115).val +
        OMA.S_legendre_pair_115.paf b (0 : Fin 115).val = 230 := by
      change OMA.S_legendre_pair_115.paf a 0 + OMA.S_legendre_pair_115.paf b 0 = 230
      rw [h0a, h0b]
      norm_num
    have herase : ∑ s ∈ Finset.univ.erase (0 : Fin 115),
        (OMA.S_legendre_pair_115.paf a s.val + OMA.S_legendre_pair_115.paf b s.val) = -228 := by
      have hcongr : ∑ s ∈ Finset.univ.erase (0 : Fin 115),
          (OMA.S_legendre_pair_115.paf a s.val + OMA.S_legendre_pair_115.paf b s.val) =
          ∑ _s ∈ Finset.univ.erase (0 : Fin 115), (-2 : ℤ) :=
        Finset.sum_congr rfl fun s hs => hnz s (Finset.ne_of_mem_erase hs)
      rw [hcongr, Finset.sum_const]
      have hcard : (Finset.univ.erase (0 : Fin 115)).card = 114 := by decide
      rw [hcard]
      norm_num
    rw [h0val, herase]
    norm_num
  exact OMA.P_legendre_pair_115_R1_H1.sq_add_sq_eq_two htot
