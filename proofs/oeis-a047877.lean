import OMAStatements.S_oeis_a047877
import Mathlib

namespace OMA.S_oeis_a047877

private def f (i j : ℕ) : ℕ :=
  let a := max i j
  let b := min i j
  if a + b = 1 then 3
  else if 2 * b ≤ a then (a - b) - 2 * ((a - 2 * b) / 4)
  else if a = b ∧ a ≤ 2 then 4
  else (a - b) + 2 * ((2 * b - a + 2) / 3)

private lemma f_symm (i j : ℕ) : f i j = f j i := by simp only [f, max_comm, min_comm]

private lemma km_swap {i j i' j' : ℕ} (h : KnightMove (i', j') (i, j)) :
    KnightMove (j', i') (j, i) := by
  simp only [KnightMove] at h ⊢
  exact h.symm.imp And.symm And.symm

private lemma lip1 (i j : ℕ) : f (i + 1) (j + 2) ≤ f i j + 1 := by dsimp [f]; split_ifs <;> omega
private lemma lip2 (i j : ℕ) : f i j ≤ f (i + 1) (j + 2) + 1 := by dsimp [f]; split_ifs <;> omega
private lemma lip3 (i j : ℕ) : f (i + 1) j ≤ f i (j + 2) + 1 := by dsimp [f]; split_ifs <;> omega
private lemma lip4 (i j : ℕ) : f i (j + 2) ≤ f (i + 1) j + 1 := by dsimp [f]; split_ifs <;> omega

private lemma f_lip {i j i' j' : ℕ} (h : KnightMove (i, j) (i', j')) : f i' j' ≤ f i j + 1 := by
  simp only [KnightMove] at h
  have hc : ((i' = i + 1 ∨ i = i' + 1) ∧ (j' = j + 2 ∨ j = j' + 2)) ∨
            ((i' = i + 2 ∨ i = i' + 2) ∧ (j' = j + 1 ∨ j = j' + 1)) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> omega
    · right; constructor <;> omega
  rcases hc with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;> subst h1 <;> subst h2
  · exact lip1 _ _
  · exact lip3 _ _
  · exact lip4 _ _
  · exact lip2 _ _
  · rw [f_symm (i + 2), f_symm i]; exact lip1 j i
  · rw [f_symm (i + 2), f_symm i]; exact lip4 j' i
  · rw [f_symm i', f_symm (i' + 2)]; exact lip3 j i'
  · rw [f_symm i', f_symm (i' + 2)]; exact lip2 j' i'

private lemma lower : ∀ (k : ℕ) (p : ℕ × ℕ), Reachable k p → f p.1 p.2 ≤ k
  | 0, _, h => by subst h; decide
  | k + 1, p, h => by
    obtain ⟨q, hq, hm⟩ := h
    have := lower k q hq
    have := f_lip (i := q.1) (j := q.2) (i' := p.1) (j' := p.2) hm
    omega

private lemma descentA (i j : ℕ) (h : 2 * j + 2 ≤ i) : f i (j + 1) + 1 = f (i + 2) j := by
  dsimp [f]; split_ifs <;> omega

private lemma descentB (i j : ℕ) (h : j ≤ i + 1) (h' : i < 2 * j + 4) (hi : 3 ≤ i) :
    f i j + 1 = f (i + 2) (j + 1) := by
  dsimp [f]; split_ifs <;> omega

private lemma descent_small : ∀ i : Fin 5, ∀ j : Fin 5, j.1 ≤ i.1 → 0 < i.1 →
    ∃ i' : Fin 5, ∃ j' : Fin 5,
      ((((i'.1 : ℤ) - i.1).natAbs = 1 ∧ ((j'.1 : ℤ) - j.1).natAbs = 2) ∨
       (((i'.1 : ℤ) - i.1).natAbs = 2 ∧ ((j'.1 : ℤ) - j.1).natAbs = 1)) ∧
      f i'.1 j'.1 + 1 = f i.1 j.1 := by decide

private lemma descent (i j : ℕ) (h : ¬(i = 0 ∧ j = 0)) :
    ∃ i' j', KnightMove (i', j') (i, j) ∧ f i' j' + 1 = f i j := by
  suffices hs : ∀ a b, b ≤ a → 0 < a → ∃ a' b', KnightMove (a', b') (a, b) ∧ f a' b' + 1 = f a b by
    rcases Nat.le_total j i with hji | hij
    · exact hs i j hji (by omega)
    · obtain ⟨a', b', hm, hf⟩ := hs j i hij (by omega)
      exact ⟨b', a', km_swap hm, by rwa [f_symm b' a', f_symm i j]⟩
  intro a b hba ha
  by_cases hs4 : a ≤ 4
  · obtain ⟨a', b', hm, hf⟩ := descent_small ⟨a, by omega⟩ ⟨b, by omega⟩ hba ha
    exact ⟨a'.1, b'.1, hm, hf⟩
  · by_cases h8 : 2 * b + 4 ≤ a
    · obtain ⟨i0, rfl⟩ : ∃ i0, a = i0 + 2 := ⟨a - 2, by omega⟩
      exact ⟨i0, b + 1, Or.inr ⟨by omega, by omega⟩, descentA i0 b (by omega)⟩
    · obtain ⟨i0, rfl⟩ : ∃ i0, a = i0 + 2 := ⟨a - 2, by omega⟩
      obtain ⟨j0, rfl⟩ : ∃ j0, b = j0 + 1 := ⟨b - 1, by omega⟩
      exact ⟨i0, j0, Or.inr ⟨by omega, by omega⟩, descentB i0 j0 (by omega) (by omega) (by omega)⟩

private lemma reach : ∀ (k i j : ℕ), f i j = k → Reachable k (i, j)
  | 0, i, j, h => by
    have hz : i = 0 ∧ j = 0 := by dsimp [f] at h; split_ifs at h <;> omega
    obtain ⟨rfl, rfl⟩ := hz; rfl
  | k + 1, i, j, h => by
    have hne : ¬(i = 0 ∧ j = 0) := by
      rintro ⟨rfl, rfl⟩
      have h0 : f 0 0 = 0 := by decide
      omega
    obtain ⟨i', j', hm, hf⟩ := descent i j hne
    exact ⟨(i', j'), reach k i' j' (by omega), hm⟩

private lemma T_eq (i j : ℕ) : T i j = f i j := by
  have hmem : f i j ∈ {k : ℕ | Reachable k (i, j)} := reach _ i j rfl
  exact le_antisymm (Nat.sInf_le hmem) (lower _ (i, j) (Nat.sInf_mem ⟨_, hmem⟩))

private def F (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), f i (n - i)
private def G (n i : ℕ) : ℕ := (n - 2 * i) - 2 * ((n - 3 * i) / 4)
private def L (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n / 3 + 1), G n i

private lemma a_eq_F (n : ℕ) : a n = (1 / 2) * (F n : ℚ) := by
  simp only [a, F, T_eq, Nat.cast_sum]

private lemma F_eq (n : ℕ) (hn : 5 ≤ n) :
    F n = 2 * L n + (n - 2 * (n / 3) - 1) * (n - 2 * (n / 3)) := by
  let m := n / 3
  have hs : ∑ i ∈ Finset.range (n + 1), f i (n - i) =
      ∑ i ∈ Finset.range (m + 1), f i (n - i) +
      ∑ i ∈ Finset.Ico (m + 1) (n - m), f i (n - i) +
      ∑ i ∈ Finset.range (m + 1), f (n - i) (n - (n - i)) := by
    have h1 := Finset.sum_Ico_consecutive (fun i => f i (n - i))
      (Nat.zero_le (m + 1)) (show m + 1 ≤ n - m by omega)
    have h2 := Finset.sum_Ico_consecutive (fun i => f i (n - i))
      (Nat.zero_le (n - m)) (show n - m ≤ n + 1 by omega)
    have h3 := Finset.sum_Ico_reflect (fun i => f i (n - i)) 0 (show m + 1 ≤ n + 1 by omega)
    rw [show n + 1 - (m + 1) = n - m by omega, Nat.sub_zero] at h3
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico, ← h2, ← h1, h3]
  have hL : ∑ i ∈ Finset.range (m + 1), f i (n - i) = L n :=
    Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.mp hi; dsimp [f, G]; split_ifs <;> omega
  have hR : ∑ i ∈ Finset.range (m + 1), f (n - i) (n - (n - i)) = L n :=
    Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.mp hi; dsimp [f, G]; split_ifs <;> omega
  have hc : ∀ i ∈ Finset.Ico (m + 1) (n - m), f i (n - i) = n - 2 * m := fun i hi => by
    obtain ⟨_, _⟩ := Finset.mem_Ico.mp hi; dsimp [f]; split_ifs <;> omega
  have hM : ∑ i ∈ Finset.Ico (m + 1) (n - m), f i (n - i) = (n - 2 * m - 1) * (n - 2 * m) := by
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, smul_eq_mul]; congr 1; omega
  change ∑ i ∈ Finset.range (n + 1), f i (n - i) = _
  rw [hs, hL, hR, hM]; ring

private lemma F_step (n : ℕ) (hn : 5 ≤ n) :
    F (n + 3) = F n + (4 * n + 8 - 2 * (n / 3) - 4 * ((n + 3) / 4)) := by
  have hL : L (n + 3) = L n + (n / 3 + 1) + (n + 3 - 2 * ((n + 3) / 4)) := by
    unfold L
    rw [show (n + 3) / 3 + 1 = (n / 3 + 1) + 1 by omega, Finset.sum_range_succ',
      Finset.sum_congr rfl (fun i hi => by
        have := Finset.mem_range.mp hi; unfold G; omega :
        ∀ i ∈ Finset.range (n / 3 + 1), G (n + 3) (i + 1) = G n i + 1),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    unfold G; omega
  obtain ⟨c, hc⟩ : ∃ c, n - 2 * (n / 3) = c + 1 := ⟨n - 2 * (n / 3) - 1, by omega⟩
  rw [F_eq (n + 3) (by omega), F_eq n hn, hL,
    show n + 3 - 2 * ((n + 3) / 3) - 1 = c + 1 by omega,
    show n + 3 - 2 * ((n + 3) / 3) = c + 2 by omega,
    show n - 2 * (n / 3) - 1 = c by omega, hc,
    show (c + 1) * (c + 2) = c * (c + 1) + 2 * (c + 1) by ring]
  generalize c * (c + 1) = P; omega

private lemma recurrence (n : ℕ) (hn : 14 < n) :
    a n = 2 * a (n - 3) + a (n - 4) - a (n - 6) - 2 * a (n - 7) + a (n - 10) := by
  have hF : (F n : ℤ) = 2 * F (n - 3) + F (n - 4) - F (n - 6) - 2 * F (n - 7) + F (n - 10) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    have h1 := F_step k (by omega)
    have h2 : F (k + 6) = F (k + 3) + (4 * (k + 3) + 8 - 2 * ((k + 3) / 3) - 4 * ((k + 6) / 4)) := by
      simpa [show k + 3 + 3 = k + 6 by omega] using F_step (k + 3) (by omega)
    have h3 : F (k + 7) = F (k + 4) + (4 * (k + 4) + 8 - 2 * ((k + 4) / 3) - 4 * ((k + 7) / 4)) := by
      simpa [show k + 4 + 3 = k + 7 by omega] using F_step (k + 4) (by omega)
    have h4 : F (k + 10) = F (k + 7) + (4 * (k + 7) + 8 - 2 * ((k + 7) / 3) - 4 * ((k + 10) / 4)) := by
      simpa [show k + 7 + 3 = k + 10 by omega] using F_step (k + 7) (by omega)
    rw [show k + 10 - 3 = k + 7 by omega, show k + 10 - 4 = k + 6 by omega,
      show k + 10 - 6 = k + 4 by omega, show k + 10 - 7 = k + 3 by omega,
      show k + 10 - 10 = k by omega]
    omega
  have hq : (F n : ℚ) = 2 * F (n - 3) + F (n - 4) - F (n - 6) - 2 * F (n - 7) + F (n - 10) := by
    exact_mod_cast hF
  simp only [a_eq_F, hq]; ring

private def nc (n : ℕ) : ℤ :=
  match n with
  | 1 => -3 | 2 => -4 | 3 => -4 | 5 => 2 | 6 => 1 | 7 => -1
  | 8 => -4 | 9 => -2 | 10 => -1 | 12 => 1 | 14 => 1 | _ => 0

private def lhsF (n : ℕ) : ℤ :=
  (if 10 ≤ n then F (n - 10) else 0) - 2 * (if 7 ≤ n then F (n - 7) else 0) -
  (if 6 ≤ n then F (n - 6) else 0) + (if 4 ≤ n then F (n - 4) else 0) +
  2 * (if 3 ≤ n then F (n - 3) else 0) - F n

private lemma init_check : ∀ n : Fin 15, lhsF n.1 = 2 * nc n.1 := by decide +kernel

open PowerSeries in
private lemma gf :
    PowerSeries.mk a * (X ^ 10 - 2 * X ^ 7 - X ^ 6 + X ^ 4 + 2 * X ^ 3 - 1) =
      X * (X ^ 13 + X ^ 11 - X ^ 9 - 2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + X ^ 5 + 2 * X ^ 4
        - 4 * X ^ 2 - 4 * X - 3) := by
  have el : PowerSeries.mk a * (X ^ 10 - 2 * X ^ 7 - X ^ 6 + X ^ 4 + 2 * X ^ 3 - 1) =
      PowerSeries.mk a * X ^ 10 - C (2 : ℚ) * (PowerSeries.mk a * X ^ 7) - PowerSeries.mk a * X ^ 6
        + PowerSeries.mk a * X ^ 4 + C (2 : ℚ) * (PowerSeries.mk a * X ^ 3) - PowerSeries.mk a := by
    simp only [map_ofNat]; ring
  have er : (X * (X ^ 13 + X ^ 11 - X ^ 9 - 2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + X ^ 5 + 2 * X ^ 4
        - 4 * X ^ 2 - 4 * X - 3) : PowerSeries ℚ) =
      X ^ 14 + X ^ 12 - X ^ 10 - C (2 : ℚ) * X ^ 9 - C (4 : ℚ) * X ^ 8 - X ^ 7 + X ^ 6
        + C (2 : ℚ) * X ^ 5 - C (4 : ℚ) * X ^ 3 - C (4 : ℚ) * X ^ 2 - C (3 : ℚ) * X ^ 1 := by
    simp only [map_ofNat]; ring
  rw [el, er]
  apply PowerSeries.ext; intro n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_C, coeff_mk]
  by_cases hn : n < 15
  · have hc : (lhsF n : ℚ) = 2 * nc n := by exact_mod_cast init_check ⟨n, hn⟩
    refine Eq.trans ?_ (show (nc n : ℚ) = _ by interval_cases n <;> norm_num [nc])
    simp only [lhsF, a_eq_F] at hc ⊢
    have hite (k : ℕ) : (if k ≤ n then (1 / 2 : ℚ) * F (n - k) else 0) =
        (1 / 2) * (if k ≤ n then (F (n - k) : ℚ) else 0) := by split_ifs <;> ring
    push_cast at hc; rw [hite 10, hite 7, hite 6, hite 4, hite 3]; linarith
  · have := recurrence n (by omega); simp (disch := omega) only [if_pos, if_neg]; linarith

end OMA.S_oeis_a047877

theorem OMA.solution : type_of% @OMA.S_oeis_a047877.main :=
  ⟨OMA.S_oeis_a047877.recurrence, OMA.S_oeis_a047877.gf⟩
