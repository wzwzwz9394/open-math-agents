import OMAReductions.R_oeis_a176014_R1_H2_R1
import Mathlib

open OMA.S_oeis_a176014 Filter
open scoped Topology

private lemma le_two_mul_collatz (m : ℕ) : m ≤ 2 * collatz m := by
  unfold collatz
  split_ifs with h <;> omega

private lemma le_two_pow_of_iterate_eq_one :
    ∀ (n m : ℕ), collatz^[n] m = 1 → m ≤ 2 ^ n
  | 0, m, h => by simpa using h.le
  | n + 1, m, h => by
      rw [Function.iterate_succ_apply] at h
      have ih := le_two_pow_of_iterate_eq_one n (collatz m) h
      have hstep := le_two_mul_collatz m
      rw [pow_succ']
      omega

private lemma collatz_two_pow_succ (k : ℕ) : collatz (2 ^ (k + 1)) = 2 ^ k := by
  unfold collatz
  have hev : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ']; omega
  rw [if_pos hev, pow_succ', Nat.mul_div_right _ (by decide : 0 < 2)]

private lemma iterate_two_pow : ∀ (k n : ℕ), k ≤ n → collatz^[k] (2 ^ n) = 2 ^ (n - k)
  | 0, n, _ => by simp
  | k + 1, n, hle => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
      rw [Function.iterate_succ_apply, collatz_two_pow_succ m,
        iterate_two_pow k m (by omega)]
      congr 1
      omega

private def levelSet (n : ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ collatz^[n] m = 1 ∧ ∀ k < n, collatz^[k] m ≠ 1}

private lemma levelSet_finite (n : ℕ) : (levelSet n).Finite := by
  refine (Set.finite_Iic (2 ^ n)).subset ?_
  intro m hm
  exact le_two_pow_of_iterate_eq_one n m hm.2.1

private lemma two_pow_mem_levelSet (n : ℕ) : 2 ^ n ∈ levelSet n := by
  refine ⟨by positivity, ?_, ?_⟩
  · simpa using iterate_two_pow n n le_rfl
  · intro k hk
    rw [iterate_two_pow k n (le_of_lt hk)]
    have hgt : 1 < 2 ^ (n - k) := by
      have : 2 ^ 1 ≤ 2 ^ (n - k) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    omega

theorem OMA.solution : OMA.R_oeis_a176014_R1_H2_R1.H1 := by
  dsimp only [OMA.R_oeis_a176014_R1_H2_R1.H1]
  let c := fun r n : ℕ => Set.ncard {m : ℕ | m ∈ levelSet n ∧ m % 3 = r}
  have hpart : ∀ n : ℕ, 0 < a n ∧ a n = c 0 n + c 1 n + c 2 n := by
    intro n
    have hfin := levelSet_finite n
    have hpos : 0 < a n := by
      unfold a
      exact Set.ncard_pos hfin |>.mpr ⟨2 ^ n, two_pow_mem_levelSet n⟩
    let S0 : Set ℕ := {m : ℕ | m ∈ levelSet n ∧ m % 3 = 0}
    let S1 : Set ℕ := {m : ℕ | m ∈ levelSet n ∧ m % 3 = 1}
    let S2 : Set ℕ := {m : ℕ | m ∈ levelSet n ∧ m % 3 = 2}
    have hf0 : S0.Finite := hfin.subset fun _ h => h.1
    have hf1 : S1.Finite := hfin.subset fun _ h => h.1
    have hf2 : S2.Finite := hfin.subset fun _ h => h.1
    have hd01 : Disjoint S0 S1 := Set.disjoint_left.mpr fun _ h0 h1 => by
      have hm0 : _ = 0 := h0.2
      have hm1 : _ = 1 := h1.2
      omega
    have hd01_2 : Disjoint (S0 ∪ S1) S2 := Set.disjoint_left.mpr fun _ h01 h2 => by
      have hm2 : _ = 2 := h2.2
      rcases h01 with h0 | h1
      · have hm0 : _ = 0 := h0.2; omega
      · have hm1 : _ = 1 := h1.2; omega
    have hunion : levelSet n = (S0 ∪ S1) ∪ S2 := by
      ext m
      simp only [Set.mem_union, S0, S1, S2]
      change m ∈ levelSet n ↔ ((m ∈ levelSet n ∧ m % 3 = 0) ∨ (m ∈ levelSet n ∧ m % 3 = 1)) ∨ (m ∈ levelSet n ∧ m % 3 = 2)
      constructor
      · intro hm
        have : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases this with h | h | h
        · exact Or.inl (Or.inl ⟨hm, h⟩)
        · exact Or.inl (Or.inr ⟨hm, h⟩)
        · exact Or.inr ⟨hm, h⟩
      · rintro ((⟨hm, _⟩ | ⟨hm, _⟩) | ⟨hm, _⟩) <;> exact hm
    have hcard : a n = S0.ncard + S1.ncard + S2.ncard := by
      unfold a
      change (levelSet n).ncard = _
      rw [hunion, Set.ncard_union_eq hd01_2 (hf0.union hf1) hf2,
        Set.ncard_union_eq hd01 hf0 hf1]
    exact ⟨hpos, hcard⟩
  refine ⟨hpart, ?_⟩
  intro hb0 hb1
  change Tendsto (fun n : ℕ => ((c 2 n : ℝ) - (c 0 n : ℝ)) / (a n : ℝ)) atTop (𝓝 0) at hb0
  change Tendsto (fun n : ℕ => ((c 2 n : ℝ) - (c 1 n : ℝ)) / (a n : ℝ)) atTop (𝓝 0) at hb1
  have hcomb : Tendsto (fun n : ℕ =>
      (1 / 3 : ℝ) + (((c 2 n : ℝ) - (c 0 n : ℝ)) / (a n : ℝ) +
        ((c 2 n : ℝ) - (c 1 n : ℝ)) / (a n : ℝ)) / 3) atTop (𝓝 (1 / 3)) := by
    have h0 : 𝓝 ((1 / 3 : ℝ) + ((0 : ℝ) + 0) / 3) = 𝓝 (1 / 3) := by norm_num
    exact h0 ▸ (tendsto_const_nhds (x := (1 / 3 : ℝ))).add ((hb0.add hb1).div_const (3 : ℝ))
  refine hcomb.congr fun n => ?_
  obtain ⟨hapos, haeq⟩ := hpart n
  have haR_ne : (a n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hapos.ne'
  have haR_eq : (a n : ℝ) = (c 0 n : ℝ) + (c 1 n : ℝ) + (c 2 n : ℝ) := by
    exact_mod_cast haeq
  change (1 / 3 : ℝ) + _ = (c 2 n : ℝ) / (a n : ℝ)
  field_simp [haR_ne]
  linarith
