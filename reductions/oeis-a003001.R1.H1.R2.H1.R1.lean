import OMAReductions.R_oeis_a003001_R1_H1_R2

/-!
Structural reduction of the 2-power branch `oeis-a003001.R1.H1.R2.H1`:
If `P = 2^a * 3^u * 7^v` contains a digit `5` and `a > 0`, then `10 ∣ p10 P`
and `p10 (p10 P) = 0`, so `p10^[10] P < 10` holds automatically.
Otherwise every digit lies in `{1, 2, 3, 4, 6, 7, 8, 9}`, which:
(1) cuts the per-step 2-digit lift count from `23` to `16` (`16^j` instead of `23^j`), and
(2) keeps `p10 P` inside the `{2, 3, 7}` semigroup.
-/

namespace OMA.R_oeis_a003001_R1_H1_R2_H1_R1
open OMA.S_oeis_a003001 Finset

/-- Two-digit block predicate excluding both `0` and `5`. -/
private def goodNo5 (z : ℕ) : Prop :=
  z % 10 ≠ 0 ∧ z % 10 ≠ 5 ∧ z / 10 % 10 ≠ 0 ∧ z / 10 % 10 ≠ 5

private instance : DecidablePred goodNo5 := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Tighter suffix bound: excluding digit `5` lowers `23^j` to `16^j`. -/
theorem count_2_no5 (j : ℕ) :
    ((range (100^j)).filter (fun x => 4^j ∣ x ∧
      ∀ i ∈ range j, goodNo5 (x % 100^(i+1) / 100^i))).card ≤ 16^j := by
  exact OMA.R_oeis_a003001_R1_H1_R2.suffix_count 4 25 16 (by decide) (by decide) (by decide)
    goodNo5 (by decide +kernel) j

private lemma digit_in_237 {d : ℕ} (h0 : d ≠ 0) (h5 : d ≠ 5) (hlt : d < 10) :
    ∃ a u v : ℕ, d = 2^a * 3^u * 7^v := by
  interval_cases d
  · exact absurd rfl h0
  · exact ⟨0, 0, 0, by decide⟩
  · exact ⟨1, 0, 0, by decide⟩
  · exact ⟨0, 1, 0, by decide⟩
  · exact ⟨2, 0, 0, by decide⟩
  · exact absurd rfl h5
  · exact ⟨1, 1, 0, by decide⟩
  · exact ⟨0, 0, 1, by decide⟩
  · exact ⟨3, 0, 0, by decide⟩
  · exact ⟨0, 2, 0, by decide⟩

private lemma list_prod_237 (l : List ℕ) (h : ∀ d ∈ l, d ≠ 0 ∧ d ≠ 5 ∧ d < 10) :
    ∃ a u v : ℕ, l.prod = 2^a * 3^u * 7^v := by
  induction l with
  | nil => exact ⟨0, 0, 0, by decide⟩
  | cons d t ih =>
    obtain ⟨hd0, hd5, hdlt⟩ := h d (by simp)
    obtain ⟨a1, u1, v1, he1⟩ := digit_in_237 hd0 hd5 hdlt
    obtain ⟨a2, u2, v2, he2⟩ := ih (fun e he => h e (by simp [he]))
    refine ⟨a1 + a2, u1 + u2, v1 + v2, ?_⟩
    rw [List.prod_cons, he1, he2]
    simp only [pow_add]
    ring

private lemma digit_of_div_pow_mem {P i : ℕ} (hP : P ≠ 0) (hi : 10^i ≤ P) :
    (P / 10^i) % 10 ∈ Nat.digits 10 P := by
  have hdiv_pos : 0 < P / 10^i := Nat.div_pos hi (pow_pos (by decide) i)
  have hmem : (P / 10^i) % 10 ∈ Nat.digits 10 (P / 10^i) := by
    rw [Nat.digits_def' (by decide : 1 < 10) hdiv_pos]
    exact List.mem_cons_self
  have hsub : Nat.digits 10 (P / 10^i) ⊆ Nat.digits 10 P := by
    clear hdiv_pos hmem
    induction i generalizing P with
    | zero => simp
    | succ i ih =>
      have hp : P / 10^(i+1) = (P / 10) / 10^i := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      have hPpos : 0 < P := Nat.pos_of_ne_zero hP
      have hP10 : 10 ≤ P := le_trans (Nat.le_self_pow (Nat.succ_ne_zero i) 10) hi
      have hq : P / 10 ≠ 0 := by omega
      have hqi : 10^i ≤ P / 10 := (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
        (by rwa [pow_succ] at hi)
      intro d hd
      rw [hp] at hd
      have h1 := ih hq hqi hd
      rw [Nat.digits_def' (by decide : 1 < 10) hPpos]
      exact List.mem_cons_of_mem _ h1
  exact hsub hmem

/-- No-5 sub-branch of the 2-power lift: only `16^j` suffixes survive, and `p10 P` stays `{2,3,7}`-smooth. -/
def H1 : Prop :=
  let good := fun z : ℕ => z % 10 ≠ 0 ∧ z % 10 ≠ 5 ∧ z / 10 % 10 ≠ 0 ∧ z / 10 % 10 ≠ 5
  ∃ N : ℕ, ∀ j h : ℕ, 0 < h → ∀ r ∈ (range (100^j)).filter (fun x => 4^j ∣ x ∧
    ∀ i ∈ range j, good (x % 100^(i+1) / 100^i)),
    let P := h * 100^j + r
    (∃ a u v : ℕ, P = 2^a * 3^u * 7^v ∧ 0 < a ∧ 2 * j ≤ a ∧ (a < 2 * (j + 1) ∨ h < 100)) →
    (∀ d ∈ Nat.digits 10 P, d ≠ 0 ∧ d ≠ 5) →
    (∃ a' u' v' : ℕ, p10 P = 2^a' * 3^u' * 7^v') →
    10 ≤ p10 P → p10^[10] P < 10 → P ≤ N

/-- Remaining 2-power cases: either `a > 0` with a digit `5` (forcing `10 ∣ p10 P`), or `a = 0` (`3^u * 7^v`). -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ a u v : ℕ,
    let P := 2^a * 3^u * 7^v
    0 ∉ Nat.digits 10 P →
    ((0 < a ∧ 5 ∈ Nat.digits 10 P) ∨ (a = 0 ∧ p10^[10] P < 10)) →
    10 ≤ p10 P → P ≤ N

theorem main : H1 → H2 → OMA.R_oeis_a003001_R1_H1_R2.H1 := by
  intro ⟨N1, h1⟩ ⟨N2, h2⟩
  refine ⟨max N1 N2, ?_⟩
  intro j h hh r hr P ⟨a, u, v, hPeq, h2ja, hbound⟩ hlo hhi
  have hPpos : 0 < P := by
    dsimp [P]; exact Nat.add_pos_left (Nat.mul_pos hh (pow_pos (by decide) j)) r
  have hPnz : P ≠ 0 := hPpos.ne'
  have hnz0 : 0 ∉ Nat.digits 10 P := by
    intro hm
    have : p10 P = 0 := by simp [p10, hPnz, List.prod_eq_zero_iff.mpr hm]
    omega
  by_cases ha0 : a = 0
  · have hstep := h2 a u v
    dsimp only at hstep
    rw [← hPeq] at hstep
    have hle2 := hstep hnz0 (Or.inr ⟨ha0, hhi⟩) hlo
    exact le_trans hle2 (le_max_right N1 N2)
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
    by_cases h5 : 5 ∈ Nat.digits 10 P
    · have hstep := h2 a u v
      dsimp only at hstep
      rw [← hPeq] at hstep
      have hle2 := hstep hnz0 (Or.inl ⟨hapos, h5⟩) hlo
      exact le_trans hle2 (le_max_right N1 N2)
    · have hall : ∀ d ∈ Nat.digits 10 P, d ≠ 0 ∧ d ≠ 5 := fun d hd =>
        ⟨fun hz => hnz0 (hz ▸ hd), fun hf => h5 (hf ▸ hd)⟩
      have hr_mem := mem_filter.mp hr
      have hr_no5 : r ∈ (range (100^j)).filter (fun x => 4^j ∣ x ∧
          ∀ i ∈ range j, goodNo5 (x % 100^(i+1) / 100^i)) := by
        refine mem_filter.mpr ⟨hr_mem.1, hr_mem.2.1, fun i hi => ?_⟩
        have hij := mem_range.mp hi
        have hp_pow : (100 : ℕ)^j = 10^(2 * j) := by
          rw [show (100 : ℕ) = 10^2 by decide, ← pow_mul]
        have hblock : r % 100^(i+1) / 100^i = P / 10^(2*i) % 100 := by
          have h10j : (100 : ℕ)^j = 100^(i+1) * 100^(j - (i+1)) := by
            rw [← pow_add]; congr 1; omega
          have hPr : P % 100^(i+1) = r % 100^(i+1) := by
            dsimp [P]; rw [h10j, show h * (100^(i+1) * 100^(j - (i+1))) + r = r + 100^(i+1) * (h * 100^(j - (i+1))) by ring,
              Nat.add_mul_mod_self_left]
          rw [← hPr, show (100 : ℕ)^(i+1) = 100^i * 100 by rw [pow_succ], Nat.mod_mul_right_div_self,
            show (100 : ℕ)^i = 10^(2*i) by rw [show (100 : ℕ) = 10^2 by decide, ← pow_mul]]
        have hP_ge0 : 10^(2*i) ≤ P := by
          calc 10^(2*i) ≤ 10^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
            _ = 1 * 100^j := by rw [one_mul, hp_pow]
            _ ≤ h * 100^j := Nat.mul_le_mul_right _ hh
            _ ≤ P := Nat.le_add_right _ _
        have hP_ge1 : 10^(2*i + 1) ≤ P := by
          calc 10^(2*i + 1) ≤ 10^(2*j) := Nat.pow_le_pow_right (by decide) (by omega)
            _ = 1 * 100^j := by rw [one_mul, hp_pow]
            _ ≤ h * 100^j := Nat.mul_le_mul_right _ hh
            _ ≤ P := Nat.le_add_right _ _
        have hd0_mem : (P / 10^(2*i) % 100) % 10 ∈ Nat.digits 10 P := by
          rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)]
          exact digit_of_div_pow_mem hPnz hP_ge0
        have hd1_mem : (P / 10^(2*i) % 100) / 10 % 10 ∈ Nat.digits 10 P := by
          have : (P / 10^(2*i) % 100) / 10 % 10 = P / 10^(2*i + 1) % 10 := by
            rw [show (100 : ℕ) = 10 * 10 by decide, Nat.mod_mul_right_div_self,
              Nat.div_div_eq_div_mul, ← pow_succ, Nat.mod_mod]
          rw [this]
          exact digit_of_div_pow_mem hPnz hP_ge1
        rw [hblock]
        exact ⟨(hall _ hd0_mem).1, (hall _ hd0_mem).2, (hall _ hd1_mem).1, (hall _ hd1_mem).2⟩
      have hsmooth : ∃ a' u' v' : ℕ, p10 P = 2^a' * 3^u' * 7^v' := by
        rw [p10, if_neg hPnz]
        exact list_prod_237 (Nat.digits 10 P) (fun d hd =>
          ⟨(hall d hd).1, (hall d hd).2, Nat.digits_lt_base (by decide) hd⟩)
      have hstep := h1 j h hh r (by convert hr_no5; rfl)
      dsimp only at hstep
      have hle1 := hstep ⟨a, u, v, hPeq, hapos, h2ja, hbound⟩ hall hsmooth hlo hhi
      exact le_trans hle1 (le_max_left N1 N2)

end OMA.R_oeis_a003001_R1_H1_R2_H1_R1
