import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

private lemma getD_map_range {n : ℕ} (f : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  have hlen : i < ((List.range n).map f).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hlen]
  simp

private lemma tc_lt {n k : ℕ} (hk : 7 * k ≤ n) :
    ∀ i < n, (if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i) < n := by
  intro i hi
  by_cases h1 : i < 7 * k
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i % 7 = 6
    · simp only [h2, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]; exact hi

private lemma tc3_lt {n k : ℕ} (hk : 7 * k ≤ n) :
    ∀ i < n, (if i < 7 * k then i - i % 7 + (i % 7 + 3) % 7 else i) < n := by
  intro i hi
  by_cases h1 : i < 7 * k
  · simp only [h1, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]; exact hi

private lemma foldr_lt {n : ℕ} {f0 f1 : ℕ → ℕ}
    (h0 : ∀ i < n, f0 i < n) (h1 : ∀ i < n, f1 i < n) (word : List Bool) :
    ∀ x < n, word.foldr (fun bit acc => if bit then f1 acc else f0 acc) x < n := by
  induction word with
  | nil => intro x hx; exact hx
  | cons hd tl ih =>
    intro x hx
    cases hd with
    | false =>
      simp only [List.foldr, Bool.false_eq_true, ↓reduceIte]
      exact h0 _ (ih x hx)
    | true =>
      simp only [List.foldr, ↓reduceIte]
      exact h1 _ (ih x hx)

private lemma iterate_congr_lt {n : ℕ} {f g : ℕ → ℕ}
    (hg_lt : ∀ i < n, g i < n) (hfg : ∀ i < n, f i = g i) (t : ℕ) :
    ∀ x < n, f^[t] x = g^[t] x ∧ g^[t] x < n := by
  induction t with
  | zero => intro x hx; exact ⟨rfl, hx⟩
  | succ t ih =>
    intro x hx
    obtain ⟨heq, hlt⟩ := ih x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq, hfg _ hlt]
    exact ⟨rfl, hg_lt _ hlt⟩

private lemma prime_trial_div {p : ℕ} (hp : Nat.Prime p) :
    (decide (2 ≤ p) &&
      (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true := by
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, ?_⟩
  intro d hd
  rw [List.mem_range] at hd
  rw [decide_eq_true_eq]
  by_cases hd2 : d < 2
  · left; exact hd2
  · right
    intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with hd1 | hdp
    · omega
    · subst hdp
      have hsq : d * d ≤ d := by
        have hle : d ≤ Nat.sqrt d := by omega
        calc d * d ≤ Nat.sqrt d * Nat.sqrt d := Nat.mul_le_mul hle hle
          _ ≤ d := Nat.sqrt_le d
      have h2 : 2 ≤ d := hp.two_le
      nlinarith

end OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  classical
  intro n k p ta hn h7k hp tc tc3 hta_lt hta2 htac3 htac3_10 hreach
  have htc_lt : ∀ i < n, tc i < n :=
    OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.tc_lt h7k
  have htc3_lt : ∀ i < n, tc3 i < n :=
    OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.tc3_lt h7k
  have hreach_len : ∀ i < n, ∃ d : ℕ, ∃ w : List Bool,
      w.length = d ∧ w.foldr (fun bit acc => if bit then tc acc else ta acc) 0 = i := by
    intro i hi
    obtain ⟨w, hw⟩ := hreach i hi
    exact ⟨w.length, w, rfl, hw⟩
  let dist : ℕ → ℕ := fun i => if h : i < n then Nat.find (hreach_len i h) else 0
  have hdist0 : dist 0 = 0 := by
    have h0 : 0 < n := by omega
    simp only [dist, h0, ↓reduceDIte]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (hreach_len 0 h0) ⟨[], rfl, rfl⟩)
  have hstep_exists : ∀ i < n, i ≠ 0 →
      ∃ pi < n, dist pi < dist i ∧ (ta pi = i ∨ tc pi = i) := by
    intro i hi hi0
    have hspec := Nat.find_spec (hreach_len i hi)
    rcases hspec with ⟨w, hwlen, hweval⟩
    cases w with
    | nil =>
      simp only [List.foldr] at hweval
      exact absurd hweval.symm hi0
    | cons hd tl =>
      let pi := tl.foldr (fun bit acc => if bit then tc acc else ta acc) 0
      have hpi_lt : pi < n :=
        OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.foldr_lt
          hta_lt htc_lt tl 0 (by omega)
      have hdist_pi_le : dist pi ≤ tl.length := by
        simp only [dist, hpi_lt, ↓reduceDIte]
        exact Nat.find_min' (hreach_len pi hpi_lt) ⟨tl, rfl, rfl⟩
      have hdist_i_eq : dist i = tl.length + 1 := by
        simp only [dist, hi, ↓reduceDIte]
        simpa [List.length] using hwlen.symm
      refine ⟨pi, hpi_lt, by omega, ?_⟩
      cases hd with
      | false =>
        left
        simpa [pi, List.foldr] using hweval
      | true =>
        right
        simpa [pi, List.foldr] using hweval
  let par : ℕ → ℕ := fun i =>
    if h : i < n ∧ i ≠ 0 then Classical.choose (hstep_exists i h.1 h.2) else 0
  let la : List ℕ := (List.range n).map ta
  let ldist : List ℕ := (List.range n).map dist
  let lpar : List ℕ := (List.range n).map par
  have hla_len : la.length = n := by simp [la]
  have hla_eq : ∀ i < n, la.getD i 0 = ta i := fun i hi =>
    OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.getD_map_range ta hi
  have hld_eq : ∀ i < n, ldist.getD i 0 = dist i := fun i hi =>
    OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.getD_map_range dist hi
  have hlp_eq : ∀ i < n, lpar.getD i 0 = par i := fun i hi =>
    OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.getD_map_range par hi
  refine ⟨la, ldist, lpar, hla_len, hla_eq, ?_,
    OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.prime_trial_div hp, ?_⟩
  · rw [hld_eq 0 (by omega), hdist0]
  · rw [List.all_eq_true]
    intro i hi_mem
    rw [List.mem_range] at hi_mem
    have hai : la.getD i 0 = ta i := hla_eq i hi_mem
    have hai_lt : la.getD i 0 < n := by rw [hai]; exact hta_lt i hi_mem
    have ha2 : la.getD (la.getD i 0) 0 = i := by
      rw [hla_eq _ hai_lt, hai, hta2 i hi_mem]
    have h3 : (fun y => la.getD (tc y) 0)^[3] i = i := by
      have hstep_lt : ∀ y < n, ta (tc y) < n := fun y hy => hta_lt _ (htc_lt y hy)
      have hstep_eq : ∀ y < n, la.getD (tc y) 0 = ta (tc y) :=
        fun y hy => hla_eq _ (htc_lt y hy)
      have hc := (OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.iterate_congr_lt
        hstep_lt hstep_eq 3 i hi_mem).1
      rw [hc, htac3 i hi_mem]
    have h10 : (fun y => la.getD (tc3 y) 0)^[10] i = i := by
      have hstep_lt : ∀ y < n, ta (tc3 y) < n := fun y hy => hta_lt _ (htc3_lt y hy)
      have hstep_eq : ∀ y < n, la.getD (tc3 y) 0 = ta (tc3 y) :=
        fun y hy => hla_eq _ (htc3_lt y hy)
      have hc := (OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.iterate_congr_lt
        hstep_lt hstep_eq 10 i hi_mem).1
      rw [hc, htac3_10 i hi_mem]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨hai_lt, ha2⟩, h3⟩, h10⟩, ?_⟩
    by_cases hi0 : i = 0
    · left; exact hi0
    · right
      have hcond : i < n ∧ i ≠ 0 := ⟨hi_mem, hi0⟩
      have hpi_eq : lpar.getD i 0 = Classical.choose (hstep_exists i hi_mem hi0) := by
        rw [hlp_eq i hi_mem]
        exact dif_pos hcond
      obtain ⟨hpi_lt, hdist_lt, hstep⟩ := Classical.choose_spec (hstep_exists i hi_mem hi0)
      rw [hpi_eq]
      refine ⟨⟨hpi_lt, ?_⟩, ?_⟩
      · rw [hld_eq _ hpi_lt, hld_eq i hi_mem]
        exact hdist_lt
      · rcases hstep with hstep_a | hstep_c
        · left; rw [hla_eq _ hpi_lt]; exact hstep_a
        · right; exact hstep_c
