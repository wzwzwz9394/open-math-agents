import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

private lemma array_getD_map_range {n : ℕ} (f : ℕ → ℕ) {i : ℕ} (hi : i < n) :
    (((List.range n).map f).toArray).getD i 0 = f i := by
  simp [Array.getD, hi]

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
    · have hle : p ≤ Nat.sqrt p := by omega
      have hsq : p * p ≤ p := by
        calc p * p ≤ Nat.sqrt p * Nat.sqrt p := Nat.mul_le_mul hle hle
          _ ≤ p := Nat.sqrt_le p
      have h2 : 2 ≤ p := hp.two_le
      nlinarith

private lemma foldr_lt {n : ℕ} {f0 f1 : ℕ → ℕ}
    (h0 : ∀ i < n, f0 i < n) (h1 : ∀ i < n, f1 i < n) (word : List Bool) :
    ∀ x < n, word.foldr (fun bit acc => if bit then f1 acc else f0 acc) x < n := by
  induction word with
  | nil => intro x hx; exact hx
  | cons hd tl ih =>
    intro x hx
    cases hd with
    | false => simp only [List.foldr, Bool.false_eq_true, ↓reduceIte]; exact h0 _ (ih x hx)
    | true => simp only [List.foldr, ↓reduceIte]; exact h1 _ (ih x hx)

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

private lemma fb_lt {n k3 : ℕ} (hk : 3 * k3 ≤ n) :
    ∀ i < n, (if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i) < n := by
  intro i hi
  by_cases h1 : i < 3 * k3
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i % 3 = 2 <;> simp only [h2, ↓reduceIte] <;> omega
  · simp only [h1, ↓reduceIte]; exact hi

private lemma fb2_lt {n k3 : ℕ} (hk : 3 * k3 ≤ n) :
    ∀ i < n, (if i < 3 * k3 then (if i % 3 = 0 then i + 2 else i - 1) else i) < n := by
  intro i hi
  by_cases h1 : i < 3 * k3
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i % 3 = 0 <;> simp only [h2, ↓reduceIte] <;> omega
  · simp only [h1, ↓reduceIte]; exact hi

end OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  open OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1 in
  classical
  intro n k3 p fa hn hk3 hp fb fb2 hfa_lt hfa2 hfab7 hcomm10 hreach
  have hfb_lt : ∀ i < n, fb i < n := fb_lt hk3
  have hfb2_lt : ∀ i < n, fb2 i < n := fb2_lt hk3
  let evalW : List Bool → ℕ := fun w => w.foldr (fun bit acc => if bit then fb acc else fa acc) 0
  have hex_len : ∀ i < n, ∃ d : ℕ, ∃ w : List Bool, w.length = d ∧ evalW w = i := by
    intro i hi
    obtain ⟨w, hw⟩ := hreach i hi
    exact ⟨w.length, w, rfl, hw⟩
  let td : ℕ → ℕ := fun i =>
    if h : i < n then Nat.find (hex_len i h) else 0
  have htd0 : td 0 = 0 := by
    have h0 : 0 < n := by omega
    simp only [td, h0, ↓reduceDIte]
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex_len 0 h0) ⟨[], rfl, rfl⟩)
  have hstep_exists : ∀ i < n, i ≠ 0 →
      ∃ pi < n, td pi < td i ∧ (fa pi = i ∨ fb pi = i) := by
    intro i hi hi0
    have hspec := Nat.find_spec (hex_len i hi)
    rcases hspec with ⟨w, hwlen, hweval⟩
    cases w with
    | nil =>
      exact absurd hweval.symm hi0
    | cons hd tl =>
      let pi := evalW tl
      have hpi_lt : pi < n := foldr_lt hfa_lt hfb_lt tl 0 (by omega)
      have htd_i : td i = tl.length + 1 := by
        simp only [td, hi, ↓reduceDIte]
        simp only [List.length_cons] at hwlen
        omega
      have htd_par : td pi ≤ tl.length := by
        simp only [td, hpi_lt, ↓reduceDIte]
        exact Nat.find_min' (hex_len pi hpi_lt) ⟨tl, rfl, rfl⟩
      refine ⟨pi, hpi_lt, by omega, ?_⟩
      cases hd with
      | false =>
        left
        simpa [evalW, pi, List.foldr] using hweval
      | true =>
        right
        simpa [evalW, pi, List.foldr] using hweval
  let tpar : ℕ → ℕ := fun i =>
    if h : i < n ∧ i ≠ 0 then Classical.choose (hstep_exists i h.1 h.2) else 0
  have hstep_desc : ∀ i < n, i ≠ 0 →
      tpar i < n ∧ td (tpar i) < td i ∧ (fa (tpar i) = i ∨ fb (tpar i) = i) := by
    intro i hi hi0
    have hspec := Classical.choose_spec (hstep_exists i hi hi0)
    have hpar_eq : tpar i = Classical.choose (hstep_exists i hi hi0) := by
      simp only [tpar, hi, hi0, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]
    rw [hpar_eq]
    exact hspec
  let aa : Array ℕ := ((List.range n).map fa).toArray
  let adist : Array ℕ := ((List.range n).map td).toArray
  let apar : Array ℕ := ((List.range n).map tpar).toArray
  have haa_sz : aa.size = n := by simp [aa]
  have haa_eq : ∀ i < n, aa.getD i 0 = fa i := fun i hi => array_getD_map_range fa hi
  have hadist_eq : ∀ i < n, adist.getD i 0 = td i := fun i hi => array_getD_map_range td hi
  have hapar_eq : ∀ i < n, apar.getD i 0 = tpar i := fun i hi => array_getD_map_range tpar hi
  refine ⟨1, aa, adist, apar, by omega, haa_sz, haa_eq, ?_, prime_trial_div hp, ?_⟩
  · rw [hadist_eq 0 (by omega), htd0]
  · intro c hc
    have hc_lt : c < n := by omega
    simp only [List.range_succ, List.range_zero, List.nil_append, List.all_cons, List.all_nil,
      Bool.and_true, mul_one, add_zero]
    rw [Bool.or_eq_true]
    right
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    have hac : aa.getD c 0 = fa c := haa_eq c hc_lt
    have hac_lt : fa c < n := hfa_lt c hc_lt
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hac]; exact hac_lt
    · rw [hac, haa_eq _ hac_lt, hfa2 c hc_lt]
    · have hstep_lt : ∀ y < n, fa (fb y) < n := fun y hy => hfa_lt _ (hfb_lt y hy)
      have hstep_eq : ∀ y < n, aa.getD (fb y) 0 = fa (fb y) :=
        fun y hy => haa_eq _ (hfb_lt y hy)
      rw [(@iterate_congr_lt n (fun y => aa.getD (fb y) 0) (fun y => fa (fb y)) hstep_lt hstep_eq 7 c hc_lt).1, hfab7 c hc_lt]
    · have hstep_lt : ∀ y < n, fa (fb2 (fa (fb y))) < n :=
        fun y hy => hfa_lt _ (hfb2_lt _ (hfa_lt _ (hfb_lt y hy)))
      have hstep_eq : ∀ y < n, aa.getD (fb2 (aa.getD (fb y) 0)) 0 = fa (fb2 (fa (fb y))) := by
        intro y hy
        have h1 := hfb_lt y hy
        rw [haa_eq _ h1, haa_eq _ (hfb2_lt _ (hfa_lt _ h1))]
      rw [(@iterate_congr_lt n (fun y => aa.getD (fb2 (aa.getD (fb y) 0)) 0) (fun y => fa (fb2 (fa (fb y)))) hstep_lt hstep_eq 10 c hc_lt).1, hcomm10 c hc_lt]
    · by_cases hc0 : c = 0
      · left; exact hc0
      · right
        obtain ⟨hp_lt, hlt_d, hstep⟩ := hstep_desc c hc_lt hc0
        rw [hapar_eq c hc_lt, hadist_eq _ hp_lt, hadist_eq c hc_lt, haa_eq _ hp_lt]
        exact ⟨⟨hp_lt, hlt_d⟩, hstep⟩
