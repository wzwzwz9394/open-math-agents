import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Arbitrary-labeling (ga, gb) and modular-word reduction for chunked Array (2,3,7;10) witnesses.

Reduces `OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3`
to three clean, modular statements:
- `H1`: Building chunk-verified `Array ℕ` tables `(aa, adist, apar)` and trial-division primality
  check from any pointwise canonical-3-cycle `(n, k3, p, fa)` witness.
- `H2`: Conjugating any arbitrary-labeling `(2,3,7;10)` pair `(ga, gb)` on `0 .. n - 1` onto
  canonical 3-cycle form `(k3, fa, fb)` and translating `{ga o gb, ga o gb^2}` modular words.
- `H3`: Existence of an arbitrary-labeling transitive `(2,3,7;10)` action `(n, ga, gb)` admitting
  a modular word over `{ga o gb, ga o gb^2}` with a prime `p`-cycle (`n / 2 < p`, `p + 3 <= n`).
-/

namespace OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

private lemma fb_lt {n k3 : ℕ} (hk : 3 * k3 ≤ n) :
    ∀ i < n, (if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i) < n := by
  intro i hi
  by_cases h1 : i < 3 * k3
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i % 3 = 2 <;> simp only [h2, ↓reduceIte] <;> omega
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

private lemma foldr_congr_lt {n : ℕ} {f0 f1 g0 g1 : ℕ → ℕ}
    (hg0 : ∀ i < n, g0 i < n) (hg1 : ∀ i < n, g1 i < n)
    (h0 : ∀ i < n, f0 i = g0 i) (h1 : ∀ i < n, f1 i = g1 i)
    (word : List Bool) :
    ∀ x < n,
      word.foldr (fun bit acc => if bit then f1 acc else f0 acc) x =
      word.foldr (fun bit acc => if bit then g1 acc else g0 acc) x ∧
      word.foldr (fun bit acc => if bit then g1 acc else g0 acc) x < n := by
  induction word with
  | nil => intro x hx; exact ⟨rfl, hx⟩
  | cons hd tl ih =>
    intro x hx
    obtain ⟨heq, hlt⟩ := ih x hx
    cases hd with
    | false =>
      simp only [List.foldr, Bool.false_eq_true, ↓reduceIte]
      rw [heq, h0 _ hlt]
      exact ⟨rfl, hg0 _ hlt⟩
    | true =>
      simp only [List.foldr, ↓reduceIte]
      rw [heq, h1 _ hlt]
      exact ⟨rfl, hg1 _ hlt⟩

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

private lemma iterate_conj_lt {n : ℕ} {f g σ : ℕ → ℕ}
    (hf_lt : ∀ i < n, f i < n) (hconj : ∀ i < n, g (σ i) = σ (f i)) (t : ℕ) :
    ∀ x < n, g^[t] (σ x) = σ (f^[t] x) ∧ f^[t] x < n := by
  induction t with
  | zero => intro x hx; exact ⟨rfl, hx⟩
  | succ t ih =>
    intro x hx
    obtain ⟨heq, hlt⟩ := ih x hx
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq, hconj _ hlt]
    exact ⟨rfl, hf_lt _ hlt⟩

def H1 : Prop :=
  ∀ (n k3 p : ℕ) (fa : ℕ → ℕ),
    5 ≤ n → 3 * k3 ≤ n → Nat.Prime p →
    let fb : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i
    let fb2 : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 0 then i + 2 else i - 1) else i
    (∀ i < n, fa i < n) →
    (∀ i < n, fa (fa i) = i) →
    (∀ i < n, (fun y => fa (fb y))^[7] i = i) →
    (∀ i < n, (fun y => fa (fb2 (fa (fb y))))^[10] i = i) →
    (∀ i < n, ∃ w : List Bool,
      w.foldr (fun bit acc => if bit then fb acc else fa acc) 0 = i) →
    ∃ (B : ℕ) (aa adist apar : Array ℕ),
      0 < B ∧
      aa.size = n ∧
      (∀ i < n, aa.getD i 0 = fa i) ∧
      adist.getD 0 0 = 0 ∧
      (decide (2 ≤ p) &&
        (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true ∧
      (∀ c < (n + B - 1) / B,
        (List.range B).all (fun r =>
          let i := c * B + r
          decide (n ≤ i) ||
            (let ai := aa.getD i 0
             decide (ai < n) &&
             decide (aa.getD ai 0 = i) &&
             decide ((fun y => aa.getD (fb y) 0)^[7] i = i) &&
             decide ((fun y => aa.getD (fb2 (aa.getD (fb y) 0)) 0)^[10] i = i) &&
             (decide (i = 0) ||
               (let pi := apar.getD i 0
                decide (pi < n) &&
                decide (adist.getD pi 0 < adist.getD i 0) &&
                (decide (aa.getD pi 0 = i) || decide (fb pi = i)))))) = true)

def H2 : Prop :=
  ∀ (n : ℕ) (ga gb : ℕ → ℕ),
    0 < n →
    (∀ i < n, ga i < n) →
    (∀ i < n, gb i < n) →
    (∀ i < n, ga (ga i) = i) →
    (∀ i < n, gb (gb (gb i)) = i) →
    (∀ i < n, (fun y => ga (gb y))^[7] i = i) →
    (∀ i < n, (fun y => ga (gb (gb (ga (gb y)))))^[10] i = i) →
    (∀ i < n, ∃ w : List (Fin 3),
      w.foldr (fun step acc =>
        if step = 0 then ga acc else if step = 1 then gb acc else gb (gb acc)) 0 = i) →
    ∃ (k3 : ℕ) (fa σ σinv : ℕ → ℕ),
      3 * k3 ≤ n ∧
      let fb : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i
      let fb2 : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 0 then i + 2 else i - 1) else i
      (∀ i < n, σ i < n ∧ σinv i < n ∧ σ (σinv i) = i ∧ σinv (σ i) = i) ∧
      (∀ i < n, fa i < n) ∧
      (∀ i < n, fa (fa i) = i) ∧
      (∀ i < n, (fun y => fa (fb y))^[7] i = i) ∧
      (∀ i < n, (fun y => fa (fb2 (fa (fb y))))^[10] i = i) ∧
      (∀ i < n, ∃ w : List Bool,
        w.foldr (fun bit acc => if bit then fb acc else fa acc) 0 = i) ∧
      (∀ mword : List Bool, ∃ word : List Bool,
        ∀ i < n,
          word.foldr (fun bit acc => if bit then fb acc else fa acc) (σ i) =
          σ (mword.foldr (fun bit acc => if bit then ga (gb (gb acc)) else ga (gb acc)) i))

def H3 : Prop :=
  ∃ (n p m : ℕ), 5 ≤ n ∧ Nat.Prime p ∧ n / 2 < p ∧ p + 3 ≤ n ∧
    ∃ (ga gb : ℕ → ℕ),
      (∀ i < n, ga i < n) ∧
      (∀ i < n, gb i < n) ∧
      (∀ i < n, ga (ga i) = i) ∧
      (∀ i < n, gb (gb (gb i)) = i) ∧
      (∀ i < n, (fun y => ga (gb y))^[7] i = i) ∧
      (∀ i < n, (fun y => ga (gb (gb (ga (gb y)))))^[10] i = i) ∧
      (∀ i < n, ∃ w : List (Fin 3),
        w.foldr (fun step acc =>
          if step = 0 then ga acc else if step = 1 then gb acc else gb (gb acc)) 0 = i) ∧
      ∃ (mword : List Bool) (x : ℕ), x < n ∧
        (fun y => mword.foldr (fun bit acc => if bit then ga (gb (gb acc)) else ga (gb acc)) y)^[m] x ≠ x ∧
        (fun y => mword.foldr (fun bit acc => if bit then ga (gb (gb acc)) else ga (gb acc)) y)^[m * p] x = x

theorem main : H1 → H2 → H3 → OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hArr hConj hWit
  rcases hWit with
    ⟨n, p, m, hn, hp, hhalf, hpn, ga, gb, hga_lt, hgb_lt, hga2, hgb3, hgab7, hcomm10,
      hreach3, mword, x, hx_lt, hm_ne, hmp_eq⟩
  obtain ⟨k3, fa, σ, σinv, hk3, hσ, hfa_lt, hfa2, hfab7, hcomm10', hreach_c, hword_tr⟩ :=
    hConj n ga gb (by omega) hga_lt hgb_lt hga2 hgb3 hgab7 hcomm10 hreach3
  obtain ⟨B, aa, adist, apar, hB, haa_sz, haa_eq, hd0, hpchk, hchunks⟩ :=
    hArr n k3 p fa hn hk3 hp hfa_lt hfa2 hfab7 hcomm10' hreach_c
  obtain ⟨word, hword_conj⟩ := hword_tr mword
  let fb : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i
  let f_mod : ℕ → ℕ := fun y =>
    mword.foldr (fun bit acc => if bit then ga (gb (gb acc)) else ga (gb acc)) y
  let f_fb : ℕ → ℕ := fun y =>
    word.foldr (fun bit acc => if bit then fb acc else fa acc) y
  let f_aa : ℕ → ℕ := fun y =>
    word.foldr (fun bit acc => if bit then fb acc else aa.getD acc 0) y
  have hf_mod_lt : ∀ i < n, f_mod i < n := by
    intro i hi
    have h0 : ∀ j < n, ga (gb j) < n := fun j hj => hga_lt _ (hgb_lt j hj)
    have h1 : ∀ j < n, ga (gb (gb j)) < n := fun j hj => hga_lt _ (hgb_lt _ (hgb_lt j hj))
    exact foldr_lt h0 h1 mword i hi
  have hfb_lt : ∀ i < n, fb i < n := fb_lt hk3
  have hf_fb_lt : ∀ i < n, f_fb i < n := foldr_lt hfa_lt hfb_lt word
  have hf_aa_eq : ∀ i < n, f_aa i = f_fb i :=
    fun i hi => (foldr_congr_lt hfa_lt hfb_lt haa_eq (fun _ _ => rfl) word i hi).1
  have hword_conj' : ∀ i < n, f_fb (σ i) = σ (f_mod i) := hword_conj
  have hσx_lt : σ x < n := (hσ x hx_lt).1
  have hm_conj : f_fb^[m] (σ x) = σ (f_mod^[m] x) :=
    (iterate_conj_lt hf_mod_lt hword_conj' m x hx_lt).1
  have hm_lt : f_mod^[m] x < n :=
    (iterate_conj_lt hf_mod_lt hword_conj' m x hx_lt).2
  have hmp_conj : f_fb^[m * p] (σ x) = σ (f_mod^[m * p] x) :=
    (iterate_conj_lt hf_mod_lt hword_conj' (m * p) x hx_lt).1
  have hm_aa : f_aa^[m] (σ x) = f_fb^[m] (σ x) :=
    (iterate_congr_lt hf_fb_lt hf_aa_eq m (σ x) hσx_lt).1
  have hmp_aa : f_aa^[m * p] (σ x) = f_fb^[m * p] (σ x) :=
    (iterate_congr_lt hf_fb_lt hf_aa_eq (m * p) (σ x) hσx_lt).1
  refine ⟨k3, B, aa, adist, apar, word, σ x, m, p, hB, ?_, ?_, ?_, ?_, ?_, hd0, hpchk, ?_, ?_, ?_⟩
  · simpa [haa_sz] using hn
  · simpa [haa_sz] using hk3
  · simpa [haa_sz] using hhalf
  · simpa [haa_sz] using hpn
  · simpa [haa_sz] using hσx_lt
  · simpa [haa_sz] using hchunks
  · change f_aa^[m] (σ x) ≠ σ x
    rw [hm_aa, hm_conj]
    intro heq
    have hinv := congrArg σinv heq
    rw [(hσ _ hm_lt).2.2.2, (hσ x hx_lt).2.2.2] at hinv
    exact hm_ne hinv
  · change f_aa^[m * p] (σ x) = σ x
    rw [hmp_aa, hmp_conj, hmp_eq]

end OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
