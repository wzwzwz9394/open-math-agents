import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Conder canonical-3-cycle conjugation and executable-checker reduction for (2,3,7;10) witnesses.

Reduces `OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3` to three modular statements:
- `H1`: Automatic construction of `List ℕ` tables `(la, ldist, lpar)` passing the single Boolean
  relation/BFS checker and trial-division primality check from pointwise `(ta, tc)` hypotheses.
- `H2`: Conjugation of any canonical-3-cycle `(fa, fb)` witness satisfying `(fa ∘ fb)^7 = id` and
  `(fa ∘ fb^2 ∘ fa ∘ fb)^10 = id` onto a canonical-7-cycle `(ta, tc)` witness with word translation.
- `H3`: Existence of a Conder-form canonical-3-cycle `(2,3,7;10)` involution `fa` on `0 .. n - 1`
  that is reachable from `0` and admits a `List Bool` word exhibiting a prime `p`-cycle
  (`n / 2 < p`, `p + 3 ≤ n`).
-/

namespace OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

private lemma fb_lt {n k3 : ℕ} (hk : 3 * k3 ≤ n) :
    ∀ i < n, (if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i) < n := by
  intro i hi
  by_cases h1 : i < 3 * k3
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i % 3 = 2
    · simp only [h2, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]; exact hi

private lemma tc_lt {n k : ℕ} (hk : 7 * k ≤ n) :
    ∀ i < n, (if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i) < n := by
  intro i hi
  by_cases h1 : i < 7 * k
  · simp only [h1, ↓reduceIte]
    by_cases h2 : i % 7 = 6
    · simp only [h2, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]; omega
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
  ∀ (n k p : ℕ) (ta : ℕ → ℕ),
    5 ≤ n → 7 * k ≤ n → Nat.Prime p →
    let tc : ℕ → ℕ := fun i => if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i
    let tc3 : ℕ → ℕ := fun i => if i < 7 * k then i - i % 7 + (i % 7 + 3) % 7 else i
    (∀ i < n, ta i < n) →
    (∀ i < n, ta (ta i) = i) →
    (∀ i < n, (fun y => ta (tc y))^[3] i = i) →
    (∀ i < n, (fun y => ta (tc3 y))^[10] i = i) →
    (∀ i < n, ∃ w : List Bool,
      w.foldr (fun bit acc => if bit then tc acc else ta acc) 0 = i) →
    ∃ (la ldist lpar : List ℕ),
      la.length = n ∧
      (∀ i < n, la.getD i 0 = ta i) ∧
      ldist.getD 0 0 = 0 ∧
      (decide (2 ≤ p) &&
        (List.range (Nat.sqrt p + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))) = true ∧
      (List.range n).all (fun i =>
        let ai := la.getD i 0
        decide (ai < n) &&
        decide (la.getD ai 0 = i) &&
        decide ((fun y => la.getD (tc y) 0)^[3] i = i) &&
        decide ((fun y => la.getD (tc3 y) 0)^[10] i = i) &&
        (decide (i = 0) ||
          (let pi := lpar.getD i 0
           decide (pi < n) &&
           decide (ldist.getD pi 0 < ldist.getD i 0) &&
           (decide (la.getD pi 0 = i) || decide (tc pi = i))))) = true

def H2 : Prop :=
  ∀ (n k3 : ℕ) (fa : ℕ → ℕ),
    0 < n → 3 * k3 ≤ n →
    let fb : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i
    let fb2 : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 0 then i + 2 else i - 1) else i
    (∀ i < n, fa i < n) →
    (∀ i < n, fa (fa i) = i) →
    (∀ i < n, (fun y => fa (fb y))^[7] i = i) →
    (∀ i < n, (fun y => fa (fb2 (fa (fb y))))^[10] i = i) →
    (∀ i < n, ∃ w : List Bool,
      w.foldr (fun bit acc => if bit then fb acc else fa acc) 0 = i) →
    ∃ (k : ℕ) (ta σ σinv : ℕ → ℕ),
      7 * k ≤ n ∧
      let tc : ℕ → ℕ := fun i => if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i
      let tc3 : ℕ → ℕ := fun i => if i < 7 * k then i - i % 7 + (i % 7 + 3) % 7 else i
      (∀ i < n, σ i < n ∧ σinv i < n ∧ σ (σinv i) = i ∧ σinv (σ i) = i) ∧
      (∀ i < n, ta i < n) ∧
      (∀ i < n, ta (ta i) = i) ∧
      (∀ i < n, (fun y => ta (tc y))^[3] i = i) ∧
      (∀ i < n, (fun y => ta (tc3 y))^[10] i = i) ∧
      (∀ i < n, ∃ w : List Bool,
        w.foldr (fun bit acc => if bit then tc acc else ta acc) 0 = i) ∧
      (∀ word : List Bool, ∃ word' : List Bool,
        ∀ i < n,
          word'.foldr (fun bit acc => if bit then tc acc else ta acc) (σ i) =
          σ (word.foldr (fun bit acc => if bit then fb acc else fa acc) i))

def H3 : Prop :=
  ∃ (n k3 p m : ℕ), 5 ≤ n ∧ 3 * k3 ≤ n ∧ Nat.Prime p ∧ n / 2 < p ∧ p + 3 ≤ n ∧
    let fb : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i
    let fb2 : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 0 then i + 2 else i - 1) else i
    ∃ (fa : ℕ → ℕ),
      (∀ i < n, fa i < n) ∧
      (∀ i < n, fa (fa i) = i) ∧
      (∀ i < n, (fun y => fa (fb y))^[7] i = i) ∧
      (∀ i < n, (fun y => fa (fb2 (fa (fb y))))^[10] i = i) ∧
      (∀ i < n, ∃ w : List Bool,
        w.foldr (fun bit acc => if bit then fb acc else fa acc) 0 = i) ∧
      ∃ (word : List Bool) (x : ℕ), x < n ∧
        (fun y => word.foldr (fun bit acc => if bit then fb acc else fa acc) y)^[m] x ≠ x ∧
        (fun y => word.foldr (fun bit acc => if bit then fb acc else fa acc) y)^[m * p] x = x

theorem main : H1 → H2 → H3 → OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hChk hConj hWit
  rcases hWit with
    ⟨n, k3, p, m, hn, hk3, hp, hhalf, hpn, fa, hfa_lt, hfa2, hfab7, hcomm10, hreach,
      word, x, hx_lt, hwm_ne, hwmp_eq⟩
  let fb : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i
  obtain ⟨k, ta, σ, σinv, h7k, hσ, hta_lt, hta2, htac3, htac3_10, hreach_c, hword_tr⟩ :=
    hConj n k3 fa (by omega) hk3 hfa_lt hfa2 hfab7 hcomm10 hreach
  let tc : ℕ → ℕ := fun i => if i < 7 * k then (if i % 7 = 6 then i - 6 else i + 1) else i
  obtain ⟨la, ldist, lpar, hla_len, hla_eq, hd0, hpchk, hall⟩ :=
    hChk n k p ta hn h7k hp hta_lt hta2 htac3 htac3_10 hreach_c
  obtain ⟨word', hword_conj⟩ := hword_tr word
  let f_ab : ℕ → ℕ := fun y => word.foldr (fun bit acc => if bit then fb acc else fa acc) y
  let f_tc : ℕ → ℕ := fun y => word'.foldr (fun bit acc => if bit then tc acc else ta acc) y
  let f_la : ℕ → ℕ := fun y => word'.foldr (fun bit acc => if bit then tc acc else la.getD acc 0) y
  have hf_ab_lt : ∀ i < n, f_ab i < n := foldr_lt hfa_lt (fb_lt hk3) word
  have htc_lt : ∀ i < n, tc i < n := tc_lt h7k
  have hf_tc_lt : ∀ i < n, f_tc i < n := foldr_lt hta_lt htc_lt word'
  have hf_la_eq : ∀ i < n, f_la i = f_tc i :=
    fun i hi => (foldr_congr_lt hta_lt htc_lt hla_eq (fun _ _ => rfl) word' i hi).1
  have hword_conj' : ∀ i < n, f_tc (σ i) = σ (f_ab i) := hword_conj
  have hσx_lt : σ x < n := (hσ x hx_lt).1
  have hm_conj : f_tc^[m] (σ x) = σ (f_ab^[m] x) := (iterate_conj_lt hf_ab_lt hword_conj' m x hx_lt).1
  have hm_lt : f_ab^[m] x < n := (iterate_conj_lt hf_ab_lt hword_conj' m x hx_lt).2
  have hmp_conj : f_tc^[m * p] (σ x) = σ (f_ab^[m * p] x) :=
    (iterate_conj_lt hf_ab_lt hword_conj' (m * p) x hx_lt).1
  have hm_la : f_la^[m] (σ x) = f_tc^[m] (σ x) :=
    (iterate_congr_lt hf_tc_lt hf_la_eq m (σ x) hσx_lt).1
  have hmp_la : f_la^[m * p] (σ x) = f_tc^[m * p] (σ x) :=
    (iterate_congr_lt hf_tc_lt hf_la_eq (m * p) (σ x) hσx_lt).1
  refine ⟨k, la, ldist, lpar, word', σ x, m, p, ?_, ?_, ?_, ?_, ?_, hd0, hpchk, ?_, ?_, ?_⟩
  · simpa [hla_len] using hn
  · simpa [hla_len] using h7k
  · simpa [hla_len] using hhalf
  · simpa [hla_len] using hpn
  · simpa [hla_len] using hσx_lt
  · simpa [hla_len] using hall
  · change f_la^[m] (σ x) ≠ σ x
    rw [hm_la, hm_conj]
    intro heq
    have hinv := congrArg σinv heq
    rw [(hσ _ hm_lt).2.2.2, (hσ x hx_lt).2.2.2] at hinv
    exact hwm_ne hinv
  · change f_la^[m * p] (σ x) = σ x
    rw [hmp_la, hmp_conj, hwmp_eq]

end OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
