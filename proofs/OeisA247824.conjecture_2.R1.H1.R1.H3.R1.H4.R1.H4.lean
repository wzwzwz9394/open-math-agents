import OMAReductions.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1_H4_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.PrimeCounting

-- Step OeisA247824.conjecture_2.R1.H1.R1.H3.R1.H4.R1.H4: hypothesis H4 of reduction OeisA247824.conjecture_2.R1.H1.R1.H3.R1.H4.R1
-- Credit: @waleed2247
-- Segmented bitwise sieve, popcount, and Legendre identity adapted from @tushargupta-hy and @tharunekam.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA247824.conjecture_2.R1.H1.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.H2.lean

namespace A247824H4Band
open Finset

/- ### 1. Bit-packed odd segmented sieve (adapted from H2Seg / H2Enum / H2Pop / H2Count) -/

private def periodic (step : ℕ) : ℕ → ℕ
  | 0 => 1
  | depth + 1 =>
    let below := periodic step depth
    Nat.lor below (Nat.shiftLeft below (Nat.mul step (Nat.pow 2 depth)))

private theorem testBit_periodic {step : ℕ} (hstep : 0 < step) (depth k : ℕ) :
    (periodic step depth).testBit k =
      decide (k < step * 2 ^ depth ∧ k % step = 0) := by
  induction depth generalizing k with
  | zero =>
    simp only [periodic, pow_zero, Nat.mul_one]
    have hone : (1 : ℕ).testBit k = decide (k = 0) := by
      simpa [eq_comm] using (Nat.testBit_two_pow (n := 0) (m := k))
    rw [hone]
    by_cases h : k < step
    · simp [h, Nat.mod_eq_of_lt h]
    · have hk : k ≠ 0 := by omega
      simp [h, hk]
  | succ depth ih =>
    let span := step * 2 ^ depth
    have hspan : span % step = 0 := by simp [span]
    have hdouble : step * 2 ^ (depth + 1) = span + span := by
      simp only [span, pow_succ, Nat.mul_two, Nat.mul_add]
    have hl : Nat.lor (periodic step depth) (Nat.shiftLeft (periodic step depth)
        (Nat.mul step (Nat.pow 2 depth))) =
        (periodic step depth) ||| ((periodic step depth) <<< (step * 2 ^ depth)) := rfl
    simp only [periodic]
    rw [hl]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ih, hdouble]
    change
      (decide (k < span ∧ k % step = 0) ||
        (decide (span ≤ k) && decide (k - span < span ∧ (k - span) % step = 0))) =
        decide (k < span + span ∧ k % step = 0)
    by_cases hk : k < span
    · have hk' : ¬span ≤ k := by omega
      have hk'' : k < span + span := by omega
      simp [hk, hk', hk'']
    · have hle : span ≤ k := by omega
      have heq : (k - span) % step = k % step := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        simp [Nat.add_mod, hspan]
      have hiff : (k - span < span) ↔ (k < span + span) := by omega
      simp [hk, hle, heq, hiff]

private def cpat (p depth len : ℕ) : ℕ :=
  Nat.xor (periodic p depth) (Nat.sub (Nat.pow 2 len) 1)

private theorem testBit_cpat {p depth len k : ℕ} (hp : 0 < p) (hlen : len ≤ p * 2 ^ depth)
    (hk : k < len) : (cpat p depth len).testBit k = decide (¬ p ∣ k) := by
  have h : cpat p depth len = periodic p depth ^^^ (2 ^ len - 1) := rfl
  rw [h, Nat.testBit_xor, testBit_periodic hp, Nat.testBit_two_pow_sub_one]
  have hk2 : k < p * 2 ^ depth := lt_of_lt_of_le hk hlen
  by_cases hd : p ∣ k
  · simp [hk, hk2, hd, Nat.mod_eq_zero_of_dvd hd]
  · have : k % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    simp [hk, hk2, hd, this]

private theorem dvd_odd_iff {p A j : ℕ} (hp : p % 2 = 1) :
    p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) % p := by
  have hp1 : 0 < p := by omega
  have key : 2 * (j + (A + (p + 1) / 2)) = (2 * (A + j) + 1) + p := by omega
  have hcop : Nat.Coprime p 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact Nat.odd_iff.mpr hp
  have h1 : p ∣ 2 * (A + j) + 1 ↔ p ∣ j + (A + (p + 1) / 2) := by
    constructor
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := by rw [key]; exact dvd_add h dvd_rfl
      exact hcop.dvd_of_dvd_mul_left this
    · intro h
      have : p ∣ 2 * (j + (A + (p + 1) / 2)) := dvd_mul_of_dvd_right h 2
      rw [key] at this
      exact (Nat.dvd_add_right dvd_rfl).mp (by simpa [add_comm] using this)
  rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
    Nat.add_mod j ((A + (p + 1) / 2) % p), Nat.mod_mod]

private def clr (A s p depth S : ℕ) : ℕ :=
  Nat.land s (Nat.shiftRight (cpat p depth (Nat.add S p)) (Nat.mod (Nat.add A (Nat.div (Nat.add p 1) 2)) p))

private theorem testBit_clr {A s p depth S j : ℕ} (hp : p % 2 = 1) (hlen : S + p ≤ p * 2 ^ depth)
    (hj : j < S) :
    (clr A s p depth S).testBit j = (s.testBit j && decide (¬ p ∣ 2 * (A + j) + 1)) := by
  have hp1 : 0 < p := by omega
  have hr : (A + (p + 1) / 2) % p < p := Nat.mod_lt _ hp1
  have hc : clr A s p depth S = s &&& (cpat p depth (S + p) >>> ((A + (p + 1) / 2) % p)) := rfl
  rw [hc, Nat.testBit_and, Nat.testBit_shiftRight, testBit_cpat hp1 hlen (by omega)]
  have := (dvd_odd_iff (A := A) (j := j) hp)
  rw [add_comm j] at this
  simp only [this]

private def sieveSeg (A S : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => sieveSeg A S t
      (Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1)))

private def ValidPat (S : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 % 2 = 1 ∧ ∃ depth, S + e.1 ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth (S + e.1)

private theorem testBit_sieveSeg {A S j : ℕ} (hj : j < S) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidPat S e) →
    ((sieveSeg A S L s).testBit j = true ↔
      (s.testBit j = true ∧ ∀ e ∈ L, ¬ e.1 ∣ 2 * (A + j) + 1)) := by
  intro L
  induction L with
  | nil => intro s _; simp [sieveSeg]
  | cons e t ih =>
    intro s hv
    obtain ⟨hodd, depth, hlen, hpat⟩ := hv e (by simp)
    have hstep : Nat.land s (Nat.shiftRight e.2 (Nat.mod (Nat.add A (Nat.div (Nat.add e.1 1) 2)) e.1))
        = clr A s e.1 depth S := by
      rw [hpat]; rfl
    simp only [sieveSeg]
    rw [hstep, ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he')),
      testBit_clr hodd hlen hj]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
    tauto

/- ### 2. Bit-index enumeration and prime-list generation -/

private noncomputable def enumAcc (d : ℕ) : ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun m off acc => Bool.rec (List.cons off acc) acc (Nat.beq m 0))
    (fun d ih m off acc => Bool.rec
      (ih (Nat.mod m (Nat.pow 2 (Nat.pow 2 d))) off
        (ih (Nat.shiftRight m (Nat.pow 2 d)) (Nat.add off (Nat.pow 2 d)) acc)) acc (Nat.beq m 0)) d

private theorem beq_rec {α : Type} (m : ℕ) (a b : α) :
    Bool.rec (motive := fun _ => α) a b (Nat.beq m 0) = if m = 0 then b else a := by
  by_cases h : m = 0
  · subst h; rfl
  · have hb : Nat.beq m 0 = false := by
      cases h' : Nat.beq m 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h') h
    rw [hb, if_neg h]

private theorem enumAcc_zero (m off : ℕ) (acc : List ℕ) :
    enumAcc 0 m off acc = if m = 0 then acc else off :: acc := beq_rec m _ _

private theorem enumAcc_succ (d m off : ℕ) (acc : List ℕ) :
    enumAcc (d + 1) m off acc = if m = 0 then acc else
      enumAcc d (m % 2 ^ 2 ^ d) off (enumAcc d (m >>> 2 ^ d) (off + 2 ^ d) acc) :=
  beq_rec m _ _

private theorem enumAcc_spec : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d →
    ∀ i, i ∈ enumAcc d m off acc ↔ (off ≤ i ∧ m.testBit (i - off) = true) ∨ i ∈ acc := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm i
    have hm1 : m = 0 ∨ m = 1 := by simp at hm; omega
    rw [enumAcc_zero]
    rcases hm1 with rfl | rfl
    · simp
    · simp only [one_ne_zero, if_false, List.mem_cons]
      constructor
      · rintro (h | h)
        · left; subst h; simp
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · left
          rcases Nat.eq_or_lt_of_le h1 with h | h
          · exact h.symm
          · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2; omega
        · right; exact h
  | succ d ih =>
    intro m off acc hm i
    rw [enumAcc_succ]
    by_cases h0 : m = 0
    · subst h0; simp
    · rw [if_neg h0]
      have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      rw [ih _ _ _ hlo, ih _ _ _ hhi]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      constructor
      · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | h))
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          left; exact ⟨h1, h2.2⟩
        · left; refine ⟨by have := Nat.zero_le (2 ^ d); omega, ?_⟩
          have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
          rw [this] at h2; exact h2
        · right; exact h
      · rintro (⟨h1, h2⟩ | h)
        · by_cases hlt : i - off < 2 ^ d
          · left; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, hlt, h2⟩
          · right; left
            refine ⟨by omega, ?_⟩
            have : 2 ^ d + (i - (off + 2 ^ d)) = i - off := by have := Nat.zero_le (2 ^ d); omega
            rw [this]; exact h2
        · right; right; exact h

private theorem enumAcc_nodup : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d →
    acc.Nodup → (∀ j ∈ acc, off + 2 ^ d ≤ j) →
    (enumAcc d m off acc).Nodup ∧ ∀ j ∈ enumAcc d m off acc, off ≤ j := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm hnd hge
    have hm1 : m = 0 ∨ m = 1 := by simp at hm; omega
    rw [enumAcc_zero]
    rcases hm1 with rfl | rfl
    · exact ⟨hnd, fun j hj => by have := hge j hj; omega⟩
    · simp only [one_ne_zero, if_false, List.nodup_cons, List.mem_cons]
      refine ⟨⟨fun h => by have := hge off h; omega, hnd⟩, fun j hj => ?_⟩
      rcases hj with rfl | hj
      · exact le_rfl
      · have := hge j hj; omega
  | succ d ih =>
    intro m off acc hm hnd hge
    rw [enumAcc_succ]
    by_cases h0 : m = 0
    · subst h0
      exact ⟨hnd, fun j hj => le_trans (Nat.le_add_right _ _) (hge j hj)⟩
    · rw [if_neg h0]
      have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by
        rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      obtain ⟨hnd1, hge1⟩ := ih _ (off + 2 ^ d) acc hhi hnd
        (fun j hj => by have := hge j hj; rw [h2] at this; linarith)
      exact ih _ off _ hlo hnd1 hge1

/- ### 3. Exact popcount via modular digit sum (H2Pop + H1P2E) -/

private def cntBits (s N : ℕ) : ℕ := ((range N).filter (fun i => s.testBit i)).card

private theorem bitIndices_length_eq {t N : ℕ} (hN : t < 2 ^ N) :
    t.bitIndices.length = cntBits t N := by
  unfold cntBits
  rw [← List.toFinset_card_of_nodup Nat.bitIndices_nodup]
  congr 1
  ext i
  simp only [List.mem_toFinset, Nat.mem_bitIndices, mem_filter, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hN
      (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    exact Bool.false_ne_true h
  · exact fun h => h.2

private theorem modEq_count {g M t N : ℕ} (hg : 2 ^ g ≡ 1 [MOD M])
    (hbits : ∀ i, t.testBit i = true → g ∣ i) (hN : t < 2 ^ N) :
    t ≡ cntBits t N [MOD M] := by
  rw [← bitIndices_length_eq hN]
  conv_lhs => rw [← Nat.sum_map_two_pow_bitIndices t]
  have hall : ∀ i ∈ t.bitIndices, g ∣ i := fun i hi => hbits i (Nat.mem_bitIndices.mp hi)
  generalize t.bitIndices = L at hall ⊢
  induction L with
  | nil => simp; rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    obtain ⟨c, hc⟩ := hall a (by simp)
    have h1 : 2 ^ a ≡ 1 [MOD M] := by
      rw [hc, pow_mul]
      simpa using hg.pow c
    have h2 := ih (fun i hi => hall i (List.mem_cons_of_mem _ hi))
    rw [add_comm L.length 1]
    exact h1.add h2

private def classPart (s g W r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft (periodic g W) r)) r

private theorem testBit_classPart {s g W r i : ℕ} (hg : 0 < g) :
    (classPart s g W r).testBit i =
      (s.testBit (i + r) && decide (i < g * 2 ^ W ∧ i % g = 0)) := by
  have h : classPart s g W r = (s &&& (periodic g W <<< r)) >>> r := rfl
  rw [h, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    testBit_periodic hg]
  simp
  rw [add_comm r i]

private theorem cnt_classPart {s g W r : ℕ} (hg : 0 < g) (hr : r < g) :
    cntBits (classPart s g W r) (g * 2 ^ W) =
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = r)).card := by
  unfold cntBits
  apply card_bij (fun i _ => i + r)
  · intro i hi
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq] at hi ⊢
    obtain ⟨_, h1, h2, h3⟩ := hi
    have hdiv : g ∣ g * 2 ^ W := dvd_mul_right _ _
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
    obtain ⟨d, hd⟩ := hdiv
    refine ⟨?_, h1, ?_⟩
    · have : c < d := by
        by_contra hcd
        have : g * d ≤ g * c := Nat.mul_le_mul_left g (by omega)
        omega
      have : g * c + g ≤ g * d := by nlinarith
      omega
    · rw [hc, Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · intro a _ b _ h; omega
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    obtain ⟨h1, h2, h3⟩ := hk
    have hkr : r ≤ k := by
      have := Nat.mod_le k g; omega
    refine ⟨k - r, ?_, by omega⟩
    simp only [mem_filter, mem_range, testBit_classPart hg, Bool.and_eq_true,
      decide_eq_true_eq, Nat.sub_add_cancel hkr]
    refine ⟨by omega, h2, by omega, ?_⟩
    have := Nat.div_add_mod k g
    have : k - r = g * (k / g) := by omega
    rw [this, Nat.mul_mod_right]

private def classSum (s g W : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.add (classSum s g W r) (classPart s g W r)

private theorem classSum_modEq {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    ∀ n, n ≤ g → classSum s g W n ≡
      ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card [MOD M] := by
  intro n
  induction n with
  | zero => intro _; simp [classSum]; rfl
  | succ n ih =>
    intro hn
    have hbits : ∀ i, (classPart s g W n).testBit i = true → g ∣ i := by
      intro i hi
      rw [testBit_classPart hg] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      exact Nat.dvd_of_mod_eq_zero hi.2.2
    have hlt : classPart s g W n < 2 ^ (g * 2 ^ W) := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      rw [testBit_classPart hg]
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    have hpart := (modEq_count hgM hbits hlt)
    rw [cnt_classPart hg (by omega)] at hpart
    have hsplit : ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n + 1)).card =
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g < n)).card +
        ((range (g * 2 ^ W)).filter (fun k => s.testBit k ∧ k % g = n)).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext k; simp only [mem_filter, mem_union]
        by_cases hb : s.testBit k = true
        · simp [hb]; omega
        · simp [hb]
      · rw [disjoint_filter]; intro k _ h1 h2; omega
    rw [hsplit]
    exact (ih (by omega)).add hpart

private theorem classSum_count {s g W M : ℕ} (hg : 0 < g) (hgM : 2 ^ g ≡ 1 [MOD M]) :
    classSum s g W g ≡ cntBits s (g * 2 ^ W) [MOD M] := by
  have := classSum_modEq (s := s) (W := W) hg hgM g le_rfl
  unfold cntBits
  convert this using 2
  ext k; simp only [mem_filter]
  constructor
  · intro h; exact ⟨h.1, h.2, Nat.mod_lt _ hg⟩
  · intro h; exact ⟨h.1, h.2.1⟩

private theorem cntBits_congr {u a N1 N2 : ℕ} (hu : u < 2 ^ a) (h1 : a ≤ N1) (h2 : a ≤ N2) :
    cntBits u N1 = cntBits u N2 := by
  have key : ∀ N, a ≤ N → cntBits u N = cntBits u a := by
    intro N hN
    unfold cntBits
    congr 1
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨hi, hb⟩
      refine ⟨?_, hb⟩
      by_contra hia
      push Not at hia
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) hia))
      rw [this] at hb; exact absurd hb (by simp)
    · rintro ⟨hi, hb⟩; exact ⟨by omega, hb⟩
  rw [key N1 h1, key N2 h2]

private theorem cntBits_le {u a : ℕ} : cntBits u a ≤ a := by
  unfold cntBits
  exact (card_filter_le _ _).trans_eq (card_range _)

private def classPartP (s p : ℕ) (r : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land s (Nat.shiftLeft p r)) r

private theorem classPartP_eq (s g W r : ℕ) :
    classPartP s (periodic g W) r = classPart s g W r := rfl

private def classSumP (s p : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => Nat.add (classSumP s p r) (classPartP s p r)

private theorem classSumP_eq (s g W : ℕ) : ∀ n, classSumP s (periodic g W) n = classSum s g W n
  | 0 => rfl
  | r + 1 => by simp only [classSumP, classSum, classSumP_eq s g W r, classPartP_eq]

private def ecnt262P (p19 u : ℕ) : ℕ :=
  classSumP u p19 19 % 524287

private theorem ecnt262P_spec {u l N : ℕ} (hu : u < 2 ^ l) (hl : l ≤ 262144) (hN : l ≤ N) :
    ecnt262P (periodic 19 15) u = cntBits u N := by
  unfold ecnt262P
  rw [classSumP_eq]
  have hg : 0 < 19 := by decide
  have hgM : 2 ^ 19 ≡ 1 [MOD 524287] := by decide
  have h := classSum_count (s := u) (W := 15) hg hgM
  have hW : 262144 ≤ 19 * 2 ^ 15 := by decide
  have hc : cntBits u (19 * 2 ^ 15) = cntBits u N := cntBits_congr hu (by omega) hN
  have hb : cntBits u N ≤ l := by
    rw [cntBits_congr hu hN le_rfl]; exact cntBits_le
  rw [hc] at h
  unfold Nat.ModEq at h
  rw [h, Nat.mod_eq_of_lt (by omega)]

/- ### 4. Legendre sieve-survival correspondence and relative prime counts -/

private def Surv (k n : ℕ) : Prop := ∀ m < k, 2 ≤ m → ¬ m ∣ n
private instance (k n : ℕ) : Decidable (Surv k n) := by unfold Surv; infer_instance

private def Complete (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ L, 3 ≤ e.1 ∧ e.1 < k) ∧ (∀ p, p.Prime → 3 ≤ p → p < k → ∃ e ∈ L, e.1 = p)

private theorem surv_iff {k n : ℕ} {L : List (ℕ × ℕ)} (_hk : 3 ≤ k) (hn : n % 2 = 1)
    (hL : Complete k L) : (∀ e ∈ L, ¬ e.1 ∣ n) ↔ Surv k n := by
  constructor
  · intro h m hm h2 hdvd
    have hm1 : m ≠ 1 := by omega
    have hq := Nat.minFac_prime hm1
    have hqm := Nat.minFac_le (show 0 < m by omega)
    have hqn : m.minFac ∣ n := (Nat.minFac_dvd m).trans hdvd
    by_cases h2q : m.minFac = 2
    · rw [h2q] at hqn; omega
    · have h3 : 3 ≤ m.minFac := by have := hq.two_le; omega
      obtain ⟨e, he, hep⟩ := hL.2 _ hq h3 (by omega)
      exact h e he (hep ▸ hqn)
  · intro h e he hdvd
    exact h e.1 (hL.1 e he).2 (by have := (hL.1 e he).1; omega) hdvd

private theorem surv_prime {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n < k ^ 2) :
    Surv k n ↔ n.Prime := by
  constructor
  · intro h
    have hn1 : n ≠ 1 := by omega
    have hmf := Nat.minFac_prime hn1
    have hge : k ≤ n.minFac := by
      by_contra hlt
      exact h n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega) hnp
    have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
    omega
  · intro hp m hm h2 hd
    rcases (Nat.dvd_prime hp).mp hd with c | c <;> omega

private theorem seg_count {A S t k : ℕ} {L : List (ℕ × ℕ)} (hk : 3 ≤ k) (ht : t ≤ S)
    (hv : ∀ e ∈ L, ValidPat S e) (hL : Complete k L) :
    cntBits (sieveSeg A S L (2 ^ S - 1) % 2 ^ t) S =
      ((Ico A (A + t)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold cntBits
  apply card_bij (fun j _ => A + j)
  · intro j hj
    simp only [mem_filter, mem_range, mem_Ico, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq] at hj ⊢
    obtain ⟨_, hjt, hbit⟩ := hj
    have hjS : j < S := by omega
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one] at hbit
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have := (surv_iff hk (by omega) hL).mp hbit.2
    simpa using this
  · intro a _ b _ h; omega
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, h3⟩ := hi
    refine ⟨i - A, ?_, by omega⟩
    simp only [mem_filter, mem_range, Nat.testBit_mod_two_pow, Bool.and_eq_true,
      decide_eq_true_eq]
    have hjS : i - A < S := by omega
    refine ⟨by omega, by omega, ?_⟩
    rw [testBit_sieveSeg hjS L _ hv, Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have : A + (i - A) = i := by omega
    rw [this]
    exact (surv_iff hk (by omega) hL).mpr h3

private def depthOf (S p : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div (Nat.add S p) p)) 1

private def oddPats (S k : ℕ) : List (ℕ × ℕ) :=
  ((List.range k).filter (fun m => Nat.ble 3 m && Nat.beq (Nat.mod m 2) 1)).map
    (fun p => (p, cpat p (depthOf S p) (Nat.add S p)))

private theorem mem_oddPats {S k : ℕ} {e : ℕ × ℕ} (he : e ∈ oddPats S k) :
    ∃ p, p < k ∧ 3 ≤ p ∧ p % 2 = 1 ∧ e = (p, cpat p (depthOf S p) (Nat.add S p)) := by
  unfold oddPats at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  obtain ⟨hpk, hb⟩ := List.mem_filter.mp hp
  rw [Bool.and_eq_true] at hb
  exact ⟨p, List.mem_range.mp hpk, Nat.le_of_ble_eq_true hb.1, Nat.eq_of_beq_eq_true hb.2, rfl⟩

private theorem oddPats_valid (S k : ℕ) : ∀ e ∈ oddPats S k, ValidPat S e := by
  intro e he
  obtain ⟨p, _, h3, hodd, rfl⟩ := mem_oddPats he
  refine ⟨hodd, depthOf S p, ?_, rfl⟩
  have hp : 0 < p := by omega
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1

private theorem oddPats_complete {S k : ℕ} : Complete k (oddPats S k) := by
  constructor
  · intro e he
    obtain ⟨p, hk, h3, _, rfl⟩ := mem_oddPats he
    exact ⟨h3, hk⟩
  · intro p hp h3 hk
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold oddPats
    apply List.mem_map.mpr
    refine ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hk, ?_⟩, rfl⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq.mpr h3, Nat.beq_eq.mpr hodd⟩

private def oddTab (S k : ℕ) : ℕ := sieveSeg 0 S (oddPats S k) (Nat.sub (Nat.pow 2 S) 1)

private noncomputable def lmapN (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun a _ ih => f a :: ih) l

private theorem lmapN_eq (f : ℕ → ℕ) (l : List ℕ) : lmapN f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmapN] at ih ⊢; rw [List.map_cons, ← ih]

private noncomputable def primesE (S k a b d : ℕ) : List ℕ :=
  lmapN (fun j => Nat.add (Nat.mul 2 (Nat.add (Nat.div a 2) j)) 1)
    (enumAcc d (Nat.mod (Nat.shiftRight (oddTab S k) (Nat.div a 2))
      (Nat.pow 2 (Nat.sub (Nat.div b 2) (Nat.div a 2)))) 0 [])

private theorem primesE_spec {S k a b d : ℕ} (hk : 3 ≤ k) (hka : k ≤ a) (hb : b ≤ k ^ 2)
    (hS : b / 2 ≤ S) (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesE S k a b d).Nodup ∧ ∀ p, p ∈ primesE S k a b d ↔ p.Prime ∧ a ≤ p ∧ p < b := by
  set lo := a / 2 with hlo
  set len := b / 2 - a / 2 with hlen
  set m := (oddTab S k >>> lo) % 2 ^ len with hm
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hspec := enumAcc_spec d m 0 [] hlt
  have hnd := (enumAcc_nodup d m 0 [] hlt List.nodup_nil (by simp)).1
  have heq : primesE S k a b d = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesE; rw [lmapN_eq]; rfl
  rw [heq]
  refine ⟨hnd.map (fun i j h => by simp at h; omega), ?_⟩
  intro p
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [hspec] at hj
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false] at hj
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
    obtain ⟨hjl, hbit⟩ := hj
    have hjS : lo + j < S := by omega
    unfold oddTab at hbit
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one] at hbit
    rw [zero_add] at hbit
    have hsurv := (surv_iff hk (by omega) oddPats_complete).mp hbit.2
    have h1 : a ≤ 2 * (lo + j) + 1 := by omega
    have h2 : 2 * (lo + j) + 1 < b := by omega
    exact ⟨(surv_prime (by omega) (by omega) (by omega)).mp hsurv, h1, h2⟩
  · rintro ⟨hp, h1, h2⟩
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact h
    refine ⟨p / 2 - lo, ?_, by omega⟩
    rw [hspec]
    simp only [Nat.sub_zero, zero_le, true_and, List.not_mem_nil, or_false]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have hjS : lo + (p / 2 - lo) < S := by omega
    unfold oddTab
    rw [show Nat.sub (Nat.pow 2 S) 1 = 2 ^ S - 1 from rfl,
      testBit_sieveSeg hjS _ _ (oddPats_valid S k), Nat.testBit_two_pow_sub_one]
    refine ⟨by simp; omega, ?_⟩
    have heq2 : 2 * (0 + (lo + (p / 2 - lo))) + 1 = p := by omega
    rw [heq2]
    exact (surv_iff hk hodd oddPats_complete).mpr
      ((surv_prime (by omega) (by omega) (by omega)).mpr hp)

private theorem range_append {l1 l2 : List ℕ} {a b c : ℕ}
    (h1 : l1.Nodup ∧ ∀ p, p ∈ l1 ↔ p.Prime ∧ a ≤ p ∧ p < b)
    (h2 : l2.Nodup ∧ ∀ p, p ∈ l2 ↔ p.Prime ∧ b ≤ p ∧ p < c) (hab : a ≤ b) (hbc : b ≤ c) :
    (l1 ++ l2).Nodup ∧ ∀ p, p ∈ l1 ++ l2 ↔ p.Prime ∧ a ≤ p ∧ p < c := by
  refine ⟨List.nodup_append.mpr ⟨h1.1, h2.1, ?_⟩, ?_⟩
  · intro p hp q hq hpq
    have := ((h1.2 p).mp hp).2.2; have := ((h2.2 q).mp hq).2.1; omega
  · intro p
    rw [List.mem_append, h1.2, h2.2]
    constructor
    · rintro (⟨h, h3, h4⟩ | ⟨h, h3, h4⟩) <;> exact ⟨h, by omega, by omega⟩
    · rintro ⟨h, h3, h4⟩
      by_cases hpb : p < b
      · exact Or.inl ⟨h, h3, hpb⟩
      · exact Or.inr ⟨h, by omega, h4⟩

private theorem small_primes (b : ℕ) (l : List ℕ) (hb : b ≤ 64)
    (h : ∀ p < 64, (p ∈ l ↔ (Nat.Prime p ∧ 3 ≤ p ∧ p < b))) (hl : ∀ p ∈ l, p < 64)
    (hnd : l.Nodup) :
    l.Nodup ∧ ∀ p, p ∈ l ↔ p.Prime ∧ 3 ≤ p ∧ p < b := by
  refine ⟨hnd, fun p => ?_⟩
  by_cases hp : p < 64
  · exact h p hp
  · constructor
    · intro hm; exact absurd (hl p hm) hp
    · rintro ⟨_, _, h3⟩; omega

/- ### 5. Relative prime count and single-pass shared-pattern segment walker -/

private def relFc (k A0 n : ℕ) : ℕ :=
  ((Ico A0 (A0 + n)).filter (fun i => Surv k (2 * i + 1))).card

private theorem relFc_add (k A0 a b : ℕ) :
    relFc k A0 (a + b) = relFc k A0 a + ((Ico (A0 + a) (A0 + a + b)).filter (fun i => Surv k (2 * i + 1))).card := by
  unfold relFc
  have h1 : Ico A0 (A0 + (a + b)) = Ico A0 (A0 + a) ∪ Ico (A0 + a) (A0 + a + b) := by
    ext i; simp only [mem_Ico, mem_union]; omega
  have h2 : Disjoint (Ico A0 (A0 + a)) (Ico (A0 + a) (A0 + a + b)) := by
    rw [disjoint_left]; intro i hi1 hi2; simp only [mem_Ico] at hi1 hi2; omega
  rw [h1, filter_union, card_union_of_disjoint (disjoint_filter_filter h2)]

private theorem primeCounting_sub_eq_relFc {k A0 z : ℕ} (hk : 3 ≤ k)
    (hA0 : k ≤ 2 * A0) (hlo : 2 * A0 ≤ z) (hhi : z < k ^ 2) :
    Nat.primeCounting z - Nat.primeCounting' (2 * A0) = relFc k A0 ((z + 1) / 2 - A0) := by
  have h_eq : Nat.primeCounting z - Nat.primeCounting' (2 * A0) =
      ((Ico (2 * A0) (z + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    have hsub : (range (2 * A0)).filter (fun x => Nat.Prime x) ⊆
        (range (z + 1)).filter (fun x => Nat.Prime x) := by
      intro x hx; simp only [mem_filter, mem_range] at hx ⊢; exact ⟨by omega, hx.2⟩
    have hsdiff : (range (z + 1)).filter (fun x => Nat.Prime x) \
        (range (2 * A0)).filter (fun x => Nat.Prime x) =
        (Ico (2 * A0) (z + 1)).filter Nat.Prime := by
      ext x; simp only [mem_sdiff, mem_filter, mem_range, mem_Ico]
      by_cases hp : Nat.Prime x
      · simp [hp]; omega
      · simp [hp]
    have hcard := card_sdiff_add_card_eq_card hsub
    rw [hsdiff] at hcard
    omega
  rw [h_eq]
  unfold relFc
  apply card_bij (fun p _ => p / 2)
  · intro p hp
    simp only [mem_filter, mem_Ico] at hp ⊢
    obtain ⟨⟨h1, h2⟩, hpr⟩ := hp
    have hodd : p % 2 = 1 := by
      rcases hpr.eq_two_or_odd with rfl | h
      · omega
      · exact h
    have hp_eq : 2 * (p / 2) + 1 = p := by omega
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [hp_eq]
    exact (surv_prime (by omega) (by omega) (by omega)).mpr hpr
  · intro p hp q hq heq
    simp only [mem_filter, mem_Ico] at hp hq
    have hp_odd : p % 2 = 1 := by rcases hp.2.eq_two_or_odd with rfl | h <;> [omega; exact h]
    have hq_odd : q % 2 = 1 := by rcases hq.2.eq_two_or_odd with rfl | h <;> [omega; exact h]
    omega
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, hsurv⟩ := hi
    have hpr : (2 * i + 1).Prime :=
      (surv_prime (by omega) (by omega) (by omega)).mp hsurv
    refine ⟨2 * i + 1, ?_, by omega⟩
    simp only [mem_filter, mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hpr⟩

private noncomputable def lmapP (f : ℕ → ℕ × ℕ) (l : List ℕ) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun a _ ih => f a :: ih) l

private theorem lmapP_eq (f : ℕ → ℕ × ℕ) (l : List ℕ) : lmapP f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [lmapP] at ih ⊢; rw [List.map_cons, ← ih]

private noncomputable def primePats (S : ℕ) (PL : List ℕ) : List (ℕ × ℕ) :=
  lmapP (fun p => (p, cpat p (depthOf S p) (Nat.add S p))) PL

private theorem primePats_valid {S : ℕ} {PL : List ℕ} (hodd : ∀ p ∈ PL, p % 2 = 1) :
    ∀ e ∈ primePats S PL, ValidPat S e := by
  intro e he
  unfold primePats at he
  rw [lmapP_eq] at he
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  have ho := hodd p hp
  have hp0 : 0 < p := by omega
  refine ⟨ho, depthOf S p, ?_, rfl⟩
  have h1 := @Nat.lt_log2_self ((S + p) / p)
  have h2 := Nat.lt_mul_div_succ (S + p) hp0
  show S + p ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1)
  calc S + p ≤ p * ((S + p) / p + 1) := h2.le
    _ ≤ p * 2 ^ (Nat.log2 ((S + p) / p) + 1) := Nat.mul_le_mul_left p h1

private theorem primePats_complete {S k : ℕ} {PL : List ℕ}
    (hPL : ∀ p, p ∈ PL ↔ p.Prime ∧ 3 ≤ p ∧ p < k) :
    Complete k (primePats S PL) := by
  constructor
  · intro e he
    unfold primePats at he
    rw [lmapP_eq] at he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    have := (hPL p).mp hp
    exact ⟨this.2.1, this.2.2⟩
  · intro p hp h3 hk
    refine ⟨(p, cpat p (depthOf S p) (Nat.add S p)), ?_, rfl⟩
    unfold primePats; rw [lmapP_eq]
    exact List.mem_map.mpr ⟨p, (hPL p).mpr ⟨hp, h3, hk⟩, rfl⟩

/-- Consume leading queries `q` that lie in `[off, off + S]`, adding `base + ecnt262P p19 (mask &&& (2^(q - off) - 1))` to `acc`. -/
private def consume (p19 mask S off base acc : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (acc, [])
  | q :: qs =>
    if Nat.ble off q && Nat.ble q (off + S) then
      let t := q - off
      let v := base + ecnt262P p19 (mask &&& (2 ^ t - 1))
      consume p19 mask S off base (acc + v) qs
    else
      (acc, q :: qs)

private theorem consume_spec {k A0 S off base : ℕ} {L : List (ℕ × ℕ)}
    (hk : 3 ≤ k) (hS : S ≤ 262144)
    (hv : ∀ e ∈ L, ValidPat S e) (hL : Complete k L)
    (hbase : base = relFc k A0 off) :
    ∀ (qs : List ℕ) (acc : ℕ),
      let res := consume (periodic 19 15) (sieveSeg (A0 + off) S L (2 ^ S - 1)) S off base acc qs
      acc + (qs.map (relFc k A0)).sum = res.1 + (res.2.map (relFc k A0)).sum := by
  intro qs
  induction qs with
  | nil => intro acc; simp [consume]
  | cons q qs ih =>
    intro acc
    simp only [consume]
    split_ifs with hcond
    · rw [Bool.and_eq_true] at hcond
      have h1 : off ≤ q := Nat.le_of_ble_eq_true hcond.1
      have h2 : q ≤ off + S := Nat.le_of_ble_eq_true hcond.2
      set t := q - off
      have ht : t ≤ S := by omega
      have hmask : (sieveSeg (A0 + off) S L (2 ^ S - 1) &&& (2 ^ t - 1)) =
          sieveSeg (A0 + off) S L (2 ^ S - 1) % 2 ^ t :=
        Nat.and_two_pow_sub_one_eq_mod _ _
      have hecnt : ecnt262P (periodic 19 15) (sieveSeg (A0 + off) S L (2 ^ S - 1) % 2 ^ t) =
          ((Ico (A0 + off) (A0 + off + t)).filter (fun i => Surv k (2 * i + 1))).card := by
        rw [ecnt262P_spec (l := t) (N := S) (Nat.mod_lt _ (Nat.two_pow_pos _)) (ht.trans hS) ht]
        exact seg_count hk ht hv hL
      have hval : base + ecnt262P (periodic 19 15) (sieveSeg (A0 + off) S L (2 ^ S - 1) &&& (2 ^ t - 1)) =
          relFc k A0 q := by
        rw [hmask, hecnt, hbase, ← relFc_add, show off + t = q by omega]
      have hih := ih (acc + (base + ecnt262P (periodic 19 15) (sieveSeg (A0 + off) S L (2 ^ S - 1) &&& (2 ^ t - 1))))
      simp only [List.map_cons, List.sum_cons]
      omega
    · rfl

private def walkChunk (p19 : ℕ) (pats : List (ℕ × ℕ)) (S A0 : ℕ) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ × ℕ × ℕ × List ℕ
  | 0, off, base, acc, qs => (off, base, acc, qs)
  | fuel + 1, off, base, acc, qs =>
      let mask := sieveSeg (A0 + off) S pats (2 ^ S - 1)
      let res := consume p19 mask S off base acc qs
      let nextBase := base + ecnt262P p19 mask
      walkChunk p19 pats S A0 fuel (off + S) nextBase res.1 res.2

private theorem walkChunk_spec {k A0 S : ℕ} {pats : List (ℕ × ℕ)}
    (hk : 3 ≤ k) (hS : S ≤ 262144)
    (hv : ∀ e ∈ pats, ValidPat S e) (hL : Complete k pats) :
    ∀ (fuel off base acc : ℕ) (qs : List ℕ) (off' base' acc' : ℕ),
      base = relFc k A0 off →
      walkChunk (periodic 19 15) pats S A0 fuel off base acc qs = (off', base', acc', []) →
      base' = relFc k A0 off' ∧ acc' = acc + (qs.map (relFc k A0)).sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro off base acc qs off' base' acc' hbase hwalk
    simp only [walkChunk, Prod.mk.injEq] at hwalk
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hwalk
    exact ⟨hbase, by simp⟩
  | succ fuel ih =>
    intro off base acc qs off' base' acc' hbase hwalk
    simp only [walkChunk] at hwalk
    set mask := sieveSeg (A0 + off) S pats (2 ^ S - 1) with hmask_def
    have hmask_lt : mask < 2 ^ S := by
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      by_cases hlt : i < S
      · omega
      · have h_and_false : ∀ (L : List (ℕ × ℕ)) (s : ℕ), s.testBit i = false → (sieveSeg (A0 + off) S L s).testBit i = false := by
          intro L
          induction L with
          | nil => intro s hs; exact hs
          | cons e t ihL =>
            intro s hs
            simp only [sieveSeg]
            apply ihL
            change (s &&& _).testBit i = false
            rw [Nat.testBit_and, hs]; rfl
        apply h_and_false
        rw [Nat.testBit_two_pow_sub_one]
        simp [hlt]
    have hmod : mask % 2 ^ S = mask := Nat.mod_eq_of_lt hmask_lt
    have hnext : base + ecnt262P (periodic 19 15) mask = relFc k A0 (off + S) := by
      rw [ecnt262P_spec (l := S) (N := S) hmask_lt hS le_rfl, ← hmod, seg_count hk le_rfl hv hL, hbase, ← relFc_add]
    have hcons := consume_spec hk hS hv hL hbase qs acc
    rw [← hmask_def] at hcons
    obtain ⟨hb', ha'⟩ := ih (off + S) (base + ecnt262P (periodic 19 15) mask)
      (consume (periodic 19 15) mask S off base acc qs).1
      (consume (periodic 19 15) mask S off base acc qs).2 off' base' acc' hnext hwalk
    exact ⟨hb', by omega⟩

/- ### 6. Concrete parameters and chunked low-RSS kernel checks for H4 -/

-- Odd primes < 38758 (since 38758^2 = 1502182564 > 1502139410 = 81744924555066 / 54419)
private noncomputable def sievePrimes : List ℕ :=
  [3,5,7,11,13] ++ primesE 128 15 15 202 7 ++ primesE 32768 202 202 38758 15

private theorem sievePrimes_spec :
    sievePrimes.Nodup ∧ ∀ p, p ∈ sievePrimes ↔ p.Prime ∧ 3 ≤ p ∧ p < 38758 := by
  unfold sievePrimes
  have h0 : [3,5,7,11,13].Nodup ∧ ∀ p, p ∈ [3,5,7,11,13] ↔ p.Prime ∧ 3 ≤ p ∧ p < 15 :=
    small_primes 15 [3,5,7,11,13] (by norm_num) (by decide) (by decide) (by decide)
  have h1 := primesE_spec (S := 128) (k := 15) (a := 15) (b := 202) (d := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := primesE_spec (S := 32768) (k := 202) (a := 202) (b := 38758) (d := 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact range_append (range_append h0 h1 (by norm_num) (by norm_num)) h2 (by norm_num) (by norm_num)

private theorem sievePrimes_odd : ∀ p ∈ sievePrimes, p % 2 = 1 := by
  intro p hp
  have ⟨hpr, h3, _⟩ := (sievePrimes_spec.2 p).mp hp
  rcases hpr.eq_two_or_odd with rfl | h
  · omega
  · exact h

-- The 337 band primes in (54413, 57991]
private noncomputable def bandPrimes : List ℕ :=
  primesE 32768 242 54414 57992 12

private theorem bandPrimes_spec :
    bandPrimes.Nodup ∧ ∀ p, p ∈ bandPrimes ↔ p.Prime ∧ 54414 ≤ p ∧ p < 57992 :=
  primesE_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def bandQueries : List ℕ :=
  bandPrimes.reverse.map (fun p => (81744924555066 / p + 1) / 2 - 704643072)

private theorem h4_chunk_step {fuel off0 base0 off1 base1 acc : ℕ} {qs : List ℕ}
    (hbase : base0 = relFc 38758 704643072 off0)
    (hchk : walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 fuel off0 base0 0 qs =
      (off1, base1, acc, [])) :
    base1 = relFc 38758 704643072 off1 ∧ (qs.map (relFc 38758 704643072)).sum = acc := by
  have ⟨hb, ha⟩ := walkChunk_spec (k := 38758) (A0 := 704643072) (S := 262144)
    (pats := primePats 262144 sievePrimes)
    (by norm_num) le_rfl (primePats_valid sievePrimes_odd)
    (primePats_complete sievePrimes_spec.2) fuel off0 base0 0 qs off1 base1 acc hbase hchk
  exact ⟨hb, by omega⟩

private def q0 : List ℕ := [163920, 334113, 382755, 699090, 747782, 991344, 1064445, 1259456, 1283840, 1503371]
private def q1 : List ℕ := [1771873, 1845136, 1918414, 2016142, 2138340, 2382863, 2456253, 2578603, 2603078, 2652034, 2725480, 2823431, 3092937]
private def q2 : List ℕ := [3264548, 3338121, 3387179, 3485313, 3558932, 3608020, 3755324, 3853561, 3976396, 4123853, 4295965, 4345155, 4443555, 4492766]
private def q3 : List ℕ := [4935968, 5034533, 5108474, 5305726, 5453738, 5478412, 5824036, 5848737, 6145274, 6268905]
private def q4 : List ℕ := [6343104, 6590545, 6714331, 7085945, 7259498, 7457949, 7557215, 7631683, 7755831, 7830341]
private def q5 : List ℕ := [8053963, 8078819, 8277726, 8302597, 8650977, 8825294, 8875115, 9024618, 9049541, 9174184, 9273930, 9398651]
private def q6 : List ℕ := [9623259, 9648225, 9872990, 9997920, 10022912, 10172897, 10247913, 10372975, 10548135, 10623230, 10673302, 10773467, 10923767]
private def q7 : List ℕ := [11074130, 11199482, 11299794, 11450315, 11500503, 11676216, 11826896, 11902260, 11952511, 12430250, 12505741, 12556077]
private def q8 : List ℕ := [12631594, 12883433, 12959019, 13034621, 13160660, 13311965, 13387641, 13412870, 13539042, 13564281, 13715757, 13766263, 13791518, 14018899]
private def q9 : List ℕ := [14221136, 14398187, 14600637, 14676586, 14777875, 14828531, 14853861, 15157965, 15208674, 15284751, 15360844, 15614603]
private def q10 : List ℕ := [15741550, 15817739, 16046404, 16071821, 16198929, 16376955, 16453279, 16580522, 16682348, 16733272, 17064453, 17115431]
private def q11 : List ℕ := [17344921, 17497995, 17523514, 17600081, 17880966, 18213202, 18341066, 18366644, 18417806, 18520152, 18648125, 18724931, 18750537]
private def q12 : List ℕ := [18904208, 19032317, 19057944, 19109204, 19186107, 19365613, 19493885, 19570871, 19647872, 19827607, 20033127, 20135930, 20264476, 20341625, 20444517]
private def q13 : List ℕ := [20573172, 20907889, 21191352, 21346062, 21733126, 21758945, 21810588, 21991398]
private def q14 : List ℕ := [22120602, 22146449, 22508492, 22534366, 22663764, 22896797, 23000414, 23052234, 23285516, 23518947]
private def q15 : List ℕ := [23622742, 23752528, 23908331, 23934305, 24012238, 24090187, 24168152, 24532213, 24688351, 24714380, 25105045]
private def q16 : List ℕ := [25183228, 25261428, 25391798, 25652679, 25887631, 26096604, 26122734, 26174999, 26253412, 26488751, 26514909, 26567230, 26671897]
private def q17 : List ℕ := [26907505, 27195677, 27274308, 27352957, 27457848, 27536536, 27589004, 27615241, 27667721, 27746454, 27851458, 27930231, 28009020]
private def q18 : List ℕ := [28324349, 28718891, 28876827, 28929487, 29008492, 29192903, 29271964, 29403771, 29509251, 29588381, 29641143, 29667527]
private def q19 : List ℕ := [29957878, 30037105, 30063517, 30195609, 30222033, 30354182, 30433494, 30618621, 30750913, 31174565, 31254054, 31413084]
private def q20 : List ℕ := [31651757, 31784421, 31970230, 32209265, 32368708, 32581406, 32608002, 32980546]
private def q21 : List ℕ := [33140323, 33380118, 33486744, 33780123, 33886865, 33940247, 33966941, 34020335, 34047034, 34287420, 34581436]
private def q22 : List ℕ := [35009515, 35143391, 35223740, 35411289, 35545310, 35572120, 35625747, 35706200, 35786672]
private def q23 : List ℕ := [36189291, 36296730, 36511701, 36780591, 36915109, 37022759, 37103517, 37426724, 37507569, 37669314, 37723244]
private def q24 : List ℕ := [37804155, 37831129, 38208971, 38371022, 38479094, 38722373, 38776457, 38857597, 39046993, 39182335, 39290644]
private def q25 : List ℕ := [39588656, 39615760, 39751309, 40103968, 40158252, 40266846, 40511297, 40755908, 40810288]
private def q26 : List ℕ := [41218390, 41381756, 41490707, 41572441, 41654192, 41872284, 42199662, 42281551, 42390764, 42445383]
private def q27 : List ℕ := [42855278, 42937311, 43019362, 43292995, 43512046, 43539437, 43621620, 43703821, 43923113]
private def q28 : List ℕ := [44169970, 44197409, 44252292, 44444447, 44499366, 44664173, 44746603, 44774084, 45021503, 45076507, 45269085, 45324125, 45351648, 45406701]
private def q29 : List ℕ := [45737186, 46012813, 46095540, 46178286, 46399031, 46426633]

private def allChunks : List (List ℕ) := [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedQ : PLift (bandQueries = allChunks.flatten) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC0 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 0 0 0 q0 =
      (1572864, 149061, 799399, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC1 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 1572864 149061 0 q1 =
      (3145728, 298649, 2942525, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC2 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 3145728 298649 0 q2 =
      (4718592, 447899, 5117557, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC3 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 4718592 447899 0 q3 =
      (6291456, 597276, 5259895, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC4 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 6291456 597276 0 q4 =
      (7864320, 746439, 6856027, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC5 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 7864320 746439 0 q5 =
      (9437184, 895604, 9963815, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC6 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 9437184 895604 0 q6 =
      (11010048, 1044938, 12670276, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC7 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 11010048 1044938 0 q7 =
      (12582912, 1194017, 13417333, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC8 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 12582912 1194017 0 q8 =
      (14155776, 1343278, 17762755, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC9 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 14155776 1343278 0 q9 =
      (15728640, 1492274, 16981855, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC10 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 15728640 1492274 0 q10 =
      (17301504, 1641480, 18679809, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC11 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 17301504 1641480 0 q11 =
      (18874368, 1790723, 22374310, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC12 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 18874368 1790723 0 q12 =
      (20447232, 1939993, 27932919, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC13 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 20447232 1939993 0 q13 =
      (22020096, 2088783, 16251899, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC14 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 22020096 2088783 0 q14 =
      (23592960, 2238013, 21602200, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC15 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 23592960 2238013 0 q15 =
      (25165824, 2387317, 25283075, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC16 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 25165824 2387317 0 q16 =
      (26738688, 2536337, 32087783, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC17 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 26738688 2536337 0 q17 =
      (28311552, 2685387, 33972275, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC18 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 28311552 2685387 0 q18 =
      (29884416, 2834203, 33208679, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC19 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 29884416 2834203 0 q19 =
      (31457280, 2983109, 34754145, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC20 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 31457280 2983109 0 q20 =
      (33030144, 3132177, 24480660, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC21 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 33030144 3132177 0 q21 =
      (34603008, 3281685, 35327492, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC22 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 34603008 3281685 0 q22 =
      (36175872, 3430476, 30253974, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC23 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 36175872 3430476 0 q23 =
      (37748736, 3579329, 38606949, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC24 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 37748736 3579329 0 q24 =
      (39321600, 3728651, 40258905, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC25 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 39321600 3728651 0 q25 =
      (40894464, 3877781, 34284394, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC26 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 40894464 3877781 0 q26 =
      (42467328, 4026838, 39683778, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC27 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 42467328 4026838 0 q27 =
      (44040192, 4175968, 37018864, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC28 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 6 44040192 4175968 0 q28 =
      (45613056, 4324755, 59469257, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC29 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 704643072 4 45613056 4324755 0 q29 =
      (46661632, 4423824, 26248342, [])) := ⟨by decide +kernel⟩

private theorem h4_term_eq (p : ℕ) (hp : p.Prime ∧ 54414 ≤ p ∧ p < 57992) :
    Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' 1409286144 =
      relFc 38758 704643072 ((81744924555066 / p + 1) / 2 - 704643072) := by
  have hge54419 : 54419 ≤ p := by
    have hne4 : p ≠ 54414 := by rintro rfl; exact Nat.not_prime_mul (a := 2) (b := 27207) (by omega) (by omega) hp.1
    have hne5 : p ≠ 54415 := by rintro rfl; exact Nat.not_prime_mul (a := 5) (b := 10883) (by omega) (by omega) hp.1
    have hne6 : p ≠ 54416 := by rintro rfl; exact Nat.not_prime_mul (a := 2) (b := 27208) (by omega) (by omega) hp.1
    have hne7 : p ≠ 54417 := by rintro rfl; exact Nat.not_prime_mul (a := 3) (b := 18139) (by omega) (by omega) hp.1
    have hne8 : p ≠ 54418 := by rintro rfl; exact Nat.not_prime_mul (a := 2) (b := 27209) (by omega) (by omega) hp.1
    omega
  have hlo : 2 * 704643072 ≤ 81744924555066 / p :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hhi : 81744924555066 / p < 38758 ^ 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  rw [show (1409286144 : ℕ) = 2 * 704643072 by omega]
  exact primeCounting_sub_eq_relFc (k := 38758) (A0 := 704643072) (z := 81744924555066 / p)
    (by omega) (by omega) hlo hhi

theorem h4_proved : OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1_H4_R1.H4 := by
  unfold OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1_H4_R1.H4
  have hset : (Nat.primesLE 57991).filter (54413 < ·) = bandPrimes.reverse.toFinset := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, List.mem_toFinset, List.mem_reverse,
      bandPrimes_spec.2]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, h1⟩, by omega⟩
  rw [hset, List.sum_toFinset _ (List.nodup_reverse.mpr bandPrimes_spec.1)]
  have hmap :
      (bandPrimes.reverse.map (fun p => Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' 1409286144)) =
      bandQueries.map (relFc 38758 704643072) := by
    unfold bandQueries
    rw [List.map_map]
    refine List.map_congr_left fun p hp => ?_
    rw [Function.comp_apply]
    exact h4_term_eq p ((bandPrimes_spec.2 p).mp (List.mem_reverse.mp hp))
  rw [hmap, sealedQ.down]
  have hb0 : (0 : ℕ) = relFc 38758 704643072 0 := by simp [relFc]
  obtain ⟨hb1, hs0⟩ := h4_chunk_step hb0 sealedC0.down
  obtain ⟨hb2, hs1⟩ := h4_chunk_step hb1 sealedC1.down
  obtain ⟨hb3, hs2⟩ := h4_chunk_step hb2 sealedC2.down
  obtain ⟨hb4, hs3⟩ := h4_chunk_step hb3 sealedC3.down
  obtain ⟨hb5, hs4⟩ := h4_chunk_step hb4 sealedC4.down
  obtain ⟨hb6, hs5⟩ := h4_chunk_step hb5 sealedC5.down
  obtain ⟨hb7, hs6⟩ := h4_chunk_step hb6 sealedC6.down
  obtain ⟨hb8, hs7⟩ := h4_chunk_step hb7 sealedC7.down
  obtain ⟨hb9, hs8⟩ := h4_chunk_step hb8 sealedC8.down
  obtain ⟨hb10, hs9⟩ := h4_chunk_step hb9 sealedC9.down
  obtain ⟨hb11, hs10⟩ := h4_chunk_step hb10 sealedC10.down
  obtain ⟨hb12, hs11⟩ := h4_chunk_step hb11 sealedC11.down
  obtain ⟨hb13, hs12⟩ := h4_chunk_step hb12 sealedC12.down
  obtain ⟨hb14, hs13⟩ := h4_chunk_step hb13 sealedC13.down
  obtain ⟨hb15, hs14⟩ := h4_chunk_step hb14 sealedC14.down
  obtain ⟨hb16, hs15⟩ := h4_chunk_step hb15 sealedC15.down
  obtain ⟨hb17, hs16⟩ := h4_chunk_step hb16 sealedC16.down
  obtain ⟨hb18, hs17⟩ := h4_chunk_step hb17 sealedC17.down
  obtain ⟨hb19, hs18⟩ := h4_chunk_step hb18 sealedC18.down
  obtain ⟨hb20, hs19⟩ := h4_chunk_step hb19 sealedC19.down
  obtain ⟨hb21, hs20⟩ := h4_chunk_step hb20 sealedC20.down
  obtain ⟨hb22, hs21⟩ := h4_chunk_step hb21 sealedC21.down
  obtain ⟨hb23, hs22⟩ := h4_chunk_step hb22 sealedC22.down
  obtain ⟨hb24, hs23⟩ := h4_chunk_step hb23 sealedC23.down
  obtain ⟨hb25, hs24⟩ := h4_chunk_step hb24 sealedC24.down
  obtain ⟨hb26, hs25⟩ := h4_chunk_step hb25 sealedC25.down
  obtain ⟨hb27, hs26⟩ := h4_chunk_step hb26 sealedC26.down
  obtain ⟨hb28, hs27⟩ := h4_chunk_step hb27 sealedC27.down
  obtain ⟨hb29, hs28⟩ := h4_chunk_step hb28 sealedC28.down
  obtain ⟨_, hs29⟩ := h4_chunk_step hb29 sealedC29.down
  simp only [allChunks, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.sum_append,
    hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs29]
  norm_num

end A247824H4Band

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1_H4_R1.H4 :=
  A247824H4Band.h4_proved
