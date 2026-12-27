import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.PrimeCounting

-- Step OeisA247824.conjecture_2.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA247824.conjecture_2.R2.H2.R1.H1.R1
-- Credit: @waleed2247
-- Segmented bitwise sieve, popcount, and Legendre identity adapted from @tushargupta-hy and @tharunekam.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA247824.conjecture_2.R1.H1.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.H2.lean

namespace A247824R2H2H1
open Finset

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

private theorem primeCounting'_sub_eq_relFc {k A0 z : ℕ} (hk : 3 ≤ k)
    (hA0 : k ≤ 2 * A0) (hlo : 2 * A0 ≤ z) (hhi : z ≤ k ^ 2) :
    Nat.primeCounting' z - Nat.primeCounting' (2 * A0) = relFc k A0 (z / 2 - A0) := by
  have h_eq : Nat.primeCounting' z - Nat.primeCounting' (2 * A0) =
      ((Ico (2 * A0) z).filter Nat.Prime).card := by
    rw [Nat.primeCounting',
      Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    have hsub : (range (2 * A0)).filter (fun x => Nat.Prime x) ⊆
        (range z).filter (fun x => Nat.Prime x) := by
      intro x hx; simp only [mem_filter, mem_range] at hx ⊢; exact ⟨by omega, hx.2⟩
    have hsdiff : (range z).filter (fun x => Nat.Prime x) \
        (range (2 * A0)).filter (fun x => Nat.Prime x) =
        (Ico (2 * A0) z).filter Nat.Prime := by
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
  · intro a ha b hb hab
    simp only [mem_filter, mem_Ico] at ha hb
    have hao : a % 2 = 1 := by rcases ha.2.eq_two_or_odd with rfl | h <;> omega
    have hbo : b % 2 = 1 := by rcases hb.2.eq_two_or_odd with rfl | h <;> omega
    omega
  · intro i hi
    simp only [mem_filter, mem_Ico] at hi
    obtain ⟨⟨h1, h2⟩, hsurv⟩ := hi
    refine ⟨2 * i + 1, ?_, by omega⟩
    simp only [mem_filter, mem_Ico]
    refine ⟨⟨by omega, by omega⟩, (surv_prime (by omega) (by omega) (by omega)).mp hsurv⟩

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

private def consumeCheck (p19 mask S off base : ℕ) : List (ℕ × ℕ) → Bool × List (ℕ × ℕ)
  | [] => (true, [])
  | (q, v) :: qs =>
    if Nat.ble off q && Nat.ble q (off + S) then
      let t := q - off
      let got := base + ecnt262P p19 (mask &&& (2 ^ t - 1))
      if Nat.beq got v then consumeCheck p19 mask S off base qs
      else (false, (q, v) :: qs)
    else
      (true, (q, v) :: qs)

private theorem consumeCheck_spec {k A0 S off base : ℕ} {L : List (ℕ × ℕ)}
    (hk : 3 ≤ k) (hS : S ≤ 262144)
    (hv : ∀ e ∈ L, ValidPat S e) (hL : Complete k L)
    (hbase : base = relFc k A0 off) :
    ∀ (qs : List (ℕ × ℕ)),
      let res := consumeCheck (periodic 19 15) (sieveSeg (A0 + off) S L (2 ^ S - 1)) S off base qs
      res.1 = true →
      (∀ p ∈ qs, p ∈ res.2 ∨ relFc k A0 p.1 = p.2) := by
  intro qs
  induction qs with
  | nil => dsimp only; intro _ p hp; cases hp
  | cons qv qs ih =>
    rcases qv with ⟨q, v⟩
    simp only [consumeCheck]
    split_ifs with hcond hbeq
    · intro hok p hp
      rw [Bool.and_eq_true] at hcond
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
      have hqv : relFc k A0 q = v := by
        have := Nat.eq_of_beq_eq_true hbeq
        omega
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inr hqv
      · exact ih hok p hmem
    · intro hok; simp at hok
    · intro _ p hp; exact Or.inl hp

private def walkCheck (p19 : ℕ) (pats : List (ℕ × ℕ)) (S A0 : ℕ) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × ℕ)
  | 0, off, base, [] => some (off, base)
  | 0, _, _, _ :: _ => none
  | fuel + 1, off, base, qs =>
      let mask := sieveSeg (A0 + off) S pats (2 ^ S - 1)
      let res := consumeCheck p19 mask S off base qs
      if res.1 then
        walkCheck p19 pats S A0 fuel (off + S) (base + ecnt262P p19 mask) res.2
      else none

private theorem walkCheck_spec {k A0 S : ℕ} {pats : List (ℕ × ℕ)}
    (hk : 3 ≤ k) (hS : S ≤ 262144)
    (hv : ∀ e ∈ pats, ValidPat S e) (hL : Complete k pats) :
    ∀ (fuel off base : ℕ) (qs : List (ℕ × ℕ)) (off' base' : ℕ),
      base = relFc k A0 off →
      walkCheck (periodic 19 15) pats S A0 fuel off base qs = some (off', base') →
      base' = relFc k A0 off' ∧ ∀ p ∈ qs, relFc k A0 p.1 = p.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro off base qs off' base' hbase hwalk
    cases qs with
    | nil =>
      simp only [walkCheck, Option.some.injEq, Prod.mk.injEq] at hwalk
      obtain ⟨rfl, rfl⟩ := hwalk
      exact ⟨hbase, fun _ h => by cases h⟩
    | cons _ _ => simp [walkCheck] at hwalk
  | succ fuel ih =>
    intro off base qs off' base' hbase hwalk
    simp only [walkCheck] at hwalk
    set mask := sieveSeg (A0 + off) S pats (2 ^ S - 1) with hmask_def
    set res := consumeCheck (periodic 19 15) mask S off base qs with hres_def
    split_ifs at hwalk with hok
    · have hmask_lt : mask < 2 ^ S := by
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
      obtain ⟨hb', hrem⟩ := ih (off + S) (base + ecnt262P (periodic 19 15) mask) res.2 off' base' hnext hwalk
      have hcons := consumeCheck_spec hk hS hv hL hbase qs
      rw [← hmask_def, ← hres_def] at hcons
      refine ⟨hb', fun p hp => ?_⟩
      rcases hcons hok p hp with h2 | hdone
      · exact hrem p h2
      · exact hdone

/- ### 6. Trajectory step checker -/

private def fwdStep (k a : ℕ) : ℕ :=
  max a (min 1748116320732 (Nat.primeCounting' (k * (a + 1322164) - 20868473) + 1))

private theorem fwdStep_mono (k : ℕ) : Monotone (fwdStep k) := by
  intro a b hab
  unfold fwdStep
  exact max_le_max hab (min_le_min le_rfl (Nat.add_le_add_right (Nat.monotone_primeCounting'
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_right hab 1322164)) 20868473)) 1))

private def lookupRel (q : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => none
  | (q0, v0) :: t => if Nat.beq q q0 then some v0 else lookupRel q t

private theorem lookupRel_spec {k A0 q v : ℕ} {L : List (ℕ × ℕ)}
    (hL : ∀ p ∈ L, relFc k A0 p.1 = p.2) (hlook : lookupRel q L = some v) :
    relFc k A0 q = v := by
  induction L with
  | nil => simp [lookupRel] at hlook
  | cons p t ih =>
    rcases p with ⟨q0, v0⟩
    simp only [lookupRel] at hlook
    split_ifs at hlook with hq
    · simp only [Option.some.injEq] at hlook
      have hqq0 := Nat.eq_of_beq_eq_true hq
      subst hqq0; subst hlook
      exact hL (q, v0) (by simp)
    · exact ih (fun p hp => hL p (List.mem_cons_of_mem _ hp)) hlook

private def checkTraj (k A0 base_pi klim : ℕ) (tbl : List (ℕ × ℕ)) : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
      let arg := k * (a + 1322164) - 20868473
      if Nat.ble (2 * A0) arg && Nat.ble arg (klim * klim) then
        match lookupRel (arg / 2 - A0) tbl with
        | some rel =>
            let nxt := max a (min 1748116320732 (base_pi + rel + 1))
            Nat.ble b nxt && checkTraj k A0 base_pi klim tbl (b :: rest)
        | none => false
      else false

private theorem checkTraj_spec {k A0 base_pi klim : ℕ} {tbl : List (ℕ × ℕ)}
    (hklim : 3 ≤ klim) (hA0 : klim ≤ 2 * A0)
    (hbase : Nat.primeCounting' (2 * A0) = base_pi)
    (htbl : ∀ p ∈ tbl, relFc klim A0 p.1 = p.2) :
    ∀ (a : ℕ) (xs : List ℕ),
      checkTraj k A0 base_pi klim tbl (a :: xs) = true →
      (a :: xs).getLast (by simp) ≤ (fwdStep k)^[xs.length] a := by
  intro a xs
  induction xs generalizing a with
  | nil => intro _; simp
  | cons b rest ih =>
    intro hchk
    simp only [checkTraj] at hchk
    split_ifs at hchk with hrange
    · rw [Bool.and_eq_true] at hrange
      have hlo : 2 * A0 ≤ k * (a + 1322164) - 20868473 := Nat.le_of_ble_eq_true hrange.1
      have hhi : k * (a + 1322164) - 20868473 ≤ klim ^ 2 := by
        have := Nat.le_of_ble_eq_true hrange.2; rwa [sq]
      cases hlk : lookupRel ((k * (a + 1322164) - 20868473) / 2 - A0) tbl with
      | none => rw [hlk] at hchk; simp at hchk
      | some rel =>
        rw [hlk] at hchk
        simp only [Bool.and_eq_true] at hchk
        have hbn : b ≤ max a (min 1748116320732 (base_pi + rel + 1)) := Nat.le_of_ble_eq_true hchk.1
        have hrel := lookupRel_spec htbl hlk
        have hpi : Nat.primeCounting' (k * (a + 1322164) - 20868473) = base_pi + rel := by
          have hsub := primeCounting'_sub_eq_relFc hklim hA0 hlo hhi
          have hmono := Nat.monotone_primeCounting' hlo
          rw [hbase, hrel] at hsub
          omega
        have hstep : b ≤ fwdStep k a := by
          unfold fwdStep; rw [hpi]; exact hbn
        have hih := ih b hchk.2
        have hlast : (a :: b :: rest).getLast (by simp) = (b :: rest).getLast (by simp) := rfl
        rw [hlast, List.length_cons, Function.iterate_succ_apply]
        exact hih.trans ((fwdStep_mono k).iterate rest.length hstep)

/- ### 7. Base prime count pi'(14640) = 1715 and chunked checks for H1 -/

private noncomputable def smallPrimes122 : List ℕ :=
  [3,5,7,11,13] ++ primesE 128 15 15 122 7

private theorem smallPrimes122_spec :
    smallPrimes122.Nodup ∧ ∀ p, p ∈ smallPrimes122 ↔ p.Prime ∧ 3 ≤ p ∧ p < 122 := by
  unfold smallPrimes122
  have h0 : [3,5,7,11,13].Nodup ∧ ∀ p, p ∈ [3,5,7,11,13] ↔ p.Prime ∧ 3 ≤ p ∧ p < 15 :=
    small_primes 15 [3,5,7,11,13] (by norm_num) (by decide) (by decide) (by decide)
  have h1 := primesE_spec (S := 128) (k := 15) (a := 15) (b := 122) (d := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact range_append h0 h1 (by norm_num) (by norm_num)

private theorem smallPrimes122_odd : ∀ p ∈ smallPrimes122, p % 2 = 1 := by
  intro p hp
  have ⟨hpr, h3, _⟩ := (smallPrimes122_spec.2 p).mp hp
  rcases hpr.eq_two_or_odd with rfl | h
  · omega
  · exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private noncomputable def sealedBase :
    PLift (walkCheck (periodic 19 15) (primePats 7256 smallPrimes122) 7256 64 1 0 0 [] =
      some (7256, 1684)) := ⟨by decide +kernel⟩

set_option maxRecDepth 8192 in
private theorem primeCounting'_128 : Nat.primeCounting' 128 = 31 := by decide +kernel

private theorem primeCounting'_14640 : Nat.primeCounting' 14640 = 1715 := by
  have hb0 : (0 : ℕ) = relFc 122 64 0 := by simp [relFc]
  have hb1 := (walkCheck_spec (k := 122) (A0 := 64) (S := 7256)
    (pats := primePats 7256 smallPrimes122)
    (by norm_num) (by norm_num) (primePats_valid smallPrimes122_odd)
    (primePats_complete smallPrimes122_spec.2) 1 0 0 [] 7256 1684 hb0 sealedBase.down).1
  have hsub := primeCounting'_sub_eq_relFc (k := 122) (A0 := 64) (z := 14640)
    (by omega) (by omega) (by omega) (by norm_num)
  have hmono := Nat.monotone_primeCounting' (show 2 * 64 ≤ 14640 by omega)
  rw [show 2 * 64 = 128 by omega, primeCounting'_128, show 14640 / 2 - 64 = 7256 by omega, ← hb1] at hsub
  omega

private noncomputable def sievePrimes : List ℕ :=
  smallPrimes122 ++ primesE 8192 122 122 14630 13

private theorem sievePrimes_spec :
    sievePrimes.Nodup ∧ ∀ p, p ∈ sievePrimes ↔ p.Prime ∧ 3 ≤ p ∧ p < 14630 := by
  unfold sievePrimes
  have h2 := primesE_spec (S := 8192) (k := 122) (a := 122) (b := 14630) (d := 13)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact range_append smallPrimes122_spec h2 (by norm_num) (by norm_num)

private theorem sievePrimes_odd : ∀ p ∈ sievePrimes, p % 2 = 1 := by
  intro p hp
  have ⟨hpr, h3, _⟩ := (sievePrimes_spec.2 p).mp hp
  rcases hpr.eq_two_or_odd with rfl | h
  · omega
  · exact h

private theorem chunk_step {fuel off0 base0 off1 base1 : ℕ} {qs : List (ℕ × ℕ)}
    (hbase : base0 = relFc 14630 7320 off0)
    (hchk : walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 fuel off0 base0 qs =
      some (off1, base1)) :
    base1 = relFc 14630 7320 off1 ∧ ∀ p ∈ qs, relFc 14630 7320 p.1 = p.2 :=
  walkCheck_spec (k := 14630) (A0 := 7320) (S := 262144)
    (pats := primePats 262144 sievePrimes)
    (by norm_num) le_rfl (primePats_valid sievePrimes_odd)
    (primePats_complete sievePrimes_spec.2) fuel off0 base0 qs off1 base1 hbase hchk

private def q0 : List (ℕ × ℕ) := [(135763, 23216), (335211, 53723), (579267, 89276), (796846, 120018), (863691, 129324), (1184075, 173406), (1457928, 210443), (1536731, 220989), (1831576, 260198), (1917395, 271571), (2119011, 298047), (2322051, 324531), (2745731, 379481), (3023106, 415035)]
private def q1 : List (ℕ × ℕ) := [(3185331, 435763), (3367350, 458955), (3635587, 493044), (4093835, 550745), (4339221, 581567), (4555443, 608526), (4966750, 659694), (5017691, 665996), (5477451, 722941), (5603958, 738542), (5754743, 757040), (5933011, 779016)]
private def q2 : List (ℕ × ℕ) := [(6381611, 834025), (6821683, 887551), (7246263, 939181), (7249891, 939618), (7666427, 990006), (8069531, 1038639), (8120241, 1044747), (8402396, 1078734), (8458595, 1085439), (8794462, 1125887), (8832995, 1130476), (9193291, 1173575)]
private def q3 : List (ℕ × ℕ) := [(9538083, 1214736), (9867371, 1253925), (10180883, 1291248), (10381463, 1315092), (10479467, 1326643), (10762627, 1360224), (10876086, 1373698), (11031275, 1392132), (11286539, 1422173), (11526867, 1450582), (11754139, 1477342), (11968219, 1502533), (11989705, 1505053), (12169747, 1526298), (12359867, 1548692), (12383276, 1551452), (12539019, 1569666)]
private def q4 : List (ℕ × ℕ) := [(12706811, 1589225), (12863283, 1607594), (13010235, 1624853), (13148307, 1640984), (13277355, 1656175), (13398883, 1670331), (13512131, 1683606), (13604374, 1694409), (13618331, 1696032), (13717739, 1707632), (13810539, 1718493), (13836645, 1721499), (13897427, 1728621), (13978451, 1738084), (14054155, 1746881), (14124531, 1755100), (14190283, 1762778), (14251707, 1769959), (14309155, 1776658), (14362747, 1782886), (14412571, 1788625), (14458483, 1794005), (14501523, 1798989), (14541395, 1803608), (14578347, 1807874), (14612475, 1811807), (14643939, 1815525), (14673683, 1819042), (14701819, 1822271), (14727651, 1825224), (14751275, 1827978), (14773307, 1830542), (14793819, 1832941), (14813011, 1835162), (14830779, 1837244), (14847435, 1839192), (14863019, 1841044), (14877835, 1842693), (14891027, 1844214), (14903195, 1845615), (14914403, 1846921), (14924851, 1848180), (14934923, 1849368), (14944427, 1850486), (14953371, 1851519), (14961635, 1852493), (14969427, 1853436), (14976971, 1854297), (14983859, 1855095), (14990243, 1855858), (14996347, 1856578), (15002107, 1857267), (15007619, 1857905), (15012723, 1858496), (15017451, 1859049), (15021875, 1859556), (15025931, 1860035), (15029763, 1860479), (15033315, 1860907), (15036739, 1861330), (15040123, 1861718), (15043227, 1862068), (15046027, 1862381), (15048531, 1862669), (15050835, 1862922), (15052859, 1863176), (15054891, 1863397), (15056659, 1863613), (15058387, 1863825), (15060083, 1864028), (15061707, 1864217), (15063219, 1864384), (15064555, 1864559), (15065955, 1864729), (15067315, 1864894), (15068635, 1865038), (15069787, 1865167), (15070819, 1865283), (15071747, 1865402), (15072699, 1865505), (15073523, 1865591), (15074211, 1865667), (15074819, 1865734), (15075355, 1865790), (15075803, 1865838), (15076187, 1865885), (15076563, 1865930), (15076923, 1865969), (15077235, 1865996), (15077451, 1866028), (15077707, 1866061), (15077971, 1866092), (15078219, 1866119), (15078435, 1866146), (15078651, 1866171), (15078851, 1866199), (15079075, 1866229), (15079315, 1866246), (15079451, 1866261), (15079571, 1866279), (15079715, 1866299), (15079875, 1866318), (15080027, 1866337), (15080179, 1866351), (15080291, 1866364), (15080395, 1866376), (15080491, 1866384), (15080555, 1866392), (15080619, 1866400), (15080683, 1866409), (15080755, 1866420), (15080843, 1866427), (15080899, 1866437), (15080979, 1866449), (15081075, 1866461), (15081171, 1866468), (15081227, 1866475), (15081283, 1866480), (15081323, 1866486), (15081371, 1866490), (15081403, 1866494), (15081435, 1866502), (15081499, 1866512), (15081579, 1866521), (15081651, 1866529), (15081715, 1866537), (15081779, 1866540), (15081803, 1866542), (15081819, 1866544), (15081835, 1866546), (15081851, 1866548), (15081867, 1866550), (15081883, 1866552), (15081899, 1866555), (15081923, 1866560), (15081963, 1866565), (15082003, 1866570), (15082043, 1866576), (15082091, 1866583), (15082147, 1866589), (15082195, 1866593), (15082227, 1866595), (15082243, 1866597), (15082259, 1866600), (15082283, 1866603), (15082307, 1866604), (15082315, 1866605), (15082323, 1866606), (15213900, 1881875)]
private def q5 : List (ℕ × ℕ) := [(16807361, 2066274), (16874097, 2074010), (16966854, 2084716), (18374752, 2246441)]
private def q6 : List (ℕ × ℕ) := [(19906172, 2422107), (20235807, 2459747), (21399333, 2592294), (21838398, 2642109)]
private def q7 : List (ℕ × ℕ) := [(22845922, 2756694), (23611086, 2843345), (24243322, 2914701)]
private def q8 : List (ℕ × ℕ) := [(25586382, 3066293), (26874914, 3211246), (27063468, 3232432), (27235339, 3251614), (28107014, 3349529)]
private def q9 : List (ℕ × ℕ) := [(29282420, 3481072), (30400535, 3605982), (30565251, 3624373)]
private def q10 : List (ℕ × ℕ) := [(31462270, 3724218), (32467276, 3836017), (33025636, 3898126), (33417568, 3941697), (34092720, 4016684), (34315848, 4041374)]
private def q11 : List (ℕ × ℕ) := [(35163102, 4135226), (35960844, 4223480), (36711003, 4306388), (37415721, 4384109), (37623519, 4407056)]
private def q12 : List (ℕ × ℕ) := [(38076350, 4457095), (38696731, 4525298), (39167500, 4576995), (39276456, 4588972), (39817685, 4648504), (40323707, 4704064), (40795967, 4756094)]
private def q13 : List (ℕ × ℕ) := [(41136867, 4793458), (41238222, 4804586), (41650404, 4849777), (42034528, 4891933), (42392854, 4931131), (42726037, 4967579), (43035845, 5001542), (43324530, 5033086), (43592654, 5062403), (43841849, 5089602)]
private def q14 : List (ℕ × ℕ) := [(44073040, 5114922), (44288260, 5138387), (44487713, 5160307), (44614485, 5174178), (44674033, 5180668), (44847101, 5199417), (45006468, 5216776), (45154019, 5232976), (45291719, 5248004), (45419457, 5261934), (45537862, 5274877), (45616756, 5283527), (45647878, 5286989), (45750830, 5298138), (45845596, 5308530), (45933928, 5318084), (46015137, 5326955), (46090541, 5335190), (46160538, 5342784), (46225087, 5349829), (46284970, 5356352), (46340415, 5362421), (46392002, 5368045), (46439806, 5373285), (46484346, 5378093), (46525214, 5382478), (46562486, 5386510), (46596758, 5390307), (46629033, 5393804), (46658757, 5397038), (46686246, 5400071), (46712027, 5402844), (46735597, 5405458), (46757816, 5407867), (46778293, 5410082), (46797120, 5412101), (46814282, 5413985), (46830296, 5415724), (46845077, 5417296), (46858439, 5418755), (46870841, 5420117), (46882418, 5421357), (46892958, 5422477), (46902478, 5423561), (46911692, 5424554), (46920132, 5425471), (46927927, 5426317), (46935118, 5427115), (46941901, 5427873), (46948344, 5428580), (46954353, 5429251), (46960057, 5429878), (46965386, 5430443), (46970189, 5430947), (46974473, 5431437), (46978638, 5431880), (46982403, 5432285), (46985846, 5432652), (46988965, 5432997), (46991898, 5433306), (46994524, 5433606), (46997074, 5433882), (46999420, 5434122), (47001460, 5434353), (47003424, 5434572), (47005285, 5434803), (47007249, 5435029), (47009170, 5435240), (47010963, 5435444), (47012697, 5435631), (47014287, 5435797), (47015698, 5435949), (47016990, 5436095), (47018231, 5436216), (47019259, 5436336), (47020279, 5436450), (47021248, 5436560), (47022183, 5436664), (47023067, 5436773), (47023994, 5436882), (47024920, 5436981), (47025762, 5437067), (47026493, 5437148), (47027181, 5437229), (47027870, 5437310), (47028558, 5437382), (47029170, 5437440), (47029663, 5437502), (47030190, 5437561), (47030692, 5437606), (47031074, 5437648), (47031431, 5437697), (47031848, 5437746), (47032264, 5437787), (47032613, 5437821), (47032902, 5437853), (47033174, 5437890), (47033488, 5437927), (47033803, 5437956), (47034049, 5437981), (47034262, 5438004), (47034457, 5438018), (47034576, 5438031), (47034687, 5438042), (47034780, 5438051), (47034857, 5438062), (47034950, 5438069), (47035010, 5438073), (47035044, 5438076), (47035069, 5438078), (47035086, 5438080), (47035103, 5438081), (47035112, 5438083), (47035129, 5438086), (47035154, 5438090), (47035188, 5438092), (47035205, 5438094), (47035222, 5438099), (47035265, 5438103), (47035299, 5438106), (47035324, 5438107), (47035333, 5438109), (47035350, 5438112), (47035375, 5438113), (47035384, 5438114), (47035392, 5438115)]
private def q15 : List (ℕ × ℕ) := [(48040965, 5547683)]
private def q16 : List (ℕ × ℕ) := [(51402510, 5912797), (52328810, 6013252)]
private def q17 : List (ℕ × ℕ) := [(54688536, 6268615)]
private def q18 : List (ℕ × ℕ) := [(57890898, 6613825), (59261197, 6761415)]
private def q19 : List (ℕ × ℕ) := [(60997788, 6947877)]
private def q20 : List (ℕ × ℕ) := [(64004256, 7270568)]
private def q21 : List (ℕ × ℕ) := [(66368746, 7523625), (66908475, 7581249)]
private def q22 : List (ℕ × ℕ) := [(69704604, 7879705)]
private def q23 : List (ℕ × ℕ) := [(72390708, 8166088), (73609741, 8295844), (74968155, 8440129)]
private def q24 : List (ℕ × ℕ) := [(77434524, 8701679)]
private def q25 : List (ℕ × ℕ) := [(79788474, 8951074), (80945821, 9073565)]
private def q26 : List (ℕ × ℕ) := [(82033029, 9188694), (84171609, 9414609)]
private def q27 : List (ℕ × ℕ) := [(86204844, 9629363)]
private def q28 : List (ℕ × ℕ) := [(88137630, 9833103), (88334171, 9853769), (89971290, 10026385)]
private def q29 : List (ℕ × ℕ) := [(91710828, 10208829), (93352824, 10381671)]
private def q30 : List (ℕ × ℕ) := [(94908402, 10544851), (95746109, 10632598), (96377022, 10698692)]
private def q31 : List (ℕ × ℕ) := [(97761591, 10843926), (99068697, 10980449), (100297404, 11109176)]
private def q32 : List (ℕ × ℕ) := [(101455947, 11230249), (102545604, 11344252), (103144984, 11406851), (103571631, 11451413)]
private def q33 : List (ℕ × ℕ) := [(104536080, 11552043), (105441750, 11646640), (106293123, 11735457), (106947024, 11803508)]

private def allTbl : List (ℕ × ℕ) := [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33].flatten

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC0 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 0 0 q0 =
      some (3145728, 430764)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC1 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 3145728 430764 q1 =
      some (6291456, 822942)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC2 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 6291456 822942 q2 =
      some (9437184, 1202701)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC3 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 9437184 1202701 q3 =
      some (12582912, 1574786)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC4 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 12582912 1574786 q4 =
      some (15728640, 1941515)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC5 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 15728640 1941515 q5 =
      some (18874368, 2303747)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC6 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 18874368 2303747 q6 =
      some (22020096, 2662781)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC7 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 22020096 2662781 q7 =
      some (25165824, 3018940)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC8 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 25165824 3018940 q8 =
      some (28311552, 3372333)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC9 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 28311552 3372333 q9 =
      some (31457280, 3723670)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC10 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 31457280 3723670 q10 =
      some (34603008, 4073138)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC11 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 34603008 4073138 q11 =
      some (37748736, 4420930)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC12 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 37748736 4420930 q12 =
      some (40894464, 4766879)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC13 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 40894464 4766879 q13 =
      some (44040192, 5111379)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC14 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 44040192 5111379 q14 =
      some (47185920, 5454480)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC15 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 47185920 5454480 q15 =
      some (50331648, 5796461)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC16 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 50331648 5796461 q16 =
      some (53477376, 6137460)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC17 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 53477376 6137460 q17 =
      some (56623104, 6477461)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC18 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 56623104 6477461 q18 =
      some (59768832, 6815816)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC19 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 59768832 6815816 q19 =
      some (62914560, 7153699)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC20 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 62914560 7153699 q20 =
      some (66060288, 7490631)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC21 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 66060288 7490631 q21 =
      some (69206016, 7826471)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC22 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 69206016 7826471 q22 =
      some (72351744, 8161984)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC23 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 72351744 8161984 q23 =
      some (75497472, 8496170)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC24 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 75497472 8496170 q24 =
      some (78643200, 8829891)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC25 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 78643200 8829891 q25 =
      some (81788928, 9162849)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC26 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 81788928 9162849 q26 =
      some (84934656, 9495275)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC27 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 84934656 9495275 q27 =
      some (88080384, 9827074)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC28 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 88080384 9827074 q28 =
      some (91226112, 10157988)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC29 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 91226112 10157988 q29 =
      some (94371840, 10488515)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC30 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 94371840 10488515 q30 =
      some (97517568, 10818472)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC31 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 97517568 10818472 q31 =
      some (100663296, 11147415)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC32 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 100663296 11147415 q32 =
      some (103809024, 11476297)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC33 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 7320 12 103809024 11476297 q33 =
      some (106954752, 11804332)) := ⟨by decide +kernel⟩

private def traj16 : List ℕ := [1, 24932, 55439, 90992, 131040, 175122, 222705, 273287, 326247, 381197, 437479, 494760, 552461, 610242, 667712, 724657, 780732, 835741, 889267, 941334, 991722, 1040355, 1087155, 1132192, 1175291, 1216452, 1255641, 1292964, 1328359, 1361940, 1393848, 1423889, 1452298, 1479058, 1504249, 1528014, 1550408, 1571382, 1590941, 1609310, 1626569, 1642700, 1657891, 1672047, 1685322, 1697748, 1709348, 1720209, 1730337, 1739800, 1748597, 1756816, 1764494, 1771675, 1778374, 1784602, 1790341, 1795721, 1800705, 1805324, 1809590, 1813523, 1817241, 1820758, 1823987, 1826940, 1829694, 1832258, 1834657, 1836878, 1838960, 1840908, 1842760, 1844409, 1845930, 1847331, 1848637, 1849896, 1851084, 1852202, 1853235, 1854209, 1855152, 1856013, 1856811, 1857574, 1858294, 1858983, 1859621, 1860212, 1860765, 1861272, 1861751, 1862195, 1862623, 1863046, 1863434, 1863784, 1864097, 1864385, 1864638, 1864892, 1865113, 1865329, 1865541, 1865744, 1865933, 1866100, 1866275, 1866445, 1866610, 1866754, 1866883, 1866999, 1867118, 1867221, 1867307, 1867383, 1867450, 1867506, 1867554, 1867601, 1867646, 1867685, 1867712, 1867744, 1867777, 1867808, 1867835, 1867862, 1867887, 1867915, 1867945, 1867962, 1867977, 1867995, 1868015, 1868034, 1868053, 1868067, 1868080, 1868092, 1868100, 1868108, 1868116, 1868125, 1868136, 1868143, 1868153, 1868165, 1868177, 1868184, 1868191, 1868196, 1868202, 1868206, 1868210, 1868218, 1868228, 1868237, 1868245, 1868253, 1868256, 1868258, 1868260, 1868262, 1868264, 1868266, 1868268, 1868271, 1868276, 1868281, 1868286, 1868292, 1868299, 1868305, 1868309, 1868311, 1868313, 1868316, 1868319, 1868320, 1868321, 1868322]
set_option maxRecDepth 65536 in
private theorem traj16_ok : checkTraj 16 7320 1715 14630 allTbl traj16 = true := by decide +kernel

private def traj17 : List ℕ := [1, 121734, 261914, 416751, 583283, 758756, 940897, 1127603, 1316808, 1506769, 1696125, 1883591, 2067990, 2248157, 2423823, 2594010, 2758410, 2916417, 3068009, 3212962, 3351245, 3482788, 3607698, 3725934, 3837733, 3943413, 4043090, 4136942, 4225196, 4308104, 4385825, 4458811, 4527014, 4590688, 4650220, 4705780, 4757810, 4806302, 4851493, 4893649, 4932847, 4969295, 5003258, 5034802, 5064119, 5091318, 5116638, 5140103, 5162023, 5182384, 5201133, 5218492, 5234692, 5249720, 5263650, 5276593, 5288705, 5299854, 5310246, 5319800, 5328671, 5336906, 5344500, 5351545, 5358068, 5364137, 5369761, 5375001, 5379809, 5384194, 5388226, 5392023, 5395520, 5398754, 5401787, 5404560, 5407174, 5409583, 5411798, 5413817, 5415701, 5417440, 5419012, 5420471, 5421833, 5423073, 5424193, 5425277, 5426270, 5427187, 5428033, 5428831, 5429589, 5430296, 5430967, 5431594, 5432159, 5432663, 5433153, 5433596, 5434001, 5434368, 5434713, 5435022, 5435322, 5435598, 5435838, 5436069, 5436288, 5436519, 5436745, 5436956, 5437160, 5437347, 5437513, 5437665, 5437811, 5437932, 5438052, 5438166, 5438276, 5438380, 5438489, 5438598, 5438697, 5438783, 5438864, 5438945, 5439026, 5439098, 5439156, 5439218, 5439277, 5439322, 5439364, 5439413, 5439462, 5439503, 5439537, 5439569, 5439606, 5439643, 5439672, 5439697, 5439720, 5439734, 5439747, 5439758, 5439767, 5439778, 5439785, 5439789, 5439792, 5439794, 5439796, 5439797, 5439799, 5439802, 5439806, 5439808, 5439810, 5439815, 5439819, 5439822, 5439823, 5439825, 5439828, 5439829, 5439830, 5439831]
set_option maxRecDepth 65536 in
private theorem traj17_ok : checkTraj 17 7320 1715 14630 allTbl traj17 = true := by decide +kernel

private def traj18 : List ℕ := [1, 212159, 460671, 740258, 1046463, 1375414, 1723215, 2086432, 2461463, 2845061, 3234148, 3626089, 4018400, 4408772, 4795174, 5175894, 5549399, 5914513, 6270331, 6615541, 6949593, 7272284, 7582965, 7881421, 8167804, 8441845, 8703395, 8952790, 9190410, 9416325, 9631079, 9834819, 10028101, 10210545, 10383387, 10546567, 10700408, 10845642, 10982165, 11110892, 11231965, 11345968, 11453129, 11553759, 11648356, 11737173]
set_option maxRecDepth 65536 in
private theorem traj18_ok : checkTraj 18 7320 1715 14630 allTbl traj18 = true := by decide +kernel

private def traj19 : List ℕ := [1, 299763, 661410, 1080450, 1553168, 2075726, 2643825, 3253330, 3899842, 4578711, 5285243, 6014968, 6763131, 7525341, 8297560, 9075281, 9855485, 10634314, 11408567]
set_option maxRecDepth 65536 in
private theorem traj19_ok : checkTraj 19 7320 1715 14630 allTbl traj19 = true := by decide +kernel

set_option maxRecDepth 65536 in
private theorem end_lookup : lookupRel 106947024 allTbl = some 11803508 := by decide +kernel

theorem main_proved : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H1 := by
  unfold OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H1
  have hb0 : (0 : ℕ) = relFc 14630 7320 0 := by simp [relFc]
  obtain ⟨hb1, hq0⟩ := chunk_step hb0 sealedC0.down
  obtain ⟨hb2, hq1⟩ := chunk_step hb1 sealedC1.down
  obtain ⟨hb3, hq2⟩ := chunk_step hb2 sealedC2.down
  obtain ⟨hb4, hq3⟩ := chunk_step hb3 sealedC3.down
  obtain ⟨hb5, hq4⟩ := chunk_step hb4 sealedC4.down
  obtain ⟨hb6, hq5⟩ := chunk_step hb5 sealedC5.down
  obtain ⟨hb7, hq6⟩ := chunk_step hb6 sealedC6.down
  obtain ⟨hb8, hq7⟩ := chunk_step hb7 sealedC7.down
  obtain ⟨hb9, hq8⟩ := chunk_step hb8 sealedC8.down
  obtain ⟨hb10, hq9⟩ := chunk_step hb9 sealedC9.down
  obtain ⟨hb11, hq10⟩ := chunk_step hb10 sealedC10.down
  obtain ⟨hb12, hq11⟩ := chunk_step hb11 sealedC11.down
  obtain ⟨hb13, hq12⟩ := chunk_step hb12 sealedC12.down
  obtain ⟨hb14, hq13⟩ := chunk_step hb13 sealedC13.down
  obtain ⟨hb15, hq14⟩ := chunk_step hb14 sealedC14.down
  obtain ⟨hb16, hq15⟩ := chunk_step hb15 sealedC15.down
  obtain ⟨hb17, hq16⟩ := chunk_step hb16 sealedC16.down
  obtain ⟨hb18, hq17⟩ := chunk_step hb17 sealedC17.down
  obtain ⟨hb19, hq18⟩ := chunk_step hb18 sealedC18.down
  obtain ⟨hb20, hq19⟩ := chunk_step hb19 sealedC19.down
  obtain ⟨hb21, hq20⟩ := chunk_step hb20 sealedC20.down
  obtain ⟨hb22, hq21⟩ := chunk_step hb21 sealedC21.down
  obtain ⟨hb23, hq22⟩ := chunk_step hb22 sealedC22.down
  obtain ⟨hb24, hq23⟩ := chunk_step hb23 sealedC23.down
  obtain ⟨hb25, hq24⟩ := chunk_step hb24 sealedC24.down
  obtain ⟨hb26, hq25⟩ := chunk_step hb25 sealedC25.down
  obtain ⟨hb27, hq26⟩ := chunk_step hb26 sealedC26.down
  obtain ⟨hb28, hq27⟩ := chunk_step hb27 sealedC27.down
  obtain ⟨hb29, hq28⟩ := chunk_step hb28 sealedC28.down
  obtain ⟨hb30, hq29⟩ := chunk_step hb29 sealedC29.down
  obtain ⟨hb31, hq30⟩ := chunk_step hb30 sealedC30.down
  obtain ⟨hb32, hq31⟩ := chunk_step hb31 sealedC31.down
  obtain ⟨hb33, hq32⟩ := chunk_step hb32 sealedC32.down
  have hq33 := (chunk_step hb33 sealedC33.down).2
  have hall : ∀ p ∈ allTbl, relFc 14630 7320 p.1 = p.2 := by
    intro p hp
    simp only [allTbl, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact hq0 p h
    · exact hq1 p h
    · exact hq2 p h
    · exact hq3 p h
    · exact hq4 p h
    · exact hq5 p h
    · exact hq6 p h
    · exact hq7 p h
    · exact hq8 p h
    · exact hq9 p h
    · exact hq10 p h
    · exact hq11 p h
    · exact hq12 p h
    · exact hq13 p h
    · exact hq14 p h
    · exact hq15 p h
    · exact hq16 p h
    · exact hq17 p h
    · exact hq18 p h
    · exact hq19 p h
    · exact hq20 p h
    · exact hq21 p h
    · exact hq22 p h
    · exact hq23 p h
    · exact hq24 p h
    · exact hq25 p h
    · exact hq26 p h
    · exact hq27 p h
    · exact hq28 p h
    · exact hq29 p h
    · exact hq30 p h
    · exact hq31 p h
    · exact hq32 p h
    · exact hq33 p h
  have hbase_pi2 : Nat.primeCounting' (2 * 7320) = 1715 := by
    rw [show 2 * 7320 = 14640 by omega]; exact primeCounting'_14640
  refine ⟨?_, ?_⟩
  · have hrel := lookupRel_spec hall end_lookup
    have hsub := primeCounting'_sub_eq_relFc (k := 14630) (A0 := 7320) (z := 213908688)
      (by omega) (by omega) (by omega) (by norm_num)
    have hmono := Nat.monotone_primeCounting' (show 2 * 7320 ≤ 213908688 by omega)
    rw [hbase_pi2, show 213908688 / 2 - 7320 = 106947024 by omega, hrel] at hsub
    omega
  · intro k hklo hkhi
    have hcases : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact checkTraj_spec (k := 16) (A0 := 7320) (base_pi := 1715) (klim := 14630)
        (by omega) (by omega) hbase_pi2 hall 1 traj16.tail traj16_ok
    · exact checkTraj_spec (k := 17) (A0 := 7320) (base_pi := 1715) (klim := 14630)
        (by omega) (by omega) hbase_pi2 hall 1 traj17.tail traj17_ok
    · exact checkTraj_spec (k := 18) (A0 := 7320) (base_pi := 1715) (klim := 14630)
        (by omega) (by omega) hbase_pi2 hall 1 traj18.tail traj18_ok
    · exact checkTraj_spec (k := 19) (A0 := 7320) (base_pi := 1715) (klim := 14630)
        (by omega) (by omega) hbase_pi2 hall 1 traj19.tail traj19_ok

end A247824R2H2H1

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H1 :=
  A247824R2H2H1.main_proved
