import OMAReductions.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1_H4_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

-- Step OeisA247824.conjecture_2.R1.H1.R1.H3.R1.H4.R1.H1: hypothesis H1 of reduction OeisA247824.conjecture_2.R1.H1.R1.H3.R1.H4.R1
-- Credit: @waleed2247
-- Lagarias-Miller-Odlyzko exact prime-counting, bitwise segmented sieve, and popcount adapted from @tushargupta-hy and @tharunekam.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA247824.conjecture_2.R2.H4.R2.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA247824.conjecture_2.R1.H1.R1.H3.R1.H1.lean

/-! Proof of OeisA247824.conjecture_2.R1.H1.R1.H3.R1.H4.R1.H1. -/

namespace A247824H1Band
open Finset ArithmeticFunction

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



/- ### A. LMO core (adapted from @tushargupta-hy H2Phi / H2Lmo / H2Small / H2Mu) -/

private def Φ (z k : ℕ) : ℕ := ((Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n)).card

private theorem phi_le_two (z k : ℕ) (hk : k ≤ 2) : Φ z k = z := by
  unfold Φ
  rw [filter_true_of_mem]
  · simp
  · intro n _ m hm h2; omega

private theorem phi_succ_of_not_prime {k : ℕ} (hk : ¬ k.Prime) (z : ℕ) : Φ z (k + 1) = Φ z k := by
  unfold Φ; congr 1; apply filter_congr; intro n _
  constructor
  · intro h m hm; exact h m (by omega)
  · intro h m hm h2 hmn
    rcases (show m < k ∨ m = k by omega) with hlt | rfl
    · exact h m hlt h2 hmn
    · have hm1 : m ≠ 1 := by omega
      have hmin := Nat.minFac_prime hm1
      have hlt : m.minFac < m := by
        rcases Nat.lt_or_ge m.minFac m with h1 | h1
        · exact h1
        · exact absurd (Nat.prime_def_minFac.mpr ⟨by omega, le_antisymm (Nat.minFac_le (by omega)) h1⟩) hk
      exact h m.minFac hlt hmin.two_le ((Nat.minFac_dvd m).trans hmn)

private theorem phi_succ_of_prime {p : ℕ} (hp : p.Prime) (z : ℕ) :
    Φ z (p + 1) + Φ (z / p) p = Φ z p := by
  unfold Φ
  set A := (Icc 1 z).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)
  have hsplit := card_filter_add_card_filter_not (s := A) (fun n => p ∣ n)
  have hA : ((Icc 1 z).filter (fun n => ∀ m < p + 1, 2 ≤ m → ¬ m ∣ n)) = A.filter (fun n => ¬ p ∣ n) := by
    ext n; simp only [A, mem_filter, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun m hm => h2 m (by omega)⟩, h2 p (by omega) hp.two_le⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, fun m hm h2m => ?_⟩
      rcases (show m < p ∨ m = p by omega) with hlt | rfl
      · exact h2 m hlt h2m
      · exact h3
  have hB : ((Icc 1 (z / p)).filter (fun n => ∀ m < p, 2 ≤ m → ¬ m ∣ n)).card = (A.filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p * m)
    · intro m hm; simp only [A, mem_filter, mem_Icc] at hm ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hm
      refine ⟨⟨⟨by nlinarith [hp.two_le], ?_⟩, ?_⟩, dvd_mul_right _ _⟩
      · have := Nat.div_mul_le_self z p; nlinarith [Nat.mul_le_mul_left p h2]
      · intro d hd h2d hdvd
        have hq := Nat.minFac_prime (show d ≠ 1 by omega)
        have hqd : d.minFac ∣ p * m := (Nat.minFac_dvd d).trans hdvd
        have hle := Nat.minFac_le (show 0 < d by omega)
        rcases (Nat.Prime.dvd_mul hq).mp hqd with c | c
        · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp c; omega
        · exact h3 d.minFac (by omega) hq.two_le c
    · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro n hn; simp only [A, mem_filter, mem_Icc] at hn
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨m, rfl⟩⟩ := hn
      refine ⟨m, ?_, rfl⟩; simp only [mem_filter, mem_Icc]
      refine ⟨⟨?_, ?_⟩, fun d hd h2d hdvd => h3 d hd h2d (hdvd.mul_left p)⟩
      · rcases Nat.eq_zero_or_pos m with rfl | h
        · simp at h1
        · exact h
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
  rw [hA, hB]; omega

private theorem phi_telescope (z k0 : ℕ) : ∀ K, k0 ≤ K →
    Φ z K + ∑ p ∈ (Ico k0 K).filter Nat.Prime, Φ (z / p) p = Φ z k0 := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [← ih]
    have hIco : Ico k0 (K + 1) = insert K (Ico k0 K) := by ext n; simp only [mem_Ico, mem_insert]; omega
    by_cases hp : K.Prime
    · rw [hIco, filter_insert, if_pos hp, sum_insert (by simp), ← phi_succ_of_prime hp z]; ring
    · rw [hIco, filter_insert, if_neg hp, phi_succ_of_not_prime hp]

private theorem phi_easy {z k : ℕ} (hk : 2 ≤ k) (hz : z < k ^ 2) (hkz : k ≤ z + 1) :
    Φ z k + Nat.primeCounting (k - 1) = 1 + Nat.primeCounting z := by
  have hset : (Icc 1 z).filter (fun n => ∀ m < k, 2 ≤ m → ¬ m ∣ n) =
      insert 1 ((Nat.primesLE z) \ (Nat.primesLE (k - 1))) := by
    ext n; simp only [mem_filter, mem_Icc, mem_insert, mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases hn : n = 1
      · exact Or.inl hn
      · right
        have hmf := Nat.minFac_prime hn
        have hge : k ≤ n.minFac := by by_contra hlt; exact h3 n.minFac (by omega) hmf.two_le (Nat.minFac_dvd n)
        have hprime : n.Prime := by
          by_contra hnp
          have := Nat.minFac_sq_le_self (by omega) hnp
          have : k ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
          omega
        refine ⟨⟨h2, hprime⟩, fun h => ?_⟩
        rw [hprime.minFac_eq] at hge; omega
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · refine ⟨⟨le_rfl, by omega⟩, fun m _ h2m hdvd => ?_⟩
        have := Nat.le_of_dvd one_pos hdvd; omega
      · have hkn : k ≤ n := by by_contra hlt; exact h3 ⟨by omega, h2⟩
        refine ⟨⟨h2.one_lt.le, h1⟩, fun m hm h2m hdvd => ?_⟩
        rcases (Nat.dvd_prime h2).mp hdvd with c | c <;> omega
  have hsub : Nat.primesLE (k - 1) ⊆ Nat.primesLE z := Nat.primesLE_mono (by omega)
  have h1 : (1 : ℕ) ∉ (Nat.primesLE z) \ (Nat.primesLE (k - 1)) := by simp [Nat.mem_primesLE, Nat.not_prime_one]
  have hc := card_le_card hsub
  unfold Φ
  rw [hset, card_insert_of_notMem h1, card_sdiff_of_subset hsub]
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc ⊢
  omega

private theorem phi_eq_relFc {z k : ℕ} (hk : 3 ≤ k) : Φ z k = relFc k 0 ((z + 1) / 2) := by
  unfold Φ relFc
  apply card_bij (fun n _ => n / 2)
  · intro n hn
    simp only [mem_filter, mem_Icc, mem_Ico, zero_add] at hn ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have hodd : n % 2 = 1 := by
      have h2n := h3 2 (by omega) le_rfl; omega
    refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
    rw [show 2 * (n / 2) + 1 = n by omega]; exact h3
  · intro a ha b hb hab
    simp only [mem_filter, mem_Icc] at ha hb
    have hao : a % 2 = 1 := by have := ha.2 2 (by omega) le_rfl; omega
    have hbo : b % 2 = 1 := by have := hb.2 2 (by omega) le_rfl; omega
    omega
  · intro i hi
    simp only [mem_filter, mem_Ico, zero_add] at hi
    refine ⟨2 * i + 1, ?_, by omega⟩
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hi.2⟩

private def SFP (P : ℕ → Prop) [DecidablePred P] (y : ℕ) : Finset ℕ :=
  (Icc 1 y).filter (fun n => Squarefree n ∧ ∀ q ∈ n.primeFactors, P q)

private theorem mu_prime_mul {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    moebius (p * m) = - moebius m := by
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
  rw [isMultiplicative_moebius.map_mul_of_coprime hcop, moebius_apply_prime hp]; ring

private theorem sum_split {p : ℕ} (hp : p.Prime) (y : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hPp : ¬ P p) (f : ℕ → ℤ) :
    ∑ n ∈ SFP (fun q => P q ∨ q = p) y, f n =
      ∑ n ∈ SFP P y, f n + ∑ m ∈ SFP P (y / p), f (p * m) := by
  classical
  have hpart := (sum_filter_add_sum_filter_not (s := SFP (fun q => P q ∨ q = p) y) (fun n => ¬ p ∣ n) f).symm
  rw [hpart]; congr 1
  · congr 1; ext n; simp only [SFP, mem_filter, mem_Icc]; constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; refine ⟨h1, h2, fun q hq => ?_⟩
      rcases h3 q hq with h | rfl
      · exact h
      · exact absurd (Nat.dvd_of_mem_primeFactors hq) h4
    · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, h2, fun q hq => Or.inl (h3 q hq)⟩, fun hd => ?_⟩
      exact hPp (h3 p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
  · apply sum_bij (fun n _ => n / p)
    · intro n hn; simp only [SFP, mem_filter, mem_Icc, not_not] at hn ⊢
      obtain ⟨⟨⟨h1, h2⟩, hsq, hpf⟩, hdvd⟩ := hn
      obtain ⟨m, rfl⟩ := hdvd
      have hm_eq : p * m / p = m := Nat.mul_div_cancel_left m hp.pos
      rw [hm_eq]
      have hm1 : 1 ≤ m := by rcases Nat.eq_zero_or_pos m with rfl | h <;> [simp at h1; exact h]
      have hmy : m ≤ y / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith [mul_comm p m])
      have hsq_m : Squarefree m := hsq.of_mul_right
      have hpm : ¬ p ∣ m := fun h => by
        have := hsq p (mul_dvd_mul_left p h); rw [Nat.isUnit_iff] at this; have := hp.two_le; omega
      refine ⟨⟨hm1, hmy⟩, hsq_m, fun q hq => ?_⟩
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      rcases hpf q (Nat.mem_primeFactors.mpr ⟨hqp, hqd.mul_left p, by positivity⟩) with h | rfl
      · exact h
      · exact absurd hqd hpm
    · intro a ha b hb hab
      simp only [mem_filter, not_not] at ha hb
      rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hab]
    · intro m hm; simp only [SFP, mem_filter, mem_Icc] at hm
      obtain ⟨⟨hm1, hmy⟩, hsq, hpf⟩ := hm
      have hpm : ¬ p ∣ m := fun hd => hPp (hpf p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩))
      refine ⟨p * m, ?_, Nat.mul_div_cancel_left m hp.pos⟩
      simp only [SFP, mem_filter, mem_Icc, not_not]
      refine ⟨⟨⟨by nlinarith [hp.two_le], by have := Nat.div_mul_le_self y p; nlinarith [Nat.mul_le_mul_left p hmy]⟩,
        (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hpm)).mpr ⟨hp.squarefree, hsq⟩, fun q hq => ?_⟩, dvd_mul_right _ _⟩
      rw [Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors] at hq
      rcases mem_union.mp hq with h | h
      · exact Or.inr (mem_singleton.mp h)
      · exact Or.inl (hpf q h)
    · intro n hn; simp only [mem_filter, not_not] at hn; rw [Nat.mul_div_cancel' hn.2]

private def Ord (k y z : ℕ) : ℤ := ∑ n ∈ SFP (· < k) y, moebius n * ((z / n : ℕ) : ℤ)
private def Inner (r k y z : ℕ) : ℤ :=
  ∑ n ∈ SFP (fun q => r < q ∧ q < k) y, if y < n * r then moebius n * ((Φ (z / (n * r)) r : ℕ) : ℤ) else 0
private def Spec (k y z : ℕ) : ℤ := ∑ r ∈ (range k).filter Nat.Prime, Inner r k y z

private theorem SFP_congr {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ q, q.Prime → (P q ↔ Q q)) (y : ℕ) : SFP P y = SFP Q y := by
  unfold SFP; apply filter_congr; intro n _
  constructor
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mp (hP q hq)⟩
  · rintro ⟨hs, hP⟩; exact ⟨hs, fun q hq => (h q (Nat.prime_of_mem_primeFactors hq)).mpr (hP q hq)⟩

private theorem SFP_zero (P : ℕ → Prop) [DecidablePred P] : SFP P 0 = ∅ := by unfold SFP; simp

private theorem SFP_empty_factors (P : ℕ → Prop) [DecidablePred P] (hP : ∀ q, q.Prime → ¬ P q)
    {y : ℕ} (hy : 1 ≤ y) : SFP P y = {1} := by
  ext n; simp only [SFP, mem_filter, mem_Icc, mem_singleton]
  constructor
  · rintro ⟨⟨h1, _⟩, _, hq⟩; by_contra hn
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_prime_and_dvd hn
    exact hP q hq1 (hq q (Nat.mem_primeFactors.mpr ⟨hq1, hq2, by omega⟩))
  · rintro rfl; exact ⟨⟨le_rfl, hy⟩, squarefree_one, by simp⟩

private theorem not_dvd_of_mem {P : ℕ → Prop} [DecidablePred P] {p m y : ℕ} (hp : p.Prime)
    (hPp : ¬ P p) (hm : m ∈ SFP P y) : ¬ p ∣ m := by
  intro h; simp only [SFP, mem_filter, mem_Icc] at hm
  exact hPp (hm.2.2 p (Nat.mem_primeFactors.mpr ⟨hp, h, by omega⟩))

private theorem ord_step {p : ℕ} (hp : p.Prime) (y z : ℕ) :
    Ord (p + 1) y z = Ord p y z - Ord p (y / p) (z / p) := by
  unfold Ord
  rw [SFP_congr (P := (· < p + 1)) (Q := fun q => q < p ∨ q = p) (fun q _ => by omega) y,
    sum_split hp y (· < p) (lt_irrefl p), sub_eq_add_neg, ← sum_neg_distrib]
  congr 1; apply sum_congr rfl; intro m hm
  rw [mu_prime_mul hp (not_dvd_of_mem (P := (· < p)) hp (lt_irrefl p) hm), Nat.mul_comm p m,
    ← Nat.div_div_eq_div_mul z m p, Nat.div_div_eq_div_mul, Nat.mul_comm m p, ← Nat.div_div_eq_div_mul]; ring

private theorem inner_step {p r : ℕ} (hp : p.Prime) (hr : r < p) (y z : ℕ) :
    Inner r (p + 1) y z = Inner r p y z - Inner r p (y / p) (z / p) := by
  unfold Inner
  rw [SFP_congr (P := fun q => r < q ∧ q < p + 1) (Q := fun q => (r < q ∧ q < p) ∨ q = p) (fun q _ => by omega) y,
    sum_split hp y (fun q => r < q ∧ q < p) (by omega), sub_eq_add_neg, ← sum_neg_distrib]
  congr 1; apply sum_congr rfl; intro m hm
  have hpm := not_dvd_of_mem hp (P := fun q => r < q ∧ q < p) (by omega) hm
  have hcond : (y < p * m * r) ↔ (y / p < m * r) := by
    rw [Nat.div_lt_iff_lt_mul hp.pos]; constructor <;> intro h <;> linarith [mul_comm p (m * r), mul_assoc p m r]
  have hz : z / (p * m * r) = z / p / (m * r) := by rw [Nat.div_div_eq_div_mul, mul_assoc]
  by_cases hc : y / p < m * r
  · rw [if_pos (hcond.mpr hc), if_pos hc, mu_prime_mul hp hpm, hz]; ring
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc]; ring

private theorem inner_self {p y : ℕ} (hy : 1 ≤ y) (z : ℕ) :
    Inner p (p + 1) y z = if y < p then ((Φ (z / p) p : ℕ) : ℤ) else 0 := by
  unfold Inner; rw [SFP_empty_factors _ (fun q _ => by omega) hy]; simp

private theorem lmo (k : ℕ) : ∀ y, 1 ≤ y → ∀ z, ((Φ z k : ℕ) : ℤ) = Ord k y z - Spec k y z := by
  induction k with
  | zero =>
    intro y hy z
    have h1 : SFP (· < 0) y = {1} := SFP_empty_factors _ (fun q _ => by omega) hy
    unfold Ord Spec; rw [h1]; simp [phi_le_two z 0 (by omega)]
  | succ k ih =>
    intro y hy z
    by_cases hk : k.Prime
    · have hstep := phi_succ_of_prime hk z
      have hspec : Spec (k + 1) y z = Spec k y z - Spec k (y / k) (z / k) +
          (if y < k then ((Φ (z / k) k : ℕ) : ℤ) else 0) := by
        unfold Spec
        have hr : (range (k + 1)).filter Nat.Prime = insert k ((range k).filter Nat.Prime) := by
          rw [range_add_one, filter_insert, if_pos hk]
        rw [hr, sum_insert (by simp), inner_self hy, ← sum_sub_distrib, add_comm]
        congr 1; apply sum_congr rfl; intro r hr'
        exact inner_step hk (by simpa using (mem_filter.mp hr').1) y z
      rw [hspec, ord_step hk]
      have hphi : ((Φ z (k + 1) : ℕ) : ℤ) = Φ z k - Φ (z / k) k := by omega
      rw [hphi, ih y hy z]
      by_cases hyk : y < k
      · have h0 : y / k = 0 := Nat.div_eq_of_lt hyk
        have ho : Ord k 0 (z / k) = 0 := by simp [Ord, SFP_zero]
        have hs : Spec k 0 (z / k) = 0 := by simp [Spec, Inner, SFP_zero]
        rw [if_pos hyk, h0, ho, hs]; ring
      · rw [if_neg hyk, ih (y / k) ((Nat.le_div_iff_mul_le hk.pos).mpr (by omega)) (z / k)]; ring
    · have hphi := phi_succ_of_not_prime hk z
      have hord : Ord (k + 1) y z = Ord k y z := by
        unfold Ord; rw [SFP_congr (P := (· < k + 1)) (Q := (· < k))
          (fun q hq => ⟨fun h => by rcases (show q < k ∨ q = k by omega) with h | rfl; exact h; exact absurd hq hk, fun h => by omega⟩) y]
      have hspec : Spec (k + 1) y z = Spec k y z := by
        unfold Spec; rw [range_add_one, filter_insert, if_neg hk]
        apply sum_congr rfl; intro r _; unfold Inner
        rw [SFP_congr (P := fun q => r < q ∧ q < k + 1) (Q := fun q => r < q ∧ q < k)
          (fun q hq => ⟨fun h => ⟨h.1, by rcases (show q < k ∨ q = k by omega) with h' | rfl; exact h'; exact absurd hq hk⟩, fun h => ⟨h.1, by omega⟩⟩) y]
      rw [hphi, hord, hspec, ih y hy z]

private theorem pi_assembly {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) :
    Φ x (y + 1) + ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) +
        Nat.primeCounting (K - 1) =
      1 + Nat.primeCounting x +
        ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, (1 + Nat.primeCounting (x / p)) := by
  have htel := phi_telescope x (y + 1) K hyK
  have hKx : K ≤ x + 1 := by
    rcases Nat.lt_or_ge (x + 1) K with h | h
    · have : (x + 1) ^ 2 ≤ (K - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2; nlinarith
    · exact h
  have hend := phi_easy h2K hK hKx
  have hterm : ∀ p ∈ (Ico (y + 1) K).filter Nat.Prime,
      Φ (x / p) p + Nat.primeCounting (p - 1) = 1 + Nat.primeCounting (x / p) := by
    intro p hp; simp only [mem_filter, mem_Ico] at hp
    obtain ⟨⟨h1, _⟩, hpr⟩ := hp
    apply phi_easy hpr.two_le
    · have hcube : x < p ^ 3 := lt_of_lt_of_le hy (Nat.pow_le_pow_left h1 3)
      have := Nat.div_mul_le_self x p
      by_contra hc; replace hc := Nat.le_of_not_lt hc
      have : p ^ 2 * p ≤ x / p * p := Nat.mul_le_mul_right p hc; nlinarith
    · have hpk : p ≤ K - 1 := by omega
      have hsq : p * p ≤ x := by nlinarith [Nat.pow_le_pow_left hpk 2]
      have : p ≤ x / p := (Nat.le_div_iff_mul_le (by omega)).mpr hsq; omega
  rw [← htel]
  have hsum := sum_congr rfl hterm
  rw [sum_add_distrib] at hsum; rw [← hsum]; omega

private theorem lmo_master {x y K : ℕ} (hK : x < K ^ 2) (hK2 : (K - 1) ^ 2 ≤ x) (h2K : 2 ≤ K)
    (hy : x < (y + 1) ^ 3) (hyK : y + 1 ≤ K) (hy1 : 1 ≤ y) :
    (Nat.primeCounting x : ℤ) =
      Ord (y + 1) y x - Spec (y + 1) y x +
        ((∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) : ℕ) : ℤ) +
        (Nat.primeCounting (K - 1) : ℤ) -
        ((∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (x / p) : ℕ) : ℤ) -
        (((Ico (y + 1) K).filter Nat.Prime).card : ℤ) - 1 := by
  have h := pi_assembly hK hK2 h2K hy hyK
  have hl := lmo (y + 1) y hy1 x
  have h1 : ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, (1 + Nat.primeCounting (x / p)) =
      ((Ico (y + 1) K).filter Nat.Prime).card + ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (x / p) := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  rw [h1] at h
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at h' ⊢
  linarith

/- ### B. Small-mask Mobius & exact Ord / Inner identities -/

private theorem sum_enum {d m off : ℕ} (hm : m < 2 ^ 2 ^ d) {s : Finset ℕ}
    (hs : ∀ i, i ∈ s ↔ off ≤ i ∧ m.testBit (i - off) = true) (f : ℕ → ℤ) :
    ∑ i ∈ s, f i = ((enumAcc d m off []).map f).sum := by
  have hnd := (enumAcc_nodup d m off [] hm List.nodup_nil (by simp)).1
  have hsp := enumAcc_spec d m off [] hm
  have hset : s = (enumAcc d m off []).toFinset := by
    ext i; simp only [List.mem_toFinset, hsp, List.not_mem_nil, or_false, hs]
  rw [hset, List.sum_toFinset _ hnd]

private def ValidC (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = cpat e.1 depth N
private def landFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => landFold t (Nat.land s e.2)
private theorem testBit_landFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidC N e) →
    ((landFold L s).testBit k = true ↔ (s.testBit k = true ∧ ∀ e ∈ L, ¬ e.1 ∣ k)) := by
  intro L; induction L with
  | nil => intro s _; simp [landFold]
  | cons e t ih =>
    intro s hv; obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [landFold]; rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.land s e.2).testBit k = (s.testBit k && (cpat e.1 depth N).testBit k) := by rw [hpat]; exact Nat.testBit_and _ _ _
    rw [this, testBit_cpat hp hlen hk]; simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]; tauto

private def ValidM (N : ℕ) (e : ℕ × ℕ) : Prop :=
  0 < e.1 ∧ ∃ depth, N ≤ e.1 * 2 ^ depth ∧ e.2 = periodic e.1 depth
private def xorFold : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | e :: t, s => xorFold t (Nat.xor s e.2)
private theorem testBit_xorFold {N k : ℕ} (hk : k < N) : ∀ (L : List (ℕ × ℕ)) (s : ℕ),
    (∀ e ∈ L, ValidM N e) →
    (xorFold L s).testBit k = (s.testBit k ^^ decide ((L.filter (fun e => e.1 ∣ k)).length % 2 = 1)) := by
  intro L; induction L with
  | nil => intro s _; simp [xorFold]
  | cons e t ih =>
    intro s hv; obtain ⟨hp, depth, hlen, hpat⟩ := hv e (by simp)
    simp only [xorFold]; rw [ih _ (fun e' he' => hv e' (List.mem_cons_of_mem _ he'))]
    have : (Nat.xor s e.2).testBit k = (s.testBit k ^^ (periodic e.1 depth).testBit k) := by rw [hpat]; exact Nat.testBit_xor _ _ _
    rw [this, testBit_periodic hp]
    have hk' : k < e.1 * 2 ^ depth := lt_of_lt_of_le hk hlen
    by_cases hd : e.1 ∣ k
    · have hm : k % e.1 = 0 := Nat.mod_eq_zero_of_dvd hd
      simp only [hk', hm, and_self, decide_true, List.filter_cons, hd]
      cases s.testBit k <;> cases h : decide ((List.filter (fun e => decide (e.1 ∣ k)) t).length % 2 = 1) <;> simp_all <;> omega
    · have hm : k % e.1 ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [hm, hd]

private def depthC (N m : ℕ) : ℕ := Nat.add (Nat.log2 (Nat.div N m)) 1
private def cEntry (N m : ℕ) : ℕ × ℕ := (m, cpat m (depthC N m) N)
private def mEntry (N m : ℕ) : ℕ × ℕ := (m, periodic m (depthC N m))
private theorem depthC_spec {N m : ℕ} (hm : 0 < m) : N ≤ m * 2 ^ depthC N m := by
  have h1 := @Nat.lt_log2_self (N / m); have h2 := Nat.lt_mul_div_succ N hm
  show N ≤ m * 2 ^ (Nat.log2 (N / m) + 1)
  calc N ≤ m * (N / m + 1) := h2.le
    _ ≤ m * 2 ^ (Nat.log2 (N / m) + 1) := Nat.mul_le_mul_left m h1
private theorem cEntry_valid {N m : ℕ} (hm : 0 < m) : ValidC N (cEntry N m) := ⟨hm, depthC N m, depthC_spec hm, rfl⟩
private theorem mEntry_valid {N m : ℕ} (hm : 0 < m) : ValidM N (mEntry N m) := ⟨hm, depthC N m, depthC_spec hm, rfl⟩

private noncomputable def sqPats (N s : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun k ih => cEntry N (Nat.mul (Nat.add k 2) (Nat.add k 2)) :: ih) s
private theorem mem_sqPats {N s : ℕ} {e : ℕ × ℕ} :
    e ∈ sqPats N s ↔ ∃ m, 2 ≤ m ∧ m < s + 2 ∧ e = cEntry N (m * m) := by
  induction s with
  | zero => show e ∈ ([] : List (ℕ × ℕ)) ↔ _; simp only [List.not_mem_nil, false_iff]; rintro ⟨m, h1, h2, _⟩; omega
  | succ s ih =>
    show e ∈ cEntry N ((s + 2) * (s + 2)) :: sqPats N s ↔ _; rw [List.mem_cons, ih]
    constructor
    · rintro (h | ⟨m, h1, h2, h3⟩); exact ⟨s + 2, by omega, by omega, h⟩; exact ⟨m, h1, by omega, h3⟩
    · rintro ⟨m, h1, h2, h3⟩
      rcases (show m = s + 2 ∨ m < s + 2 by omega) with rfl | h
      · exact Or.inl h3
      · exact Or.inr ⟨m, h1, h, h3⟩

private theorem sqfree_iff {n y : ℕ} (h1 : 1 ≤ n) (hy : n ≤ y) :
    Squarefree n ↔ ∀ m, 2 ≤ m → m * m ≤ y → ¬ (m * m) ∣ n := by
  constructor
  · intro hs m hm _ hd; have := hs m hd; rw [Nat.isUnit_iff] at this; omega
  · intro h x hx; rw [Nat.isUnit_iff]; by_contra hne
    rcases Nat.lt_or_ge x 2 with hlt | hge
    · interval_cases x
      · simp at hx; omega
      · exact hne rfl
    · exact h x hge (le_trans (Nat.le_of_dvd (by omega) hx) hy) hx

private noncomputable def sqMask (N s : ℕ) : ℕ := landFold (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
private theorem testBit_sqMask {N s n : ℕ} (hn : n < N) (hs : ∀ m, m * m < N → m < s + 2) :
    (sqMask N s).testBit n = true ↔ (1 ≤ n ∧ Squarefree n) := by
  unfold sqMask
  rw [testBit_landFold hn _ _ (fun e he => by obtain ⟨m, h1, _, rfl⟩ := mem_sqPats.mp he; exact cEntry_valid (by nlinarith))]
  have hb : (Nat.sub (Nat.pow 2 N) 2).testBit n = decide (1 ≤ n) := by
    show (2 ^ N - 2).testBit n = _
    have hN : 1 ≤ N := by omega
    have h2 : 2 ^ N - 2 = 2 * (2 ^ (N - 1) - 1) := by
      have : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
      have : 1 ≤ 2 ^ (N - 1) := Nat.one_le_two_pow; omega
    rw [h2]
    rcases n with _ | n
    · simp [Nat.testBit_zero]
    · rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num), Nat.testBit_two_pow_sub_one]; simp; omega
  rw [hb, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, (sqfree_iff (y := N - 1) h1 (by omega)).mpr fun m hm hmy hd => ?_⟩
    exact h2 _ (mem_sqPats.mpr ⟨m, hm, hs m (by omega), rfl⟩) hd
  · rintro ⟨h1, h2⟩; refine ⟨h1, fun e he hd => ?_⟩
    obtain ⟨m, hm1, _, rfl⟩ := mem_sqPats.mp he
    exact (sqfree_iff (y := N - 1) h1 (by omega)).mp h2 m hm1 (le_trans (Nat.le_of_dvd (by omega) hd) (by omega)) hd

private noncomputable def parMask (N : ℕ) (PL : List ℕ) : ℕ := xorFold (lmapP (mEntry N) PL) 0
private theorem testBit_parMask {N n : ℕ} {PL : List ℕ} (hn : n < N) (hpos : ∀ p ∈ PL, 0 < p) :
    (parMask N PL).testBit n = decide ((PL.filter (fun p => p ∣ n)).length % 2 = 1) := by
  unfold parMask
  rw [testBit_xorFold hn _ _ (fun e he => by rw [lmapP_eq] at he; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he; exact mEntry_valid (hpos p hp)),
    Nat.zero_testBit, Bool.false_xor, lmapP_eq]
  congr 3; rw [List.filter_map, List.length_map]; rfl

private noncomputable def negMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.land (sqMask (Nat.add y 1) s) (parMask (Nat.add y 1) PL)
private noncomputable def posMask (y s : ℕ) (PL : List ℕ) : ℕ :=
  Nat.xor (sqMask (Nat.add y 1) s) (negMask y s PL)

private structure PrimeList (y : ℕ) (PL : List ℕ) : Prop where
  nodup : PL.Nodup
  mem : ∀ p, p ∈ PL ↔ p.Prime ∧ p ≤ y

private theorem mu_of_bits {y n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL) (h1 : 1 ≤ n) (hy : n ≤ y)
    (hsq : Squarefree n) :
    moebius n = if (PL.filter (fun p => p ∣ n)).length % 2 = 1 then -1 else 1 := by
  have hmu : moebius n = (-1) ^ n.primeFactors.card := by
    rw [moebius_apply_of_squarefree hsq, ← (cardDistinctFactors_eq_cardFactors_iff_squarefree (by omega)).mpr hsq,
      cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]
  have hcard : n.primeFactors.card = (PL.filter (fun p => p ∣ n)).length := by
    rw [← List.toFinset_card_of_nodup (hPL.nodup.filter _)]
    congr 1; ext p; simp only [Nat.mem_primeFactors, List.mem_toFinset, List.mem_filter, hPL.mem, decide_eq_true_eq]
    exact ⟨fun ⟨hp, hd, _⟩ => ⟨⟨hp, le_trans (Nat.le_of_dvd (by omega) hd) hy⟩, hd⟩,
      fun ⟨⟨hp, _⟩, hd⟩ => ⟨hp, hd, by omega⟩⟩
  rw [hmu, hcard]
  split_ifs with h
  · rw [← Nat.odd_iff] at h; exact h.neg_one_pow
  · have h' : (PL.filter (fun p => p ∣ n)).length % 2 = 0 := by omega
    rw [← Nat.even_iff] at h'; exact h'.neg_one_pow

private theorem testBit_negMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (negMask y s PL).testBit n = true ↔ (1 ≤ n ∧ Squarefree n ∧ moebius n = -1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold negMask
  show (sqMask (y + 1) s &&& parMask (y + 1) PL).testBit n = true ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_sqMask (by omega) hs, testBit_parMask (by omega) hpos, decide_eq_true_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by rw [mu_of_bits hPL h1 hn h2, if_pos h3]⟩
  · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, h2⟩, ?_⟩
    rw [mu_of_bits hPL h1 hn h2] at h3; by_contra hc; rw [if_neg hc] at h3; norm_num at h3

private theorem testBit_posMask {y s n : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hn : n ≤ y) :
    (posMask y s PL).testBit n = true ↔ (1 ≤ n ∧ Squarefree n ∧ moebius n = 1) := by
  have hpos : ∀ p ∈ PL, 0 < p := fun p hp => ((hPL.mem p).mp hp).1.pos
  unfold posMask negMask
  show (sqMask (y + 1) s ^^^ (sqMask (y + 1) s &&& parMask (y + 1) PL)).testBit n = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_parMask (by omega) hpos]
  have hsq := testBit_sqMask (N := y + 1) (s := s) (n := n) (by omega) hs
  cases hb : (sqMask (y + 1) s).testBit n
  · simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, false_iff]
    rw [hb] at hsq; rintro ⟨h1, h2, _⟩; exact absurd (hsq.mpr ⟨h1, h2⟩) (by simp)
  · rw [hb] at hsq; obtain ⟨h1, h2⟩ := hsq.mp rfl
    rw [mu_of_bits hPL h1 hn h2]
    by_cases hc : (PL.filter (fun p => p ∣ n)).length % 2 = 1 <;> simp [hc, h1, h2]

private theorem landFold_le : ∀ (L : List (ℕ × ℕ)) (s : ℕ), landFold L s ≤ s := by
  intro L; induction L with
  | nil => intro _; exact le_rfl
  | cons _ _ ih => intro _; exact le_trans (ih _) Nat.and_le_left
private theorem sqMask_lt (N s : ℕ) : sqMask N s < 2 ^ N := by
  unfold sqMask; have := landFold_le (sqPats N s) (Nat.sub (Nat.pow 2 N) 2)
  have h2 : Nat.sub (Nat.pow 2 N) 2 < 2 ^ N := by
    show 2 ^ N - 2 < 2 ^ N
    have : 0 < 2 ^ N := by positivity
    omega
  omega
private theorem negMask_lt (y s : ℕ) (PL : List ℕ) : negMask y s PL < 2 ^ (y + 1) := lt_of_le_of_lt Nat.and_le_left (sqMask_lt _ _)
private theorem posMask_lt (y s : ℕ) (PL : List ℕ) : posMask y s PL < 2 ^ (y + 1) := Nat.xor_lt_two_pow (sqMask_lt _ _) (negMask_lt y s PL)
private theorem mask_bit_le {m N n : ℕ} (hm : m < 2 ^ N) (h : m.testBit n = true) : n < N := by
  by_contra hc
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
  exact Bool.false_ne_true h

private theorem ord_eq {y s d : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (x : ℕ) :
    Ord (y + 1) y x =
      ((enumAcc d (posMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum -
      ((enumAcc d (negMask y s PL) 0 []).map (fun n => ((x / n : ℕ) : ℤ))).sum := by
  have hle : ∀ m, m < 2 ^ (y + 1) → m < 2 ^ 2 ^ d := fun m hm => lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) hd)
  have hset : SFP (· < y + 1) y = (Icc 1 y).filter Squarefree := by
    unfold SFP; apply filter_congr; intro n hn; simp only [mem_Icc] at hn
    exact ⟨fun h => h.1, fun h => ⟨h, fun q hq => by have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq); omega⟩⟩
  unfold Ord; rw [hset]
  have hsplit : ∀ n ∈ (Icc 1 y).filter Squarefree,
      moebius n * ((x / n : ℕ) : ℤ) =
        (if moebius n = 1 then ((x / n : ℕ) : ℤ) else 0) - (if moebius n = -1 then ((x / n : ℕ) : ℤ) else 0) := by
    intro n hn; simp only [mem_filter, mem_Icc] at hn
    have hmu : moebius n = 1 ∨ moebius n = -1 := by rw [moebius_apply_of_squarefree hn.2]; exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  congr 1
  · apply sum_enum (hle _ (posMask_lt y s PL)); intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => (testBit_posMask hPL hs h2).mpr ⟨h1, h3, h4⟩,
      fun h => by have hn := mask_bit_le (posMask_lt y s PL) h; obtain ⟨h1, h3, h4⟩ := (testBit_posMask hPL hs (by omega)).mp h; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩⟩
  · apply sum_enum (hle _ (negMask_lt y s PL)); intro n
    simp only [mem_filter, mem_Icc, Nat.sub_zero, zero_le, true_and]
    exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => (testBit_negMask hPL hs h2).mpr ⟨h1, h3, h4⟩,
      fun h => by have hn := mask_bit_le (negMask_lt y s PL) h; obtain ⟨h1, h3, h4⟩ := (testBit_negMask hPL hs (by omega)).mp h; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩⟩

private noncomputable def roughMask (N : ℕ) (L : List ℕ) : ℕ :=
  landFold (lmapP (cEntry N) L) (Nat.sub (Nat.pow 2 N) 1)
private theorem testBit_roughMask {N n : ℕ} {L : List ℕ} (hn : n < N) (hpos : ∀ p ∈ L, 0 < p) :
    (roughMask N L).testBit n = true ↔ ∀ p ∈ L, ¬ p ∣ n := by
  unfold roughMask
  rw [testBit_landFold hn _ _ (fun e he => by rw [lmapP_eq] at he; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he; exact cEntry_valid (hpos p hp)),
    show Nat.sub (Nat.pow 2 N) 1 = 2 ^ N - 1 from rfl, Nat.testBit_two_pow_sub_one, lmapP_eq]
  simp [hn, cEntry]

private def leafMask (sgn rough : ℕ) (r y : ℕ) : ℕ :=
  Nat.shiftRight (Nat.land sgn rough) (Nat.add (Nat.div y r) 1)

private theorem inner_eq_exact {y s d r x R : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hd : y + 1 ≤ 2 ^ d) (hr : r.Prime)
    (hR : ∀ n, 1 ≤ n → n ≤ y → (R.testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q))
    (F : ℕ → ℕ) (hF : ∀ n, y / r < n → n ≤ y → F n = Φ (x / (n * r)) r) :
    Inner r (y + 1) y x =
      ((enumAcc d (leafMask (posMask y s PL) R r y) (y / r + 1) []).map (fun n => (F n : ℤ))).sum -
      ((enumAcc d (leafMask (negMask y s PL) R r y) (y / r + 1) []).map (fun n => (F n : ℤ))).sum := by
  have hlt : ∀ sg, sg < 2 ^ (y + 1) → leafMask sg R r y < 2 ^ 2 ^ d := by
    intro sg hsg; unfold leafMask; show (sg &&& R) >>> (y / r + 1) < _
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt Nat.and_le_left
      (lt_of_lt_of_le hsg (Nat.pow_le_pow_right (by norm_num) hd)))
  have hbit : ∀ sg n, y / r + 1 ≤ n → ((leafMask sg R r y).testBit (n - (y / r + 1)) = (sg.testBit n && R.testBit n)) := by
    intro sg n hn; unfold leafMask; show ((sg &&& R) >>> (y / r + 1)).testBit _ = _
    rw [Nat.testBit_shiftRight, Nat.testBit_and, show y / r + 1 + (n - (y / r + 1)) = n by generalize y / r = Q at *; omega]
  have hmem : ∀ n, n ∈ (SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r) ↔
      (y / r + 1 ≤ n ∧ n ≤ y ∧ Squarefree n ∧ ∀ q ∈ n.primeFactors, r < q) := by
    intro n; simp only [SFP, mem_filter, mem_Icc]
    have hdiv : y < n * r ↔ y / r + 1 ≤ n := by rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul hr.pos]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩; exact ⟨hdiv.mp h5, h2, h3, fun q hq => (h4 q hq).1⟩
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨by generalize y / r = Q at *; omega, h2⟩, h3, fun q hq => ⟨h4 q hq, ?_⟩⟩, hdiv.mpr h1⟩
      have := Nat.le_of_dvd (by generalize y / r = Q at *; omega) (Nat.dvd_of_mem_primeFactors hq); omega
  unfold Inner; rw [← sum_filter]
  have hsplit : ∀ n ∈ (SFP (fun q => r < q ∧ q < y + 1) y).filter (fun n => y < n * r),
      moebius n * ((Φ (x / (n * r)) r : ℕ) : ℤ) =
        (if moebius n = 1 then ((F n : ℕ) : ℤ) else 0) - (if moebius n = -1 then ((F n : ℕ) : ℤ) else 0) := by
    intro n hn
    obtain ⟨h1, h2, hsq, _⟩ := (hmem n).mp hn
    have hfn := hF n (by generalize y / r = Q at *; omega) h2
    have hmu : moebius n = 1 ∨ moebius n = -1 := by rw [moebius_apply_of_squarefree hsq]; exact neg_one_pow_eq_or ℤ _
    rcases hmu with h | h <;> simp [h, hfn]
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← sum_filter, ← sum_filter]
  congr 1
  · apply sum_enum (hlt _ (posMask_lt y s PL)); intro n; rw [mem_filter, hmem]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; refine ⟨h1, ?_⟩
      rw [hbit _ n h1, Bool.and_eq_true, testBit_posMask hPL hs h2, hR n (by generalize y / r = Q at *; omega) h2]
      exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
    · rintro ⟨h1, h2⟩; rw [hbit _ n h1, Bool.and_eq_true] at h2
      have hny := mask_bit_le (posMask_lt y s PL) h2.1
      rw [testBit_posMask hPL hs (by generalize y / r = Q at *; omega), hR n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
      exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩
  · apply sum_enum (hlt _ (negMask_lt y s PL)); intro n; rw [mem_filter, hmem]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩; refine ⟨h1, ?_⟩
      rw [hbit _ n h1, Bool.and_eq_true, testBit_negMask hPL hs h2, hR n (by generalize y / r = Q at *; omega) h2]
      exact ⟨⟨by generalize y / r = Q at *; omega, h3, h5⟩, h4⟩
    · rintro ⟨h1, h2⟩; rw [hbit _ n h1, Bool.and_eq_true] at h2
      have hny := mask_bit_le (negMask_lt y s PL) h2.1
      rw [testBit_negMask hPL hs (by generalize y / r = Q at *; omega), hR n (by generalize y / r = Q at *; omega) (by generalize y / r = Q at *; omega)] at h2
      exact ⟨⟨h1, by generalize y / r = Q at *; omega, h2.1.2.1, h2.2⟩, h2.1.2.2⟩

/- ### C. Small-r recursive Phi, 4096-bit popcount & query walker, and inner_easy -/

private def f2 (z : ℕ) : ℕ := z
private def f3 (z : ℕ) : ℕ := f2 z - f2 (z / 2)
private def f5 (z : ℕ) : ℕ := f3 z - f3 (z / 3)
private def f7 (z : ℕ) : ℕ := f5 z - f5 (z / 5)
private def f11 (z : ℕ) : ℕ := f7 z - f7 (z / 7)
private def f13 (z : ℕ) : ℕ := f11 z - f11 (z / 11)

private theorem ok2 (z : ℕ) : f2 z = Φ z 2 := (phi_le_two z 2 le_rfl).symm
private theorem ok3 (z : ℕ) : f3 z = Φ z 3 := by
  have h := phi_succ_of_prime (by norm_num : Nat.Prime 2) z; unfold f3; rw [ok2, ok2]; exact Nat.sub_eq_of_eq_add (by linarith)
private theorem ok5 (z : ℕ) : f5 z = Φ z 5 := by
  have h1 := phi_succ_of_prime (by norm_num : Nat.Prime 3) z
  have h2 := phi_succ_of_not_prime (by norm_num : ¬ Nat.Prime 4) z
  unfold f5; rw [ok3, ok3, h2]; exact Nat.sub_eq_of_eq_add (by linarith)
private theorem ok7 (z : ℕ) : f7 z = Φ z 7 := by
  have h1 := phi_succ_of_prime (by norm_num : Nat.Prime 5) z
  have h2 := phi_succ_of_not_prime (by norm_num : ¬ Nat.Prime 6) z
  unfold f7; rw [ok5, ok5, h2]; exact Nat.sub_eq_of_eq_add (by linarith)
private theorem ok11 (z : ℕ) : f11 z = Φ z 11 := by
  have h1 := phi_succ_of_prime (by norm_num : Nat.Prime 7) z
  have h2 := phi_succ_of_not_prime (by norm_num : ¬ Nat.Prime 8) z
  have h3 := phi_succ_of_not_prime (by norm_num : ¬ Nat.Prime 9) z
  have h4 := phi_succ_of_not_prime (by norm_num : ¬ Nat.Prime 10) z
  unfold f11; rw [ok7, ok7, h4, h3, h2]; exact Nat.sub_eq_of_eq_add (by linarith)
private theorem ok13 (z : ℕ) : f13 z = Φ z 13 := by
  have h1 := phi_succ_of_prime (by norm_num : Nat.Prime 11) z
  have h2 := phi_succ_of_not_prime (by norm_num : ¬ Nat.Prime 12) z
  unfold f13; rw [ok11, ok11, h2]; exact Nat.sub_eq_of_eq_add (by linarith)

private def ecnt4k (p13 u : ℕ) : ℕ := classSumP u p13 13 % 8191

private theorem ecnt4k_spec {u l N : ℕ} (hu : u < 2 ^ l) (hl : l ≤ 4096) (hN : l ≤ N) :
    ecnt4k (periodic 13 9) u = cntBits u N := by
  unfold ecnt4k; rw [classSumP_eq]
  have hg : 0 < 13 := by decide
  have hgM : 2 ^ 13 ≡ 1 [MOD 8191] := by decide
  have h := classSum_count (s := u) (W := 9) hg hgM
  have hW : 4096 ≤ 13 * 2 ^ 9 := by decide
  have hc : cntBits u (13 * 2 ^ 9) = cntBits u N := cntBits_congr hu (by omega) hN
  have hb : cntBits u N ≤ l := by rw [cntBits_congr hu hN le_rfl]; exact cntBits_le
  rw [hc] at h; unfold Nat.ModEq at h; rw [h, Nat.mod_eq_of_lt (by omega)]

private def consume4k (p13 mask off base acc : ℕ) : List ℕ → ℕ × List ℕ
  | [] => (acc, [])
  | q :: qs =>
    if Nat.ble off q && Nat.ble q (off + 4096) then
      let v := base + ecnt4k p13 (mask &&& (2 ^ (q - off) - 1))
      consume4k p13 mask off base (acc + v) qs
    else (acc, q :: qs)

private theorem consume4k_spec {k off base : ℕ} {L : List (ℕ × ℕ)}
    (hk : 3 ≤ k) (hv : ∀ e ∈ L, ValidPat 4096 e) (hL : Complete k L)
    (hbase : base = relFc k 0 off) :
    ∀ (qs : List ℕ) (acc : ℕ),
      let res := consume4k (periodic 13 9) (sieveSeg off 4096 L (2 ^ 4096 - 1)) off base acc qs
      acc + (qs.map (relFc k 0)).sum = res.1 + (res.2.map (relFc k 0)).sum := by
  intro qs; induction qs with
  | nil => intro acc; simp [consume4k]
  | cons q qs ih =>
    intro acc; simp only [consume4k]
    split_ifs with hcond
    · rw [Bool.and_eq_true] at hcond
      have h1 : off ≤ q := Nat.le_of_ble_eq_true hcond.1
      have h2 : q ≤ off + 4096 := Nat.le_of_ble_eq_true hcond.2
      set t := q - off
      have ht : t ≤ 4096 := by omega
      have hmask : (sieveSeg off 4096 L (2 ^ 4096 - 1) &&& (2 ^ t - 1)) =
          sieveSeg off 4096 L (2 ^ 4096 - 1) % 2 ^ t := Nat.and_two_pow_sub_one_eq_mod _ _
      have hecnt : ecnt4k (periodic 13 9) (sieveSeg off 4096 L (2 ^ 4096 - 1) % 2 ^ t) =
          ((Ico (0 + off) (0 + off + t)).filter (fun i => Surv k (2 * i + 1))).card := by
        rw [ecnt4k_spec (l := t) (N := 4096) (Nat.mod_lt _ (Nat.two_pow_pos _)) ht ht, zero_add]
        exact seg_count hk ht hv hL
      have hval : base + ecnt4k (periodic 13 9) (sieveSeg off 4096 L (2 ^ 4096 - 1) &&& (2 ^ t - 1)) =
          relFc k 0 q := by
        rw [hmask, hecnt, hbase, ← relFc_add, show off + t = q by omega]
      have hih := ih (acc + (base + ecnt4k (periodic 13 9) (sieveSeg off 4096 L (2 ^ 4096 - 1) &&& (2 ^ t - 1))))
      simp only [List.map_cons, List.sum_cons]; omega
    · rfl

private def walk4k (p13 : ℕ) (pats : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → List ℕ → Option ℕ
  | _, _, _, acc, [] => some acc
  | 0, _, _, _, _ :: _ => none
  | fuel + 1, off, base, acc, q :: qs =>
      let mask := sieveSeg off 4096 pats (2 ^ 4096 - 1)
      let res := consume4k p13 mask off base acc (q :: qs)
      walk4k p13 pats fuel (off + 4096) (base + ecnt4k p13 mask) res.1 res.2

private theorem walk4k_spec {k : ℕ} {pats : List (ℕ × ℕ)}
    (hk : 3 ≤ k) (hv : ∀ e ∈ pats, ValidPat 4096 e) (hL : Complete k pats) :
    ∀ (fuel off base acc : ℕ) (qs : List ℕ) (total : ℕ),
      base = relFc k 0 off →
      walk4k (periodic 13 9) pats fuel off base acc qs = some total →
      total = acc + (qs.map (relFc k 0)).sum := by
  intro fuel; induction fuel with
  | zero =>
    intro _ _ acc qs total _ hwalk
    cases qs with
    | nil => simp only [walk4k, Option.some.injEq] at hwalk; simp [hwalk]
    | cons _ _ => simp [walk4k] at hwalk
  | succ fuel ih =>
    intro off base acc qs total hbase hwalk
    cases qs with
    | nil => simp only [walk4k, Option.some.injEq] at hwalk; simp [hwalk]
    | cons q qs =>
      simp only [walk4k] at hwalk
      set mask := sieveSeg off 4096 pats (2 ^ 4096 - 1) with hmask_def
      have hmask_lt : mask < 2 ^ 4096 := by
        apply Nat.lt_pow_two_of_testBit; intro i hi
        by_cases hlt : i < 4096
        · omega
        · have h_af : ∀ (L : List (ℕ × ℕ)) (s : ℕ), s.testBit i = false → (sieveSeg off 4096 L s).testBit i = false := by
            intro L; induction L with
            | nil => intro s hs; exact hs
            | cons _ _ ihL => intro s hs; simp only [sieveSeg]; apply ihL; change (s &&& _).testBit i = false; rw [Nat.testBit_and, hs]; rfl
          apply h_af; rw [Nat.testBit_two_pow_sub_one]; simp [hlt]
      have hmod : mask % 2 ^ 4096 = mask := Nat.mod_eq_of_lt hmask_lt
      have hnext : base + ecnt4k (periodic 13 9) mask = relFc k 0 (off + 4096) := by
        rw [ecnt4k_spec (l := 4096) (N := 4096) hmask_lt le_rfl le_rfl, ← hmod, seg_count hk le_rfl hv hL, hbase, relFc_add, zero_add]
      have hcons := consume4k_spec hk hv hL hbase (q :: qs) acc
      rw [← hmask_def] at hcons
      have hrec := ih (off + 4096) (base + ecnt4k (periodic 13 9) mask)
        (consume4k (periodic 13 9) mask off base acc (q :: qs)).1
        (consume4k (periodic 13 9) mask off base acc (q :: qs)).2 total hnext hwalk
      omega

private theorem cofactors {r y : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r ^ 2) :
    SFP (fun q => r < q ∧ q < y + 1) y = insert 1 ((Ioc r y).filter Nat.Prime) := by
  classical
  ext n; simp only [SFP, mem_filter, mem_Icc, mem_insert, mem_Ioc]
  constructor
  · rintro ⟨⟨hn, hny⟩, _, hf⟩
    by_cases h1 : n = 1
    · exact Or.inl h1
    · have hm := Nat.minFac_prime h1
      have hmin := (hf _ (Nat.mem_primeFactors.mpr ⟨hm, n.minFac_dvd, by omega⟩)).1
      have hp : n.Prime := by
        by_contra h; have hsq := Nat.minFac_sq_le_self hn h; nlinarith [Nat.mul_self_lt_mul_self hmin]
      exact Or.inr ⟨⟨by simpa [hp.minFac_eq] using hmin, hny⟩, hp⟩
  · rintro (rfl | ⟨⟨hrn, hny⟩, hp⟩)
    · simp [show 1 ≤ y by omega]
    · refine ⟨⟨by omega, hny⟩, hp.squarefree, fun q hq => ?_⟩
      have hqp : q = n := by simpa [hp.primeFactors] using hq
      omega

private theorem inner_easy {r y x : ℕ} (hr : 2 ≤ r) (hy : r ≤ y) (hsmall : y ≤ r ^ 2)
    (hx : y ^ 3 ≤ x) (hfour : x ≤ r ^ 4) :
    Inner r (y + 1) y x = - ∑ p ∈ (Ioc r y).filter Nat.Prime,
      (1 + (Nat.primeCounting (x / (p * r)) : ℤ) - Nat.primeCounting (r - 1)) := by
  classical
  have hpr : Inner r (y + 1) y x = - ∑ p ∈ (Ioc r y).filter Nat.Prime, (Φ (x / (p * r)) r : ℤ) := by
    unfold Inner; rw [cofactors hr hy hsmall, sum_insert (by simp [show ¬ r < 1 by omega])]
    simp only [one_mul, if_neg (not_lt.mpr hy), zero_add, ← sum_neg_distrib]
    apply sum_congr rfl; intro p hp; simp only [mem_filter, mem_Ioc] at hp
    rw [if_pos (by nlinarith [hp.1.1, hp.1.2]), moebius_apply_prime hp.2]; ring
  rw [hpr]; congr 1; apply sum_congr rfl; intro p hp
  simp only [mem_filter, mem_Ioc] at hp; obtain ⟨⟨hrp, hpy⟩, _⟩ := hp
  have hd : 0 < p * r := Nat.mul_pos (by omega) (by omega)
  have hlow : r ≤ x / (p * r) := (Nat.le_div_iff_mul_le hd).mpr
    (le_trans (show r * (p * r) ≤ y ^ 3 by rw [show y ^ 3 = y * (y * y) by ring]; gcongr) hx)
  have hhigh : x / (p * r) < r ^ 2 := Nat.div_lt_of_lt_mul (lt_of_le_of_lt hfour
    (show r ^ 4 < p * r * r ^ 2 by rw [show r ^ 4 = r * r * r ^ 2 by ring]; gcongr))
  have h := phi_easy hr hhigh (by omega : r ≤ x / (p * r) + 1)
  have hi := congrArg (fun n : ℕ => (n : ℤ)) h; push_cast at hi; linarith

/- ### D. Sortedness of enumAcc / primesE and LMO evaluation loops -/

private theorem enumAcc_sorted : ∀ (d m off : ℕ) (acc : List ℕ), m < 2 ^ 2 ^ d →
    acc.Pairwise (· < ·) → (∀ j ∈ acc, off + 2 ^ d ≤ j) →
    (enumAcc d m off acc).Pairwise (· < ·) ∧ ∀ j ∈ enumAcc d m off acc, off ≤ j := by
  intro d
  induction d with
  | zero =>
    intro m off acc hm hpw hge
    have hm1 : m = 0 ∨ m = 1 := by simp at hm; omega
    rw [enumAcc_zero]
    rcases hm1 with rfl | rfl
    · exact ⟨hpw, fun j hj => by have := hge j hj; omega⟩
    · simp only [one_ne_zero, if_false, List.pairwise_cons, List.mem_cons]
      refine ⟨⟨fun j hj => by have := hge j hj; omega, hpw⟩, fun j hj => ?_⟩
      rcases hj with rfl | hj
      · exact le_rfl
      · have := hge j hj; omega
  | succ d ih =>
    intro m off acc hm hpw hge
    rw [enumAcc_succ]
    by_cases h0 : m = 0
    · subst h0
      exact ⟨hpw, fun j hj => le_trans (Nat.le_add_right _ _) (hge j hj)⟩
    · rw [if_neg h0]
      have hpow : 2 ^ 2 ^ (d + 1) = 2 ^ 2 ^ d * 2 ^ 2 ^ d := by rw [pow_succ, pow_mul, sq]
      have hlo : m % 2 ^ 2 ^ d < 2 ^ 2 ^ d := Nat.mod_lt _ (by positivity)
      have hhi : m >>> 2 ^ d < 2 ^ 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hm)
      have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      obtain ⟨pw1, ge1⟩ := ih _ (off + 2 ^ d) acc hhi hpw
        (fun j hj => by have := hge j hj; rw [h2] at this; linarith)
      exact ih _ off _ hlo pw1 ge1

private theorem primesE_sorted {S k a b d : ℕ} (_hk : 3 ≤ k) (_hka : k ≤ a) (_hb : b ≤ k ^ 2)
    (_hS : b / 2 ≤ S) (hd : b / 2 - a / 2 ≤ 2 ^ d) :
    (primesE S k a b d).Pairwise (· < ·) := by
  set lo := a / 2
  set len := b / 2 - a / 2
  set m := (oddTab S k >>> lo) % 2 ^ len
  have hlt : m < 2 ^ 2 ^ d :=
    lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by norm_num) hd)
  have hpw := (enumAcc_sorted d m 0 [] hlt List.Pairwise.nil (by simp)).1
  have heq : primesE S k a b d = (enumAcc d m 0 []).map (fun j => 2 * (lo + j) + 1) := by
    unfold primesE; rw [lmapN_eq]; rfl
  rw [heq, List.pairwise_map]
  exact hpw.imp (fun {i j} h => by omega)

private theorem pairwise_append_of_range {l1 l2 : List ℕ} {a b c : ℕ}
    (hp1 : l1.Pairwise (· < ·)) (hp2 : l2.Pairwise (· < ·))
    (h1 : ∀ p, p ∈ l1 ↔ p.Prime ∧ a ≤ p ∧ p < b)
    (h2 : ∀ p, p ∈ l2 ↔ p.Prime ∧ b ≤ p ∧ p < c) :
    (l1 ++ l2).Pairwise (· < ·) := by
  rw [List.pairwise_append]
  refine ⟨hp1, hp2, fun p hp q hq => ?_⟩
  have := ((h1 p).mp hp).2.2
  have := ((h2 q).mp hq).2.1
  omega

private theorem primeCounting_of_no_primes {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ q, q.Prime → a < q → q ≤ b → False) :
    Nat.primeCounting b = Nat.primeCounting a := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  congr 1; ext q; simp only [Nat.mem_primesLE]
  constructor
  · rintro ⟨hqb, hqp⟩
    refine ⟨?_, hqp⟩
    by_contra hlt; exact hno q hqp (by omega) hqb
  · rintro ⟨hqa, hqp⟩; exact ⟨hqa.trans hab, hqp⟩

private theorem primeCounting_prime {p : ℕ} (hp : p.Prime) :
    Nat.primeCounting p = Nat.primeCounting (p - 1) + 1 := by
  have h1 : 1 ≤ p := hp.one_lt.le
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.sub_add_cancel h1, Nat.count_succ, if_pos hp]

private theorem sum_primeCounting_pred (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Nat.primeCounting (p - 1) =
      Nat.primeCounting n * (Nat.primeCounting n - 1) / 2 := by
  let f : ℕ → ℕ := fun p => Nat.primeCounting (p - 1)
  have hf_eq : ∀ p, Nat.Prime p → f p = Nat.count Nat.Prime p := by
    intro p hp; have hpos : 1 ≤ p := hp.one_lt.le
    change Nat.count Nat.Prime (p - 1 + 1) = Nat.count Nat.Prime p
    rw [Nat.sub_add_cancel hpos]
  have hinj : Set.InjOn f (Nat.primesLE n) := by
    intro p hp q hq heq
    have hpP : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hqP : q.Prime := (Nat.mem_primesLE.mp hq).2
    rw [hf_eq p hpP, hf_eq q hqP] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : Nat.count Nat.Prime p < Nat.count Nat.Prime (p + 1) := by rw [Nat.count_succ, if_pos hpP]; omega
      have h2 : Nat.count Nat.Prime (p + 1) ≤ Nat.count Nat.Prime q := Nat.count_monotone Nat.Prime hlt
      omega
    · have h1 : Nat.count Nat.Prime q < Nat.count Nat.Prime (q + 1) := by rw [Nat.count_succ, if_pos hqP]; omega
      have h2 : Nat.count Nat.Prime (q + 1) ≤ Nat.count Nat.Prime p := Nat.count_monotone Nat.Prime hgt
      omega
  have hsub : (Nat.primesLE n).image f ⊆ Finset.range (Nat.primeCounting n) := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    rw [Finset.mem_range]; obtain ⟨hpn, hpP⟩ := Nat.mem_primesLE.mp hp
    rw [hf_eq p hpP]
    have h1 : Nat.count Nat.Prime p < Nat.count Nat.Prime (p + 1) := by rw [Nat.count_succ, if_pos hpP]; omega
    have h2 : Nat.count Nat.Prime (p + 1) ≤ Nat.count Nat.Prime (n + 1) := Nat.count_monotone Nat.Prime (by omega)
    exact lt_of_lt_of_le h1 h2
  have himg : (Nat.primesLE n).image f = Finset.range (Nat.primeCounting n) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.primesLE_card_eq_primeCounting])
  have hsum : ∑ p ∈ Nat.primesLE n, f p = ∑ k ∈ (Nat.primesLE n).image f, k := by
    rw [Finset.sum_image]; intro a ha b hb hab; exact hinj ha hb hab
  rw [show ∑ p ∈ Nat.primesLE n, Nat.primeCounting (p - 1) = ∑ p ∈ Nat.primesLE n, f p from rfl,
    hsum, himg, Finset.sum_range_id]

private theorem sum_Ico_primeCounting_pred {y K cy cK : ℕ} (hyK : y + 1 ≤ K)
    (hy : Nat.primeCounting y = cy) (hK : Nat.primeCounting (K - 1) = cK) :
    ∑ p ∈ (Ico (y + 1) K).filter Nat.Prime, Nat.primeCounting (p - 1) =
      cK * (cK - 1) / 2 - cy * (cy - 1) / 2 := by
  have hsub : Nat.primesLE y ⊆ Nat.primesLE (K - 1) := Nat.primesLE_mono (by omega)
  have hdiff : Nat.primesLE (K - 1) \ Nat.primesLE y = (Ico (y + 1) K).filter Nat.Prime := by
    ext p; simp only [mem_sdiff, Nat.mem_primesLE, mem_filter, mem_Ico]
    by_cases hp : p.Prime
    · simp [hp]; omega
    · simp [hp]
  have hsplit := Finset.sum_sdiff (f := fun p => Nat.primeCounting (p - 1)) hsub
  rw [hdiff, sum_primeCounting_pred, sum_primeCounting_pred, hy, hK] at hsplit
  omega

private theorem card_Ico_prime {y K cy cK : ℕ} (hyK : y + 1 ≤ K)
    (hy : Nat.primeCounting y = cy) (hK : Nat.primeCounting (K - 1) = cK) :
    ((Ico (y + 1) K).filter Nat.Prime).card = cK - cy := by
  have hsub : Nat.primesLE y ⊆ Nat.primesLE (K - 1) := Nat.primesLE_mono (by omega)
  have hdiff : Nat.primesLE (K - 1) \ Nat.primesLE y = (Ico (y + 1) K).filter Nat.Prime := by
    ext p; simp only [mem_sdiff, Nat.mem_primesLE, mem_filter, mem_Ico]
    by_cases hp : p.Prime
    · simp [hp]; omega
    · simp [hp]
  have h := Finset.card_sdiff_add_card_eq_card hsub
  rw [hdiff, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting, hy, hK] at h
  omega

/- ### E. Spec(17..Rsplit) loop and Spec(Rsplit..y) loop -/

private theorem finset_sum_toFinset {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (l : List α) (h : l.Nodup) (f : α → β) :
    ∑ a ∈ l.toFinset, f a = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h.1), List.map_cons, List.sum_cons, ih h.2]

private theorem list_sum_reverse_map (L : List ℕ) (f g : ℕ → ℕ) :
    ((L.reverse.map g).map f).sum = (L.map (fun a => f (g a))).sum := by
  rw [List.map_map, List.map_reverse, List.sum_reverse]; rfl

private theorem list_sum_natCast (L : List ℕ) (f : ℕ → ℕ) :
    (L.map (fun a => (f a : ℤ))).sum = ((L.map f).sum : ℤ) := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]

private theorem list_sum_map_add (L : List ℕ) (f g : ℕ → ℕ) (c : ℕ) :
    (L.map (fun a => f (g a) + c)).sum = ((L.map g).map f).sum + c * L.length := by
  induction L with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

private noncomputable def specMidLoop (x y : ℕ) (p13 : ℕ) (posM negM : ℕ) :
    List ℕ → ℕ → List (ℕ × ℕ) → ℤ → Option ℤ
  | [], _, _, acc => some acc
  | r :: rs, rough, curPats, acc =>
      let rough' := Nat.land rough (cpat r (depthC (y + 1) r) (y + 1))
      let pL := (enumAcc 11 (leafMask posM rough' r y) (y / r + 1) []).reverse.map (fun n => (x / (n * r) + 1) / 2)
      let nL := (enumAcc 11 (leafMask negM rough' r y) (y / r + 1) []).reverse.map (fun n => (x / (n * r) + 1) / 2)
      match walk4k p13 curPats 190 0 0 0 pL, walk4k p13 curPats 190 0 0 0 nL with
      | some pSum, some nSum =>
          let patR := (r, cpat r (depthOf 4096 r) (4096 + r))
          specMidLoop x y p13 posM negM rs rough' (patR :: curPats) (acc + (pSum : ℤ) - (nSum : ℤ))
      | _, _ => none

private theorem specMidLoop_spec {x y s hi : ℕ} {PL : List ℕ} (hPL : PrimeList y PL)
    (hs : ∀ m, m * m < y + 1 → m < s + 2) (hy11 : y + 1 ≤ 2 ^ 11) :
    ∀ (rs : List ℕ) (prev rough : ℕ) (curPats : List (ℕ × ℕ)) (acc tot : ℤ),
      3 ≤ prev →
      (∀ e ∈ curPats, ValidPat 4096 e) → Complete prev curPats →
      (∀ n, 1 ≤ n → n ≤ y → (rough.testBit n = true ↔ ∀ q ∈ n.primeFactors, prev ≤ q)) →
      rs.Pairwise (· < ·) →
      (∀ p, p ∈ rs ↔ p.Prime ∧ prev ≤ p ∧ p < hi) →
      specMidLoop x y (periodic 13 9) (posMask y s PL) (negMask y s PL) rs rough curPats acc = some tot →
      tot = acc + ∑ r ∈ (Ico prev hi).filter Nat.Prime, Inner r (y + 1) y x := by
  intro rs
  induction rs with
  | nil =>
    intro prev rough curPats acc tot _ _ _ _ _ hmem hrun
    simp only [specMidLoop, Option.some.injEq] at hrun
    have hemp : (Ico prev hi).filter Nat.Prime = ∅ := by
      ext p; simp only [mem_filter, mem_Ico, notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, hp⟩; exact absurd ((hmem p).mpr ⟨hp, h1, h2⟩) (by simp)
    rw [hemp, sum_empty, add_zero, hrun]
  | cons r rs ih =>
    intro prev rough curPats acc tot hprev hval hcomp hrough hpw hmem hrun
    simp only [List.pairwise_cons] at hpw
    have hr_spec := (hmem r).mp (by simp)
    have hr_prime : r.Prime := hr_spec.1
    have hr_ge : prev ≤ r := hr_spec.2.1
    have hr_lt : r < hi := hr_spec.2.2
    have hno : ∀ q, q.Prime → prev ≤ q → q < r → False := by
      intro q hqp hq1 hq2
      have hqmem := (hmem q).mpr ⟨hqp, hq1, by omega⟩
      rcases List.mem_cons.mp hqmem with rfl | hqrs
      · omega
      · have := hpw.1 q hqrs; omega
    have hcomp_r : Complete r curPats := by
      refine ⟨fun e he => ⟨(hcomp.1 e he).1, by have := (hcomp.1 e he).2; omega⟩, fun p hp h3 hpr => ?_⟩
      by_cases hpp : p < prev
      · exact hcomp.2 p hp h3 hpp
      · exact absurd (hno p hp (by omega) hpr) id
    set rough' := Nat.land rough (cpat r (depthC (y + 1) r) (y + 1)) with hrough'_def
    have hrough' : ∀ n, 1 ≤ n → n ≤ y → (rough'.testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q) := by
      intro n h1 hny
      have hbit : rough'.testBit n = (rough.testBit n && (cpat r (depthC (y + 1) r) (y + 1)).testBit n) :=
        Nat.testBit_and _ _ _
      rw [hbit, Bool.and_eq_true, hrough n h1 hny, testBit_cpat hr_prime.pos (depthC_spec hr_prime.pos) (by omega),
        decide_eq_true_iff]
      constructor
      · rintro ⟨h1', h2'⟩ q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqge := h1' q hq
        by_contra hle
        rcases (show q < r ∨ q = r by omega) with hlt | rfl
        · exact hno q hqp hqge hlt
        · exact h2' (Nat.dvd_of_mem_primeFactors hq)
      · intro h
        refine ⟨fun q hq => by have := h q hq; omega, fun hd => ?_⟩
        have := h r (Nat.mem_primeFactors.mpr ⟨hr_prime, hd, by omega⟩); omega
    simp only [specMidLoop] at hrun
    rw [← hrough'_def] at hrun
    set pL := (enumAcc 11 (leafMask (posMask y s PL) rough' r y) (y / r + 1) []).reverse.map (fun n => (x / (n * r) + 1) / 2)
    set nL := (enumAcc 11 (leafMask (negMask y s PL) rough' r y) (y / r + 1) []).reverse.map (fun n => (x / (n * r) + 1) / 2)
    cases hp_res : walk4k (periodic 13 9) curPats 190 0 0 0 pL with
    | none => rw [hp_res] at hrun; simp at hrun
    | some pSum =>
      cases hn_res : walk4k (periodic 13 9) curPats 190 0 0 0 nL with
      | none => rw [hp_res, hn_res] at hrun; simp at hrun
      | some nSum =>
        rw [hp_res, hn_res] at hrun
        have hp_eq := walk4k_spec (by omega : 3 ≤ r) hval hcomp_r 190 0 0 0 pL pSum (by simp [relFc]) hp_res
        have hn_eq := walk4k_spec (by omega : 3 ≤ r) hval hcomp_r 190 0 0 0 nL nSum (by simp [relFc]) hn_res
        have hinner : Inner r (y + 1) y x = (pSum : ℤ) - (nSum : ℤ) := by
          rw [inner_eq_exact hPL hs hy11 hr_prime hrough' (fun n => relFc r 0 ((x / (n * r) + 1) / 2))
            (fun n _ _ => (phi_eq_relFc (by omega)).symm)]
          have hp_cast : ((enumAcc 11 (leafMask (posMask y s PL) rough' r y) (y / r + 1) []).map
              (fun n => (relFc r 0 ((x / (n * r) + 1) / 2) : ℤ))).sum = (pSum : ℤ) := by
            rw [list_sum_natCast]
            have h1 := list_sum_reverse_map (enumAcc 11 (leafMask (posMask y s PL) rough' r y) (y / r + 1) [])
              (relFc r 0) (fun n => (x / (n * r) + 1) / 2)
            rw [Nat.zero_add] at hp_eq
            exact_mod_cast (h1.symm.trans hp_eq.symm)
          have hn_cast : ((enumAcc 11 (leafMask (negMask y s PL) rough' r y) (y / r + 1) []).map
              (fun n => (relFc r 0 ((x / (n * r) + 1) / 2) : ℤ))).sum = (nSum : ℤ) := by
            rw [list_sum_natCast]
            have h1 := list_sum_reverse_map (enumAcc 11 (leafMask (negMask y s PL) rough' r y) (y / r + 1) [])
              (relFc r 0) (fun n => (x / (n * r) + 1) / 2)
            rw [Nat.zero_add] at hn_eq
            exact_mod_cast (h1.symm.trans hn_eq.symm)
          rw [hp_cast, hn_cast]
        have hr_odd : r % 2 = 1 := by rcases hr_prime.eq_two_or_odd with rfl | h <;> omega
        set patR := (r, cpat r (depthOf 4096 r) (4096 + r)) with hpatR_def
        have hpatR_val : ValidPat 4096 patR := by
          refine ⟨hr_odd, depthOf 4096 r, ?_, rfl⟩
          have h1 := @Nat.lt_log2_self ((4096 + r) / r)
          have h2 := Nat.lt_mul_div_succ (4096 + r) hr_prime.pos
          show 4096 + r ≤ r * 2 ^ (Nat.log2 ((4096 + r) / r) + 1)
          calc 4096 + r ≤ r * ((4096 + r) / r + 1) := h2.le
            _ ≤ r * 2 ^ (Nat.log2 ((4096 + r) / r) + 1) := Nat.mul_le_mul_left r h1
        have hval' : ∀ e ∈ patR :: curPats, ValidPat 4096 e := by
          intro e he; rcases List.mem_cons.mp he with rfl | he; exact hpatR_val; exact hval e he
        have hcomp' : Complete (r + 1) (patR :: curPats) := by
          refine ⟨fun e he => ?_, fun p hp h3 hpr => ?_⟩
          · rcases List.mem_cons.mp he with rfl | he
            · rw [hpatR_def]; exact ⟨by omega, by omega⟩
            · exact ⟨(hcomp_r.1 e he).1, by have := (hcomp_r.1 e he).2; omega⟩
          · rcases (show p < r ∨ p = r by omega) with hlt | rfl
            · obtain ⟨e, he, hep⟩ := hcomp_r.2 p hp h3 hlt; exact ⟨e, List.mem_cons_of_mem _ he, hep⟩
            · exact ⟨patR, by simp, rfl⟩
        have hmem' : ∀ p, p ∈ rs ↔ p.Prime ∧ r + 1 ≤ p ∧ p < hi := by
          intro p; constructor
          · intro hp; have h1 := (hmem p).mp (List.mem_cons_of_mem _ hp); have h2 := hpw.1 p hp
            exact ⟨h1.1, by omega, h1.2.2⟩
          · rintro ⟨hp1, hp2, hp3⟩
            have h1 := (hmem p).mpr ⟨hp1, by omega, hp3⟩
            rcases List.mem_cons.mp h1 with rfl | h2
            · omega
            · exact h2
        have hih := ih (r + 1) rough' (patR :: curPats) (acc + (pSum : ℤ) - (nSum : ℤ)) tot
          (by omega) hval' hcomp' (fun n h1 hny => by simpa [Nat.succ_le_iff] using hrough' n h1 hny)
          hpw.2 hmem' hrun
        have hset : (Ico prev hi).filter Nat.Prime = insert r ((Ico (r + 1) hi).filter Nat.Prime) := by
          ext p; simp only [mem_filter, mem_Ico, mem_insert]; constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases hpr : p = r
            · exact Or.inl hpr
            · right; refine ⟨⟨?_, h2⟩, hp⟩
              by_contra hlt; exact hno p hp h1 (by omega)
          · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨hr_ge, hr_lt⟩, hr_prime⟩
            · exact ⟨⟨by omega, h2⟩, hp⟩
        rw [hset, sum_insert (by simp), hinner]
        linarith

private def specEasyLoop (x : ℕ) (p13 : ℕ) (pats200 : List (ℕ × ℕ)) :
    List ℕ → ℕ → ℤ → Option ℤ
  | [], _, acc => some acc
  | r :: rs, rank, acc =>
      let qs := rs.reverse.map (fun p => (x / (p * r) + 1) / 2)
      match walk4k p13 pats200 6 0 0 0 qs with
      | some s =>
          let term : ℤ := ((rank : ℤ) - 46) * (rs.length : ℤ) - (s : ℤ)
          specEasyLoop x p13 pats200 rs (rank + 1) (acc + term)
      | none => none


private theorem primeCounting_of_oddList {b : ℕ} {L : List ℕ} (hb : 2 < b)
    (hnd : L.Nodup) (hmem : ∀ p, p ∈ L ↔ p.Prime ∧ 3 ≤ p ∧ p < b) :
    Nat.primeCounting (b - 1) = 1 + L.length := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hset : Nat.primesLE (b - 1) = insert 2 L.toFinset := by
    ext p; simp only [Nat.mem_primesLE, mem_insert, List.mem_toFinset, hmem]
    constructor
    · rintro ⟨hle, hp⟩
      rcases (show p = 2 ∨ 3 ≤ p by have := hp.two_le; omega) with rfl | h3
      · exact Or.inl rfl
      · exact Or.inr ⟨hp, h3, by omega⟩
    · rintro (rfl | ⟨hp, _, hlt⟩)
      · exact ⟨by omega, by norm_num⟩
      · exact ⟨by omega, hp⟩
  have h2not : (2 : ℕ) ∉ L.toFinset := by
    simp only [List.mem_toFinset, hmem]; omega
  rw [hset, card_insert_of_notMem h2not, List.toFinset_card_of_nodup hnd]; omega

private noncomputable def primes200_early : List ℕ := [3,5,7,11,13] ++ primesE 128 15 15 200 7
private theorem pi_199 : Nat.primeCounting 199 = 46 := by
  have hsp : primes200_early.Nodup ∧ ∀ p, p ∈ primes200_early ↔ p.Prime ∧ 3 ≤ p ∧ p < 200 := by
    unfold primes200_early
    exact range_append (small_primes 15 [3,5,7,11,13] (by norm_num) (by decide) (by decide) (by decide))
      (primesE_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  have hlen : primes200_early.length = 45 := by decide +kernel
  have h := primeCounting_of_oddList (by norm_num : 2 < 200) hsp.1 hsp.2
  rw [show (200 - 1 : ℕ) = 199 by rfl] at h; omega


private theorem specEasyLoop_spec {x y : ℕ} {pats200 : List (ℕ × ℕ)}
    (hv : ∀ e ∈ pats200, ValidPat 4096 e) (hL : Complete 200 pats200)
    (hy3 : y ^ 3 ≤ x) (h200 : 200 * y ^ 2 ≤ x) :
    ∀ (rs : List ℕ) (lo rank : ℕ) (acc tot : ℤ),
      2 ≤ lo → y ≤ lo ^ 2 → x ≤ lo ^ 4 → x < 40000 * lo ^ 2 →
      rank = Nat.primeCounting (lo - 1) →
      rs.Pairwise (· < ·) →
      (∀ p, p ∈ rs ↔ p.Prime ∧ lo ≤ p ∧ p ≤ y) →
      specEasyLoop x (periodic 13 9) pats200 rs rank acc = some tot →
      tot = acc + ∑ r ∈ (Icc lo y).filter Nat.Prime, Inner r (y + 1) y x := by
  intro rs
  induction rs with
  | nil =>
    intro lo rank acc tot _ _ _ _ _ _ hmem hrun
    simp only [specEasyLoop, Option.some.injEq] at hrun
    have hemp : (Icc lo y).filter Nat.Prime = ∅ := by
      ext p; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, hp⟩; exact absurd ((hmem p).mpr ⟨hp, h1, h2⟩) (by simp)
    rw [hemp, sum_empty, add_zero, hrun]
  | cons r rs ih =>
    intro lo rank acc tot hlo hysq hfour hx40 hrank hpw hmem hrun
    simp only [List.pairwise_cons] at hpw
    have hr_spec := (hmem r).mp (by simp)
    have hr_prime : r.Prime := hr_spec.1
    have hr_ge : lo ≤ r := hr_spec.2.1
    have hr_le : r ≤ y := hr_spec.2.2
    have hno : ∀ q, q.Prime → lo ≤ q → q < r → False := by
      intro q hqp hq1 hq2
      have hqmem := (hmem q).mpr ⟨hqp, hq1, by omega⟩
      rcases List.mem_cons.mp hqmem with rfl | hqrs
      · omega
      · have := hpw.1 q hqrs; omega
    have hrank_r : rank = Nat.primeCounting (r - 1) := by
      rw [hrank]; symm
      exact primeCounting_of_no_primes (by omega) (fun q hqp h1 h2 => hno q hqp (by omega) (by omega))
    have hrs_mem : ∀ p, p ∈ rs ↔ p.Prime ∧ r + 1 ≤ p ∧ p ≤ y := by
      intro p; constructor
      · intro hp; have h1 := (hmem p).mp (List.mem_cons_of_mem _ hp); have h2 := hpw.1 p hp
        exact ⟨h1.1, by omega, h1.2.2⟩
      · rintro ⟨hp1, hp2, hp3⟩
        have h1 := (hmem p).mpr ⟨hp1, by omega, hp3⟩
        rcases List.mem_cons.mp h1 with rfl | h2
        · omega
        · exact h2
    simp only [specEasyLoop] at hrun
    set qs := rs.reverse.map (fun p => (x / (p * r) + 1) / 2)
    cases hw : walk4k (periodic 13 9) pats200 6 0 0 0 qs with
    | none => rw [hw] at hrun; simp at hrun
    | some s =>
      rw [hw] at hrun
      have hs_eq := walk4k_spec (by norm_num : 3 ≤ 200) hv hL 6 0 0 0 qs s (by simp [relFc]) hw
      have hset_ioc : (Ioc r y).filter Nat.Prime = rs.toFinset := by
        ext p; simp only [mem_filter, mem_Ioc, List.mem_toFinset, hrs_mem]; constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨hp, by omega, h2⟩
        · rintro ⟨hp, h1, h2⟩; exact ⟨⟨by omega, h2⟩, hp⟩
      have hnd_rs : rs.Nodup := hpw.2.imp (fun {a b} h => ne_of_lt h)
      have hcard_ioc : ((Ioc r y).filter Nat.Prime).card = rs.length := by
        rw [hset_ioc, List.toFinset_card_of_nodup hnd_rs]
      have hinner : Inner r (y + 1) y x = ((rank : ℤ) - 46) * (rs.length : ℤ) - (s : ℤ) := by
        have hysq_r : y ≤ r ^ 2 := hysq.trans (Nat.pow_le_pow_left hr_ge 2)
        have hfour_r : x ≤ r ^ 4 := hfour.trans (Nat.pow_le_pow_left hr_ge 4)
        rw [inner_easy hr_prime.two_le hr_le hysq_r hy3 hfour_r]
        have hterm : ∀ p ∈ (Ioc r y).filter Nat.Prime,
            (1 + (Nat.primeCounting (x / (p * r)) : ℤ) - (Nat.primeCounting (r - 1) : ℤ)) =
              (relFc 200 0 ((x / (p * r) + 1) / 2) : ℤ) + 46 - (rank : ℤ) := by
          intro p hp; simp only [mem_filter, mem_Ioc] at hp
          have hlo200 : 200 ≤ x / (p * r) := (Nat.le_div_iff_mul_le (by nlinarith)).mpr (by nlinarith)
          have hhi200 : x / (p * r) < 200 ^ 2 := Nat.div_lt_of_lt_mul (by
            have : lo ^ 2 ≤ p * r := by nlinarith
            nlinarith)
          have hpe := phi_easy (by norm_num : 2 ≤ 200) hhi200 (by omega)
          rw [phi_eq_relFc (by norm_num), show (200 - 1 : ℕ) = 199 by rfl, pi_199] at hpe
          have hpe_z := congrArg (fun n : ℕ => (n : ℤ)) hpe; push_cast at hpe_z
          rw [hrank_r]; linarith
        rw [sum_congr rfl hterm, sum_sub_distrib, sum_add_distrib, sum_const, sum_const,
          hcard_ioc, nsmul_eq_mul, nsmul_eq_mul]
        have hsum_rel : ∑ p ∈ (Ioc r y).filter Nat.Prime, (relFc 200 0 ((x / (p * r) + 1) / 2) : ℤ) = (s : ℤ) := by
          rw [hset_ioc, finset_sum_toFinset _ hnd_rs, list_sum_natCast]
          have h1 := list_sum_reverse_map rs (relFc 200 0) (fun p => (x / (p * r) + 1) / 2)
          rw [Nat.zero_add] at hs_eq
          exact_mod_cast (h1.symm.trans hs_eq.symm)
        rw [hsum_rel]; ring
      have hrank' : rank + 1 = Nat.primeCounting ((r + 1) - 1) := by
        rw [show r + 1 - 1 = r by omega, primeCounting_prime hr_prime, hrank_r]
      have hih := ih (r + 1) (rank + 1) (acc + (((rank : ℤ) - 46) * (rs.length : ℤ) - (s : ℤ))) tot
        (by omega) (hysq.trans (Nat.pow_le_pow_left (by omega) 2))
        (hfour.trans (Nat.pow_le_pow_left (by omega) 4))
        (lt_of_lt_of_le hx40 (Nat.mul_le_mul_left 40000 (Nat.pow_le_pow_left (by omega) 2)))
        hrank' hpw.2 hrs_mem hrun
      have hset : (Icc lo y).filter Nat.Prime = insert r ((Icc (r + 1) y).filter Nat.Prime) := by
        ext p; simp only [mem_filter, mem_Icc, mem_insert]; constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hpr : p = r
          · exact Or.inl hpr
          · right; refine ⟨⟨?_, h2⟩, hp⟩
            by_contra hlt; exact hno p hp h1 (by omega)
        · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨hr_ge, hr_le⟩, hr_prime⟩
          · exact ⟨⟨by omega, h2⟩, hp⟩
      rw [hset, sum_insert (by simp), hinner]
      linarith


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


/- ### F. Shared small-prime tables and LMO proofs for base endpoints -/

private noncomputable def primes200 : List ℕ :=
  [3,5,7,11,13] ++ primesE 128 15 15 200 7

private theorem primes200_spec :
    primes200.Nodup ∧ ∀ p, p ∈ primes200 ↔ p.Prime ∧ 3 ≤ p ∧ p < 200 := by
  unfold primes200
  exact range_append (small_primes 15 [3,5,7,11,13] (by norm_num) (by decide) (by decide) (by decide))
    (primesE_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)

private theorem primes200_odd : ∀ p ∈ primes200, p % 2 = 1 := fun p hp => by
  have ⟨hpr, h3, _⟩ := (primes200_spec.2 p).mp hp; rcases hpr.eq_two_or_odd with rfl | h <;> omega

private noncomputable def primes1230 : List ℕ :=
  [3,5,7,11,13] ++ primesE 64 15 15 128 7 ++ primesE 640 40 128 1230 10

private theorem primes1230_spec :
    primes1230.Nodup ∧ ∀ p, p ∈ primes1230 ↔ p.Prime ∧ 3 ≤ p ∧ p < 1230 := by
  unfold primes1230
  have h0 := small_primes 15 [3,5,7,11,13] (by norm_num) (by decide) (by decide) (by decide)
  have h1 := primesE_spec (S := 64) (k := 15) (a := 15) (b := 128) (d := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := primesE_spec (S := 640) (k := 40) (a := 128) (b := 1230) (d := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact range_append (range_append h0 h1 (by norm_num) (by norm_num)) h2 (by norm_num) (by norm_num)

private theorem primes1230_odd : ∀ p ∈ primes1230, p % 2 = 1 := fun p hp => by
  have ⟨hpr, h3, _⟩ := (primes1230_spec.2 p).mp hp; rcases hpr.eq_two_or_odd with rfl | h <;> omega

private theorem pi_1229 : Nat.primeCounting 1229 = 201 := by
  have hlen : primes1230.length = 200 := by decide +kernel
  have h := primeCounting_of_oddList (by norm_num : 2 < 1230) primes1230_spec.1 primes1230_spec.2
  rw [show (1230 - 1 : ℕ) = 1229 by rfl] at h; omega

private theorem pi_196 : Nat.primeCounting 196 = 44 := by
  have h197 : Nat.Prime 197 := by norm_num
  have h198 : ¬ Nat.Prime 198 := Nat.not_prime_mul (a := 2) (b := 99) (by omega) (by omega)
  have h199 : Nat.Prime 199 := by norm_num
  have h1 := primeCounting_prime h197
  have h2 := primeCounting_of_no_primes (a := 197) (b := 198) (by omega) (fun q hq _ _ => by
    have hq198 : q = 198 := by omega
    subst hq198; exact h198 hq)
  have h3 := primeCounting_prime h199
  have h4 := pi_199
  rw [show (197 - 1 : ℕ) = 196 by rfl] at h1
  rw [show (199 - 1 : ℕ) = 198 by rfl] at h3
  rw [h3, h2, h1] at h4
  omega

private theorem pi_210 : Nat.primeCounting 210 = 46 := by
  have h := primeCounting_of_no_primes (a := 199) (b := 210) (by omega) (fun q hq h1 h2 => by
    have hne_200 : q ≠ 200 := by rintro rfl; exact Nat.not_prime_mul (a := 2) (b := 100) (by omega) (by omega) hq
    have hne_201 : q ≠ 201 := by rintro rfl; exact Nat.not_prime_mul (a := 3) (b := 67) (by omega) (by omega) hq
    have hne_202 : q ≠ 202 := by rintro rfl; exact Nat.not_prime_mul (a := 2) (b := 101) (by omega) (by omega) hq
    have hne_203 : q ≠ 203 := by rintro rfl; exact Nat.not_prime_mul (a := 7) (b := 29) (by omega) (by omega) hq
    have hne_204 : q ≠ 204 := by rintro rfl; exact Nat.not_prime_mul (a := 2) (b := 102) (by omega) (by omega) hq
    have hne_205 : q ≠ 205 := by rintro rfl; exact Nat.not_prime_mul (a := 5) (b := 41) (by omega) (by omega) hq
    have hne_206 : q ≠ 206 := by rintro rfl; exact Nat.not_prime_mul (a := 2) (b := 103) (by omega) (by omega) hq
    have hne_207 : q ≠ 207 := by rintro rfl; exact Nat.not_prime_mul (a := 3) (b := 69) (by omega) (by omega) hq
    have hne_208 : q ≠ 208 := by rintro rfl; exact Nat.not_prime_mul (a := 2) (b := 104) (by omega) (by omega) hq
    have hne_209 : q ≠ 209 := by rintro rfl; exact Nat.not_prime_mul (a := 11) (b := 19) (by omega) (by omega) hq
    have hne_210 : q ≠ 210 := by rintro rfl; exact Nat.not_prime_mul (a := 2) (b := 105) (by omega) (by omega) hq
    omega)
  rw [h, pi_199]

private theorem small_prime_list (L : List ℕ) (r : ℕ)
    (h1 : ∀ p ∈ L, p ≤ r)
    (h2 : ∀ p ∈ Finset.range (r + 1), p ∈ L ↔ Nat.Prime p) :
    ∀ p, p ∈ L ↔ p.Prime ∧ p ≤ r := by
  intro p; constructor
  · intro hp; exact ⟨(h2 p (Finset.mem_range.mpr (by have := h1 p hp; omega))).mp hp, h1 p hp⟩
  · rintro ⟨hp, hle⟩; exact (h2 p (Finset.mem_range.mpr (by omega))).mpr hp

private theorem roughMask_small (y : ℕ) (L : List ℕ) (r : ℕ)
    (hL : ∀ p, p ∈ L ↔ p.Prime ∧ p ≤ r) :
    ∀ n, 1 ≤ n → n ≤ y → ((roughMask (y + 1) L).testBit n = true ↔ ∀ q ∈ n.primeFactors, r < q) := by
  intro n h1 hny
  have hpos : ∀ p ∈ L, 0 < p := fun p hp => ((hL p).mp hp).1.pos
  rw [testBit_roughMask (by omega) hpos]
  constructor
  · intro h q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    by_contra hle; exact h q ((hL q).mpr ⟨hqp, by omega⟩) (Nat.dvd_of_mem_primeFactors hq)
  · intro h p hp hd
    have hpp := (hL p).mp hp
    have := h p (Nat.mem_primeFactors.mpr ⟨hpp.1, hd, by omega⟩); omega


/- #### LMO endpoint `x0`: Nat.primeCounting 1409286143 = 70426037 (y=1121, K=37541, Rsplit=197) -/

private noncomputable def oddPrimesY_x0 : List ℕ :=
  [3,5,7,11,13] ++ primesE 64 15 15 128 7 ++ primesE 640 40 128 1122 10

private theorem oddPrimesY_x0_spec :
    oddPrimesY_x0.Pairwise (· < ·) ∧ ∀ p, p ∈ oddPrimesY_x0 ↔ p.Prime ∧ 3 ≤ p ∧ p < 1122 := by
  unfold oddPrimesY_x0
  have h0_s := small_primes 15 [3,5,7,11,13] (by norm_num) (by decide) (by decide) (by decide)
  have h0_pw : [3,5,7,11,13].Pairwise (· < ·) := by decide
  have h1_s := primesE_spec (S := 64) (k := 15) (a := 15) (b := 128) (d := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1_pw := primesE_sorted (S := 64) (k := 15) (a := 15) (b := 128) (d := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2_s := primesE_spec (S := 640) (k := 40) (a := 128) (b := 1122) (d := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2_pw := primesE_sorted (S := 640) (k := 40) (a := 128) (b := 1122) (d := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h01_s := range_append h0_s h1_s (by norm_num) (by norm_num)
  have h01_pw := pairwise_append_of_range h0_pw h1_pw h0_s.2 h1_s.2
  exact ⟨pairwise_append_of_range h01_pw h2_pw h01_s.2 h2_s.2, (range_append h01_s h2_s (by norm_num) (by norm_num)).2⟩

private noncomputable def plY_x0 : List ℕ := 2 :: oddPrimesY_x0

private theorem plY_x0_spec : PrimeList 1121 plY_x0 := by
  refine ⟨List.nodup_cons.mpr ⟨fun h => by have := (oddPrimesY_x0_spec.2 2).mp h; omega,
    oddPrimesY_x0_spec.1.imp (fun {a b} h => ne_of_lt h)⟩, fun p => ?_⟩
  simp only [plY_x0, List.mem_cons, oddPrimesY_x0_spec.2]
  constructor
  · rintro (rfl | ⟨hp, _, h2⟩); exact ⟨by norm_num, by omega⟩; exact ⟨hp, by omega⟩
  · rintro ⟨hp, hle⟩
    rcases (show p = 2 ∨ 3 ≤ p by have := hp.two_le; omega) with rfl | h3
    · exact Or.inl rfl
    · exact Or.inr ⟨hp, h3, by omega⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedOrd_x0 :
    PLift ((((enumAcc 11 (posMask 1121 35 plY_x0) 0 []).map (fun n => 1409286143 / n)).sum = 3736879509) ∧
           (((enumAcc 11 (negMask 1121 35 plY_x0) 0 []).map (fun n => 1409286143 / n)).sum = 3749512729)) := ⟨by decide +kernel⟩

private noncomputable def leafF_x0 (r : ℕ) (f : ℕ → ℕ) (R : ℕ) : ℤ :=
  (((enumAcc 11 (leafMask (posMask 1121 35 plY_x0) R r 1121) (1121 / r + 1) []).map (fun n => f (1409286143 / (n * r)))).sum : ℤ) -
  (((enumAcc 11 (leafMask (negMask 1121 35 plY_x0) R r 1121) (1121 / r + 1) []).map (fun n => f (1409286143 / (n * r)))).sum : ℤ)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedSmall_x0 :
    PLift (leafF_x0 2 f2 (roughMask 1122 [2]) + leafF_x0 3 f3 (roughMask 1122 [2,3]) +
      leafF_x0 5 f5 (roughMask 1122 [2,3,5]) + leafF_x0 7 f7 (roughMask 1122 [2,3,5,7]) +
      leafF_x0 11 f11 (roughMask 1122 [2,3,5,7,11]) + leafF_x0 13 f13 (roughMask 1122 [2,3,5,7,11,13]) = -58089410) := ⟨by decide +kernel⟩

private noncomputable def midPrimes_x0 : List ℕ :=
  oddPrimesY_x0.filter (fun p => Nat.ble 17 p && Nat.ble p 196)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def sealedMid_x0 :
    PLift (specMidLoop 1409286143 1121 (periodic 13 9) (posMask 1121 35 plY_x0) (negMask 1121 35 plY_x0)
      midPrimes_x0 (roughMask 1122 [2,3,5,7,11,13]) (primePats 4096 [3,5,7,11,13]) 0 = some (-61357544)) := ⟨by decide +kernel⟩

private noncomputable def easyPrimes_x0 : List ℕ :=
  oddPrimesY_x0.filter (fun p => Nat.ble 197 p)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedEasy_x0 :
    PLift (specEasyLoop 1409286143 (periodic 13 9) (primePats 4096 primes200) easyPrimes_x0 44 0 = some (-6037558)) := ⟨by decide +kernel⟩

private noncomputable def p2Primes_x0 : List ℕ := primesE 18780 212 1122 37541 15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedP2_x0 :
    PLift (walk4k (periodic 13 9) (primePats 4096 primes1230) 190 0 0 0
      (p2Primes_x0.reverse.map (fun p => (1409286143 / p + 1) / 2)) = some 49545001) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
private noncomputable def sealedP2Len_x0 : PLift (p2Primes_x0.length = 3787) := ⟨by decide +kernel⟩

private theorem piY_x0 : Nat.primeCounting 1121 = 187 := by
  have hlen : oddPrimesY_x0.length = 186 := by decide +kernel
  have h := primeCounting_of_oddList (by norm_num : 2 < 1122)
    (oddPrimesY_x0_spec.1.imp (fun {a b} h => ne_of_lt h)) oddPrimesY_x0_spec.2
  rw [show (1122 - 1 : ℕ) = 1121 by rfl] at h; omega

private theorem pi_x0 : Nat.primeCounting 1409286143 = 70426037 := by
  have hhs : ∀ m, m * m < 1121 + 1 → m < 35 + 2 := fun m hm => by nlinarith
  have hord : Ord 1122 1121 1409286143 = -12633220 := by
    rw [ord_eq plY_x0_spec hhs (by norm_num : 1121 + 1 ≤ 2 ^ 11),
      list_sum_natCast, list_sum_natCast, sealedOrd_x0.down.1, sealedOrd_x0.down.2]
    norm_num
  have hspec_split : Spec 1122 1121 1409286143 =
      (Inner 2 1122 1121 1409286143 + Inner 3 1122 1121 1409286143 + Inner 5 1122 1121 1409286143 +
       Inner 7 1122 1121 1409286143 + Inner 11 1122 1121 1409286143 + Inner 13 1122 1121 1409286143) +
      (∑ r ∈ (Ico 17 197).filter Nat.Prime, Inner r 1122 1121 1409286143) +
      (∑ r ∈ (Icc 197 1121).filter Nat.Prime, Inner r 1122 1121 1409286143) := by
    unfold Spec
    have h1 : (range 1122).filter Nat.Prime =
        ({2, 3, 5, 7, 11, 13} : Finset ℕ) ∪ (Ico 17 197).filter Nat.Prime ∪ (Icc 197 1121).filter Nat.Prime := by
      ext p; simp only [mem_filter, mem_range, mem_union, mem_insert, mem_singleton, mem_Ico, mem_Icc]
      constructor
      · rintro ⟨hlt, hp⟩
        by_cases h17 : p < 17
        · left; left
          have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
            have := hp.two_le
            interval_cases p <;> first | omega | (exfalso; norm_num at hp)
          tauto
        · by_cases hrs : p < 197
          · left; right; exact ⟨⟨by omega, hrs⟩, hp⟩
          · right; exact ⟨⟨by omega, by omega⟩, hp⟩
      · rintro ((h | ⟨⟨_, _⟩, hp⟩) | ⟨⟨_, _⟩, hp⟩)
        · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by norm_num⟩
        · exact ⟨by omega, hp⟩
        · exact ⟨by omega, hp⟩
    rw [h1, sum_union, sum_union]
    · repeat rw [sum_insert (by decide)]
      rw [sum_singleton]; ring
    · rw [disjoint_left]; intro p hp1 hp2
      simp only [mem_insert, mem_singleton, mem_filter, mem_Ico] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [disjoint_left]; intro p hp1 hp2
      simp only [mem_union, mem_insert, mem_singleton, mem_filter, mem_Ico, mem_Icc] at hp1 hp2
      rcases hp1 with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨⟨_, _⟩, _⟩ <;> omega
  have hsmall :
      Inner 2 1122 1121 1409286143 + Inner 3 1122 1121 1409286143 + Inner 5 1122 1121 1409286143 +
      Inner 7 1122 1121 1409286143 + Inner 11 1122 1121 1409286143 + Inner 13 1122 1121 1409286143 = -58089410 := by
    have e2 := inner_eq_exact (x := 1409286143) (r := 2) (d := 11) plY_x0_spec hhs (by norm_num) (by norm_num)
      (roughMask_small 1121 [2] 2 (small_prime_list [2] 2 (by decide) (by decide)))
      (fun n => f2 (1409286143 / (n * 2))) (fun n _ _ => ok2 _)
    have e3 := inner_eq_exact (x := 1409286143) (r := 3) (d := 11) plY_x0_spec hhs (by norm_num) (by norm_num)
      (roughMask_small 1121 [2,3] 3 (small_prime_list [2,3] 3 (by decide) (by decide)))
      (fun n => f3 (1409286143 / (n * 3))) (fun n _ _ => ok3 _)
    have e5 := inner_eq_exact (x := 1409286143) (r := 5) (d := 11) plY_x0_spec hhs (by norm_num) (by norm_num)
      (roughMask_small 1121 [2,3,5] 5 (small_prime_list [2,3,5] 5 (by decide) (by decide)))
      (fun n => f5 (1409286143 / (n * 5))) (fun n _ _ => ok5 _)
    have e7 := inner_eq_exact (x := 1409286143) (r := 7) (d := 11) plY_x0_spec hhs (by norm_num) (by norm_num)
      (roughMask_small 1121 [2,3,5,7] 7 (small_prime_list [2,3,5,7] 7 (by decide) (by decide)))
      (fun n => f7 (1409286143 / (n * 7))) (fun n _ _ => ok7 _)
    have e11 := inner_eq_exact (x := 1409286143) (r := 11) (d := 11) plY_x0_spec hhs (by norm_num) (by norm_num)
      (roughMask_small 1121 [2,3,5,7,11] 11 (small_prime_list [2,3,5,7,11] 11 (by decide) (by decide)))
      (fun n => f11 (1409286143 / (n * 11))) (fun n _ _ => ok11 _)
    have e13 := inner_eq_exact (x := 1409286143) (r := 13) (d := 11) plY_x0_spec hhs (by norm_num) (by norm_num)
      (roughMask_small 1121 [2,3,5,7,11,13] 13 (small_prime_list [2,3,5,7,11,13] 13 (by decide) (by decide)))
      (fun n => f13 (1409286143 / (n * 13))) (fun n _ _ => ok13 _)
    rw [e2, e3, e5, e7, e11, e13]
    repeat rw [list_sum_natCast]
    exact sealedSmall_x0.down
  have hmid : ∑ r ∈ (Ico 17 197).filter Nat.Prime, Inner r 1122 1121 1409286143 = -61357544 := by
    have hcomp17 : Complete 17 (primePats 4096 [3,5,7,11,13]) :=
      primePats_complete (fun p => by
        have h1 := small_prime_list [2,3,5,7,11,13] 16 (by decide) (by decide) p
        constructor
        · intro hp
          have hmem : p ∈ [2,3,5,7,11,13] := List.mem_cons_of_mem 2 hp
          have hge : 3 ≤ p := by rcases List.mem_cons.mp hp with rfl | hp; omega; rcases List.mem_cons.mp hp with rfl | hp; omega; rcases List.mem_cons.mp hp with rfl | hp; omega; rcases List.mem_cons.mp hp with rfl | hp; omega; rcases List.mem_cons.mp hp with rfl | hp; omega; simp at hp
          exact ⟨(h1.mp hmem).1, hge, by have := (h1.mp hmem).2; omega⟩
        · rintro ⟨hp, h3, h17⟩
          have hmem := h1.mpr ⟨hp, by omega⟩
          rcases List.mem_cons.mp hmem with rfl | hrest
          · omega
          · exact hrest)
    have hval17 : ∀ e ∈ primePats 4096 [3,5,7,11,13], ValidPat 4096 e :=
      primePats_valid (by decide)
    have hrough17 : ∀ n, 1 ≤ n → n ≤ 1121 → ((roughMask 1122 [2,3,5,7,11,13]).testBit n = true ↔ ∀ q ∈ n.primeFactors, 17 ≤ q) := by
      intro n h1 hny
      rw [roughMask_small 1121 [2,3,5,7,11,13] 16 (small_prime_list [2,3,5,7,11,13] 16 (by decide) (by decide)) n h1 hny]
      constructor <;> (intro h q hq; have := h q hq; omega)
    have hmpw : midPrimes_x0.Pairwise (· < ·) := oddPrimesY_x0_spec.1.filter _
    have hmmem : ∀ p, p ∈ midPrimes_x0 ↔ p.Prime ∧ 17 ≤ p ∧ p < 197 := by
      intro p; unfold midPrimes_x0; rw [List.mem_filter, Bool.and_eq_true, oddPrimesY_x0_spec.2]
      simp only [Nat.ble_eq]
      exact ⟨fun ⟨⟨hp, _, _⟩, h1, h2⟩ => ⟨hp, by omega, by omega⟩, fun ⟨hp, h1, h2⟩ => ⟨⟨hp, by omega, by omega⟩, by omega, by omega⟩⟩
    have h := specMidLoop_spec plY_x0_spec hhs (by norm_num)
      midPrimes_x0 17 (roughMask 1122 [2,3,5,7,11,13]) (primePats 4096 [3,5,7,11,13]) 0 (-61357544)
      (by norm_num) hval17 hcomp17 hrough17 hmpw hmmem sealedMid_x0.down
    linarith
  have heasy : ∑ r ∈ (Icc 197 1121).filter Nat.Prime, Inner r 1122 1121 1409286143 = -6037558 := by
    have hepw : easyPrimes_x0.Pairwise (· < ·) := oddPrimesY_x0_spec.1.filter _
    have hemem : ∀ p, p ∈ easyPrimes_x0 ↔ p.Prime ∧ 197 ≤ p ∧ p ≤ 1121 := by
      intro p; unfold easyPrimes_x0; rw [List.mem_filter, oddPrimesY_x0_spec.2]
      simp only [Nat.ble_eq]
      exact ⟨fun ⟨⟨hp, _, _⟩, h1⟩ => ⟨hp, by omega, by omega⟩, fun ⟨hp, h1, h2⟩ => ⟨⟨hp, by omega, by omega⟩, by omega⟩⟩
    have h := specEasyLoop_spec (x := 1409286143) (y := 1121)
      (primePats_valid primes200_odd) (primePats_complete primes200_spec.2) (by norm_num) (by norm_num)
      easyPrimes_x0 197 44 0 (-6037558) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      pi_196.symm hepw hemem sealedEasy_x0.down
    linarith
  have hp2_spec : p2Primes_x0.Nodup ∧ ∀ p, p ∈ p2Primes_x0 ↔ p.Prime ∧ 1122 ≤ p ∧ p < 37541 :=
    primesE_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpiK : Nat.primeCounting 37540 = 3974 := by
    have hset : (Ico 1122 37541).filter Nat.Prime = p2Primes_x0.toFinset := by
      ext p; simp only [mem_filter, mem_Ico, List.mem_toFinset, hp2_spec.2]
      exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨hp, h1, h2⟩, fun ⟨hp, h1, h2⟩ => ⟨⟨h1, h2⟩, hp⟩⟩
    have hc : ((Ico 1122 37541).filter Nat.Prime).card = 3787 := by
      rw [hset, List.toFinset_card_of_nodup hp2_spec.1, sealedP2Len_x0.down]
    have hc2 := card_Ico_prime (y := 1121) (K := 37541) (cy := 187) (cK := Nat.primeCounting 37540)
      (by norm_num) piY_x0 rfl
    rw [show (1121 + 1 : ℕ) = 1122 by rfl] at hc2
    have hmono : 187 ≤ Nat.primeCounting 37540 := by rw [← piY_x0]; exact Nat.monotone_primeCounting (by norm_num)
    omega
  have hp2_sum : ∑ p ∈ (Ico 1122 37541).filter Nat.Prime, Nat.primeCounting (1409286143 / p) = 50302401 := by
    have hw := walk4k_spec (by norm_num : 3 ≤ 1230) (primePats_valid primes1230_odd) (primePats_complete primes1230_spec.2)
      190 0 0 0 (p2Primes_x0.reverse.map (fun p => (1409286143 / p + 1) / 2)) 49545001 (by simp [relFc]) sealedP2_x0.down
    rw [Nat.zero_add] at hw
    have hset : (Ico 1122 37541).filter Nat.Prime = p2Primes_x0.reverse.toFinset := by
      ext p; simp only [mem_filter, mem_Ico, List.mem_toFinset, List.mem_reverse, hp2_spec.2]
      exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨hp, h1, h2⟩, fun ⟨hp, h1, h2⟩ => ⟨⟨h1, h2⟩, hp⟩⟩
    rw [hset, finset_sum_toFinset _ (List.nodup_reverse.mpr hp2_spec.1)]
    have hrel_eq : ∀ p ∈ p2Primes_x0.reverse,
        Nat.primeCounting (1409286143 / p) = relFc 1230 0 ((1409286143 / p + 1) / 2) + 200 := by
      intro p hp
      have hp' := (hp2_spec.2 p).mp (List.mem_reverse.mp hp)
      have hlo : 1230 ≤ 1409286143 / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hhi : 1409286143 / p < 1230 ^ 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hpe := phi_easy (by norm_num : 2 ≤ 1230) hhi (by omega)
      rw [phi_eq_relFc (by norm_num), show (1230 - 1 : ℕ) = 1229 by rfl, pi_1229] at hpe
      omega
    have hmap : (p2Primes_x0.reverse.map (fun p => Nat.primeCounting (1409286143 / p))).sum =
        ((p2Primes_x0.reverse.map (fun p => (1409286143 / p + 1) / 2)).map (relFc 1230 0)).sum + 200 * p2Primes_x0.reverse.length := by
      rw [List.map_congr_left hrel_eq, list_sum_map_add]
    rw [hmap, List.length_reverse, sealedP2Len_x0.down, ← hw]
  have hm := lmo_master (x := 1409286143) (y := 1121) (K := 37541)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpred := sum_Ico_primeCounting_pred (y := 1121) (K := 37541) (by norm_num) piY_x0 hpiK
  have hcard := card_Ico_prime (y := 1121) (K := 37541) (by norm_num) piY_x0 hpiK
  rw [hord, hspec_split, hsmall, hmid, heasy, hpred, hpiK, hp2_sum, hcard] at hm
  generalize Nat.primeCounting 1409286143 = P at hm ⊢
  omega


/- #### LMO endpoint `xB`: Nat.primeCounting 1734493081 = 85785385 (y=1201, K=41648, Rsplit=211) -/

private noncomputable def oddPrimesY_xB : List ℕ :=
  [3,5,7,11,13] ++ primesE 64 15 15 128 7 ++ primesE 640 40 128 1202 10

private theorem oddPrimesY_xB_spec :
    oddPrimesY_xB.Pairwise (· < ·) ∧ ∀ p, p ∈ oddPrimesY_xB ↔ p.Prime ∧ 3 ≤ p ∧ p < 1202 := by
  unfold oddPrimesY_xB
  have h0_s := small_primes 15 [3,5,7,11,13] (by norm_num) (by decide) (by decide) (by decide)
  have h0_pw : [3,5,7,11,13].Pairwise (· < ·) := by decide
  have h1_s := primesE_spec (S := 64) (k := 15) (a := 15) (b := 128) (d := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1_pw := primesE_sorted (S := 64) (k := 15) (a := 15) (b := 128) (d := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2_s := primesE_spec (S := 640) (k := 40) (a := 128) (b := 1202) (d := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2_pw := primesE_sorted (S := 640) (k := 40) (a := 128) (b := 1202) (d := 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h01_s := range_append h0_s h1_s (by norm_num) (by norm_num)
  have h01_pw := pairwise_append_of_range h0_pw h1_pw h0_s.2 h1_s.2
  exact ⟨pairwise_append_of_range h01_pw h2_pw h01_s.2 h2_s.2, (range_append h01_s h2_s (by norm_num) (by norm_num)).2⟩

private noncomputable def plY_xB : List ℕ := 2 :: oddPrimesY_xB

private theorem plY_xB_spec : PrimeList 1201 plY_xB := by
  refine ⟨List.nodup_cons.mpr ⟨fun h => by have := (oddPrimesY_xB_spec.2 2).mp h; omega,
    oddPrimesY_xB_spec.1.imp (fun {a b} h => ne_of_lt h)⟩, fun p => ?_⟩
  simp only [plY_xB, List.mem_cons, oddPrimesY_xB_spec.2]
  constructor
  · rintro (rfl | ⟨hp, _, h2⟩); exact ⟨by norm_num, by omega⟩; exact ⟨hp, by omega⟩
  · rintro ⟨hp, hle⟩
    rcases (show p = 2 ∨ 3 ≤ p by have := hp.two_le; omega) with rfl | h3
    · exact Or.inl rfl
    · exact Or.inr ⟨hp, h3, by omega⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedOrd_xB :
    PLift ((((enumAcc 11 (posMask 1201 35 plY_xB) 0 []).map (fun n => 1734493081 / n)).sum = 4641086880) ∧
           (((enumAcc 11 (negMask 1201 35 plY_xB) 0 []).map (fun n => 1734493081 / n)).sum = 4646038228)) := ⟨by decide +kernel⟩

private noncomputable def leafF_xB (r : ℕ) (f : ℕ → ℕ) (R : ℕ) : ℤ :=
  (((enumAcc 11 (leafMask (posMask 1201 35 plY_xB) R r 1201) (1201 / r + 1) []).map (fun n => f (1734493081 / (n * r)))).sum : ℤ) -
  (((enumAcc 11 (leafMask (negMask 1201 35 plY_xB) R r 1201) (1201 / r + 1) []).map (fun n => f (1734493081 / (n * r)))).sum : ℤ)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedSmall_xB :
    PLift (leafF_xB 2 f2 (roughMask 1202 [2]) + leafF_xB 3 f3 (roughMask 1202 [2,3]) +
      leafF_xB 5 f5 (roughMask 1202 [2,3,5]) + leafF_xB 7 f7 (roughMask 1202 [2,3,5,7]) +
      leafF_xB 11 f11 (roughMask 1202 [2,3,5,7,11]) + leafF_xB 13 f13 (roughMask 1202 [2,3,5,7,11,13]) = -59189519) := ⟨by decide +kernel⟩

private noncomputable def midPrimes_xB : List ℕ :=
  oddPrimesY_xB.filter (fun p => Nat.ble 17 p && Nat.ble p 210)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
private noncomputable def sealedMid_xB :
    PLift (specMidLoop 1734493081 1201 (periodic 13 9) (posMask 1201 35 plY_xB) (negMask 1201 35 plY_xB)
      midPrimes_xB (roughMask 1202 [2,3,5,7,11,13]) (primePats 4096 [3,5,7,11,13]) 0 = some (-76166409)) := ⟨by decide +kernel⟩

private noncomputable def easyPrimes_xB : List ℕ :=
  oddPrimesY_xB.filter (fun p => Nat.ble 211 p)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedEasy_xB :
    PLift (specEasyLoop 1734493081 (periodic 13 9) (primePats 4096 primes200) easyPrimes_xB 46 0 = some (-7300343)) := ⟨by decide +kernel⟩

private noncomputable def p2Primes_xB : List ℕ := primesE 20834 212 1202 41648 15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedP2_xB :
    PLift (walk4k (periodic 13 9) (primePats 4096 primes1230) 190 0 0 0
      (p2Primes_xB.reverse.map (fun p => (1734493081 / p + 1) / 2)) = some 60557974) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
private noncomputable def sealedP2Len_xB : PLift (p2Primes_xB.length = 4160) := ⟨by decide +kernel⟩

private theorem piY_xB : Nat.primeCounting 1201 = 197 := by
  have hlen : oddPrimesY_xB.length = 196 := by decide +kernel
  have h := primeCounting_of_oddList (by norm_num : 2 < 1202)
    (oddPrimesY_xB_spec.1.imp (fun {a b} h => ne_of_lt h)) oddPrimesY_xB_spec.2
  rw [show (1202 - 1 : ℕ) = 1201 by rfl] at h; omega

private theorem pi_xB : Nat.primeCounting 1734493081 = 85785385 := by
  have hhs : ∀ m, m * m < 1201 + 1 → m < 35 + 2 := fun m hm => by nlinarith
  have hord : Ord 1202 1201 1734493081 = -4951348 := by
    rw [ord_eq plY_xB_spec hhs (by norm_num : 1201 + 1 ≤ 2 ^ 11),
      list_sum_natCast, list_sum_natCast, sealedOrd_xB.down.1, sealedOrd_xB.down.2]
    norm_num
  have hspec_split : Spec 1202 1201 1734493081 =
      (Inner 2 1202 1201 1734493081 + Inner 3 1202 1201 1734493081 + Inner 5 1202 1201 1734493081 +
       Inner 7 1202 1201 1734493081 + Inner 11 1202 1201 1734493081 + Inner 13 1202 1201 1734493081) +
      (∑ r ∈ (Ico 17 211).filter Nat.Prime, Inner r 1202 1201 1734493081) +
      (∑ r ∈ (Icc 211 1201).filter Nat.Prime, Inner r 1202 1201 1734493081) := by
    unfold Spec
    have h1 : (range 1202).filter Nat.Prime =
        ({2, 3, 5, 7, 11, 13} : Finset ℕ) ∪ (Ico 17 211).filter Nat.Prime ∪ (Icc 211 1201).filter Nat.Prime := by
      ext p; simp only [mem_filter, mem_range, mem_union, mem_insert, mem_singleton, mem_Ico, mem_Icc]
      constructor
      · rintro ⟨hlt, hp⟩
        by_cases h17 : p < 17
        · left; left
          have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
            have := hp.two_le
            interval_cases p <;> first | omega | (exfalso; norm_num at hp)
          tauto
        · by_cases hrs : p < 211
          · left; right; exact ⟨⟨by omega, hrs⟩, hp⟩
          · right; exact ⟨⟨by omega, by omega⟩, hp⟩
      · rintro ((h | ⟨⟨_, _⟩, hp⟩) | ⟨⟨_, _⟩, hp⟩)
        · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by norm_num⟩
        · exact ⟨by omega, hp⟩
        · exact ⟨by omega, hp⟩
    rw [h1, sum_union, sum_union]
    · repeat rw [sum_insert (by decide)]
      rw [sum_singleton]; ring
    · rw [disjoint_left]; intro p hp1 hp2
      simp only [mem_insert, mem_singleton, mem_filter, mem_Ico] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · rw [disjoint_left]; intro p hp1 hp2
      simp only [mem_union, mem_insert, mem_singleton, mem_filter, mem_Ico, mem_Icc] at hp1 hp2
      rcases hp1 with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨⟨_, _⟩, _⟩ <;> omega
  have hsmall :
      Inner 2 1202 1201 1734493081 + Inner 3 1202 1201 1734493081 + Inner 5 1202 1201 1734493081 +
      Inner 7 1202 1201 1734493081 + Inner 11 1202 1201 1734493081 + Inner 13 1202 1201 1734493081 = -59189519 := by
    have e2 := inner_eq_exact (x := 1734493081) (r := 2) (d := 11) plY_xB_spec hhs (by norm_num) (by norm_num)
      (roughMask_small 1201 [2] 2 (small_prime_list [2] 2 (by decide) (by decide)))
      (fun n => f2 (1734493081 / (n * 2))) (fun n _ _ => ok2 _)
    have e3 := inner_eq_exact (x := 1734493081) (r := 3) (d := 11) plY_xB_spec hhs (by norm_num) (by norm_num)
      (roughMask_small 1201 [2,3] 3 (small_prime_list [2,3] 3 (by decide) (by decide)))
      (fun n => f3 (1734493081 / (n * 3))) (fun n _ _ => ok3 _)
    have e5 := inner_eq_exact (x := 1734493081) (r := 5) (d := 11) plY_xB_spec hhs (by norm_num) (by norm_num)
      (roughMask_small 1201 [2,3,5] 5 (small_prime_list [2,3,5] 5 (by decide) (by decide)))
      (fun n => f5 (1734493081 / (n * 5))) (fun n _ _ => ok5 _)
    have e7 := inner_eq_exact (x := 1734493081) (r := 7) (d := 11) plY_xB_spec hhs (by norm_num) (by norm_num)
      (roughMask_small 1201 [2,3,5,7] 7 (small_prime_list [2,3,5,7] 7 (by decide) (by decide)))
      (fun n => f7 (1734493081 / (n * 7))) (fun n _ _ => ok7 _)
    have e11 := inner_eq_exact (x := 1734493081) (r := 11) (d := 11) plY_xB_spec hhs (by norm_num) (by norm_num)
      (roughMask_small 1201 [2,3,5,7,11] 11 (small_prime_list [2,3,5,7,11] 11 (by decide) (by decide)))
      (fun n => f11 (1734493081 / (n * 11))) (fun n _ _ => ok11 _)
    have e13 := inner_eq_exact (x := 1734493081) (r := 13) (d := 11) plY_xB_spec hhs (by norm_num) (by norm_num)
      (roughMask_small 1201 [2,3,5,7,11,13] 13 (small_prime_list [2,3,5,7,11,13] 13 (by decide) (by decide)))
      (fun n => f13 (1734493081 / (n * 13))) (fun n _ _ => ok13 _)
    rw [e2, e3, e5, e7, e11, e13]
    repeat rw [list_sum_natCast]
    exact sealedSmall_xB.down
  have hmid : ∑ r ∈ (Ico 17 211).filter Nat.Prime, Inner r 1202 1201 1734493081 = -76166409 := by
    have hcomp17 : Complete 17 (primePats 4096 [3,5,7,11,13]) :=
      primePats_complete (fun p => by
        have h1 := small_prime_list [2,3,5,7,11,13] 16 (by decide) (by decide) p
        constructor
        · intro hp
          have hmem : p ∈ [2,3,5,7,11,13] := List.mem_cons_of_mem 2 hp
          have hge : 3 ≤ p := by rcases List.mem_cons.mp hp with rfl | hp; omega; rcases List.mem_cons.mp hp with rfl | hp; omega; rcases List.mem_cons.mp hp with rfl | hp; omega; rcases List.mem_cons.mp hp with rfl | hp; omega; rcases List.mem_cons.mp hp with rfl | hp; omega; simp at hp
          exact ⟨(h1.mp hmem).1, hge, by have := (h1.mp hmem).2; omega⟩
        · rintro ⟨hp, h3, h17⟩
          have hmem := h1.mpr ⟨hp, by omega⟩
          rcases List.mem_cons.mp hmem with rfl | hrest
          · omega
          · exact hrest)
    have hval17 : ∀ e ∈ primePats 4096 [3,5,7,11,13], ValidPat 4096 e :=
      primePats_valid (by decide)
    have hrough17 : ∀ n, 1 ≤ n → n ≤ 1201 → ((roughMask 1202 [2,3,5,7,11,13]).testBit n = true ↔ ∀ q ∈ n.primeFactors, 17 ≤ q) := by
      intro n h1 hny
      rw [roughMask_small 1201 [2,3,5,7,11,13] 16 (small_prime_list [2,3,5,7,11,13] 16 (by decide) (by decide)) n h1 hny]
      constructor <;> (intro h q hq; have := h q hq; omega)
    have hmpw : midPrimes_xB.Pairwise (· < ·) := oddPrimesY_xB_spec.1.filter _
    have hmmem : ∀ p, p ∈ midPrimes_xB ↔ p.Prime ∧ 17 ≤ p ∧ p < 211 := by
      intro p; unfold midPrimes_xB; rw [List.mem_filter, Bool.and_eq_true, oddPrimesY_xB_spec.2]
      simp only [Nat.ble_eq]
      exact ⟨fun ⟨⟨hp, _, _⟩, h1, h2⟩ => ⟨hp, by omega, by omega⟩, fun ⟨hp, h1, h2⟩ => ⟨⟨hp, by omega, by omega⟩, by omega, by omega⟩⟩
    have h := specMidLoop_spec plY_xB_spec hhs (by norm_num)
      midPrimes_xB 17 (roughMask 1202 [2,3,5,7,11,13]) (primePats 4096 [3,5,7,11,13]) 0 (-76166409)
      (by norm_num) hval17 hcomp17 hrough17 hmpw hmmem sealedMid_xB.down
    linarith
  have heasy : ∑ r ∈ (Icc 211 1201).filter Nat.Prime, Inner r 1202 1201 1734493081 = -7300343 := by
    have hepw : easyPrimes_xB.Pairwise (· < ·) := oddPrimesY_xB_spec.1.filter _
    have hemem : ∀ p, p ∈ easyPrimes_xB ↔ p.Prime ∧ 211 ≤ p ∧ p ≤ 1201 := by
      intro p; unfold easyPrimes_xB; rw [List.mem_filter, oddPrimesY_xB_spec.2]
      simp only [Nat.ble_eq]
      exact ⟨fun ⟨⟨hp, _, _⟩, h1⟩ => ⟨hp, by omega, by omega⟩, fun ⟨hp, h1, h2⟩ => ⟨⟨hp, by omega, by omega⟩, by omega⟩⟩
    have h := specEasyLoop_spec (x := 1734493081) (y := 1201)
      (primePats_valid primes200_odd) (primePats_complete primes200_spec.2) (by norm_num) (by norm_num)
      easyPrimes_xB 211 46 0 (-7300343) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      pi_210.symm hepw hemem sealedEasy_xB.down
    linarith
  have hp2_spec : p2Primes_xB.Nodup ∧ ∀ p, p ∈ p2Primes_xB ↔ p.Prime ∧ 1202 ≤ p ∧ p < 41648 :=
    primesE_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpiK : Nat.primeCounting 41647 = 4357 := by
    have hset : (Ico 1202 41648).filter Nat.Prime = p2Primes_xB.toFinset := by
      ext p; simp only [mem_filter, mem_Ico, List.mem_toFinset, hp2_spec.2]
      exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨hp, h1, h2⟩, fun ⟨hp, h1, h2⟩ => ⟨⟨h1, h2⟩, hp⟩⟩
    have hc : ((Ico 1202 41648).filter Nat.Prime).card = 4160 := by
      rw [hset, List.toFinset_card_of_nodup hp2_spec.1, sealedP2Len_xB.down]
    have hc2 := card_Ico_prime (y := 1201) (K := 41648) (cy := 197) (cK := Nat.primeCounting 41647)
      (by norm_num) piY_xB rfl
    rw [show (1201 + 1 : ℕ) = 1202 by rfl] at hc2
    have hmono : 197 ≤ Nat.primeCounting 41647 := by rw [← piY_xB]; exact Nat.monotone_primeCounting (by norm_num)
    omega
  have hp2_sum : ∑ p ∈ (Ico 1202 41648).filter Nat.Prime, Nat.primeCounting (1734493081 / p) = 61389974 := by
    have hw := walk4k_spec (by norm_num : 3 ≤ 1230) (primePats_valid primes1230_odd) (primePats_complete primes1230_spec.2)
      190 0 0 0 (p2Primes_xB.reverse.map (fun p => (1734493081 / p + 1) / 2)) 60557974 (by simp [relFc]) sealedP2_xB.down
    rw [Nat.zero_add] at hw
    have hset : (Ico 1202 41648).filter Nat.Prime = p2Primes_xB.reverse.toFinset := by
      ext p; simp only [mem_filter, mem_Ico, List.mem_toFinset, List.mem_reverse, hp2_spec.2]
      exact ⟨fun ⟨⟨h1, h2⟩, hp⟩ => ⟨hp, h1, h2⟩, fun ⟨hp, h1, h2⟩ => ⟨⟨h1, h2⟩, hp⟩⟩
    rw [hset, finset_sum_toFinset _ (List.nodup_reverse.mpr hp2_spec.1)]
    have hrel_eq : ∀ p ∈ p2Primes_xB.reverse,
        Nat.primeCounting (1734493081 / p) = relFc 1230 0 ((1734493081 / p + 1) / 2) + 200 := by
      intro p hp
      have hp' := (hp2_spec.2 p).mp (List.mem_reverse.mp hp)
      have hlo : 1230 ≤ 1734493081 / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hhi : 1734493081 / p < 1230 ^ 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hpe := phi_easy (by norm_num : 2 ≤ 1230) hhi (by omega)
      rw [phi_eq_relFc (by norm_num), show (1230 - 1 : ℕ) = 1229 by rfl, pi_1229] at hpe
      omega
    have hmap : (p2Primes_xB.reverse.map (fun p => Nat.primeCounting (1734493081 / p))).sum =
        ((p2Primes_xB.reverse.map (fun p => (1734493081 / p + 1) / 2)).map (relFc 1230 0)).sum + 200 * p2Primes_xB.reverse.length := by
      rw [List.map_congr_left hrel_eq, list_sum_map_add]
    rw [hmap, List.length_reverse, sealedP2Len_xB.down, ← hw]
  have hm := lmo_master (x := 1734493081) (y := 1201) (K := 41648)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpred := sum_Ico_primeCounting_pred (y := 1201) (K := 41648) (by norm_num) piY_xB hpiK
  have hcard := card_Ico_prime (y := 1201) (K := 41648) (by norm_num) piY_xB hpiK
  rw [hord, hspec_split, hsmall, hmid, heasy, hpred, hpiK, hp2_sum, hcard] at hm
  generalize Nat.primeCounting 1734493081 = P at hm ⊢
  omega


/- ### G. Chunked low-RSS band sieve for H1 -/

private noncomputable def sievePrimes : List ℕ :=
  [3,5,7,11,13] ++ primesE 128 15 15 212 7 ++ primesE 32768 212 212 43399 15

private theorem sievePrimes_spec :
    sievePrimes.Nodup ∧ ∀ p, p ∈ sievePrimes ↔ p.Prime ∧ 3 ≤ p ∧ p < 43399 := by
  unfold sievePrimes
  have h0 : [3,5,7,11,13].Nodup ∧ ∀ p, p ∈ [3,5,7,11,13] ↔ p.Prime ∧ 3 ≤ p ∧ p < 15 :=
    small_primes 15 [3,5,7,11,13] (by norm_num) (by decide) (by decide) (by decide)
  have h1 := primesE_spec (S := 128) (k := 15) (a := 15) (b := 212) (d := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := primesE_spec (S := 32768) (k := 212) (a := 212) (b := 43399) (d := 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact range_append (range_append h0 h1 (by norm_num) (by norm_num)) h2 (by norm_num) (by norm_num)

private theorem sievePrimes_odd : ∀ p ∈ sievePrimes, p % 2 = 1 := by
  intro p hp
  have ⟨hpr, h3, _⟩ := (sievePrimes_spec.2 p).mp hp
  rcases hpr.eq_two_or_odd with rfl | h
  · omega
  · exact h

private noncomputable def bandPrimes : List ℕ :=
  primesE 32768 242 43400 47130 12

private theorem bandPrimes_spec :
    bandPrimes.Nodup ∧ ∀ p, p ∈ bandPrimes ↔ p.Prime ∧ 43400 ≤ p ∧ p < 47130 :=
  primesE_spec (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private noncomputable def bandQueries : List ℕ :=
  bandPrimes.reverse.map (fun p => (81744924555066 / p + 1) / 2 - 867246541)

private theorem band_chunk_step {fuel off0 base0 off1 base1 acc : ℕ} {qs : List ℕ}
    (hbase : base0 = relFc 43399 867246541 off0)
    (hchk : walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 fuel off0 base0 0 qs =
      (off1, base1, acc, [])) :
    base1 = relFc 43399 867246541 off1 ∧ (qs.map (relFc 43399 867246541)).sum = acc := by
  have ⟨hb, ha⟩ := walkChunk_spec (k := 43399) (A0 := 867246541) (S := 262144)
    (pats := primePats 262144 sievePrimes)
    (by norm_num) le_rfl (primePats_valid sievePrimes_odd)
    (primePats_complete sievePrimes_spec.2) fuel off0 base0 0 qs off1 base1 acc hbase hchk
  exact ⟨hb, by omega⟩

private def q0 : List ℕ := [1, 110424, 184056, 331355, 662963, 773555, 1290025, 1326940, 1437701, 1622366, 2065884]
private def q1 : List ℕ := [2435828, 2509854, 3176661, 3621767, 3881622]
private def q2 : List ℕ := [4215950, 4438978, 4662119, 4848158, 4959820, 5108746, 5518556, 5555831, 5742252, 5779545, 5891445, 5966061]
private def q3 : List ℕ := [6638180, 6675550, 6899839, 7012026, 7086834, 7461064, 7535949, 7910564, 8135487, 8210487, 8323011, 8360526]
private def q4 : List ℕ := [8660758, 8923629, 9036337, 9111491, 9224247, 9487458, 9826103, 10014352, 10052012, 10353405, 10466481]
private def q5 : List ℕ := [10617294, 10805883, 11296594, 11523261, 11598843, 11750046, 11939122, 12166121, 12279664, 12544713]
private def q6 : List ℕ := [12658354, 12734131, 12847821, 12885724, 13416713, 13644476, 13986341, 14556705, 14594756]
private def q7 : List ℕ := [14823129, 15013529, 15356458, 15394578, 15508956, 15928598, 16043116, 16081295, 16272239, 16730842]
private def q8 : List ℕ := [16883816, 17075108, 17457939, 17687797, 17764443, 17802771, 17994460, 18339711, 18454854, 18570027, 18723638]
private def q9 : List ℕ := [19300154, 19377079, 19492493, 19530970, 19877420, 20108538, 20301227, 20339775, 20764024, 20879799]
private def q10 : List ℕ := [21497773, 21691067, 21845762, 22077906, 22194024, 22271452, 22387620]
private def q11 : List ℕ := [23356869, 23473320, 23822858, 23939432, 24133789, 24367130, 24522758, 24639515, 24717370, 24756302, 24834177]
private def q12 : List ℕ := [25574671, 25808767, 25886826, 26003940, 26121085, 26394543, 26981089, 27176775]
private def q13 : List ℕ := [27294228, 27568405, 27646772, 27764348, 27921165, 28274203, 28470456, 28823927, 29099043, 29295657, 29334991]
private def q14 : List ℕ := [29689145, 29925404, 30004184, 30240609, 30398294, 30595479, 30990109, 31108565, 31227053, 31424603]
private def q15 : List ℕ := [32255259, 32374049, 32492871, 32770244, 32968473, 33246140, 33484276]
private def q16 : List ℕ := [33801987, 34159680, 34199441, 34278974, 34438082, 34637046, 34676849, 34875919, 35154763, 35234465, 35393910]
private def q17 : List ℕ := [35752869, 35832676, 36072182, 36351767, 37071495, 37191561, 37391742, 37431789]
private def q18 : List ℕ := [37792370, 38233471, 38273593, 38393978, 38474253, 38594692, 38634846, 39358216, 39478891, 39800845]
private def q19 : List ℕ := [39961909, 40768083, 40889133, 41292865, 41373655, 41616110, 41777819, 41858694]
private def q20 : List ℕ := [41980035, 42263290, 42506220, 42708761, 42870858, 43195227, 43316925, 43479239, 43722819]
private def q21 : List ℕ := [44047795, 44210370, 44291680, 44698444, 44901962, 45146304, 45309271, 45553831, 45635381, 45676161, 46043345]
private def q22 : List ℕ := [46288299, 46533384, 46901259, 47105762, 47146673, 47392219, 47474097, 48006662, 48129649, 48211659]
private def q23 : List ℕ := [48334702, 48498811, 48704029, 48745084, 48827204, 49443577, 49608083, 49937272, 50225507]
private def q24 : List ℕ := [50349092, 50472710, 50555140, 50596361, 50843764, 51091300, 51215118, 51297682, 51421555, 51586772, 52206865, 52289608]
private def q25 : List ℕ := [52952083, 53532532, 53657009, 53698509, 53906065, 54196800, 54321457]
private def q26 : List ℕ := [55528215, 55778284, 55819975, 55945072, 56028488, 56070202, 56153641, 56278828, 56445797]
private def q27 : List ℕ := [57030664, 57323375, 57407041, 57448879, 57699990, 57909354, 58076913, 58328365]
private def q28 : List ℕ := [58915619, 58957594, 59083543, 59167527, 59335542, 59545647, 59797898, 59839953, 60176533, 60429127, 60555477, 60808278]
private def q29 : List ℕ := [61061217, 61103387, 61229920, 61314294, 61736396, 61863101, 61947591, 62243425, 62327984, 62454851, 62497147, 62708688, 62877990]
private def q30 : List ℕ := [63089705, 63513423, 63979958, 64022394, 64489440, 64786895]
private def q31 : List ℕ := [65893394, 66063857, 66149113, 66191746, 66277025, 66319670, 66404972, 66789024, 66917111]
private def q32 : List ℕ := [67600838, 67686375, 67814709, 68242742, 68714032, 68885528, 69099987, 69142890]
private def q33 : List ℕ := [69486259, 69615088, 69915825, 70001786, 70044772, 70259762, 70388803, 70646992, 70690037, 70776140]
private def q34 : List ℕ := [71422413, 71465530, 71983238, 72371893, 72631176, 72760871, 73280009]
private def q35 : List ℕ := [73409883, 73626420, 73929738, 74276628, 74450168]

private def allChunks : List (List ℕ) :=
  [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35]

set_option maxRecDepth 65536 in
private noncomputable def sealedBandLen : PLift (bandPrimes.length = 337) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
private noncomputable def sealedQ : PLift (bandQueries = allChunks.flatten) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC0 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 0 0 0 q0 =
      (2097152, 196986, 919748, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC1 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 2097152 196986 0 q1 =
      (4194304, 394146, 1468009, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC2 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 4194304 394146 0 q2 =
      (6291456, 591358, 5891706, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC3 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 6291456 591358 0 q3 =
      (8388608, 788379, 8480541, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC4 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 8388608 788379 0 q4 =
      (10485760, 985616, 9882566, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC5 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 10485760 985616 0 q5 =
      (12582912, 1182597, 10950188, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC6 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 12582912 1182597 0 q6 =
      (14680064, 1379462, 11401692, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC7 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 14680064 1379462 0 q7 =
      (16777216, 1576500, 14767707, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC8 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 16777216 1576500 0 q8 =
      (18874368, 1773483, 18487512, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC9 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 18874368 1773483 0 q9 =
      (20971520, 1970270, 18787372, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC10 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 20971520 1970270 0 q10 =
      (23068672, 2167403, 14464763, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC11 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 23068672 2167403 0 q11 =
      (25165824, 2364276, 25043099, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC12 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 25165824 2364276 0 q12 =
      (27262976, 2560945, 19723181, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC13 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 27262976 2560945 0 q13 =
      (29360128, 2758065, 29261250, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC14 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 29360128 2758065 0 q14 =
      (31457280, 2955326, 28709052, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC15 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 31457280 2955326 0 q15 =
      (33554432, 3152213, 21569165, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC16 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 33554432 3152213 0 q16 =
      (35651584, 3348804, 35776115, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC17 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 35651584 3348804 0 q17 =
      (37748736, 3545672, 27530703, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC18 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 37748736 3545672 0 q18 =
      (39845888, 3742243, 36351804, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC19 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 39845888 3742243 0 q19 =
      (41943040, 3938875, 30948445, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC20 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 41943040 3938875 0 q20 =
      (44040192, 4135416, 36251567, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC21 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 44040192 4135416 0 q21 =
      (46137344, 4332036, 46527927, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC22 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 46137344 4332036 0 q22 =
      (48234496, 4528731, 44429462, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC23 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 48234496 4528731 0 q23 =
      (50331648, 4725565, 41529209, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC24 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 50331648 4725565 0 q24 =
      (52428800, 4922042, 57639085, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC25 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 52428800 4922042 0 q25 =
      (54525952, 5118741, 35322754, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC26 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 54525952 5118741 0 q26 =
      (56623104, 5315195, 47316569, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC27 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 56623104 5315195 0 q27 =
      (58720256, 5511611, 43292730, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC28 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 58720256 5511611 0 q28 =
      (60817408, 5708203, 67260348, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC29 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 60817408 5708203 0 q29 =
      (62914560, 5904609, 75588275, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC30 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 62914560 5904609 0 q30 =
      (65011712, 6101190, 36026965, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC31 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 65011712 6101190 0 q31 =
      (67108864, 6297363, 56023588, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC32 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 67108864 6297363 0 q32 =
      (69206016, 6493734, 51344857, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC33 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 69206016 6493734 0 q33 =
      (71303168, 6690225, 65852511, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC34 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 8 71303168 6690225 0 q34 =
      (73400320, 6886682, 47468365, [])) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC35 :
    PLift (walkChunk (periodic 19 15) (primePats 262144 sievePrimes) 262144 867246541 5 73400320 6886682 0 q35 =
      (74711040, 7009220, 34684779, [])) := ⟨by decide +kernel⟩

private theorem base_diff :
    Nat.primeCounting' 1734493082 - Nat.primeCounting' 1409286144 = 15359348 := by
  have h0 : Nat.primeCounting' 1409286144 = 70426037 := pi_x0
  have hB : Nat.primeCounting' 1734493082 = 85785385 := pi_xB
  omega

private theorem band_term_eq (p : ℕ) (hp : p.Prime ∧ 43400 ≤ p ∧ p < 47130) :
    Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' 1409286144 =
      relFc 43399 867246541 ((81744924555066 / p + 1) / 2 - 867246541) + 15359348 := by
  have hge_first : 43403 ≤ p := by
    have hne_43400 : p ≠ 43400 := by rintro rfl; exact Nat.not_prime_mul (a := 2) (b := 21700) (by omega) (by omega) hp.1
    have hne_43401 : p ≠ 43401 := by rintro rfl; exact Nat.not_prime_mul (a := 3) (b := 14467) (by omega) (by omega) hp.1
    have hne_43402 : p ≠ 43402 := by rintro rfl; exact Nat.not_prime_mul (a := 2) (b := 21701) (by omega) (by omega) hp.1
    omega
  have hlo : 2 * 867246541 ≤ 81744924555066 / p :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hhi : 81744924555066 / p < 43399 ^ 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hrel := primeCounting_sub_eq_relFc (k := 43399) (A0 := 867246541)
    (z := 81744924555066 / p) (by omega) (by omega) hlo hhi
  have hle1 : Nat.primeCounting' 1409286144 ≤ Nat.primeCounting' 1734493082 :=
    Nat.monotone_primeCounting' (by omega)
  have hle2 : Nat.primeCounting' 1734493082 ≤ Nat.primeCounting (81744924555066 / p) := by
    rw [Nat.primeCounting]; exact Nat.monotone_primeCounting' (by omega)
  have hbase_eq : 2 * 867246541 = 1734493082 := by omega
  rw [hbase_eq] at hrel
  have hd := base_diff
  omega

private theorem map_band_sum (L : List ℕ)
    (hL : ∀ p ∈ L, p.Prime ∧ 43400 ≤ p ∧ p < 47130) :
    (L.map (fun p => Nat.primeCounting (81744924555066 / p) - Nat.primeCounting' 1409286144)).sum =
    ((L.map (fun p => (81744924555066 / p + 1) / 2 - 867246541)).map (relFc 43399 867246541)).sum + 15359348 * L.length := by
  rw [List.map_congr_left (fun p hp => band_term_eq p (hL p hp)), list_sum_map_add]

private theorem band_chunks_sum :
    (allChunks.flatten.map (relFc 43399 867246541)).sum = 1156973609 := by
  have hb0 : (0 : ℕ) = relFc 43399 867246541 0 := by simp [relFc]
  obtain ⟨hb1, hs0⟩ := band_chunk_step hb0 sealedC0.down
  obtain ⟨hb2, hs1⟩ := band_chunk_step hb1 sealedC1.down
  obtain ⟨hb3, hs2⟩ := band_chunk_step hb2 sealedC2.down
  obtain ⟨hb4, hs3⟩ := band_chunk_step hb3 sealedC3.down
  obtain ⟨hb5, hs4⟩ := band_chunk_step hb4 sealedC4.down
  obtain ⟨hb6, hs5⟩ := band_chunk_step hb5 sealedC5.down
  obtain ⟨hb7, hs6⟩ := band_chunk_step hb6 sealedC6.down
  obtain ⟨hb8, hs7⟩ := band_chunk_step hb7 sealedC7.down
  obtain ⟨hb9, hs8⟩ := band_chunk_step hb8 sealedC8.down
  obtain ⟨hb10, hs9⟩ := band_chunk_step hb9 sealedC9.down
  obtain ⟨hb11, hs10⟩ := band_chunk_step hb10 sealedC10.down
  obtain ⟨hb12, hs11⟩ := band_chunk_step hb11 sealedC11.down
  obtain ⟨hb13, hs12⟩ := band_chunk_step hb12 sealedC12.down
  obtain ⟨hb14, hs13⟩ := band_chunk_step hb13 sealedC13.down
  obtain ⟨hb15, hs14⟩ := band_chunk_step hb14 sealedC14.down
  obtain ⟨hb16, hs15⟩ := band_chunk_step hb15 sealedC15.down
  obtain ⟨hb17, hs16⟩ := band_chunk_step hb16 sealedC16.down
  obtain ⟨hb18, hs17⟩ := band_chunk_step hb17 sealedC17.down
  obtain ⟨hb19, hs18⟩ := band_chunk_step hb18 sealedC18.down
  obtain ⟨hb20, hs19⟩ := band_chunk_step hb19 sealedC19.down
  obtain ⟨hb21, hs20⟩ := band_chunk_step hb20 sealedC20.down
  obtain ⟨hb22, hs21⟩ := band_chunk_step hb21 sealedC21.down
  obtain ⟨hb23, hs22⟩ := band_chunk_step hb22 sealedC22.down
  obtain ⟨hb24, hs23⟩ := band_chunk_step hb23 sealedC23.down
  obtain ⟨hb25, hs24⟩ := band_chunk_step hb24 sealedC24.down
  obtain ⟨hb26, hs25⟩ := band_chunk_step hb25 sealedC25.down
  obtain ⟨hb27, hs26⟩ := band_chunk_step hb26 sealedC26.down
  obtain ⟨hb28, hs27⟩ := band_chunk_step hb27 sealedC27.down
  obtain ⟨hb29, hs28⟩ := band_chunk_step hb28 sealedC28.down
  obtain ⟨hb30, hs29⟩ := band_chunk_step hb29 sealedC29.down
  obtain ⟨hb31, hs30⟩ := band_chunk_step hb30 sealedC30.down
  obtain ⟨hb32, hs31⟩ := band_chunk_step hb31 sealedC31.down
  obtain ⟨hb33, hs32⟩ := band_chunk_step hb32 sealedC32.down
  obtain ⟨hb34, hs33⟩ := band_chunk_step hb33 sealedC33.down
  obtain ⟨hb35, hs34⟩ := band_chunk_step hb34 sealedC34.down
  obtain ⟨_, hs35⟩ := band_chunk_step hb35 sealedC35.down
  simp only [allChunks, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append, List.sum_append,
    hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16, hs17, hs18, hs19, hs20, hs21, hs22, hs23, hs24, hs25, hs26, hs27, hs28, hs29, hs30, hs31, hs32, hs33, hs34, hs35]

theorem band_proved : OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1_H4_R1.H1 := by
  unfold OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1_H4_R1.H1
  have hset : (Nat.primesLE 47129).filter (43399 < ·) = bandPrimes.reverse.toFinset := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, List.mem_toFinset, List.mem_reverse,
      bandPrimes_spec.2]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, by omega, by omega⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨by omega, h1⟩, by omega⟩⟩
  rw [hset, finset_sum_toFinset _ (List.nodup_reverse.mpr bandPrimes_spec.1)]
  have hmap := map_band_sum bandPrimes.reverse (fun p hp => (bandPrimes_spec.2 p).mp (List.mem_reverse.mp hp))
  rw [hmap, List.length_reverse, sealedBandLen.down]
  have hq : bandPrimes.reverse.map (fun p => (81744924555066 / p + 1) / 2 - 867246541) = allChunks.flatten :=
    sealedQ.down
  rw [hq, band_chunks_sum]

end A247824H1Band

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R1_H1_R1_H3_R1_H4_R1.H1 :=
  A247824H1Band.band_proved
