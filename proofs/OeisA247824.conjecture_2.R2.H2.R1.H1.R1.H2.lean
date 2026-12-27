import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.PrimeCounting

-- Step OeisA247824.conjecture_2.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction OeisA247824.conjecture_2.R2.H2.R1.H1.R1
-- Credit: @waleed2247
-- Segmented bitwise sieve, popcount, and Legendre identity adapted from @tushargupta-hy and @tharunekam.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA247824.conjecture_2.R1.H1.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.H2.lean

namespace A247824R2H2H2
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

/- ### 7. Concrete sieve primes and chunked checks for H2 -/

private noncomputable def sievePrimes : List ℕ :=
  [3,5,7,11,13] ++ primesE 128 15 15 140 7 ++ primesE 16384 140 140 18860 14

private theorem sievePrimes_spec :
    sievePrimes.Nodup ∧ ∀ p, p ∈ sievePrimes ↔ p.Prime ∧ 3 ≤ p ∧ p < 18860 := by
  unfold sievePrimes
  have h0 : [3,5,7,11,13].Nodup ∧ ∀ p, p ∈ [3,5,7,11,13] ↔ p.Prime ∧ 3 ≤ p ∧ p < 15 :=
    small_primes 15 [3,5,7,11,13] (by norm_num) (by decide) (by decide) (by decide)
  have h1 := primesE_spec (S := 128) (k := 15) (a := 15) (b := 140) (d := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := primesE_spec (S := 16384) (k := 140) (a := 140) (b := 18860) (d := 14)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact range_append (range_append h0 h1 (by norm_num) (by norm_num)) h2 (by norm_num) (by norm_num)

private theorem sievePrimes_odd : ∀ p ∈ sievePrimes, p % 2 = 1 := by
  intro p hp
  have ⟨hpr, h3, _⟩ := (sievePrimes_spec.2 p).mp hp
  rcases hpr.eq_two_or_odd with rfl | h
  · omega
  · exact h

private theorem chunk_step {fuel off0 base0 off1 base1 : ℕ} {qs : List (ℕ × ℕ)}
    (hbase : base0 = relFc 18860 106954344 off0)
    (hchk : walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 fuel off0 base0 qs =
      some (off1, base1)) :
    base1 = relFc 18860 106954344 off1 ∧ ∀ p ∈ qs, relFc 18860 106954344 p.1 = p.2 :=
  walkCheck_spec (k := 18860) (A0 := 106954344) (S := 262144)
    (pats := primePats 262144 sievePrimes)
    (by norm_num) le_rfl (primePats_valid sievePrimes_odd)
    (primePats_complete sievePrimes_spec.2) fuel off0 base0 qs off1 base1 hbase hchk

private def q0 : List (ℕ × ℕ) := [(145452, 15196), (894675, 93452), (1598979, 166705), (2258256, 235388)]
private def q1 : List (ℕ × ℕ) := [(2876403, 299716), (3455355, 359817), (3553364, 370104), (3996264, 416189), (4503612, 469053), (4979388, 518727)]
private def q2 : List (ℕ × ℕ) := [(5426454, 565229), (5844972, 608636), (6235635, 649291), (6601530, 687378), (6944313, 722870), (7263741, 756052), (7562379, 787188), (7842603, 816183)]
private def q3 : List (ℕ × ℕ) := [(8103558, 843392), (8348439, 868822), (8577309, 892649), (8791752, 915004), (8992947, 935848), (9180543, 955294), (9355557, 973384), (9518367, 990376), (9671295, 1006128), (9813063, 1020764), (9944787, 1034426), (10067745, 1047070), (10181541, 1058917), (10288164, 1069935), (10387326, 1080224), (10479927, 1090007)]
private def q4 : List (ℕ × ℕ) := [(10567974, 1099123), (10650018, 1107620), (10726491, 1115647), (10798734, 1123105), (10837593, 1127188), (10865856, 1130116), (10928955, 1136581), (10987140, 1142603), (11041338, 1148219), (11091882, 1153493), (11139348, 1158473), (11184168, 1163116), (11225955, 1167462), (11265069, 1171481), (11301240, 1175188), (11334603, 1178709), (11366292, 1182001), (11395920, 1185037), (11423244, 1187861), (11448660, 1190521), (11472600, 1193040), (11495271, 1195386), (11516385, 1197590), (11536221, 1199704), (11555247, 1201663), (11572878, 1203514), (11589537, 1205219), (11604882, 1206800), (11619111, 1208302), (11632629, 1209705), (11645256, 1211026), (11657145, 1212270), (11668341, 1213449), (11678952, 1214528), (11688663, 1215531), (11697690, 1216462), (11706069, 1217328), (11713863, 1218136), (11721135, 1218902), (11728029, 1219633), (11734608, 1220274), (11740377, 1220881), (11745840, 1221457), (11751024, 1222016), (11756055, 1222530), (11760681, 1223006), (11764965, 1223459), (11769042, 1223863), (11772678, 1224231), (11775990, 1224578), (11779113, 1224894), (11781957, 1225193), (11784648, 1225472), (11787159, 1225715), (11789346, 1225951), (11791470, 1226187), (11793594, 1226404), (11795547, 1226596), (11797275, 1226777), (11798904, 1226946), (11800425, 1227111), (11801910, 1227261), (11803260, 1227412), (11804619, 1227559), (11805942, 1227703), (11807238, 1227837), (11808444, 1227956), (11809515, 1228066), (11810505, 1228170), (11811441, 1228275), (11812386, 1228373), (11813268, 1228471), (11814150, 1228562), (11814969, 1228648), (11815743, 1228739), (11816562, 1228827), (11817354, 1228913), (11818128, 1228994), (11818857, 1229061), (11819460, 1229131), (11820090, 1229197), (11820684, 1229259), (11821242, 1229320), (11821791, 1229376), (11822295, 1229434), (11822817, 1229488), (11823303, 1229534), (11823717, 1229576), (11824095, 1229603), (11824338, 1229628), (11824563, 1229658), (11824833, 1229680), (11825031, 1229696), (11825175, 1229710), (11825301, 1229724), (11825427, 1229736), (11825535, 1229746), (11825625, 1229752), (11825679, 1229756), (11825715, 1229759), (11825742, 1229764), (11825787, 1229767), (11825814, 1229770), (11825841, 1229774), (11825877, 1229777), (11825904, 1229779), (11825922, 1229781), (11825940, 1229783), (11825958, 1229786), (11825985, 1229790), (11826021, 1229792), (11826039, 1229794), (11826057, 1229797), (11826084, 1229800), (11826111, 1229806), (11826165, 1229809), (11826192, 1229813), (11826228, 1229818), (11826273, 1229827), (11826354, 1229837), (11826444, 1229848), (11826543, 1229859), (11826642, 1229866), (11826705, 1229873), (11826768, 1229881), (11826840, 1229891), (11826930, 1229902), (11827029, 1229915), (11827146, 1229929), (11827272, 1229940), (11827371, 1229958), (11827533, 1229980), (11827731, 1229997), (11827884, 1230012), (11828019, 1230030), (11828181, 1230048), (11828343, 1230064), (11828487, 1230085), (11828676, 1230109), (11828892, 1230140), (11829171, 1230166), (11829405, 1230190), (11829621, 1230207), (11829774, 1230222), (11829909, 1230234), (11830017, 1230250), (11830161, 1230260), (11830251, 1230275), (11830386, 1230294), (11830557, 1230309), (11830692, 1230323), (11830818, 1230343), (11830998, 1230360), (11831151, 1230373), (11831268, 1230384), (11831367, 1230391), (11831430, 1230393)]
private def q5 : List (ℕ × ℕ) := []
private def q6 : List (ℕ × ℕ) := [(18029891, 1872491)]
private def q7 : List (ℕ × ℕ) := []
private def q8 : List (ℕ × ℕ) := []
private def q9 : List (ℕ × ℕ) := [(25110270, 2603607)]
private def q10 : List (ℕ × ℕ) := []
private def q11 : List (ℕ × ℕ) := []
private def q12 : List (ℕ × ℕ) := [(32055872, 3319095)]
private def q13 : List (ℕ × ℕ) := []
private def q14 : List (ℕ × ℕ) := [(38853008, 4017109)]
private def q15 : List (ℕ × ℕ) := []
private def q16 : List (ℕ × ℕ) := []
private def q17 : List (ℕ × ℕ) := [(45484141, 4696859)]
private def q18 : List (ℕ × ℕ) := []
private def q19 : List (ℕ × ℕ) := [(51941766, 5357410)]
private def q20 : List (ℕ × ℕ) := []
private def q21 : List (ℕ × ℕ) := []
private def q22 : List (ℕ × ℕ) := [(58217000, 5997540)]
private def q23 : List (ℕ × ℕ) := []
private def q24 : List (ℕ × ℕ) := [(64298235, 6617118)]
private def q25 : List (ℕ × ℕ) := []
private def q26 : List (ℕ × ℕ) := [(70184226, 7215599), (70778610, 7275987)]

private def allTbl : List (ℕ × ℕ) := [q0, q1, q2, q3, q4, q6, q9, q12, q14, q17, q19, q22, q24, q26].flatten

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC0 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 0 0 q0 =
      some (2621440, 273217)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC1 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 2621440 273217 q1 =
      some (5242880, 546226)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC2 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 5242880 546226 q2 =
      some (7864320, 818384)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC3 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 7864320 818384 q3 =
      some (10485760, 1090592)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC4 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 10485760 1090592 q4 =
      some (13107200, 1362752)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC5 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 13107200 1362752 q5 =
      some (15728640, 1634412)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC6 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 15728640 1634412 q6 =
      some (18350080, 1905593)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC7 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 18350080 1905593 q7 =
      some (20971520, 2176639)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC8 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 20971520 2176639 q8 =
      some (23592960, 2447169)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC9 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 23592960 2447169 q9 =
      some (26214400, 2717728)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC10 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 26214400 2717728 q10 =
      some (28835840, 2987311)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC11 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 28835840 2987311 q11 =
      some (31457280, 3257484)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC12 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 31457280 3257484 q12 =
      some (34078720, 3527108)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC13 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 34078720 3527108 q13 =
      some (36700160, 3796182)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC14 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 36700160 3796182 q14 =
      some (39321600, 4065355)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC15 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 39321600 4065355 q15 =
      some (41943040, 4334119)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC16 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 41943040 4334119 q16 =
      some (44564480, 4602700)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC17 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 44564480 4602700 q17 =
      some (47185920, 4871247)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC18 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 47185920 4871247 q18 =
      some (49807360, 5139343)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC19 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 49807360 5139343 q19 =
      some (52428800, 5407104)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC20 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 52428800 5407104 q20 =
      some (55050240, 5674664)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC21 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 55050240 5674664 q21 =
      some (57671680, 5941985)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC22 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 57671680 5941985 q22 =
      some (60293120, 6209099)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC23 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 60293120 6209099 q23 =
      some (62914560, 6476070)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC24 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 62914560 6476070 q24 =
      some (65536000, 6743119)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC25 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 65536000 6743119 q25 =
      some (68157440, 7009672)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC26 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 106954344 10 68157440 7009672 q26 =
      some (70778880, 7276021)) := ⟨by decide +kernel⟩

private def traj18 : List ℕ := [11737173, 11820420, 11898676, 11971929, 12040612, 12104940, 12165041, 12221413, 12274277, 12323951, 12370453, 12413860, 12454515, 12492602, 12528094, 12561276, 12592412, 12621407, 12648616, 12674046, 12697873, 12720228, 12741072, 12760518, 12778608, 12795600, 12811352, 12825988, 12839650, 12852294, 12864141, 12875159, 12885448, 12895231, 12904347, 12912844, 12920871, 12928329, 12935340, 12941805, 12947827, 12953443, 12958717, 12963697, 12968340, 12972686, 12976705, 12980412, 12983933, 12987225, 12990261, 12993085, 12995745, 12998264, 13000610, 13002814, 13004928, 13006887, 13008738, 13010443, 13012024, 13013526, 13014929, 13016250, 13017494, 13018673, 13019752, 13020755, 13021686, 13022552, 13023360, 13024126, 13024857, 13025498, 13026105, 13026681, 13027240, 13027754, 13028230, 13028683, 13029087, 13029455, 13029802, 13030118, 13030417, 13030696, 13030939, 13031175, 13031411, 13031628, 13031820, 13032001, 13032170, 13032335, 13032485, 13032636, 13032783, 13032927, 13033061, 13033180, 13033290, 13033394, 13033499, 13033597, 13033695, 13033786, 13033872, 13033963, 13034051, 13034137, 13034218, 13034285, 13034355, 13034421, 13034483, 13034544, 13034600, 13034658, 13034712, 13034758, 13034800, 13034827, 13034852, 13034882, 13034904, 13034920, 13034934, 13034948, 13034960, 13034970, 13034976, 13034980, 13034983, 13034988, 13034991, 13034994, 13034998, 13035001, 13035003, 13035005, 13035007, 13035010, 13035014, 13035016, 13035018, 13035021, 13035024, 13035030, 13035033, 13035037, 13035042, 13035051, 13035061, 13035072, 13035083, 13035090, 13035097, 13035105, 13035115, 13035126, 13035139, 13035153, 13035164, 13035182, 13035204, 13035221, 13035236, 13035254, 13035272, 13035288, 13035309, 13035333, 13035364, 13035390, 13035414, 13035431, 13035446, 13035458, 13035474, 13035484, 13035499, 13035518, 13035533, 13035547, 13035567, 13035584, 13035597, 13035608, 13035615, 13035617]
set_option maxRecDepth 65536 in
private theorem traj18_ok : checkTraj 18 106954344 11805223 18860 allTbl traj18 = true := by decide +kernel

private def traj19 : List ℕ := [11408567, 12175328, 12932412, 13677715, 14408831, 15124319, 15822333, 16502083, 17162634, 17802764, 18422342, 19020823]
set_option maxRecDepth 65536 in
private theorem traj19_ok : checkTraj 19 106954344 11805223 18860 allTbl traj19 = true := by decide +kernel

set_option maxRecDepth 65536 in
private theorem end_lookup : lookupRel 70778610 allTbl = some 7275987 := by decide +kernel

theorem main_proved : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H2 := by
  unfold OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H2
  intro hbase_pi
  have hb0 : (0 : ℕ) = relFc 18860 106954344 0 := by simp [relFc]
  obtain ⟨hb1, hq0⟩ := chunk_step hb0 sealedC0.down
  obtain ⟨hb2, hq1⟩ := chunk_step hb1 sealedC1.down
  obtain ⟨hb3, hq2⟩ := chunk_step hb2 sealedC2.down
  obtain ⟨hb4, hq3⟩ := chunk_step hb3 sealedC3.down
  obtain ⟨hb5, hq4⟩ := chunk_step hb4 sealedC4.down
  have hb6 := (chunk_step hb5 sealedC5.down).1
  obtain ⟨hb7, hq6⟩ := chunk_step hb6 sealedC6.down
  have hb8 := (chunk_step hb7 sealedC7.down).1
  have hb9 := (chunk_step hb8 sealedC8.down).1
  obtain ⟨hb10, hq9⟩ := chunk_step hb9 sealedC9.down
  have hb11 := (chunk_step hb10 sealedC10.down).1
  have hb12 := (chunk_step hb11 sealedC11.down).1
  obtain ⟨hb13, hq12⟩ := chunk_step hb12 sealedC12.down
  have hb14 := (chunk_step hb13 sealedC13.down).1
  obtain ⟨hb15, hq14⟩ := chunk_step hb14 sealedC14.down
  have hb16 := (chunk_step hb15 sealedC15.down).1
  have hb17 := (chunk_step hb16 sealedC16.down).1
  obtain ⟨hb18, hq17⟩ := chunk_step hb17 sealedC17.down
  have hb19 := (chunk_step hb18 sealedC18.down).1
  obtain ⟨hb20, hq19⟩ := chunk_step hb19 sealedC19.down
  have hb21 := (chunk_step hb20 sealedC20.down).1
  have hb22 := (chunk_step hb21 sealedC21.down).1
  obtain ⟨hb23, hq22⟩ := chunk_step hb22 sealedC22.down
  have hb24 := (chunk_step hb23 sealedC23.down).1
  obtain ⟨hb25, hq24⟩ := chunk_step hb24 sealedC24.down
  have hb26 := (chunk_step hb25 sealedC25.down).1
  have hq26 := (chunk_step hb26 sealedC26.down).2
  have hall : ∀ p ∈ allTbl, relFc 18860 106954344 p.1 = p.2 := by
    intro p hp
    simp only [allTbl, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact hq0 p h
    · exact hq1 p h
    · exact hq2 p h
    · exact hq3 p h
    · exact hq4 p h
    · exact hq6 p h
    · exact hq9 p h
    · exact hq12 p h
    · exact hq14 p h
    · exact hq17 p h
    · exact hq19 p h
    · exact hq22 p h
    · exact hq24 p h
    · exact hq26 p h
  have hbase_pi2 : Nat.primeCounting' (2 * 106954344) = 11805223 := by
    rw [show 2 * 106954344 = 213908688 by omega]; exact hbase_pi
  refine ⟨?_, ?_⟩
  · have hrel := lookupRel_spec hall end_lookup
    have hsub := primeCounting'_sub_eq_relFc (k := 18860) (A0 := 106954344) (z := 355465908)
      (by omega) (by omega) (by omega) (by norm_num)
    have hmono := Nat.monotone_primeCounting' (show 2 * 106954344 ≤ 355465908 by omega)
    rw [hbase_pi2, show 355465908 / 2 - 106954344 = 70778610 by omega, hrel] at hsub
    omega
  · intro k hklo hkhi
    have hcases : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp
    · simp
    · have htr := checkTraj_spec (k := 18) (A0 := 106954344) (base_pi := 11805223) (klim := 18860)
        (by omega) (by omega) hbase_pi2 hall 11737173 traj18.tail traj18_ok
      exact htr
    · have htr := checkTraj_spec (k := 19) (A0 := 106954344) (base_pi := 11805223) (klim := 18860)
        (by omega) (by omega) hbase_pi2 hall 11408567 traj19.tail traj19_ok
      exact htr

end A247824R2H2H2

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H2 :=
  A247824R2H2H2.main_proved
