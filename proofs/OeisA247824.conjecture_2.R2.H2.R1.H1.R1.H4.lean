import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1
import Mathlib.Tactic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.NumberTheory.PrimeCounting

-- Step OeisA247824.conjecture_2.R2.H2.R1.H1.R1.H4: hypothesis H4 of reduction OeisA247824.conjecture_2.R2.H2.R1.H1.R1
-- Credit: @waleed2247
-- Segmented bitwise sieve, popcount, and Legendre identity adapted from @tushargupta-hy and @tharunekam.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA247824.conjecture_2.R1.H1.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.H2.lean

namespace A247824R2H2H4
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

/- ### 7. Concrete sieve primes and chunked checks for H4 -/

private noncomputable def sievePrimes : List ℕ :=
  [3,5,7,11,13] ++ primesE 128 15 15 158 7 ++ primesE 16384 158 158 24300 14

private theorem sievePrimes_spec :
    sievePrimes.Nodup ∧ ∀ p, p ∈ sievePrimes ↔ p.Prime ∧ 3 ≤ p ∧ p < 24300 := by
  unfold sievePrimes
  have h0 : [3,5,7,11,13].Nodup ∧ ∀ p, p ∈ [3,5,7,11,13] ↔ p.Prime ∧ 3 ≤ p ∧ p < 15 :=
    small_primes 15 [3,5,7,11,13] (by norm_num) (by decide) (by decide) (by decide)
  have h1 := primesE_spec (S := 128) (k := 15) (a := 15) (b := 158) (d := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := primesE_spec (S := 16384) (k := 158) (a := 158) (b := 24300) (d := 14)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact range_append (range_append h0 h1 (by norm_num) (by norm_num)) h2 (by norm_num) (by norm_num)

private theorem sievePrimes_odd : ∀ p ∈ sievePrimes, p % 2 = 1 := by
  intro p hp
  have ⟨hpr, h3, _⟩ := (sievePrimes_spec.2 p).mp hp
  rcases hpr.eq_two_or_odd with rfl | h
  · omega
  · exact h

private theorem chunk_step {fuel off0 base0 off1 base1 : ℕ} {qs : List (ℕ × ℕ)}
    (hbase : base0 = relFc 24300 239074416 off0)
    (hchk : walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 fuel off0 base0 qs =
      some (off1, base1)) :
    base1 = relFc 24300 239074416 off1 ∧ ∀ p ∈ qs, relFc 24300 239074416 p.1 = p.2 :=
  walkCheck_spec (k := 24300) (A0 := 239074416) (S := 262144)
    (pats := primePats 262144 sievePrimes)
    (by norm_num) le_rfl (primePats_valid sievePrimes_odd)
    (primePats_complete sievePrimes_spec.2) fuel off0 base0 qs off1 base1 hbase hchk

private def q0 : List (ℕ × ℕ) := []
private def q1 : List (ℕ × ℕ) := [(2869250, 287111)]
private def q2 : List (ℕ × ℕ) := [(5784059, 578496)]
private def q3 : List (ℕ × ℕ) := []
private def q4 : List (ℕ × ℕ) := [(8552216, 855190)]
private def q5 : List (ℕ × ℕ) := [(11180809, 1117725)]
private def q6 : List (ℕ × ℕ) := [(13674892, 1366163)]
private def q7 : List (ℕ × ℕ) := [(16035053, 1601503)]
private def q8 : List (ℕ × ℕ) := [(18270783, 1824109)]
private def q9 : List (ℕ × ℕ) := [(20385540, 2035137)]
private def q10 : List (ℕ × ℕ) := [(22390306, 2234830)]
private def q11 : List (ℕ × ℕ) := [(24287389, 2423822)]
private def q12 : List (ℕ × ℕ) := [(26082813, 2602781)]
private def q13 : List (ℕ × ℕ) := [(27782924, 2771860)]
private def q14 : List (ℕ × ℕ) := [(29389174, 2931931), (30909849, 3083198)]
private def q15 : List (ℕ × ℕ) := [(32346885, 3225938)]
private def q16 : List (ℕ × ℕ) := [(33702915, 3360561), (34981834, 3487851)]
private def q17 : List (ℕ × ℕ) := [(36191089, 3608210), (37334499, 3722009)]
private def q18 : List (ℕ × ℕ) := [(38415590, 3829332), (39435158, 3930558)]
private def q19 : List (ℕ × ℕ) := [(40396805, 4026148), (41304910, 4116237)]
private def q20 : List (ℕ × ℕ) := [(42160756, 4201247), (42968351, 4281384), (43729652, 4356825)]
private def q21 : List (ℕ × ℕ) := [(44446342, 4427978), (45122295, 4495051), (45759489, 4558276)]
private def q22 : List (ℕ × ℕ) := [(46360126, 4617687), (46924531, 4673661), (47456284, 4726520), (47958444, 4776354)]
private def q23 : List (ℕ × ℕ) := [(48431867, 4823296), (48877816, 4867441), (49297194, 4909118), (49693125, 4948347), (50065801, 4985209)]
private def q24 : List (ℕ × ℕ) := [(50415990, 5019908), (50745630, 5052709), (51057240, 5083516), (51349906, 5112635), (51626537, 5139866), (51885231, 5165591), (52129619, 5189822), (52359813, 5212709)]
private def q25 : List (ℕ × ℕ) := [(52577240, 5234262), (52781993, 5254703), (52976183, 5273847), (53158051, 5291750), (53328129, 5308699), (53489145, 5324530), (53639539, 5339396), (53780766, 5353517), (53914916, 5366693), (54040088, 5379010), (54157099, 5390599), (54267195, 5401621), (54371904, 5411974), (54470257, 5421679)]
private def q26 : List (ℕ × ℕ) := [(54562455, 5430756), (54648686, 5439350), (54730329, 5447475), (54807517, 5455058), (54879555, 5462217), (54947566, 5468848), (55010560, 5475100), (55069954, 5480963), (55125653, 5486493), (55178188, 5491706), (55227711, 5496517), (55273416, 5501001), (55316014, 5505216), (55356056, 5509204), (55393942, 5513007), (55430071, 5516634), (55464527, 5520043), (55496913, 5523271), (55527579, 5526364), (55556962, 5529290), (55584759, 5532047), (55610951, 5534601), (55635214, 5537037), (55658356, 5539340), (55680234, 5541488), (55700640, 5543501), (55719764, 5545431), (55738099, 5547208), (55754980, 5548885), (55770912, 5550471), (55785979, 5551971), (55800229, 5553372), (55813538, 5554714), (55826287, 5555962), (55838143, 5557175), (55849667, 5558325), (55860592, 5559431), (55871099, 5560476), (55881026, 5561463), (55890403, 5562388), (55899190, 5563277), (55907636, 5564087), (55915331, 5564877), (55922836, 5565623), (55929923, 5566363), (55936953, 5567035), (55943337, 5567662), (55949293, 5568238), (55954765, 5568785), (55959962, 5569306), (55964911, 5569801), (55969614, 5570272), (55974088, 5570721), (55978354, 5571110), (55982049, 5571472), (55985488, 5571835), (55988937, 5572159), (55992015, 5572469), (55994960, 5572761), (55997734, 5573037), (56000356, 5573283), (56002693, 5573518), (56004925, 5573740), (56007034, 5573961), (56009134, 5574173), (56011148, 5574369), (56013010, 5574561), (56014834, 5574733), (56016468, 5574890), (56017959, 5575039), (56019375, 5575180), (56020714, 5575321), (56022054, 5575451), (56023289, 5575569), (56024410, 5575671), (56025379, 5575763), (56026253, 5575855), (56027127, 5575949), (56028020, 5576040), (56028884, 5576132), (56029758, 5576222), (56030613, 5576311), (56031459, 5576397), (56032276, 5576474), (56033007, 5576548), (56033710, 5576627), (56034461, 5576703), (56035183, 5576776), (56035876, 5576847), (56036551, 5576905), (56037102, 5576966), (56037681, 5577017), (56038166, 5577060), (56038574, 5577104), (56038992, 5577150), (56039429, 5577188), (56039790, 5577226), (56040151, 5577260), (56040474, 5577289), (56040750, 5577312), (56040968, 5577335), (56041187, 5577358), (56041405, 5577377), (56041586, 5577400), (56041804, 5577419), (56041985, 5577433), (56042118, 5577448), (56042260, 5577466), (56042431, 5577480), (56042564, 5577497), (56042726, 5577511), (56042859, 5577528), (56043020, 5577543), (56043163, 5577561), (56043334, 5577580), (56043514, 5577593), (56043638, 5577602), (56043723, 5577610), (56043799, 5577617), (56043866, 5577625), (56043942, 5577638), (56044065, 5577647), (56044151, 5577656), (56044236, 5577660), (56044274, 5577663), (56044303, 5577666), (56044331, 5577668), (56044350, 5577669)]

private def allTbl : List (ℕ × ℕ) := [q1, q2, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26].flatten

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC0 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 0 0 q0 =
      some (2097152, 209908)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC1 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 2097152 209908 q1 =
      some (4194304, 419683)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC2 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 4194304 419683 q2 =
      some (6291456, 629268)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC3 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 6291456 629268 q3 =
      some (8388608, 838776)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC4 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 8388608 838776 q4 =
      some (10485760, 1048324)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC5 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 10485760 1048324 q5 =
      some (12582912, 1257284)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC6 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 12582912 1257284 q6 =
      some (14680064, 1466377)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC7 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 14680064 1466377 q7 =
      some (16777216, 1675256)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC8 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 16777216 1675256 q8 =
      some (18874368, 1884221)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC9 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 18874368 1884221 q9 =
      some (20971520, 2093633)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC10 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 20971520 2093633 q10 =
      some (23068672, 2302421)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC11 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 23068672 2302421 q11 =
      some (25165824, 2511427)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC12 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 25165824 2511427 q12 =
      some (27262976, 2720114)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC13 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 27262976 2720114 q13 =
      some (29360128, 2929016)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC14 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 29360128 2929016 q14 =
      some (31457280, 3137660)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC15 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 31457280 3137660 q15 =
      some (33554432, 3345848)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC16 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 33554432 3345848 q16 =
      some (35651584, 3554418)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC17 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 35651584 3554418 q17 =
      some (37748736, 3763254)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC18 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 37748736 3763254 q18 =
      some (39845888, 3971322)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC19 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 39845888 3971322 q19 =
      some (41943040, 4179554)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC20 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 41943040 4179554 q20 =
      some (44040192, 4387650)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC21 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 44040192 4387650 q21 =
      some (46137344, 4595665)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC22 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 46137344 4595665 q22 =
      some (48234496, 4803584)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC23 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 48234496 4803584 q23 =
      some (50331648, 5011529)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC24 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 50331648 5011529 q24 =
      some (52428800, 5219613)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC25 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 8 52428800 5219613 q25 =
      some (54525952, 5427177)) := ⟨by decide +kernel⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private noncomputable def sealedC26 :
    PLift (walkCheck (periodic 19 15) (primePats 262144 sievePrimes) 262144 239074416 6 54525952 5427177 q26 =
      some (56098816, 5583080)) := ⟨by decide +kernel⟩

private def traj19 : List ℕ := [25243931, 25550753, 25842138, 26118832, 26381367, 26629805, 26865145, 27087751, 27298779, 27498472, 27687464, 27866423, 28035502, 28195573, 28346840, 28489580, 28624203, 28751493, 28871852, 28985651, 29092974, 29194200, 29289790, 29379879, 29464889, 29545026, 29620467, 29691620, 29758693, 29821918, 29881329, 29937303, 29990162, 30039996, 30086938, 30131083, 30172760, 30211989, 30248851, 30283550, 30316351, 30347158, 30376277, 30403508, 30429233, 30453464, 30476351, 30497904, 30518345, 30537489, 30555392, 30572341, 30588172, 30603038, 30617159, 30630335, 30642652, 30654241, 30665263, 30675616, 30685321, 30694398, 30702992, 30711117, 30718700, 30725859, 30732490, 30738742, 30744605, 30750135, 30755348, 30760159, 30764643, 30768858, 30772846, 30776649, 30780276, 30783685, 30786913, 30790006, 30792932, 30795689, 30798243, 30800679, 30802982, 30805130, 30807143, 30809073, 30810850, 30812527, 30814113, 30815613, 30817014, 30818356, 30819604, 30820817, 30821967, 30823073, 30824118, 30825105, 30826030, 30826919, 30827729, 30828519, 30829265, 30830005, 30830677, 30831304, 30831880, 30832427, 30832948, 30833443, 30833914, 30834363, 30834752, 30835114, 30835477, 30835801, 30836111, 30836403, 30836679, 30836925, 30837160, 30837382, 30837603, 30837815, 30838011, 30838203, 30838375, 30838532, 30838681, 30838822, 30838963, 30839093, 30839211, 30839313, 30839405, 30839497, 30839591, 30839682, 30839774, 30839864, 30839953, 30840039, 30840116, 30840190, 30840269, 30840345, 30840418, 30840489, 30840547, 30840608, 30840659, 30840702, 30840746, 30840792, 30840830, 30840868, 30840902, 30840931, 30840954, 30840977, 30841000, 30841019, 30841042, 30841061, 30841075, 30841090, 30841108, 30841122, 30841139, 30841153, 30841170, 30841185, 30841203, 30841222, 30841235, 30841244, 30841252, 30841259, 30841267, 30841280, 30841289, 30841298, 30841302, 30841305, 30841308, 30841310, 30841311]
set_option maxRecDepth 65536 in
private theorem traj19_ok : checkTraj 19 239074416 25263641 24300 allTbl traj19 = true := by decide +kernel

theorem main_proved : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H4 := by
  unfold OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H4
  intro hbase_pi
  have hb0 : (0 : ℕ) = relFc 24300 239074416 0 := by simp [relFc]
  have hb1 := (chunk_step hb0 sealedC0.down).1
  obtain ⟨hb2, hq1⟩ := chunk_step hb1 sealedC1.down
  obtain ⟨hb3, hq2⟩ := chunk_step hb2 sealedC2.down
  have hb4 := (chunk_step hb3 sealedC3.down).1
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
  have hq26 := (chunk_step hb26 sealedC26.down).2
  have hall : ∀ p ∈ allTbl, relFc 24300 239074416 p.1 = p.2 := by
    intro p hp
    simp only [allTbl, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact hq1 p h
    · exact hq2 p h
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
  have hbase_pi2 : Nat.primeCounting' (2 * 239074416) = 25263641 := by
    rw [show 2 * 239074416 = 478148832 by omega]; exact hbase_pi
  intro k hklo hkhi
  have hcases : k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · have htr := checkTraj_spec (k := 19) (A0 := 239074416) (base_pi := 25263641) (klim := 24300)
      (by omega) (by omega) hbase_pi2 hall 25243931 traj19.tail traj19_ok
    exact htr

end A247824R2H2H4

theorem OMA.solution : OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1.H4 :=
  A247824R2H2H4.main_proved
