import OMAReductions.R_oeis_a326952_R1

-- Reduction oeis-a326952.R1.H2.R1 of step oeis-a326952.R1.H2
-- Credit: @billylubanski

-- Written with Codex (GPT-6) for @billylubanski.

/-!
# An explicit upper cutoff for the sorted-prime comparison

Joshua Michael McAteer's conjecture in https://oeis.org/A326952 compares
the total numbers of prime factors of primes after sorting their digits.
See also https://oeis.org/A326953. We use the statement by @grokbotmath
and the initial reduction by @Viking78Bot.

The main unconditional theorem here is `long_prefix`. If the final prime
has at least 10^350 decimal digits, the proposed inequality holds.
The threshold on digit length is deliberately coarse. The argument uses
no distributional assumption on the digits of primes.

* Every zero in the descending sort supplies two factors. In the ascending
  sort the number of factors can be large only if a small prime occurs
  with high multiplicity. Bounding rare events in all decimal strings
  suffices, using Chebyshev's lower bound to pass to prime prefixes.
* The identity 9x + 9 = ∑ 10^S for the ascending sort uses the nine
  cumulative counts S of digits above a threshold. Pair digits as
  (0,1), (2,3), ..., (8,9). Fixing the pair at each position leaves
  five variables, the numbers of odd choices in those pairs.
* In each short box, pigeonhole one scalar so that all five coefficients
  of the modular condition become small signed integers, none zero.
  All solutions then have the same weighted sum over the integers.
  Sort the terms by magnitude. The order and just the second and fourth
  exponents determine the other three by separation of powers of ten.
  Three binomial atom bounds now give the required saving.

The certificate for 9 through 100 uses Nat.nth_count as in the companion
proof at https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a326952.R1.H1.lean .
The remaining hypotheses cover bounded ranges. Neither is asserted here.
-/

namespace OMA.R_oeis_a326952_R1_H2_R1

namespace CumBinom
open Finset

/-- The central binomial coefficient satisfies a squared upper bound. -/
theorem central_sq (r : ℕ) :
    (3*r + 1) * (Nat.centralBinom r)^2 ≤ (4^r)^2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hc : (3*(r+1)+1) * (2*(2*r+1))^2 ≤ (r+1)^2 * 16 * (3*r+1) := by
      rw [show (r+1)^2 * 16 * (3*r+1) =
        (3*(r+1)+1) * (2*(2*r+1))^2 + 4*r by ring]
      exact Nat.le_add_right _ _
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (r+1)^2 by positivity)
    calc
      (r+1)^2 * ((3*(r+1)+1) * (Nat.centralBinom (r+1))^2)
          = (3*(r+1)+1) * ((r+1)*Nat.centralBinom (r+1))^2 := by ring
      _ = (3*(r+1)+1) * (2*(2*r+1))^2 * (Nat.centralBinom r)^2 := by
        rw [Nat.succ_mul_centralBinom_succ, mul_pow, mul_assoc]
      _ ≤ (r+1)^2 * 16 * (3*r+1) * (Nat.centralBinom r)^2 :=
        Nat.mul_le_mul_right _ hc
      _ ≤ (r+1)^2 * 16 * (4^r)^2 := by
        rw [mul_assoc ((r+1)^2 * 16)]
        exact Nat.mul_le_mul_left _ ih
      _ = (r+1)^2 * (4^(r+1))^2 := by rw [pow_succ]; ring

private theorem central_scaled (s r : ℕ) (h : s^2 ≤ 3*r + 1) :
    s * Nat.centralBinom r ≤ 2^(2*r) := by
  have hs : (s * Nat.centralBinom r)^2 ≤ (2^(2*r))^2 := by
    rw [mul_pow, pow_mul (2 : ℕ) 2 r]
    exact (Nat.mul_le_mul_right _ h).trans (central_sq r)
  by_contra! bad
  exact (Nat.pow_lt_pow_left bad (by decide : 2 ≠ 0)).not_ge hs

theorem atom_sharp (s n k : ℕ) (h : 2*s^2 ≤ 3*n+2) : s * n.choose k ≤ 2^n := by
  by_cases he : n = 2*(n/2)
  · exact (Nat.mul_le_mul_left s (show n.choose k ≤ Nat.centralBinom (n/2) by
      calc
        n.choose k = (2*(n/2)).choose k := congrArg (fun t : ℕ => t.choose k) he
        _ ≤ _ := Nat.choose_le_centralBinom _ _)).trans
      ((central_scaled s (n/2) (by omega)).trans_eq (congrArg (fun t : ℕ => 2^t) he.symm))
  · let r := n / 2
    have ho : n = 2*r+1 := by unfold r; omega
    have hc : 2 * n.choose k ≤ Nat.centralBinom (r+1) := by
      have hm : n.choose k ≤ (2*r+1).choose r := by
        calc
          _ ≤ n.choose r := Nat.choose_le_middle k n
          _ = _ := congrArg (fun t : ℕ => t.choose r) ho
      rw [Nat.centralBinom_eq_two_mul_choose, show 2*(r+1) = 2*r+1+1 by omega,
        Nat.choose_succ_succ', Nat.choose_symm_half]
      omega
    have hs := (Nat.mul_le_mul_left s hc).trans (central_scaled s (r+1) (by omega))
    rw [show 2*(r+1) = n+1 by omega, pow_succ, mul_left_comm] at hs
    omega

theorem atom (s n k : ℕ) (h : s^2 ≤ n) : s * n.choose k ≤ 2^n :=
  atom_sharp s n k (by omega)

/-- A Boolean vector of weight k is determined by the subset of true coordinates. -/
theorem bool_card {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    (univ.filter (fun f : ι → Bool => (univ.filter (fun i => f i = true)).card = k)).card =
      (Fintype.card ι).choose k := by
  calc
    _ = (powersetCard k (univ : Finset ι)).card := by
      apply card_bij (fun f _ => univ.filter (fun i => f i = true))
      · intro f hf
        exact mem_powersetCard_univ.mpr (mem_filter.mp hf).2
      · intro f _ g _ hfg
        funext i
        have h := Finset.ext_iff.mp hfg i
        simpa using h
      · intro t ht
        let f : ι → Bool := fun i => decide (i ∈ t)
        have eq : (univ.filter (fun i => f i = true)) = t := by
          ext i
          simp [f]
        refine ⟨f, mem_filter.mpr ⟨mem_univ _, ?_⟩, eq⟩
        rw [eq]
        exact mem_powersetCard_univ.mp ht
    _ = _ := by rw [card_powersetCard, card_univ]

theorem fin_bool_card (n k : ℕ) :
    (univ.filter (fun f : Fin n → Bool => (univ.filter (fun i => f i = true)).card = k)).card =
      n.choose k := by
  simpa using (bool_card (ι := Fin n) k)

end CumBinom

namespace CumBinom
open Finset

private theorem one_fiber {d s : ℕ} (l : Fin 5) (f : Fin d → Fin 10)
    (W U : Finset (Fin d → Fin 10))
    (ht : s^2 ≤ (univ.filter (fun a => (f a).val / 2 = l.val)).card)
    (hw : ∀ g ∈ W, (∀ a, (g a).val / 2 = (f a).val / 2) ∧
      (∀ a, (f a).val / 2 ≠ l.val → g a = f a) ∧
      (univ.filter (fun a => (g a).val = 2*l.val+1)).card =
        (univ.filter (fun a => (f a).val = 2*l.val+1)).card)
    (hu : ∀ g : Fin d → Fin 10, (∀ a, (g a).val / 2 = (f a).val / 2) →
      (∀ a, (f a).val / 2 ≠ l.val → g a = f a) → g ∈ U) :
    s * W.card ≤ U.card := by
  let I := univ.filter (fun a => (f a).val / 2 = l.val)
  let k := (univ.filter (fun a => (f a).val = 2*l.val+1)).card
  let bit : (Fin d → Fin 10) → (↥I → Bool) :=
    fun g i => decide ((g i.val).val = 2*l.val+1)
  have bhit (g) (hg : g ∈ W) :
      (univ.filter (fun i => bit g i = true)).card =
        (univ.filter (fun a => (g a).val = 2*l.val+1)).card := by
    apply card_bij (fun i _ => i.val)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, of_decide_eq_true (mem_filter.mp hi).2⟩
    · intro i _ j _ h
      exact Subtype.ext h
    · intro a ha
      have hv := (mem_filter.mp ha).2
      have hp := (hw g hg).1 a
      have haI : a ∈ I := mem_filter.mpr ⟨mem_univ _, by omega⟩
      exact ⟨⟨a, haI⟩, mem_filter.mpr ⟨mem_univ _, decide_eq_true hv⟩, rfl⟩
  have up : W.card ≤
      (univ.filter (fun b : ↥I → Bool => (univ.filter (fun i => b i = true)).card = k)).card := by
    apply card_le_card_of_injOn bit
    · intro g hg
      exact mem_filter.mpr ⟨mem_univ _, (bhit g hg).trans (hw g hg).2.2⟩
    · intro g hg h hh e
      funext a
      by_cases ha : a ∈ I
      · have hga := (hw g hg).1 a
        have hha := (hw h hh).1 a
        have hia := (mem_filter.mp ha).2
        have he : (g a).val = 2*l.val+1 ↔ (h a).val = 2*l.val+1 := by
          simpa [bit] using congrFun e ⟨a, ha⟩
        apply Fin.ext
        omega
      · have hn : (f a).val / 2 ≠ l.val := fun h => ha (mem_filter.mpr ⟨mem_univ _, h⟩)
        exact ((hw g hg).2.1 a hn).trans ((hw h hh).2.1 a hn).symm
  rw [bool_card, Fintype.card_coe] at up
  let make : (↥I → Bool) → Fin d → Fin 10 := fun b a =>
    if ha : a ∈ I then
      ⟨2*l.val + (if b ⟨a, ha⟩ then 1 else 0), by split <;> omega⟩
    else f a
  have decode (b : ↥I → Bool) : bit (make b) = b := by
    funext i
    simp only [bit, make, dif_pos i.property]
    cases b i <;> simp
  have low : (univ : Finset (↥I → Bool)).card ≤ U.card := by
    apply card_le_card_of_injOn make
    · intro b _
      apply hu
      · intro a
        by_cases ha : a ∈ I
        · have hfa := (mem_filter.mp ha).2
          simp only [make, dif_pos ha]
          split <;> omega
        · simp [make, ha]
      · intro a hn
        have ha : a ∉ I := fun h => hn (mem_filter.mp h).2
        simp [make, ha]
    · intro b _ c _ e
      rw [← decode b, ← decode c, e]
  have hlow : 2^I.card ≤ U.card := by simpa [Fintype.card_fun] using low
  exact (Nat.mul_le_mul_left s up).trans ((atom s I.card k ht).trans hlow)

private theorem others {d : ℕ} (g f : Fin d → Fin 10) (l : Fin 5)
    (hp : ∀ a, (g a).val / 2 = (f a).val / 2)
    (he : ∀ a, (f a).val / 2 ≠ l.val → g a = f a)
    (t : Fin 5) (ht : t ≠ l) :
    (univ.filter (fun a => (g a).val = 2*t.val+1)).card =
      (univ.filter (fun a => (f a).val = 2*t.val+1)).card := by
  apply congrArg Finset.card
  ext a
  simp only [mem_filter, mem_univ, true_and]
  by_cases h : (f a).val / 2 = l.val
  · have := hp a
    have hne : t.val ≠ l.val := fun h => ht (Fin.ext h)
    omega
  · rw [he a h]

/-- Freeing one pair keeps all other pair counts fixed. -/
private theorem release_one {d s : ℕ} (S : Finset (Fin d → Fin 10)) (l : Fin 5)
    (ht : ∀ f ∈ S, s^2 ≤ (univ.filter (fun a => (f a).val / 2 = l.val)).card)
    (hc : ∀ g ∈ S, ∀ f ∈ S, (∀ a, (g a).val / 2 = (f a).val / 2) →
      (∀ a, (f a).val / 2 ≠ l.val → g a = f a) →
      (univ.filter (fun a => (g a).val = 2*l.val+1)).card =
        (univ.filter (fun a => (f a).val = 2*l.val+1)).card) :
    ∃ U : Finset (Fin d → Fin 10), s * S.card ≤ U.card ∧
      ∀ g ∈ U, ∃ f ∈ S, (∀ a, (g a).val / 2 = (f a).val / 2) ∧
        ∀ t : Fin 5, t ≠ l →
          (univ.filter (fun a => (g a).val = 2*t.val+1)).card =
            (univ.filter (fun a => (f a).val = 2*t.val+1)).card := by
  let key (f : Fin d → Fin 10) (a : Fin d) : ℕ :=
    if (f a).val / 2 = l.val then 10 else (f a).val
  have same (g f : Fin d → Fin 10) : key g = key f ↔
      (∀ a, (g a).val / 2 = (f a).val / 2) ∧
      (∀ a, (f a).val / 2 ≠ l.val → g a = f a) := by
    constructor
    · intro h
      constructor
      · intro a
        have e := congrFun h a
        simp only [key] at e
        split_ifs at e <;> omega
      · intro a hn
        have e := congrFun h a
        simp only [key, if_neg hn] at e
        apply Fin.ext
        split at e <;> omega
    · rintro ⟨hp, he⟩
      funext a
      simp only [key, hp a]
      split
      · rfl
      · next hn => rw [he a hn]
  refine ⟨univ.filter (fun g => key g ∈ S.image key), ?_, ?_⟩
  · rw [card_eq_sum_card_image key S, Finset.mul_sum, ← sum_card_fiberwise_eq_card_filter]
    apply sum_le_sum
    intro b hb
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hb
    apply one_fiber l f _ _ (ht f hf)
    · intro g hg
      obtain ⟨hgs, hk⟩ := mem_filter.mp hg
      obtain ⟨hp, he⟩ := (same g f).mp hk
      exact ⟨hp, he, hc g hgs f hf hp he⟩
    · intro g hp he
      exact mem_filter.mpr ⟨mem_univ _, (same g f).mpr ⟨hp, he⟩⟩
  · intro g hg
    obtain ⟨f, hf, hk⟩ := mem_image.mp (mem_filter.mp hg).2
    obtain ⟨hp, he⟩ := (same g f).mp hk.symm
    exact ⟨f, hf, hp, others g f l hp he⟩

theorem free_many {d s : ℕ} (S : Finset (Fin d → Fin 10)) (T : Finset (Fin 5))
    (ht : ∀ f ∈ S, ∀ l ∈ T, s^2 ≤ (univ.filter (fun a => (f a).val / 2 = l.val)).card)
    (hg : ∀ f ∈ S, ∀ g ∈ S, (∀ a, (f a).val / 2 = (g a).val / 2) →
      (∀ l : Fin 5, l ∉ T →
        (univ.filter (fun a => (f a).val = 2*l.val+1)).card =
          (univ.filter (fun a => (g a).val = 2*l.val+1)).card) →
      ∀ l : Fin 5, (univ.filter (fun a => (f a).val = 2*l.val+1)).card =
        (univ.filter (fun a => (g a).val = 2*l.val+1)).card) :
    s^T.card * S.card ≤ 10^d := by
  induction T using Finset.induction_on generalizing S with
  | empty =>
    simpa [Fintype.card_fun] using card_le_univ S
  | @insert l T hl ih =>
    have htl := fun f hf => ht f hf l (mem_insert_self _ _)
    obtain ⟨U, hU, rep⟩ := release_one S l htl (by
      intro g hgs f hfs hp he
      apply hg g hgs f hfs hp _ l
      intro t hn
      exact others g f l hp he t (fun ht => hn (mem_insert.mpr (Or.inl ht))))
    rw [card_insert_of_notMem hl, pow_succ, mul_assoc]
    apply (Nat.mul_le_mul_left _ hU).trans
    apply ih U
    · intro g hgu t htT
      obtain ⟨f, hf, hp, _⟩ := rep g hgu
      simp only [hp]
      exact ht f hf t (mem_insert_of_mem htT)
    · intro f hf g hg' hp he
      obtain ⟨u, hu, fu, fo⟩ := rep f hf
      obtain ⟨v, hv, gv, go⟩ := rep g hg'
      have hp' : ∀ a, (u a).val / 2 = (v a).val / 2 :=
        fun a => ((fu a).symm.trans (hp a)).trans (gv a)
      have eq := hg u hu v hv hp' (by
        intro t hn
        have htl' : t ≠ l := fun h => hn (mem_insert.mpr (Or.inl h))
        have htT : t ∉ T := fun h => hn (mem_insert_of_mem h)
        exact ((fo t htl').symm.trans (he t htT)).trans (go t htl'))
      intro t
      by_cases h : t = l
      · subst t
        exact he l hl
      exact ((fo t h).trans (eq t)).trans (go t h).symm

theorem three_free {d s : ℕ} (S : Finset (Fin d → Fin 10)) (i j k : Fin 5)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ht : ∀ f ∈ S, ∀ l : Fin 5, (l = i ∨ l = j ∨ l = k) →
      s^2 ≤ (univ.filter (fun a => (f a).val / 2 = l.val)).card)
    (hg : ∀ f ∈ S, ∀ g ∈ S, (∀ a, (f a).val / 2 = (g a).val / 2) →
      (∀ l : Fin 5, l ≠ i → l ≠ j → l ≠ k →
        (univ.filter (fun a => (f a).val = 2*l.val+1)).card =
          (univ.filter (fun a => (g a).val = 2*l.val+1)).card) →
      ∀ l : Fin 5, (univ.filter (fun a => (f a).val = 2*l.val+1)).card =
        (univ.filter (fun a => (g a).val = 2*l.val+1)).card) :
    s^3 * S.card ≤ 10^d := by
  have h := free_many (s := s) S {i,j,k}
    (by
      intro f hf l hl
      apply ht f hf l
      simpa only [mem_insert, mem_singleton] using hl)
    (by
      intro f hf g hg' hp he
      apply hg f hf g hg' hp
      intro l hi hj hk
      exact he l (by simp [hi, hj, hk]))
  simpa [hij, hik, hjk] using h

end CumBinom

namespace CumDigits
open OMA.S_oeis_a326952
open Finset

private theorem high_first (l : List ℕ) :
    List.Pairwise (fun x y => y ≤ x) (l.mergeSort (fun a b => b ≤ a)) := by
  simpa only [decide_eq_true_eq] using
    (List.pairwise_mergeSort (le := fun a b : ℕ => decide (b ≤ a))
      (by simp only [decide_eq_true_eq]; intros; omega)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; intros; omega) l)

private theorem low_first (l : List ℕ) :
    List.Pairwise (fun x y => x ≤ y) (l.mergeSort (fun a b => a ≤ b)) := by
  simpa only [decide_eq_true_eq] using
    (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (by simp only [decide_eq_true_eq]; intros; omega)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; intros; omega) l)

private theorem thresholds (l : List ℕ) (hs : List.Pairwise (fun x y => y ≤ x) l)
    (hb : ∀ d ∈ l, d < 10) :
    9 * Nat.ofDigits 10 l + 9 =
      ∑ j ∈ range 9, 10 ^ (l.countP (fun d => decide (j < d))) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp hs
    have hx9 := hb x (List.mem_cons_self ..)
    specialize ih hl (fun d hd => hb d (List.mem_cons_of_mem _ hd))
    have hsum :
        ∑ j ∈ range 9, (10 ^ ((x :: l).countP (fun d => decide (j < d))) + 9) =
        ∑ j ∈ range 9, (10 * 10 ^ (l.countP (fun d => decide (j < d))) +
          if j < x then 9 else 0) := by
      apply sum_congr rfl
      intro j _
      by_cases h : j < x
      · simp only [List.countP_cons, decide_eq_true_eq, if_pos h, pow_succ]
        omega
      · have hz : l.countP (fun d => decide (j < d)) = 0 := by
          apply List.countP_eq_zero.mpr
          intro d hd
          have := hx d hd
          simp only [decide_eq_true_eq]
          omega
        simp [hz, h]
    have hf : (range 9).filter (fun j => j < x) = range x := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    have hif : (∑ j ∈ range 9, if j < x then 9 else 0) = x * 9 := by
      rw [← sum_filter, hf, sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
    rw [sum_add_distrib, sum_add_distrib, hif, ← mul_sum, ← ih, sum_const,
      card_range, nsmul_eq_mul] at hsum
    rw [Nat.ofDigits_cons]
    omega

theorem asc_threshold (m : ℕ) :
    9 * sortAsc m + 9 = ∑ j ∈ range 9,
      10 ^ ((Nat.digits 10 m).countP (fun d => decide (j < d))) := by
  unfold sortAsc
  rw [thresholds _ (high_first _) (fun _ hd => Nat.digits_lt_base (by decide)
    (List.mem_mergeSort.mp hd))]
  apply sum_congr rfl
  intro j _
  rw [(List.mergeSort_perm _ _).countP_eq]

private theorem zero_digits {l : List ℕ} (h : l.sum = 0) : Nat.ofDigits 10 l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.sum_cons] at h
    rw [Nat.ofDigits_cons, ih (by omega)]
    omega

theorem asc_bounds {m d : ℕ} (hm : 0 < m) (hd : m < 10^d) :
    0 < sortAsc m ∧ sortAsc m < 10^d := by
  unfold sortAsc
  constructor
  · apply lt_of_lt_of_le _ (Nat.sum_le_ofDigits _ (by decide : 1 ≤ 10))
    rw [(List.mergeSort_perm _ _).sum_eq]
    by_contra! h
    have hz := zero_digits (Nat.eq_zero_of_le_zero h)
    rw [Nat.ofDigits_digits] at hz
    omega
  · apply lt_of_lt_of_le (Nat.ofDigits_lt_base_pow_length (by decide : 1 < 10)
      (fun _ h => Nat.digits_lt_base (by decide) (List.mem_mergeSort.mp h)))
    rw [List.length_mergeSort, Nat.length_digits 10 m (by decide) hm.ne']
    exact Nat.pow_le_pow_right (by decide) (Nat.log_lt_of_lt_pow hm.ne' hd)

theorem asc_nine {m : ℕ} (h : 9 ∈ Nat.digits 10 m) :
    (¬ 2 ∣ sortAsc m) ∧ ¬ 5 ∣ sortAsc m := by
  let l := (Nat.digits 10 m).mergeSort (fun a b => b ≤ a)
  have hn : 9 ∈ l := List.mem_mergeSort.mpr h
  have hs : List.Pairwise (fun x y => y ≤ x) l := high_first _
  have hb : ∀ d ∈ l, d < 10 := fun _ hd => Nat.digits_lt_base (by decide)
    (List.mem_mergeSort.mp hd)
  change (¬ 2 ∣ Nat.ofDigits 10 l) ∧ ¬ 5 ∣ Nat.ofDigits 10 l
  generalize he : l = L at hn hs hb ⊢
  cases L with
  | nil => simp at hn
  | cons x t =>
    have hx := hb x (List.mem_cons_self ..)
    have h9 : 9 ≤ x := by
      rcases List.mem_cons.mp hn with h | h
      · omega
      · exact (List.pairwise_cons.mp hs).1 _ h
    rw [Nat.ofDigits_cons]
    omega

private theorem prime_sum (m : ℕ) (hm : Nat.Prime m) : 2 ≤ (Nat.digits 10 m).sum := by
  have hp : Nat.Prime (Nat.ofDigits 10 (Nat.digits 10 m)) := by
    rw [Nat.ofDigits_digits]
    exact hm
  generalize he : Nat.digits 10 m = l at hp ⊢
  cases l with
  | nil => exact False.elim ((by decide : ¬ Nat.Prime 0) hp)
  | cons x l =>
    rw [Nat.ofDigits_cons] at hp
    rw [List.sum_cons]
    have hx : x ≠ 0 := by
      intro hz
      rw [hz, zero_add] at hp
      have hh := hp.eq_one_or_self_of_dvd 2 ⟨5 * Nat.ofDigits 10 l, by omega⟩
      omega
    by_cases hz : l.sum = 0
    · rw [zero_digits hz, mul_zero, add_zero] at hp
      exact hp.two_le.trans (Nat.le_add_right _ _)
    omega

private theorem desc_list (l : List ℕ) (hs : List.Pairwise (fun x y => x ≤ y) l)
    (h : 2 ≤ l.sum) :
    2 * l.count 0 + 1 ≤ (Nat.ofDigits 10 l).primeFactorsList.length := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp hs
    by_cases hz : x = 0
    · subst x
      rw [List.sum_cons, zero_add] at h
      have hp := h.trans (Nat.sum_le_ofDigits l (by decide : 1 ≤ 10))
      have he := (Nat.perm_primeFactorsList_mul (by decide : 10 ≠ 0)
        (show Nat.ofDigits 10 l ≠ 0 by omega)).length_eq
      have h10 : (Nat.primeFactorsList 10).length = 2 := by
        have hh := (Nat.perm_primeFactorsList_mul (by decide : 2 ≠ 0)
          (by decide : 5 ≠ 0)).length_eq
        rw [Nat.primeFactorsList_prime (by decide : Nat.Prime 2),
          Nat.primeFactorsList_prime (by decide : Nat.Prime 5)] at hh
        exact hh
      rw [List.length_append, h10] at he
      rw [Nat.ofDigits_cons, zero_add, he, List.count_cons_self]
      specialize ih hl h
      omega
    · have h0 : 0 ∉ x :: l := by
        intro h0
        rcases List.mem_cons.mp h0 with h0 | h0
        · omega
        · have := hx 0 h0
          omega
      rw [List.count_eq_zero.mpr h0, mul_zero, zero_add]
      exact List.length_pos_of_ne_nil ((Nat.primeFactorsList_ne_nil _).mpr
        (h.trans (Nat.sum_le_ofDigits _ (by decide : 1 ≤ 10))))

theorem desc_zero (m : ℕ) (hm : Nat.Prime m) :
    2 * ((Nat.digits 10 m).count 0) + 1 ≤ bigomega (sortDesc m) := by
  have h := desc_list _ (low_first (Nat.digits 10 m))
    (by rw [(List.mergeSort_perm _ _).sum_eq]; exact prime_sum m hm)
  rw [(List.mergeSort_perm _ _).count_eq] at h
  exact h

end CumDigits

namespace CumBridge
open Finset

-- Dividing both inputs by ten reduces the fixed-width comparison by one.
private theorem digit_ext {d x y : ℕ} (hx : x < 10 ^ d) (hy : y < 10 ^ d)
    (h : ∀ i < d, x / 10 ^ i % 10 = y / 10 ^ i % 10) : x = y := by
  induction d generalizing x y with
  | zero =>
    rw [pow_zero] at hx hy
    omega
  | succ d ih =>
    have hr : x % 10 = y % 10 := by simpa using h 0 (Nat.zero_lt_succ _)
    rw [pow_succ] at hx hy
    have hq : x / 10 = y / 10 := by
      apply ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr hx)
        ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr hy)
      intro i hi
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      simpa only [Nat.pow_succ'] using h (i + 1) (Nat.succ_lt_succ hi)
    omega

theorem digit_inj (d : ℕ) :
    Set.InjOn (fun m : ℕ => fun a : Fin d =>
      (⟨m / 10 ^ a.val % 10, Nat.mod_lt _ (by decide)⟩ : Fin 10))
      (↑(range (10 ^ d)) : Set ℕ) := by
  intro x hx y hy h
  apply digit_ext (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  intro i hi
  exact congrArg Fin.val (congrFun h ⟨i, hi⟩)

private theorem list_countP (l : List ℕ) (P : ℕ → Bool) :
    ((range l.length).filter (fun i => P (l.getD i 0) = true)).card = l.countP P := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.countP_cons, ← ih, Finset.card_filter, Finset.card_filter,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]

-- Any digit predicate that is false at zero ignores the extra padding.
theorem count_pred {d m : ℕ} (hm : m < 10 ^ d) (f : Fin d → Fin 10)
    (hf : ∀ a, (f a).val = m / 10 ^ a.val % 10) (P : ℕ → Bool) (hp : P 0 = false) :
    (Nat.digits 10 m).countP P = (univ.filter (fun a : Fin d => P (f a).val = true)).card := by
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) m).mpr hm
  have ht : (range d).filter (fun i => P (m / 10 ^ i % 10) = true) =
      (range (Nat.digits 10 m).length).filter (fun i => P (m / 10 ^ i % 10) = true) := by
    apply Finset.Subset.antisymm
    · intro i hi
      obtain ⟨_, h⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h⟩
      by_contra! hi'
      have hlt := (Nat.digits_length_le_iff (by decide : 1 < 10) m).mp hi'
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, hp] at h
      contradiction
    · exact Finset.filter_subset_filter _ (Finset.range_mono hlen)
  rw [← list_countP]
  simp only [Nat.getD_digits _ _ (by decide : 2 ≤ 10)]
  rw [← ht, Finset.card_filter, Finset.card_filter]
  simp only [hf]
  exact (Fin.sum_univ_eq_sum_range (fun i => if P (m / 10 ^ i % 10) then 1 else 0) d).symm

theorem count_digit {d m : ℕ} (hm : m < 10 ^ d) (f : Fin d → Fin 10)
    (hf : ∀ a, (f a).val = m / 10 ^ a.val % 10) (j : ℕ) (hj : j ≠ 0) :
    (Nat.digits 10 m).count j = (univ.filter (fun a : Fin d => (f a).val = j)).card := by
  rw [List.count_eq_countP]
  simpa only [beq_iff_eq] using count_pred hm f hf (fun u => u == j) (by simp [Ne.symm hj])

theorem count_above {d m : ℕ} (hm : m < 10 ^ d) (f : Fin d → Fin 10)
    (hf : ∀ a, (f a).val = m / 10 ^ a.val % 10) (j : ℕ) :
    (Nat.digits 10 m).countP (fun u => decide (j < u)) =
      (univ.filter (fun a : Fin d => j < (f a).val)).card := by
  simpa only [decide_eq_true_eq] using count_pred hm f hf (fun u => decide (j < u)) (by simp)

private theorem sum_nine (F : ℕ → ℕ) :
    (∑ j ∈ range 9, F j) = (∑ i : Fin 5, F (2 * i.val)) +
      ∑ i ∈ range 4, F (2 * i + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => F (2 * i)) 5]
  norm_num [Finset.sum_range_succ]
  ac_rfl

theorem pair_split {d : ℕ} (f : Fin d → Fin 10) :
    (∑ j ∈ range 9, 10 ^ (univ.filter (fun a : Fin d => j < (f a).val)).card) =
      (∑ i : Fin 5, 10 ^ (univ.filter (fun a : Fin d => i.val < (f a).val / 2)).card *
        10 ^ (univ.filter (fun a : Fin d => (f a).val = 2 * i.val + 1)).card) +
      (∑ i ∈ range 4, 10 ^ (univ.filter (fun a : Fin d => i < (f a).val / 2)).card) := by
  rw [sum_nine (fun j => 10 ^ (univ.filter (fun a : Fin d => j < (f a).val)).card)]
  apply congrArg₂ Nat.add
  · apply Finset.sum_congr rfl
    intro i _
    rw [← pow_add]
    apply congrArg (fun n : ℕ => (10 : ℕ) ^ n)
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    split_ifs <;> omega
  · apply Finset.sum_congr rfl
    intro i _
    have hf : (univ.filter (fun a : Fin d => 2 * i + 1 < (f a).val)) =
        (univ.filter (fun a : Fin d => i < (f a).val / 2)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    rw [hf]

end CumBridge

open Finset
namespace ShortBoxes
open OMA.S_oeis_a326952

private theorem bins_close {a b K q : ℕ} (hq : 0 < q)
    (he : a * K / q = b * K / q) :
    |(a : ℤ) - (b : ℤ)| * (K : ℤ) < (q : ℤ) := by
  have step (x y : ℕ) (h : x * K / q = y * K / q) :
      (x : ℤ) * K < (y : ℤ) * K + q := by
    have u := Nat.lt_mul_div_succ (x*K) hq
    rw [h, Nat.mul_add, Nat.mul_one] at u
    have v := Nat.mul_div_le (y*K) q
    exact_mod_cast (show x * K < y * K + q by omega)
  have f := step a b he
  have g := step b a he.symm
  rw [← abs_of_nonneg (Int.natCast_nonneg K), ← abs_mul, sub_mul, abs_lt]
  constructor <;> omega

/-- Pigeonhole five (or more) powers of ten at once. All the reduced
coefficients stay nonzero as the original ones are units. -/
theorem small_weights {r K q : ℕ} (c : Fin r → ℕ) (hK : 0 < K)
    (hq : K^r < q) (hc : ∀ i, q.Coprime (c i)) :
    ∃ (t : ℕ) (w : Fin r → ℤ), ∀ i, w i ≠ 0 ∧ |w i| * (K:ℤ) < (q:ℤ) ∧
      w i ≡ (t:ℤ) * c i [ZMOD (q:ℤ)] := by
  have pq : 0 < q := lt_trans (by positivity) hq
  let f (j : Fin q) (i : Fin r) : Fin K :=
    ⟨(j.val * c i % q) * K / q, (Nat.div_lt_iff_lt_mul pq).2 (by
      rw [Nat.mul_comm K q]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ pq) hK)⟩
  obtain ⟨u,v,huv,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simpa using hq)
  obtain ⟨x,y,hxy,hf⟩ : ∃ x y : Fin q, y.val < x.val ∧ f x = f y := by
    rcases lt_or_gt_of_ne huv with h|h
    · exact ⟨v,u,h,he.symm⟩
    · exact ⟨u,v,h,he⟩
  let t := x.val - y.val
  let w (i : Fin r) : ℤ := ((x.val*c i % q : ℕ) : ℤ) - ((y.val*c i % q : ℕ) : ℤ)
  refine ⟨t,w,fun i => ?_⟩
  have hw : w i ≡ (t:ℤ) * c i [ZMOD (q:ℤ)] := by
    dsimp [w,t]
    rw [Nat.cast_sub hxy.le, sub_mul]
    exact (Int.mod_modEq _ _).sub (Int.mod_modEq _ _)
  refine ⟨?_,bins_close pq (congrArg Fin.val (congrFun hf i)),hw⟩
  intro h
  have dv := hw.dvd_iff.mp (by rw [h]; exact dvd_zero _)
  rw [← Nat.cast_mul] at dv
  have := (hc i).dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp dv)
  have := Nat.le_of_dvd (show 0 < t from Nat.sub_pos_of_lt hxy) this
  dsimp [t] at this
  omega

/-- In a short box the congruence cuts out the intersection with a
single integer hyperplane. The same weights work for every residue. -/
theorem flatten {r q h : ℕ} (hr : r ≤ 9) (hr0 : 0 < r)
    (c : Fin r → ℕ) (hq : (10^(h+1))^r < q) (hc : ∀ i, q.Coprime (c i)) :
    ∃ w : Fin r → ℤ, (∀ i, w i ≠ 0) ∧
      ∀ x y : Fin r → ℕ, (∀ i, x i ≤ h) → (∀ i, y i ≤ h) →
        (∑ i, (c i : ℤ) * 10 ^ x i) ≡ (∑ i, (c i : ℤ) * 10 ^ y i) [ZMOD (q:ℤ)] →
        ∑ i, w i * 10 ^ x i = ∑ i, w i * 10 ^ y i := by
  obtain ⟨t,w,hw⟩ := small_weights c (by positivity) hq hc
  refine ⟨w,fun i => (hw i).1,?_⟩
  have lift (a : Fin r → ℕ) :
      (∑ i, w i * 10 ^ a i) ≡ (t:ℤ) * (∑ i, (c i:ℤ) * 10 ^ a i) [ZMOD (q:ℤ)] := by
    rw [Int.modEq_iff_dvd, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun i _ => Int.modEq_iff_dvd.mp ?_)
    rw [← mul_assoc]
    exact (hw i).2.2.mul_right _
  intro x y hx hy e
  have hd := Int.modEq_iff_dvd.mp ((lift y).trans ((e.symm.mul_left (t:ℤ)).trans (lift x).symm))
  rw [← Finset.sum_sub_distrib] at hd
  have hp : 0 < (q:ℤ) := by exact_mod_cast lt_trans (by positivity) hq
  have hbound (i : Fin r) :
      |w i * 10 ^ x i - w i * 10 ^ y i| * 10 < (q:ℤ) := by
    rw [← mul_sub, abs_mul, mul_assoc]
    have xh : (10:ℤ)^x i ≤ 10^h := pow_le_pow_right₀ (by decide) (hx i)
    have yh : (10:ℤ)^y i ≤ 10^h := pow_le_pow_right₀ (by decide) (hy i)
    have hu : |(10:ℤ)^x i - 10^y i| ≤ 10^h := by
      have hx0 : (0:ℤ) ≤ 10^x i := by positivity
      have hy0 : (0:ℤ) ≤ 10^y i := by positivity
      rw [abs_le]
      constructor <;> omega
    have z := (hw i).2.1
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ] at z
    exact lt_of_le_of_lt (by gcongr) z
  have hne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0,hr0⟩,mem_univ _⟩
  have hsum := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hbound i)
  rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have lim : (r:ℤ) * q ≤ 9 * (q:ℤ) := by gcongr; exact_mod_cast hr
  have he0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_natCast]
    have hw0 := abs_sum_le_sum_abs (fun i => w i * 10 ^ x i - w i * 10 ^ y i) univ
    have hin : |∑ i, (w i * 10 ^ x i - w i * 10 ^ y i)| < (q:ℤ) := by omega
    rw [← Int.natCast_natAbs] at hin
    exact_mod_cast hin)
  rw [Finset.sum_sub_distrib] at he0
  exact sub_eq_zero.mp he0

private theorem exponent_le {w : ℤ} (hw : w ≠ 0) {x y : ℕ}
    (h : |w * 10^x| ≤ 5 * |w * 10^y|) : x ≤ y := by
  by_contra! hn
  have he : (10:ℤ)^(y+1) ≤ 10^x := pow_le_pow_right₀ (by decide) hn
  have hw' : 0 < |w| := abs_pos.mpr hw
  rw [pow_succ] at he
  simp only [abs_mul, abs_pow, abs_of_pos (show (0:ℤ) < 10 by decide)] at h
  have hm := mul_le_mul_of_nonneg_left he hw'.le
  have hp : (0:ℤ) < |w| * 10^y := by positivity
  linarith only [h,hm,hp]

private theorem five_bound (u v : Fin 5 → ℤ) (hu : Monotone (fun i => |u i|))
    (hv : Monotone (fun i => |v i|)) (h : ∑ i, u i = ∑ i, v i)
    (h1 : u 1 = v 1) (h3 : u 3 = v 3) :
    |u 4| ≤ 5 * |v 4| ∧ (u 4 = v 4 → |u 2| ≤ 5 * |v 2|) := by
  rw [Fin.sum_univ_five, Fin.sum_univ_five] at h
  have u0 : |u 0| ≤ |u 1| := hu (by decide : (0:Fin 5) ≤ 1)
  have u2 : |u 2| ≤ |u 3| := hu (by decide : (2:Fin 5) ≤ 3)
  have v0 : |v 0| ≤ |v 1| := hv (by decide : (0:Fin 5) ≤ 1)
  have v1 : |v 1| ≤ |v 2| := hv (by decide : (1:Fin 5) ≤ 2)
  have v2 : |v 2| ≤ |v 3| := hv (by decide : (2:Fin 5) ≤ 3)
  have v3 : |v 3| ≤ |v 4| := hv (by decide : (3:Fin 5) ≤ 4)
  rw [h1] at u0
  rw [h3] at u2
  constructor
  · rw [show u 4 = (v 0 - u 0) + (v 2 - u 2) + v 4 by omega]
    have ha := abs_add_le ((v 0 - u 0) + (v 2 - u 2)) (v 4)
    have hb := abs_add_le (v 0 - u 0) (v 2 - u 2)
    have hc := abs_sub (v 0) (u 0)
    have hd := abs_sub (v 2) (u 2)
    omega
  · intro h4
    rw [show u 2 = (v 0 - u 0) + v 2 by omega]
    have ha := abs_add_le (v 0 - u 0) (v 2)
    have hb := abs_sub (v 0) (u 0)
    have hx := abs_nonneg (v 2)
    omega

/-- After sorting the five terms by increasing magnitude, agreement
of the second and fourth exponents determines all five. -/
theorem two_determine (w : Fin 5 → ℤ) (hw : ∀ i, w i ≠ 0)
    (x y : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 5))
    (mx : Monotone (fun i => |w (σ i) * 10 ^ x (σ i)|))
    (my : Monotone (fun i => |w (σ i) * 10 ^ y (σ i)|))
    (he : ∑ i, w i * 10 ^ x i = ∑ i, w i * 10 ^ y i)
    (h1 : x (σ 1) = y (σ 1)) (h3 : x (σ 3) = y (σ 3)) : x = y := by
  let u := fun i => w (σ i) * 10 ^ x (σ i)
  let v := fun i => w (σ i) * 10 ^ y (σ i)
  have hu : ∑ i, u i = ∑ i, v i :=
    (Equiv.sum_comp σ fun i => w i * 10 ^ x i).trans
      (he.trans (Equiv.sum_comp σ fun i => w i * 10 ^ y i).symm)
  have e1 : u 1 = v 1 := by simp only [u,v,h1]
  have e3 : u 3 = v 3 := by simp only [u,v,h3]
  have h := five_bound u v mx my hu e1 e3
  have h' := five_bound v u my mx hu.symm e1.symm e3.symm
  have h4 : x (σ 4) = y (σ 4) :=
    le_antisymm (exponent_le (hw _) h.1) (exponent_le (hw _) h'.1)
  have e4 : u 4 = v 4 := by simp only [u,v,h4]
  have h2 : x (σ 2) = y (σ 2) :=
    le_antisymm (exponent_le (hw _) (h.2 e4)) (exponent_le (hw _) (h'.2 e4.symm))
  have e2 : u 2 = v 2 := by simp only [u,v,h2]
  rw [Fin.sum_univ_five, Fin.sum_univ_five] at hu
  have e0 : u 0 = v 0 := by omega
  have hz : |u 0| = |v 0| := congrArg (fun a : ℤ => |a|) e0
  have hn := abs_nonneg (v 0)
  have h0 : x (σ 0) = y (σ 0) :=
    le_antisymm (exponent_le (hw (σ 0)) (show |u 0| ≤ 5 * |v 0| by omega))
      (exponent_le (hw (σ 0)) (show |v 0| ≤ 5 * |u 0| by omega))
  funext a
  obtain ⟨j,rfl⟩ := σ.surjective a
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem classify {q h : ℕ} (c : Fin 5 → ℕ)
    (hq : (10^(h+1))^5 < q) (hc : ∀ i, q.Coprime (c i)) :
    ∃ key : (Fin 5 → ℕ) → Equiv.Perm (Fin 5), ∀ x y : Fin 5 → ℕ,
      (∀ i, x i ≤ h) → (∀ i, y i ≤ h) →
      (∑ i, (c i : ℤ) * 10 ^ x i) ≡ (∑ i, (c i : ℤ) * 10 ^ y i) [ZMOD (q:ℤ)] →
      key x = key y → x (key x 1) = y (key x 1) → x (key x 3) = y (key x 3) → x = y := by
  obtain ⟨w,hw,hw'⟩ := flatten (by decide) (by decide) c hq hc
  let key (x : Fin 5 → ℕ) := Tuple.sort (fun i => |w i * 10^x i|)
  have hm (x : Fin 5 → ℕ) : Monotone (fun i => |w (key x i) * 10^x (key x i)|) :=
    Tuple.monotone_sort (fun i => |w i * 10^x i|)
  refine ⟨key,fun x y hx hy e ek => two_determine w hw x y (key x) (hm x) ?_
    (hw' x y hx hy e)⟩
  rw [ek]
  exact hm y

/-- Shift arbitrary boxes down to zero. The order can depend on the box
and on the five frozen offsets, but the choice is uniform in the residue. -/
theorem charts {q h : ℕ} (hq : (10^(h+1))^5 < q) (hc : q.Coprime 10) :
    ∃ key : (Fin 5 → ℕ) → (Fin 5 → ℕ) → Equiv.Perm (Fin 5),
    ∀ a x y : Fin 5 → ℕ, (∀ i, x i / (h+1) = y i / (h+1)) →
      (∑ i, (10:ℕ)^a i * 10^x i) ≡ (∑ i, (10:ℕ)^a i * 10^y i) [MOD q] →
      key a x = key a y → x (key a x 1) = y (key a x 1) →
      x (key a x 3) = y (key a x 3) → x = y := by
  let c (b : Fin 5 → ℕ) (i : Fin 5) : ℕ := 10 ^ b i
  have C (b : Fin 5 → ℕ) := classify (c b) hq (fun i => hc.pow_right (b i))
  let K (b : Fin 5 → ℕ) := Classical.choose (C b)
  let v (a x : Fin 5 → ℕ) (i : Fin 5) := a i + (h+1) * (x i / (h+1))
  let u (x : Fin 5 → ℕ) (i : Fin 5) := x i % (h+1)
  have m (x : Fin 5 → ℕ) (i : Fin 5) : u x i ≤ h := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have val (a x : Fin 5 → ℕ) :
      (∑ i, (c (v a x) i : ℤ) * 10 ^ u x i) =
      ((∑ i, (10:ℕ)^a i * 10^x i : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [c,v,u]
    push_cast
    rw [← pow_add, Nat.add_assoc, Nat.div_add_mod, pow_add]
  refine ⟨fun a x => K (v a x) (u x),?_⟩
  intro a x y hqxy hr he e1 e3
  have hv : v a x = v a y := by funext i; simp only [v,hqxy]
  have hm : (∑ i, (c (v a x) i : ℤ) * 10 ^ u x i) ≡
      (∑ i, (c (v a x) i : ℤ) * 10 ^ u y i) [ZMOD (q:ℤ)] := by
    rw [val a x,hv,val a y]
    exact Int.natCast_modEq_iff.mpr hr
  dsimp only at he e1 e3
  rw [← hv] at he
  have eu : u x = u y := (Classical.choose_spec (C (v a x))) (u x) (u y) (m x) (m y)
    hm he (congrArg (fun z => z % (h+1)) e1) (congrArg (fun z => z % (h+1)) e3)
  funext i
  have em : x i % (h+1) = y i % (h+1) := congrFun eu i
  have ed := Nat.div_add_mod (x i) (h+1)
  rw [hqxy i,em,Nat.div_add_mod] at ed
  exact ed.symm

/-- Among d-digit words, require enough occurrences of each digit pair.
For fixed pair assignments, require only one residue for the varying
odd-threshold sum. The decay is three powers of a binomial atom. -/
theorem words {d s h B q : ℕ} (hd : d < B * (h+1))
    (hq : (10^(h+1))^5 < q) (hc : q.Coprime 10)
    (S : Finset (Fin d → Fin 10))
    (ht : ∀ f ∈ S, ∀ i : Fin 5, s^2 ≤ (univ.filter (fun a => (f a).val / 2 = i.val)).card)
    (hr : ∀ f ∈ S, ∀ g ∈ S, (∀ a, (f a).val / 2 = (g a).val / 2) →
      (∑ i : Fin 5, (10:ℕ)^(univ.filter (fun a => (f a).val / 2 > i.val)).card *
                       10^(univ.filter (fun a => (f a).val = 2*i.val+1)).card) ≡
      (∑ i : Fin 5, (10:ℕ)^(univ.filter (fun a => (g a).val / 2 > i.val)).card *
                       10^(univ.filter (fun a => (g a).val = 2*i.val+1)).card) [MOD q]) :
    s^3 * S.card ≤ 120 * B^5 * 10^d := by
  classical
  let X (f : Fin d → Fin 10) (i : Fin 5) :=
    (univ.filter (fun a => (f a).val = 2*i.val+1)).card
  let A (f : Fin d → Fin 10) (i : Fin 5) :=
    (univ.filter (fun a => (f a).val / 2 > i.val)).card
  obtain ⟨key,hkey⟩ := charts hq hc
  let box (f : Fin d → Fin 10) (i : Fin 5) : Fin B :=
    ⟨X f i / (h+1), (Nat.div_lt_iff_lt_mul (by omega)).2 (lt_of_le_of_lt
      (show X f i ≤ d by simpa using (Finset.card_filter_le (univ : Finset (Fin d))
        (fun a => (f a).val = 2*i.val+1))) hd)⟩
  let code (f : Fin d → Fin 10) := (key (A f) (X f), box f)
  have hfib (σ : Equiv.Perm (Fin 5)) (b : Fin 5 → Fin B) :
      s^3 * (S.filter fun f => code f = (σ,b)).card ≤ 10^d := by
    refine CumBinom.three_free _ (σ 0) (σ 2) (σ 4)
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (fun f hf i _ => ht f (mem_filter.mp hf).1 i) ?_
    intro f hf g hg hp he
    obtain ⟨fs,ef⟩ := mem_filter.mp hf
    obtain ⟨gs,eg⟩ := mem_filter.mp hg
    have af : A f = A g := by funext i; simp only [A,hp]
    have ee : (∑ i, (10:ℕ)^A f i * 10^X f i) ≡
        (∑ i, (10:ℕ)^A g i * 10^X g i) [MOD q] := hr f fs g gs hp
    rw [← af] at ee
    have kf : key (A f) (X f) = σ := congrArg Prod.fst ef
    have kg : key (A g) (X g) = σ := congrArg Prod.fst eg
    have bx : box f = box g := congrArg Prod.snd (ef.trans eg.symm)
    have hx : X f = X g := by
      apply hkey (A f) (X f) (X g) (fun i => congrArg Fin.val (congrFun bx i)) ee
      · rw [kf,af,kg]
      · rw [kf]
        exact he _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
          (σ.injective.ne (by decide))
      · rw [kf]
        exact he _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
          (σ.injective.ne (by decide))
    exact fun i => congrFun hx i
  let T := (univ : Finset (Equiv.Perm (Fin 5) × (Fin 5 → Fin B)))
  have htcode : Set.MapsTo code (↑S) (↑T) := fun _ _ => mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise htcode, Finset.mul_sum]
  calc
    _ ≤ ∑ _z ∈ T, 10^d :=
      Finset.sum_le_sum (fun z _ => hfib z.1 z.2)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      simp only [T,card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,
        Fintype.card_fin]
      rfl

/-- Convert the word count into a bound for high powers dividing an
ascending digit sort, without making any assumption on prime digits. -/
theorem divisible {d s h B q : ℕ} (hd : d < B * (h+1))
    (hq : (10^(h+1))^5 < q) (hc : q.Coprime 10)
    (S : Finset ℕ) (hS : ∀ m ∈ S, m < 10^d ∧
      (∀ j : ℕ, j < 10 → s^2 ≤ (Nat.digits 10 m).count j) ∧ q ∣ sortAsc m) :
    s^3 * S.card ≤ 120 * B^5 * 10^d := by
  classical
  let F (m : ℕ) (i : Fin d) : Fin 10 := ⟨m / 10^i.val % 10,Nat.mod_lt _ (by decide)⟩
  have inj : Set.InjOn F ↑S := (CumBridge.digit_inj d).mono
    (fun m hm => mem_range.mpr (hS m hm).1)
  have val (m : ℕ) (hm : m ∈ S) :
      (∑ j ∈ range 9, (10:ℕ)^(univ.filter (fun a => j < (F m a).val)).card) =
        9 * sortAsc m + 9 := by
    rw [CumDigits.asc_threshold]
    apply sum_congr rfl
    intro j _
    rw [CumBridge.count_above (hS m hm).1 (F m) (fun _ => rfl) j]
  rw [← Finset.card_image_of_injOn inj]
  apply words hd hq hc
  · intro f hf i
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hf
    have hj := (hS m hm).2.1 (2*i.val+1) (by omega)
    rw [CumBridge.count_digit (hS m hm).1 (F m) (fun _ => rfl) _ (by omega)] at hj
    refine hj.trans (Finset.card_le_card ?_)
    intro a ha
    obtain ⟨ha,eq⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,by omega⟩
  · intro f hf g hg hp
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hf
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    have eq : (9 * sortAsc m + 9) ≡ (9 * sortAsc n + 9) [MOD q] := by
      have e := (Nat.modEq_zero_iff_dvd.mpr (hS m hm).2.2).trans
        (Nat.modEq_zero_iff_dvd.mpr (hS n hn).2.2).symm
      exact (e.mul_left 9).add_right 9
    rw [← val m hm, ← val n hn, CumBridge.pair_split, CumBridge.pair_split] at eq
    refine Nat.ModEq.add_right_cancel ?_ eq
    simp only [hp]
    exact Nat.ModEq.refl _

end ShortBoxes

namespace CumOmega
open Finset OMA.S_oeis_a326952

-- Pay one factor t for each occurrence of an exceptional prime.
-- Every other prime has size at least t.
private theorem prod_cover (t : ℕ) (s : Finset ℕ) (l : List ℕ)
    (h : ∀ p ∈ l, 1 ≤ p ∧ (p ∈ s ∨ t ≤ p)) :
    t ^ l.length ≤ l.prod * t ^ (∑ p ∈ s, l.count p) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hrec := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨hp, hs⟩ := h p (by simp)
    have hu : t ≤ p * t ^ (if p ∈ s then 1 else 0) := by
      split
      · simpa using Nat.mul_le_mul_right t hp
      · rename_i hn
        simpa using hs.resolve_left hn
    have hcount : (∑ q ∈ s, (p :: l).count q) =
        (∑ q ∈ s, l.count q) + (if p ∈ s then 1 else 0) := by
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, Finset.sum_ite_eq]
    rw [List.length_cons, List.prod_cons, hcount, pow_succ, pow_add]
    exact (Nat.mul_le_mul hrec hu).trans_eq (by ac_rfl)

theorem bigomega_digits {x d : ℕ} (hx : 0 < x) (hd : x < 10 ^ d) :
    bigomega x ≤ 4 * d := by
  have hp : 2 ^ bigomega x ≤ x := by
    have h := prod_cover 2 ∅ x.primeFactorsList fun p hp =>
      ⟨(Nat.prime_of_mem_primeFactorsList hp).pos,
       Or.inr (Nat.prime_of_mem_primeFactorsList hp).two_le⟩
    simpa only [bigomega, Nat.prod_primeFactorsList hx.ne', Finset.sum_empty,
      pow_zero, mul_one] using h
  have ht : 10 ^ d ≤ 2 ^ (4 * d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) d
  exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    ((hp.trans_lt hd).trans_le ht)).le

theorem bigomega_weight {x d b : ℕ} (hx : 0 < x) (hd : x < 10 ^ d) :
    b * bigomega x < d + b * ∑ p ∈ (Icc 1 (10 ^ b)).filter Nat.Prime, x.factorization p := by
  let s := (Icc 1 (10 ^ b)).filter Nat.Prime
  have hbound : ∀ p ∈ x.primeFactorsList, 1 ≤ p ∧ (p ∈ s ∨ 10 ^ b ≤ p) := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactorsList hp
    refine ⟨h.pos, ?_⟩
    rcases le_total p (10 ^ b) with hsmall | hlarge
    · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.pos, hsmall⟩, h⟩)
    · exact .inr hlarge
  have h := prod_cover (10 ^ b) s x.primeFactorsList hbound
  simp only [Nat.prod_primeFactorsList hx.ne', Nat.primeFactorsList_count_eq,
    ← pow_mul] at h
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (10 : ℕ))).mp
  rw [pow_add]
  exact h.trans_lt (Nat.mul_lt_mul_of_pos_right hd (by positivity))

private theorem prime_power_cost {x d e p : ℕ} (hx : 0 < x) (hd : x < 10 ^ d)
    (hp : p.Prime) :
    x.factorization p ≤ (e - 1) +
      ∑ j ∈ Icc e (4 * d), if p ^ j ∣ x then 1 else 0 := by
  have hv : x.factorization p ≤ 4 * d := by
    rw [← Nat.primeFactorsList_count_eq]
    exact List.count_le_length.trans (bigomega_digits hx hd)
  have hu : (Icc e (x.factorization p)).card ≤
      ∑ j ∈ Icc e (4 * d), if p ^ j ∣ x then 1 else 0 := by
    calc
      _ = ∑ _j ∈ Icc e (x.factorization p), (1 : ℕ) := by simp
      _ = ∑ j ∈ Icc e (x.factorization p), if p ^ j ∣ x then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact (if_pos ((hp.pow_dvd_iff_le_factorization hx.ne').mpr
          (Finset.mem_Icc.mp hj).2)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hv)
  rw [Nat.card_Icc] at hu
  omega

theorem bigomega_cost_card {x d b e : ℕ} (hx : 0 < x) (hd : x < 10 ^ d) :
    b * bigomega x < d + b * ((Icc 1 (10 ^ b)).filter Nat.Prime).card * (e - 1) +
      b * ∑ p ∈ (Icc 1 (10 ^ b)).filter Nat.Prime,
        ∑ j ∈ Icc e (4 * d), if p ^ j ∣ x then 1 else 0 := by
  have h := bigomega_weight (b := b) hx hd
  apply h.trans_le
  rw [add_assoc, mul_assoc b _ (e - 1), ← mul_add]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  have hc : ((Icc 1 (10 ^ b)).filter Nat.Prime).card * (e - 1) =
      ∑ _p ∈ (Icc 1 (10 ^ b)).filter Nat.Prime, (e - 1) := by simp
  rw [hc, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p hp => prime_power_cost hx hd (Finset.mem_filter.mp hp).2

theorem bigomega_cost {x d b e : ℕ} (hx : 0 < x) (hd : x < 10 ^ d) :
    b * bigomega x ≤ d + b * 10 ^ b * (e - 1) +
      b * ∑ p ∈ (Icc 1 (10 ^ b)).filter Nat.Prime,
        ∑ j ∈ Icc e (4 * d), if p ^ j ∣ x then 1 else 0 := by
  have hc : ((Icc 1 (10 ^ b)).filter Nat.Prime).card ≤ 10 ^ b := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_filter_le (Icc 1 (10 ^ b)) Nat.Prime
  exact (bigomega_cost_card (e := e) (b := b) hx hd).le.trans
    (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b hc)) d) _)

theorem bigomega_small {x d b e : ℕ} (hx : 0 < x) (hd : x < 10 ^ d)
    (_hb : 1 ≤ b) (hn : ∀ p : ℕ, p.Prime → p ≤ 10 ^ b → ¬ p ^ e ∣ x) :
    b * bigomega x ≤ d + b * 10 ^ b * (e - 1) := by
  have h := bigomega_cost (e := e) (b := b) hx hd
  have hz : (∑ p ∈ (Icc 1 (10 ^ b)).filter Nat.Prime,
      ∑ j ∈ Icc e (4 * d), if p ^ j ∣ x then (1 : ℕ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hpr, hprime⟩ := Finset.mem_filter.mp hp
    apply Finset.sum_eq_zero
    intro j hj
    apply if_neg
    intro hjx
    exact hn p hprime (Finset.mem_Icc.mp hpr).2
      (dvd_trans (pow_dvd_pow p (Finset.mem_Icc.mp hj).1) hjx)
  rwa [hz, mul_zero, add_zero] at h

theorem high_prime_power {x d b e : ℕ} (hx : 0 < x) (hd : x < 10 ^ d)
    (hb : 1 ≤ b) (h : d + b * 10 ^ b * (e - 1) < b * bigomega x) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 10 ^ b ∧ p ^ e ∣ x := by
  by_contra! hn
  exact (Nat.not_le_of_lt h) (bigomega_small hx hd hb hn)

theorem high_prime_power_coprime {x d b e : ℕ} (hx : 0 < x) (hd : x < 10 ^ d)
    (hb : 1 ≤ b) (he : 1 ≤ e) (hc : x.Coprime 10)
    (h : d + b * 10 ^ b * (e - 1) < b * bigomega x) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 10 ^ b ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ^ e ∣ x := by
  obtain ⟨p, hp, hle, hv⟩ := high_prime_power hx hd hb h
  have hpx : p ∣ x := dvd_trans (dvd_pow_self p (by omega : e ≠ 0)) hv
  have hn : ¬ p ∣ 10 := by
    intro h10
    have h1 := Nat.dvd_gcd hpx h10
    rw [hc.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  exact ⟨p, hp, hle, fun h2 => hn (by rw [h2]; decide),
    fun h5 => hn (by rw [h5]; decide), hv⟩

end CumOmega

namespace CumRare
open Finset

private theorem decimal_blocks (f : ℕ → ℕ) (n : ℕ) :
    ∑ x ∈ range (n * 10), f x =
      ∑ m ∈ range n, ∑ r ∈ range 10, f (10 * m + r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ _ n, Nat.mul_comm n 10]

private theorem weight_sum (j : ℕ) (hj : j < 10) :
    (∑ r ∈ range 10, if r = j then (1 : ℕ) else 2) = 19 := by
  have h : (∑ r ∈ range 10, if r = j then (1 : ℕ) else 2) +
      (∑ r ∈ range 10, if r = j then (1 : ℕ) else 0) = ∑ _r ∈ range 10, (2 : ℕ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    split <;> rfl
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hj),
    Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul] at h
  omega

-- Unpadded digits give exactly one correction at the all-zero expansion.
private theorem digit_weight {d m r : ℕ} (j : ℕ) (hm : m < 10 ^ d) (hr : r < 10) :
    2 ^ (d + 1 - (Nat.digits 10 (10 * m + r)).count j) =
      (if r = j then 1 else 2) * 2 ^ (d - (Nat.digits 10 m).count j) +
      (if r = 0 then if m = 0 then if j = 0 then (2 : ℕ) ^ d else 0 else 0 else 0) := by
  by_cases hz : 10 * m + r = 0
  · have hm0 : m = 0 := by omega
    have hr0 : r = 0 := by omega
    subst m r
    by_cases hj : j = 0
    · subst j
      simp [Nat.pow_succ', two_mul]
    · simp [hj, Ne.symm hj, Nat.pow_succ']
  have bonus : (if r = 0 then if m = 0 then if j = 0 then (2 : ℕ) ^ d else 0
      else 0 else 0) = 0 := by split_ifs <;> omega
  rw [bonus, add_zero, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by decide : 0 < 10),
    Nat.div_eq_of_lt hr, add_zero, List.count_cons]
  simp only [beq_iff_eq]
  have hc : (Nat.digits 10 m).count j ≤ d :=
    List.count_le_length.trans ((Nat.digits_length_le_iff (by decide : 1 < 10) m).mpr hm)
  by_cases h : r = j
  · simp only [h, if_true, Nat.add_sub_add_right, one_mul]
  · simp only [h, if_false, add_zero]
    rw [show d + 1 - (Nat.digits 10 m).count j = d - (Nat.digits 10 m).count j + 1 by omega,
      Nat.pow_succ']

private theorem weight_succ (d j : ℕ) (hj : j < 10) :
    (∑ m ∈ range (10 ^ (d + 1)), 2 ^ (d + 1 - (Nat.digits 10 m).count j)) =
      19 * (∑ m ∈ range (10 ^ d), 2 ^ (d - (Nat.digits 10 m).count j)) +
      (if j = 0 then (2 : ℕ) ^ d else 0) := by
  rw [pow_succ, decimal_blocks]
  calc
    _ = ∑ m ∈ range (10 ^ d),
        (19 * 2 ^ (d - (Nat.digits 10 m).count j) +
          (if m = 0 then if j = 0 then 2 ^ d else 0 else 0)) := by
      apply Finset.sum_congr rfl
      intro m hm
      conv_rhs =>
        lhs
        lhs
        rw [← weight_sum j hj]
      rw [Finset.sum_mul]
      have hr := Finset.sum_ite_eq' (range 10) 0
        (fun _ => if m = 0 then if j = 0 then (2 : ℕ) ^ d else 0 else 0)
      rw [if_pos (by decide : 0 ∈ range 10)] at hr
      rw [← hr, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r hr' =>
        digit_weight j (Finset.mem_range.mp hm) (Finset.mem_range.mp hr')
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        if_pos (Finset.mem_range.mpr (by positivity : 0 < 10 ^ d))]

theorem weight_exact (d j : ℕ) (hj : j < 10) :
    17 * (∑ m ∈ range (10 ^ d), 2 ^ (d - (Nat.digits 10 m).count j)) +
      (if j = 0 then (2 : ℕ) ^ d else 0) = (if j = 0 then 18 else 17) * 19 ^ d := by
  induction d with
  | zero => by_cases h : j = 0 <;> simp [h]
  | succ d ih =>
    rw [weight_succ d j hj, pow_succ, pow_succ]
    by_cases h : j = 0
    · simp only [if_pos h] at ih ⊢
      omega
    · simp only [if_neg h] at ih ⊢
      omega

-- The strict cutoff supplies a full factor of two, paying for the
-- missing leading zeros even for numbers with far fewer than d digits.
theorem rare_digits (d z j : ℕ) (hj : j < 10) :
    ((range (10 ^ d)).filter (fun m => (Nat.digits 10 m).count j < z)).card * 2 ^ d ≤
      2 ^ z * 19 ^ d := by
  let S := (range (10 ^ d)).filter (fun m => (Nat.digits 10 m).count j < z)
  have hw : (∑ m ∈ range (10 ^ d), 2 ^ (d - (Nat.digits 10 m).count j)) ≤ 2 * 19 ^ d := by
    have h := weight_exact d j hj
    by_cases h0 : j = 0
    · simp only [if_pos h0] at h
      have h' := (Nat.le_add_right _ _).trans (le_of_eq h)
      omega
    · simp only [if_neg h0] at h
      omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = ∑ _m ∈ S, (2 : ℕ) ^ (d + 1) := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, pow_succ]
      change 2 * (S.card * 2 ^ d) = _
      ac_rfl
    _ ≤ ∑ m ∈ S, 2 ^ z * 2 ^ (d - (Nat.digits 10 m).count j) := by
      apply Finset.sum_le_sum
      intro m hm
      have hz := (Finset.mem_filter.mp hm).2
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ m ∈ range (10 ^ d), 2 ^ z * 2 ^ (d - (Nat.digits 10 m).count j) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ 2 ^ z * (2 * 19 ^ d) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ hw
    _ = 2 * (2 ^ z * 19 ^ d) := by ac_rfl

private theorem list_count (l : List ℕ) (j : ℕ) :
    ((range l.length).filter (fun i => l.getD i 0 = j)).card = l.count j := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.count_cons, ← ih, Finset.card_filter, Finset.card_filter,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, beq_iff_eq]

private theorem count_by_position (m j : ℕ) :
    ((range (Nat.digits 10 m).length).filter (fun i => m / 10 ^ i % 10 = j)).card =
      (Nat.digits 10 m).count j := by
  simpa only [Nat.getD_digits _ _ (by decide : 2 ≤ 10)] using
    list_count (Nat.digits 10 m) j

theorem count_eq {d m : ℕ} (j : ℕ) (hlo : 10 ^ (d - 1) ≤ m) (hhi : m < 10 ^ d) :
    ((range d).filter (fun i => m / 10 ^ i % 10 = j)).card =
      (Nat.digits 10 m).count j := by
  have hl := (Nat.lt_digits_length_iff (by decide : 1 < 10) m).mpr hlo
  have hu := (Nat.digits_length_le_iff (by decide : 1 < 10) m).mpr hhi
  rw [show d = (Nat.digits 10 m).length by omega]
  exact count_by_position m j

theorem rare_padded (d z j : ℕ) (hj : j < 10) :
    ((range (10 ^ d)).filter (fun m =>
      ((range d).filter (fun i => m / 10 ^ i % 10 = j)).card < z)).card * 2 ^ d ≤
      2 ^ z * 19 ^ d := by
  apply le_trans _ (rare_digits d z j hj)
  apply Nat.mul_le_mul_right
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨hr, ?_⟩
  rw [← count_by_position m j]
  have hu := (Nat.digits_length_le_iff (by decide : 1 < 10) m).mpr (Finset.mem_range.mp hr)
  exact lt_of_le_of_lt (Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono hu))) hc

end CumRare

namespace CumDensity

theorem decimal_window {n : ℕ} (hn : 0 < n) :
    ∃ d : ℕ, 0 < d ∧ 10^(d-1) ≤ Nat.nth Nat.Prime (n-1) ∧
      Nat.nth Nat.Prime (n-1) < 10^d := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one]
  exact ⟨Nat.log 10 (Nat.nth Nat.Prime j) + 1, Nat.succ_pos _,
    Nat.pow_log_le_self 10 (Nat.prime_nth_prime j).ne_zero,
    Nat.lt_pow_succ_log_self (by decide) _⟩

theorem decimal_lower_strong {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hl : 10^(d-1) ≤ Nat.nth Nat.Prime (n-1))
    (hu : Nat.nth Nat.Prime (n-1) < 10^d) : 10^d ≤ 80*d*n := by
  let p := Nat.nth Nat.Prime (n-1)
  have hpi : Nat.primeCounting p = n := by
    exact (Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime (n-1)).trans
      (Nat.sub_add_cancel hn)
  have hp : 1 < p := (Nat.prime_nth_prime (n-1)).one_lt
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcheb := (div_le_iff₀ hlogp).mp (Chebyshev.pi_ge p)
  rw [hpi] at hcheb
  have hup : p+1 ≤ 2^(4*d) := by
    rw [pow_mul]
    exact (show p+1 ≤ 10^d from hu).trans (Nat.pow_le_pow_left (by decide) d)
  have hplus : Real.log ((p : ℝ)+1) ≤ ((4*d : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hup)
  have hsmall : Real.log p ≤ ((4*d : ℕ) : ℝ) * Real.log 2 :=
    (Real.log_le_log (by positivity) (show (p : ℝ) ≤ p+1 by linarith)).trans hplus
  have hpbound : (p : ℝ) * Real.log 2 ≤
      ((n : ℝ)+1) * ((4*d : ℕ) : ℝ) * Real.log 2 := by
    calc
      _ ≤ (n : ℝ) * Real.log p + Real.log ((p : ℝ)+1) := by linarith
      _ ≤ (n : ℝ) * (((4*d : ℕ) : ℝ) * Real.log 2) +
            ((4*d : ℕ) : ℝ) * Real.log 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg n)) hplus
      _ = _ := by ring
  have hnat : p ≤ (n+1) * (4*d) := by
    exact_mod_cast (le_of_mul_le_mul_right hpbound hlog2)
  calc
    10^d = 10^(d-1+1) := by rw [Nat.sub_add_cancel hd]
    _ = 10^(d-1)*10 := pow_succ _ _
    _ ≤ p * 10 := Nat.mul_le_mul_right 10 hl
    _ ≤ (2*n) * (4*d) * 10 := Nat.mul_le_mul_right 10
      (hnat.trans (Nat.mul_le_mul_right _ (by omega)))
    _ = 80*d*n := by ring

theorem decimal_lower {d n : ℕ} (hd : 3 ≤ d) (hn : 0 < n)
    (hl : 10^(d-1) ≤ Nat.nth Nat.Prime (n-1))
    (hu : Nat.nth Nat.Prime (n-1) < 10^d) : 10^d ≤ 1000*d*n := by
  exact (decimal_lower_strong (by omega) hn hl hu).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end CumDensity


namespace CumBudget

private lemma linear_pow {n : ℕ} (hn : 100 ≤ n) :
    2000000000 * n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [pow_succ]
    omega

/-- One spare factor of two per sixteen digits absorbs both the linear
    factor and the power from the square-root parameter. -/
private lemma block_pow (d : ℕ) : 2^(d/16) * 19^d ≤ 20^d := by
  have h (t r : ℕ) : 2^t * 19^(16*t+r) ≤ 20^(16*t+r) := by
    rw [pow_add, pow_add (20 : ℕ), pow_mul, pow_mul (20 : ℕ), ← Nat.mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2*19^16 ≤ (20:ℕ)^16) _)
      (Nat.pow_le_pow_left (by decide : 19 ≤ (20:ℕ)) _)
  have hd := h (d/16) (d%16)
  rw [Nat.div_add_mod] at hd
  exact hd

private lemma exponential {d s : ℕ} (hd : 10000 ≤ d) (hs : s^2 ≤ d/20) :
    1000000*d*10*2^(s^2)*19^d ≤ 10^d*2^d := by
  have small : 1000000*d*10 ≤ 2^(d/100) :=
    le_trans (by omega : 1000000*d*10 ≤ 2000000000*(d/100))
      (linear_pow (by omega))
  have step : 1000000*d*10*2^(s^2) ≤ 2^(d/16) := by
    refine (Nat.mul_le_mul_right _ small).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← mul_pow]
  exact (Nat.mul_le_mul_right _ step).trans (block_pow d)

private lemma size {d s : ℕ} (hs : 10^152 ≤ s) (hd : d ≤ 25*s^2) :
    1000000*d*10^20*120*(2*10^24)^5 ≤ s^3 := by
  have h : 1000000*25*10^20*120*(2*10^24)^5 ≤ s :=
    le_trans (by decide) hs
  calc
    1000000*d*10^20*120*(2*10^24)^5 =
        1000000*10^20*120*(2*10^24)^5 * d := by ring
    _ ≤ 1000000*10^20*120*(2*10^24)^5 * (25*s^2) :=
      Nat.mul_le_mul_left _ hd
    _ = 1000000*25*10^20*120*(2*10^24)^5 * s^2 := by ring
    _ ≤ s*s^2 := Nat.mul_le_mul_right _ h
    _ = s^3 := by ring

theorem obtain_parameters {d : ℕ} (hd : 10^350 ≤ d) :
    ∃ s w : ℕ, 0 < s ∧ 0 < w ∧ d < (2*10^24)*w ∧ 25*s^2 ≥ d ∧
      20*10^20*(20*w-1) ≤ d/20 ∧ (10^w)^5 < 2^(20*w) ∧
      1000000*d*10*2^(s^2)*19^d ≤ 10^d*2^d ∧
      1000000*d*10^20*120*(2*10^24)^5 ≤ s^3 := by
  let s := Nat.sqrt (d/20)
  let w := d/10^24
  have hs : 10^152 ≤ s := by
    apply Nat.le_sqrt'.mpr
    omega
  have hs' : d ≤ 25*s^2 := by
    have upper : d/20 ≤ s*s+s+s := Nat.sqrt_le_add (d/20)
    have div : 20*s ≤ s*s := Nat.mul_le_mul_right _ (by omega)
    rw [pow_two]
    omega
  have hw : 0 < w := by unfold w; omega
  refine ⟨s,w,by omega,hw,?_,hs',?_,?_,exponential (by omega) (Nat.sqrt_le' _),size hs hs'⟩
  · unfold w
    omega
  · unfold w
    omega
  · rw [← pow_mul, Nat.mul_comm w 5, pow_mul, pow_mul (2:ℕ)]
    exact Nat.pow_lt_pow_left (by decide : (10:ℕ)^5 < 2^20) hw.ne'

end CumBudget

namespace CumBad
open OMA.S_oeis_a326952
open Finset

private theorem weighted_union (J : Finset ℕ) (A : ℕ → Finset ℕ) (u v : ℕ)
    (h : ∀ j ∈ J, u * (A j).card ≤ v) :
    u * (J.biUnion A).card ≤ J.card * v := by
  calc
    _ ≤ u * ∑ j ∈ J, (A j).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ j ∈ J, u * (A j).card := Finset.mul_sum ..
    _ ≤ ∑ _ ∈ J, v := Finset.sum_le_sum h
    _ = _ := by rw [sum_const, Nat.nsmul_eq_mul]

theorem exceptional {d n s w : ℕ} (hd : 0 < d) (hs : 0 < s) (hw : 0 < w)
    (hn : 10^d ≤ 1000*d*n)
    (hrare : 1000000*d*10*2^(s^2)*19^d ≤ 10^d*2^d)
    (hbig : 1000000*d*10^20*120*(2*10^24)^5 ≤ s^3)
    (hc : ∀ p : ℕ, p.Prime → p ≤ 10^20 → p ≠ 2 → p ≠ 5 → ∀ S : Finset ℕ,
      (∀ m ∈ S, m < 10^d ∧ (∀ j : ℕ, j < 10 → s^2 ≤ (Nat.digits 10 m).count j) ∧
        p^(20*w) ∣ sortAsc m) → s^3 * S.card ≤ 120 * (2*10^24)^5 * 10^d) :
    ∃ B : Finset ℕ, 200*B.card ≤ n ∧ ∀ m : ℕ, m < 10^d → m ∉ B →
      (∀ j : ℕ, j < 10 → s^2 ≤ (Nat.digits 10 m).count j) ∧
      (∀ p : ℕ, p.Prime → p ≤ 10^20 → p ≠ 2 → p ≠ 5 → ¬ p^(20*w) ∣ sortAsc m) := by
  classical
  let R (j : ℕ) := (range (10^d)).filter (fun m => (Nat.digits 10 m).count j < s^2)
  let A := (range 10).biUnion R
  have hA : 1000000*d*A.card ≤ 10^d := by
    have hh := weighted_union (range 10) R (2^d) (2^(s^2)*19^d) (by
      intro j hj
      rw [mul_comm]
      exact CumRare.rare_digits d (s^2) j (mem_range.mp hj))
    rw [card_range] at hh
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^d by positivity)
    calc
      _ = 1000000*d*(2^d*A.card) := by ac_rfl
      _ ≤ 1000000*d*(10*(2^(s^2)*19^d)) := Nat.mul_le_mul_left _ hh
      _ = 1000000*d*10*2^(s^2)*19^d := by ac_rfl
      _ ≤ _ := hrare
  generalize (10 : ℕ)^20 = K at hbig hc ⊢
  let P := (Icc 1 (K)).filter (fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ p ≠ 5)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  let H (p : ℕ) := (range (10^d)).filter (fun m =>
    (∀ j : ℕ, j < 10 → s^2 ≤ (Nat.digits 10 m).count j) ∧ p^(20*(v+1)) ∣ sortAsc m)
  let B := P.biUnion H
  have hB : 1000000*d*B.card ≤ 10^d := by
    have hP : P.card ≤ K := by
      exact (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc]; omega)
    have hh := weighted_union P H (s^3) (120*(2*10^24)^5*10^d) (by
      intro p hp
      obtain ⟨hp', hpr, hp2, hp5⟩ := mem_filter.mp hp
      apply hc p hpr (mem_Icc.mp hp').2 hp2 hp5
      intro m hm
      obtain ⟨hm', hm''⟩ := mem_filter.mp hm
      exact ⟨mem_range.mp hm', hm''⟩)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < s^3 by positivity)
    calc
      _ = 1000000*d*(s^3*B.card) := Nat.mul_left_comm _ _ _
      _ ≤ 1000000*d*(K*(120*(2*10^24)^5*10^d)) :=
        Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul_right _ hP))
      _ = (1000000*d*K*120*(2*10^24)^5)*10^d := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hbig
  have scale (x : ℕ) (hx : 1000000*d*x ≤ 10^d) : 1000*x ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000*d by positivity)
    calc
      _ = 1000000*d*x := by ring
      _ ≤ _ := hx.trans hn
  refine ⟨A ∪ B, ?_, ?_⟩
  · have h₁ := scale _ hA
    have h₂ := scale _ hB
    have h₃ := card_union_le A B
    omega
  · intro m hm hout
    have hfreq : ∀ j : ℕ, j < 10 → s^2 ≤ (Nat.digits 10 m).count j := by
      intro j hj
      by_contra! hlt
      exact hout (mem_union.mpr (Or.inl (mem_biUnion.mpr
        ⟨j, mem_range.mpr hj, mem_filter.mpr ⟨mem_range.mpr hm, hlt⟩⟩)))
    refine ⟨hfreq, ?_⟩
    intro p hp hle hp2 hp5 hdiv
    have hpP : p ∈ P :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, hle⟩, hp, hp2, hp5⟩
    exact hout (mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨p, hpP, mem_filter.mpr ⟨mem_range.mpr hm, hfreq, hdiv⟩⟩)))

end CumBad

namespace CumTotals
open Finset OMA.S_oeis_a326952

-- All nonexceptional inputs have at least s² zeros and a final 9
-- after ascending sort. The latter excludes the primes 2 and 5.
private theorem good_term {m d s w : ℕ} (hp : m.Prime) (hm : m < 10 ^ d)
    (hs : 0 < s) (hw : 0 < w) (hsd : 25 * s ^ 2 ≥ d)
    (hwd : 20 * 10 ^ 20 * (20 * w - 1) ≤ d / 20)
    (hfreq : ∀ j : ℕ, j < 10 → s ^ 2 ≤ (Nat.digits 10 m).count j)
    (hpow : ∀ p : ℕ, p.Prime → p ≤ 10 ^ 20 → p ≠ 2 → p ≠ 5 →
      ¬ p ^ (20 * w) ∣ sortAsc m) :
    400 * bigomega (sortAsc m) + 10 * d ≤ 400 * bigomega (sortDesc m) := by
  obtain ⟨ha, hu⟩ := CumDigits.asc_bounds hp.pos hm
  have h9 : 9 ∈ Nat.digits 10 m :=
    List.count_pos_iff.mp (lt_of_lt_of_le (pow_pos hs 2) (hfreq 9 (by decide)))
  obtain ⟨hn2, hn5⟩ := CumDigits.asc_nine h9
  have hsmall : ∀ p : ℕ, p.Prime → p ≤ 10 ^ 20 → ¬ p ^ (20 * w) ∣ sortAsc m := by
    intro p hprime hle hdv
    have hu' := dvd_trans (dvd_pow_self p (by omega : 20 * w ≠ 0)) hdv
    exact hpow p hprime hle (fun e => hn2 (e ▸ hu')) (fun e => hn5 (e ▸ hu')) hdv
  have hupper := (CumOmega.bigomega_small ha hu (by decide : 1 ≤ 20) hsmall).trans
    (Nat.add_le_add_left hwd d)
  have hlower := CumDigits.desc_zero m hp
  have hzero := hfreq 0 (by decide)
  omega

theorem sum_bound {d n s w : ℕ} (hd : 0 < d) (hn : 0 < n) (hs : 0 < s) (hw : 0 < w)
    (hsd : 25 * s ^ 2 ≥ d) (hwd : 20 * 10 ^ 20 * (20 * w - 1) ≤ d / 20)
    (hu : Nat.nth Nat.Prime (n - 1) < 10 ^ d) (B : Finset ℕ) (hb : 200 * B.card ≤ n)
    (bad : ∀ m : ℕ, m < 10 ^ d → m ∉ B →
      (∀ j : ℕ, j < 10 → s ^ 2 ≤ (Nat.digits 10 m).count j) ∧
      (∀ p : ℕ, p.Prime → p ≤ 10 ^ 20 → p ≠ 2 → p ≠ 5 →
        ¬ p ^ (20 * w) ∣ sortAsc m)) :
    ∑ k ∈ Icc 1 n, A326952 k ≤ ∑ k ∈ Icc 1 n, A326953 k := by
  let P := fun k : ℕ => Nat.nth Nat.Prime (k - 1)
  let I := Icc 1 n
  let E := I.filter (fun k => P k ∈ B)
  have hcard : I.card = n := by simp [I, Nat.card_Icc]
  have hi : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hE : E.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn P
    · exact fun _ hk => (Finset.mem_filter.mp hk).2
    · intro i hi' k hk heq
      have ha := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi').1).1
      have hb' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
      have eq : i - 1 = k - 1 := hi.injective heq
      omega
  have hterm : ∀ k ∈ I, 400 * A326952 k + 10 * d ≤
      400 * A326953 k + (if P k ∈ B then 1610 * d else 0) := by
    intro k hk
    have hp : (P k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hm : P k < 10 ^ d :=
      (hi.monotone (Nat.sub_le_sub_right (Finset.mem_Icc.mp hk).2 1)).trans_lt hu
    change 400 * bigomega (sortAsc (P k)) + 10 * d ≤
      400 * bigomega (sortDesc (P k)) + _
    by_cases h : P k ∈ B
    · rw [if_pos h]
      obtain ⟨hpos, hlt⟩ := CumDigits.asc_bounds hp.pos hm
      have hbad := CumOmega.bigomega_digits hpos hlt
      omega
    · rw [if_neg h, add_zero]
      obtain ⟨hfreq, hpow⟩ := bad (P k) hm h
      exact good_term hp hm hs hw hsd hwd hfreq hpow
  have hsum := Finset.sum_le_sum hterm
  have he : (∑ k ∈ I, if P k ∈ B then 1610 * d else 0) = E.card * (1610 * d) := by
    rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, he, Finset.sum_const,
    Nat.nsmul_eq_mul, hcard, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hgap : E.card * (1610 * d) < n * (10 * d) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hd
  change ∑ k ∈ I, A326952 k ≤ ∑ k ∈ I, A326953 k
  omega

end CumTotals

open OMA.S_oeis_a326952

/-- The exceptional population bound lemma is uniform in the last prime.
All comparisons are of finite sums with explicit constants. -/
theorem long_prefix {n d : ℕ} (hn : 0 < n)
    (hl : 10^(d-1) ≤ Nat.nth Nat.Prime (n-1))
    (hu : Nat.nth Nat.Prime (n-1) < 10^d) (hd : 10^350 ≤ d) :
    ∑ k ∈ Finset.Icc 1 n, A326952 k ≤ ∑ k ∈ Finset.Icc 1 n, A326953 k := by
  obtain ⟨s,w,hs,hw,hdw,hsd,hwd,hwq,hr,hb⟩ := CumBudget.obtain_parameters hd
  have lower := CumDensity.decimal_lower (by omega) hn hl hu
  suffices h : ∃ B : Finset ℕ, 200*B.card ≤ n ∧
      ∀ m : ℕ, m < 10^d → m ∉ B →
        (∀ j : ℕ, j < 10 → s^2 ≤ (Nat.digits 10 m).count j) ∧
        (∀ p : ℕ, p.Prime → p ≤ 10^20 → p ≠ 2 → p ≠ 5 → ¬ p^(20*w) ∣ sortAsc m) by
    obtain ⟨B,hB,hgood⟩ := h
    exact CumTotals.sum_bound (by omega) hn hs hw hsd hwd hu B hB hgood
  apply CumBad.exceptional (by omega) hs hw lower hr hb
  intro p hp _ hp2 hp5 S hS
  have hcop : p.Coprime 10 := by
    rw [hp.coprime_iff_not_dvd, show (10:ℕ) = 2*5 by decide, hp.dvd_mul]
    rintro (h|h)
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp h)
    · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h)
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  exact ShortBoxes.divisible hdw (hwq.trans_le (Nat.pow_le_pow_left hp.two_le _))
    (hcop.pow_left _) S hS

namespace CumSmall
open OMA.S_oeis_a326952

/-- Sweep the integers below 542, checking the two running totals whenever
a prime is encountered. The nth-prime identification uses the count identity
also used in the earlier A326952.R1.H1 proof. -/
theorem small : ∀ n : ℕ, 9 ≤ n → n ≤ 100 →
    ∑ k ∈ Finset.Icc 1 n, A326952 k ≤ ∑ k ∈ Finset.Icc 1 n, A326953 k := by
  let f (p : ℕ) := bigomega (Nat.ofDigits 10 ((Nat.digits 10 p).insertionSort (· ≥ ·)))
  let g (p : ℕ) := bigomega (Nat.ofDigits 10 ((Nat.digits 10 p).insertionSort (· ≤ ·)))
  let step (z : ℕ × ℕ × ℕ × Bool) (p : ℕ) :=
    if p.Prime then
      let a := z.2.1 + f p
      let b := z.2.2.1 + g p
      (z.1+1, a, b, z.2.2.2 && decide (a ≤ b))
    else z
  let run (m : ℕ) := (List.range m).foldl step (0,0,0,true)
  let A (n : ℕ) := ∑ k ∈ Finset.Icc 1 n, A326952 k
  let B (n : ℕ) := ∑ k ∈ Finset.Icc 1 n, A326953 k
  have inv (m : ℕ) :
      ∃ ok : Bool, run m = (Nat.count Nat.Prime m, A (Nat.count Nat.Prime m),
        B (Nat.count Nat.Prime m), ok) ∧
        (ok = true → ∀ n ≤ Nat.count Nat.Prime m, A n ≤ B n) := by
    induction m with
    | zero =>
      refine ⟨true, ?_, ?_⟩
      · simp [run, A, B]
      · intro _ n hn
        simp at hn
        simp [hn, A, B]
    | succ p ih =>
      obtain ⟨ok, eq, h⟩ := ih
      have rs : run (p+1) = step (run p) p := by
        simp [run, List.range_succ, List.foldl_append]
      rw [rs, eq, Nat.count_succ]
      by_cases hp : p.Prime
      · have ae : A (Nat.count Nat.Prime p + 1) = A (Nat.count Nat.Prime p) + f p := by
          unfold A
          rw [Finset.sum_Icc_succ_top (by omega)]
          unfold A326952 f sortAsc
          rw [Nat.add_sub_cancel, Nat.nth_count hp, List.mergeSort_eq_insertionSort (· ≥ ·)]
        have be : B (Nat.count Nat.Prime p + 1) = B (Nat.count Nat.Prime p) + g p := by
          unfold B
          rw [Finset.sum_Icc_succ_top (by omega)]
          unfold A326953 g sortDesc
          rw [Nat.add_sub_cancel, Nat.nth_count hp, List.mergeSort_eq_insertionSort (· ≤ ·)]
        simp only [if_pos hp]
        refine ⟨ok && decide (A (Nat.count Nat.Prime p+1) ≤ B (Nat.count Nat.Prime p+1)), ?_, ?_⟩
        · simp only [step, if_pos hp, ae, be]
        · simp only [Bool.and_eq_true, decide_eq_true_eq]
          intro good n hn
          rcases Nat.eq_or_lt_of_le hn with eqn | hlt
          · exact eqn ▸ good.2
          · exact h good.1 n (by omega)
      · exact ⟨ok, by simp [step, hp], by simpa [hp] using h⟩
  have finish (m : ℕ) (checked : (run m).1 = 100 ∧ (run m).2.2.2 = true) :
      ∀ n ≤ 100, A n ≤ B n := by
    obtain ⟨ok, hr, hs⟩ := inv m
    rw [hr] at checked
    change Nat.count Nat.Prime m = 100 ∧ ok = true at checked
    intro n hn
    apply hs checked.2 n
    rw [checked.1]
    exact hn
  have checked : (run 542).1 = 100 ∧ (run 542).2.2.2 = true := by
    unfold run step g f
    decide +kernel
  exact fun n _ hn => finish 542 checked n hn

end CumSmall

/-- The lower finite range, up to the proposed sharper paper cutoff.
The upper limit counts decimal digits of the last prime. -/
def H1 : Prop :=
  ∀ n d : ℕ, 101 ≤ n → 0 < d → 10^(d-1) ≤ Nat.nth Nat.Prime (n-1) →
    Nat.nth Nat.Prime (n-1) < 10^d → d < 200000000 →
    ∑ k ∈ Finset.Icc 1 n, A326952 k ≤ ∑ k ∈ Finset.Icc 1 n, A326953 k

/-- Lower the verified digit cutoff to 200 million. This range is
separated out because a sharper count can use all nine thresholds. -/
def H2 : Prop :=
  ∀ n d : ℕ, 101 ≤ n → 200000000 ≤ d → d < 10^350 →
    10^(d-1) ≤ Nat.nth Nat.Prime (n-1) → Nat.nth Nat.Prime (n-1) < 10^d →
    ∑ k ∈ Finset.Icc 1 n, A326952 k ≤ ∑ k ∈ Finset.Icc 1 n, A326953 k

theorem main : H1 → H2 → OMA.R_oeis_a326952_R1.H2 := by
  intro low middle n hn
  by_cases init : n ≤ 100
  · exact CumSmall.small n hn init
  have hn' : 101 ≤ n := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨d,hd,hl,hu⟩ := CumDensity.decimal_window hn0
  by_cases hlarge : 10^350 ≤ d
  · exact long_prefix hn0 hl hu hlarge
  rcases lt_or_ge d 200000000 with h|h
  · exact low n d hn' hd hl hu h
  · exact middle n d hn' h (lt_of_not_ge hlarge) hl hu

end OMA.R_oeis_a326952_R1_H2_R1
