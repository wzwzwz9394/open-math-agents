import OMAReductions.R_mo_301662_R1_H1_R1

-- Step mo-301662.R1.H1.R1.H1: hypothesis H1 of reduction mo-301662.R1.H1.R1
-- Credit: @csjune
-- H1 := ∀ d v : ℕ, d ≤ 300 → 2 ≤ d → 2 ≤ v →
--   Nat.primeCounting ((d * v) ^ 2) ≠ Nat.primeCounting (d ^ 2) * v ^ 2

open Finset Real ArithmeticFunction

namespace OMA.R_mo_301662_R1_H1_R1_Proof

/-! ### Part 1: Verified GMP bitmask prime sieve up to 90000 -/

private def primes300 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
   269, 271, 277, 281, 283, 293]

private lemma primes300_prime : ∀ p ∈ primes300, Nat.Prime p := by
  decide +kernel

private lemma prime_mem_primes300 : ∀ p : ℕ, p ≤ 300 → Nat.Prime p → p ∈ primes300 := by
  have h : ∀ p : Fin 301, Nat.Prime p.val → p.val ∈ primes300 := by decide +kernel
  intro p hp hpr
  exact h ⟨p, by omega⟩ hpr

private def multiplesMask (p m : ℕ) : ℕ :=
  (2 ^ ((m + 1) * p) - 2 ^ (2 * p)) / (2 ^ p - 1)

private lemma multiplesMask_one (p : ℕ) : multiplesMask p 1 = 0 := by
  simp [multiplesMask]

private lemma multiplesMask_succ (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    multiplesMask p (m + 1) = multiplesMask p m + 2 ^ ((m + 1) * p) := by
  unfold multiplesMask
  have h2p : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp
  have hD : 0 < 2 ^ p - 1 := by omega
  have hle : 2 ^ (2 * p) ≤ 2 ^ ((m + 1) * p) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right p (by omega))
  have hnum : 2 ^ ((m + 1 + 1) * p) - 2 ^ (2 * p) =
      (2 ^ ((m + 1) * p) - 2 ^ (2 * p)) + 2 ^ ((m + 1) * p) * (2 ^ p - 1) := by
    have hpow : 2 ^ ((m + 1 + 1) * p) = 2 ^ ((m + 1) * p) * 2 ^ p := by
      rw [← Nat.pow_add]
      congr 1
      ring
    have hmul : 2 ^ ((m + 1) * p) * (2 ^ p - 1) =
        2 ^ ((m + 1) * p) * 2 ^ p - 2 ^ ((m + 1) * p) := by
      rw [Nat.mul_sub, mul_one]
    have hle2 : 2 ^ ((m + 1) * p) ≤ 2 ^ ((m + 1) * p) * 2 ^ p :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hnum, Nat.add_mul_div_right _ _ hD]

private lemma multiplesMask_lt (p m : ℕ) (_hp : 1 ≤ p) (hm : 1 ≤ m) :
    multiplesMask p m < 2 ^ ((m + 1) * p) := by
  unfold multiplesMask
  have h1 : (2 ^ ((m + 1) * p) - 2 ^ (2 * p)) / (2 ^ p - 1) ≤
      2 ^ ((m + 1) * p) - 2 ^ (2 * p) := Nat.div_le_self _ _
  have hpos : 0 < 2 ^ (2 * p) := Nat.pow_pos (by omega)
  have hle : 2 ^ (2 * p) ≤ 2 ^ ((m + 1) * p) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right p (by omega))
  omega

private lemma testBit_add_two_pow {a N k : ℕ} (ha : a < 2 ^ N) :
    (a + 2 ^ N).testBit k = (a.testBit k || decide (k = N)) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod]
  rcases lt_trichotomy k N with hlt | rfl | hgt
  · have hne : k ≠ N := ne_of_lt hlt
    have hpow : 2 ^ N = 2 ^ k * 2 ^ (N - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
    have hev : 2 ^ (N - k) = 2 * 2 ^ (N - k - 1) := by
      have : N - k = (N - k - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ, mul_comm]
    have hdiv : (a + 2 ^ N) / 2 ^ k = a / 2 ^ k + 2 * 2 ^ (N - k - 1) := by
      rw [hpow, hev, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega))]
    rw [hdiv, Nat.add_mul_mod_self_left]
    simp [hne]
  · have hdiv : (a + 2 ^ k) / 2 ^ k = 1 := by
      rw [Nat.add_div_right _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt ha]
    rw [hdiv]
    simp
  · have hne : k ≠ N := ne_of_gt hgt
    have hle : 2 ^ (N + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt1 : a + 2 ^ N < 2 ^ k := by
      have : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [Nat.pow_succ]; omega
      omega
    have hlt2 : a < 2 ^ k := by omega
    rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]
    simp [hne]

private lemma testBit_multiplesMask (p m k : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    (multiplesMask p m).testBit k = true ↔ ∃ j, 2 ≤ j ∧ j ≤ m ∧ k = j * p := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [multiplesMask_one]
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j hj1 hj2
      omega
    | succ m' =>
      have hm' : 1 ≤ m' + 1 := by omega
      rw [multiplesMask_succ p (m' + 1) hp hm',
        testBit_add_two_pow (multiplesMask_lt p (m' + 1) hp hm'),
        Bool.or_eq_true, ih hm', decide_eq_true_eq]
      constructor
      · rintro (⟨j, hj1, hj2, rfl⟩ | rfl)
        · exact ⟨j, hj1, by omega, rfl⟩
        · exact ⟨m' + 2, by omega, le_rfl, rfl⟩
      · rintro ⟨j, hj1, hj2, rfl⟩
        by_cases hjeq : j = m' + 2
        · right; subst hjeq; rfl
        · left; exact ⟨j, hj1, by omega, rfl⟩

private def compMask : ℕ :=
  primes300.foldl (fun acc p => acc ||| multiplesMask p (90000 / p)) 0

private lemma testBit_foldl_lor (l : List ℕ) (init k : ℕ) :
    (l.foldl (fun acc p => acc ||| multiplesMask p (90000 / p)) init).testBit k = true ↔
      init.testBit k = true ∨ ∃ p ∈ l, (multiplesMask p (90000 / p)).testBit k = true := by
  induction l generalizing init with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_lor, Bool.or_eq_true, List.mem_cons,
      exists_eq_or_imp]
    tauto

private lemma testBit_compMask_eq_true_iff (k : ℕ) :
    compMask.testBit k = true ↔
      ∃ p ∈ primes300, ∃ j, 2 ≤ j ∧ j ≤ 90000 / p ∧ k = j * p := by
  unfold compMask
  rw [testBit_foldl_lor]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨p, hp, htb⟩
    have hpr := primes300_prime p hp
    have hp1 : 1 ≤ p := hpr.one_le
    have hp300 : p ≤ 300 := by
      have : ∀ q ∈ primes300, q ≤ 300 := by decide
      exact this p hp
    have hm1 : 1 ≤ 90000 / p := Nat.div_pos (by omega) hpr.pos
    exact ⟨p, hp, (testBit_multiplesMask p (90000 / p) k hp1 hm1).mp htb⟩
  · rintro ⟨p, hp, j, hj1, hj2, rfl⟩
    have hpr := primes300_prime p hp
    have hp1 : 1 ≤ p := hpr.one_le
    have hp300 : p ≤ 300 := by
      have : ∀ q ∈ primes300, q ≤ 300 := by decide
      exact this p hp
    have hm1 : 1 ≤ 90000 / p := Nat.div_pos (by omega) hpr.pos
    exact ⟨p, hp, (testBit_multiplesMask p (90000 / p) (j * p) hp1 hm1).mpr ⟨j, hj1, hj2, rfl⟩⟩

private lemma testBit_compMask_iff (n : ℕ) (h2 : 2 ≤ n) (h90 : n ≤ 90000) :
    compMask.testBit n = false ↔ Nat.Prime n := by
  constructor
  · intro hfalse
    by_contra hnp
    set p := n.minFac
    have hpr : p.Prime := Nat.minFac_prime (by omega)
    have hdvd : p ∣ n := Nat.minFac_dvd n
    have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hp300 : p ≤ 300 := by nlinarith
    have hmem : p ∈ primes300 := prime_mem_primes300 p hp300 hpr
    set j := n / p
    have hmul : j * p = n := Nat.div_mul_cancel hdvd
    have hj2 : 2 ≤ j := by
      have hp2 : 2 ≤ p := hpr.two_le
      nlinarith
    have hjle : j ≤ 90000 / p := Nat.div_le_div_right h90
    have htrue : compMask.testBit n = true :=
      (testBit_compMask_eq_true_iff n).mpr ⟨p, hmem, j, hj2, hjle, hmul.symm⟩
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  · intro hpr
    cases hc : compMask.testBit n with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨p, hp, j, hj2, _, hmul⟩ := (testBit_compMask_eq_true_iff n).mp hc
      have hp_pr := primes300_prime p hp
      have hdvd : p ∣ n := ⟨j, by rw [hmul, mul_comm]⟩
      rcases hpr.eq_one_or_self_of_dvd p hdvd with h1 | hself
      · have := hp_pr.two_le; omega
      · have := hp_pr.two_le; nlinarith

private lemma testBit_compMask_lt_two (n : ℕ) (hn : n < 2) :
    compMask.testBit n = false := by
  cases hc : compMask.testBit n with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨p, hp, j, hj2, _, hmul⟩ := (testBit_compMask_eq_true_iff n).mp hc
    have := (primes300_prime p hp).two_le
    nlinarith

private def primeMask : ℕ :=
  ((2 ^ 89999 - 1) * 4) ^^^ compMask

private lemma testBit_primeMask (n : ℕ) (h90 : n ≤ 90000) :
    primeMask.testBit n = decide (Nat.Prime n) := by
  unfold primeMask
  rw [Nat.testBit_xor, show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.shiftLeft_eq,
    Nat.testBit_shiftLeft]
  by_cases h2 : 2 ≤ n
  · have hlt : n - 2 < 89999 := by omega
    have hge : decide (2 ≤ n) = true := decide_eq_true h2
    rw [hge, Bool.true_and, Nat.testBit_two_pow_sub_one, decide_eq_true hlt, Bool.true_xor]
    cases hc : compMask.testBit n with
    | false =>
      have hpr := (testBit_compMask_iff n h2 h90).mp hc
      simp [hpr]
    | true =>
      have hnp : ¬ Nat.Prime n := by
        intro hpr
        have hf := (testBit_compMask_iff n h2 h90).mpr hpr
        rw [hf] at hc
        exact Bool.false_ne_true hc
      simp [hnp]
  · have hlt : n < 2 := by omega
    have hge : decide (2 ≤ n) = false := decide_eq_false h2
    rw [hge, Bool.false_and, testBit_compMask_lt_two n hlt, Bool.false_xor]
    have hnp : ¬ Nat.Prime n := by
      intro hpr; have := hpr.two_le; omega
    simp [hnp]

private def pop8 (b : ℕ) : ℕ :=
  let b := b % 256
  let b := (b &&& 85) + ((b / 2) &&& 85)
  let b := (b &&& 51) + ((b / 4) &&& 51)
  (b &&& 15) + ((b / 16) &&& 15)

private lemma pop8_eq (b : ℕ) (hb : b < 256) :
    pop8 b = ((Finset.range 8).filter (fun i => b.testBit i = true)).card := by
  have h : ∀ x : Fin 256,
      pop8 x.val = ((Finset.range 8).filter (fun i => x.val.testBit i = true)).card := by
    decide +kernel
  exact h ⟨b, hb⟩

private def popBits : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, len + 1 =>
    if 8 ≤ len + 1 then
      pop8 (x % 256) + popBits (x / 256) (len + 1 - 8)
    else
      (x % 2) + popBits (x / 2) len

private lemma card_filter_range_add (p : ℕ → Bool) (a b : ℕ) :
    ((Finset.range (a + b)).filter (fun i => p i = true)).card =
      ((Finset.range a).filter (fun i => p i = true)).card +
      ((Finset.range b).filter (fun i => p (a + i) = true)).card := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Finset.range_add_one, Finset.filter_insert,
      Finset.range_add_one, Finset.filter_insert]
    have h1 : a + b ∉ (Finset.range (a + b)).filter (fun i => p i = true) := by simp
    have h2 : b ∉ (Finset.range b).filter (fun i => p (a + i) = true) := by simp
    by_cases hp : p (a + b) = true
    · simp only [hp, if_true, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
      omega
    · simp only [hp]
      exact ih

private lemma popBits_eq (len : ℕ) :
    ∀ x : ℕ, popBits x len = ((Finset.range len).filter (fun i => x.testBit i = true)).card := by
  refine Nat.strong_induction_on len ?_
  intro len ih x
  cases len with
  | zero => simp [popBits]
  | succ len' =>
    unfold popBits
    split_ifs with h8
    · have hlt : len' + 1 - 8 < len' + 1 := by omega
      rw [pop8_eq (x % 256) (Nat.mod_lt x (by omega)), ih (len' + 1 - 8) hlt (x / 256)]
      have hsplit : len' + 1 = 8 + (len' + 1 - 8) := by omega
      rw [hsplit, card_filter_range_add (fun i => x.testBit i) 8 (len' + 1 - 8)]
      congr 1
      · refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rw [show (256 : ℕ) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow]
        simp [hi]
      · rw [Nat.add_sub_cancel_left]
        refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
        rw [show (256 : ℕ) = 2 ^ 8 by decide, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    · rw [ih len' (by omega) (x / 2)]
      have hsplit : len' + 1 = 1 + len' := by omega
      rw [hsplit, card_filter_range_add (fun i => x.testBit i) 1 len']
      congr 1
      · have h0 : x.testBit 0 = true ↔ x % 2 = 1 := by
          simp [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
        rw [Finset.range_one, Finset.filter_singleton]
        have := Nat.mod_lt x (by omega : 0 < 2)
        split_ifs with hmod
        · rw [Finset.card_singleton]; have := h0.mp hmod; omega
        · rw [Finset.card_empty]; have : x % 2 ≠ 1 := fun h => hmod (h0.mpr h); omega
      · refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
        rw [show (2 : ℕ) = 2 ^ 1 by decide, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

private def piSquaresAux (mask : ℕ) (d cur : ℕ) : ℕ → List ℕ
  | 0 => []
  | fuel + 1 =>
    let len := 2 * d + 1
    let p2 := 2 ^ len
    let slice := mask % p2
    let next := cur + popBits slice len
    next :: piSquaresAux (mask / p2) (d + 1) next fuel

private lemma piSquaresAux_length (mask d cur fuel : ℕ) :
    (piSquaresAux mask d cur fuel).length = fuel := by
  induction fuel generalizing mask d cur with
  | zero => simp [piSquaresAux]
  | succ f ih => simp [piSquaresAux, ih]

private lemma piSquaresAux_get (fuel : ℕ) :
    ∀ (mask d cur j : ℕ), j < fuel →
      (piSquaresAux mask d cur fuel)[j]! =
        cur + ((Finset.range ((d + j + 1) ^ 2 - d ^ 2)).filter
          (fun i => mask.testBit i = true)).card := by
  induction fuel with
  | zero => intro _ _ _ j hj; omega
  | succ f ih =>
    intro mask d cur j hj
    cases j with
    | zero =>
      simp only [piSquaresAux, List.getElem!_cons_zero]
      rw [popBits_eq]
      have hlen : (d + 0 + 1) ^ 2 - d ^ 2 = 2 * d + 1 := by
        simp only [add_zero]
        have : (d + 1) ^ 2 = d ^ 2 + (2 * d + 1) := by ring
        omega
      rw [hlen]
      congr 1
      refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
      rw [Finset.mem_range] at hi
      rw [Nat.testBit_mod_two_pow]
      simp [hi]
    | succ j' =>
      simp only [piSquaresAux, List.getElem!_cons_succ]
      rw [ih (mask / 2 ^ (2 * d + 1)) (d + 1)
        (cur + popBits (mask % 2 ^ (2 * d + 1)) (2 * d + 1)) j' (by omega)]
      rw [popBits_eq, add_assoc]
      congr 1
      have hsplit : (d + (j' + 1) + 1) ^ 2 - d ^ 2 =
          (2 * d + 1) + ((d + 1 + j' + 1) ^ 2 - (d + 1) ^ 2) := by
        rw [show d + (j' + 1) + 1 = d + j' + 2 by omega,
          show d + 1 + j' + 1 = d + j' + 2 by omega]
        have h1 : d ^ 2 ≤ (d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h2 : (d + 1) ^ 2 ≤ (d + j' + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h3 : (d + 1) ^ 2 = d ^ 2 + (2 * d + 1) := by ring
        omega
      rw [hsplit, card_filter_range_add (fun i => mask.testBit i)]
      congr 1
      · refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rw [Nat.testBit_mod_two_pow]
        simp [hi]
      · refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
        rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

private def piSquares : List ℕ :=
  0 :: piSquaresAux (primeMask / 2) 0 0 300

private lemma primeCounting_eq_card_range (n : ℕ) :
    Nat.primeCounting n = ((Finset.range (n + 1)).filter Nat.Prime).card := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private lemma piSquares_get_eq (d : ℕ) (hd : d ≤ 300) :
    piSquares[d]! = Nat.primeCounting (d ^ 2) := by
  cases d with
  | zero =>
    simp [piSquares, primeCounting_eq_card_range]
    decide
  | succ d' =>
    simp only [piSquares, List.getElem!_cons_succ]
    rw [piSquaresAux_get 300 (primeMask / 2) 0 0 d' (by omega)]
    simp only [zero_add, zero_pow (by omega : 2 ≠ 0), Nat.sub_zero]
    rw [primeCounting_eq_card_range]
    have hsplit : (d' + 1) ^ 2 + 1 = 1 + (d' + 1) ^ 2 := by omega
    have h0 : ((Finset.range 1).filter (fun i => decide (Nat.Prime i) = true)).card = 0 := by
      decide
    have heq : ((Finset.range ((d' + 1) ^ 2 + 1)).filter Nat.Prime).card =
        ((Finset.range (1 + (d' + 1) ^ 2)).filter (fun i => decide (Nat.Prime i) = true)).card := by
      rw [hsplit]
      refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_)
      simp
    rw [heq, card_filter_range_add (fun i => decide (Nat.Prime i)) 1 ((d' + 1) ^ 2), h0, zero_add]
    refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [show (2 : ℕ) = 2 ^ 1 by decide, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    have hle : 1 + i ≤ 90000 := by
      have : (d' + 1) ^ 2 ≤ 300 ^ 2 := Nat.pow_le_pow_left hd 2
      omega
    rw [testBit_primeMask (1 + i) hle]

private lemma primeCounting_500_eq_popBits :
    Nat.primeCounting 500 = popBits (primeMask % 2 ^ 501) 501 := by
  rw [primeCounting_eq_card_range, popBits_eq]
  refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    testBit_primeMask i (by omega), decide_eq_true_eq]

private def bucketsData : List (ℕ × ℕ × ℕ) :=
  [(2, 156, 11102), (157, 160, 11007), (161, 166, 10923), (167, 172, 10853),
   (173, 178, 10753), (179, 187, 10669), (188, 196, 10547), (197, 203, 10466),
   (204, 212, 10388), (213, 222, 10277), (223, 234, 10171), (235, 247, 10075),
   (248, 260, 9963), (261, 273, 9863), (274, 283, 9791), (284, 293, 9731),
   (294, 300, 9681)]

private def checkAllPi : Bool :=
  let tbl := piSquares
  let c500 := decide (popBits (primeMask % 2 ^ 501) 501 = 95)
  let cSmall := (List.range' 2 299).all fun d =>
    (List.range' 2 150).all fun v =>
      if d * v ≤ 300 then decide (tbl[d * v]! < tbl[d]! * v ^ 2) else true
  let cBuckets := bucketsData.all fun ⟨lo, hi, num⟩ =>
    (List.range' lo (hi - lo + 1)).all fun d =>
      decide (num * d ^ 2 ≤ 100000 * tbl[d]!)
  c500 && cSmall && cBuckets

private lemma checkAllPi_true : checkAllPi = true := by
  decide +kernel

private lemma primeCounting_500 : Nat.primeCounting 500 = 95 := by
  rw [primeCounting_500_eq_popBits]
  have h := checkAllPi_true
  unfold checkAllPi at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

private lemma small_pairs_lt (d v : ℕ) (hd2 : 2 ≤ d) (hv2 : 2 ≤ v) (hdv : d * v ≤ 300) :
    Nat.primeCounting ((d * v) ^ 2) < Nat.primeCounting (d ^ 2) * v ^ 2 := by
  have hd300 : d ≤ 300 := by nlinarith
  have hv150 : v ≤ 150 := by nlinarith
  rw [← piSquares_get_eq (d * v) hdv, ← piSquares_get_eq d hd300]
  have h := checkAllPi_true
  unfold checkAllPi at h
  simp only [Bool.and_eq_true] at h
  have hS := h.1.2
  rw [List.all_eq_true] at hS
  have hd_mem : d ∈ List.range' 2 299 := by
    rw [List.mem_range'_1]; omega
  have hSd := hS d hd_mem
  rw [List.all_eq_true] at hSd
  have hv_mem : v ∈ List.range' 2 150 := by
    rw [List.mem_range'_1]; omega
  have hSdv := hSd v hv_mem
  simp only [hdv, if_true, decide_eq_true_eq] at hSdv
  exact hSdv

private lemma bucket_lower_bound (lo hi num : ℕ) (hmem : (lo, hi, num) ∈ bucketsData)
    (hhi300 : hi ≤ 300) :
    ∀ d, lo ≤ d → d ≤ hi → num * d ^ 2 ≤ 100000 * Nat.primeCounting (d ^ 2) := by
  intro d hlo hhi
  rw [← piSquares_get_eq d (by omega)]
  have h := checkAllPi_true
  unfold checkAllPi at h
  simp only [Bool.and_eq_true] at h
  have hB := h.2
  rw [List.all_eq_true] at hB
  have hBb := hB (lo, hi, num) hmem
  rw [List.all_eq_true] at hBb
  have hd_mem : d ∈ List.range' lo (hi - lo + 1) := by
    rw [List.mem_range'_1]; omega
  simpa only [decide_eq_true_eq] using hBb d hd_mem

/-! ### Part 2: Elementary Chebyshev (1852) upper bound on `theta` -/

private lemma log_two_lt_bound : Real.log 2 < 6931471808 / 10000000000 := by
  linarith [Real.log_two_lt_d9]

private lemma log_two_gt_bound : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma log_three_lt_bound : Real.log 3 < (65 / 41 : ℝ) * Real.log 2 := by
  have hpow : ((3 : ℝ) ^ 41) < ((2 : ℝ) ^ 65) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_five_lt_bound : Real.log 5 < (72 / 31 : ℝ) * Real.log 2 := by
  have hpow : ((5 : ℝ) ^ 31) < ((2 : ℝ) ^ 72) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_five_gt_bound : (16 / 10 : ℝ) < Real.log 5 := by
  have hpow : ((2 : ℝ) ^ 37) < ((5 : ℝ) ^ 16) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [log_two_gt_bound]

private lemma cheb_A0_lt :
    (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 ≤
      553 / 600 := by
  have h2 := log_two_lt_bound
  have h3 := log_three_lt_bound
  have h5 := log_five_lt_bound
  linarith

private noncomputable def stirF (x : ℝ) : ℝ := x * Real.log x - x

private lemma stirF_ge_neg_one {x : ℝ} (hx : 0 ≤ x) : -1 ≤ stirF x := by
  unfold stirF
  rcases eq_or_lt_of_le hx with rfl | hpos
  · simp
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    have hinv : x * x⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hpos)
    linarith [show x * (x⁻¹ - 1) = 1 - x by rw [mul_sub, mul_one, hinv]]

private lemma hasDerivAt_stirF {x : ℝ} (hx : 0 < x) :
    HasDerivAt stirF (Real.log x) x := by
  unfold stirF
  have h1 := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log (ne_of_gt hx))
  exact (h1.fun_sub (hasDerivAt_id' x)).congr_deriv (by
    rw [one_mul, mul_inv_cancel₀ (ne_of_gt hx), add_sub_cancel_right])

private lemma stirF_mono_one {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    stirF x ≤ stirF y := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn stirF (Set.Icc x y) := by
      intro t ht
      exact (hasDerivAt_stirF (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x y, HasDerivAt stirF (Real.log t) t :=
      fun t ht => hasDerivAt_stirF (by linarith [ht.1])
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope stirF (fun t => Real.log t) hlt hcont hdiff
    have hlogc : 0 ≤ Real.log c := Real.log_nonneg (by linarith [hc.1])
    have hsub : 0 < y - x := sub_pos.mpr hlt
    rw [eq_div_iff (ne_of_gt hsub)] at heq
    nlinarith

private lemma stirF_le_add_one {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    stirF x ≤ stirF y + 1 := by
  by_cases hx1 : 1 ≤ x
  · linarith [stirF_mono_one hx1 hxy]
  · have hxle : stirF x ≤ 0 := by
      unfold stirF
      have hlog : Real.log x ≤ 0 := by
        rcases eq_or_lt_of_le hx with rfl | hpos
        · simp
        · exact Real.log_nonpos hx (by linarith)
      nlinarith
    linarith [stirF_ge_neg_one (le_trans hx hxy)]

private lemma stirF_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hdiff : y - x ≤ 1) :
    stirF y - stirF x ≤ Real.log (y + 1) := by
  have hlogy1 : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith)
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · linarith
  by_cases hy1 : y ≤ 1
  · have hcont : ContinuousOn stirF (Set.Icc x y) := by
      intro t ht
      rcases eq_or_lt_of_le (le_trans hx ht.1) with ht0 | htpos
      · unfold stirF
        have h1 : ContinuousAt (fun u : ℝ => u * Real.log u) 0 := by
          simpa using Real.continuous_mul_log.continuousAt
        rw [← ht0]
        exact (h1.sub continuousAt_id).continuousWithinAt
      · exact (hasDerivAt_stirF htpos).continuousAt.continuousWithinAt
    have hdiff' : ∀ t ∈ Set.Ioo x y, HasDerivAt stirF (Real.log t) t :=
      fun t ht => hasDerivAt_stirF (by linarith [ht.1])
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope stirF (fun t => Real.log t) hlt hcont hdiff'
    have hlogc : Real.log c ≤ 0 := Real.log_nonpos (by linarith [hc.1]) (by linarith [hc.2])
    have hsub : 0 < y - x := sub_pos.mpr hlt
    rw [eq_div_iff (ne_of_gt hsub)] at heq
    nlinarith
  · push Not at hy1
    set x' := max x 1
    have hx'1 : 1 ≤ x' := le_max_right x 1
    have hx'y : x' < y := max_lt hlt hy1
    have hfx' : stirF x' ≤ stirF x := by
      by_cases hx1 : x ≤ 1
      · have : x' = 1 := max_eq_right hx1
        rw [this]
        have h1 : stirF 1 = -1 := by simp [stirF]
        rw [h1]
        exact stirF_ge_neg_one hx
      · have : x' = x := max_eq_left (by linarith)
        rw [this]
    have hcont : ContinuousOn stirF (Set.Icc x' y) :=
      fun t ht => (hasDerivAt_stirF (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hdiff' : ∀ t ∈ Set.Ioo x' y, HasDerivAt stirF (Real.log t) t :=
      fun t ht => hasDerivAt_stirF (by linarith [ht.1])
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope stirF (fun t => Real.log t) hx'y hcont hdiff'
    have hsub : 0 < y - x' := sub_pos.mpr hx'y
    have hsub1 : y - x' ≤ 1 := by
      have : x ≤ x' := le_max_left x 1
      linarith
    have hlogc : Real.log c ≤ Real.log (y + 1) :=
      Real.log_le_log (by linarith [hc.1]) (by linarith [hc.2])
    rw [eq_div_iff (ne_of_gt hsub)] at heq
    nlinarith

private lemma log_factorial_ge_stirF_add_one (k : ℕ) (hk : 1 ≤ k) :
    stirF (k : ℝ) + 1 ≤ Real.log (k.factorial : ℝ) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [stirF]
    | succ k' =>
      have hk' : 1 ≤ k' + 1 := by omega
      have hih := ih hk'
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hpos1 : (0 : ℝ) < (k' + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (k' + 2 : ℕ) := by positivity
      have hstep := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      rw [Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)] at hstep
      have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hpos1)
      have hcalc : ((k' + 1 : ℕ) : ℝ) * (((k' + 2 : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ) - 1) = 1 := by
        field_simp [ne_of_gt hpos1]
        push_cast; ring
      rw [hcalc] at hmul
      unfold stirF at hih ⊢
      push_cast at hih hmul ⊢
      have h12 : ((k' : ℝ) + 1 + 1) = (k' : ℝ) + 2 := by ring
      rw [h12]
      linarith

private lemma stirF_le_log_factorial (k : ℕ) :
    stirF (k : ℝ) ≤ Real.log (k.factorial : ℝ) := by
  cases k with
  | zero => simp [stirF]
  | succ m => linarith [log_factorial_ge_stirF_add_one (m + 1) (by omega)]

private lemma log_factorial_le_stirF_add_log (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k.factorial : ℝ) ≤ stirF (k : ℝ) + Real.log (k : ℝ) + 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [stirF]
    | succ k' =>
      have hk' : 1 ≤ k' + 1 := by omega
      have hih := ih hk'
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hpos1 : (0 : ℝ) < (k' + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (k' + 2 : ℕ) := by positivity
      have hstep := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
      rw [Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)] at hstep
      have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hpos2)
      have hcalc : ((k' + 2 : ℕ) : ℝ) * (((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ) - 1) = -1 := by
        field_simp [ne_of_gt hpos2]
        push_cast; ring
      rw [hcalc] at hmul
      unfold stirF at hih ⊢
      push_cast at hih hmul ⊢
      have h12 : ((k' : ℝ) + 1 + 1) = (k' : ℝ) + 2 := by ring
      rw [h12]
      linarith

private lemma log_factorial_le_stirF (k : ℕ) :
    Real.log (k.factorial : ℝ) ≤ stirF (k : ℝ) + Real.log ((k : ℝ) + 1) + 1 := by
  cases k with
  | zero => simp [stirF]
  | succ m =>
    have h1 := log_factorial_le_stirF_add_log (m + 1) (by omega)
    have h2 : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith

private lemma log_factorial_eq_sum_log (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), ih]

private lemma card_Icc_dvd (n d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 n).filter (d ∣ ·)).card = n / d := by
  have heq : (Finset.Icc 1 n).filter (d ∣ ·) = (Finset.Icc 1 (n / d)).image (· * d) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, ⟨j, rfl⟩⟩
      refine ⟨j, ⟨?_, ?_⟩, mul_comm j d⟩
      · by_contra h0
        have hj0 : j = 0 := by omega
        subst hj0
        simp at hk1
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hkn)
    · rintro ⟨j, ⟨hj1, hjd⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, ⟨j, mul_comm j d⟩⟩
      exact (Nat.le_div_iff_mul_le (by omega)).mp hjd
  rw [heq, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right (by omega) hab)]
  simp

private lemma log_factorial_eq_sum_vonMangoldt (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ m ∈ Finset.Icc 1 n, ((n / m : ℕ) : ℝ) * Λ m := by
  rw [log_factorial_eq_sum_log]
  have h1 : ∑ k ∈ Finset.Icc 1 n, Real.log (k : ℝ) =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 n, if d ∣ k then Λ d else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    rw [← ArithmeticFunction.vonMangoldt_sum (n := k), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, hne⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdk : d ≤ k := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨hd1, by omega⟩, hdvd⟩
    · rintro ⟨⟨_, _⟩, hdvd⟩
      exact ⟨hdvd, by omega⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm1 := (Finset.mem_Icc.mp hm).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_Icc_dvd n m hm1]

private noncomputable def chebT (n : ℕ) : ℝ :=
  Real.log (n.factorial : ℝ) - Real.log ((n / 2).factorial : ℝ) -
    Real.log ((n / 3).factorial : ℝ) - Real.log ((n / 5).factorial : ℝ) +
    Real.log ((n / 30).factorial : ℝ)

private lemma log_factorial_div_sum (n c : ℕ) (_hc : 1 ≤ c) :
    Real.log ((n / c).factorial : ℝ) =
      ∑ m ∈ Finset.Icc 1 n, (((n / m) / c : ℕ) : ℝ) * Λ m := by
  rw [log_factorial_eq_sum_vonMangoldt (n / c)]
  have hsub : Finset.Icc 1 (n / c) ⊆ Finset.Icc 1 n := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨hm'.1, le_trans hm'.2 (Nat.div_le_self n c)⟩
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm c m]
  · intro m hm hnot
    have hm' := Finset.mem_Icc.mp hm
    have hgt : n / c < m := by
      simp only [Finset.mem_Icc, not_and, not_le] at hnot
      exact hnot hm'.1
    have hzero : (n / c) / m = 0 := Nat.div_eq_of_lt hgt
    simp [hzero]

private lemma psi_sub_psi_div_six_le_chebT (n : ℕ) :
    Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 6 : ℕ) : ℝ) ≤ chebT n := by
  unfold chebT
  rw [log_factorial_eq_sum_vonMangoldt n,
    log_factorial_div_sum n 2 (by omega),
    log_factorial_div_sum n 3 (by omega),
    log_factorial_div_sum n 5 (by omega),
    log_factorial_div_sum n 30 (by omega)]
  have hcomb :
      (∑ m ∈ Finset.Icc 1 n, ((n / m : ℕ) : ℝ) * Λ m) -
      (∑ m ∈ Finset.Icc 1 n, (((n / m) / 2 : ℕ) : ℝ) * Λ m) -
      (∑ m ∈ Finset.Icc 1 n, (((n / m) / 3 : ℕ) : ℝ) * Λ m) -
      (∑ m ∈ Finset.Icc 1 n, (((n / m) / 5 : ℕ) : ℝ) * Λ m) +
      (∑ m ∈ Finset.Icc 1 n, (((n / m) / 30 : ℕ) : ℝ) * Λ m) =
      ∑ m ∈ Finset.Icc 1 n,
        (((n / m : ℕ) : ℝ) - (((n / m) / 2 : ℕ) : ℝ) - (((n / m) / 3 : ℕ) : ℝ) -
          (((n / m) / 5 : ℕ) : ℝ) + (((n / m) / 30 : ℕ) : ℝ)) * Λ m := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hcomb]
  have hpsi : Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 6 : ℕ) : ℝ) =
      ∑ m ∈ Finset.Ioc (n / 6) n, Λ m := by
    simp only [Chebyshev.psi, Nat.floor_natCast]
    have hsplit : Finset.Ioc 0 n = Finset.Ioc 0 (n / 6) ∪ Finset.Ioc (n / 6) n := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ioc 0 (n / 6)) (Finset.Ioc (n / 6) n) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ioc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hpsi]
  have hsub : Finset.Ioc (n / 6) n ⊆ Finset.Icc 1 n := by
    intro m hm; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hm ⊢; omega
  have hstep1 : ∑ m ∈ Finset.Ioc (n / 6) n, Λ m =
      ∑ m ∈ Finset.Ioc (n / 6) n,
        (((n / m : ℕ) : ℝ) - (((n / m) / 2 : ℕ) : ℝ) - (((n / m) / 3 : ℕ) : ℝ) -
          (((n / m) / 5 : ℕ) : ℝ) + (((n / m) / 30 : ℕ) : ℝ)) * Λ m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Ioc.mp hm
    have hu1 : 1 ≤ n / m := Nat.div_pos hm'.2 (by omega)
    have hu6 : n / m < 6 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : 6 * (n / 6) + n % 6 = n := Nat.div_add_mod n 6
      have : n % 6 < 6 := Nat.mod_lt n (by omega)
      omega
    have hw : n / m + (n / m) / 30 = (n / m) / 2 + (n / m) / 3 + (n / m) / 5 + 1 := by omega
    have hwr : ((n / m : ℕ) : ℝ) + (((n / m) / 30 : ℕ) : ℝ) =
        (((n / m) / 2 : ℕ) : ℝ) + (((n / m) / 3 : ℕ) : ℝ) + (((n / m) / 5 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hw
    have hwr1 : (((n / m : ℕ) : ℝ) - (((n / m) / 2 : ℕ) : ℝ) - (((n / m) / 3 : ℕ) : ℝ) -
        (((n / m) / 5 : ℕ) : ℝ) + (((n / m) / 30 : ℕ) : ℝ)) = 1 := by linarith
    rw [hwr1, one_mul]
  rw [hstep1]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => ?_
  have hw0 : (n / m) / 2 + (n / m) / 3 + (n / m) / 5 ≤ n / m + (n / m) / 30 := by omega
  have hwr0' : (((n / m) / 2 : ℕ) : ℝ) + (((n / m) / 3 : ℕ) : ℝ) + (((n / m) / 5 : ℕ) : ℝ) ≤
      ((n / m : ℕ) : ℝ) + (((n / m) / 30 : ℕ) : ℝ) := by exact_mod_cast hw0
  have hwr0 : (0 : ℝ) ≤ ((n / m : ℕ) : ℝ) - (((n / m) / 2 : ℕ) : ℝ) - (((n / m) / 3 : ℕ) : ℝ) -
      (((n / m) / 5 : ℕ) : ℝ) + (((n / m) / 30 : ℕ) : ℝ) := by linarith
  exact mul_nonneg hwr0 ArithmeticFunction.vonMangoldt_nonneg

private lemma div_nat_approx (n k : ℕ) (hk : 1 ≤ k) :
    ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / (k : ℝ) ∧
    (n : ℝ) / (k : ℝ) - ((n / k : ℕ) : ℝ) ≤ 1 := by
  have hkr : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · rw [le_div_iff₀ hkr]
    exact_mod_cast Nat.div_mul_le_self n k
  · have hlt : n < (n / k + 1) * k := by
      have := Nat.div_add_mod n k
      have := Nat.mod_lt n hk
      nlinarith
    have hltr : (n : ℝ) < (((n / k : ℕ) : ℝ) + 1) * (k : ℝ) := by exact_mod_cast hlt
    rw [sub_le_iff_le_add, div_le_iff₀ hkr]
    linarith

private lemma chebT_le (n : ℕ) (hn : 1 ≤ n) :
    chebT n ≤ (553 / 600 : ℝ) * (n : ℝ) + 5 * Real.log ((n : ℝ) + 2) + 3 := by
  unfold chebT
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h0 := log_factorial_le_stirF n
  have h2 := stirF_le_log_factorial (n / 2)
  have h3 := stirF_le_log_factorial (n / 3)
  have h5 := stirF_le_log_factorial (n / 5)
  have h30 := log_factorial_le_stirF (n / 30)
  have hsub2 : stirF ((n : ℝ) / 2) - stirF ((n / 2 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
    obtain ⟨hle, hdiff⟩ := div_nat_approx n 2 (by omega)
    have hs := stirF_sub_le (Nat.cast_nonneg _) hle hdiff
    have hl : Real.log ((n : ℝ) / 2 + 1) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hsub3 : stirF ((n : ℝ) / 3) - stirF ((n / 3 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
    obtain ⟨hle, hdiff⟩ := div_nat_approx n 3 (by omega)
    have hs := stirF_sub_le (Nat.cast_nonneg _) hle hdiff
    have hl : Real.log ((n : ℝ) / 3 + 1) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hsub5 : stirF ((n : ℝ) / 5) - stirF ((n / 5 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
    obtain ⟨hle, hdiff⟩ := div_nat_approx n 5 (by omega)
    have hs := stirF_sub_le (Nat.cast_nonneg _) hle hdiff
    have hl : Real.log ((n : ℝ) / 5 + 1) ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have hadd30 : stirF ((n / 30 : ℕ) : ℝ) ≤ stirF ((n : ℝ) / 30) + 1 := by
    obtain ⟨hle, _⟩ := div_nat_approx n 30 (by omega)
    exact stirF_le_add_one (Nat.cast_nonneg _) hle
  have hl0 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl30 : Real.log (((n / 30 : ℕ) : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) := by
    have : ((n / 30 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 30
    exact Real.log_le_log (by positivity) (by linarith)
  have hmain :
      stirF (n : ℝ) - stirF ((n : ℝ) / 2) - stirF ((n : ℝ) / 3) -
        stirF ((n : ℝ) / 5) + stirF ((n : ℝ) / 30) =
      ((7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5) *
        (n : ℝ) := by
    unfold stirF
    rw [Real.log_div (ne_of_gt hnr) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div (ne_of_gt hnr) (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_div (ne_of_gt hnr) (by norm_num : (5 : ℝ) ≠ 0),
      Real.log_div (ne_of_gt hnr) (by norm_num : (30 : ℝ) ≠ 0)]
    have hlog30 : Real.log (30 : ℝ) = Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
    rw [hlog30]
    ring
  have hA0 := mul_le_mul_of_nonneg_right cheb_A0_lt (le_of_lt hnr)
  linarith

private lemma psi_le_cheb (n : ℕ) :
    Chebyshev.psi (n : ℝ) ≤
      (1106 / 1000 : ℝ) * (n : ℝ) + (5 / 2 : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 2 + 37 := by
  refine Nat.strong_induction_on n ?_
  intro n ih
  by_cases h54 : n < 54
  · cases n with
    | zero =>
      simp only [Nat.cast_zero, Chebyshev.psi_zero, mul_zero, zero_add]
      positivity
    | succ m =>
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      have hpsi := Chebyshev.psi_le h1
      have hlog4 : Real.log (4 : ℝ) < 13863 / 10000 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        push_cast
        linarith [log_two_lt_bound]
      have hmn : ((m + 1 : ℕ) : ℝ) ≤ 53 := by exact_mod_cast (show m + 1 ≤ 53 by omega)
      have hsqrt : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 73 / 10 := by
        rw [Real.sqrt_le_iff]
        constructor <;> linarith
      have hlog_le : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_nonneg h1
      have h2sq : 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) ≤
          (73 / 5 : ℝ) * Real.log (((m + 1 : ℕ) : ℝ) + 2) := by
        nlinarith
      have hsqnn := sq_nonneg (Real.log (((m + 1 : ℕ) : ℝ) + 2) - 73 / 25)
      nlinarith
  · push Not at h54
    have hlt : n / 6 < n := Nat.div_lt_self (by omega) (by omega)
    have hih := ih (n / 6) hlt
    have hsub := psi_sub_psi_div_six_le_chebT n
    have hT := chebT_le n (by omega)
    have hdiv6 : ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) / 6 := (div_nat_approx n 6 (by omega)).1
    have h5fac : 5 * (n / 6 + 2) ≤ n + 2 := by omega
    have h5facr : (5 : ℝ) * (((n / 6 : ℕ) : ℝ) + 2) ≤ (n : ℝ) + 2 := by exact_mod_cast h5fac
    have hlog5 : Real.log (((n / 6 : ℕ) : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) - Real.log 5 := by
      have h := Real.log_le_log (by positivity) h5facr
      rw [Real.log_mul (by norm_num) (by positivity)] at h
      linarith
    have hlog5_gt := log_five_gt_bound
    have hlog5_nn : 0 ≤ Real.log (((n / 6 : ℕ) : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (n / 6)])
    have hlogn_ge : (4 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
      have hpow : (2 : ℝ) ^ 29 < ((56 : ℝ) ^ 5) := by norm_num
      have hl := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hl
      push_cast at hl
      have hle : (56 : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (show 56 ≤ n + 2 by omega)
      have hlm := Real.log_le_log (by norm_num) hle
      linarith [log_two_gt_bound]
    have hsq_diff : (Real.log (((n / 6 : ℕ) : ℝ) + 2)) ^ 2 ≤
        (Real.log ((n : ℝ) + 2) - 16 / 10) ^ 2 := by
      have hle : Real.log (((n / 6 : ℕ) : ℝ) + 2) ≤ Real.log ((n : ℝ) + 2) - 16 / 10 := by
        linarith
      nlinarith
    nlinarith

private lemma theta_le_cheb (n : ℕ) :
    Chebyshev.theta (n : ℝ) ≤
      (1106 / 1000 : ℝ) * (n : ℝ) + (5 / 2 : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 2 + 37 :=
  (Chebyshev.theta_le_psi (n : ℝ)).trans (psi_le_cheb n)

/-! ### Part 3: Discrete Abel summation and closed-form upper bound -/

private lemma primeCounting_succ (n : ℕ) :
    Nat.primeCounting (n + 1) = Nat.primeCounting n + if Nat.Prime (n + 1) then 1 else 0 := by
  rw [primeCounting_eq_card_range, primeCounting_eq_card_range,
    Finset.range_add_one (n := n + 1), Finset.filter_insert]
  have hnot : n + 1 ∉ (Finset.range (n + 1)).filter Nat.Prime := by simp
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem hnot]
  · simp

private lemma theta_succ (n : ℕ) :
    Chebyshev.theta ((n + 1 : ℕ) : ℝ) =
      Chebyshev.theta (n : ℝ) + if Nat.Prime (n + 1) then Real.log ((n + 1 : ℕ) : ℝ) else 0 := by
  simp only [Chebyshev.theta, Nat.floor_natCast]
  have hIoc : Finset.Ioc 0 (n + 1) = insert (n + 1) (Finset.Ioc 0 n) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hIoc, Finset.filter_insert]
  have hnot : n + 1 ∉ (Finset.Ioc 0 n).filter Nat.Prime := by simp
  split_ifs with hp
  · rw [Finset.sum_insert hnot, add_comm]
  · simp

private lemma abel_primeCounting (N : ℕ) (hN : 500 ≤ N) :
    (Nat.primeCounting N : ℝ) - (Nat.primeCounting 500 : ℝ) =
      Chebyshev.theta (N : ℝ) / Real.log (N : ℝ) -
      Chebyshev.theta (500 : ℝ) / Real.log (500 : ℝ) +
      ∑ k ∈ Finset.Ico 500 N,
        Chebyshev.theta (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : 500 ≤ m
    · have hih := ih hm
      have hIco : Finset.Ico 500 (m + 1) = insert m (Finset.Ico 500 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      have hlogm1 : Real.log ((m + 1 : ℕ) : ℝ) ≠ 0 := by
        refine ne_of_gt (Real.log_pos ?_)
        exact_mod_cast (show 1 < m + 1 by omega)
      have hpi := primeCounting_succ m
      have hth := theta_succ m
      have hstep :
          (Chebyshev.theta ((m + 1 : ℕ) : ℝ) - Chebyshev.theta (m : ℝ)) /
            Real.log ((m + 1 : ℕ) : ℝ) =
          (Nat.primeCounting (m + 1) : ℝ) - (Nat.primeCounting m : ℝ) := by
        rw [hth, hpi]
        split_ifs with hp
        · push_cast at hlogm1 ⊢
          field_simp [hlogm1]
          ring
        · simp
      have halg :
          Chebyshev.theta ((m + 1 : ℕ) : ℝ) / Real.log ((m + 1 : ℕ) : ℝ) -
          Chebyshev.theta (m : ℝ) / Real.log (m : ℝ) +
          Chebyshev.theta (m : ℝ) * (1 / Real.log (m : ℝ) - 1 / Real.log ((m + 1 : ℕ) : ℝ)) =
          (Chebyshev.theta ((m + 1 : ℕ) : ℝ) - Chebyshev.theta (m : ℝ)) /
            Real.log ((m + 1 : ℕ) : ℝ) := by
        ring
      linarith
    · have hm500 : m + 1 = 500 := by omega
      rw [hm500]
      simp only [Nat.cast_ofNat, sub_self, Finset.Ico_self, Finset.sum_empty, add_zero]

private noncomputable def majG (t : ℝ) : ℝ :=
  t / (Real.log t) ^ 2 + 3 * t / (Real.log t) ^ 3 + 12 * t / (Real.log t) ^ 4

private lemma log_499_gt_six : (6 : ℝ) < Real.log (499 : ℝ) := by
  have hpow : (2 : ℝ) ^ 26 < (499 : ℝ) ^ 3 := by norm_num
  have h := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith [log_two_gt_bound]

private lemma log_90001_gt_eleven : (11 : ℝ) < Real.log (90001 : ℝ) := by
  have hpow : (2 : ℝ) ^ 16 < (90001 : ℝ) := by norm_num
  have h := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow] at h
  push_cast at h
  linarith [log_two_gt_bound]

private lemma hasDerivAt_majG {t : ℝ} (ht : 499 ≤ t) :
    HasDerivAt majG
      (1 / (Real.log t) ^ 2 +
        ((Real.log t) ^ 2 + 3 * Real.log t - 48) / (Real.log t) ^ 5) t := by
  have htpos : 0 < t := by linarith
  have hLpos : 0 < Real.log t := by
    have := Real.log_le_log (by norm_num) ht
    linarith [log_499_gt_six]
  have hLne : Real.log t ≠ 0 := ne_of_gt hLpos
  have htne : t ≠ 0 := ne_of_gt htpos
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log htne
  have h1 := (hasDerivAt_id' t).fun_div (hlog.fun_pow 2) (pow_ne_zero 2 hLne)
  have h2 := ((hasDerivAt_id' t).const_mul (3 : ℝ)).fun_div (hlog.fun_pow 3) (pow_ne_zero 3 hLne)
  have h3 := ((hasDerivAt_id' t).const_mul (12 : ℝ)).fun_div (hlog.fun_pow 4) (pow_ne_zero 4 hLne)
  unfold majG
  exact ((h1.fun_add h2).fun_add h3).congr_deriv (by
    push_cast
    field_simp [hLne, htne]
    ring)

private lemma majG_step {t : ℝ} (ht : 499 ≤ t) :
    1 / (Real.log (t + 1)) ^ 2 ≤ majG (t + 1) - majG t := by
  have hlt : t < t + 1 := by linarith
  have hcont : ContinuousOn majG (Set.Icc t (t + 1)) :=
    fun u hu => (hasDerivAt_majG (by linarith [hu.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ u ∈ Set.Ioo t (t + 1),
      HasDerivAt majG
        (1 / (Real.log u) ^ 2 +
          ((Real.log u) ^ 2 + 3 * Real.log u - 48) / (Real.log u) ^ 5) u :=
    fun u hu => hasDerivAt_majG (by linarith [hu.1])
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope majG _ hlt hcont hdiff
  rw [show t + 1 - t = 1 by ring, div_one] at heq
  rw [← heq]
  have hLc6 : (6 : ℝ) < Real.log c :=
    lt_of_lt_of_le log_499_gt_six (Real.log_le_log (by norm_num) (by linarith [hc.1]))
  have hLcpos : 0 < Real.log c := by linarith
  have hextra : 0 ≤ ((Real.log c) ^ 2 + 3 * Real.log c - 48) / (Real.log c) ^ 5 :=
    div_nonneg (by nlinarith) (by positivity)
  have hmono : 1 / (Real.log (t + 1)) ^ 2 ≤ 1 / (Real.log c) ^ 2 := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hlogle : Real.log c ≤ Real.log (t + 1) :=
      Real.log_le_log (by linarith [hc.1]) (le_of_lt hc.2)
    nlinarith
  linarith

private lemma majG_mono {a b : ℝ} (ha : 499 ≤ a) (hab : a ≤ b) :
    majG a ≤ majG b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hcont : ContinuousOn majG (Set.Icc a b) :=
      fun u hu => (hasDerivAt_majG (by linarith [hu.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ u ∈ Set.Ioo a b,
        HasDerivAt majG
          (1 / (Real.log u) ^ 2 +
            ((Real.log u) ^ 2 + 3 * Real.log u - 48) / (Real.log u) ^ 5) u :=
      fun u hu => hasDerivAt_majG (by linarith [hu.1])
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope majG _ hlt hcont hdiff
    have hLc6 : (6 : ℝ) < Real.log c :=
      lt_of_lt_of_le log_499_gt_six (Real.log_le_log (by norm_num) (by linarith [hc.1]))
    have hpos : 0 ≤ 1 / (Real.log c) ^ 2 +
        ((Real.log c) ^ 2 + 3 * Real.log c - 48) / (Real.log c) ^ 5 :=
      add_nonneg (by positivity) (div_nonneg (by nlinarith) (by positivity))
    have hsub : 0 < b - a := sub_pos.mpr hlt
    rw [eq_div_iff (ne_of_gt hsub)] at heq
    nlinarith

private lemma inv_log_sub_inv_log_succ_le (k : ℕ) (hk : 500 ≤ k) :
    0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) ∧
    1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) ≤
      1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hLk : (6 : ℝ) < Real.log (k : ℝ) :=
    lt_of_lt_of_le log_499_gt_six (Real.log_le_log (by norm_num) (by exact_mod_cast (show 499 ≤ k by omega)))
  have hLkle : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_le_log hkpos (by push_cast; linarith)
  have hLk1 : (0 : ℝ) < Real.log ((k + 1 : ℕ) : ℝ) := by linarith
  have hlogdiff : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [← Real.log_div (ne_of_gt hk1pos) (ne_of_gt hkpos)]
    have h := Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
    have hcalc : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      field_simp [ne_of_gt hkpos]; push_cast; ring
    linarith
  have hrew : 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) =
      (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
        (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
    field_simp [ne_of_gt (by linarith : (0 : ℝ) < Real.log (k : ℝ)), ne_of_gt hLk1]
  constructor
  · rw [hrew]
    exact div_nonneg (by linarith) (by positivity)
  · rw [hrew]
    calc (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
            (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))
        ≤ (1 / (k : ℝ)) / (Real.log (k : ℝ) * Real.log (k : ℝ)) := by
            have h1 : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
                (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
                (1 / (k : ℝ)) / (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) :=
              div_le_div_of_nonneg_right hlogdiff (by positivity)
            have h2 : (1 / (k : ℝ)) / (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) ≤
                (1 / (k : ℝ)) / (Real.log (k : ℝ) * Real.log (k : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hLkle (by linarith))
            linarith
      _ = 1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2) := by ring

private lemma sum_Ico_telescope (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f (k + 1) - f k) = f b - f a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ m ih =>
    by_cases h : a ≤ m
    · have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp), ih h]
      ring
    · have : a = m + 1 := by omega
      subst this; simp

private noncomputable def upperRatio (x : ℝ) : ℝ :=
  105 / x +
  (1106 / 1000 : ℝ) *
    (1 / Real.log x + 1 / (Real.log x) ^ 2 + 3 / (Real.log x) ^ 3 + 12 / (Real.log x) ^ 4) +
  8 * Real.log x / x

private lemma primeCounting_div_le_upperRatio (N : ℕ) (hN : 90001 ≤ N) :
    (Nat.primeCounting N : ℝ) / (N : ℝ) ≤ upperRatio (N : ℝ) := by
  have hN500 : 500 ≤ N := by omega
  have hNr : (0 : ℝ) < (N : ℝ) := by positivity
  have habel := abel_primeCounting N hN500
  have hpi500 : (Nat.primeCounting 500 : ℝ) = 95 := by exact_mod_cast primeCounting_500
  have hth500_nn : 0 ≤ Chebyshev.theta (500 : ℝ) / Real.log (500 : ℝ) :=
    div_nonneg (Chebyshev.theta_nonneg _) (Real.log_nonneg (by norm_num))
  have hLN11 : (11 : ℝ) < Real.log (N : ℝ) :=
    lt_of_lt_of_le log_90001_gt_eleven
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hL500 : (6 : ℝ) < Real.log (500 : ℝ) :=
    lt_of_lt_of_le log_499_gt_six (Real.log_le_log (by norm_num) (by norm_num))
  -- Pointwise bound on the Abel sum terms
  have hterm : ∀ k ∈ Finset.Ico 500 N,
      Chebyshev.theta (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        (1106 / 1000 : ℝ) * (majG (k : ℝ) - majG ((k - 1 : ℕ) : ℝ)) +
        (18 / 5 : ℝ) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) +
        37 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hk500 : 500 ≤ k := hk'.1
    have hthk := theta_le_cheb k
    obtain ⟨hdnn, hdle⟩ := inv_log_sub_inv_log_succ_le k hk500
    have hmul1 : Chebyshev.theta (k : ℝ) *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        ((1106 / 1000 : ℝ) * (k : ℝ) + (5 / 2 : ℝ) * (Real.log ((k : ℝ) + 2)) ^ 2 + 37) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hthk hdnn
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hLk6 : (6 : ℝ) < Real.log (k : ℝ) :=
      lt_of_lt_of_le log_499_gt_six
        (Real.log_le_log (by norm_num) (by exact_mod_cast (show 499 ≤ k by omega)))
    have hLkpos : 0 < Real.log (k : ℝ) := by linarith
    have hk1_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      have : k - 1 + 1 = k := by omega
      exact_mod_cast this
    -- Main term via majG_step
    have hp1 : (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        majG (k : ℝ) - majG ((k - 1 : ℕ) : ℝ) := by
      have h1 : (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          1 / (Real.log (k : ℝ)) ^ 2 := by
        calc (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
            ≤ (k : ℝ) * (1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hdle (le_of_lt hkpos)
          _ = 1 / (Real.log (k : ℝ)) ^ 2 := by field_simp [ne_of_gt hkpos]
      have h2 := majG_step (t := ((k - 1 : ℕ) : ℝ))
        (by exact_mod_cast (show 499 ≤ k - 1 by omega))
      rw [hk1_cast] at h2
      linarith
    -- Second term via log(k+2) <= (6/5) log k and 1/k <= log k - log(k-1)
    have hlog_k2 : Real.log ((k : ℝ) + 2) ≤ (6 / 5 : ℝ) * Real.log (k : ℝ) := by
      have hle2k : (k : ℝ) + 2 ≤ 2 * (k : ℝ) := by
        have : (500 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk500
        linarith
      have h1 := Real.log_le_log (by positivity) hle2k
      rw [Real.log_mul (by norm_num) (ne_of_gt hkpos)] at h1
      linarith [log_two_lt_bound]
    have hlog_k2_nn : 0 ≤ Real.log ((k : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hp2 : (5 / 2 : ℝ) * (Real.log ((k : ℝ) + 2)) ^ 2 *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        (18 / 5 : ℝ) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) := by
      have hsq : (5 / 2 : ℝ) * (Real.log ((k : ℝ) + 2)) ^ 2 ≤
          (18 / 5 : ℝ) * (Real.log (k : ℝ)) ^ 2 := by nlinarith
      have h1 : (5 / 2 : ℝ) * (Real.log ((k : ℝ) + 2)) ^ 2 *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
          (18 / 5 : ℝ) * (1 / (k : ℝ)) := by
        calc (5 / 2 : ℝ) * (Real.log ((k : ℝ) + 2)) ^ 2 *
              (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))
            ≤ (18 / 5 : ℝ) * (Real.log (k : ℝ)) ^ 2 *
              (1 / ((k : ℝ) * (Real.log (k : ℝ)) ^ 2)) :=
              mul_le_mul hsq hdle hdnn (by positivity)
          _ = (18 / 5 : ℝ) * (1 / (k : ℝ)) := by field_simp [ne_of_gt hLkpos, ne_of_gt hkpos]
      have hk1pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < k - 1 by omega)
      have hstep := Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
      rw [Real.log_div (ne_of_gt hk1pos) (ne_of_gt hkpos)] at hstep
      have hcalc : ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by
        field_simp [ne_of_gt hkpos]; linarith [hk1_cast]
      linarith
    linarith
  have hsum_le :
      ∑ k ∈ Finset.Ico 500 N,
        Chebyshev.theta (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      (1106 / 1000 : ℝ) * majG (N : ℝ) + (18 / 5 : ℝ) * Real.log (N : ℝ) +
        37 / Real.log (500 : ℝ) := by
    have h1 := Finset.sum_le_sum hterm
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have htel1 : ∑ k ∈ Finset.Ico 500 N, (majG (k : ℝ) - majG ((k - 1 : ℕ) : ℝ)) =
        majG ((N - 1 : ℕ) : ℝ) - majG (499 : ℝ) := by
      have hshift : ∑ k ∈ Finset.Ico 500 N, (majG (k : ℝ) - majG ((k - 1 : ℕ) : ℝ)) =
          ∑ j ∈ Finset.Ico 499 (N - 1), (majG ((j + 1 : ℕ) : ℝ) - majG (j : ℝ)) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_Ico] at hk
          have : k - 1 + 1 = k := by omega
          rw [this]
      rw [hshift, sum_Ico_telescope (fun j => majG (j : ℝ)) 499 (N - 1) (by omega)]
      simp only [Nat.cast_ofNat]
    have htel2 : ∑ k ∈ Finset.Ico 500 N, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
        Real.log ((N - 1 : ℕ) : ℝ) - Real.log (499 : ℝ) := by
      have hshift : ∑ k ∈ Finset.Ico 500 N, (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
          ∑ j ∈ Finset.Ico 499 (N - 1), (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; simp only [Finset.mem_Ico] at hk
          have : k - 1 + 1 = k := by omega
          rw [this]
      rw [hshift, sum_Ico_telescope (fun j => Real.log (j : ℝ)) 499 (N - 1) (by omega)]
      simp only [Nat.cast_ofNat]
    have htel3 : ∑ k ∈ Finset.Ico 500 N,
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        1 / Real.log (500 : ℝ) - 1 / Real.log (N : ℝ) := by
      have hneg := sum_Ico_telescope (fun j => -(1 / Real.log (j : ℝ))) 500 N hN500
      have heq : ∑ k ∈ Finset.Ico 500 N,
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.Ico 500 N, (-(1 / Real.log ((k + 1 : ℕ) : ℝ)) - -(1 / Real.log (k : ℝ))) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [heq, hneg]
      simp only [Nat.cast_ofNat]
      ring
    rw [htel1, htel2, htel3] at h1
    have hG1 : majG ((N - 1 : ℕ) : ℝ) ≤ majG (N : ℝ) :=
      majG_mono (by exact_mod_cast (show 499 ≤ N - 1 by omega))
        (by exact_mod_cast (Nat.sub_le N 1))
    have hG499 : 0 ≤ majG (499 : ℝ) := by
      unfold majG
      have : 0 < Real.log (499 : ℝ) := by linarith [log_499_gt_six]
      positivity
    have hL1 : Real.log ((N - 1 : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < N - 1 by omega))
        (by exact_mod_cast (Nat.sub_le N 1))
    have hL499 : 0 ≤ Real.log (499 : ℝ) := by linarith [log_499_gt_six]
    have hinvN : 0 ≤ 1 / Real.log (N : ℝ) := by positivity
    have h37eq : (37 : ℝ) * (1 / Real.log (500 : ℝ)) = 37 / Real.log (500 : ℝ) := by ring
    linarith
  -- Bound theta(N) / log N
  have hthN := theta_le_cheb N
  have hlogN2 : Real.log ((N : ℝ) + 2) ≤ (6 / 5 : ℝ) * Real.log (N : ℝ) := by
    have hle : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by
      have : (90001 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (ne_of_gt hNr)] at h1
    linarith [log_two_lt_bound]
  have hlogN2_nn : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hthN_div : Chebyshev.theta (N : ℝ) / Real.log (N : ℝ) ≤
      (1106 / 1000 : ℝ) * (N : ℝ) / Real.log (N : ℝ) +
      (18 / 5 : ℝ) * Real.log (N : ℝ) + 37 / Real.log (N : ℝ) := by
    have hsq : (5 / 2 : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 ≤
        (18 / 5 : ℝ) * (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hLNpos : 0 < Real.log (N : ℝ) := by linarith
    calc Chebyshev.theta (N : ℝ) / Real.log (N : ℝ)
        ≤ ((1106 / 1000 : ℝ) * (N : ℝ) + (18 / 5 : ℝ) * (Real.log (N : ℝ)) ^ 2 + 37) /
            Real.log (N : ℝ) := div_le_div_of_nonneg_right (by linarith) (le_of_lt hLNpos)
      _ = (1106 / 1000 : ℝ) * (N : ℝ) / Real.log (N : ℝ) +
            (18 / 5 : ℝ) * Real.log (N : ℝ) + 37 / Real.log (N : ℝ) := by
          field_simp [ne_of_gt hLNpos]
  have h37_500 : 37 / Real.log (500 : ℝ) ≤ 37 / 6 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hL500)
  have h37_N : 37 / Real.log (N : ℝ) ≤ 37 / 11 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_of_lt hLN11)
  have hpiN : (Nat.primeCounting N : ℝ) ≤
      105 + (1106 / 1000 : ℝ) * (N : ℝ) / Real.log (N : ℝ) +
      (1106 / 1000 : ℝ) * majG (N : ℝ) + 8 * Real.log (N : ℝ) := by
    linarith
  rw [div_le_iff₀ hNr]
  unfold majG at hpiN
  unfold upperRatio
  have hmul : (105 / (N : ℝ) +
      (1106 / 1000 : ℝ) *
        (1 / Real.log (N : ℝ) + 1 / (Real.log (N : ℝ)) ^ 2 +
          3 / (Real.log (N : ℝ)) ^ 3 + 12 / (Real.log (N : ℝ)) ^ 4) +
      8 * Real.log (N : ℝ) / (N : ℝ)) * (N : ℝ) =
      105 + (1106 / 1000 : ℝ) * (N : ℝ) / Real.log (N : ℝ) +
      (1106 / 1000 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
        3 * (N : ℝ) / (Real.log (N : ℝ)) ^ 3 + 12 * (N : ℝ) / (Real.log (N : ℝ)) ^ 4) +
      8 * Real.log (N : ℝ) := by
    field_simp [ne_of_gt hNr]
    ring
  linarith

private lemma log_div_self_antitone {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · have hd : ∀ t : ℝ, 3 ≤ t → HasDerivAt (fun u => Real.log u / u) ((1 - Real.log t) / t ^ 2) t := by
      intro t ht
      have htne : t ≠ 0 := by linarith
      exact ((Real.hasDerivAt_log htne).fun_div (hasDerivAt_id' t) htne).congr_deriv (by
        rw [inv_mul_cancel₀ htne, mul_one])
    have hcont : ContinuousOn (fun u => Real.log u / u) (Set.Icc x y) :=
      fun t ht => (hd t (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo x y,
        HasDerivAt (fun u => Real.log u / u) ((1 - Real.log t) / t ^ 2) t :=
      fun t ht => hd t (by linarith [ht.1])
    obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope (fun u => Real.log u / u) _ hlt hcont hdiff
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h1lt : (1 : ℝ) < Real.log c := by
      have h1 : (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      rw [h1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith [hc.1])
    have hnonpos : (1 - Real.log c) / c ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg c)
    have hsub : 0 < y - x := sub_pos.mpr hlt
    rw [eq_div_iff (ne_of_gt hsub)] at heq
    nlinarith

private lemma upperRatio_antitone {x y : ℝ} (hx : 90001 ≤ x) (hxy : x ≤ y) :
    upperRatio y ≤ upperRatio x := by
  unfold upperRatio
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  have hLx : 0 < Real.log x := by
    have := Real.log_le_log (by norm_num) hx
    linarith [log_90001_gt_eleven]
  have hLxy : Real.log x ≤ Real.log y := Real.log_le_log hxpos hxy
  have hLy : 0 < Real.log y := lt_of_lt_of_le hLx hLxy
  have h1 : 105 / y ≤ 105 / x := div_le_div_of_nonneg_left (by norm_num) hxpos hxy
  have h2 : 1 / Real.log y ≤ 1 / Real.log x := one_div_le_one_div_of_le hLx hLxy
  have h3 : 1 / (Real.log y) ^ 2 ≤ 1 / (Real.log x) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (le_of_lt hLx) hLxy 2)
  have h4 : 3 / (Real.log y) ^ 3 ≤ 3 / (Real.log x) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (le_of_lt hLx) hLxy 3)
  have h5 : 12 / (Real.log y) ^ 4 ≤ 12 / (Real.log x) ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (le_of_lt hLx) hLxy 4)
  have h6 : 8 * Real.log y / y ≤ 8 * Real.log x / x := by
    have := log_div_self_antitone (by linarith) hxy
    linarith [show 8 * Real.log y / y = 8 * (Real.log y / y) by ring,
              show 8 * Real.log x / x = 8 * (Real.log x / x) by ring]
  linarith

/-! ### Part 4: Generic bucket step and final assembly -/

private lemma bucket_step (lo hi minN p num : ℕ)
    (hmem : (lo, hi, num) ∈ bucketsData) (hhi300 : hi ≤ 300)
    (hminN : 90001 ≤ minN) (hminN_hi : minN < 2 ^ 19)
    (hpow : 16 ^ (p / 4) * 2 ^ (p % 4) ≤ minN ^ 20) (hppos : 0 < p)
    (hL : (105 : ℝ) / (minN : ℝ) +
      (1106 / 1000 : ℝ) *
        (1 / ((p : ℝ) / 20 * (6931471803 / 10000000000 : ℝ)) +
         1 / ((p : ℝ) / 20 * (6931471803 / 10000000000 : ℝ)) ^ 2 +
         3 / ((p : ℝ) / 20 * (6931471803 / 10000000000 : ℝ)) ^ 3 +
         12 / ((p : ℝ) / 20 * (6931471803 / 10000000000 : ℝ)) ^ 4) +
      8 * (132 / 10 : ℝ) / (minN : ℝ) < (num : ℝ) / 100000)
    (d v : ℕ) (hlo : lo ≤ d) (hhi : d ≤ hi) (hdpos : 1 ≤ d) (hvpos : 1 ≤ v)
    (hN : minN ≤ (d * v) ^ 2) :
    Nat.primeCounting ((d * v) ^ 2) < Nat.primeCounting (d ^ 2) * v ^ 2 := by
  have hN90 : 90001 ≤ (d * v) ^ 2 := le_trans hminN hN
  have h1 := primeCounting_div_le_upperRatio ((d * v) ^ 2) hN90
  have h2 := upperRatio_antitone (x := (minN : ℝ)) (y := (((d * v) ^ 2 : ℕ) : ℝ))
    (by exact_mod_cast hminN) (by exact_mod_cast hN)
  set L0 : ℝ := (p : ℝ) / 20 * (6931471803 / 10000000000 : ℝ)
  have hL0pos : 0 < L0 := by positivity
  have hLlo : L0 ≤ Real.log (minN : ℝ) := by
    have hpow2 : 2 ^ p ≤ minN ^ 20 := by
      have heq : (2 : ℕ) ^ p = 16 ^ (p / 4) * 2 ^ (p % 4) := by
        rw [show (16 : ℕ) = 2 ^ 4 by decide, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
      omega
    have hpowr : ((2 : ℝ) ^ p) ≤ ((minN : ℝ) ^ 20) := by exact_mod_cast hpow2
    have hlog := Real.log_le_log (by positivity) hpowr
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have h2gt := log_two_gt_bound
    have hpr : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hppos
    have : (p : ℝ) * (6931471803 / 10000000000 : ℝ) ≤ 20 * Real.log (minN : ℝ) := by nlinarith
    linarith [show L0 = (p : ℝ) * (6931471803 / 10000000000 : ℝ) / 20 by ring]
  have hLhi : Real.log (minN : ℝ) ≤ 132 / 10 := by
    have hlt : (minN : ℝ) < (2 : ℝ) ^ 19 := by exact_mod_cast hminN_hi
    have hlog := Real.log_le_log (by positivity) (le_of_lt hlt)
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith [log_two_lt_bound]
  have hU : upperRatio (minN : ℝ) < (num : ℝ) / 100000 := by
    unfold upperRatio
    have hminNpos : (0 : ℝ) < (minN : ℝ) := by positivity
    have ha : 1 / Real.log (minN : ℝ) ≤ 1 / L0 := one_div_le_one_div_of_le hL0pos hLlo
    have hb : 1 / (Real.log (minN : ℝ)) ^ 2 ≤ 1 / L0 ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (le_of_lt hL0pos) hLlo 2)
    have hc : 3 / (Real.log (minN : ℝ)) ^ 3 ≤ 3 / L0 ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (le_of_lt hL0pos) hLlo 3)
    have hd : 12 / (Real.log (minN : ℝ)) ^ 4 ≤ 12 / L0 ^ 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (le_of_lt hL0pos) hLlo 4)
    have he : 8 * Real.log (minN : ℝ) / (minN : ℝ) ≤ 8 * (132 / 10 : ℝ) / (minN : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hminNpos)
    linarith
  have hratio_lt : (Nat.primeCounting ((d * v) ^ 2) : ℝ) / (((d * v) ^ 2 : ℕ) : ℝ) <
      (num : ℝ) / 100000 := lt_of_le_of_lt (le_trans h1 h2) hU
  have hlb := bucket_lower_bound lo hi num hmem hhi300 d hlo hhi
  have hlbr : (num : ℝ) * ((d : ℝ) ^ 2) ≤ 100000 * (Nat.primeCounting (d ^ 2) : ℝ) := by
    exact_mod_cast hlb
  have hdvpos : (0 : ℝ) < (((d * v) ^ 2 : ℕ) : ℝ) := by positivity
  have hlt1 : (Nat.primeCounting ((d * v) ^ 2) : ℝ) <
      (num : ℝ) / 100000 * (((d * v) ^ 2 : ℕ) : ℝ) := (div_lt_iff₀ hdvpos).mp hratio_lt
  have hdv_eq : (((d * v) ^ 2 : ℕ) : ℝ) = (d : ℝ) ^ 2 * (v : ℝ) ^ 2 := by
    push_cast; ring
  have hlt2 : (Nat.primeCounting ((d * v) ^ 2) : ℝ) <
      (Nat.primeCounting (d ^ 2) : ℝ) * (v : ℝ) ^ 2 := by
    rw [hdv_eq] at hlt1
    have hv2nn : (0 : ℝ) ≤ (v : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  exact_mod_cast hlt2

end OMA.R_mo_301662_R1_H1_R1_Proof

open OMA.R_mo_301662_R1_H1_R1_Proof in
theorem OMA.solution : OMA.R_mo_301662_R1_H1_R1.H1 := by
  intro d v hd300 hd2 hv2
  apply ne_of_lt
  by_cases hsmall : d * v ≤ 300
  · exact small_pairs_lt d v hd2 hv2 hsmall
  · have hN90 : 90001 ≤ (d * v) ^ 2 := by
      have : 301 ≤ d * v := by omega
      nlinarith
    have h4d2 : ∀ lo : ℕ, lo ≤ d → 4 * lo ^ 2 ≤ (d * v) ^ 2 := by
      intro lo hlo
      have : 2 * lo ≤ d * v := by nlinarith
      nlinarith
    by_cases h1 : d ≤ 156
    · exact bucket_step 2 156 90001 329 11102 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h1 (by omega) (by omega) hN90
    by_cases h2 : d ≤ 160
    · exact bucket_step 157 160 98596 331 11007 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h2 (by omega) (by omega)
        (by have := h4d2 157 (by omega); omega)
    by_cases h3 : d ≤ 166
    · exact bucket_step 161 166 103684 333 10923 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h3 (by omega) (by omega)
        (by have := h4d2 161 (by omega); omega)
    by_cases h4 : d ≤ 172
    · exact bucket_step 167 172 111556 335 10853 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h4 (by omega) (by omega)
        (by have := h4d2 167 (by omega); omega)
    by_cases h5 : d ≤ 178
    · exact bucket_step 173 178 119716 337 10753 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h5 (by omega) (by omega)
        (by have := h4d2 173 (by omega); omega)
    by_cases h6 : d ≤ 187
    · exact bucket_step 179 187 128164 339 10669 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h6 (by omega) (by omega)
        (by have := h4d2 179 (by omega); omega)
    by_cases h7 : d ≤ 196
    · exact bucket_step 188 196 141376 342 10547 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h7 (by omega) (by omega)
        (by have := h4d2 188 (by omega); omega)
    by_cases h8 : d ≤ 203
    · exact bucket_step 197 203 155236 344 10466 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h8 (by omega) (by omega)
        (by have := h4d2 197 (by omega); omega)
    by_cases h9 : d ≤ 212
    · exact bucket_step 204 212 166464 346 10388 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h9 (by omega) (by omega)
        (by have := h4d2 204 (by omega); omega)
    by_cases h10 : d ≤ 222
    · exact bucket_step 213 222 181476 349 10277 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h10 (by omega) (by omega)
        (by have := h4d2 213 (by omega); omega)
    by_cases h11 : d ≤ 234
    · exact bucket_step 223 234 198916 352 10171 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h11 (by omega) (by omega)
        (by have := h4d2 223 (by omega); omega)
    by_cases h12 : d ≤ 247
    · exact bucket_step 235 247 220900 355 10075 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h12 (by omega) (by omega)
        (by have := h4d2 235 (by omega); omega)
    by_cases h13 : d ≤ 260
    · exact bucket_step 248 260 246016 358 9963 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h13 (by omega) (by omega)
        (by have := h4d2 248 (by omega); omega)
    by_cases h14 : d ≤ 273
    · exact bucket_step 261 273 272484 361 9863 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h14 (by omega) (by omega)
        (by have := h4d2 261 (by omega); omega)
    by_cases h15 : d ≤ 283
    · exact bucket_step 274 283 300304 363 9791 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h15 (by omega) (by omega)
        (by have := h4d2 274 (by omega); omega)
    by_cases h16 : d ≤ 293
    · exact bucket_step 284 293 322624 365 9731 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) h16 (by omega) (by omega)
        (by have := h4d2 284 (by omega); omega)
    · exact bucket_step 294 300 345744 367 9681 (by decide) (by omega) (by omega) (by decide)
        (by decide) (by omega) (by norm_num) d v (by omega) hd300 (by omega) (by omega)
        (by have := h4d2 294 (by omega); omega)
