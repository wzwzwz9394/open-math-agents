import OMAReductions.R_oeis_a141406_R2_H3_R1

namespace A141406H1

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]

lemma smallPrimes_all_prime : ∀ q ∈ smallPrimes, q.Prime ∧ q ≤ 241 := by
  decide +kernel

lemma prime_lt_251_mem : ∀ q : Fin 251, q.val.Prime → q.val ∈ smallPrimes := by
  decide +kernel

lemma one_shl (n : ℕ) : (1 : ℕ) <<< n = 2 ^ n := by
  rw [Nat.shiftLeft_eq, one_mul]

lemma testBit_iff_div_mod (x m : ℕ) : x.testBit m = true ↔ (x / 2 ^ m) % 2 = 1 := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases h : (x / 2 ^ m) % 2 with
  | zero => simp
  | succ k =>
    have hlt : (x / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk
    simp

lemma testBit_add_two_pow {a n m : ℕ} (ha : a < 2 ^ n) :
    (a + 2 ^ n).testBit m = true ↔ a.testBit m = true ∨ m = n := by
  rw [testBit_iff_div_mod, testBit_iff_div_mod]
  by_cases hlt : m < n
  · have hpow : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    have hdiv : (a + 2 ^ n) / 2 ^ m = a / 2 ^ m + 2 ^ (n - m) := by
      rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
    have heven : 2 ^ (n - m) % 2 = 0 := by
      have hsub : n - m = (n - m - 1) + 1 := by omega
      rw [hsub, pow_succ]
      omega
    rw [hdiv]
    constructor <;> intro h <;> omega
  · by_cases heq : m = n
    · subst heq
      have hdiv0 : a / 2 ^ m = 0 := Nat.div_eq_of_lt ha
      have hdiv1 : (a + 2 ^ m) / 2 ^ m = 1 := by
        rw [Nat.add_div_right _ (by positivity), hdiv0]
      rw [hdiv1]
      simp
    · have hgt : n < m := by omega
      have hle : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hgt
      have hsum_lt : a + 2 ^ n < 2 ^ m := by
        calc a + 2 ^ n < 2 ^ n + 2 ^ n := Nat.add_lt_add_right ha _
          _ = 2 ^ (n + 1) := by rw [pow_succ]; omega
          _ ≤ 2 ^ m := hle
      have ha_lt : a < 2 ^ m := lt_trans ha (Nat.pow_lt_pow_right (by decide) hgt)
      rw [Nat.div_eq_of_lt hsum_lt, Nat.div_eq_of_lt ha_lt]
      simp [heq]

lemma testBit_two_pow_sub_one_true {n m : ℕ} (hm : m < n) :
    ((1 <<< n) - 1).testBit m = true := by
  rw [one_shl, testBit_iff_div_mod]
  have hpow : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hm.le]
  have hnm : 2 ≤ 2 ^ (n - m) := by
    have h1 : 1 ≤ n - m := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (n - m) := Nat.pow_le_pow_right (by decide) h1
  have hposm : 0 < 2 ^ m := by positivity
  have hsplit : 2 ^ n - 1 = (2 ^ m - 1) + 2 ^ m * (2 ^ (n - m) - 1) := by
    rw [hpow, Nat.mul_sub_left_distrib, mul_one]
    have : 2 ^ m ≤ 2 ^ m * 2 ^ (n - m) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hdiv : (2 ^ n - 1) / 2 ^ m = 2 ^ (n - m) - 1 := by
    rw [hsplit, Nat.add_mul_div_left _ _ hposm, Nat.div_eq_of_lt (by omega), zero_add]
  have heven : 2 ^ (n - m) % 2 = 0 := by
    have hsub : n - m = (n - m - 1) + 1 := by omega
    rw [hsub, pow_succ]
    omega
  rw [hdiv]
  omega

lemma testBit_two_pow_sub_one_false {n m : ℕ} (hm : n ≤ m) :
    ((1 <<< n) - 1).testBit m = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [one_shl, testBit_iff_div_mod] at h
  have hle : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hlt : 2 ^ n - 1 < 2 ^ m := by
    have : 0 < 2 ^ n := by positivity
    omega
  rw [Nat.div_eq_of_lt hlt] at h
  omega

def geomMask (q k : ℕ) : ℕ :=
  ((1 <<< (q * k)) - 1) / ((1 <<< q) - 1)

lemma geomMask_mul {q : ℕ} (hq : 0 < q) (k : ℕ) :
    geomMask q k * (2 ^ q - 1) = 2 ^ (q * k) - 1 := by
  induction k with
  | zero =>
    simp [geomMask]
  | succ k ih =>
    have h2q : 2 ≤ 2 ^ q := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
    have hd : 0 < 2 ^ q - 1 := by omega
    have hpow : 2 ^ (q * (k + 1)) = 2 ^ (q * k) * 2 ^ q := by
      rw [Nat.mul_succ, pow_add]
    have h1 : 1 ≤ 2 ^ (q * k) := Nat.one_le_pow _ 2 (by decide)
    have h2 : 2 ^ (q * k) ≤ 2 ^ (q * k) * 2 ^ q := Nat.le_mul_of_pos_right _ (by omega)
    have hprod : (geomMask q k + 2 ^ (q * k)) * (2 ^ q - 1) = 2 ^ (q * (k + 1)) - 1 := by
      rw [Nat.add_mul, ih, Nat.mul_sub_left_distrib, mul_one, hpow]
      omega
    have hstep : geomMask q (k + 1) = geomMask q k + 2 ^ (q * k) := by
      conv_lhs => unfold geomMask
      rw [one_shl, one_shl, ← hprod, Nat.mul_div_cancel _ hd]
    rw [hstep, hprod]

lemma geomMask_succ {q : ℕ} (hq : 0 < q) (k : ℕ) :
    geomMask q (k + 1) = geomMask q k + 2 ^ (q * k) := by
  have h2q : 2 ≤ 2 ^ q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq
  have hd : 0 < 2 ^ q - 1 := by omega
  have h1 := geomMask_mul hq (k + 1)
  have h0 := geomMask_mul hq k
  have hpow : 2 ^ (q * (k + 1)) = 2 ^ (q * k) * 2 ^ q := by
    rw [Nat.mul_succ, pow_add]
  have hp1 : 1 ≤ 2 ^ (q * k) := Nat.one_le_pow _ 2 (by decide)
  have hp2 : 2 ^ (q * k) ≤ 2 ^ (q * k) * 2 ^ q := Nat.le_mul_of_pos_right _ (by omega)
  have hprod : (geomMask q k + 2 ^ (q * k)) * (2 ^ q - 1) = 2 ^ (q * (k + 1)) - 1 := by
    rw [Nat.add_mul, h0, Nat.mul_sub_left_distrib, mul_one, hpow]
    omega
  exact Nat.eq_of_mul_eq_mul_right hd (h1.trans hprod.symm)

lemma geomMask_lt {q : ℕ} (_hq : 0 < q) (k : ℕ) :
    geomMask q k < 2 ^ (q * k) := by
  have h1 : 1 ≤ 2 ^ (q * k) := Nat.one_le_pow _ 2 (by decide)
  have hle : geomMask q k ≤ 2 ^ (q * k) - 1 := by
    unfold geomMask
    rw [one_shl, one_shl]
    exact Nat.div_le_self _ _
  omega

lemma geomMask_testBit {q : ℕ} (hq : 0 < q) (k m : ℕ) :
    (geomMask q k).testBit m = true ↔ q ∣ m ∧ m < q * k := by
  induction k with
  | zero =>
    simp [geomMask]
  | succ k ih =>
    rw [geomMask_succ hq k, testBit_add_two_pow (geomMask_lt hq k), ih]
    constructor
    · rintro (⟨hdvd, hlt⟩ | rfl)
      · exact ⟨hdvd, lt_trans hlt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self k) hq)⟩
      · exact ⟨⟨k, rfl⟩, Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self k) hq⟩
    · rintro ⟨⟨t, rfl⟩, hlt⟩
      have ht : t < k + 1 := Nat.lt_of_mul_lt_mul_left hlt
      by_cases htk : t < k
      · exact Or.inl ⟨⟨t, rfl⟩, Nat.mul_lt_mul_of_pos_left htk hq⟩
      · have heq : t = k := by omega
        subst heq
        exact Or.inr rfl

def multMask (q : ℕ) : ℕ :=
  (geomMask q (60000 / q)) <<< (2 * q)

lemma multMask_testBit {q m : ℕ} (hq : 0 < q) (hm : m < 60000) :
    (multMask q).testBit m = true ↔ 2 * q ≤ m ∧ q ∣ m := by
  unfold multMask
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, geomMask_testBit hq]
  constructor
  · rintro ⟨hle, ⟨t, ht⟩, _⟩
    refine ⟨hle, ⟨t + 2, ?_⟩⟩
    rw [Nat.mul_add]
    omega
  · rintro ⟨hle, ⟨t, rfl⟩⟩
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have : t ≤ 1 := by omega
      have : q * t ≤ q * 1 := Nat.mul_le_mul_left q this
      omega
    have hdiv_bound : 60000 < q * (60000 / q) + q := by
      have hdm := Nat.div_add_mod 60000 q
      have hmod := Nat.mod_lt 60000 hq
      omega
    refine ⟨hle, ⟨t - 2, ?_⟩, ?_⟩
    · rw [Nat.mul_sub_left_distrib]
      omega
    · omega

def compMaskAux : List ℕ → ℕ
  | [] => 3
  | q :: qs => multMask q ||| compMaskAux qs

lemma compMaskAux_testBit (L : List ℕ) (hpos : ∀ q ∈ L, 0 < q) {m : ℕ} (hm : m < 60000) :
    (compMaskAux L).testBit m = true ↔ m < 2 ∨ ∃ q ∈ L, 2 * q ≤ m ∧ q ∣ m := by
  induction L with
  | nil =>
    simp only [compMaskAux, List.not_mem_nil, false_and, exists_false, or_false]
    by_cases h0 : m = 0
    · subst h0; decide
    · by_cases h1 : m = 1
      · subst h1; decide
      · have hge : 2 ≤ m := by omega
        rw [testBit_iff_div_mod]
        have hlt : 3 < 2 ^ m := by
          have : 4 ≤ 2 ^ m := by
            calc 4 = 2 ^ 2 := by norm_num
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hge
          omega
        rw [Nat.div_eq_of_lt hlt]
        omega
  | cons q qs ih =>
    simp only [compMaskAux, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    have hq : 0 < q := hpos q (by simp)
    have hqs : ∀ r ∈ qs, 0 < r := fun r hr => hpos r (by simp [hr])
    rw [multMask_testBit hq hm, ih hqs]
    constructor
    · rintro (h | h | ⟨r, hr, h2, hd⟩)
      · exact Or.inr ⟨q, Or.inl rfl, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨r, Or.inr hr, h2, hd⟩
    · rintro (h | ⟨r, rfl | hr, h2, hd⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl ⟨h2, hd⟩
      · exact Or.inr (Or.inr ⟨r, hr, h2, hd⟩)

def primeMask : ℕ :=
  let M := (1 <<< 60000) - 1
  M ^^^ (compMaskAux smallPrimes &&& M)

lemma primeMask_testBit {m : ℕ} (hm : m < 60000) :
    primeMask.testBit m = true ↔ m.Prime := by
  unfold primeMask
  dsimp only
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_two_pow_sub_one_true hm, Bool.and_true]
  have hcomp := compMaskAux_testBit smallPrimes (fun q hq => (smallPrimes_all_prime q hq).1.pos) hm
  cases hc : (compMaskAux smallPrimes).testBit m
  · simp only [Bool.xor_false, true_iff]
    have hnot : ¬ (m < 2 ∨ ∃ q ∈ smallPrimes, 2 * q ≤ m ∧ q ∣ m) := by
      intro h
      have ht := hcomp.mpr h
      rw [hc] at ht
      cases ht
    have hm2 : 2 ≤ m := by omega
    by_contra hnp
    have hqp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hqd : m.minFac ∣ m := Nat.minFac_dvd m
    have hqsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hqlt : m.minFac < 251 := by nlinarith
    have hqmem : m.minFac ∈ smallPrimes := prime_lt_251_mem ⟨m.minFac, hqlt⟩ hqp
    have h2q : 2 * m.minFac ≤ m := by
      have : 2 ≤ m.minFac := hqp.two_le
      nlinarith
    exact hnot (Or.inr ⟨m.minFac, hqmem, h2q, hqd⟩)
  · simp only [Bool.xor_true, Bool.not_true, Bool.false_eq_true, false_iff]
    intro hp
    rcases hcomp.mp hc with hlt | ⟨q, hqmem, h2q, hqd⟩
    · exact absurd hp.two_le (by omega)
    · have hqp := (smallPrimes_all_prime q hqmem).1
      have heq : q = m := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hqd
      have hqpos : 0 < q := hqp.pos
      omega

def pop8 (b : ℕ) : ℕ :=
  (b &&& 1) + ((b >>> 1) &&& 1) + ((b >>> 2) &&& 1) + ((b >>> 3) &&& 1) +
  ((b >>> 4) &&& 1) + ((b >>> 5) &&& 1) + ((b >>> 6) &&& 1) + ((b >>> 7) &&& 1)

lemma shr_and_one (x k : ℕ) : (x >>> k) &&& 1 = if x.testBit k then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  cases h : x.testBit k
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : (x / 2 ^ k) % 2 ≠ 1 := by
      intro h1
      have ht := (testBit_iff_div_mod x k).mpr h1
      rw [h] at ht
      cases ht
    have hlt : (x / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega
  · simp only [↓reduceIte]
    exact (testBit_iff_div_mod x k).mp h

lemma pop8_eq_sum (b : ℕ) :
    pop8 b = ∑ k ∈ Finset.range 8, if b.testBit k then 1 else 0 := by
  unfold pop8
  have h0 : b &&& 1 = (b >>> 0) &&& 1 := by simp
  rw [h0]
  simp only [shr_and_one, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

def countBits (x len : ℕ) : ℕ :=
  if len ≤ 8 then pop8 (x &&& ((1 <<< len) - 1))
  else
    let h := len / 2
    countBits (x &&& ((1 <<< h) - 1)) h + countBits (x >>> h) (len - h)
termination_by len

lemma countBits_spec (len x : ℕ) :
    countBits x len = ((Finset.range len).filter (fun i => x.testBit i = true)).card := by
  induction len using Nat.strong_induction_on generalizing x with
  | h len ih =>
    rw [countBits]
    split_ifs with hle
    · rw [pop8_eq_sum]
      set y := x &&& ((1 <<< len) - 1)
      have hsplit := (Finset.sum_range_add_sum_Ico (fun k => if y.testBit k then 1 else 0) hle).symm
      rw [hsplit]
      have hzero : ∑ k ∈ Finset.Ico len 8, (if y.testBit k then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hkl : len ≤ k := (Finset.mem_Ico.mp hk).1
        have hf : y.testBit k = false := by
          dsimp only [y]
          rw [Nat.testBit_and, testBit_two_pow_sub_one_false hkl, Bool.and_false]
        simp [hf]
      have hcongr : ∑ k ∈ Finset.range len, (if y.testBit k then 1 else 0) =
          ∑ k ∈ Finset.range len, (if x.testBit k then 1 else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkl : k < len := Finset.mem_range.mp hk
        have heq : y.testBit k = x.testBit k := by
          dsimp only [y]
          rw [Nat.testBit_and, testBit_two_pow_sub_one_true hkl, Bool.and_true]
        rw [heq]
      rw [hzero, add_zero, hcongr, Finset.sum_boole]
      simp
    · set h := len / 2
      have hh1 : h < len := by omega
      have hh2 : len - h < len := by omega
      dsimp only
      rw [ih h hh1 (x &&& ((1 <<< h) - 1)), ih (len - h) hh2 (x >>> h)]
      have hleft : (Finset.range h).filter (fun i => (x &&& ((1 <<< h) - 1)).testBit i = true) =
          (Finset.range h).filter (fun i => x.testBit i = true) := by
        refine Finset.filter_congr fun i hi => ?_
        rw [Nat.testBit_and, testBit_two_pow_sub_one_true (Finset.mem_range.mp hi), Bool.and_true]
      have hright : ((Finset.range (len - h)).filter (fun i => (x >>> h).testBit i = true)).card =
          ((Finset.Ico h len).filter (fun i => x.testBit i = true)).card := by
        refine Finset.card_bij (fun i _ => h + i) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hsh := hi.2
          rw [Nat.testBit_shiftRight] at hsh
          exact hsh
        · intro a _ b _ hab
          omega
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_Ico] at hj
          refine ⟨j - h, ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_range, Nat.testBit_shiftRight,
            Nat.add_sub_cancel' hj.1.1]
          exact ⟨by omega, hj.2⟩
      rw [hleft, hright]
      have hdisj : Disjoint ((Finset.range h).filter (fun i => x.testBit i = true))
          ((Finset.Ico h len).filter (fun i => x.testBit i = true)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have := Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi2).1).1
        omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      by_cases hb : x.testBit i = true
      · simp [hb]; omega
      · simp [hb]

lemma count_prime_step {lo hi : ℕ} (hle : lo ≤ hi) (hhi : hi ≤ 60000) :
    Nat.count Nat.Prime hi = Nat.count Nat.Prime lo + countBits (primeMask >>> lo) (hi - lo) := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, countBits_spec]
  have hright : ((Finset.range (hi - lo)).filter (fun i => (primeMask >>> lo).testBit i = true)).card =
      ((Finset.Ico lo hi).filter (fun m => m.Prime)).card := by
    refine Finset.card_bij (fun i _ => lo + i) ?_ ?_ ?_
    · intro i hi'
      rw [Finset.mem_filter, Finset.mem_range] at hi'
      rw [Finset.mem_filter, Finset.mem_Ico]
      have hsh := hi'.2
      rw [Nat.testBit_shiftRight] at hsh
      exact ⟨⟨by omega, by omega⟩, (primeMask_testBit (by omega)).mp hsh⟩
    · intro a _ b _ hab
      omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Ico] at hm
      refine ⟨m - lo, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range, Nat.testBit_shiftRight,
        Nat.add_sub_cancel' hm.1.1]
      exact ⟨by omega, (primeMask_testBit (by omega)).mpr hm.2⟩
  rw [hright]
  have hdisj : Disjoint ((Finset.range lo).filter (fun m => m.Prime))
      ((Finset.Ico lo hi).filter (fun m => m.Prime)) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    have := Finset.mem_range.mp (Finset.mem_filter.mp hm1).1
    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm2).1).1
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext m
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  by_cases hp : m.Prime
  · simp [hp]; omega
  · simp [hp]

def checkpoints : List (ℕ × ℕ × ℕ × ℕ) := [
  (25, 101, 235, 236), (26, 103, 237, 238), (28, 109, 242, 243), (29, 113, 245, 246),
  (30, 127, 247, 248), (31, 131, 250, 250), (32, 137, 252, 253), (33, 139, 254, 255),
  (34, 149, 256, 257), (35, 151, 258, 259), (36, 157, 260, 261), (37, 163, 262, 263),
  (38, 167, 264, 265), (39, 173, 266, 267), (41, 181, 269, 270), (43, 193, 272, 273),
  (45, 199, 276, 277), (46, 211, 277, 278), (47, 223, 279, 280), (49, 229, 282, 283),
  (52, 241, 286, 287), (54, 257, 289, 290), (57, 271, 292, 293), (61, 293, 297, 298),
  (65, 317, 302, 303), (67, 337, 304, 305), (70, 353, 307, 308), (73, 373, 310, 311),
  (77, 397, 314, 315), (81, 421, 317, 318), (86, 449, 322, 323), (91, 479, 326, 327),
  (96, 509, 329, 330), (100, 547, 332, 333), (105, 577, 336, 337), (112, 617, 341, 342),
  (120, 661, 345, 346), (127, 719, 350, 350), (136, 773, 354, 355), (145, 839, 359, 360),
  (154, 907, 363, 364), (163, 971, 367, 368), (174, 1039, 372, 373), (187, 1123, 377, 378),
  (199, 1223, 382, 383), (215, 1321, 387, 388), (228, 1447, 391, 392), (243, 1549, 396, 397),
  (262, 1669, 401, 402), (280, 1823, 406, 407), (297, 1973, 410, 411), (318, 2113, 415, 416),
  (340, 2293, 420, 421), (366, 2477, 425, 426), (392, 2699, 430, 431), (422, 2927, 436, 437),
  (451, 3191, 441, 442), (481, 3449, 445, 446), (517, 3709, 450, 451), (556, 4027, 456, 457),
  (597, 4391, 461, 462), (640, 4759, 466, 467), (688, 5171, 471, 472), (738, 5623, 476, 477),
  (794, 6091, 481, 482), (854, 6619, 486, 487), (918, 7193, 492, 493), (989, 7829, 497, 498),
  (1061, 8521, 502, 503), (1143, 9227, 507, 508), (1232, 10039, 513, 514), (1327, 10937, 518, 519),
  (1426, 11909, 523, 524), (1539, 12923, 529, 530), (1658, 14071, 534, 535), (1785, 15289, 540, 541),
  (1922, 16631, 545, 546), (2072, 18089, 550, 551), (2229, 19699, 556, 557), (2406, 21467, 561, 562),
  (2595, 23291, 567, 568), (2791, 25309, 572, 573), (3006, 27529, 577, 578), (3237, 29881, 583, 584),
  (3483, 32467, 588, 589), (3753, 35227, 593, 594), (4038, 38273, 598, 599), (4344, 41543, 604, 605),
  (4677, 45053, 609, 610), (5031, 48953, 614, 615), (5414, 53087, 620, 621), (5824, 57467, 625, 626),
  (6001, 59377, 627, 628)
]

def checkCounts (curP curJ : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (j, p, _, _) :: rest =>
    decide (curP ≤ p ∧ p < 60000) &&
    primeMask.testBit p &&
    (curJ + countBits (primeMask >>> curP) (p - curP) == j) &&
    checkCounts p j rest

def checkLogs : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (j, _, aLo, aHi) :: rest =>
    decide ((1 <<< aLo) ≤ (j + 1) ^ 50 ∧ (j + 1) ^ 50 ≤ (1 <<< aHi)) &&
    checkLogs rest

def checkIntervals : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | (j0, p0, aLo0, _) :: (j1, p1, aLo1, aHi1) :: rest =>
    decide (j0 ≤ j1 ∧
            105 * (j1 + 1) * aHi1 * 6932 ≤ 50000000 * p0 ∧
            50000000 * p1 ≤ 125 * (j0 + 1) * aLo0 * 6931) &&
    checkIntervals ((j1, p1, aLo1, aHi1) :: rest)

lemma checkCounts_ok : checkCounts 0 0 checkpoints = true := by
  decide +kernel

lemma checkLogs_ok : checkLogs checkpoints = true := by
  decide +kernel

lemma checkIntervals_ok : checkIntervals checkpoints = true := by
  decide +kernel

lemma nth_of_checkCounts (curP curJ : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ))
    (hcur : Nat.count Nat.Prime curP = curJ)
    (hok : checkCounts curP curJ L = true) :
    ∀ x ∈ L, Nat.nth Nat.Prime x.1 = x.2.1 := by
  induction L generalizing curP curJ with
  | nil => intro x hx; cases hx
  | cons hd tl ih =>
    rcases hd with ⟨j, p, aLo, aHi⟩
    simp only [checkCounts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨hle, hlt⟩, hpM⟩, hcnt⟩, htl⟩
    have hp : p.Prime := (primeMask_testBit hlt).mp hpM
    have hsp := count_prime_step hle hlt.le
    rw [hcur, hcnt] at hsp
    have hnth : Nat.nth Nat.Prime j = p := hsp ▸ Nat.nth_count hp
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hnth
    · exact ih p j hsp htl x hmem

lemma log_ge_of_shl {n a : ℕ} (_hn : 0 < n) (h : (1 <<< a) ≤ n ^ 50) :
    (a : ℝ) * 6931 / 500000 ≤ Real.log (n : ℝ) := by
  rw [one_shl] at h
  have hR : ((2 : ℝ) ^ a) ≤ (n : ℝ) ^ 50 := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  have h2 : (6931 : ℝ) / 10000 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  nlinarith

lemma log_le_of_shl {n a : ℕ} (hn : 0 < n) (h : n ^ 50 ≤ (1 <<< a)) :
    Real.log (n : ℝ) ≤ (a : ℝ) * 6932 / 500000 := by
  rw [one_shl] at h
  have hR : (n : ℝ) ^ 50 ≤ (2 : ℝ) ^ a := by exact_mod_cast h
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hl := Real.log_le_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at hl
  push_cast at hl
  have h2 : Real.log 2 < (6932 : ℝ) / 10000 := by linarith [Real.log_two_lt_d9]
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  nlinarith

lemma logs_of_checkLogs (L : List (ℕ × ℕ × ℕ × ℕ)) (hok : checkLogs L = true) :
    ∀ x ∈ L, (x.2.2.1 : ℝ) * 6931 / 500000 ≤ Real.log ((x.1 + 1 : ℕ) : ℝ) ∧
             Real.log ((x.1 + 1 : ℕ) : ℝ) ≤ (x.2.2.2 : ℝ) * 6932 / 500000 := by
  induction L with
  | nil => intro x hx; cases hx
  | cons hd tl ih =>
    rcases hd with ⟨j, p, aLo, aHi⟩
    simp only [checkLogs, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hlo, hhi⟩, htl⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨log_ge_of_shl (Nat.succ_pos j) hlo, log_le_of_shl (Nat.succ_pos j) hhi⟩
    · exact ih htl x hmem

lemma interval_step {j0 p0 aLo0 j1 p1 aHi1 j : ℕ}
    (hj0 : j0 ≤ j) (hj1 : j ≤ j1)
    (hp0 : Nat.nth Nat.Prime j0 = p0) (hp1 : Nat.nth Nat.Prime j1 = p1)
    (hlog0 : (aLo0 : ℝ) * 6931 / 500000 ≤ Real.log ((j0 + 1 : ℕ) : ℝ))
    (hlog1 : Real.log ((j1 + 1 : ℕ) : ℝ) ≤ (aHi1 : ℝ) * 6932 / 500000)
    (hlo : 105 * (j1 + 1) * aHi1 * 6932 ≤ 50000000 * p0)
    (hhi : 50000000 * p1 ≤ 125 * (j0 + 1) * aLo0 * 6931) :
    1.05 * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) ∧
    (Nat.nth Nat.Prime j : ℝ) ≤ 1.25 * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) := by
  have hmono : Monotone (Nat.nth Nat.Prime) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  have hle_j : ((j + 1 : ℕ) : ℝ) ≤ ((j1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hj1
  have hge_j : ((j0 + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hj0
  have hlog_nn : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
  have hlog_le : Real.log ((j + 1 : ℕ) : ℝ) ≤ Real.log ((j1 + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) hle_j
  have hlog_ge : Real.log ((j0 + 1 : ℕ) : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) hge_j
  constructor
  · have hp_ge : (p0 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by
      rw [← hp0]
      exact_mod_cast hmono hj0
    have hloR : (105 : ℝ) * ((j1 + 1 : ℕ) : ℝ) * (aHi1 : ℝ) * 6932 ≤ 50000000 * (p0 : ℝ) := by
      exact_mod_cast hlo
    have hmul : ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) ≤
        ((j1 + 1 : ℕ) : ℝ) * ((aHi1 : ℝ) * 6932 / 500000) :=
      mul_le_mul hle_j (hlog_le.trans hlog1) hlog_nn (by positivity)
    linarith
  · have hp_le : (Nat.nth Nat.Prime j : ℝ) ≤ (p1 : ℝ) := by
      rw [← hp1]
      exact_mod_cast hmono hj1
    have hhiR : (50000000 : ℝ) * (p1 : ℝ) ≤ 125 * ((j0 + 1 : ℕ) : ℝ) * (aLo0 : ℝ) * 6931 := by
      exact_mod_cast hhi
    have hmul : ((j0 + 1 : ℕ) : ℝ) * ((aLo0 : ℝ) * 6931 / 500000) ≤
        ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) :=
      mul_le_mul hge_j (hlog0.trans hlog_ge) (by positivity) (by positivity)
    linarith

def lastJ (a : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => a.1
  | b :: tl => lastJ b tl

lemma cover_chain :
    ∀ (tl : List (ℕ × ℕ × ℕ × ℕ)) (a b : ℕ × ℕ × ℕ × ℕ),
      (∀ x ∈ a :: b :: tl, Nat.nth Nat.Prime x.1 = x.2.1) →
      (∀ x ∈ a :: b :: tl, (x.2.2.1 : ℝ) * 6931 / 500000 ≤ Real.log ((x.1 + 1 : ℕ) : ℝ) ∧
                           Real.log ((x.1 + 1 : ℕ) : ℝ) ≤ (x.2.2.2 : ℝ) * 6932 / 500000) →
      checkIntervals (a :: b :: tl) = true →
      ∀ j : ℕ, a.1 ≤ j → j ≤ lastJ b tl →
        1.05 * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) ∧
        (Nat.nth Nat.Prime j : ℝ) ≤ 1.25 * ((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ)
  | [], a, b, hnth, hlog, hok, j, hja, hjb => by
    rcases a with ⟨j0, p0, aLo0, aHi0⟩
    rcases b with ⟨j1, p1, aLo1, aHi1⟩
    simp only [checkIntervals, Bool.and_eq_true, decide_eq_true_eq, and_true] at hok
    exact interval_step hja hjb
      (hnth (j0, p0, aLo0, aHi0) (by simp)) (hnth (j1, p1, aLo1, aHi1) (by simp))
      (hlog (j0, p0, aLo0, aHi0) (by simp)).1 (hlog (j1, p1, aLo1, aHi1) (by simp)).2 hok.2.1 hok.2.2
  | c :: tl, a, b, hnth, hlog, hok, j, hja, hjend => by
    rcases a with ⟨j0, p0, aLo0, aHi0⟩
    rcases b with ⟨j1, p1, aLo1, aHi1⟩
    have hok' := hok
    rw [checkIntervals, Bool.and_eq_true, decide_eq_true_eq] at hok'
    by_cases hjb : j ≤ j1
    · exact interval_step hja hjb
        (hnth (j0, p0, aLo0, aHi0) (by simp)) (hnth (j1, p1, aLo1, aHi1) (by simp))
        (hlog (j0, p0, aLo0, aHi0) (by simp)).1 (hlog (j1, p1, aLo1, aHi1) (by simp)).2 hok'.1.2.1 hok'.1.2.2
    · exact cover_chain tl (j1, p1, aLo1, aHi1) c
        (fun x hx => hnth x (List.mem_cons_of_mem _ hx))
        (fun x hx => hlog x (List.mem_cons_of_mem _ hx))
        hok'.2 j (by omega) hjend

end A141406H1

theorem OMA.solution : OMA.R_oeis_a141406_R2_H3_R1.H1 := by
  have hnth := A141406H1.nth_of_checkCounts 0 0 A141406H1.checkpoints (by decide) A141406H1.checkCounts_ok
  have hlog := A141406H1.logs_of_checkLogs A141406H1.checkpoints A141406H1.checkLogs_ok
  have hcov := A141406H1.cover_chain
    (A141406H1.checkpoints.tail.tail)
    (25, 101, 235, 236) (26, 103, 237, 238)
    hnth hlog A141406H1.checkIntervals_ok
  have hlast : A141406H1.lastJ (26, 103, 237, 238) A141406H1.checkpoints.tail.tail = 6001 := by
    decide
  intro j hlo hhi
  exact hcov j hlo (hlast ▸ hhi)
