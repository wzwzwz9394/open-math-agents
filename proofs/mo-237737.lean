import OMAStatements.S_mo_237737

namespace OMA.S_mo_237737.Proof

lemma pellPair_pos (n : ℕ) : 1 ≤ (pellPair n).1 ∧ 0 ≤ (pellPair n).2 := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih =>
    simp only [pellPair]
    omega

lemma pellPair_succ_snd (n : ℕ) : (pellPair n).2 < (pellPair (n + 1)).2 := by
  have h := (pellPair_pos n).1
  simp only [pellPair]
  omega

lemma pellPair_eq (n : ℕ) :
    (pellPair n).1 ^ 2 - 2 * (pellPair n).2 ^ 2 = (-1 : ℤ) ^ n := by
  induction n with
  | zero => norm_num [pellPair]
  | succ n ih =>
    simp only [pellPair, pow_succ]
    nlinarith [ih]

lemma pellPair_odd (n : ℕ) : (pellPair n).1 % 2 = 1 := by
  induction n with
  | zero => simp [pellPair]
  | succ n ih =>
    simp only [pellPair]
    omega

lemma pell_descent :
    ∀ k : ℕ, ∀ m y : ℤ, y.toNat = k → 1 ≤ m → 0 ≤ y →
      (m ^ 2 - 2 * y ^ 2 = 1 ∨ m ^ 2 - 2 * y ^ 2 = -1) →
      ∃ n : ℕ, pellPair n = (m, y) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m y hk hm hy hd
    by_cases hy0 : y = 0
    · subst hy0
      have hm1 : m = 1 := by
        rcases hd with h1 | h1 <;> nlinarith
      subst hm1
      exact ⟨0, rfl⟩
    · have hy1 : 1 ≤ y := by omega
      let m' : ℤ := 2 * y - m
      let y' : ℤ := m - y
      have hm_ge_y : y ≤ m := by
        rcases hd with h1 | h1 <;> nlinarith
      have hm_lt_2y : m < 2 * y := by
        rcases hd with h1 | h1 <;> nlinarith
      have hm' : 1 ≤ m' := by dsimp [m']; omega
      have hy'0 : 0 ≤ y' := by dsimp [y']; omega
      have hy'_lt : y' < y := by dsimp [y']; omega
      have hd' : m' ^ 2 - 2 * y' ^ 2 = 1 ∨ m' ^ 2 - 2 * y' ^ 2 = -1 := by
        have hid : m' ^ 2 - 2 * y' ^ 2 = -(m ^ 2 - 2 * y ^ 2) := by
          dsimp [m', y']; ring
        rw [hid]
        rcases hd with h1 | h1
        · right; linarith
        · left; linarith
      have hk' : y'.toNat < k := by omega
      obtain ⟨n, hn⟩ := ih y'.toNat hk' m' y' rfl hm' hy'0 hd'
      refine ⟨n + 1, ?_⟩
      simp only [pellPair, hn]
      ext <;> dsimp [m', y'] <;> omega

lemma sqrt_two_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

end OMA.S_mo_237737.Proof

open OMA.S_mo_237737 OMA.S_mo_237737.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_237737.main := by
  have h1 : Irrational (Real.sqrt 2 / 2) := by
    simpa using irrational_sqrt_two.div_natCast (m := 2) (by norm_num)
  have h2 : ∀ a b : ℤ, (1 : ℝ) / 2 ≠ (a : ℝ) * (Real.sqrt 2 / 2) + (b : ℝ) := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha
      simp only [Int.cast_zero, zero_mul, zero_add] at hab
      have hbad : (1 : ℤ) = 2 * b := by
        have : ((1 : ℤ) : ℝ) = ((2 * b : ℤ) : ℝ) := by
          push_cast
          linarith
        exact Int.cast_injective this
      omega
    · exact ((h1.intCast_mul ha).add_intCast b).ne_rational 1 2 (by simpa using hab.symm)
  have h3 : StrictMono (fun n => (pellPair n).2) :=
    strictMono_nat_of_lt_succ pellPair_succ_snd
  have flip (q : ℤ) (h : qualifies q) : qualifies (-q) := by
    obtain ⟨k,hk⟩ := h
    refine ⟨1-k,?_⟩
    push_cast
    rw [abs_neg,show -(q : ℝ) * (Real.sqrt 2 / 2) + 1 / 2 - (1 - k) =
      -((q : ℝ) * (Real.sqrt 2 / 2) + 1 / 2 - k) by ring,abs_neg]
    exact hk
  have pos (q : ℤ) (hq : 0 ≤ q) : qualifies q ↔
      ∃ n : ℕ, (q.natAbs : ℤ) = (pellPair n).2 := by
    constructor
    · rintro ⟨k, hk⟩
      by_cases hq0 : q = 0
      · subst hq0
        exact ⟨0, rfl⟩
      · set y : ℤ := (q.natAbs : ℤ)
        have hy1 : 1 ≤ y := by
          have : 0 < q.natAbs := Int.natAbs_pos.mpr hq0
          omega
        have hqy : q = y := by omega
        let m := 2 * k - 1
        rw [hqy, abs_of_nonneg (by positivity : (0:ℝ) ≤ y)] at hk
        have hm_eq : (y : ℝ) * (Real.sqrt 2 / 2) + 1 / 2 - k =
            -(((m : ℝ) - y * Real.sqrt 2) / 2) := by dsimp [m]; push_cast; ring
        rw [hm_eq,abs_neg,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hk
        have hprod : (y : ℝ) * |(m : ℝ) - (y : ℝ) * Real.sqrt 2| < 1 / 2 := by linarith
        have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
        have hs_lo : (1 : ℝ) < Real.sqrt 2 := sqrt_two_bounds.1
        have hs_hi : Real.sqrt 2 < 3 / 2 := sqrt_two_bounds.2
        have err : |(m:ℝ)-y*Real.sqrt 2| < 1/2 :=
          lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) hyR) hprod
        have hmR : (0:ℝ) < m := by nlinarith [(abs_lt.mp err).1]
        have hm1 : 1 ≤ m := by exact_mod_cast (show (0:ℤ) < m by exact_mod_cast hmR)
        have hsum : (m:ℝ)+y*Real.sqrt 2 < 1/2 + 3*y := by nlinarith [(abs_lt.mp err).2]
        have hsq_abs : |(m : ℝ) ^ 2 - 2 * (y : ℝ) ^ 2| < 2 := by
          rw [show (m:ℝ)^2-2*y^2 = (m-y*Real.sqrt 2)*(m+y*Real.sqrt 2) by
            nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)],abs_mul,abs_of_pos (by positivity : 0 < (m:ℝ)+y*Real.sqrt 2)]
          nlinarith only [hprod,err,mul_le_mul_of_nonneg_left hsum.le (abs_nonneg ((m:ℝ)-y*Real.sqrt 2))]
        have hd_int : |m ^ 2 - 2 * y ^ 2| < 2 := by exact_mod_cast hsq_abs
        have hm_odd : m % 2 = 1 := by dsimp [m]; omega
        have hd_ne_zero : m ^ 2 - 2 * y ^ 2 ≠ 0 := by
          intro hz
          have hmod := congrArg (fun z : ℤ => z % 2) hz
          norm_num [Int.sub_emod, pow_two, Int.mul_emod, hm_odd] at hmod
        have hd_pm : m ^ 2 - 2 * y ^ 2 = 1 ∨ m ^ 2 - 2 * y ^ 2 = -1 := by
          rw [abs_lt] at hd_int
          omega
        obtain ⟨n, hn⟩ := pell_descent y.toNat m y rfl hm1 (by omega) hd_pm
        exact ⟨n, by rw [hn]⟩
    · rintro ⟨n, hn⟩
      by_cases hq0 : q = 0
      · subst hq0
        refine ⟨0, ?_⟩
        norm_num
      · set x : ℤ := (pellPair n).1
        set y : ℤ := (pellPair n).2
        have hx1 : 1 ≤ x := (pellPair_pos n).1
        have hy1 : 1 ≤ y := by
          have : 0 < q.natAbs := Int.natAbs_pos.mpr hq0
          omega
        have hpel : x ^ 2 - 2 * y ^ 2 = (-1 : ℤ) ^ n := pellPair_eq n
        have hx_ge_y : y ≤ x := by
          have h1 : (-1 : ℤ) ^ n ≥ -1 := by
            rcases neg_one_pow_eq_or ℤ n with h | h <;> omega
          nlinarith
        have hs_lo : (1 : ℝ) < Real.sqrt 2 := sqrt_two_bounds.1
        have hsum_gt : 2 * (y : ℝ) < (x : ℝ) + (y : ℝ) * Real.sqrt 2 := by
          have hxR : (y : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_ge_y
          have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
          nlinarith
        have hpelR : |(x : ℝ) - (y : ℝ) * Real.sqrt 2| * ((x : ℝ) + (y : ℝ) * Real.sqrt 2) = 1 := by
          have hfac : ((x : ℝ) - (y : ℝ) * Real.sqrt 2) * ((x : ℝ) + (y : ℝ) * Real.sqrt 2) =
              ((-1 : ℤ) ^ n : ℝ) := by
            have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            have hpR : (x : ℝ) ^ 2 - 2 * (y : ℝ) ^ 2 = ((-1 : ℤ) ^ n : ℝ) := by
              exact_mod_cast hpel
            nlinarith
          have hpos : 0 < (x : ℝ) + (y : ℝ) * Real.sqrt 2 := by
            have hyR : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
            nlinarith
          have habs_fac : |((x : ℝ) - (y : ℝ) * Real.sqrt 2) * ((x : ℝ) + (y : ℝ) * Real.sqrt 2)| = 1 := by
            rw [hfac]
            simp [abs_pow]
          rw [abs_mul, abs_of_pos hpos] at habs_fac
          exact habs_fac
        have hbound : (y : ℝ) * |(x : ℝ) - (y : ℝ) * Real.sqrt 2| < 1 / 2 := by
          have hyR : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
          have hpos_diff : 0 ≤ |(x : ℝ) - (y : ℝ) * Real.sqrt 2| := abs_nonneg _
          nlinarith
        have hxodd : x % 2 = 1 := pellPair_odd n
        have hqeq : q = y := by omega
        · refine ⟨(x + 1) / 2, ?_⟩
          have hk_eq : 2 * ((x + 1) / 2) - 1 = x := by omega
          have hkq : (q : ℝ) * (Real.sqrt 2 / 2) + 1 / 2 - (((x + 1) / 2 : ℤ) : ℝ) =
              -((x : ℝ) - (y : ℝ) * Real.sqrt 2) / 2 := by
            rw [hqeq]
            have : (2 * ((x + 1) / 2 : ℤ) - 1 : ℝ) = (x : ℝ) := by exact_mod_cast hk_eq
            linarith
          have hqabs : |(q : ℝ)| = (y : ℝ) := by
            rw [hqeq, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ y))]
          rw [hqabs, hkq, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
  refine ⟨h1,h2,h3,fun q => ?_⟩
  rcases le_total 0 q with h|h
  · exact pos q h
  have he : qualifies q ↔ qualifies (-q) := ⟨flip q,fun v => by simpa using flip _ v⟩
  rw [he,pos (-q) (by omega),Int.natAbs_neg]
