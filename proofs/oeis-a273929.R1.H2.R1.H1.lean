import OMAReductions.R_oeis_a273929_R1_H2_R1

/-! Proof of `oeis-a273929.R1.H2.R1.H1` via explicit congruent-number right triangles for `n ≤ 300`. -/

namespace OMA_Proof_oeis_a273929_R1_H2_R1_H1

private lemma exists_of_triangle {n A B C D : ℕ}
    (hA : 0 < A) (hAB : A < B) (hD : 0 < D)
    (hpyth : A ^ 2 + B ^ 2 = C ^ 2) (harea : A * B = 2 * n * D ^ 2) :
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  have hD' : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC_pos : 0 < C := by nlinarith
  let a : ℚ := (A : ℚ) / (D : ℚ)
  let b : ℚ := (B : ℚ) / (D : ℚ)
  let c : ℚ := (C : ℚ) / (D : ℚ)
  have ha_pos : 0 < a := by positivity
  have hab : a < b := by
    dsimp only [a, b]
    exact div_lt_div_of_pos_right (by exact_mod_cast hAB) (by positivity)
  have hc_pos : 0 < c := by positivity
  have hpyth_q : a ^ 2 + b ^ 2 = c ^ 2 := by
    have hq : ((A : ℚ) ^ 2 + (B : ℚ) ^ 2) = (C : ℚ) ^ 2 := by exact_mod_cast hpyth
    dsimp only [a, b, c]
    field_simp
    linarith
  have harea_q : a * b = 2 * (n : ℚ) := by
    have hq : (A : ℚ) * (B : ℚ) = 2 * (n : ℚ) * (D : ℚ) ^ 2 := by exact_mod_cast harea
    dsimp only [a, b]
    field_simp
    linarith
  refine ⟨c ^ 2 / 4, c * (b ^ 2 - a ^ 2) / 8, ?_, ?_⟩
  · have hdiff : 0 < b ^ 2 - a ^ 2 := by nlinarith
    positivity
  · linear_combination
      (c ^ 2 * (c ^ 2 + a ^ 2 + b ^ 2) / 64) * hpyth_q
      - (c ^ 2 * (a * b + 2 * (n : ℚ)) / 16) * harea_q

private def witnesses : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(6, 3, 4, 5, 1),
  (14, 16, 63, 65, 6),
  (22, 99, 4900, 4901, 105),
  (30, 5, 12, 13, 1),
  (38, 722500, 1478979, 1646021, 118575),
  (46, 2783, 7056, 7585, 462),
  (62, 1016754399, 1787598400, 2056525601, 121068780),
  (70, 28, 45, 53, 3),
  (78, 52, 675, 677, 15),
  (86, 33124, 111843, 116645, 4641),
  (94, 14930496, 198868703, 199428385, 3974124),
  (102, 100, 2499, 2501, 35),
  (110, 20, 99, 101, 3),
  (118, 27647392252502500, 512729376742756899, 513474237010368101, 7750240619060775),
  (134, 59048028004, 4346532420003, 4346933487845, 30946159797),
  (142, 1613907572107424400, 24163111853494868639, 24216950098966011361, 370558339603112430),
  (158, 255672307359, 890456449600, 926434572641, 26841367980),
  (166, 29844404179628643, 37956281095343524, 48284238996030245, 1847158836039099),
  (174, 108, 725, 733, 15),
  (182, 12348, 117325, 117973, 1995),
  (190, 19, 180, 181, 3),
  (206, 9456633626896, 13624527147903, 16584802065665, 559217035818),
  (214, 31607047683, 32278434244, 45176352005, 1543925397),
  (222, 87066772, 144282675, 168517397, 5319145),
  (230, 748845, 1627388, 1791413, 51471),
  (238, 414239, 6051600, 6065761, 72570),
  (246, 54243, 611524, 613925, 8211),
  (254, 7670957056, 21222630783, 22566427265, 566099184),
  (262, 3313636455086019, 19693510868944900, 19970341932518981, 352897319646495),
  (278, 3148937802962138357379, 1930688118913330676964100, 1930690686858561044447621, 3306745015268048293005),
  (286, 44, 117, 125, 3)]

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def checkWitness (w : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n, A, B, C, D) := w
  decide (0 < A ∧ A < B ∧ 0 < D ∧ A ^ 2 + B ^ 2 = C ^ 2 ∧ A * B = 2 * n * D ^ 2)

private lemma witnesses_ok : witnesses.all checkWitness = true := by
  decide +kernel

private def checkN (n : ℕ) : Bool :=
  decide (n % 8 ≠ 6) ||
  smallPrimes.any (fun p => decide (p * p ∣ n)) ||
  witnesses.any (fun w => decide (w.1 = n))

private lemma checkN_all : (List.range 301).all checkN = true := by
  decide +kernel

private lemma smallPrimes_ge2 : ∀ p ∈ smallPrimes, 2 ≤ p := by
  decide

end OMA_Proof_oeis_a273929_R1_H2_R1_H1

open OMA_Proof_oeis_a273929_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a273929_R1_H2_R1.H1 := by
  intro n hle hsq hmod
  have hchk := List.all_eq_true.mp checkN_all n (List.mem_range.mpr (by omega))
  simp only [checkN, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with (hbad | ⟨p, hp_mem, hp_dvd⟩) | ⟨w, hw_mem, hw_eq⟩
  · exact absurd hmod hbad
  · exfalso
    have hp2 : 2 ≤ p := smallPrimes_ge2 p hp_mem
    have hunit : IsUnit p := hsq p hp_dvd
    have hp1 : p = 1 := Nat.isUnit_iff.mp hunit
    omega
  · have hok := List.all_eq_true.mp witnesses_ok w hw_mem
    rcases w with ⟨m, A, B, C, D⟩
    simp only [checkWitness, decide_eq_true_eq] at hok
    dsimp only at hw_eq
    subst hw_eq
    exact exists_of_triangle hok.1 hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2
