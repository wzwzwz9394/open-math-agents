import OMAReductions.R_oeis_a273929_R1_H1_R1

/-! Proof of `oeis-a273929.R1.H1.R1.H1` via explicit congruent-number right triangles for `n ≤ 300`. -/

namespace OMA_Proof_oeis_a273929_R1_H1_R1_H1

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
  [(5, 9, 40, 41, 6),
  (13, 23400, 104329, 106921, 9690),
  (21, 7, 24, 25, 2),
  (29, 9801, 48029800, 48029801, 90090),
  (37, 2744519400, 605164193929, 605170417321, 4737551070),
  (53, 2167115162604425289, 4339458828015711400, 4850493897329785961, 297855654284978790),
  (61, 41319222568009, 247079532796200, 250510625883241, 9147755349330),
  (69, 8303, 64896, 65425, 1976),
  (77, 39375, 15820288, 15820337, 63600),
  (85, 5929, 6120, 8521, 462),
  (93, 216600, 2079511, 2090761, 49210),
  (101, 355512032289477505000, 1983636403016747501961, 2015242462949760001961, 59085715926389725950),
  (109, 4313929, 9613800, 10537321, 436170),
  (133, 44872829575, 73641586392, 86236037017, 3524621430),
  (141, 96, 2303, 2305, 28),
  (149, 5463722889, 10549945000, 11880808361, 439806150),
  (157, 147404045587456872091678693228041076315402559400, 169201022758527119195791148494627224037338539209, 224403517704336969924557513090674863160948472041, 8912332268928859588025535178967163570016480830),
  (165, 135, 352, 377, 12),
  (173, 175072567556953780393572422168134083759369, 11388207340680885712767338891498933966583400, 11389552969201600543101928087171460571651881, 75909946247628040203029119534348866602010),
  (181, 7509450514593105000, 7956534775759786441, 10940671490772286441, 406267215244957950),
  (197, 413717117409693469499236618600, 3954573136447679135121631104969, 3976155246560604347409241506281, 64439689636898922846150369810),
  (205, 360, 2009, 2041, 42),
  (213, 11123727360000, 58457932911599, 59506867088401, 1235498139200),
  (221, 104, 153, 185, 6),
  (229, 13245916280081205997800, 764531702567475004647241, 764646440211958998267241, 4702253228744890306590),
  (237, 396387789988608600, 3554471547355207831, 3576505453792819081, 54520331074679470),
  (253, 7406529575, 22830319512, 24001670137, 578080230),
  (269, 27003749897029230668463275965450490079423505000, 3895279814577072946578466735013229196477055098569, 3895373414239011964782976279255856376333539432681, 13982673950377860498968065650199181321431885050),
  (277, 31938805680293659650786864142554867019283662618783599876911400, 223380129265868401859658339071325976032651863617820788130920009, 225651876701966818406248027783418906721100922839903398228891241, 3588613798085225956662249052689188307868598553227187196991370),
  (285, 3375, 7448, 8177, 210),
  (293, 28662745584604671485024124902924462260208485512969, 463765461863942573487180671619774910975113851535400, 464650359520278159096671986562151812257229902698281, 4762766469632333108222965194257935385233387939290)]

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def checkWitness (w : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (n, A, B, C, D) := w
  decide (0 < A ∧ A < B ∧ 0 < D ∧ A ^ 2 + B ^ 2 = C ^ 2 ∧ A * B = 2 * n * D ^ 2)

private lemma witnesses_ok : witnesses.all checkWitness = true := by
  decide +kernel

private def checkN (n : ℕ) : Bool :=
  decide (n % 8 ≠ 5) ||
  smallPrimes.any (fun p => decide (p * p ∣ n)) ||
  witnesses.any (fun w => decide (w.1 = n))

private lemma checkN_all : (List.range 301).all checkN = true := by
  decide +kernel

private lemma smallPrimes_ge2 : ∀ p ∈ smallPrimes, 2 ≤ p := by
  decide

end OMA_Proof_oeis_a273929_R1_H1_R1_H1

open OMA_Proof_oeis_a273929_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a273929_R1_H1_R1.H1 := by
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
