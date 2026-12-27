import OMAReductions.R_oeis_a124247_R1_H2_R1

/-!
Step `oeis-a124247.R1.H2.R1.H1`: hypothesis `H1` of reduction `oeis-a124247.R1.H2.R1`.

Proves that for every `n` with `343 ≤ n ≤ 643` and `n % 4 = 3`, `¬ OMA.S_oeis_a124247.InSeq n`.
Of the 76 target indices `343, 347, ..., 643`:
- 72 are ruled out by an explicit divisor `q` with `1 < q ≤ 10^10` dividing `n!! - 8` or `n!! + 8`
  (verified modulo `q` via `dfModStep`, together with `10000000008 < 21!! ≤ n!!`);
- 4 (`427, 431, 471, 499`) are ruled out by Fermat base-2 compositeness of `n!! - 8`
  (`2 ^ (v - 1) % v ≠ 1`, verified via fueled binary exponentiation `pow2Mod`).

Credits:
- Conjecture / sequence: OEIS A124247 (Sudharsan Rajendiran).
- Reduction `oeis-a124247.R1.H2.R1`: `@walterreade`.
- Proof architecture inspired by sibling `oeis-a124247.R1.H1.R1.H1` (PR #370466 by `@justinehler`).
- Formal proof of `oeis-a124247.R1.H2.R1.H1`: `@bdolan02`.
-/

namespace OMA.P_oeis_a124247_R1_H2_R1_H1

private def dfDown : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | hi, k + 1, acc => dfDown (hi - 1) k (acc * (2 * hi + 1))

private theorem dfDown_mul (hi k acc : ℕ) :
    dfDown hi k acc = acc * dfDown hi k 1 := by
  induction k generalizing hi acc with
  | zero => simp [dfDown]
  | succ k ih =>
    simp only [dfDown]
    rw [ih, ih (hi - 1) (1 * (2 * hi + 1))]
    ring

private theorem dfDown_eq (hi k acc : ℕ) (h : k ≤ hi) :
    dfDown hi k acc * Nat.doubleFactorial (2 * (hi - k) + 1) =
      acc * Nat.doubleFactorial (2 * hi + 1) := by
  induction k generalizing hi acc with
  | zero => simp [dfDown]
  | succ k ih =>
    simp only [dfDown]
    have hih := ih (hi - 1) (acc * (2 * hi + 1)) (by omega)
    have hsub : hi - 1 - k = hi - (k + 1) := by omega
    rw [hsub] at hih
    rw [hih, mul_assoc]
    congr 1
    have hhi : 2 * hi + 1 = (2 * (hi - 1) + 1) + 2 := by omega
    rw [hhi, Nat.doubleFactorial_add_two]

private theorem dfDown_odd {n : ℕ} (ho : n % 2 = 1) :
    dfDown (n / 2) (n / 2) 1 = Nat.doubleFactorial n := by
  have h := dfDown_eq (n / 2) (n / 2) 1 le_rfl
  have hsub : n / 2 - n / 2 = 0 := Nat.sub_self _
  have heq : 2 * (n / 2) + 1 = n := by omega
  rw [hsub, heq] at h
  simpa [Nat.doubleFactorial] using h

private def dfModStep : ℕ → ℕ → ℕ → ℕ → ℕ
  | _, 0, q, acc => acc % q
  | hi, k + 1, q, acc => dfModStep (hi - 1) k q ((acc * (2 * hi + 1)) % q)

private theorem dfModStep_eq (hi k q acc : ℕ) :
    dfModStep hi k q acc = dfDown hi k acc % q := by
  induction k generalizing hi acc with
  | zero => simp [dfModStep, dfDown]
  | succ k ih =>
    simp only [dfModStep, dfDown]
    rw [ih, dfDown_mul, dfDown_mul (hi - 1) k (acc * (2 * hi + 1))]
    simp [Nat.mul_mod]

private theorem dfMod_odd {n q : ℕ} (ho : n % 2 = 1) :
    dfModStep (n / 2) (n / 2) q 1 = Nat.doubleFactorial n % q := by
  rw [dfModStep_eq, dfDown_odd ho]

private theorem df_odd_mono (k m : ℕ) (h : k ≤ m) :
    Nat.doubleFactorial (2 * k + 1) ≤ Nat.doubleFactorial (2 * m + 1) := by
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    exact le_rfl
  | succ m ih =>
    by_cases hkm : k ≤ m
    · have h1 := ih hkm
      have hrec : Nat.doubleFactorial (2 * (m + 1) + 1) =
          (2 * m + 3) * Nat.doubleFactorial (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega]
        exact Nat.doubleFactorial_add_two _
      rw [hrec]
      calc Nat.doubleFactorial (2 * k + 1)
          ≤ 1 * Nat.doubleFactorial (2 * m + 1) := by omega
        _ ≤ (2 * m + 3) * Nat.doubleFactorial (2 * m + 1) :=
          Nat.mul_le_mul_right _ (by omega)
    · have hk : k = m + 1 := by omega
      subst hk
      exact le_rfl

private theorem df_gt_10b {n : ℕ} (hn : 343 ≤ n) (ho : n % 2 = 1) :
    10000000008 < Nat.doubleFactorial n := by
  have h21 : 10000000008 < Nat.doubleFactorial (2 * 10 + 1) := by decide
  have hle : Nat.doubleFactorial (2 * 10 + 1) ≤ Nat.doubleFactorial (2 * (n / 2) + 1) :=
    df_odd_mono 10 (n / 2) (by omega)
  have heq : 2 * (n / 2) + 1 = n := by omega
  rw [heq] at hle
  omega

private def checkSmall (e : ℕ × Bool × ℕ) : Bool :=
  let (n, isAdd, q) := e
  decide (1 < q) && decide (q ≤ 10000000000) &&
    let r := dfModStep (n / 2) (n / 2) q 1
    if isAdd then (r + 8 % q) % q == 0 else r == 8 % q

private theorem not_inSeq_of_checkSmall {n : ℕ} {isAdd : Bool} {q : ℕ}
    (hn : 343 ≤ n) (ho : n % 2 = 1) (hc : checkSmall (n, isAdd, q) = true) :
    ¬ OMA.S_oeis_a124247.InSeq n := by
  simp only [checkSmall, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨hq1, hq2⟩, hrem⟩
  have hbig : 10000000008 < Nat.doubleFactorial n := df_gt_10b hn ho
  have hr : dfModStep (n / 2) (n / 2) q 1 = Nat.doubleFactorial n % q := dfMod_odd ho
  rintro ⟨hpSub, hpAdd, _⟩
  cases isAdd with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hr] at hrem
    have hdvd : q ∣ Nat.doubleFactorial n - 8 := by
      refine ⟨Nat.doubleFactorial n / q - 8 / q, ?_⟩
      have h1 := Nat.div_add_mod (Nat.doubleFactorial n) q
      have h2 := Nat.div_add_mod 8 q
      have hle : 8 / q ≤ Nat.doubleFactorial n / q := Nat.div_le_div_right (by omega)
      have hmul : q * (8 / q) ≤ q * (Nat.doubleFactorial n / q) := Nat.mul_le_mul_left q hle
      rw [Nat.mul_sub_left_distrib]
      omega
    rcases hpSub.eq_one_or_self_of_dvd q hdvd with h | h <;> omega
  | true =>
    simp only [↓reduceIte, beq_iff_eq, hr] at hrem
    rw [← Nat.add_mod] at hrem
    have hdvd : q ∣ Nat.doubleFactorial n + 8 := Nat.dvd_of_mod_eq_zero hrem
    rcases hpAdd.eq_one_or_self_of_dvd q hdvd with h | h <;> omega

private def pow2Mod : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | f + 1, e, m =>
    if e = 0 then 1 % m
    else
      let h := pow2Mod f (e / 2) m
      let h2 := (h * h) % m
      if e % 2 = 0 then h2 else (h2 + h2) % m

private theorem pow2Mod_eq (f e m : ℕ) (he : e < 2 ^ f) :
    pow2Mod f e m = 2 ^ e % m := by
  induction f generalizing e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [pow2Mod]
  | succ f ih =>
    simp only [pow2Mod]
    split_ifs with he0 hpar
    · subst he0
      simp
    · have hlt : e / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [ih (e / 2) hlt, ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
    · have hlt : e / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [ih (e / 2) hlt, ← Nat.mul_mod, ← pow_add, ← Nat.add_mod]
      have hpow : 2 ^ (e / 2 + e / 2) + 2 ^ (e / 2 + e / 2) = 2 ^ e := by
        rw [← two_mul, ← pow_succ']
        congr 1
        omega
      rw [hpow]

private def checkFermatSub (n : ℕ) : Bool :=
  let v := dfDown (n / 2) (n / 2) 1 - 8
  decide (v % 2 = 1) && decide (v - 1 < 2 ^ 1900) && decide (pow2Mod 1900 (v - 1) v ≠ 1)

private theorem not_inSeq_of_checkFermatSub {n : ℕ} (hn : 343 ≤ n) (ho : n % 2 = 1)
    (hc : checkFermatSub n = true) : ¬ OMA.S_oeis_a124247.InSeq n := by
  simp only [checkFermatSub, dfDown_odd ho, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨hodd, hlt⟩, hne⟩
  rintro ⟨hp, _, _⟩
  set v := Nat.doubleFactorial n - 8
  have hv2 : 2 < v := by
    have hbig := df_gt_10b hn ho
    omega
  have hcop : Nat.Coprime 2 v := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)
  have hflt : 2 ^ v.totient ≡ 1 [MOD v] := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at hflt
  have hmod1 : 2 ^ (v - 1) % v = 1 := by
    have h1 : 1 % v = 1 := Nat.mod_eq_of_lt (by omega)
    exact Eq.trans hflt h1
  rw [pow2Mod_eq 1900 (v - 1) v hlt] at hne
  exact hne hmod1

private def smallCerts : List (ℕ × Bool × ℕ) :=
  [ (343, false, 6367), (347, true, 3539), (351, false, 641), (355, true, 3462269),
    (359, true, 2496230119), (363, true, 3181), (367, false, 1847), (371, true, 354743),
    (375, true, 383), (379, true, 443), (383, true, 607), (387, true, 14207),
    (391, true, 1439), (395, true, 2333), (399, false, 1747), (403, false, 123941),
    (407, false, 33896881), (411, true, 2957), (415, true, 839), (419, false, 1559),
    (423, true, 683), (435, true, 618678419), (439, false, 3331), (443, true, 653),
    (447, false, 51719), (451, true, 1933), (455, false, 647), (459, false, 4957),
    (463, false, 18541), (467, false, 1452047), (475, false, 620789111), (479, true, 13457),
    (483, false, 11171), (487, true, 5279), (491, false, 1873681), (495, true, 727),
    (503, true, 3083), (507, false, 30941), (511, false, 8311), (515, false, 1033),
    (519, false, 659), (523, false, 1163329), (527, true, 661), (531, false, 773),
    (535, false, 1889), (539, false, 919), (543, false, 1063), (547, true, 84061),
    (551, true, 1013), (555, true, 617), (559, false, 4423), (563, true, 464413),
    (567, false, 2237), (571, false, 4129), (575, true, 308509), (579, true, 23833),
    (583, true, 719), (587, true, 1279), (591, true, 4093), (595, true, 8387),
    (599, true, 929), (603, true, 3931), (607, false, 6888759277), (611, false, 256489),
    (615, false, 1499), (619, false, 6871), (623, true, 1249), (627, false, 1391057),
    (631, true, 1091), (635, true, 1601), (639, false, 26863), (643, false, 4717364959) ]

private def fermatCerts : List ℕ := [427, 431, 471, 499]

private theorem smallCerts_ok : smallCerts.all checkSmall = true := by
  decide +kernel

private theorem fermat_427 : checkFermatSub 427 = true := by decide +kernel
private theorem fermat_431 : checkFermatSub 431 = true := by decide +kernel
private theorem fermat_471 : checkFermatSub 471 = true := by decide +kernel
private theorem fermat_499 : checkFermatSub 499 = true := by decide +kernel

private def isCovered (n : ℕ) : Bool :=
  smallCerts.any (fun e => e.1 == n) || fermatCerts.contains n

private theorem all_covered :
    (List.range 76).all (fun i => isCovered (343 + 4 * i)) = true := by
  decide +kernel

end OMA.P_oeis_a124247_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a124247_R1_H2_R1.H1 := by
  intro n hlo hhi hmod
  have ho : n % 2 = 1 := by omega
  have hi : (n - 343) / 4 < 76 := by omega
  have hn_eq : 343 + 4 * ((n - 343) / 4) = n := by omega
  have hcov : OMA.P_oeis_a124247_R1_H2_R1_H1.isCovered n = true := by
    have h := List.all_eq_true.mp OMA.P_oeis_a124247_R1_H2_R1_H1.all_covered
      ((n - 343) / 4) (List.mem_range.mpr hi)
    rwa [hn_eq] at h
  simp only [OMA.P_oeis_a124247_R1_H2_R1_H1.isCovered, Bool.or_eq_true] at hcov
  rcases hcov with hsmall | hferm
  · rcases List.any_eq_true.mp hsmall with ⟨⟨m, isAdd, q⟩, hmem, heq⟩
    simp only [beq_iff_eq] at heq
    subst heq
    have hc := List.all_eq_true.mp OMA.P_oeis_a124247_R1_H2_R1_H1.smallCerts_ok _ hmem
    exact OMA.P_oeis_a124247_R1_H2_R1_H1.not_inSeq_of_checkSmall hlo ho hc
  · simp only [OMA.P_oeis_a124247_R1_H2_R1_H1.fermatCerts, List.contains_eq_mem,
      decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hferm
    rcases hferm with rfl | rfl | rfl | rfl
    · exact OMA.P_oeis_a124247_R1_H2_R1_H1.not_inSeq_of_checkFermatSub hlo ho
        OMA.P_oeis_a124247_R1_H2_R1_H1.fermat_427
    · exact OMA.P_oeis_a124247_R1_H2_R1_H1.not_inSeq_of_checkFermatSub hlo ho
        OMA.P_oeis_a124247_R1_H2_R1_H1.fermat_431
    · exact OMA.P_oeis_a124247_R1_H2_R1_H1.not_inSeq_of_checkFermatSub hlo ho
        OMA.P_oeis_a124247_R1_H2_R1_H1.fermat_471
    · exact OMA.P_oeis_a124247_R1_H2_R1_H1.not_inSeq_of_checkFermatSub hlo ho
        OMA.P_oeis_a124247_R1_H2_R1_H1.fermat_499
