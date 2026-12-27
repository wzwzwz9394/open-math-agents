import OMAReductions.R_oeis_a238645_R1_H2_R1_H2_R1

-- Step oeis-a238645.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a238645.R1.H2.R1.H2.R1
-- Credit: @bdolan02
-- Reduction by @walterreade (https://lefttosolve.com/r/148656#reductions/oeis-a238645.R1.H2.R1.H2.R1.lean).
-- OEIS A238645 (https://oeis.org/A238645), Zhi-Wei Sun.
-- Statement by @azmiozgen, earlier reductions by @jarrettbranch and @Alewawa.
-- The square-part and multiples lemmas below are adapted from @justinehler's
-- proof for residue 3 (https://github.com/lefttosolve2/open-math-agents/pull/369347).
-- Here we need residue 1, a different table of witnesses, and a larger cutoff.
-- We certify the counting identity directly by testing divisor counts, without
-- needing a separate proof of the values of the Möbius function.

namespace SquarefreePairs

open OMA.S_oeis_a238645

private def sqPart (m : ℕ) : ℕ := m.factorization.prod fun p e => p ^ (e / 2)

private lemma sqPart_pos {m : ℕ} (_hm : m ≠ 0) : 0 < sqPart m := by
  unfold sqPart; rw [Finsupp.prod]
  apply Finset.prod_pos; intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)).pos _

private lemma dvd_sqPart_iff {m d : ℕ} (hm : m ≠ 0) (hd : d ≠ 0) :
    d ∣ sqPart m ↔ d * d ∣ m := by
  have hsne : sqPart m ≠ 0 := Nat.ne_of_gt (sqPart_pos hm)
  rw [← Nat.factorization_le_iff_dvd hd hsne, ← Nat.factorization_le_iff_dvd (mul_ne_zero hd hd) hm]
  have hfact_sq : (sqPart m).factorization = m.factorization.mapRange (· / 2) (by omega) := by
    unfold sqPart
    rw [Finsupp.prod]
    rw [Nat.factorization_prod (S := m.factorization.support) (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)).ne_zero)]
    ext p
    rw [Finsupp.finsetSum_apply]
    by_cases hp : p ∈ m.factorization.support
    · rw [Finset.sum_eq_single p]
      · have hpr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
        simp [hpr.factorization_pow]
      · intro q hq hqp
        have hqr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
        rw [hqr.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hqp)]
      · intro h; exact absurd hp h
    · simp only [Finsupp.mem_support_iff, not_not] at hp
      simp only [Finsupp.mapRange_apply, hp, Nat.zero_div]
      apply Finset.sum_eq_zero; intro q hq
      have hqr := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq)
      have hne : p ≠ q := fun he => by subst he; exact (Finsupp.mem_support_iff.mp hq) hp
      rw [hqr.factorization_pow, Finsupp.single_eq_of_ne hne]
  rw [hfact_sq, Nat.factorization_mul hd hd]
  simp only [Finsupp.le_def, Finsupp.add_apply, Finsupp.mapRange_apply]
  constructor <;> intro h p <;> have := h p <;> omega

private lemma sqPart_eq_one_iff {m : ℕ} (hm : m ≠ 0) : sqPart m = 1 ↔ Squarefree m := by
  constructor
  · intro h1
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdvd
    have : p ∣ sqPart m := (dvd_sqPart_iff hm hp.ne_zero).mpr hdvd
    rw [h1] at this
    exact hp.not_dvd_one this
  · intro hsf
    by_contra hne
    have hgt : 1 < sqPart m := by have := sqPart_pos hm; omega
    rcases Nat.exists_prime_and_dvd (Nat.ne_of_gt hgt) with ⟨p, hp, hdvd⟩
    have hsq : p * p ∣ m := (dvd_sqPart_iff hm hp.ne_zero).mp hdvd
    have hu : IsUnit p := hsf p hsq
    have h1 : p = 1 := Nat.isUnit_iff.mp hu
    exact hp.ne_one h1

private lemma card_multiples_sq (x d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 x).filter (fun m => d * d ∣ m)).card = x / (d * d) := by
  have hd2 : 0 < d * d := Nat.mul_pos hd hd
  have heq : (Finset.Icc 1 x).filter (fun m => d * d ∣ m) =
      (Finset.Icc 1 (x / (d * d))).image (fun k => d * d * k) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmx⟩, ⟨k, rfl⟩⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · by_contra h; have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hm1
        exact absurd hm1 (by norm_num)
      · exact (Nat.le_div_iff_mul_le hd2).mpr (by linarith)
    · rintro ⟨k, ⟨hk1, hkx⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, ⟨k, rfl⟩⟩
      have := (Nat.le_div_iff_mul_le hd2).mp hkx
      linarith
  rw [heq, Finset.card_image_of_injective _ (mul_right_injective₀ (Nat.ne_of_gt hd2))]
  simp


-- Entries store d - 1. Each weight is accounted for via its multiplicity.
private def plus : List ℕ := [
  0, 5, 9, 13, 14, 20, 21, 25, 32, 33, 34, 37, 38,
  45, 50, 54, 56, 57, 61, 64, 68, 73, 76, 81, 84, 85,
  86, 90, 92, 93, 94, 105, 110, 114, 117, 118, 121, 122, 128,
  132, 133, 140, 141, 142, 144, 145, 154, 157, 158, 160, 165, 176,
  177, 182, 184, 186, 193, 200, 201, 202, 204, 205, 208, 209, 212,
  213, 214, 216, 217, 218, 220, 225, 234, 236, 246, 248, 252, 253,
  258, 261, 264, 266, 273, 277, 286, 290, 294, 297, 298, 300, 301,
  302, 304, 308, 313, 318, 320, 322, 325, 326, 328, 329, 333, 334]
private def minus : List ℕ := [
  1, 2, 4, 6, 10, 12, 16, 18, 22, 28, 29, 30, 36,
  40, 41, 42, 46, 52, 58, 60, 65, 66, 69, 70, 72, 77,
  78, 82, 88, 96, 100, 101, 102, 104, 106, 108, 109, 112, 113,
  126, 129, 130, 136, 137, 138, 148, 150, 153, 156, 162, 164, 166,
  169, 172, 173, 178, 180, 181, 185, 189, 190, 192, 194, 196, 198,
  210, 221, 222, 226, 228, 229, 230, 232, 237, 238, 240, 245, 250,
  254, 256, 257, 262, 265, 268, 270, 272, 276, 280, 281, 282, 284,
  285, 289, 292, 306, 309, 310, 312, 316, 317, 321, 330, 336]

private def hits (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => (if k % (a+1) = 0 then 1 else 0) + hits k l

private def total (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => x / ((a+1)*(a+1)) + total x l

private lemma total_eq (x : ℕ) (l : List ℕ) :
    total x l = ∑ m ∈ Finset.Icc 1 x, hits (sqPart m) l := by
  induction l with
  | nil => simp [total, hits]
  | cons a l ih =>
    simp only [total, hits, Finset.sum_add_distrib, ih]
    congr 1
    rw [← card_multiples_sq x (a+1) (by omega)]
    have e : ∀ m ∈ Finset.Icc 1 x, (if sqPart m % (a+1) = 0 then 1 else 0 : ℕ) =
        if (a+1)*(a+1) ∣ m then 1 else 0 := by
      intro m hm
      have hm' := (Finset.mem_Icc.mp hm).1
      simp only [← Nat.dvd_iff_mod_eq_zero, dvd_sqPart_iff (show m ≠ 0 by omega) (Nat.succ_ne_zero a)]
    rw [Finset.sum_congr rfl e]
    simp

private def balance (k : ℕ) : Bool :=
  hits k plus == hits k minus + (if k = 1 then 1 else 0)

set_option maxRecDepth 4096 in
private theorem balanced : (List.range' 1 338).all balance = true := by decide +kernel

private theorem formula {x : ℕ} (hx : x < 339 ^ 2) :
    total x plus = total x minus + Q x := by
  rw [total_eq, total_eq]
  have hQ : Q x = ∑ m ∈ Finset.Icc 1 x, (if Squarefree m then 1 else 0 : ℕ) := by
    simp [Q]
  rw [hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro m hm
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
  have hm0 : m ≠ 0 := by omega
  have hp := sqPart_pos hm0
  have hs : sqPart m * sqPart m ≤ m :=
    Nat.le_of_dvd hl ((dvd_sqPart_iff hm0 (Nat.ne_of_gt hp)).mp dvd_rfl)
  have hb : sqPart m < 339 := by nlinarith
  have h := List.all_eq_true.mp balanced (sqPart m)
    (by rw [List.mem_range']; exact ⟨sqPart m - 1, by omega, by omega⟩)
  simpa only [balance, beq_iff_eq, sqPart_eq_one_iff hm0] using h

-- For n = 41 + 2i, the i-th entry is (p, Q(((p-1)/2)n)).
-- The five excluded n are marked (0,0).
private def certs : List (ℕ × ℕ) := [
  (13, 151), (0, 0), (41, 547), (5, 59), (5, 61), (0, 0),
  (61, 971), (17, 269), (101, 1733), (73, 1291), (113, 2081), (0, 0),
  (73, 1423), (5, 83), (29, 587), (53, 1123), (53, 1153), (37, 823),
  (13, 283), (5, 97), (0, 0), (37, 911), (13, 313), (73, 1907),
  (89, 2381), (53, 1439), (41, 1129), (17, 463), (29, 829), (137, 4093),
  (157, 4793), (5, 127), (137, 4339), (41, 1301), (97, 3181), (61, 2027),
  (41, 1373), (0, 0), (17, 569), (41, 1447), (13, 443), (5, 151),
  (41, 1523), (17, 619), (113, 4391), (13, 479), (97, 3881), (53, 2137),
  (13, 503), (89, 3719), (5, 173), (13, 521), (97, 4229), (41, 1787),
  (41, 1811), (137, 6247), (41, 1861), (29, 1319), (5, 193), (113, 5419),
  (13, 587), (37, 1783), (229, 11437), (113, 5689), (29, 1439), (97, 4993),
  (5, 211), (101, 5323), (193, 10333), (13, 653), (13, 659), (29, 1559),
  (37, 2027), (5, 227), (73, 4139), (29, 1627), (61, 3517), (37, 2137),
  (5, 239), (13, 727), (37, 2203), (101, 6173), (61, 3739), (29, 1759),
  (17, 1021), (197, 12569), (109, 6991), (29, 1831), (97, 6337), (109, 7187),
  (197, 13171), (113, 7589), (13, 823), (109, 7451), (5, 281), (5, 283),
  (13, 853), (157, 11149), (17, 1151), (5, 293), (13, 883), (41, 2957),
  (29, 2089), (173, 12917), (13, 911), (13, 919), (5, 311), (5, 313),
  (13, 941), (29, 2207), (37, 2857), (17, 1279), (13, 971), (29, 2273),
  (17, 1307), (5, 331), (17, 1327), (29, 2341), (461, 38737), (41, 3389),
  (17, 1367), (29, 2411), (41, 3463), (89, 7673), (37, 3163), (197, 17341),
  (13, 1069), (181, 16141), (181, 16249), (37, 3271), (173, 15739), (29, 2579),
  (41, 3709), (37, 3359), (29, 2633), (89, 8317), (157, 14843), (29, 2683),
  (17, 1543), (5, 389), (61, 5857), (17, 1571), (373, 36749), (53, 5171),
  (5, 401), (29, 2819), (41, 4049), (5, 409), (41, 4099), (677, 69661)]

private def test (i : ℕ) : Bool :=
  let n := 41 + 2*i
  let p := (certs.getD i (0,0)).1
  let q := (certs.getD i (0,0)).2
  let x := (p-1) / 2 * n
  decide (n ∈ ({43, 51, 63, 81, 115} : Finset ℕ) ∨
    (p < 2*n ∧ p%4 = 1 ∧ p.Prime ∧ (1 < q ∧ q.Coprime q.sqrt.factorial) ∧ x < 339^2 ∧ total x plus = total x minus + q))

private theorem prime_test {n : ℕ} (h : 1 < n ∧ n.Coprime n.sqrt.factorial) : n.Prime := by
  have a := (Nat.coprime_factorial_iff (Nat.ne_of_gt h.1)).mp h.2
  by_contra hnp
  exact a.not_ge (Nat.le_sqrt.mpr (by simpa [pow_two] using Nat.minFac_sq_le_self (by have := h.1; omega) hnp))

private theorem sound (i : ℕ) (n : ℕ) (e : 41 + 2*i = n)
    (h : test i = true) (hnot : n ∉ ({43, 51, 63, 81, 115} : Finset ℕ)) :
    ∃ p : ℕ, p < 2*n ∧ p%4 = 1 ∧ p.Prime ∧ (Q ((p-1)/2*n)).Prime := by
  simp only [test, e, decide_eq_true_eq] at h
  obtain ⟨hp, hr, hpp, hq, hx, hc⟩ := h.resolve_left hnot
  exact ⟨_, hp, hr, hpp, by rw [Nat.add_left_cancel ((formula hx).symm.trans hc)]; exact prime_test hq⟩

set_option maxRecDepth 4096 in
private theorem checked : (List.range 150).all test = true := by decide +kernel

end SquarefreePairs

theorem OMA.solution : OMA.R_oeis_a238645_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi ho hx
  obtain ⟨k, hk⟩ := ho
  exact SquarefreePairs.sound (k-20) n (by omega)
    (List.all_eq_true.mp SquarefreePairs.checked _ (List.mem_range.mpr (by omega))) hx
