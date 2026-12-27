import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H4_R1_H1_R1

/-!
Fang, Theorem 1.1. A branch with first prime powers 3³, 7, 11, 19ᵃ, 61ᵇ, 127ᶜ.

Subset sums of proper divisors of 2079 cover the central interval.
This coverage propagates along the six remaining prime powers.
Consequently only an excess of 6 can give a weird number. A congruence
for the remaining cofactor rules it out. The two finite tests below
check the prefix exponents and the first of the three variable primes.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f46fed9db745b9f864875e3b2d62891df00ba66d/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H1.R2.H4.R1.H1.R1.H1.lean (via LTS Wiki)
-- The interval and prime-power lemmas below specialize the cited method to 2079.
namespace WeirdGap127

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

private def ValidIvs (S : Finset ℕ) (ivs : List (ℕ × ℕ)) : Prop :=
  ∀ iv ∈ ivs, ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t

private def pushIv (iv : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [iv]
  | (a, b) :: rest =>
    if a ≤ iv.1 ∧ iv.1 ≤ b + 1 then (a, max b iv.2) :: rest
    else iv :: (a, b) :: rest

private lemma validIvs_pushIv {S : Finset ℕ} {iv : ℕ × ℕ} {acc : List (ℕ × ℕ)}
    (hiv : ∀ t, iv.1 ≤ t → t ≤ iv.2 → ∃ T ⊆ S, ∑ d ∈ T, d = t)
    (hacc : ValidIvs S acc) :
    ValidIvs S (pushIv iv acc) := by
  cases acc with
  | nil =>
    intro j hj t ht1 ht2
    simp only [pushIv, List.mem_singleton] at hj
    subst hj
    exact hiv t ht1 ht2
  | cons hd tl =>
    rcases hd with ⟨a, b⟩
    dsimp only [pushIv]
    split_ifs with h
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · by_cases htb : t ≤ b
        · exact hacc (a, b) (List.mem_cons_self ..) t ht1 htb
        · exact hiv t (by omega) (by omega)
      · exact hacc j (List.mem_cons_of_mem _ htl) t ht1 ht2
    · intro j hj t ht1 ht2
      rcases List.mem_cons.mp hj with rfl | htl
      · exact hiv t ht1 ht2
      · exact hacc j htl t ht1 ht2

private def mergeIvsRev : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, xs, ys, acc => xs ++ ys ++ acc
  | _ + 1, [], [], acc => acc
  | fuel + 1, x :: xs, [], acc => mergeIvsRev fuel xs [] (pushIv x acc)
  | fuel + 1, [], y :: ys, acc => mergeIvsRev fuel [] ys (pushIv y acc)
  | fuel + 1, x :: xs, y :: ys, acc =>
    if x.1 ≤ y.1 then mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
    else mergeIvsRev fuel (x :: xs) ys (pushIv y acc)

private lemma validIvs_mergeIvsRev {S : Finset ℕ} :
    ∀ (fuel : ℕ) (xs ys acc : List (ℕ × ℕ)),
      ValidIvs S xs → ValidIvs S ys → ValidIvs S acc →
      ValidIvs S (mergeIvsRev fuel xs ys acc)
  | 0, xs, ys, acc, hxs, hys, hacc => by
    intro j hj t ht1 ht2
    simp only [mergeIvsRev, List.mem_append] at hj
    rcases hj with (h | h) | h
    · exact hxs j h t ht1 ht2
    · exact hys j h t ht1 ht2
    · exact hacc j h t ht1 ht2
  | _ + 1, [], [], acc, _, _, hacc => hacc
  | fuel + 1, x :: xs, [], acc, hxs, _, hacc =>
    validIvs_mergeIvsRev fuel xs [] (pushIv x acc)
      (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
      (fun _ h => nomatch h)
      (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
  | fuel + 1, [], y :: ys, acc, _, hys, hacc =>
    validIvs_mergeIvsRev fuel [] ys (pushIv y acc)
      (fun _ h => nomatch h)
      (fun j hj => hys j (List.mem_cons_of_mem _ hj))
      (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)
  | fuel + 1, x :: xs, y :: ys, acc, hxs, hys, hacc => by
    dsimp only [mergeIvsRev]
    split_ifs
    · exact validIvs_mergeIvsRev fuel xs (y :: ys) (pushIv x acc)
        (fun j hj => hxs j (List.mem_cons_of_mem _ hj)) hys
        (validIvs_pushIv (hxs x (List.mem_cons_self ..)) hacc)
    · exact validIvs_mergeIvsRev fuel (x :: xs) ys (pushIv y acc)
        hxs (fun j hj => hys j (List.mem_cons_of_mem _ hj))
        (validIvs_pushIv (hys y (List.mem_cons_self ..)) hacc)

private def mergeIvs (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (mergeIvsRev (xs.length + ys.length + 1) xs ys []).reverse

private lemma validIvs_mergeIvs {S : Finset ℕ} {xs ys : List (ℕ × ℕ)}
    (hxs : ValidIvs S xs) (hys : ValidIvs S ys) :
    ValidIvs S (mergeIvs xs ys) := by
  intro j hj t ht1 ht2
  exact validIvs_mergeIvsRev _ xs ys [] hxs hys (fun _ h => nomatch h) j (List.mem_reverse.mp hj) t ht1 ht2

private def stepIvs (ivs : List (ℕ × ℕ)) (x : ℕ) : List (ℕ × ℕ) :=
  mergeIvs ivs (ivs.map fun iv => (iv.1 + x, iv.2 + x))

private lemma validIvs_stepIvs {S : Finset ℕ} {x : ℕ} {ivs : List (ℕ × ℕ)}
    (hx : x ∉ S) (h : ValidIvs S ivs) :
    ValidIvs (insert x S) (stepIvs ivs x) := by
  apply validIvs_mergeIvs
  · intro j hj t ht1 ht2
    obtain ⟨T, hT, hs⟩ := h j hj t ht1 ht2
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert x S), hs⟩
  · intro j hj t ht1 ht2
    obtain ⟨iv, hiv, rfl⟩ := List.mem_map.mp hj
    obtain ⟨T, hT, hs⟩ := h iv hiv (t - x) (by omega) (by omega)
    have hnx : x ∉ T := fun hxt => hx (hT hxt)
    refine ⟨insert x T, Finset.insert_subset_insert x hT, ?_⟩
    rw [Finset.sum_insert hnx, hs]; omega

private def subsetSumIvs : List ℕ → List (ℕ × ℕ)
  | [] => [(0, 0)]
  | x :: xs => stepIvs (subsetSumIvs xs) x

private lemma validIvs_subsetSumIvs : ∀ (l : List ℕ), l.Nodup → ValidIvs l.toFinset (subsetSumIvs l)
  | [], _ => by
    intro j hj t ht1 ht2
    simp only [subsetSumIvs, List.mem_singleton] at hj
    subst hj
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    simp; omega
  | x :: xs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    have hnot : x ∉ xs.toFinset := by simpa [List.mem_toFinset] using hx
    have ih := validIvs_subsetSumIvs xs hnd'
    have hstep := validIvs_stepIvs hnot ih
    simpa [subsetSumIvs, List.toFinset_cons] using hstep

private lemma validIvs_sub {A B : Finset ℕ} {ivs : List (ℕ × ℕ)} (hAB : A ⊆ B) (h : ValidIvs A ivs) :
    ValidIvs B ivs := by
  intro iv hiv t h1 h2
  obtain ⟨T, hT, hs⟩ := h iv hiv t h1 h2
  exact ⟨T, hT.trans hAB, hs⟩

private def containedB (ivs' ivs : List (ℕ × ℕ)) : Bool :=
  ivs'.all (fun iv => ivs.any (fun iv0 => decide (iv0.1 ≤ iv.1) && decide (iv.2 ≤ iv0.2)))

private lemma validIvs_contained {S : Finset ℕ} {ivs ivs' : List (ℕ × ℕ)} (hv : ValidIvs S ivs)
    (hc : containedB ivs' ivs = true) : ValidIvs S ivs' := by
  intro iv hiv t h1 h2
  obtain ⟨iv0, hiv0, h0⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc iv hiv)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
  exact hv iv0 hiv0 t (by omega) (by omega)

private lemma sum_div_split {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
  rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

private lemma combine {A q B : ℕ} (hA : 0 < A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hAB : A ∣ B)
    (hB : 0 < B) {U V : Finset ℕ} (hU : U ⊆ A.divisors) (hV : V ⊆ B.properDivisors) :
    ∃ T ⊆ (q * B).properDivisors, ∑ d ∈ T, d = ∑ d ∈ U, d + q * ∑ d ∈ V, d := by
  refine ⟨U ∪ V.image (fun v => q * v), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · have hxA := Nat.mem_divisors.mp (hU hx)
      have h1 := Nat.le_of_dvd hA hxA.1
      have h2 := Nat.le_of_dvd hB hAB
      have h3 := hq.two_le
      rw [Nat.mem_properDivisors]
      refine ⟨dvd_trans hxA.1 (dvd_trans hAB (dvd_mul_left B q)), ?_⟩
      nlinarith
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      have hv' := Nat.mem_properDivisors.mp (hV hv)
      rw [Nat.mem_properDivisors]
      exact ⟨Nat.mul_dvd_mul_left q hv'.1, Nat.mul_lt_mul_of_pos_left hv'.2 hq.pos⟩
  · have hdisj : Disjoint U (V.image (fun v => q * v)) := by
      rw [Finset.disjoint_left]
      intro x hxU hxV
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hxV
      exact hqA (dvd_trans (dvd_mul_right q v) (Nat.mem_divisors.mp (hU hxU)).1)
    rw [Finset.sum_union hdisj, Finset.sum_image
      (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hq.pos h), Finset.mul_sum]

private lemma sig_mul_pow {A q : ℕ} (hq : q.Prime) (hqA : ¬ q ∣ A) (j : ℕ) :
    ∑ d ∈ (A * q ^ j).divisors, d = (∑ d ∈ A.divisors, d) * sigmaPE q j := by
  rw [sum_divisors_mul_coprime
    (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqA).symm),
    sum_divisors_prime_pow_eq_sigmaPE hq]


/- ### Subset sums grow along a coprime prime power (threshold 27) -/

private def PP (A : ℕ) : Prop :=
  ∀ t, 27 ≤ t → t + 27 + A ≤ ∑ d ∈ A.divisors, d → ∃ U ⊆ A.properDivisors, ∑ d ∈ U, d = t

private def holes : List ℕ := [2, 5, 6, 26]

private def bad (b : ℕ) : Bool := holes.contains b
private def rep : ℕ → List ℕ
  | 1 => [1]
  | 3 => [3]
  | 4 => [1, 3]
  | 7 => [7]
  | 8 => [1, 7]
  | 9 => [9]
  | 10 => [1, 9]
  | 11 => [11]
  | 12 => [1, 11]
  | 13 => [1, 3, 9]
  | 14 => [3, 11]
  | 15 => [1, 3, 11]
  | 16 => [7, 9]
  | 17 => [1, 7, 9]
  | 18 => [7, 11]
  | 19 => [1, 7, 11]
  | 20 => [9, 11]
  | 21 => [21]
  | 22 => [1, 21]
  | 23 => [3, 9, 11]
  | 24 => [3, 21]
  | 25 => [1, 3, 21]
  | _ => []

private def shf : ℕ → ℕ
  | 2 => 1
  | 5 => 1
  | 6 => 2
  | 26 => 1
  | _ => 0

private lemma rep_ok : ∀ b, b < 27 → bad b = false →
    (rep b).sum = b ∧ (rep b).Nodup ∧ ∀ x ∈ rep b, 2079 % x = 0 ∧ x < 2079 := by decide

private lemma shift_ok : ∀ b, b < 27 → bad b = true →
    bad (b - shf b) = false ∧ shf b ≤ b ∧ shf b ≤ 2 := by decide

private lemma small_rep {B b : ℕ} (hP0 : 2079 ∣ B) (hB : 2079 ≤ B) (hb : b < 27) (hbad : bad b = false) :
    ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
  obtain ⟨hs, hnd, hx⟩ := rep_ok b hb hbad
  refine ⟨(rep b).toFinset, ?_, ?_⟩
  · intro x hxm
    have hx' := hx x (List.mem_toFinset.mp hxm)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans (Nat.dvd_of_mod_eq_zero hx'.1) hP0, by omega⟩
  · rw [List.sum_toFinset _ hnd]
    simpa using hs

private lemma half_core {A q B : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A)
    (hAB : A ∣ B) (hAleB : A ≤ B) (hPA : PP A) (hPB : PP B)
    (h1 : 3 * q + 53 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 54 * q + q * A ≤ q * ∑ d ∈ A.divisors, d)
    (hmono : (∑ d ∈ A.divisors, d) + B ≤ (∑ d ∈ B.divisors, d) + A)
    (t : ℕ) (ht : 27 ≤ t)
    (ht2 : 2 * t + q * B ≤ (∑ d ∈ A.divisors, d) + q * ∑ d ∈ B.divisors, d) :
    ∃ U ⊆ (q * B).properDivisors, ∑ d ∈ U, d = t := by
  have hq2 := hq.two_le
  have hdm := Nat.div_add_mod (t - 27) q
  have hml := Nat.mod_lt (t - 27) hq.pos
  obtain ⟨a, b, hab, ha3, haq, hbb, hbt⟩ : ∃ a b, t = a + q * b ∧ 27 ≤ a ∧ a ≤ 3 * q + 26 ∧
      (b < 27 → bad b = false) ∧ q * b + 27 ≤ t := by
    by_cases hbad : (t - 27) / q < 27 ∧ bad ((t - 27) / q) = true
    · obtain ⟨hb1, hb2, hb3⟩ := shift_ok _ hbad.1 hbad.2
      have hqs : q * shf ((t - 27) / q) ≤ q * 2 := Nat.mul_le_mul_left q hb3
      have hqb : q * shf ((t - 27) / q) ≤ q * ((t - 27) / q) := Nat.mul_le_mul_left q hb2
      have hsub : q * ((t - 27) / q - shf ((t - 27) / q)) =
          q * ((t - 27) / q) - q * shf ((t - 27) / q) := Nat.mul_sub _ _ _
      exact ⟨27 + (t - 27) % q + q * shf ((t - 27) / q), (t - 27) / q - shf ((t - 27) / q),
        by omega, by omega, by omega, fun _ => hb1, by omega⟩
    · refine ⟨27 + (t - 27) % q, (t - 27) / q, by omega, by omega, by omega, ?_, by omega⟩
      intro hlt
      cases hbq : bad ((t - 27) / q)
      · rfl
      · exact absurd ⟨hlt, hbq⟩ hbad
  obtain ⟨U, hU, hUs⟩ := hPA a ha3 (by omega)
  have hV : ∃ V ⊆ B.properDivisors, ∑ d ∈ V, d = b := by
    rcases Nat.lt_or_ge b 27 with hb | hb
    · exact small_rep (dvd_trans hP0 hAB) (by omega) hb (hbb hb)
    · refine hPB b hb ?_
      by_contra hc
      have e1 : q * (∑ d ∈ B.divisors, d) < q * (b + 27 + B) :=
        Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
      have e2 : q * ((∑ d ∈ A.divisors, d) + B) ≤ q * ((∑ d ∈ B.divisors, d) + A) :=
        Nat.mul_le_mul_left q hmono
      simp only [Nat.mul_add] at e1 e2
      omega
  obtain ⟨V, hVs, hVsum⟩ := hV
  obtain ⟨W, hW, hWs⟩ := combine (by omega) hq hqA hAB (by omega)
    (hU.trans Nat.properDivisors_subset_divisors) hVs
  exact ⟨W, hW, by rw [hWs, hUs, hVsum, hab]⟩

private lemma step {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hq : q.Prime) (hqA : ¬ q ∣ A) (hP : PP A)
    (h1 : 3 * q + 53 + A ≤ ∑ d ∈ A.divisors, d)
    (h2 : (∑ d ∈ A.divisors, d) + 54 * q + q * A ≤ q * ∑ d ∈ A.divisors, d) :
    ∀ j, PP (A * q ^ j) := by
  intro j
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    have hq2 := hq.two_le
    have hX : 1 ≤ q ^ j := Nat.one_le_pow _ _ hq.pos
    have hXY := sigmaPE_ge_pow q j
    have hBpos : 0 < A * q ^ j := Nat.mul_pos (by omega) (by omega)
    have hAleB : A ≤ A * q ^ j := Nat.le_mul_of_pos_right A hX
    have hN : A * q ^ (j + 1) = q * (A * q ^ j) := by rw [pow_succ]; ring
    have hσB := sig_mul_pow hq hqA j
    have hσN : ∑ d ∈ (A * q ^ (j + 1)).divisors, d =
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d := by
      rw [sig_mul_pow hq hqA (j + 1), sigmaPE_succ_eq, hσB]; ring
    have hsA := sum_div_split (show 0 < A by omega)
    have hAσ : A ≤ ∑ d ∈ A.divisors, d := by omega
    have hmono : (∑ d ∈ A.divisors, d) + A * q ^ j ≤ (∑ d ∈ (A * q ^ j).divisors, d) + A := by
      rw [hσB]
      have k1 : (∑ d ∈ A.divisors, d) * q ^ j ≤ (∑ d ∈ A.divisors, d) * sigmaPE q j :=
        Nat.mul_le_mul_left _ hXY
      have k2 : ((∑ d ∈ A.divisors, d) - A) * 1 ≤ ((∑ d ∈ A.divisors, d) - A) * q ^ j :=
        Nat.mul_le_mul_left _ hX
      rw [Nat.sub_mul, Nat.sub_mul, mul_one] at k2
      have k3 : A * q ^ j ≤ (∑ d ∈ A.divisors, d) * q ^ j := Nat.mul_le_mul_right _ hAσ
      omega
    have hsN := sum_div_split (show 0 < A * q ^ (j + 1) by rw [hN]; exact Nat.mul_pos hq.pos hBpos)
    intro t ht3 htle
    rw [hσN] at htle hsN
    rw [hN] at htle hsN ⊢
    by_cases hh : 2 * t + q * (A * q ^ j) ≤
        (∑ d ∈ A.divisors, d) + q * ∑ d ∈ (A * q ^ j).divisors, d
    · exact half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono t ht3 hh
    · obtain ⟨U, hU, hUs⟩ := half_core hA hP0 hq hqA (dvd_mul_right A _) hAleB hP ih h1 h2 hmono
        ((∑ d ∈ A.divisors, d) + q * (∑ d ∈ (A * q ^ j).divisors, d) - q * (A * q ^ j) - t)
        (by omega) (by omega)
      refine ⟨(q * (A * q ^ j)).properDivisors \ U, Finset.sdiff_subset, ?_⟩
      have := Finset.sum_sdiff (f := fun d : ℕ => d) hU
      omega

/- ### Growing the base: the condition h2 comes from the ratio sigma(A)/A >= 1800/1000 -/

private lemma grow' {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q)
    (h1 : 3 * q + 53 + A ≤ ∑ d ∈ A.divisors, d) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d := by
  have h2 : (∑ d ∈ A.divisors, d) + 54 * q + q * A ≤ q * ∑ d ∈ A.divisors, d := by
    have k1 : q * (1800 * A) ≤ q * (1000 * ∑ d ∈ A.divisors, d) := Nat.mul_le_mul_left q hr
    have k2 : 19 * (∑ d ∈ A.divisors, d) ≤ q * ∑ d ∈ A.divisors, d := Nat.mul_le_mul_right _ hlo
    have k3 : q * 2079 ≤ q * A := Nat.mul_le_mul_left q hA
    have e1 : q * (1800 * A) = 1800 * (q * A) := by ring
    have e2 : q * (1000 * ∑ d ∈ A.divisors, d) = 1000 * (q * ∑ d ∈ A.divisors, d) := by ring
    rw [e1, e2] at k1
    omega
  refine ⟨step hA hP0 hq hqA hP h1 h2 e, ?_⟩
  rw [sig_mul_pow hq hqA e]
  calc 1800 * (A * q ^ e) = (1800 * A) * q ^ e := by ring
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * q ^ e := Nat.mul_le_mul_right _ hr
    _ ≤ (1000 * ∑ d ∈ A.divisors, d) * sigmaPE q e := Nat.mul_le_mul_left _ (sigmaPE_ge_pow q e)
    _ = 1000 * ((∑ d ∈ A.divisors, d) * sigmaPE q e) := by ring

private lemma grow {A q : ℕ} (hA : 2079 ≤ A) (hP0 : 2079 ∣ A) (hP : PP A)
    (hr : 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d)
    (hq : q.Prime) (hqA : ¬ q ∣ A) (hlo : 19 ≤ q) (hs : 4 * q + 61 ≤ A) (e : ℕ) :
    PP (A * q ^ e) ∧ 1800 * (A * q ^ e) ≤ 1000 * ∑ d ∈ (A * q ^ e).divisors, d :=
  grow' hA hP0 hP hr hq hqA hlo (by omega) e

private def descB : List ℕ → Bool
  | x :: y :: ys => Nat.blt y x && descB (y :: ys)
  | _ => true

private lemma descB_lt : ∀ {x : ℕ} {l : List ℕ}, descB (x :: l) = true → ∀ z ∈ l, z < x
  | _, [], _, z, hz => by simp at hz
  | x, y :: ys, h, z, hz => by
    simp only [descB, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hz with rfl | hz
    · exact h.1
    · exact lt_trans (descB_lt h.2 z hz) h.1

private lemma nodup_of_descB : ∀ {l : List ℕ}, descB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    refine List.nodup_cons.mpr ⟨fun hx => lt_irrefl x (descB_lt h x hx), ?_⟩
    cases l with
    | nil => exact List.nodup_nil
    | cons y ys =>
      simp only [descB, Bool.and_eq_true] at h
      exact nodup_of_descB h.2

private def mergeD : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | x :: xs, ys => ys.takeWhile (fun y => Nat.blt x y) ++ x :: mergeD xs (ys.dropWhile (fun y => Nat.blt x y))

private def ppowD (p : ℕ) (L : List ℕ) : ℕ → List ℕ
  | 0 => L
  | a + 1 => mergeD (L.map (fun d => d * p ^ (a + 1))) (ppowD p L a)

private def divsS (fs : List (ℕ × ℕ)) : List ℕ := fs.foldr (fun pe acc => ppowD pe.1 acc pe.2) [1]

private def baseOK (P S : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  descB (divsS fs) &&
  ((divsS fs).filter (fun d => decide (d < P))).all (fun d => decide (P % d = 0)) &&
  (decide (S < P + 54) ||
    containedB [(27, S - P - 27)] (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P))))) &&
  decide (1800 * P ≤ 1000 * S)

private lemma pp_of_baseOK {P S : ℕ} {fs : List (ℕ × ℕ)} (hS : ∑ d ∈ P.divisors, d = S)
    (hok : baseOK P S fs = true) : PP P ∧ 1800 * P ≤ 1000 * ∑ d ∈ P.divisors, d := by
  unfold baseOK at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨hnd, hdv⟩, hc⟩, hr⟩ := hok
  refine ⟨?_, by rw [hS]; exact of_decide_eq_true hr⟩
  have hv : ValidIvs P.properDivisors
      (subsetSumIvs ((divsS fs).filter (fun d => decide (d < P)))) := by
    refine validIvs_sub ?_ (validIvs_subsetSumIvs _ ((nodup_of_descB hnd).filter _))
    intro d hd
    rw [List.mem_toFinset] at hd
    have h4 := of_decide_eq_true (List.all_eq_true.mp hdv d hd)
    have h5 := of_decide_eq_true (List.mem_filter.mp hd).2
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h4, h5⟩
  intro t ht htle
  rw [hS] at htle
  rcases hc with hc | hc
  · have := of_decide_eq_true hc
    omega
  · exact validIvs_contained hv hc _ (List.mem_singleton_self _) t ht (by simp only; omega)

private lemma ndvd_mul2 {q a b : ℕ} (hq : q.Prime) (h1 : ¬ q ∣ a) (h2 : ¬ q ∣ b) : ¬ q ∣ a * b :=
  fun h => ((Nat.Prime.dvd_mul hq).mp h).elim h1 h2

private lemma ndvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma initial : ∑ d ∈ (2079 : ℕ).divisors, d = 3840 := by
  rw [show (2079 : ℕ) = 3 ^ 3 * 7 ^ 1 * 11 ^ 1 by decide]
  rw [sig_mul_pow (A := 3 ^ 3 * 7 ^ 1) (by decide : Nat.Prime 11) (by decide) 1,
      sig_mul_pow (A := 3 ^ 3) (by decide : Nat.Prime 7) (by decide) 1,
      sum_divisors_prime_pow_eq_sigmaPE (by decide : Nat.Prime 3)]
  decide

private lemma growBase : PP 2079 ∧ 1800 * 2079 ≤ 1000 * ∑ d ∈ (2079 : ℕ).divisors, d :=
  pp_of_baseOK (fs := [(3,3), (7,1), (11,1)]) initial (by decide +kernel)

private lemma only_six {n : ℕ} (hn : 2079 ≤ n) (hd : 2079 ∣ n) (hw : n.Weird)
    (hPP : PP n) (hs : 3 ∣ ∑ d ∈ n.divisors, d) :
    ∑ d ∈ n.divisors, d = 2 * n + 6 := by
  have ha : n < ∑ d ∈ n.properDivisors, d := hw.1
  have hn3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 2079) hd
  have hsplit := sum_div_split (show 0 < n by omega)
  let e := (∑ d ∈ n.divisors, d) - 2 * n
  by_contra hne
  apply hw.2
  have hex : ∃ U ⊆ n.properDivisors, ∑ d ∈ U, d = e := by
    rcases Nat.lt_or_ge e 27 with h | h
    · apply small_rep hd hn h
      by_contra he
      have hb : e ∈ holes := List.contains_iff_mem.mp (show bad e = true by simpa using he)
      simp only [holes, List.mem_cons, List.not_mem_nil, or_false] at hb
      dsimp only [e] at hb
      omega
    · apply hPP e h
      dsimp only [e]
      omega
  obtain ⟨U, hU, hsum⟩ := hex
  exact pseudoperfect_of_complement (by omega) (by omega) hU hsum

/- A residue test for σ(n) = 2n + 6. Write n = A R and S = σ(A).
   If w satisfies 2Aw ≡ 6 modulo S then S divides 6R + (6w mod S).
   A size bound leaves just two candidate multiples. Every remaining prime
   is large, so R avoids the small primes. Also R ≡ 1 modulo 3, since
   a prime power congruent to -1 would give a second factor 3 in σ(n). -/

private def wheel : ℕ := 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31

-- Euclidean coefficient, checked by the congruence in residueTest.
private def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | k+1, x, y, u, v =>
    if y = 0 then u else coeff m k y (x % y) v (u + m - (x / y * v) % m)

private def reject (cap x : ℕ) : Bool :=
  decide (6 * cap < x) || x / 6 % 3 != 1 || Nat.gcd wheel (x / 6) != 1

private def residueTest (A S : ℕ) : Bool :=
  let cap := 10 ^ 21 / A
  let w := coeff S 90 (2 * A) S 1 0
  let m := (6 * w) % S
  decide (6 < Nat.gcd (2 * A) S) ||
    ((2 * A * w % S == 6 % S) && decide (6 * cap < 2 * S) &&
      reject cap (S - m) && reject cap (2 * S - m))

private def prefixTest (a b c : ℕ) : Bool :=
  let P := 2079 * 19 ^ a * 61 ^ b * 127 ^ c
  let S := 3840 * sigmaPE 19 a * sigmaPE 61 b * sigmaPE 127 c
  (a == 1 && b == 1 && c == 1) || decide (10^21 ≤ P * 129^3) || residueTest P S

private def primeTest (p d : ℕ) : Bool :=
  Nat.gcd wheel p != 1 || residueTest (306014247 * p ^ d) (609484800 * sigmaPE p d)

private lemma allPrefix : ∀ a, a < 5 → ∀ b, b < 4 → ∀ c, c < 3 →
    prefixTest (a+1) (b+1) (c+1) = true := by decide +kernel

set_option maxRecDepth 4000 in
private lemma allPrime : ∀ i, i < 336 → ∀ j, j < 3 →
    primeTest (129 + 2*i) (j+1) = true := by decide +kernel

private lemma wheel_ok {q : ℕ} (hq : q.Prime) (hl : 129 ≤ q) : wheel.Coprime q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  unfold wheel
  simp only [hq.dvd_mul]
  have nd : ∀ i, 0 < i → i < 129 → ¬ q ∣ i := by
    intro i hi hi' hm
    have := Nat.le_of_dvd hi hm
    omega
  simp only [nd 2 (by decide) (by decide), nd 3 (by decide) (by decide),
    nd 5 (by decide) (by decide), nd 7 (by decide) (by decide),
    nd 11 (by decide) (by decide), nd 13 (by decide) (by decide),
    nd 17 (by decide) (by decide), nd 19 (by decide) (by decide),
    nd 23 (by decide) (by decide), nd 29 (by decide) (by decide),
    nd 31 (by decide) (by decide), or_self, not_false_eq_true]

private lemma test_sound {A S R : ℕ} (h : residueTest A S = true)
    (hA : 0 < A) (hS : 0 < S) (hcap : A * R < 10^21)
    (hw : wheel.Coprime R) (h3 : R % 3 = 1) (hd : S ∣ 2 * A * R + 6) : False := by
  let cap := 10 ^ 21 / A
  let w := coeff S 90 (2 * A) S 1 0
  let m := 6 * w % S
  have hc : R ≤ cap := (Nat.le_div_iff_mul_le hA).mpr (by rw [mul_comm]; exact hcap.le)
  have hr : reject cap (6 * R) = false := by
    have hg : Nat.gcd wheel R = 1 := hw
    simp [reject, Nat.mul_div_cancel_left _ (by decide : 0 < 6), hg, h3, hc]
  simp only [residueTest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with h | ⟨⟨⟨hco, hc2⟩, h1⟩, h2⟩
  · have hd' : Nat.gcd (2 * A) S ∣ 6 :=
      (Nat.dvd_add_iff_right ((Nat.gcd_dvd_left _ S).mul_right R)).mpr
        (dvd_trans (Nat.gcd_dvd_right _ _) hd)
    exact Nat.not_lt.mpr (Nat.le_of_dvd (by decide) hd') h
  · have hco' : 2 * A * w ≡ 6 [MOD S] := hco
    have hm := (hco'.mul_right R).add (Nat.mod_modEq (6 * w) S).symm
    rw [show 2 * A * w * R + 6 * w = (2 * A * R + 6) * w by ring] at hm
    have hdiv : S ∣ 6 * R + m := Nat.modEq_zero_iff_dvd.mp
      (hm.symm.trans (hd.mul_right w).modEq_zero_nat)
    have hm' : m < S := Nat.mod_lt _ hS
    change 6 * cap < 2 * S at hc2
    change reject cap (S - m) = true at h1
    change reject cap (2 * S - m) = true at h2
    obtain ⟨k, hk⟩ := hdiv
    have hk3 : k < 3 := by
      by_contra! he
      have := Nat.mul_le_mul_left S he
      omega
    have hcases : k = 1 ∨ k = 2 := by
      have : k ≠ 0 := by rintro rfl; simp at hk; omega
      omega
    rcases hcases with rfl | rfl
    · rw [show S - m = 6 * R by omega, hr] at h1
      contradiction
    · rw [show 2 * S - m = 6 * R by omega, hr] at h2
      contradiction

private lemma mod_three {p : ℕ} (hp : p.Prime) (h : 129 ≤ p) (i : ℕ) :
    p ^ i % 3 = 1 ∨ 3 ∣ sigmaPE p i := by
  have hnd : ¬3 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd 3 hd with he | he <;> omega
  have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hp3 with hp3 | hp3
  · left
    rw [Nat.pow_mod, hp3, one_pow]
    decide
  · have aux : (p^i % 3 = 1 ∧ sigmaPE p i % 3 = 1) ∨
        (p^i % 3 = 2 ∧ sigmaPE p i % 3 = 0) := by
      induction i with
      | zero => simp [sigmaPE]
      | succ i ih =>
        rw [pow_succ, sigmaPE_succ_eq]
        rcases ih with ⟨hi, hs⟩ | ⟨hi, hs⟩
        · right
          rw [Nat.mul_mod, hi, hp3, Nat.add_mod, Nat.mul_mod p, hp3, hs]
          decide
        · left
          rw [Nat.mul_mod, hi, hp3, Nat.add_mod, Nat.mul_mod p, hp3, hs]
          decide
    exact aux.imp And.left (fun h => Nat.dvd_of_mod_eq_zero h.2)

private lemma bound800 {p : ℕ} (hp : 800 ≤ p) (e : ℕ) :
    799 * sigmaPE p e + 1 ≤ 800 * p ^ e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    rw [sigmaPE_succ_eq, pow_succ]
    calc
      _ = 800 + (799 * sigmaPE p e) * p := by ring
      _ ≤ p + (799 * sigmaPE p e) * p := Nat.add_le_add_right hp _
      _ = (799 * sigmaPE p e + 1) * p := by ring
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right p ih

private lemma large_primes {p q r d e f : ℕ} (hp : 800 ≤ p) (hq : 800 ≤ q) (hr : 800 ≤ r)
    (h : 609484800 * (sigmaPE p d * (sigmaPE q e * sigmaPE r f)) =
      2 * 306014247 * (p^d * (q^e * r^f)) + 6) : False := by
  have H : 799^3 * (sigmaPE p d * (sigmaPE q e * sigmaPE r f)) ≤
      800^3 * (p^d * (q^e * r^f)) := by
    have hh := Nat.mul_le_mul (Nat.le_of_succ_le (bound800 hp d))
      (Nat.mul_le_mul (Nat.le_of_succ_le (bound800 hq e)) (Nat.le_of_succ_le (bound800 hr f)))
    convert hh using 1 <;> ring
  omega

set_option maxHeartbeats 1200000 in
private lemma no_tail {A S p q r d e f : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hodd : Odd p)
    (hp0 : 129 ≤ p) (hq0 : p ≤ q) (hr0 : q ≤ r)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hA : 0 < A) (hS : 0 < S) (h9 : 9 ∣ A) (hs3 : 3 ∣ S)
    (hc : A * (p^d * (q^e * r^f)) < 10^21)
    (h : S * (sigmaPE p d * (sigmaPE q e * sigmaPE r f)) =
      2 * A * (p^d * (q^e * r^f)) + 6)
    (hcase : A = 306014247 ∧ S = 609484800 ∨ residueTest A S = true) : False := by
  have h3 : ¬ 3 ∣ sigmaPE p d * (sigmaPE q e * sigmaPE r f) := by
    intro hz
    have h9' : 9 ∣ S * (sigmaPE p d * (sigmaPE q e * sigmaPE r f)) := Nat.mul_dvd_mul hs3 hz
    rw [h] at h9'
    have h9'' := (h9.mul_left 2).mul_right (p^d * (q^e * r^f))
    omega
  have h3p := (mod_three hp hp0 d).resolve_right (fun z => h3 (z.mul_right _))
  have h3t : ¬ 3 ∣ sigmaPE q e * sigmaPE r f := fun z => h3 (z.mul_left _)
  have h3q := (mod_three hq (by omega) e).resolve_right (fun z => h3t (z.mul_right _))
  have h3r := (mod_three hr (by omega) f).resolve_right (fun z => h3t (z.mul_left _))
  have h3qr : (q^e * r^f) % 3 = 1 := by rw [Nat.mul_mod, h3q, h3r]
  have hw := wheel_ok hp hp0
  have hwt := ((wheel_ok hq (by omega)).pow_right e).mul_right
    ((wheel_ok hr (by omega)).pow_right f)
  rcases hcase with ⟨rfl,rfl⟩ | htest
  · have hsm : p < 800 := by
      by_contra! hbig
      exact large_primes hbig (by omega) (by omega) h
    have hd3 : d ≤ 3 := by
      by_contra! hbig
      have hlo : 129^4 * (129^1 * 129^1) ≤ p^d * (q^e * r^f) :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hp0 4).trans (Nat.pow_le_pow_right hp.pos hbig))
          (Nat.mul_le_mul ((Nat.pow_le_pow_left (show 129 ≤ q by omega) 1).trans
            (Nat.pow_le_pow_right hq.pos he)) ((Nat.pow_le_pow_left (show 129 ≤ r by omega) 1).trans
            (Nat.pow_le_pow_right hr.pos hf)))
      omega
    have hpo := Nat.odd_iff.mp hodd
    have htest := allPrime ((p - 129) / 2) (by omega) (d - 1) (by omega)
    rw [show 129 + 2 * ((p - 129) / 2) = p by omega, show d - 1 + 1 = d by omega] at htest
    have hw1 : Nat.gcd wheel p = 1 := hw
    simp only [primeTest, hw1, bne_self_eq_false, Bool.false_or] at htest
    apply test_sound htest (Nat.mul_pos (by decide) (pow_pos hp.pos _))
      (Nat.mul_pos (by decide) (sigmaPE_pos _ _)) _ hwt h3qr
    · exact ⟨sigmaPE q e * sigmaPE r f, by simpa only [mul_assoc] using h.symm⟩
    · rwa [mul_assoc]
  · apply test_sound htest hA hS hc ((hw.pow_right d).mul_right hwt)
    · rw [Nat.mul_mod, h3p, h3qr]
    · exact ⟨_, h.symm⟩

private def first (a b c : ℕ) := 2079 * 19 ^ a * 61 ^ b * 127 ^ c
private def firstSum (a b c : ℕ) := 3840 * sigmaPE 19 a * sigmaPE 61 b * sigmaPE 127 c

private lemma first_mono {a b c i j k : ℕ} (ha : i ≤ a) (hb : j ≤ b) (hc : k ≤ c) :
    first i j k ≤ first a b c :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 19) ha))
    (Nat.pow_le_pow_right (by decide : 0 < 61) hb))
    (Nat.pow_le_pow_right (by decide : 0 < 127) hc)

private lemma first_cases {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hlt : first a b c * 129^3 < 10^21) :
    first a b c = 306014247 ∧ firstSum a b c = 609484800 ∨
      residueTest (first a b c) (firstSum a b c) = true := by
  have ha' : a < 6 := by
    by_contra! h
    exact (by decide : ¬ first 6 1 1 * 129^3 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (first_mono h hb hc)) hlt)
  have hb' : b < 5 := by
    by_contra! h
    exact (by decide : ¬ first 1 5 1 * 129^3 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (first_mono ha h hc)) hlt)
  have hc' : c < 4 := by
    by_contra! h
    exact (by decide : ¬ first 1 1 4 * 129^3 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (first_mono ha hb h)) hlt)
  have h := allPrefix (a-1) (by omega) (b-1) (by omega) (c-1) (by omega)
  rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.sub_add_cancel hc] at h
  simp only [prefixTest, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (⟨⟨rfl, rfl⟩, rfl⟩ | h) | h
  · left; decide
  · exact False.elim ((Nat.not_le_of_lt hlt) h)
  · exact Or.inr h

/-- Information propagated across a new prime power. -/
private structure Covered (A S : ℕ) : Prop where
  lower : 2079 ≤ A
  factor : 2079 ∣ A
  total : ∑ d ∈ A.divisors, d = S
  div3 : 3 ∣ S
  interval : PP A
  ratio : 1800 * A ≤ 1000 * ∑ d ∈ A.divisors, d

private lemma extend {A S p : ℕ} (h : Covered A S) (hp : p.Prime)
    (hnd : ¬ p ∣ A) (hlo : 19 ≤ p) (hsize : 4*p+61 ≤ A) (e : ℕ) :
    Covered (A * p^e) (S * sigmaPE p e) := by
  have hs := grow h.lower h.factor h.interval h.ratio hp hnd hlo hsize e
  refine ⟨h.lower.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)), h.factor.mul_right _,
    ?_, h.div3.mul_right _, hs.1, hs.2⟩
  rw [sig_mul_pow hp hnd e, h.total]

private lemma six_of_covered {A S : ℕ} (h : Covered A S) (hw : A.Weird) : S = 2 * A + 6 := by
  have hd : 3 ∣ ∑ d ∈ A.divisors, d := h.total.symm ▸ h.div3
  exact h.total.symm.trans (only_six h.lower h.factor hw h.interval hd)

private lemma base_free {p : ℕ} (hp : p.Prime) (hl : 19 ≤ p) : ¬ p ∣ 2079 := by
  rw [show (2079 : ℕ) = 3^3 * 7^1 * 11^1 by decide]
  exact ndvd_mul2 hp (ndvd_mul2 hp (ndvd_pow hp (by decide : Nat.Prime 3) (by omega))
    (ndvd_pow hp (by decide : Nat.Prime 7) (by omega)))
    (ndvd_pow hp (by decide : Nat.Prime 11) (by omega))

private lemma first_free {p : ℕ} (hp : p.Prime) (hl : 129 ≤ p) (a b c : ℕ) :
    ¬ p ∣ first a b c :=
  ndvd_mul2 hp (ndvd_mul2 hp (ndvd_mul2 hp (base_free hp (by omega))
    (ndvd_pow hp (by decide : Nat.Prime 19) (by omega)))
    (ndvd_pow hp (by decide : Nat.Prime 61) (by omega)))
    (ndvd_pow hp (by decide : Nat.Prime 127) (by omega))

private lemma first_covered (a b c : ℕ) : Covered (first a b c) (firstSum a b c) := by
  have h : Covered 2079 3840 :=
    ⟨le_rfl, dvd_refl _, initial, by decide, growBase.1, growBase.2⟩
  have u : Nat.Prime 19 := by decide
  have v : Nat.Prime 61 := by decide
  have w : Nat.Prime 127 := by decide
  have h1 := extend h u (by decide) (by decide) (by decide) a
  have h2 := extend h1 v (ndvd_mul2 v (by decide) (ndvd_pow v u (by decide)))
    (by decide) (le_trans (by decide : 4*61+61 ≤ 2079) h1.lower) b
  exact extend h2 w (ndvd_mul2 w (ndvd_mul2 w (by decide) (ndvd_pow w u (by decide)))
    (ndvd_pow w v (by decide))) (by decide) (le_trans (by decide : 4*127+61 ≤ 2079) h2.lower) c

set_option maxHeartbeats 900000 in
private lemma ruled_out {a b c p q r d e f : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hodd : Odd p)
    (hp0 : 129 ≤ p) (hq0 : p+2 ≤ q) (hr0 : q+2 ≤ r)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hlt : first a b c * (p^d * (q^e * r^f)) < 10^21)
    (hw : (first a b c * (p^d * (q^e * r^f))).Weird) : False := by
  let A := first a b c
  have hA : 306014247 ≤ A := first_mono ha hb hc
  have hpd : 129 ≤ p ^ d := hp0.trans (Nat.le_self_pow (by omega) _)
  have hqe : 129 ≤ q ^ e := (show 129 ≤ q by omega).trans (Nat.le_self_pow (by omega) _)
  have hrf : 129 ≤ r ^ f := (show 129 ≤ r by omega).trans (Nat.le_self_pow (by omega) _)
  have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_left A
    (Nat.mul_le_mul hpd (Nat.mul_le_mul hqe hrf))) hlt
  have hpr : A * (p * (q * r)) < 10^21 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left A (Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
      (Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)))) hlt
  have hpn : p < 1000000 := by
    by_contra! hn
    have hlim := lt_of_le_of_lt (Nat.mul_le_mul hA (Nat.mul_le_mul hn
      (Nat.mul_le_mul (show 1000000 ≤ q by omega) (show 1000000 ≤ r by omega)))) hpr
    exact absurd hlim (by decide)
  have hrn : r < 200000000 := by
    by_contra! hn
    have hlim := lt_of_le_of_lt (Nat.mul_le_mul hA
      (Nat.mul_le_mul hp0 (Nat.mul_le_mul (show 129 ≤ q by omega) hn))) hpr
    exact absurd hlim (by decide)
  have hstart := first_covered a b c
  have h1 := extend hstart hp (first_free hp hp0 a b c)
    (by omega) (show 4*p+61 ≤ A by omega) d
  have hA1 : 306014247 * 129 ≤ A * p ^ d := Nat.mul_le_mul hA hpd
  have h2 := extend h1 hq (ndvd_mul2 hq (first_free hq (by omega) a b c)
    (ndvd_pow hq hp (by omega))) (by omega) (show 4*q+61 ≤ A * p^d by omega) e
  have hA2 := Nat.mul_le_mul hA1 hqe
  have h3 := extend h2 hr (ndvd_mul2 hr (ndvd_mul2 hr (first_free hr (by omega) a b c)
    (ndvd_pow hr hp (by omega))) (ndvd_pow hr hq (by omega)))
    (by omega) (show 4*r+61 ≤ A * p^d * q^e by omega) f
  have hs := six_of_covered h3 (by simpa only [mul_assoc] using hw)
  have hS : 0 < firstSum a b c := by
    unfold firstSum
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (sigmaPE_pos _ _))
      (sigmaPE_pos _ _)) (sigmaPE_pos _ _)
  refine no_tail hp hq hr hodd hp0 (by omega) (by omega) hd he hf
    (show 0 < A by omega) hS (dvd_trans (by decide : 9 ∣ 2079) hstart.factor)
    hstart.div3 hlt ?_ (first_cases ha hb hc hsmall)
  simpa only [A, mul_assoc] using hs

end WeirdGap127

open WeirdGap127

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H2_R1_H4_R1_H1_R1.H2]
  intro xs ys hm _
  obtain ⟨hs, ht, hl⟩ := hm
  rcases xs with _ | ⟨⟨a1,e1⟩, _ | ⟨⟨a2,e2⟩, _ | ⟨⟨a3,e3⟩, _ | ⟨⟨a4,a⟩,
    _ | ⟨⟨a5,b⟩, _ | ⟨⟨a6,c⟩, _ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;> simp at hs
  obtain ⟨⟨-, rfl, -, h1⟩, ⟨-, rfl, -, h2⟩, ⟨-, rfl, -, h3⟩,
    ⟨-, rfl, ha⟩, ⟨-, rfl, hb⟩, ⟨-, rfl, hc⟩⟩ := hs
  subst h1; subst h2; subst h3
  rcases ys with _ | ⟨⟨p,d⟩, _ | ⟨⟨q,e⟩, _ | ⟨⟨r,f⟩, _ | ⟨_,_⟩⟩⟩⟩ <;> simp at hl
  simp only [List.foldr_cons, List.foldr_nil] at ht
  obtain ⟨hp0, -, hp, hodd, hd, hq0, -, hq, -, he, hr0, -, hr, -, hf, -⟩ := ht
  suffices H : ∀ n : ℕ, n = first a b c * (p^d * (q^e * r^f)) →
      n < 10^21 → n.Weird → (∀ m ∈ n.properDivisors, m.Deficient) → False by
    apply H
    simp only [first, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rintro n rfl hlt hw _
  exact ruled_out ha hb hc hp hq hr hodd hp0 hq0 hr0 hd he hf hlt hw
