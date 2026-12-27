import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1

/-
The divisor sum at 315 is 624. Abundancy bounds the fourth and
fifth primes, leaving finitely many middle-interval checks. Lift the
interval through all prime powers. For small excesses use translates
of the 315 interval and explicit congruence obstructions.

Uses the interval and complement argument of S105 by @adammcarter, PR #242664.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6c6531b52b94dfd7533d2b6298dcf985cf13b59/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H4.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)
namespace Seed311

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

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

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3
private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

/- ### Verified merged interval-list subset-sum certifier -/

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

private def nodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupBool xs

private lemma nodup_of_nodupBool : ∀ {l : List ℕ}, nodupBool l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨?_, nodup_of_nodupBool h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.mpr hmem
    rw [h.1] at this; cases this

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

private def Cov (u N : ℕ) : Prop :=
  ∀ t, u ≤ t → t + u ≤ ∑ d ∈ N.properDivisors, d → ∃ T ⊆ N.properDivisors, ∑ d ∈ T, d = t

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma prop_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) : d.properDivisors ⊆ N.properDivisors := by
  intro x hx
  rw [Nat.mem_properDivisors] at hx ⊢
  exact ⟨hx.1.trans h, lt_of_lt_of_le hx.2 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h)⟩

private lemma propsum_mono {d N : ℕ} (h : d ∣ N) (hN : N ≠ 0) :
    ∑ x ∈ d.properDivisors, x ≤ ∑ x ∈ N.properDivisors, x :=
  Finset.sum_le_sum_of_subset (prop_mono h hN)

private lemma sig_mul_pow {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (k : ℕ) :
    ∑ d ∈ (m * p ^ k).divisors, d = (∑ d ∈ m.divisors, d) * sigmaPE p k := by
  have hcop : Nat.Coprime m (p ^ k) :=
    Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd).symm
  rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp]

private lemma lift_core {u : ℕ} {A X : Finset ℕ} {p W : ℕ} (hp : 0 < p)
    (hdis : ∀ d ∈ A, ¬ p ∣ d)
    (hX : ∀ t, u ≤ t → t + u ≤ ∑ d ∈ X, d → ∃ T ⊆ X, ∑ d ∈ T, d = t)
    (hres : ∀ c, c < p → ∃ R ⊆ A, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, u ≤ t → t < u * p + W → ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ A, d + (2*u) * p ≤ p * ∑ d ∈ X, d) :
    ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d ∧
    ∀ t, u ≤ t → t + u ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
  have hinj : ∀ x ∈ X, ∀ y ∈ X, p * x = p * y → x = y := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_left hp h
  have himg : ∀ S ⊆ X, ∑ d ∈ S.image (p * ·), d = p * ∑ d ∈ S, d := by
    intro S hS
    rw [Finset.sum_image (fun x hx y hy h => hinj x (hS hx) y (hS hy) h), Finset.mul_sum]
  have hdisj : Disjoint A (X.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hdis _ hd (dvd_mul_right p y)
  have hsum : ∑ d ∈ A ∪ X.image (p * ·), d = ∑ d ∈ A, d + p * ∑ d ∈ X, d := by
    rw [Finset.sum_union hdisj, himg X (Finset.Subset.refl X)]
  refine ⟨hsum, ?_⟩
  have half : ∀ t, u ≤ t → 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d →
      ∃ T ⊆ A ∪ X.image (p * ·), ∑ d ∈ T, d = t := by
    intro t ht1 ht2
    by_cases hl : t < u * p + W
    · exact hlow t ht1 hl
    · obtain ⟨R, hR, hRW, hRc⟩ := hres (t % p) (Nat.mod_lt _ hp)
      have hrt : ∑ d ∈ R, d ≤ t := by omega
      have hdiv : p ∣ t - ∑ d ∈ R, d := (Nat.modEq_iff_dvd' hrt).mp hRc
      obtain ⟨x, hx⟩ := hdiv
      have hx1 : u ≤ x := by
        have h0 : p * u = u * p := Nat.mul_comm p u
        have : p * u ≤ p * x := by rw [← hx]; omega
        exact Nat.le_of_mul_le_mul_left this hp
      have hx2 : x + u ≤ ∑ d ∈ X, d := by
        have h1 : 2 * (p * x) ≤ 2 * t := by omega
        have h2 : p * (2 * x + (2*u)) ≤ p * (2 * ∑ d ∈ X, d) := by nlinarith
        have := Nat.le_of_mul_le_mul_left h2 hp
        omega
      obtain ⟨T2, hT2, hs2⟩ := hX x hx1 hx2
      have hsub : T2.image (p * ·) ⊆ X.image (p * ·) := Finset.image_subset_image hT2
      have hdj : Disjoint R (T2.image (p * ·)) := Disjoint.mono hR hsub hdisj
      refine ⟨R ∪ T2.image (p * ·), Finset.union_subset_union hR hsub, ?_⟩
      rw [Finset.sum_union hdj, himg T2 hT2, hs2]
      omega
  intro t ht1 ht2
  by_cases hh : 2 * t ≤ ∑ d ∈ A, d + p * ∑ d ∈ X, d
  · exact half t ht1 hh
  · obtain ⟨T, hT, hs⟩ := half (∑ d ∈ A, d + p * ∑ d ∈ X, d - t) (by omega) (by omega)
    refine ⟨(A ∪ X.image (p * ·)) \ T, Finset.sdiff_subset, ?_⟩
    have := Finset.sum_sdiff (f := fun d : ℕ => d) hT
    omega

private lemma prop_eq {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) :
    (m * p ^ (k + 1)).properDivisors = m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·) ∧
    ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
  have hp2 := hp.two_le
  have hpk : 0 < p ^ k := pow_pos hp.pos k
  have hN : 0 < m * p ^ (k + 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN' : 0 < m * p ^ k := Nat.mul_pos hm hpk
  have hpow : m * p ^ (k + 1) = p * (m * p ^ k) := by rw [pow_succ]; ring
  set Y := m.divisors ∪ ((m * p ^ k).properDivisors).image (p * ·)
  have hsub : Y ⊆ (m * p ^ (k + 1)).properDivisors := by
    intro d hd
    rcases Finset.mem_union.mp hd with h | h
    · rw [Nat.mem_divisors] at h
      rw [Nat.mem_properDivisors]
      refine ⟨h.1.trans ⟨p ^ (k + 1), rfl⟩, ?_⟩
      have := Nat.le_of_dvd hm h.1
      have : m < m * p ^ (k + 1) := by
        have h2 : 2 ≤ p ^ (k + 1) := le_trans hp2 (Nat.le_self_pow (by omega) p)
        nlinarith
      omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      rw [Nat.mem_properDivisors] at hy ⊢
      rw [hpow]
      exact ⟨Nat.mul_dvd_mul_left p hy.1, Nat.mul_lt_mul_of_pos_left hy.2 hp.pos⟩
  have hsig1 := sig_mul_pow hp hnd (k + 1)
  have hsig0 := sig_mul_pow hp hnd k
  have hps1 := propsum hN
  have hps0 := propsum hN'
  rw [sigmaPE_succ_eq] at hsig1
  have hdisj : Disjoint m.divisors (((m * p ^ k).properDivisors).image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd himg'
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg'
    exact hnd ((dvd_mul_right p y).trans (Nat.dvd_of_mem_divisors hd))
  have hYsum : ∑ d ∈ Y, d = ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    rw [Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
      Finset.mul_sum]
  have hPsum : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d =
      ∑ d ∈ m.divisors, d + p * ∑ d ∈ (m * p ^ k).properDivisors, d := by
    have e1 : ∑ d ∈ (m * p ^ (k + 1)).properDivisors, d + p * (m * p ^ k) =
        (∑ d ∈ m.divisors, d) + p * ((∑ d ∈ m.divisors, d) * sigmaPE p k) := by
      rw [← hpow, hps1, hsig1]; ring
    rw [← hsig0, ← hps0] at e1
    have e2 : p * (∑ d ∈ (m * p ^ k).properDivisors, d + m * p ^ k) =
        p * ∑ d ∈ (m * p ^ k).properDivisors, d + p * (m * p ^ k) := by ring
    omega
  refine ⟨?_, hPsum⟩
  apply Finset.Subset.antisymm _ hsub
  intro d hd
  by_contra hnot
  have hsd := Finset.sum_sdiff (f := fun d : ℕ => d) hsub
  have hpos : 0 < ∑ x ∈ (m * p ^ (k + 1)).properDivisors \ Y, x :=
    Finset.sum_pos' (fun x _ => Nat.zero_le x)
      ⟨d, Finset.mem_sdiff.mpr ⟨hd, hnot⟩, Nat.pos_of_mem_properDivisors hd⟩
  omega

private lemma cov_lift {u : ℕ} {m p k : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (hm : 0 < m) (W : ℕ)
    (hcov : Cov u (m * p ^ k))
    (hres : ∀ c, c < p → ∃ R ⊆ m.divisors, ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c)
    (hlow : ∀ t, u ≤ t → t < u * p + W →
      ∃ T ⊆ (m * p ^ (k + 1)).properDivisors, ∑ d ∈ T, d = t)
    (hcond : ∑ d ∈ m.divisors, d + (2*u) * p ≤ p * ∑ d ∈ (m * p ^ k).properDivisors, d) :
    Cov u (m * p ^ (k + 1)) := by
  obtain ⟨hY, hS⟩ := prop_eq (k := k) hp hnd hm
  have hdis : ∀ d ∈ m.divisors, ¬ p ∣ d := fun d hd h => hnd (h.trans (Nat.dvd_of_mem_divisors hd))
  rw [hY] at hlow
  have := (lift_core hp.pos hdis hcov hres hlow hcond).2
  intro t ht1 ht2
  rw [hS] at ht2
  rw [hY]
  exact this t ht1 ht2

private lemma three_le_prop {M : ℕ} (h3 : 3 ∣ M) (hM : 0 < M) : M ≤ 3 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨j, rfl⟩ := h3
  have hj : j ∈ (3 * j).properDivisors := by
    rw [Nat.mem_properDivisors]; exact ⟨⟨3, by ring⟩, by omega⟩
  have := Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hj
  omega

private lemma not_dvd_pow {q p e : ℕ} (hq : q.Prime) (hp : p.Prime) (hne : q ≠ p) : ¬ q ∣ p ^ e :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))

private lemma no_prod {p m n : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) (hn : ¬ p ∣ n) : ¬ p ∣ m * n :=
  fun h => (hp.dvd_mul.mp h).elim hm hn

private def rootChk (u m s : ℕ) (l : List ℕ) : Bool :=
  nodupBool l && l.all (fun d => Nat.beq (m % d) 0 && Nat.blt d m) &&
    (subsetSumIvs l).any (fun iv => Nat.ble iv.1 u && Nat.ble (s - m - u) iv.2)

private lemma root_ok {u m s : ℕ} (hm : 0 < m) (hs : ∑ d ∈ m.divisors, d = s)
    (l : List ℕ) (h : rootChk u m s l = true) : Cov u m := by
  simp only [rootChk, Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  have hv := validIvs_subsetSumIvs l (nodup_of_nodupBool h1)
  have hsub : l.toFinset ⊆ m.properDivisors := by
    intro d hd
    have h := List.all_eq_true.mp h2 d (List.mem_toFinset.mp hd)
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1,h.2⟩
  intro t ht hu
  have := propsum hm
  obtain ⟨iv,hiv,hc⟩ := List.any_eq_true.mp h3
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨T,hT,he⟩ := hv iv hiv t (by omega) (by omega)
  exact ⟨T, hT.trans hsub, he⟩


private lemma sigma315 : ∑ d ∈ (315 : ℕ).divisors, d = 624 := by
  rw [show 315 = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 by decide, sig_mul_pow (by decide) (by decide),
    sig_mul_pow (by decide) (by decide), sum_divisors_prime_pow_eq_sigmaPE (by decide)]
  rfl

private lemma large_prop {M : ℕ} (hd : 315 ∣ M) (hp : 0 < M) :
    103 * M ≤ 105 * ∑ d ∈ M.properDivisors, d := by
  obtain ⟨a,rfl⟩ := hd
  have ha : 0 < a := by omega
  have hsum := sigma315
  have h := propsum (by decide : 0 < 315)
  rw [hsum] at h
  have hs : ∑ d ∈ (315 : ℕ).properDivisors, d = 309 := Nat.add_right_cancel
    (show (∑ d ∈ (315 : ℕ).properDivisors, d) + 315 = 309 + 315 from h)
  have hsub : (315 : ℕ).properDivisors.image (· * a) ⊆ (315*a).properDivisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    have hh := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul hh.1 (dvd_refl a), Nat.mul_lt_mul_of_pos_right hh.2 ha⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
  rw [Finset.sum_image (fun d _ e _ h => Nat.eq_of_mul_eq_mul_right ha h), ← Finset.sum_mul, hs] at hle
  omega

private def Res (p n W : ℕ) : Prop := ∀ c, c < p → ∃ R : Finset ℕ,
    (∀ d ∈ R, d ∣ n) ∧ ∑ d ∈ R, d ≤ W ∧ (∑ d ∈ R, d) % p = c

private lemma repeat_prime {u m p n w W : ℕ} (hp : p.Prime) (hlo : 5 ≤ p)
    (hm : 0 < m) (hnd : ¬ p ∣ m) (hd : n ∣ m) (hres : Res p n W)
    (h3 : 3 ∣ m) (h6 : 315 ∣ m * p ^ w)
    (hl : u * p + W + 10*u ≤ 9 * (m * p ^ w) / 10) (hc : Cov u (m * p ^ w)) :
    ∀ k, w ≤ k → Cov u (m * p ^ k)
  | 0, hk => by have hw : w = 0 := by omega
                subst w
                exact hc
  | k + 1, hk => by
    by_cases he : k + 1 = w
    · rw [he]; exact hc
    have ih := repeat_prime hp hlo hm hnd hd hres h3 h6 hl hc k (by omega)
    have hM : 0 < m * p ^ k := Nat.mul_pos hm (pow_pos hp.pos _)
    have hprop := large_prop (h6.trans (Nat.mul_dvd_mul_left m (pow_dvd_pow p (by omega : w ≤ k)))) hM
    have hh := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp.pos (by omega : w ≤ k))
    refine cov_lift hp hnd hm W ih ?_ ?_ ?_
    · intro c hc
      obtain ⟨R,hR,hs⟩ := hres c hc
      exact ⟨R, fun d hd' => Nat.mem_divisors.mpr ⟨(hR d hd').trans hd,hm.ne'⟩,hs⟩
    · intro t ht hu
      obtain ⟨T,hT,hs⟩ := ih t ht (by omega)
      exact ⟨T, hT.trans (prop_mono ⟨p, by rw [pow_succ _ k, mul_assoc]⟩ (Nat.mul_pos hm (pow_pos hp.pos _)).ne'), hs⟩
    · have hm3 := three_le_prop h3 hm
      have hb := propsum_mono (dvd_mul_right m (p ^ k)) hM.ne'
      have := propsum hm
      have hm5 := Nat.mul_le_mul_right (∑ d ∈ (m*p^k).properDivisors, d) hlo
      have haux := Nat.mul_le_mul_left (p - 5) (show 2*u ≤ ∑ d ∈ (m*p^k).properDivisors, d by omega)
      rw [Nat.sub_mul, Nat.sub_mul] at haux
      rw [mul_comm (2*u) p]
      omega

private def baseL : List ℕ := [315,105,63,45,35,21,15,9,7,5,3,1]

private lemma pow_ge_self {q e : ℕ} (hq : 1 ≤ q) (he : 1 ≤ e) : q ≤ q ^ e := by
  calc q = q ^ 1 := (pow_one q).symm
    _ ≤ q ^ e := Nat.pow_le_pow_right hq he

private lemma not315 {p : ℕ} (hp : p.Prime) (hl : 7 < p) : ¬ p ∣ 315 := by
  rw [show 315 = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 by decide]
  exact no_prod hp (no_prod hp (not_dvd_pow hp (by decide) (by omega))
    (not_dvd_pow hp (by decide) (by omega))) (not_dvd_pow hp (by decide) (by omega))

private lemma prime_gap {p : ℕ} (hp : p.Prime) {a b : ℕ} (ha : a ≤ p)
    (h : ∀ n ∈ Finset.Ico a b, ¬ Nat.Prime n) : b ≤ p := by
  by_contra! hb
  exact h p (Finset.mem_Ico.mpr ⟨ha,hb⟩) hp

private lemma sig315p {p : ℕ} (hp : p.Prime) (hl : 7 < p) :
    ∑ d ∈ (315*p).divisors, d = 624 * (1+p) := by
  rw [show 315*p = 315*p^1 by ring, sig_mul_pow hp (not315 hp hl), sigma315,
    sigmaPE_succ_eq p 0]
  change 624 * (1 + p * 1) = _
  rw [mul_one]

private def Short (t : ℕ) : Prop := (3 ≤ t ∧ t ≤ 306) ∨ (318 ≤ t ∧ t ≤ 621)

private lemma short_sum {s : ℕ} (hs : Short s) :
    ∃ R ⊆ baseL.toFinset, ∑ d ∈ R, d = s := by
  have h : ∀ i : Fin 622, ((3 ≤ i.val ∧ i.val ≤ 306) ∨ (318 ≤ i.val ∧ i.val ≤ 621)) →
      (subsetSumIvs baseL).any (fun it => Nat.ble it.1 i.val && Nat.ble i.val it.2) = true := by
    decide +kernel
  unfold Short at hs
  obtain ⟨v,hv,hS⟩ := List.any_eq_true.mp (h ⟨s,by omega⟩ hs)
  change (Nat.ble v.1 s && Nat.ble s v.2) = true at hS
  simp only [Bool.and_eq_true,Nat.ble_eq] at hS
  exact validIvs_subsetSumIvs baseL (by decide) v hv s hS.1 hS.2

private lemma mem315 {d : ℕ} (hd : d ∈ baseL.toFinset) : d ∣ 315 ∧ (d ≤ 105 ∨ d = 315) :=
  (by decide : ∀ x ∈ baseL, x ∣ 315 ∧ (x ≤ 105 ∨ x = 315)) d (List.mem_toFinset.mp hd)

private lemma pair_res {a b : ℕ} (hb : b.Prime) (hl : 311 ≤ a) (hu : a ≤ 479) (hl' : 311 ≤ b)
    (hu' : b ≤ 479) (hd : a+2 ≤ b ∨ b+2 ≤ a)
    (hs : (a ≤ 317 ∨ 331 ≤ a) ∧ (b ≤ 317 ∨ 331 ≤ b)) : Res a (315*b) 13000 := by
  have h315 : b ≠ 315 := by intro h; subst b; exact (by decide +kernel : ¬ Nat.Prime 315) hb
  intro c hc
  have hplain (j : ℕ) (ht : Short (c+j*a)) :
      ∃ R : Finset ℕ, (∀ d ∈ R, d ∣ 315*b) ∧ ∑ d ∈ R, d ≤ 13000 ∧ (∑ d ∈ R, d) % a = c := by
    obtain ⟨R,hR,hS⟩ := short_sum ht
    unfold Short at ht
    exact ⟨R,fun _ h => dvd_mul_of_dvd_left (mem315 (hR h)).1 _,by omega,
      by rw [hS,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]⟩
  have solve (v j : ℕ) (hv : v ∣ 315) (hv0 : 1 ≤ v) (hv7 : v ≤ 7)
      (ht : Short (c+j*a-v*b)) :
      ∃ R : Finset ℕ, (∀ d ∈ R, d ∣ 315*b) ∧ ∑ d ∈ R, d ≤ 13000 ∧ (∑ d ∈ R, d) % a = c := by
    obtain ⟨R,hR,hS⟩ := short_sum ht
    unfold Short at ht
    have hlow := Nat.mul_le_mul hv0 hl'
    have hhigh := Nat.mul_le_mul hv7 hu'
    have hnot : v*b ∉ R := by
      intro hd'
      have he := (mem315 (hR hd')).2
      rcases eq_or_lt_of_le hv0 with h|h
      · subst v; rw [one_mul] at he; omega
      have := Nat.mul_le_mul (by omega : 2 ≤ v) hl'
      omega
    have hsum : ∑ d ∈ insert (v*b) R, d = c+j*a := by rw [Finset.sum_insert hnot,hS]; omega
    refine ⟨insert (v*b) R, ?_, by omega, ?_⟩
    · intro d hd'
      rcases Finset.mem_insert.mp hd' with rfl | hd'
      · exact Nat.mul_dvd_mul hv (dvd_refl b)
      exact dvd_mul_of_dvd_left (mem315 (hR hd')).1 _
    rw [hsum,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]
  by_cases h : Short c
  · exact hplain 0 (by simpa using h)
  by_cases h' : Short (c+a)
  · exact hplain 1 (by simpa using h')
  have hc' : (307 ≤ c ∧ c ≤ 317) ∨ (c ≤ 2 ∧ a ≤ 317) := by unfold Short at *; omega
  rcases hc' with h0|h0
  · by_cases hn : a+12 ≤ b ∨ b+12 ≤ a
    · exact solve 1 1 (by decide) (by decide) (by decide) (by unfold Short; omega)
    exact solve 7 7 (by decide) (by decide) (by decide) (by unfold Short; omega)
  by_cases hb : a+16 ≤ b
  · exact solve 1 2 (by decide) (by decide) (by decide) (by unfold Short; omega)
  exact solve 7 8 (by decide) (by decide) (by decide) (by unfold Short; omega)

private def Fits (a t : ℕ) := Short (t-a) ∨ t = a+309

private lemma two_shifts {a b t : ℕ} (hl : a+12 ≤ b) (hu : b ≤ a+303)
    (ht : a+3 ≤ t) (hs : t ≤ b+621) : Fits a t ∨ Fits b t := by
  unfold Fits Short
  omega

private lemma triples {p q y : ℕ} (hp : p.Prime) (hq : q.Prime) (hy : y.Prime)
    (hl : 331 ≤ p) (hu : p ≤ 418) (hpq : p+2 ≤ q) (hqy : q+2 ≤ y) (hn : y < p+12) :
    (p = 347 ∧ q = 349 ∧ y = 353) ∨ (p = 349 ∧ q = 353 ∧ y = 359) ∨
    (p = 373 ∧ q = 379 ∧ y = 383) ∨ (p = 379 ∧ q = 383 ∧ y = 389) := by
  have h : ∀ a ∈ Finset.Icc 331 418, Nat.Prime a →
      ∀ b ∈ Finset.Icc (a+2) (a+9), Nat.Prime b →
      ∀ c ∈ Finset.Icc (b+2) (a+11), Nat.Prime c →
      (a = 347 ∧ b = 349 ∧ c = 353) ∨ (a = 349 ∧ b = 353 ∧ c = 359) ∨
      (a = 373 ∧ b = 379 ∧ c = 383) ∨ (a = 379 ∧ b = 383 ∧ c = 389) := by decide +kernel
  exact h p (Finset.mem_Icc.mpr ⟨hl,hu⟩) hp q (Finset.mem_Icc.mpr ⟨hpq,by omega⟩) hq
    y (Finset.mem_Icc.mpr ⟨hqy,by omega⟩) hy

private lemma small_shifts {p q y z t : ℕ} (hp : p.Prime) (hq : q.Prime) (hy : y.Prime)
    (hlo : p = 311 ∨ 331 ≤ p) (hu : p ≤ 418) (hpq : p+2 ≤ q) (hqy : q+2 ≤ y) (hyz : y+2 ≤ z)
    (hy' : 331 ≤ p → y ≤ 560) (hz' : p = 373 → q = 379 → y = 383 → z < 615)
    (ht : 630 ≤ t) (ht' : t < 1360) (h6 : t % 12 = 6)
    (h666 : p = 349 → y = 359 → t ≠ 666) :
    Fits p t ∨ Fits y t ∨ Fits (p+q) t ∨ Fits (q+y) t ∨ Fits (3*p) t ∨ Fits (3*y) t ∨ Fits z t := by
  rcases hlo with he|hl
  · subst p
    have hd : Fits 311 t ∨ Fits (3*311) t := by unfold Fits Short; omega
    exact hd.imp_right fun hv => .inr (.inr (.inr (.inl hv)))
  have hy0 := hy' hl
  by_cases htight : y < p+12
  · rcases triples hp hq hy hl hu hpq hqy htight with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · unfold Fits Short; omega
    · have := h666 rfl rfl; unfold Fits Short; omega
    · have := hz' rfl rfl rfl; unfold Fits Short; omega
    · unfold Fits Short; omega
  by_cases h1 : t ≤ y+621
  · rcases two_shifts (by omega : p+12 ≤ y) (by omega) (by omega : p+3 ≤ t) h1 with h|h
    · exact .inl h
    · exact .inr (.inl h)
  by_cases h2 : t ≤ q+y+621
  · rcases two_shifts (by omega : (p+q)+12 ≤ q+y) (by omega) (by omega : (p+q)+3 ≤ t) h2 with h|h
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
  rcases two_shifts (by omega : 3*p+12 ≤ 3*y) (by omega) (by omega : 3*p+3 ≤ t) (by omega) with h|h
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))

private lemma fits_sum {a t m : ℕ} (h : Fits a t) (hbase : 315 ∣ m) (hm : 315 < m)
    {T : Finset ℕ} (ht : T ⊆ m.properDivisors) (hd : ∀ d ∈ T, 311 ≤ d ∧ d ≠ 315)
    (hs : ∑ d ∈ T, d = a) : ∃ S ⊆ m.properDivisors, ∑ d ∈ S, d = t := by
  have hsol : ∃ R ⊆ baseL.toFinset, ∑ d ∈ R, d + a = t := by
    rcases h with h|h
    · obtain ⟨R,hR,hS⟩ := short_sum h
      unfold Short at h
      exact ⟨R,hR,by omega⟩
    · exact ⟨baseL.tail.toFinset,by decide,by rw [show ∑ d ∈ baseL.tail.toFinset, d = 309 by decide +kernel,h,add_comm]⟩
  obtain ⟨R,hR,hS⟩ := hsol
  have hdis : Disjoint R T := by
    refine Finset.disjoint_left.mpr ?_
    intro d h1 h2
    have := (mem315 (hR h1)).2
    have := hd d h2
    omega
  refine ⟨R ∪ T, Finset.union_subset ?_ ht, by rw [Finset.sum_union hdis,hs,hS]⟩
  intro d hd'
  obtain ⟨hd1,hd2⟩ := mem315 (hR hd')
  exact Nat.mem_properDivisors.mpr ⟨hd1.trans hbase,by omega⟩

private lemma translated {m p q y z t : ℕ} (hd : 315 ∣ m) (hm : 3*z < m)
    (hl : p = 311 ∨ 331 ≤ p) (hpq : p+2 ≤ q) (hqy : q+2 ≤ y) (hyz : y+2 ≤ z)
    (hp : p.Prime) (hq : q.Prime) (hy : y.Prime) (hz : z.Prime)
    (dp : 315*p ∣ m) (dq : q ∣ m) (dy : 315*y ∣ m) (dz : z ∣ m)
    (h : Fits p t ∨ Fits y t ∨ Fits (p+q) t ∨ Fits (q+y) t ∨ Fits (3*p) t ∨ Fits (3*y) t ∨ Fits z t) :
    ∃ S ⊆ m.properDivisors, ∑ d ∈ S, d = t := by
  have h315 : ∀ a : ℕ, a.Prime → a ≠ 315 := by
    intro a ha he; subst a; exact (by decide +kernel : ¬ Nat.Prime 315) ha
  have h1 (x : ℕ) (hx : x ∣ m) (hx' : 311 ≤ x) (hx'' : x ≠ 315) (hx3 : x < m)
      (hf : Fits x t) : ∃ S ⊆ m.properDivisors, ∑ d ∈ S, d = t := by
    refine fits_sum hf hd (by omega) (T := {x}) ?_ ?_ (by simp)
    · exact Finset.singleton_subset_iff.mpr (Nat.mem_properDivisors.mpr ⟨hx,hx3⟩)
    · simpa using And.intro hx' hx''
  have h2 (x w : ℕ) (hx : x ∣ m) (hw : w ∣ m) (hxl : 311 ≤ x) (hxw : x < w)
      (hw' : w < m) (hx315 : x ≠ 315) (hw315 : w ≠ 315) (hf : Fits (x+w) t) :
      ∃ S ⊆ m.properDivisors, ∑ d ∈ S, d = t := by
    refine fits_sum hf hd (by omega) (T := {x,w}) ?_ ?_ (by simp [hxw.ne])
    · intro d h'
      simp only [Finset.mem_insert,Finset.mem_singleton] at h'
      rcases h' with rfl|rfl
      · exact Nat.mem_properDivisors.mpr ⟨hx,by omega⟩
      exact Nat.mem_properDivisors.mpr ⟨hw,hw'⟩
    · simp only [Finset.mem_insert,Finset.mem_singleton]; intros; omega
  have dp' := (dvd_mul_left p 315).trans dp
  have dy' := (dvd_mul_left y 315).trans dy
  have d3 : 3 ∣ 315 := by decide
  rcases h with h|h|h|h|h|h|h
  · exact h1 _ dp' (by omega) (h315 _ hp) (by omega) h
  · exact h1 _ dy' (by omega) (h315 _ hy) (by omega) h
  · exact h2 _ _ dp' dq (by omega) (by omega) (by omega) (h315 _ hp) (h315 _ hq) h
  · exact h2 _ _ dq dy' (by omega) (by omega) (by omega) (h315 _ hq) (h315 _ hy) h
  · exact h1 _ ((Nat.mul_dvd_mul d3 (dvd_refl p)).trans dp) (by omega) (by omega) (by omega) h
  · exact h1 _ ((Nat.mul_dvd_mul d3 (dvd_refl y)).trans dy) (by omega) (by omega) (by omega) h
  · exact h1 _ dz (by omega) (h315 _ hz) (by omega) h

private lemma no666 {q z a b c d : ℕ} (h1 : 350 ≤ q) (h2 : 360 ≤ z)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hm : 315 * 349^a * q^b * 359^c * z^d < 10^21)
    (he : 624 * sigmaPE 349 a * sigmaPE q b * sigmaPE 359 c * sigmaPE z d =
      2 * (315 * 349^a * q^b * 359^c * z^d) + 666) : False := by
  let n := 315 * 349^a * q^b * 359^c * z^d
  have hn : 315 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_right 315 _) _) _) _
  have h5n : 5 ∣ n := (by decide : 5 ∣ 315).trans hn
  have h7n : 7 ∣ n := (by decide : 7 ∣ 315).trans hn
  change _ = 2*n + 666 at he
  have ha' : 2 ≤ a := by
    by_contra! h
    have h5 : 5 ∣ sigmaPE 349 a := by rw [show a = 1 by omega]; decide
    have hh : 5 ∣ 2*n + 666 := by
      rw [← he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right h5 _) _) _) _
    omega
  have hc' : 4 ≤ c := by
    by_contra! h
    have h57 : 5 ∣ sigmaPE 359 c ∨ 7 ∣ sigmaPE 359 c := by interval_cases c <;> decide
    have hh : 5 ∣ 2*n + 666 ∨ 7 ∣ 2*n + 666 := by
      rw [← he]
      exact h57.imp (fun h => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
        (fun h => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
    omega
  have hlow : 315*349^2*350*359^4*360 ≤ 315*349^a*q^b*359^c*z^d :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul_left 315 (Nat.pow_le_pow_right (by decide : 0 < 349) ha'))
      (h1.trans (pow_ge_self (by omega) hb))) (Nat.pow_le_pow_right (by decide : 0 < 359) hc'))
      (h2.trans (pow_ge_self (by omega) hd))
  exact (not_lt_of_ge (le_trans (by decide : 10^21 ≤ 315*349^2*350*359^4*360) hlow)) hm

private lemma high_lift {m q a : ℕ} (hq : q.Prime) (hl : 300 ≤ q)
    (hn : ¬ q ∣ m) (hd : 315 ∣ m) (hm : 2000*q+100000 ≤ m) (hc : Cov 1360 m) :
    Cov 1360 (m*q^a) := by
  have hs : 0 < m := by omega
  have hsum := large_prop hd hs
  have hres : Res q m (6*q) := by
    intro c h
    obtain ⟨R,hR,he⟩ := hc (c+5*q) (by omega) (by omega)
    exact ⟨R,fun d hd => (Nat.mem_properDivisors.mp (hR hd)).1,by omega,
      by rw [he,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]⟩
  exact repeat_prime (u := 1360) (w := 0) hq (by omega) hs hn (dvd_refl _) hres
    ((by decide : 3 ∣ 315).trans hd) (dvd_mul_of_dvd_left hd _)
    (by rw [pow_zero,mul_one]; omega) (by rw [pow_zero,mul_one]; exact hc) a (Nat.zero_le _)

private lemma upper_ratio {r x y z c i j k a b f g : ℕ}
    (hr : r.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (hl : 7 < r) (hrx : r < x) (hxy : x < y) (hyz : y < z)
    (hw : (315 * r^c * x^i * y^j * z^k).Weird)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hf : 2 ≤ f) (hg : 2 ≤ g)
    (har : a ≤ r) (hbx : b ≤ x) (hfy : f ≤ y) (hgz : g ≤ z)
    (hbound : 624*a*b*f*g ≤ 630*((a-1)*(b-1)*(f-1)*(g-1))) : False := by
  let N := 315 * r^c * x^i * y^j * z^k
  change N.Weird at hw
  have nr := not315 hr hl
  have nx : ¬ x ∣ 315 * r^c := no_prod hx (not315 hx (by omega)) (not_dvd_pow hx hr (by omega))
  have ny : ¬ y ∣ 315 * r^c * x^i := no_prod hy (no_prod hy (not315 hy (by omega)) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega))
  have nz : ¬ z ∣ 315 * r^c * x^i * y^j := no_prod hz (no_prod hz (no_prod hz (not315 hz (by omega)) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega))
  have hsig : (∑ d ∈ N.divisors, d) = 624 * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k := by
    change (∑ d ∈ (315 * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d) = _
    rw [sig_mul_pow hz nz, sig_mul_pow hy ny, sig_mul_pow hx nx, sig_mul_pow hr nr, sigma315]
  have h1 := (sigmaPE_mul_sub_lt_of_le ha har c).le
  have h2 := (sigmaPE_mul_sub_lt_of_le hb hbx i).le
  have h3 := (sigmaPE_mul_sub_lt_of_le hf hfy j).le
  have h4 := (sigmaPE_mul_sub_lt_of_le hg hgz k).le
  have hall := Nat.mul_le_mul_left 624 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
  let d := (a-1)*(b-1)*(f-1)*(g-1)
  have hd : 0 < d := by unfold d; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have he : (∑ d ∈ N.divisors, d)*d ≤ 2*N*d := by
    rw [hsig]
    calc
      _ = 624 * (sigmaPE r c * (a-1) * (sigmaPE x i * (b-1)) * (sigmaPE y j * (f-1)) * (sigmaPE z k * (g-1))) := by unfold d; ring
      _ ≤ 624 * (r^c * a * (x^i * b) * (y^j * f) * (z^k * g)) := hall
      _ = (624*a*b*f*g) * (r^c * x^i * y^j * z^k) := by ring
      _ ≤ (630*d) * (r^c * x^i * y^j * z^k) := Nat.mul_le_mul_right _ hbound
      _ = _ := by unfold N; ring
  have hle := Nat.le_of_mul_le_mul_right he hd
  have hs := propsum (by unfold N; have := hr.pos; have := hx.pos; have := hy.pos; have := hz.pos; positivity : 0 < N)
  have ha' := hw.1
  unfold Nat.Abundant at ha'
  omega

private lemma last_bound {r x y z c i j k : ℕ} (hr : r.Prime) (hx : x.Prime) (hy : y.Prime)
    (hz : z.Prime) (hl : 311 ≤ r) (hrx : r+2 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z)
    (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hw : (315*r^c*x^i*y^j*z^k).Weird) (hm : 315*r^c*x^i*y^j*z^k < 10^21)
    (hsig : (∑ d ∈ (315*r^c*x^i*y^j*z^k).divisors, d) =
      624 * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k) :
    2000*z+100000 ≤ 315*r^c*x^i*y^j := by
  have hr' := hl.trans (pow_ge_self hr.pos hc)
  have hx' := (show 311 ≤ x by omega).trans (pow_ge_self hx.pos hi)
  have hy' := (show 311 ≤ y by omega).trans (pow_ge_self hy.pos hj)
  have hlow : 315*311*311*311 ≤ 315*r^c*x^i*y^j :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr') hx') hy'
  by_cases hz' : z < 1000000
  · omega
  have hy0 : y < 331 := by
    by_contra! h
    exact upper_ratio hr hx hy hz (by omega) (by omega) (by omega) (by omega) hw
      (by decide : 2 ≤ 311) (by decide : 2 ≤ 313) (by decide : 2 ≤ 331) (by decide : 2 ≤ 1000000)
      hl (by omega) h (by omega) (by decide)
  have high (h : 315*311^4 ≤ 315*r^c*x^i*y^j) : 2000*z+100000 ≤ 315*r^c*x^i*y^j := by
    have := lt_of_le_of_lt (Nat.mul_le_mul h (pow_ge_self hz.pos hk)) hm
    omega
  by_cases hc' : 2 ≤ c
  · exact high ((by decide : 315*311^4 ≤ 315*311^2*311*311).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left hl 2).trans (Nat.pow_le_pow_right hr.pos hc'))) hx') hy'))
  by_cases hi' : 2 ≤ i
  · exact high ((by decide : 315*311^4 ≤ 315*311*311^2*311).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr')
        ((Nat.pow_le_pow_left (by omega : 311 ≤ x) 2).trans (Nat.pow_le_pow_right hx.pos hi'))) hy'))
  by_cases hj' : 2 ≤ j
  · exact high ((by decide : 315*311^4 ≤ 315*311*311*311^2).trans
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr') hx')
        ((Nat.pow_le_pow_left (by omega : 311 ≤ y) 2).trans (Nat.pow_le_pow_right hy.pos hj'))))
  have hlist : ∀ n ∈ Finset.Icc 311 330, Nat.Prime n → n = 311 ∨ n = 313 ∨ n = 317 := by decide +kernel
  have hr0 := hlist r (Finset.mem_Icc.mpr ⟨hl,by omega⟩) hr
  have hx0 := hlist x (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hx
  have hy1 := hlist y (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hy
  have he : r = 311 ∧ x = 313 ∧ y = 317 ∧ c = 1 ∧ i = 1 ∧ j = 1 := by omega
  rcases he with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have hab := hw.1
  unfold Nat.Abundant at hab
  have hp := propsum (Nat.mul_pos (by decide : 0 < 315*311^1*313^1*317^1) (pow_pos hz.pos k))
  rw [hsig] at hp
  rw [show 624 * sigmaPE 311 1 * sigmaPE 313 1 * sigmaPE 317 1 = 19439986176 by decide +kernel] at hp
  have hf := sigmaPE_mul_sub_lt_of_le (by decide : 2 ≤ 1000000) (by omega : 1000000 ≤ z) k
  omega

private lemma gap315 {m : ℕ} (hd : 315 ∣ m) (hm : 1360 < m) (ht : 624 ∣ ∑ d ∈ m.divisors, d) (h13 : ¬ 13 ∣ m)
    (hodd : Odd m) (hs : m.Abundant) (hc : Cov 1360 m)
    (hmid : ∀ t, t = (∑ d ∈ m.divisors, d) - 2*m → 630 ≤ t → t < 1360 → t % 12 = 6 →
      ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t) : m.Pseudoperfect := by
  have h6n : 6 ∣ 2*m := Nat.mul_dvd_mul_left 2 ((by decide : 3 ∣ 315).trans hd)
  have hp := propsum (by omega : 0 < m)
  unfold Nat.Abundant at hs
  have hab : 2*m < ∑ d ∈ m.divisors, d := by omega
  let t := (∑ d ∈ m.divisors, d) - 2*m
  have ht' : 6 ∣ t := Nat.dvd_sub ((by decide : 6 ∣ 624).trans ht) h6n
  have hsol : ∃ T ⊆ m.properDivisors, ∑ d ∈ T, d = t := by
    by_cases hhi : 1360 ≤ t
    · exact hc t hhi (by unfold t; omega)
    by_cases hh : 630 ≤ t
    · apply hmid t rfl hh (by omega)
      obtain ⟨k,hk⟩ := hodd
      unfold t at *
      omega
    have hl : t ≠ 312 := by
      have hsig : 13 ∣ ∑ d ∈ m.divisors, d := (by decide : 13 ∣ 624).trans ht
      intro h312
      unfold t at h312
      have h2m : 13 ∣ 2*m := by omega
      exact h13 (((by decide : Nat.Prime 13).dvd_mul.mp h2m).resolve_left (by decide))
    have hcheck : ∀ i : Fin 105, i.val ≠ 52 → (subsetSumIvs baseL).any
        (fun iv => Nat.ble iv.1 (6*i.val) && Nat.ble (6*i.val) iv.2) = true := by decide +kernel
    obtain ⟨i,hi⟩ := ht'
    obtain ⟨iv,hiv,hc'⟩ := List.any_eq_true.mp (hcheck ⟨i,by omega⟩ (by change i ≠ 52; omega))
    change (Nat.ble iv.1 (6*i) && Nat.ble (6*i) iv.2) = true at hc'
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc'
    have hv := validIvs_subsetSumIvs baseL (by decide) iv hiv
    obtain ⟨T,hT,hE⟩ := hv t (by omega) (by omega)
    refine ⟨T, ?_, hE⟩
    have hlo : ∀ d ∈ baseL, d ∣ 315 ∧ d ≤ 315 := by decide
    intro d h
    have hd' := hlo d (List.mem_toFinset.mp (hT h))
    exact Nat.mem_properDivisors.mpr ⟨hd'.1.trans hd,by omega⟩
  obtain ⟨T,hT,heq⟩ := hsol
  exact pseudoperfect_of_complement (by omega) hab hT heq

private def Pair (p q : ℕ) := 311 ≤ p ∧ (p = 311 ∨ 331 ≤ p) ∧ p ≤ 418 ∧
    p+2 ≤ q ∧ q ≤ 473 ∧ 630*(p-1)*(q-1)^3 < 624*p*q^3

private lemma root_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : Pair p q)
    (l : List ℕ) (ht : rootChk 1360 (315*p*q) (624*(1+p)*(1+q)) l = true) :
    Cov 1360 (315*p*q) := by
  unfold Pair at h
  have hlo : 7 < p := by omega
  have hhi : p < q := by omega
  have hp0 := hp.pos
  have hq0 := hq.pos
  refine root_ok (by positivity) ?_ l ht
  have hn : ¬ q ∣ 315 * p := no_prod hq (not315 hq (by omega)) (by
    intro hd; have := (Nat.dvd_prime hp).mp hd; have := hq.two_le; omega)
  rw [show 315*p*q = 315*p*q^1 by ring, sig_mul_pow hq hn, sig315p hp hlo,
    sigmaPE_succ_eq q 0]
  simp only [sigmaPE, mul_one]

set_option maxHeartbeats 4000000 in
private lemma root311 {q : ℕ} (hp : Nat.Prime 311) (hq : q.Prime) (h : Pair 311 q) :
    Cov 1360 (315*311*q) := by
  have hlist : ∀ x ∈ Finset.Icc 313 473, Nat.Prime x →
      630*(311-1)*(x-1)^3 < 624*311*x^3 → x ∈ ([313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [10221015, 6132609, 4380435, 3407005, 2044203, 1460145, 876087, 681401, 486715, 292029, 98595, 97965, 97343, 32865, 32655, 19719, 19593, 14085, 13995, 10955, 10885, 6573, 6531, 4695, 4665, 2817, 2799, 2191, 2177, 1565, 1555, 939, 933, 315, 313, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [10351635, 6210981, 4436415, 3450545, 2070327, 1478805, 887283, 690109, 492935, 295761, 99855, 98587, 97965, 33285, 32655, 19971, 19593, 14265, 13995, 11095, 10885, 6657, 6531, 4755, 4665, 2853, 2799, 2219, 2177, 1585, 1555, 951, 933, 317, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [10808805, 6485283, 4632345, 3602935, 2161761, 1544115, 926469, 720587, 514705, 308823, 104265, 102941, 97965, 34755, 32655, 20853, 19593, 14895, 13995, 11585, 10885, 6951, 6531, 4965, 4665, 2979, 2799, 2317, 2177, 1655, 1555, 993, 933, 331, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [11004735, 6602841, 4716315, 3668245, 2200947, 1572105, 943263, 733649, 524035, 314421, 106155, 104807, 97965, 35385, 32655, 21231, 19593, 15165, 13995, 11795, 10885, 7077, 6531, 5055, 4665, 3033, 2799, 2359, 2177, 1685, 1555, 1011, 933, 337, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [11331285, 6798771, 4856265, 3777095, 2266257, 1618755, 971253, 755419, 539585, 323751, 109305, 107917, 97965, 36435, 32655, 21861, 19593, 15615, 13995, 12145, 10885, 7287, 6531, 5205, 4665, 3123, 2799, 2429, 2177, 1735, 1555, 1041, 933, 347, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [11396595, 6837957, 4884255, 3798865, 2279319, 1628085, 976851, 759773, 542695, 325617, 109935, 108539, 97965, 36645, 32655, 21987, 19593, 15705, 13995, 12215, 10885, 7329, 6531, 5235, 4665, 3141, 2799, 2443, 2177, 1745, 1555, 1047, 933, 349, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [11527215, 6916329, 4940235, 3842405, 2305443, 1646745, 988047, 768481, 548915, 329349, 111195, 109783, 97965, 37065, 32655, 22239, 19593, 15885, 13995, 12355, 10885, 7413, 6531, 5295, 4665, 3177, 2799, 2471, 2177, 1765, 1555, 1059, 933, 353, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [11723145, 7033887, 5024205, 3907715, 2344629, 1674735, 1004841, 781543, 558245, 334947, 113085, 111649, 97965, 37695, 32655, 22617, 19593, 16155, 13995, 12565, 10885, 7539, 6531, 5385, 4665, 3231, 2799, 2513, 2177, 1795, 1555, 1077, 933, 359, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [11984385, 7190631, 5136165, 3994795, 2396877, 1712055, 1027233, 798959, 570685, 342411, 115605, 114137, 97965, 38535, 32655, 23121, 19593, 16515, 13995, 12845, 10885, 7707, 6531, 5505, 4665, 3303, 2799, 2569, 2177, 1835, 1555, 1101, 933, 367, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12180315, 7308189, 5220135, 4060105, 2436063, 1740045, 1044027, 812021, 580015, 348009, 117495, 116003, 97965, 39165, 32655, 23499, 19593, 16785, 13995, 13055, 10885, 7833, 6531, 5595, 4665, 3357, 2799, 2611, 2177, 1865, 1555, 1119, 933, 373, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12376245, 7425747, 5304105, 4125415, 2475249, 1768035, 1060821, 825083, 589345, 353607, 119385, 117869, 97965, 39795, 32655, 23877, 19593, 17055, 13995, 13265, 10885, 7959, 6531, 5685, 4665, 3411, 2799, 2653, 2177, 1895, 1555, 1137, 933, 379, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12506865, 7504119, 5360085, 4168955, 2501373, 1786695, 1072017, 833791, 595565, 357339, 120645, 119113, 97965, 40215, 32655, 24129, 19593, 17235, 13995, 13405, 10885, 8043, 6531, 5745, 4665, 3447, 2799, 2681, 2177, 1915, 1555, 1149, 933, 383, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12702795, 7621677, 5444055, 4234265, 2540559, 1814685, 1088811, 846853, 604895, 362937, 122535, 120979, 97965, 40845, 32655, 24507, 19593, 17505, 13995, 13615, 10885, 8169, 6531, 5835, 4665, 3501, 2799, 2723, 2177, 1945, 1555, 1167, 933, 389, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12964035, 7778421, 5556015, 4321345, 2592807, 1852005, 1111203, 864269, 617335, 370401, 125055, 123467, 97965, 41685, 32655, 25011, 19593, 17865, 13995, 13895, 10885, 8337, 6531, 5955, 4665, 3573, 2799, 2779, 2177, 1985, 1555, 1191, 933, 397, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13094655, 7856793, 5611995, 4364885, 2618931, 1870665, 1122399, 872977, 623555, 374133, 126315, 124711, 97965, 42105, 32655, 25263, 19593, 18045, 14035, 13995, 10885, 8421, 6531, 6015, 4665, 3609, 2807, 2799, 2177, 2005, 1555, 1203, 933, 401, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13355895, 8013537, 5723955, 4451965, 2671179, 1907985, 1144791, 890393, 635995, 381597, 128835, 127199, 97965, 42945, 32655, 25767, 19593, 18405, 14315, 13995, 10885, 8589, 6531, 6135, 4665, 3681, 2863, 2799, 2177, 2045, 1555, 1227, 933, 409, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13682445, 8209467, 5863905, 4560815, 2736489, 1954635, 1172781, 912163, 651545, 390927, 131985, 130309, 97965, 43995, 32655, 26397, 19593, 18855, 14665, 13995, 10885, 8799, 6531, 6285, 4665, 3771, 2933, 2799, 2177, 2095, 1555, 1257, 933, 419, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13747755, 8248653, 5891895, 4582585, 2749551, 1963965, 1178379, 916517, 654655, 392793, 132615, 130931, 97965, 44205, 32655, 26523, 19593, 18945, 14735, 13995, 10885, 8841, 6531, 6315, 4665, 3789, 2947, 2799, 2177, 2105, 1555, 1263, 933, 421, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14074305, 8444583, 6031845, 4691435, 2814861, 2010615, 1206369, 938287, 670205, 402123, 135765, 134041, 97965, 45255, 32655, 27153, 19593, 19395, 15085, 13995, 10885, 9051, 6531, 6465, 4665, 3879, 3017, 2799, 2177, 2155, 1555, 1293, 933, 431, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14139615, 8483769, 6059835, 4713205, 2827923, 2019945, 1211967, 942641, 673315, 403989, 136395, 134663, 97965, 45465, 32655, 27279, 19593, 19485, 15155, 13995, 10885, 9093, 6531, 6495, 4665, 3897, 3031, 2799, 2177, 2165, 1555, 1299, 933, 433, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14335545, 8601327, 6143805, 4778515, 2867109, 2047935, 1228761, 955703, 682645, 409587, 138285, 136529, 97965, 46095, 32655, 27657, 19755, 19593, 15365, 13995, 10885, 9219, 6585, 6531, 4665, 3951, 3073, 2799, 2195, 2177, 1555, 1317, 933, 439, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14466165, 8679699, 6199785, 4822055, 2893233, 2066595, 1239957, 964411, 688865, 413319, 139545, 137773, 97965, 46515, 32655, 27909, 19935, 19593, 15505, 13995, 10885, 9303, 6645, 6531, 4665, 3987, 3101, 2799, 2215, 2177, 1555, 1329, 933, 443, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14662095, 8797257, 6283755, 4887365, 2932419, 2094585, 1256751, 977473, 698195, 418917, 141435, 139639, 97965, 47145, 32655, 28287, 20205, 19593, 15715, 13995, 10885, 9429, 6735, 6531, 4665, 4041, 3143, 2799, 2245, 2177, 1555, 1347, 933, 449, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14923335, 8954001, 6395715, 4974445, 2984667, 2131905, 1279143, 994889, 710635, 426381, 143955, 142127, 97965, 47985, 32655, 28791, 20565, 19593, 15995, 13995, 10885, 9597, 6855, 6531, 4665, 4113, 3199, 2799, 2285, 2177, 1555, 1371, 933, 457, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15053955, 9032373, 6451695, 5017985, 3010791, 2150565, 1290339, 1003597, 716855, 430113, 145215, 143371, 97965, 48405, 32655, 29043, 20745, 19593, 16135, 13995, 10885, 9681, 6915, 6531, 4665, 4149, 3227, 2799, 2305, 2177, 1555, 1383, 933, 461, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15119265, 9071559, 6479685, 5039755, 3023853, 2159895, 1295937, 1007951, 719965, 431979, 145845, 143993, 97965, 48615, 32655, 29169, 20835, 19593, 16205, 13995, 10885, 9723, 6945, 6531, 4665, 4167, 3241, 2799, 2315, 2177, 1555, 1389, 933, 463, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15249885, 9149931, 6535665, 5083295, 3049977, 2178555, 1307133, 1016659, 726185, 435711, 147105, 145237, 97965, 49035, 32655, 29421, 21015, 19593, 16345, 13995, 10885, 9807, 7005, 6531, 4665, 4203, 3269, 2799, 2335, 2177, 1555, 1401, 933, 467, 315, 311, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root331 {q : ℕ} (hp : Nat.Prime 331) (hq : q.Prime) (h : Pair 331 q) :
    Cov 1360 (315*331*q) := by
  have hlist : ∀ x ∈ Finset.Icc 333 473, Nat.Prime x →
      630*(331-1)*(x-1)^3 < 624*331*x^3 → x ∈ ([337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [11712435, 7027461, 5019615, 3904145, 2342487, 1673205, 1003923, 780829, 557735, 334641, 111547, 106155, 104265, 35385, 34755, 21231, 20853, 15165, 14895, 11795, 11585, 7077, 6951, 5055, 4965, 3033, 2979, 2359, 2317, 1685, 1655, 1011, 993, 337, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12059985, 7235991, 5168565, 4019995, 2411997, 1722855, 1033713, 803999, 574285, 344571, 114857, 109305, 104265, 36435, 34755, 21861, 20853, 15615, 14895, 12145, 11585, 7287, 6951, 5205, 4965, 3123, 2979, 2429, 2317, 1735, 1655, 1041, 993, 347, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12129495, 7277697, 5198355, 4043165, 2425899, 1732785, 1039671, 808633, 577595, 346557, 115519, 109935, 104265, 36645, 34755, 21987, 20853, 15705, 14895, 12215, 11585, 7329, 6951, 5235, 4965, 3141, 2979, 2443, 2317, 1745, 1655, 1047, 993, 349, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12268515, 7361109, 5257935, 4089505, 2453703, 1752645, 1051587, 817901, 584215, 350529, 116843, 111195, 104265, 37065, 34755, 22239, 20853, 15885, 14895, 12355, 11585, 7413, 6951, 5295, 4965, 3177, 2979, 2471, 2317, 1765, 1655, 1059, 993, 353, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12477045, 7486227, 5347305, 4159015, 2495409, 1782435, 1069461, 831803, 594145, 356487, 118829, 113085, 104265, 37695, 34755, 22617, 20853, 16155, 14895, 12565, 11585, 7539, 6951, 5385, 4965, 3231, 2979, 2513, 2317, 1795, 1655, 1077, 993, 359, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12755085, 7653051, 5466465, 4251695, 2551017, 1822155, 1093293, 850339, 607385, 364431, 121477, 115605, 104265, 38535, 34755, 23121, 20853, 16515, 14895, 12845, 11585, 7707, 6951, 5505, 4965, 3303, 2979, 2569, 2317, 1835, 1655, 1101, 993, 367, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12963615, 7778169, 5555835, 4321205, 2592723, 1851945, 1111167, 864241, 617315, 370389, 123463, 117495, 104265, 39165, 34755, 23499, 20853, 16785, 14895, 13055, 11585, 7833, 6951, 5595, 4965, 3357, 2979, 2611, 2317, 1865, 1655, 1119, 993, 373, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13172145, 7903287, 5645205, 4390715, 2634429, 1881735, 1129041, 878143, 627245, 376347, 125449, 119385, 104265, 39795, 34755, 23877, 20853, 17055, 14895, 13265, 11585, 7959, 6951, 5685, 4965, 3411, 2979, 2653, 2317, 1895, 1655, 1137, 993, 379, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13311165, 7986699, 5704785, 4437055, 2662233, 1901595, 1140957, 887411, 633865, 380319, 126773, 120645, 104265, 40215, 34755, 24129, 20853, 17235, 14895, 13405, 11585, 8043, 6951, 5745, 4965, 3447, 2979, 2681, 2317, 1915, 1655, 1149, 993, 383, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13519695, 8111817, 5794155, 4506565, 2703939, 1931385, 1158831, 901313, 643795, 386277, 128759, 122535, 104265, 40845, 34755, 24507, 20853, 17505, 14895, 13615, 11585, 8169, 6951, 5835, 4965, 3501, 2979, 2723, 2317, 1945, 1655, 1167, 993, 389, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13797735, 8278641, 5913315, 4599245, 2759547, 1971105, 1182663, 919849, 657035, 394221, 131407, 125055, 104265, 41685, 34755, 25011, 20853, 17865, 14895, 13895, 11585, 8337, 6951, 5955, 4965, 3573, 2979, 2779, 2317, 1985, 1655, 1191, 993, 397, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13936755, 8362053, 5972895, 4645585, 2787351, 1990965, 1194579, 929117, 663655, 398193, 132731, 126315, 104265, 42105, 34755, 25263, 20853, 18045, 14895, 14035, 11585, 8421, 6951, 6015, 4965, 3609, 2979, 2807, 2317, 2005, 1655, 1203, 993, 401, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14214795, 8528877, 6092055, 4738265, 2842959, 2030685, 1218411, 947653, 676895, 406137, 135379, 128835, 104265, 42945, 34755, 25767, 20853, 18405, 14895, 14315, 11585, 8589, 6951, 6135, 4965, 3681, 2979, 2863, 2317, 2045, 1655, 1227, 993, 409, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14562345, 8737407, 6241005, 4854115, 2912469, 2080335, 1248201, 970823, 693445, 416067, 138689, 131985, 104265, 43995, 34755, 26397, 20853, 18855, 14895, 14665, 11585, 8799, 6951, 6285, 4965, 3771, 2979, 2933, 2317, 2095, 1655, 1257, 993, 419, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14631855, 8779113, 6270795, 4877285, 2926371, 2090265, 1254159, 975457, 696755, 418053, 139351, 132615, 104265, 44205, 34755, 26523, 20853, 18945, 14895, 14735, 11585, 8841, 6951, 6315, 4965, 3789, 2979, 2947, 2317, 2105, 1655, 1263, 993, 421, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14979405, 8987643, 6419745, 4993135, 2995881, 2139915, 1283949, 998627, 713305, 427983, 142661, 135765, 104265, 45255, 34755, 27153, 20853, 19395, 15085, 14895, 11585, 9051, 6951, 6465, 4965, 3879, 3017, 2979, 2317, 2155, 1655, 1293, 993, 431, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15048915, 9029349, 6449535, 5016305, 3009783, 2149845, 1289907, 1003261, 716615, 429969, 143323, 136395, 104265, 45465, 34755, 27279, 20853, 19485, 15155, 14895, 11585, 9093, 6951, 6495, 4965, 3897, 3031, 2979, 2317, 2165, 1655, 1299, 993, 433, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15257445, 9154467, 6538905, 5085815, 3051489, 2179635, 1307781, 1017163, 726545, 435927, 145309, 138285, 104265, 46095, 34755, 27657, 20853, 19755, 15365, 14895, 11585, 9219, 6951, 6585, 4965, 3951, 3073, 2979, 2317, 2195, 1655, 1317, 993, 439, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15396465, 9237879, 6598485, 5132155, 3079293, 2199495, 1319697, 1026431, 733165, 439899, 146633, 139545, 104265, 46515, 34755, 27909, 20853, 19935, 15505, 14895, 11585, 9303, 6951, 6645, 4965, 3987, 3101, 2979, 2317, 2215, 1655, 1329, 993, 443, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15604995, 9362997, 6687855, 5201665, 3120999, 2229285, 1337571, 1040333, 743095, 445857, 148619, 141435, 104265, 47145, 34755, 28287, 20853, 20205, 15715, 14895, 11585, 9429, 6951, 6735, 4965, 4041, 3143, 2979, 2317, 2245, 1655, 1347, 993, 449, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15883035, 9529821, 6807015, 5294345, 3176607, 2269005, 1361403, 1058869, 756335, 453801, 151267, 143955, 104265, 47985, 34755, 28791, 20853, 20565, 15995, 14895, 11585, 9597, 6951, 6855, 4965, 4113, 3199, 2979, 2317, 2285, 1655, 1371, 993, 457, 331, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root337 {q : ℕ} (hp : Nat.Prime 337) (hq : q.Prime) (h : Pair 337 q) :
    Cov 1360 (315*337*q) := by
  have hlist : ∀ x ∈ Finset.Icc 339 473, Nat.Prime x →
      630*(337-1)*(x-1)^3 < 624*337*x^3 → x ∈ ([347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [12278595, 7367157, 5262255, 4092865, 2455719, 1754085, 1052451, 818573, 584695, 350817, 116939, 109305, 106155, 36435, 35385, 21861, 21231, 15615, 15165, 12145, 11795, 7287, 7077, 5205, 5055, 3123, 3033, 2429, 2359, 1735, 1685, 1041, 1011, 347, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12349365, 7409619, 5292585, 4116455, 2469873, 1764195, 1058517, 823291, 588065, 352839, 117613, 109935, 106155, 36645, 35385, 21987, 21231, 15705, 15165, 12215, 11795, 7329, 7077, 5235, 5055, 3141, 3033, 2443, 2359, 1745, 1685, 1047, 1011, 349, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12490905, 7494543, 5353245, 4163635, 2498181, 1784415, 1070649, 832727, 594805, 356883, 118961, 111195, 106155, 37065, 35385, 22239, 21231, 15885, 15165, 12355, 11795, 7413, 7077, 5295, 5055, 3177, 3033, 2471, 2359, 1765, 1685, 1059, 1011, 353, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12703215, 7621929, 5444235, 4234405, 2540643, 1814745, 1088847, 846881, 604915, 362949, 120983, 113085, 106155, 37695, 35385, 22617, 21231, 16155, 15165, 12565, 11795, 7539, 7077, 5385, 5055, 3231, 3033, 2513, 2359, 1795, 1685, 1077, 1011, 359, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12986295, 7791777, 5565555, 4328765, 2597259, 1855185, 1113111, 865753, 618395, 371037, 123679, 115605, 106155, 38535, 35385, 23121, 21231, 16515, 15165, 12845, 11795, 7707, 7077, 5505, 5055, 3303, 3033, 2569, 2359, 1835, 1685, 1101, 1011, 367, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13198605, 7919163, 5656545, 4399535, 2639721, 1885515, 1131309, 879907, 628505, 377103, 125701, 117495, 106155, 39165, 35385, 23499, 21231, 16785, 15165, 13055, 11795, 7833, 7077, 5595, 5055, 3357, 3033, 2611, 2359, 1865, 1685, 1119, 1011, 373, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13410915, 8046549, 5747535, 4470305, 2682183, 1915845, 1149507, 894061, 638615, 383169, 127723, 119385, 106155, 39795, 35385, 23877, 21231, 17055, 15165, 13265, 11795, 7959, 7077, 5685, 5055, 3411, 3033, 2653, 2359, 1895, 1685, 1137, 1011, 379, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13552455, 8131473, 5808195, 4517485, 2710491, 1936065, 1161639, 903497, 645355, 387213, 129071, 120645, 106155, 40215, 35385, 24129, 21231, 17235, 15165, 13405, 11795, 8043, 7077, 5745, 5055, 3447, 3033, 2681, 2359, 1915, 1685, 1149, 1011, 383, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13764765, 8258859, 5899185, 4588255, 2752953, 1966395, 1179837, 917651, 655465, 393279, 131093, 122535, 106155, 40845, 35385, 24507, 21231, 17505, 15165, 13615, 11795, 8169, 7077, 5835, 5055, 3501, 3033, 2723, 2359, 1945, 1685, 1167, 1011, 389, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14047845, 8428707, 6020505, 4682615, 2809569, 2006835, 1204101, 936523, 668945, 401367, 133789, 125055, 106155, 41685, 35385, 25011, 21231, 17865, 15165, 13895, 11795, 8337, 7077, 5955, 5055, 3573, 3033, 2779, 2359, 1985, 1685, 1191, 1011, 397, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14189385, 8513631, 6081165, 4729795, 2837877, 2027055, 1216233, 945959, 675685, 405411, 135137, 126315, 106155, 42105, 35385, 25263, 21231, 18045, 15165, 14035, 11795, 8421, 7077, 6015, 5055, 3609, 3033, 2807, 2359, 2005, 1685, 1203, 1011, 401, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14472465, 8683479, 6202485, 4824155, 2894493, 2067495, 1240497, 964831, 689165, 413499, 137833, 128835, 106155, 42945, 35385, 25767, 21231, 18405, 15165, 14315, 11795, 8589, 7077, 6135, 5055, 3681, 3033, 2863, 2359, 2045, 1685, 1227, 1011, 409, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14826315, 8895789, 6354135, 4942105, 2965263, 2118045, 1270827, 988421, 706015, 423609, 141203, 131985, 106155, 43995, 35385, 26397, 21231, 18855, 15165, 14665, 11795, 8799, 7077, 6285, 5055, 3771, 3033, 2933, 2359, 2095, 1685, 1257, 1011, 419, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14897085, 8938251, 6384465, 4965695, 2979417, 2128155, 1276893, 993139, 709385, 425631, 141877, 132615, 106155, 44205, 35385, 26523, 21231, 18945, 15165, 14735, 11795, 8841, 7077, 6315, 5055, 3789, 3033, 2947, 2359, 2105, 1685, 1263, 1011, 421, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15250935, 9150561, 6536115, 5083645, 3050187, 2178705, 1307223, 1016729, 726235, 435741, 145247, 135765, 106155, 45255, 35385, 27153, 21231, 19395, 15165, 15085, 11795, 9051, 7077, 6465, 5055, 3879, 3033, 3017, 2359, 2155, 1685, 1293, 1011, 431, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15321705, 9193023, 6566445, 5107235, 3064341, 2188815, 1313289, 1021447, 729605, 437763, 145921, 136395, 106155, 45465, 35385, 27279, 21231, 19485, 15165, 15155, 11795, 9093, 7077, 6495, 5055, 3897, 3033, 3031, 2359, 2165, 1685, 1299, 1011, 433, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15534015, 9320409, 6657435, 5178005, 3106803, 2219145, 1331487, 1035601, 739715, 443829, 147943, 138285, 106155, 46095, 35385, 27657, 21231, 19755, 15365, 15165, 11795, 9219, 7077, 6585, 5055, 3951, 3073, 3033, 2359, 2195, 1685, 1317, 1011, 439, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15675555, 9405333, 6718095, 5225185, 3135111, 2239365, 1343619, 1045037, 746455, 447873, 149291, 139545, 106155, 46515, 35385, 27909, 21231, 19935, 15505, 15165, 11795, 9303, 7077, 6645, 5055, 3987, 3101, 3033, 2359, 2215, 1685, 1329, 1011, 443, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15887865, 9532719, 6809085, 5295955, 3177573, 2269695, 1361817, 1059191, 756565, 453939, 151313, 141435, 106155, 47145, 35385, 28287, 21231, 20205, 15715, 15165, 11795, 9429, 7077, 6735, 5055, 4041, 3143, 3033, 2359, 2245, 1685, 1347, 1011, 449, 337, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root347 {q : ℕ} (hp : Nat.Prime 347) (hq : q.Prime) (h : Pair 347 q) :
    Cov 1360 (315*347*q) := by
  have hlist : ∀ x ∈ Finset.Icc 349 473, Nat.Prime x →
      630*(347-1)*(x-1)^3 < 624*347*x^3 → x ∈ ([349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [12715815, 7629489, 5449635, 4238605, 2543163, 1816545, 1089927, 847721, 605515, 363309, 121103, 109935, 109305, 36645, 36435, 21987, 21861, 15705, 15615, 12215, 12145, 7329, 7287, 5235, 5205, 3141, 3123, 2443, 2429, 1745, 1735, 1047, 1041, 349, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [12861555, 7716933, 5512095, 4287185, 2572311, 1837365, 1102419, 857437, 612455, 367473, 122491, 111195, 109305, 37065, 36435, 22239, 21861, 15885, 15615, 12355, 12145, 7413, 7287, 5295, 5205, 3177, 3123, 2471, 2429, 1765, 1735, 1059, 1041, 353, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13080165, 7848099, 5605785, 4360055, 2616033, 1868595, 1121157, 872011, 622865, 373719, 124573, 113085, 109305, 37695, 36435, 22617, 21861, 16155, 15615, 12565, 12145, 7539, 7287, 5385, 5205, 3231, 3123, 2513, 2429, 1795, 1735, 1077, 1041, 359, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13371645, 8022987, 5730705, 4457215, 2674329, 1910235, 1146141, 891443, 636745, 382047, 127349, 115605, 109305, 38535, 36435, 23121, 21861, 16515, 15615, 12845, 12145, 7707, 7287, 5505, 5205, 3303, 3123, 2569, 2429, 1835, 1735, 1101, 1041, 367, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13590255, 8154153, 5824395, 4530085, 2718051, 1941465, 1164879, 906017, 647155, 388293, 129431, 117495, 109305, 39165, 36435, 23499, 21861, 16785, 15615, 13055, 12145, 7833, 7287, 5595, 5205, 3357, 3123, 2611, 2429, 1865, 1735, 1119, 1041, 373, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13808865, 8285319, 5918085, 4602955, 2761773, 1972695, 1183617, 920591, 657565, 394539, 131513, 119385, 109305, 39795, 36435, 23877, 21861, 17055, 15615, 13265, 12145, 7959, 7287, 5685, 5205, 3411, 3123, 2653, 2429, 1895, 1735, 1137, 1041, 379, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13954605, 8372763, 5980545, 4651535, 2790921, 1993515, 1196109, 930307, 664505, 398703, 132901, 120645, 109305, 40215, 36435, 24129, 21861, 17235, 15615, 13405, 12145, 8043, 7287, 5745, 5205, 3447, 3123, 2681, 2429, 1915, 1735, 1149, 1041, 383, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14173215, 8503929, 6074235, 4724405, 2834643, 2024745, 1214847, 944881, 674915, 404949, 134983, 122535, 109305, 40845, 36435, 24507, 21861, 17505, 15615, 13615, 12145, 8169, 7287, 5835, 5205, 3501, 3123, 2723, 2429, 1945, 1735, 1167, 1041, 389, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14464695, 8678817, 6199155, 4821565, 2892939, 2066385, 1239831, 964313, 688795, 413277, 137759, 125055, 109305, 41685, 36435, 25011, 21861, 17865, 15615, 13895, 12145, 8337, 7287, 5955, 5205, 3573, 3123, 2779, 2429, 1985, 1735, 1191, 1041, 397, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14610435, 8766261, 6261615, 4870145, 2922087, 2087205, 1252323, 974029, 695735, 417441, 139147, 126315, 109305, 42105, 36435, 25263, 21861, 18045, 15615, 14035, 12145, 8421, 7287, 6015, 5205, 3609, 3123, 2807, 2429, 2005, 1735, 1203, 1041, 401, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14901915, 8941149, 6386535, 4967305, 2980383, 2128845, 1277307, 993461, 709615, 425769, 141923, 128835, 109305, 42945, 36435, 25767, 21861, 18405, 15615, 14315, 12145, 8589, 7287, 6135, 5205, 3681, 3123, 2863, 2429, 2045, 1735, 1227, 1041, 409, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15266265, 9159759, 6542685, 5088755, 3053253, 2180895, 1308537, 1017751, 726965, 436179, 145393, 131985, 109305, 43995, 36435, 26397, 21861, 18855, 15615, 14665, 12145, 8799, 7287, 6285, 5205, 3771, 3123, 2933, 2429, 2095, 1735, 1257, 1041, 419, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15339135, 9203481, 6573915, 5113045, 3067827, 2191305, 1314783, 1022609, 730435, 438261, 146087, 132615, 109305, 44205, 36435, 26523, 21861, 18945, 15615, 14735, 12145, 8841, 7287, 6315, 5205, 3789, 3123, 2947, 2429, 2105, 1735, 1263, 1041, 421, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15703485, 9422091, 6730065, 5234495, 3140697, 2243355, 1346013, 1046899, 747785, 448671, 149557, 135765, 109305, 45255, 36435, 27153, 21861, 19395, 15615, 15085, 12145, 9051, 7287, 6465, 5205, 3879, 3123, 3017, 2429, 2155, 1735, 1293, 1041, 431, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15776355, 9465813, 6761295, 5258785, 3155271, 2253765, 1352259, 1051757, 751255, 450753, 150251, 136395, 109305, 45465, 36435, 27279, 21861, 19485, 15615, 15155, 12145, 9093, 7287, 6495, 5205, 3897, 3123, 3031, 2429, 2165, 1735, 1299, 1041, 433, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15994965, 9596979, 6854985, 5331655, 3198993, 2284995, 1370997, 1066331, 761665, 456999, 152333, 138285, 109305, 46095, 36435, 27657, 21861, 19755, 15615, 15365, 12145, 9219, 7287, 6585, 5205, 3951, 3123, 3073, 2429, 2195, 1735, 1317, 1041, 439, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16140705, 9684423, 6917445, 5380235, 3228141, 2305815, 1383489, 1076047, 768605, 461163, 153721, 139545, 109305, 46515, 36435, 27909, 21861, 19935, 15615, 15505, 12145, 9303, 7287, 6645, 5205, 3987, 3123, 3101, 2429, 2215, 1735, 1329, 1041, 443, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16359315, 9815589, 7011135, 5453105, 3271863, 2337045, 1402227, 1090621, 779015, 467409, 155803, 141435, 109305, 47145, 36435, 28287, 21861, 20205, 15715, 15615, 12145, 9429, 7287, 6735, 5205, 4041, 3143, 3123, 2429, 2245, 1735, 1347, 1041, 449, 347, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root349 {q : ℕ} (hp : Nat.Prime 349) (hq : q.Prime) (h : Pair 349 q) :
    Cov 1360 (315*349*q) := by
  have hlist : ∀ x ∈ Finset.Icc 351 473, Nat.Prime x →
      630*(349-1)*(x-1)^3 < 624*349*x^3 → x ∈ ([353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [12935685, 7761411, 5543865, 4311895, 2587137, 1847955, 1108773, 862379, 615985, 369591, 123197, 111195, 109935, 37065, 36645, 22239, 21987, 15885, 15705, 12355, 12215, 7413, 7329, 5295, 5235, 3177, 3141, 2471, 2443, 1765, 1745, 1059, 1047, 353, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13155555, 7893333, 5638095, 4385185, 2631111, 1879365, 1127619, 877037, 626455, 375873, 125291, 113085, 109935, 37695, 36645, 22617, 21987, 16155, 15705, 12565, 12215, 7539, 7329, 5385, 5235, 3231, 3141, 2513, 2443, 1795, 1745, 1077, 1047, 359, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13448715, 8069229, 5763735, 4482905, 2689743, 1921245, 1152747, 896581, 640415, 384249, 128083, 115605, 109935, 38535, 36645, 23121, 21987, 16515, 15705, 12845, 12215, 7707, 7329, 5505, 5235, 3303, 3141, 2569, 2443, 1835, 1745, 1101, 1047, 367, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13668585, 8201151, 5857965, 4556195, 2733717, 1952655, 1171593, 911239, 650885, 390531, 130177, 117495, 109935, 39165, 36645, 23499, 21987, 16785, 15705, 13055, 12215, 7833, 7329, 5595, 5235, 3357, 3141, 2611, 2443, 1865, 1745, 1119, 1047, 373, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13888455, 8333073, 5952195, 4629485, 2777691, 1984065, 1190439, 925897, 661355, 396813, 132271, 119385, 109935, 39795, 36645, 23877, 21987, 17055, 15705, 13265, 12215, 7959, 7329, 5685, 5235, 3411, 3141, 2653, 2443, 1895, 1745, 1137, 1047, 379, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14035035, 8421021, 6015015, 4678345, 2807007, 2005005, 1203003, 935669, 668335, 401001, 133667, 120645, 109935, 40215, 36645, 24129, 21987, 17235, 15705, 13405, 12215, 8043, 7329, 5745, 5235, 3447, 3141, 2681, 2443, 1915, 1745, 1149, 1047, 383, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14254905, 8552943, 6109245, 4751635, 2850981, 2036415, 1221849, 950327, 678805, 407283, 135761, 122535, 109935, 40845, 36645, 24507, 21987, 17505, 15705, 13615, 12215, 8169, 7329, 5835, 5235, 3501, 3141, 2723, 2443, 1945, 1745, 1167, 1047, 389, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14548065, 8728839, 6234885, 4849355, 2909613, 2078295, 1246977, 969871, 692765, 415659, 138553, 125055, 109935, 41685, 36645, 25011, 21987, 17865, 15705, 13895, 12215, 8337, 7329, 5955, 5235, 3573, 3141, 2779, 2443, 1985, 1745, 1191, 1047, 397, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14694645, 8816787, 6297705, 4898215, 2938929, 2099235, 1259541, 979643, 699745, 419847, 139949, 126315, 109935, 42105, 36645, 25263, 21987, 18045, 15705, 14035, 12215, 8421, 7329, 6015, 5235, 3609, 3141, 2807, 2443, 2005, 1745, 1203, 1047, 401, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14987805, 8992683, 6423345, 4995935, 2997561, 2141115, 1284669, 999187, 713705, 428223, 142741, 128835, 109935, 42945, 36645, 25767, 21987, 18405, 15705, 14315, 12215, 8589, 7329, 6135, 5235, 3681, 3141, 2863, 2443, 2045, 1745, 1227, 1047, 409, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15354255, 9212553, 6580395, 5118085, 3070851, 2193465, 1316079, 1023617, 731155, 438693, 146231, 131985, 109935, 43995, 36645, 26397, 21987, 18855, 15705, 14665, 12215, 8799, 7329, 6285, 5235, 3771, 3141, 2933, 2443, 2095, 1745, 1257, 1047, 419, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15427545, 9256527, 6611805, 5142515, 3085509, 2203935, 1322361, 1028503, 734645, 440787, 146929, 132615, 109935, 44205, 36645, 26523, 21987, 18945, 15705, 14735, 12215, 8841, 7329, 6315, 5235, 3789, 3141, 2947, 2443, 2105, 1745, 1263, 1047, 421, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15793995, 9476397, 6768855, 5264665, 3158799, 2256285, 1353771, 1052933, 752095, 451257, 150419, 135765, 109935, 45255, 36645, 27153, 21987, 19395, 15705, 15085, 12215, 9051, 7329, 6465, 5235, 3879, 3141, 3017, 2443, 2155, 1745, 1293, 1047, 431, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15867285, 9520371, 6800265, 5289095, 3173457, 2266755, 1360053, 1057819, 755585, 453351, 151117, 136395, 109935, 45465, 36645, 27279, 21987, 19485, 15705, 15155, 12215, 9093, 7329, 6495, 5235, 3897, 3141, 3031, 2443, 2165, 1745, 1299, 1047, 433, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16087155, 9652293, 6894495, 5362385, 3217431, 2298165, 1378899, 1072477, 766055, 459633, 153211, 138285, 109935, 46095, 36645, 27657, 21987, 19755, 15705, 15365, 12215, 9219, 7329, 6585, 5235, 3951, 3141, 3073, 2443, 2195, 1745, 1317, 1047, 439, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16233735, 9740241, 6957315, 5411245, 3246747, 2319105, 1391463, 1082249, 773035, 463821, 154607, 139545, 109935, 46515, 36645, 27909, 21987, 19935, 15705, 15505, 12215, 9303, 7329, 6645, 5235, 3987, 3141, 3101, 2443, 2215, 1745, 1329, 1047, 443, 349, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root353 {q : ℕ} (hp : Nat.Prime 353) (hq : q.Prime) (h : Pair 353 q) :
    Cov 1360 (315*353*q) := by
  have hlist : ∀ x ∈ Finset.Icc 355 473, Nat.Prime x →
      630*(353-1)*(x-1)^3 < 624*353*x^3 → x ∈ ([359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [13306335, 7983801, 5702715, 4435445, 2661267, 1900905, 1140543, 887089, 633635, 380181, 126727, 113085, 111195, 37695, 37065, 22617, 22239, 16155, 15885, 12565, 12355, 7539, 7413, 5385, 5295, 3231, 3177, 2513, 2471, 1795, 1765, 1077, 1059, 359, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13602855, 8161713, 5829795, 4534285, 2720571, 1943265, 1165959, 906857, 647755, 388653, 129551, 115605, 111195, 38535, 37065, 23121, 22239, 16515, 15885, 12845, 12355, 7707, 7413, 5505, 5295, 3303, 3177, 2569, 2471, 1835, 1765, 1101, 1059, 367, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [13825245, 8295147, 5925105, 4608415, 2765049, 1975035, 1185021, 921683, 658345, 395007, 131669, 117495, 111195, 39165, 37065, 23499, 22239, 16785, 15885, 13055, 12355, 7833, 7413, 5595, 5295, 3357, 3177, 2611, 2471, 1865, 1765, 1119, 1059, 373, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14047635, 8428581, 6020415, 4682545, 2809527, 2006805, 1204083, 936509, 668935, 401361, 133787, 119385, 111195, 39795, 37065, 23877, 22239, 17055, 15885, 13265, 12355, 7959, 7413, 5685, 5295, 3411, 3177, 2653, 2471, 1895, 1765, 1137, 1059, 379, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14195895, 8517537, 6083955, 4731965, 2839179, 2027985, 1216791, 946393, 675995, 405597, 135199, 120645, 111195, 40215, 37065, 24129, 22239, 17235, 15885, 13405, 12355, 8043, 7413, 5745, 5295, 3447, 3177, 2681, 2471, 1915, 1765, 1149, 1059, 383, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14418285, 8650971, 6179265, 4806095, 2883657, 2059755, 1235853, 961219, 686585, 411951, 137317, 122535, 111195, 40845, 37065, 24507, 22239, 17505, 15885, 13615, 12355, 8169, 7413, 5835, 5295, 3501, 3177, 2723, 2471, 1945, 1765, 1167, 1059, 389, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14714805, 8828883, 6306345, 4904935, 2942961, 2102115, 1261269, 980987, 700705, 420423, 140141, 125055, 111195, 41685, 37065, 25011, 22239, 17865, 15885, 13895, 12355, 8337, 7413, 5955, 5295, 3573, 3177, 2779, 2471, 1985, 1765, 1191, 1059, 397, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14863065, 8917839, 6369885, 4954355, 2972613, 2123295, 1273977, 990871, 707765, 424659, 141553, 126315, 111195, 42105, 37065, 25263, 22239, 18045, 15885, 14035, 12355, 8421, 7413, 6015, 5295, 3609, 3177, 2807, 2471, 2005, 1765, 1203, 1059, 401, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15159585, 9095751, 6496965, 5053195, 3031917, 2165655, 1299393, 1010639, 721885, 433131, 144377, 128835, 111195, 42945, 37065, 25767, 22239, 18405, 15885, 14315, 12355, 8589, 7413, 6135, 5295, 3681, 3177, 2863, 2471, 2045, 1765, 1227, 1059, 409, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15530235, 9318141, 6655815, 5176745, 3106047, 2218605, 1331163, 1035349, 739535, 443721, 147907, 131985, 111195, 43995, 37065, 26397, 22239, 18855, 15885, 14665, 12355, 8799, 7413, 6285, 5295, 3771, 3177, 2933, 2471, 2095, 1765, 1257, 1059, 419, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15604365, 9362619, 6687585, 5201455, 3120873, 2229195, 1337517, 1040291, 743065, 445839, 148613, 132615, 111195, 44205, 37065, 26523, 22239, 18945, 15885, 14735, 12355, 8841, 7413, 6315, 5295, 3789, 3177, 2947, 2471, 2105, 1765, 1263, 1059, 421, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15975015, 9585009, 6846435, 5325005, 3195003, 2282145, 1369287, 1065001, 760715, 456429, 152143, 135765, 111195, 45255, 37065, 27153, 22239, 19395, 15885, 15085, 12355, 9051, 7413, 6465, 5295, 3879, 3177, 3017, 2471, 2155, 1765, 1293, 1059, 431, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16049145, 9629487, 6878205, 5349715, 3209829, 2292735, 1375641, 1069943, 764245, 458547, 152849, 136395, 111195, 45465, 37065, 27279, 22239, 19485, 15885, 15155, 12355, 9093, 7413, 6495, 5295, 3897, 3177, 3031, 2471, 2165, 1765, 1299, 1059, 433, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16271535, 9762921, 6973515, 5423845, 3254307, 2324505, 1394703, 1084769, 774835, 464901, 154967, 138285, 111195, 46095, 37065, 27657, 22239, 19755, 15885, 15365, 12355, 9219, 7413, 6585, 5295, 3951, 3177, 3073, 2471, 2195, 1765, 1317, 1059, 439, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16419795, 9851877, 7037055, 5473265, 3283959, 2345685, 1407411, 1094653, 781895, 469137, 156379, 139545, 111195, 46515, 37065, 27909, 22239, 19935, 15885, 15505, 12355, 9303, 7413, 6645, 5295, 3987, 3177, 3101, 2471, 2215, 1765, 1329, 1059, 443, 353, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root359 {q : ℕ} (hp : Nat.Prime 359) (hq : q.Prime) (h : Pair 359 q) :
    Cov 1360 (315*359*q) := by
  have hlist : ∀ x ∈ Finset.Icc 361 473, Nat.Prime x →
      630*(359-1)*(x-1)^3 < 624*359*x^3 → x ∈ ([367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [13834065, 8300439, 5928885, 4611355, 2766813, 1976295, 1185777, 922271, 658765, 395259, 131753, 115605, 113085, 38535, 37695, 23121, 22617, 16515, 16155, 12845, 12565, 7707, 7539, 5505, 5385, 3303, 3231, 2569, 2513, 1835, 1795, 1101, 1077, 367, 359, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14060235, 8436141, 6025815, 4686745, 2812047, 2008605, 1205163, 937349, 669535, 401721, 133907, 117495, 113085, 39165, 37695, 23499, 22617, 16785, 16155, 13055, 12565, 7833, 7539, 5595, 5385, 3357, 3231, 2611, 2513, 1865, 1795, 1119, 1077, 373, 359, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14286405, 8571843, 6122745, 4762135, 2857281, 2040915, 1224549, 952427, 680305, 408183, 136061, 119385, 113085, 39795, 37695, 23877, 22617, 17055, 16155, 13265, 12565, 7959, 7539, 5685, 5385, 3411, 3231, 2653, 2513, 1895, 1795, 1137, 1077, 379, 359, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14437185, 8662311, 6187365, 4812395, 2887437, 2062455, 1237473, 962479, 687485, 412491, 137497, 120645, 113085, 40215, 37695, 24129, 22617, 17235, 16155, 13405, 12565, 8043, 7539, 5745, 5385, 3447, 3231, 2681, 2513, 1915, 1795, 1149, 1077, 383, 359, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14663355, 8798013, 6284295, 4887785, 2932671, 2094765, 1256859, 977557, 698255, 418953, 139651, 122535, 113085, 40845, 37695, 24507, 22617, 17505, 16155, 13615, 12565, 8169, 7539, 5835, 5385, 3501, 3231, 2723, 2513, 1945, 1795, 1167, 1077, 389, 359, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14964915, 8978949, 6413535, 4988305, 2992983, 2137845, 1282707, 997661, 712615, 427569, 142523, 125055, 113085, 41685, 37695, 25011, 22617, 17865, 16155, 13895, 12565, 8337, 7539, 5955, 5385, 3573, 3231, 2779, 2513, 1985, 1795, 1191, 1077, 397, 359, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15115695, 9069417, 6478155, 5038565, 3023139, 2159385, 1295631, 1007713, 719795, 431877, 143959, 126315, 113085, 42105, 37695, 25263, 22617, 18045, 16155, 14035, 12565, 8421, 7539, 6015, 5385, 3609, 3231, 2807, 2513, 2005, 1795, 1203, 1077, 401, 359, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15417255, 9250353, 6607395, 5139085, 3083451, 2202465, 1321479, 1027817, 734155, 440493, 146831, 128835, 113085, 42945, 37695, 25767, 22617, 18405, 16155, 14315, 12565, 8589, 7539, 6135, 5385, 3681, 3231, 2863, 2513, 2045, 1795, 1227, 1077, 409, 359, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15794205, 9476523, 6768945, 5264735, 3158841, 2256315, 1353789, 1052947, 752105, 451263, 150421, 131985, 113085, 43995, 37695, 26397, 22617, 18855, 16155, 14665, 12565, 8799, 7539, 6285, 5385, 3771, 3231, 2933, 2513, 2095, 1795, 1257, 1077, 419, 359, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15869595, 9521757, 6801255, 5289865, 3173919, 2267085, 1360251, 1057973, 755695, 453417, 151139, 132615, 113085, 44205, 37695, 26523, 22617, 18945, 16155, 14735, 12565, 8841, 7539, 6315, 5385, 3789, 3231, 2947, 2513, 2105, 1795, 1263, 1077, 421, 359, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16246545, 9747927, 6962805, 5415515, 3249309, 2320935, 1392561, 1083103, 773645, 464187, 154729, 135765, 113085, 45255, 37695, 27153, 22617, 19395, 16155, 15085, 12565, 9051, 7539, 6465, 5385, 3879, 3231, 3017, 2513, 2155, 1795, 1293, 1077, 431, 359, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16321935, 9793161, 6995115, 5440645, 3264387, 2331705, 1399023, 1088129, 777235, 466341, 155447, 136395, 113085, 45465, 37695, 27279, 22617, 19485, 16155, 15155, 12565, 9093, 7539, 6495, 5385, 3897, 3231, 3031, 2513, 2165, 1795, 1299, 1077, 433, 359, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16548105, 9928863, 7092045, 5516035, 3309621, 2364015, 1418409, 1103207, 788005, 472803, 157601, 138285, 113085, 46095, 37695, 27657, 22617, 19755, 16155, 15365, 12565, 9219, 7539, 6585, 5385, 3951, 3231, 3073, 2513, 2195, 1795, 1317, 1077, 439, 359, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root367 {q : ℕ} (hp : Nat.Prime 367) (hq : q.Prime) (h : Pair 367 q) :
    Cov 1360 (315*367*q) := by
  have hlist : ∀ x ∈ Finset.Icc 369 473, Nat.Prime x →
      630*(367-1)*(x-1)^3 < 624*367*x^3 → x ∈ ([373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [14373555, 8624133, 6160095, 4791185, 2874711, 2053365, 1232019, 958237, 684455, 410673, 136891, 117495, 115605, 39165, 38535, 23499, 23121, 16785, 16515, 13055, 12845, 7833, 7707, 5595, 5505, 3357, 3303, 2611, 2569, 1865, 1835, 1119, 1101, 373, 367, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14604765, 8762859, 6259185, 4868255, 2920953, 2086395, 1251837, 973651, 695465, 417279, 139093, 119385, 115605, 39795, 38535, 23877, 23121, 17055, 16515, 13265, 12845, 7959, 7707, 5685, 5505, 3411, 3303, 2653, 2569, 1895, 1835, 1137, 1101, 379, 367, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14758905, 8855343, 6325245, 4919635, 2951781, 2108415, 1265049, 983927, 702805, 421683, 140561, 120645, 115605, 40215, 38535, 24129, 23121, 17235, 16515, 13405, 12845, 8043, 7707, 5745, 5505, 3447, 3303, 2681, 2569, 1915, 1835, 1149, 1101, 383, 367, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [14990115, 8994069, 6424335, 4996705, 2998023, 2141445, 1284867, 999341, 713815, 428289, 142763, 122535, 115605, 40845, 38535, 24507, 23121, 17505, 16515, 13615, 12845, 8169, 7707, 5835, 5505, 3501, 3303, 2723, 2569, 1945, 1835, 1167, 1101, 389, 367, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15298395, 9179037, 6556455, 5099465, 3059679, 2185485, 1311291, 1019893, 728495, 437097, 145699, 125055, 115605, 41685, 38535, 25011, 23121, 17865, 16515, 13895, 12845, 8337, 7707, 5955, 5505, 3573, 3303, 2779, 2569, 1985, 1835, 1191, 1101, 397, 367, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15452535, 9271521, 6622515, 5150845, 3090507, 2207505, 1324503, 1030169, 735835, 441501, 147167, 126315, 115605, 42105, 38535, 25263, 23121, 18045, 16515, 14035, 12845, 8421, 7707, 6015, 5505, 3609, 3303, 2807, 2569, 2005, 1835, 1203, 1101, 401, 367, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15760815, 9456489, 6754635, 5253605, 3152163, 2251545, 1350927, 1050721, 750515, 450309, 150103, 128835, 115605, 42945, 38535, 25767, 23121, 18405, 16515, 14315, 12845, 8589, 7707, 6135, 5505, 3681, 3303, 2863, 2569, 2045, 1835, 1227, 1101, 409, 367, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16146165, 9687699, 6919785, 5382055, 3229233, 2306595, 1383957, 1076411, 768865, 461319, 153773, 131985, 115605, 43995, 38535, 26397, 23121, 18855, 16515, 14665, 12845, 8799, 7707, 6285, 5505, 3771, 3303, 2933, 2569, 2095, 1835, 1257, 1101, 419, 367, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16223235, 9733941, 6952815, 5407745, 3244647, 2317605, 1390563, 1081549, 772535, 463521, 154507, 132615, 115605, 44205, 38535, 26523, 23121, 18945, 16515, 14735, 12845, 8841, 7707, 6315, 5505, 3789, 3303, 2947, 2569, 2105, 1835, 1263, 1101, 421, 367, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16608585, 9965151, 7117965, 5536195, 3321717, 2372655, 1423593, 1107239, 790885, 474531, 158177, 135765, 115605, 45255, 38535, 27153, 23121, 19395, 16515, 15085, 12845, 9051, 7707, 6465, 5505, 3879, 3303, 3017, 2569, 2155, 1835, 1293, 1101, 431, 367, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16685655, 10011393, 7150995, 5561885, 3337131, 2383665, 1430199, 1112377, 794555, 476733, 158911, 136395, 115605, 45465, 38535, 27279, 23121, 19485, 16515, 15155, 12845, 9093, 7707, 6495, 5505, 3897, 3303, 3031, 2569, 2165, 1835, 1299, 1101, 433, 367, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16916865, 10150119, 7250085, 5638955, 3383373, 2416695, 1450017, 1127791, 805565, 483339, 161113, 138285, 115605, 46095, 38535, 27657, 23121, 19755, 16515, 15365, 12845, 9219, 7707, 6585, 5505, 3951, 3303, 3073, 2569, 2195, 1835, 1317, 1101, 439, 367, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root373 {q : ℕ} (hp : Nat.Prime 373) (hq : q.Prime) (h : Pair 373 q) :
    Cov 1360 (315*373*q) := by
  have hlist : ∀ x ∈ Finset.Icc 375 473, Nat.Prime x →
      630*(373-1)*(x-1)^3 < 624*373*x^3 → x ∈ ([379, 383, 389, 397, 401, 409, 419, 421, 431, 433] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [14843535, 8906121, 6361515, 4947845, 2968707, 2120505, 1272303, 989569, 706835, 424101, 141367, 119385, 117495, 39795, 39165, 23877, 23499, 17055, 16785, 13265, 13055, 7959, 7833, 5685, 5595, 3411, 3357, 2653, 2611, 1895, 1865, 1137, 1119, 379, 373, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15000195, 9000117, 6428655, 5000065, 3000039, 2142885, 1285731, 1000013, 714295, 428577, 142859, 120645, 117495, 40215, 39165, 24129, 23499, 17235, 16785, 13405, 13055, 8043, 7833, 5745, 5595, 3447, 3357, 2681, 2611, 1915, 1865, 1149, 1119, 383, 373, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15235185, 9141111, 6529365, 5078395, 3047037, 2176455, 1305873, 1015679, 725485, 435291, 145097, 122535, 117495, 40845, 39165, 24507, 23499, 17505, 16785, 13615, 13055, 8169, 7833, 5835, 5595, 3501, 3357, 2723, 2611, 1945, 1865, 1167, 1119, 389, 373, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15548505, 9329103, 6663645, 5182835, 3109701, 2221215, 1332729, 1036567, 740405, 444243, 148081, 125055, 117495, 41685, 39165, 25011, 23499, 17865, 16785, 13895, 13055, 8337, 7833, 5955, 5595, 3573, 3357, 2779, 2611, 1985, 1865, 1191, 1119, 397, 373, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15705165, 9423099, 6730785, 5235055, 3141033, 2243595, 1346157, 1047011, 747865, 448719, 149573, 126315, 117495, 42105, 39165, 25263, 23499, 18045, 16785, 14035, 13055, 8421, 7833, 6015, 5595, 3609, 3357, 2807, 2611, 2005, 1865, 1203, 1119, 401, 373, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16018485, 9611091, 6865065, 5339495, 3203697, 2288355, 1373013, 1067899, 762785, 457671, 152557, 128835, 117495, 42945, 39165, 25767, 23499, 18405, 16785, 14315, 13055, 8589, 7833, 6135, 5595, 3681, 3357, 2863, 2611, 2045, 1865, 1227, 1119, 409, 373, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16410135, 9846081, 7032915, 5470045, 3282027, 2344305, 1406583, 1094009, 781435, 468861, 156287, 131985, 117495, 43995, 39165, 26397, 23499, 18855, 16785, 14665, 13055, 8799, 7833, 6285, 5595, 3771, 3357, 2933, 2611, 2095, 1865, 1257, 1119, 419, 373, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16488465, 9893079, 7066485, 5496155, 3297693, 2355495, 1413297, 1099231, 785165, 471099, 157033, 132615, 117495, 44205, 39165, 26523, 23499, 18945, 16785, 14735, 13055, 8841, 7833, 6315, 5595, 3789, 3357, 2947, 2611, 2105, 1865, 1263, 1119, 421, 373, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16880115, 10128069, 7234335, 5626705, 3376023, 2411445, 1446867, 1125341, 803815, 482289, 160763, 135765, 117495, 45255, 39165, 27153, 23499, 19395, 16785, 15085, 13055, 9051, 7833, 6465, 5595, 3879, 3357, 3017, 2611, 2155, 1865, 1293, 1119, 431, 373, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16958445, 10175067, 7267905, 5652815, 3391689, 2422635, 1453581, 1130563, 807545, 484527, 161509, 136395, 117495, 45465, 39165, 27279, 23499, 19485, 16785, 15155, 13055, 9093, 7833, 6495, 5595, 3897, 3357, 3031, 2611, 2165, 1865, 1299, 1119, 433, 373, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root379 {q : ℕ} (hp : Nat.Prime 379) (hq : q.Prime) (h : Pair 379 q) :
    Cov 1360 (315*379*q) := by
  have hlist : ∀ x ∈ Finset.Icc 381 473, Nat.Prime x →
      630*(379-1)*(x-1)^3 < 624*379*x^3 → x ∈ ([383, 389, 397, 401, 409, 419, 421, 431, 433] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [15241485, 9144891, 6532065, 5080495, 3048297, 2177355, 1306413, 1016099, 725785, 435471, 145157, 120645, 119385, 40215, 39795, 24129, 23877, 17235, 17055, 13405, 13265, 8043, 7959, 5745, 5685, 3447, 3411, 2681, 2653, 1915, 1895, 1149, 1137, 383, 379, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15480255, 9288153, 6634395, 5160085, 3096051, 2211465, 1326879, 1032017, 737155, 442293, 147431, 122535, 119385, 40845, 39795, 24507, 23877, 17505, 17055, 13615, 13265, 8169, 7959, 5835, 5685, 3501, 3411, 2723, 2653, 1945, 1895, 1167, 1137, 389, 379, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15798615, 9479169, 6770835, 5266205, 3159723, 2256945, 1354167, 1053241, 752315, 451389, 150463, 125055, 119385, 41685, 39795, 25011, 23877, 17865, 17055, 13895, 13265, 8337, 7959, 5955, 5685, 3573, 3411, 2779, 2653, 1985, 1895, 1191, 1137, 397, 379, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15957795, 9574677, 6839055, 5319265, 3191559, 2279685, 1367811, 1063853, 759895, 455937, 151979, 126315, 119385, 42105, 39795, 25263, 23877, 18045, 17055, 14035, 13265, 8421, 7959, 6015, 5685, 3609, 3411, 2807, 2653, 2005, 1895, 1203, 1137, 401, 379, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16276155, 9765693, 6975495, 5425385, 3255231, 2325165, 1395099, 1085077, 775055, 465033, 155011, 128835, 119385, 42945, 39795, 25767, 23877, 18405, 17055, 14315, 13265, 8589, 7959, 6135, 5685, 3681, 3411, 2863, 2653, 2045, 1895, 1227, 1137, 409, 379, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16674105, 10004463, 7146045, 5558035, 3334821, 2382015, 1429209, 1111607, 794005, 476403, 158801, 131985, 119385, 43995, 39795, 26397, 23877, 18855, 17055, 14665, 13265, 8799, 7959, 6285, 5685, 3771, 3411, 2933, 2653, 2095, 1895, 1257, 1137, 419, 379, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16753695, 10052217, 7180155, 5584565, 3350739, 2393385, 1436031, 1116913, 797795, 478677, 159559, 132615, 119385, 44205, 39795, 26523, 23877, 18945, 17055, 14735, 13265, 8841, 7959, 6315, 5685, 3789, 3411, 2947, 2653, 2105, 1895, 1263, 1137, 421, 379, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [17151645, 10290987, 7350705, 5717215, 3430329, 2450235, 1470141, 1143443, 816745, 490047, 163349, 135765, 119385, 45255, 39795, 27153, 23877, 19395, 17055, 15085, 13265, 9051, 7959, 6465, 5685, 3879, 3411, 3017, 2653, 2155, 1895, 1293, 1137, 431, 379, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [17231235, 10338741, 7384815, 5743745, 3446247, 2461605, 1476963, 1148749, 820535, 492321, 164107, 136395, 119385, 45465, 39795, 27279, 23877, 19485, 17055, 15155, 13265, 9093, 7959, 6495, 5685, 3897, 3411, 3031, 2653, 2165, 1895, 1299, 1137, 433, 379, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root383 {q : ℕ} (hp : Nat.Prime 383) (hq : q.Prime) (h : Pair 383 q) :
    Cov 1360 (315*383*q) := by
  have hlist : ∀ x ∈ Finset.Icc 385 473, Nat.Prime x →
      630*(383-1)*(x-1)^3 < 624*383*x^3 → x ∈ ([389, 397, 401, 409, 419, 421, 431] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [15643635, 9386181, 6704415, 5214545, 3128727, 2234805, 1340883, 1042909, 744935, 446961, 148987, 122535, 120645, 40845, 40215, 24507, 24129, 17505, 17235, 13615, 13405, 8169, 8043, 5835, 5745, 3501, 3447, 2723, 2681, 1945, 1915, 1167, 1149, 389, 383, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [15965355, 9579213, 6842295, 5321785, 3193071, 2280765, 1368459, 1064357, 760255, 456153, 152051, 125055, 120645, 41685, 40215, 25011, 24129, 17865, 17235, 13895, 13405, 8337, 8043, 5955, 5745, 3573, 3447, 2779, 2681, 1985, 1915, 1191, 1149, 397, 383, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16126215, 9675729, 6911235, 5375405, 3225243, 2303745, 1382247, 1075081, 767915, 460749, 153583, 126315, 120645, 42105, 40215, 25263, 24129, 18045, 17235, 14035, 13405, 8421, 8043, 6015, 5745, 3609, 3447, 2807, 2681, 2005, 1915, 1203, 1149, 401, 383, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16447935, 9868761, 7049115, 5482645, 3289587, 2349705, 1409823, 1096529, 783235, 469941, 156647, 128835, 120645, 42945, 40215, 25767, 24129, 18405, 17235, 14315, 13405, 8589, 8043, 6135, 5745, 3681, 3447, 2863, 2681, 2045, 1915, 1227, 1149, 409, 383, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16850085, 10110051, 7221465, 5616695, 3370017, 2407155, 1444293, 1123339, 802385, 481431, 160477, 131985, 120645, 43995, 40215, 26397, 24129, 18855, 17235, 14665, 13405, 8799, 8043, 6285, 5745, 3771, 3447, 2933, 2681, 2095, 1915, 1257, 1149, 419, 383, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16930515, 10158309, 7255935, 5643505, 3386103, 2418645, 1451187, 1128701, 806215, 483729, 161243, 132615, 120645, 44205, 40215, 26523, 24129, 18945, 17235, 14735, 13405, 8841, 8043, 6315, 5745, 3789, 3447, 2947, 2681, 2105, 1915, 1263, 1149, 421, 383, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [17332665, 10399599, 7428285, 5777555, 3466533, 2476095, 1485657, 1155511, 825365, 495219, 165073, 135765, 120645, 45255, 40215, 27153, 24129, 19395, 17235, 15085, 13405, 9051, 8043, 6465, 5745, 3879, 3447, 3017, 2681, 2155, 1915, 1293, 1149, 431, 383, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root389 {q : ℕ} (hp : Nat.Prime 389) (hq : q.Prime) (h : Pair 389 q) :
    Cov 1360 (315*389*q) := by
  have hlist : ∀ x ∈ Finset.Icc 391 473, Nat.Prime x →
      630*(389-1)*(x-1)^3 < 624*389*x^3 → x ∈ ([397, 401, 409, 419, 421] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [16215465, 9729279, 6949485, 5405155, 3243093, 2316495, 1389897, 1081031, 772165, 463299, 154433, 125055, 122535, 41685, 40845, 25011, 24507, 17865, 17505, 13895, 13615, 8337, 8169, 5955, 5835, 3573, 3501, 2779, 2723, 1985, 1945, 1191, 1167, 397, 389, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16378845, 9827307, 7019505, 5459615, 3275769, 2339835, 1403901, 1091923, 779945, 467967, 155989, 126315, 122535, 42105, 40845, 25263, 24507, 18045, 17505, 14035, 13615, 8421, 8169, 6015, 5835, 3609, 3501, 2807, 2723, 2005, 1945, 1203, 1167, 401, 389, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [16705605, 10023363, 7159545, 5568535, 3341121, 2386515, 1431909, 1113707, 795505, 477303, 159101, 128835, 122535, 42945, 40845, 25767, 24507, 18405, 17505, 14315, 13615, 8589, 8169, 6135, 5835, 3681, 3501, 2863, 2723, 2045, 1945, 1227, 1167, 409, 389, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [17114055, 10268433, 7334595, 5704685, 3422811, 2444865, 1466919, 1140937, 814955, 488973, 162991, 131985, 122535, 43995, 40845, 26397, 24507, 18855, 17505, 14665, 13615, 8799, 8169, 6285, 5835, 3771, 3501, 2933, 2723, 2095, 1945, 1257, 1167, 419, 389, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [17195745, 10317447, 7369605, 5731915, 3439149, 2456535, 1473921, 1146383, 818845, 491307, 163769, 132615, 122535, 44205, 40845, 26523, 24507, 18945, 17505, 14735, 13615, 8841, 8169, 6315, 5835, 3789, 3501, 2947, 2723, 2105, 1945, 1263, 1167, 421, 389, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root397 {q : ℕ} (hp : Nat.Prime 397) (hq : q.Prime) (h : Pair 397 q) :
    Cov 1360 (315*397*q) := by
  have hlist : ∀ x ∈ Finset.Icc 399 473, Nat.Prime x →
      630*(397-1)*(x-1)^3 < 624*397*x^3 → x ∈ ([401, 409, 419, 421] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact root_pair hp hq h [16715685, 10029411, 7163865, 5571895, 3343137, 2387955, 1432773, 1114379, 795985, 477591, 159197, 126315, 125055, 42105, 41685, 25263, 25011, 18045, 17865, 14035, 13895, 8421, 8337, 6015, 5955, 3609, 3573, 2807, 2779, 2005, 1985, 1203, 1191, 401, 397, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [17049165, 10229499, 7306785, 5683055, 3409833, 2435595, 1461357, 1136611, 811865, 487119, 162373, 128835, 125055, 42945, 41685, 25767, 25011, 18405, 17865, 14315, 13895, 8589, 8337, 6135, 5955, 3681, 3573, 2863, 2779, 2045, 1985, 1227, 1191, 409, 397, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [17466015, 10479609, 7485435, 5822005, 3493203, 2495145, 1497087, 1164401, 831715, 499029, 166343, 131985, 125055, 43995, 41685, 26397, 25011, 18855, 17865, 14665, 13895, 8799, 8337, 6285, 5955, 3771, 3573, 2933, 2779, 2095, 1985, 1257, 1191, 419, 397, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [17549385, 10529631, 7521165, 5849795, 3509877, 2507055, 1504233, 1169959, 835685, 501411, 167137, 132615, 125055, 44205, 41685, 26523, 25011, 18945, 17865, 14735, 13895, 8841, 8337, 6315, 5955, 3789, 3573, 2947, 2779, 2105, 1985, 1263, 1191, 421, 397, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root401 {q : ℕ} (hp : Nat.Prime 401) (hq : q.Prime) (h : Pair 401 q) :
    Cov 1360 (315*401*q) := by
  have hlist : ∀ x ∈ Finset.Icc 403 473, Nat.Prime x →
      630*(401-1)*(x-1)^3 < 624*401*x^3 → x ∈ ([409, 419, 421] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl
  · exact root_pair hp hq h [17220945, 10332567, 7380405, 5740315, 3444189, 2460135, 1476081, 1148063, 820045, 492027, 164009, 128835, 126315, 42945, 42105, 25767, 25263, 18405, 18045, 14315, 14035, 8589, 8421, 6135, 6015, 3681, 3609, 2863, 2807, 2045, 2005, 1227, 1203, 409, 401, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [17641995, 10585197, 7560855, 5880665, 3528399, 2520285, 1512171, 1176133, 840095, 504057, 168019, 131985, 126315, 43995, 42105, 26397, 25263, 18855, 18045, 14665, 14035, 8799, 8421, 6285, 6015, 3771, 3609, 2933, 2807, 2095, 2005, 1257, 1203, 419, 401, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [17726205, 10635723, 7596945, 5908735, 3545241, 2532315, 1519389, 1181747, 844105, 506463, 168821, 132615, 126315, 44205, 42105, 26523, 25263, 18945, 18045, 14735, 14035, 8841, 8421, 6315, 6015, 3789, 3609, 2947, 2807, 2105, 2005, 1263, 1203, 421, 401, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

set_option maxHeartbeats 4000000 in
private lemma root409 {q : ℕ} (hp : Nat.Prime 409) (hq : q.Prime) (h : Pair 409 q) :
    Cov 1360 (315*409*q) := by
  have hlist : ∀ x ∈ Finset.Icc 411 473, Nat.Prime x →
      630*(409-1)*(x-1)^3 < 624*409*x^3 → x ∈ ([419, 421] : List ℕ) := by decide +kernel
  have hh := hlist q (Finset.mem_Icc.mpr ⟨h.2.2.2.1,h.2.2.2.2.1⟩) hq h.2.2.2.2.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · exact root_pair hp hq h [17993955, 10796373, 7711695, 5997985, 3598791, 2570565, 1542339, 1199597, 856855, 514113, 171371, 131985, 128835, 43995, 42945, 26397, 25767, 18855, 18405, 14665, 14315, 8799, 8589, 6285, 6135, 3771, 3681, 2933, 2863, 2095, 2045, 1257, 1227, 419, 409, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)
  · exact root_pair hp hq h [18079845, 10847907, 7748505, 6026615, 3615969, 2582835, 1549701, 1205323, 860945, 516567, 172189, 132615, 128835, 44205, 42945, 26523, 25767, 18945, 18405, 14735, 14315, 8841, 8589, 6315, 6135, 3789, 3681, 2947, 2863, 2105, 2045, 1263, 1227, 421, 409, 315, 105, 63, 45, 35, 21, 15, 9, 7, 5, 3, 1] (by decide +kernel)

private lemma root_pair_cases {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : Pair p q) :
    Cov 1360 (315*p*q) := by
  have hlist : ∀ x ∈ Finset.Icc 311 418, Nat.Prime x → (x = 311 ∨ 331 ≤ x) →
      x ∈ ([311, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409] : List ℕ) := by decide +kernel
  have hh := hlist p (Finset.mem_Icc.mpr ⟨h.1,h.2.2.1⟩) hp h.2.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root311 hp hq h
  · exact root331 hp hq h
  · exact root337 hp hq h
  · exact root347 hp hq h
  · exact root349 hp hq h
  · exact root353 hp hq h
  · exact root359 hp hq h
  · exact root367 hp hq h
  · exact root373 hp hq h
  · exact root379 hp hq h
  · exact root383 hp hq h
  · exact root389 hp hq h
  · exact root397 hp hq h
  · exact root401 hp hq h
  · exact root409 hp hq h

private lemma start_pair {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (h : Pair p q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : Cov 1360 (315*p^a*q^b) := by
  have hc := root_pair_cases hp hq h
  unfold Pair at h
  have hl : 311 ≤ p := by omega
  have hpr : p < q := by omega
  have hu : q ≤ 479 := by omega
  have hg : q ≤ 317 ∨ 331 ≤ q := by
    by_cases hh : q ≤ 317
    · exact .inl hh
    exact .inr (prime_gap hq (a := 318) (by omega) (by decide +kernel))
  have hnp : ¬ p ∣ 315 * q := no_prod hp (not315 hp (by omega)) (by
    intro hd; have := (Nat.dvd_prime hq).mp hd; omega)
  have hnq : ¬ q ∣ 315 * p^a := no_prod hq (not315 hq (by omega)) (not_dvd_pow hq hp (by omega))
  rw [mul_right_comm] at hc
  have hmin : 30000000 ≤ 315*q*p := le_trans (by decide : 30000000 ≤ 315*311*311)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : 311 ≤ q)) hl)
  have hq0 := hq.pos
  have hp0 := repeat_prime (u := 1360) (m := 315*q) (w := 1) hp (by omega) (by positivity) hnp
    (dvd_refl _) (pair_res hq hl (by omega) (by omega) hu (by omega) (by omega)) (dvd_mul_of_dvd_left (by decide) _)
    (dvd_mul_of_dvd_left (dvd_mul_right 315 q) _) (by rw [pow_one]; omega)
    (by rw [pow_one]; exact hc) a ha
  rw [mul_right_comm] at hp0
  have hmin' : 30000000 ≤ 315*p^a*q := by
    rw [mul_right_comm]; exact hmin.trans (Nat.mul_le_mul_left _ (pow_ge_self hp.pos ha))
  exact repeat_prime (u := 1360) (m := 315*p^a) (w := 1) hq (by omega) (by positivity) hnq
    (Nat.mul_dvd_mul_left 315 (dvd_pow_self p (by omega : a ≠ 0))) (pair_res hp (by omega) hu hl (by omega) (by omega) (by omega))
    (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (dvd_mul_right 315 _) _)
    (by rw [pow_one]; omega) (by rw [pow_one]; exact hp0) b hb

set_option maxHeartbeats 2000000 in
private lemma close_pair {r x y z c i j k : ℕ} (hr : r.Prime) (hx : x.Prime) (hy : y.Prime)
    (hz : z.Prime) (hr0 : r = 311 ∨ 319 ≤ r) (hrx : r+2 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z)
    (hc : 1 ≤ c) (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hm : 315*r^c*x^i*y^j*z^k < 10^21)
    (hw : (315 * r ^ c * x ^ i * y ^ j * z ^ k).Weird)
    (hcover : Pair r x → Cov 1360 (315*r^c*x^i)) : False := by
  have hl : 311 ≤ r := by omega
  have h313 : 313 ≤ x := by omega
  have h331 : r = 311 ∨ 331 ≤ r := hr0.imp_right fun he => prime_gap hr he (by decide +kernel)
  have hrhi : r ≤ 418 := by
    by_contra! h
    exact upper_ratio hr hx hy hz (by omega) (by omega) (by omega) (by omega) hw
      (by decide : 2 ≤ 419) (by decide : 2 ≤ 419) (by decide : 2 ≤ 419) (by decide : 2 ≤ 419)
      (by omega) (by omega) (by omega) (by omega) (by decide)
  have hxhi : x ≤ 473 := by
    by_contra! h
    exact upper_ratio hr hx hy hz (by omega) (by omega) (by omega) (by omega) hw
      (by decide : 2 ≤ 311) (by decide : 2 ≤ 474) (by decide : 2 ≤ 474) (by decide : 2 ≤ 474)
      hl (by omega) (by omega) (by omega) (by decide)
  have hpair : Pair r x := by
    refine ⟨hl,h331,hrhi,hrx,hxhi,?_⟩
    by_contra! h
    refine upper_ratio hr hx hy hz (by omega) (by omega) (by omega) (by omega) hw
      (by omega : 2 ≤ r) (by omega : 2 ≤ x) (by omega : 2 ≤ x) (by omega : 2 ≤ x)
      le_rfl le_rfl (by omega) (by omega) ?_
    calc
      _ = 624*r*x^3 := by ring
      _ ≤ 630*(r-1)*(x-1)^3 := h
      _ = _ := by ring
  have hyhi : y ≤ 635 := by
    by_contra! h
    exact upper_ratio hr hx hy hz (by omega) (by omega) (by omega) (by omega) hw
      (by decide : 2 ≤ 311) (by decide : 2 ≤ 313) (by decide : 2 ≤ 636) (by decide : 2 ≤ 636)
      hl h313 (by omega) (by omega) (by decide)
  have hyhi' (h : 331 ≤ r) : y ≤ 560 := by
    have hx337 : 337 ≤ x := prime_gap hx (a := 333) (by omega) (by decide +kernel)
    by_contra! hh
    exact upper_ratio hr hx hy hz (by omega) (by omega) (by omega) (by omega) hw
      (by decide : 2 ≤ 331) (by decide : 2 ≤ 337) (by decide : 2 ≤ 561) (by decide : 2 ≤ 561)
      h hx337 (by omega) (by omega) (by decide)
  have hz615 (h1 : r = 373) (h2 : x = 379) (h3 : y = 383) : z < 615 := by
    by_contra! h
    exact upper_ratio hr hx hy hz (by omega) (by omega) (by omega) (by omega) hw
      (by decide : 2 ≤ 373) (by decide : 2 ≤ 379) (by decide : 2 ≤ 383) (by decide : 2 ≤ 615)
      (by omega) (by omega) (by omega) h (by decide)
  let A : ℕ := 315
  let B := A * r ^ c
  let C := B * x ^ i
  let D := C * y ^ j
  let N := D * z ^ k
  change N.Weird at hw
  have dA : 315 ∣ A := dvd_refl _
  have mA : 315 ≤ A := le_rfl
  have lr := pow_ge_self hr.pos hc
  have lx := pow_ge_self hx.pos hi
  have ly := pow_ge_self hy.pos hj
  have lz := pow_ge_self hz.pos hk
  have lb : A * r ≤ B := Nat.mul_le_mul_left _ lr
  have lc : B * x ≤ C := Nat.mul_le_mul_left _ lx
  have ld : C * y ≤ D := Nat.mul_le_mul_left _ ly
  have ln : D * z ≤ N := Nat.mul_le_mul_left _ lz
  have gB : A < B := lt_of_lt_of_le (show A < A * r by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < r) (by omega : 0 < A)) lb
  have gC : B < C := lt_of_lt_of_le (show B < B * x by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < x) (by omega : 0 < B)) lc
  have gD : C < D := lt_of_lt_of_le (show C < C * y by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < y) (by omega : 0 < C)) ld
  have gN : D < N := lt_of_lt_of_le (show D < D * z by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < z) (by omega : 0 < D)) ln
  have dB : 315 ∣ B := dvd_mul_of_dvd_left dA _
  have dC : 315 ∣ C := dvd_mul_of_dvd_left dB _
  have dD : 315 ∣ D := dvd_mul_of_dvd_left dC _
  have dN : 315 ∣ N := dvd_mul_of_dvd_left dD _
  have nr := not315 hr (by omega)
  have nx : ¬ x ∣ B := no_prod hx (not315 hx (by omega)) (not_dvd_pow hx hr (by omega))
  have ny : ¬ y ∣ C := no_prod hy (no_prod hy (not315 hy (by omega)) (not_dvd_pow hy hr (by omega))) (not_dvd_pow hy hx (by omega))
  have nz : ¬ z ∣ D := no_prod hz (no_prod hz (no_prod hz (not315 hz (by omega)) (not_dvd_pow hz hr (by omega))) (not_dvd_pow hz hx (by omega))) (not_dvd_pow hz hy (by omega))
  have hmin : 30000000 ≤ C :=
    le_trans (by decide : 30000000 ≤ 315*311*313)
      (Nat.mul_le_mul ((Nat.mul_le_mul_left _ hl).trans lb) (h313.trans lx))
  have hsig : (∑ d ∈ N.divisors, d) = 624 * sigmaPE r c * sigmaPE x i * sigmaPE y j * sigmaPE z k := by
    change (∑ d ∈ (315 * r ^ c * x ^ i * y ^ j * z ^ k).divisors, d) = _
    rw [sig_mul_pow hz nz, sig_mul_pow hy ny, sig_mul_pow hx nx, sig_mul_pow hr nr, sigma315]
  have hfinal : 2000*z+100000 ≤ D := last_bound hr hx hy hz hl hrx hxy hyz hc hi hj hk hw hm hsig
  have cC : Cov 1360 C := hcover hpair
  have cD : Cov 1360 D := high_lift hy (by omega) ny dC (by omega) cC
  have cN : Cov 1360 N := high_lift hz (by omega) nz dD hfinal cD
  have hodd : Odd N := by
    exact ((((by decide : Odd 315).mul ((hr.odd_of_ne_two (by omega)).pow)).mul
      ((hx.odd_of_ne_two (by omega)).pow)).mul ((hy.odd_of_ne_two (by omega)).pow)).mul
      ((hz.odd_of_ne_two (by omega)).pow)
  refine hw.2 (gap315 dN (by omega) ?_ ?_ hodd hw.1 cN ?_)
  · rw [hsig]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 624 _) _) _) _
  · have h13 : Nat.Prime 13 := by decide
    exact no_prod h13 (no_prod h13 (no_prod h13 (no_prod h13 (by decide : ¬ 13 ∣ 315)
      (not_dvd_pow h13 hr (by omega))) (not_dvd_pow h13 hx (by omega))) (not_dvd_pow h13 hy (by omega))) (not_dvd_pow h13 hz (by omega))

  intro t ht ht1 ht2 ht6
  have hdR : 315*r ∣ N := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 315 (dvd_pow_self r (by omega : c ≠ 0))) _) _) _
  have hdX : x ∣ N := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self x (by omega : i ≠ 0)) _) _) _
  have hdY : 315*y ∣ N := dvd_mul_of_dvd_left (Nat.mul_dvd_mul dC (dvd_pow_self y (by omega : j ≠ 0))) _
  have hdZ : z ∣ N := dvd_mul_of_dvd_right (dvd_pow_self z (by omega : k ≠ 0)) _
  refine translated dN (by omega) h331 hrx hxy hyz hr hx hy hz hdR hdX hdY hdZ
    (small_shifts hr hx hy h331 hrhi hrx hxy hyz hyhi' hz615 ht1 ht2 ht6 ?_)
  intro hr349 hy359 ht666
  subst r y
  apply no666 (q := x) (z := z) (by omega) (by omega) hc hi hj hk hm
  rw [← hsig]
  change _ = 2*N+666
  omega

end Seed311

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H1_R1_H2_R1.H2 := by
  constructor
  · intro xs ys ⟨hxs,hys,hlen⟩ _
    rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, a⟩, xs1, h3, hxs1, rfl⟩
    rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5, b⟩, xs2, h5, hxs2, rfl⟩
    rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7, c⟩, xs3, h7, hxs3, rfl⟩
    rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p, e⟩, xs4, he, hxs4, rfl⟩
    rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
    rcases h3 with ⟨_,rfl,_,ha⟩
    rcases h5 with ⟨_,rfl,_,hb⟩
    rcases h7 with ⟨_,rfl,_,hc⟩
    rcases he with ⟨hp,rfl,he1,_⟩
    have hea : a = 2 := (ha rfl).symm
    have heb : b = 1 := (hb rfl).symm
    have hec : c = 1 := (hc rfl).symm
    subst a b c
    rcases ys with _ | ⟨⟨x,i⟩, _ | ⟨⟨y,j⟩, _ | ⟨⟨z,k⟩, _ | _⟩⟩⟩ <;> simp at hlen
    simp only [List.foldr] at hys
    rcases hys with ⟨hl,_,hx,_,hi,hxy,_,hy,_,hj,hyz,_,hz,_,hk,_⟩
    intro n hm hw _
    have hne : n = 315 * 311^e * x^i * y^j * z^k := by
      dsimp only [n]; simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil]; ring
    rw [hne] at hm hw
    exact Seed311.close_pair hp hx hy hz (.inl rfl) hl hxy hyz he1 hi hj hk hm hw
      (fun h => Seed311.start_pair hp hx h he1 hi)
  · intro xs ys ⟨hxs,hys,hlen⟩ _
    rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3, a⟩, xs1, h3, hxs1, rfl⟩
    rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5, b⟩, xs2, h5, hxs2, rfl⟩
    rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7, c⟩, xs3, h7, hxs3, rfl⟩
    rcases List.forall₂_nil_left_iff.mp hxs3 with rfl
    rcases h3 with ⟨_,rfl,_,ha⟩
    rcases h5 with ⟨_,rfl,_,hb⟩
    rcases h7 with ⟨_,rfl,_,hc⟩
    have hea : a = 2 := (ha rfl).symm
    have heb : b = 1 := (hb rfl).symm
    have hec : c = 1 := (hc rfl).symm
    subst a b c
    rcases ys with _ | ⟨⟨p,e⟩, _ | ⟨⟨x,i⟩, _ | ⟨⟨y,j⟩, _ | ⟨⟨z,k⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
    simp only [List.foldr] at hys
    rcases hys with ⟨hp319,_,hp,_,he1,hl,_,hx,_,hi,hxy,_,hy,_,hj,hyz,_,hz,_,hk,_⟩
    intro n hm hw _
    have hne : n = 315 * p^e * x^i * y^j * z^k := by
      dsimp only [n]; simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,
        List.prod_cons,List.prod_nil]; ring
    rw [hne] at hm hw
    exact Seed311.close_pair hp hx hy hz (.inr hp319) hl hxy hyz he1 hi hj hk hm hw
      (fun h => Seed311.start_pair hp hx h he1 hi)
