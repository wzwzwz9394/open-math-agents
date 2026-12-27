import OMAReductions.R_oeis_a007504_R1_H3_R1
import Mathlib

namespace OMA.R_oeis_a007504_R1_H3_R1.H1Cert

open OMA.S_oeis_a007504 (a)
open OMA.R_oeis_a007504_R1_H3_R1 (extend)

private abbrev G (q : ℕ) : Prop :=
  0 < q ∧ ∀ d ∈ q.divisors, d ≤ 1 + ∑ e ∈ q.divisors.filter (fun e => e < d), e

private abbrev σ (q : ℕ) : ℕ := ∑ e ∈ q.divisors, e

private theorem G_one : G 1 := by
  refine ⟨by norm_num, ?_⟩
  intro d hd
  simp only [Nat.divisors_one, Finset.mem_singleton] at hd
  subst hd
  simp

private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + p * geomSum p n

private theorem geomSum_eq_sum (p n : ℕ) :
    geomSum p n = ∑ i ∈ Finset.range n, p ^ i := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
    rw [geomSum, ih, Finset.sum_range_succ', pow_zero, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']

private theorem sigma_prime_pow (p e : ℕ) (hp : p.Prime) :
    σ (p ^ e) = geomSum p (e + 1) := by
  rw [geomSum_eq_sum, σ, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp

private theorem sigma_mul_coprime (x y : ℕ) (h : Nat.Coprime x y) :
    σ (x * y) = σ x * σ y := by
  rw [σ, σ, σ, h.sum_divisors_mul]

private theorem sigma_mono_dvd {x y : ℕ} (h : x ∣ y) (hy : y ≠ 0) : σ x ≤ σ y :=
  Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hy h)

private theorem G_extend_pow {b p : ℕ} (hb : G b) (hp : p.Prime)
    (hbound : p ≤ 1 + σ b) (e : ℕ) : G (b * p ^ e) := by
  induction e with
  | zero => simpa using hb
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    have hσ : σ b ≤ σ (b * p ^ e) :=
      sigma_mono_dvd ⟨p ^ e, rfl⟩ (Nat.mul_pos hb.1 (pow_pos hp.pos e)).ne'
    exact extend ih hp.pos (hbound.trans (Nat.add_le_add_left hσ 1))

private def trialDiv : ℕ → ℕ → ℕ → Bool
  | 0, p, d => decide (d * d > p)
  | fuel + 1, p, d =>
    if d * d > p then true
    else if p % d == 0 then false
    else trialDiv fuel p (d + 1)

private def isPrimeB (p : ℕ) : Bool := decide (2 ≤ p) && trialDiv p p 2

private theorem trialDiv_sound (fuel p d : ℕ) (hd : 2 ≤ d)
    (h : trialDiv fuel p d = true) : ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
  induction fuel generalizing d with
  | zero =>
    simp only [trialDiv, decide_eq_true_eq] at h
    intro k hk hksq
    have : d * d ≤ k * k := Nat.mul_le_mul hk hk
    omega
  | succ fuel ih =>
    simp only [trialDiv] at h
    by_cases hsq : d * d > p
    · intro k hk hksq
      have : d * d ≤ k * k := Nat.mul_le_mul hk hk
      omega
    · simp only [hsq, ↓reduceIte] at h
      by_cases hmod : (p % d == 0) = true
      · simp [hmod] at h
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte] at h
        intro k hk hksq hdiv
        by_cases hkd : k = d
        · subst hkd
          exact hmod (by simp [Nat.mod_eq_zero_of_dvd hdiv])
        · exact ih (d + 1) (by omega) h k (by omega) hksq hdiv

private theorem trialDiv_complete (fuel p d : ℕ) (hp : p.Prime) (hd : 2 ≤ d)
    (hfuel : p < d + fuel) : trialDiv fuel p d = true := by
  induction fuel generalizing d with
  | zero =>
    simp only [trialDiv, decide_eq_true_eq]
    have : d ≤ d * d := Nat.le_mul_self d
    omega
  | succ fuel ih =>
    simp only [trialDiv]
    by_cases hsq : d * d > p
    · simp [hsq]
    · simp only [hsq, ↓reduceIte]
      by_cases hmod : (p % d == 0) = true
      · simp only [beq_iff_eq] at hmod
        have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
        rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | heq
        · omega
        · subst heq
          have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hp.two_le
          omega
      · simp only [hmod, Bool.false_eq_true, ↓reduceIte]
        exact ih (d + 1) (by omega) (by omega)

private theorem isPrimeB_sound (p : ℕ) (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  have hno := trialDiv_sound p p 2 le_rfl h.2
  by_contra hnp
  have hmf_ge : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmf_sq : p.minFac * p.minFac ≤ p := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  exact hno p.minFac hmf_ge hmf_sq (Nat.minFac_dvd p)

private theorem isPrimeB_complete (p : ℕ) (hp : p.Prime) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, trialDiv_complete p p 2 hp le_rfl (by omega)⟩

private def prodFacs : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * prodFacs rest

private def sigFacs : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => geomSum p (e + 1) * sigFacs rest

private def checkFacs : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | cur, sig, (p, e) :: rest =>
    isPrimeB p && decide (p ≤ 1 + sig) && (cur.gcd p == 1) &&
    checkFacs (cur * p ^ e) (sig * geomSum p (e + 1)) rest

private theorem checkFacs_sound (cur sig : ℕ) (facs : List (ℕ × ℕ))
    (hcur : G cur) (hsig : σ cur = sig)
    (hc : checkFacs cur sig facs = true) :
    G (cur * prodFacs facs) ∧ σ (cur * prodFacs facs) = sig * sigFacs facs := by
  induction facs generalizing cur sig with
  | nil => simp only [prodFacs, sigFacs, mul_one]; exact ⟨hcur, hsig⟩
  | cons hd rest ih =>
    obtain ⟨p, e⟩ := hd
    simp only [checkFacs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨hpB, hle⟩, hgcd⟩, hrest⟩ := hc
    have hp : p.Prime := isPrimeB_sound p hpB
    have hG' : G (cur * p ^ e) := G_extend_pow hcur hp (hsig.symm ▸ hle) e
    have hcop : Nat.Coprime cur (p ^ e) := Nat.Coprime.pow_right e hgcd
    have hσ' : σ (cur * p ^ e) = sig * geomSum p (e + 1) := by
      rw [sigma_mul_coprime _ _ hcop, hsig, sigma_prime_pow p e hp]
    have hres := ih (cur * p ^ e) (sig * geomSum p (e + 1)) hG' hσ' hrest
    simpa [prodFacs, sigFacs, mul_assoc] using hres

private def checkPract (b sig : ℕ) (facs : List (ℕ × ℕ)) : Bool :=
  (prodFacs facs == b) && (sigFacs facs == sig) && checkFacs 1 1 facs

private theorem checkPract_sound {b sig : ℕ} {facs : List (ℕ × ℕ)}
    (h : checkPract b sig facs = true) : G b ∧ σ b = sig := by
  simp only [checkPract, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hb, hs⟩, hc⟩ := h
  have hres := checkFacs_sound 1 1 facs G_one (by simp [σ]) hc
  simpa [hb, hs] using hres

private def peelPow : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, _, e => (e, x)
  | fuel + 1, x, p, e =>
    if x % p == 0 then peelPow fuel (x / p) p (e + 1) else (e, x)

private def smoothFacs (b : ℕ) : List (ℕ × ℕ) :=
  let (e2, x) := peelPow 20 b 2 0
  let (e3, x) := peelPow 15 x 3 0
  let (e5, x) := peelPow 10 x 5 0
  let (e7, x) := peelPow 8 x 7 0
  let (e11, x) := peelPow 6 x 11 0
  let (e13, _) := peelPow 6 x 13 0
  [(2, e2), (3, e3), (5, e5), (7, e7), (11, e11), (13, e13)]

private def checkSmooth (b sig : ℕ) : Bool := checkPract b sig (smoothFacs b)

private theorem checkSmooth_sound {b sig : ℕ} (h : checkSmooth b sig = true) :
    G b ∧ σ b = sig := checkPract_sound h

private def undelta : ℕ → List ℕ → List ℕ
  | _, [] => []
  | cur, d :: rest => let v := cur + d; v :: undelta v rest

private def primeDeltas : List ℕ :=
[2,1,2,2,4,2,4,2,4,6,2,6,4,2,4,6,6,2,6,4,2,6,4,6,8,4,2,4,2,4,14,4,6,2,10,2,6,6,4,6,6,2,10,2,4,2,12,12,
4,2,4,6,2,10,6,6,6,2,6,4,2,10,14,4,2,4,14,6,10,2,4,6,8,6,6,4,6,8,4,8,10,2,10,2,6,4,6,8,4,2,4,12,8,4,8,4,
6,12,2,18,6,10,6,6,2,6,10,6,6,2,6,6,4,2,12,10,2,4,6,6,2,12,4,6,8,10,8,10,8,6,6,4,8,6,4,8,4,14,10,12,2,10,2,4,
2,10,14,4,2,4,14,4,2,4,20,4,8,10,8,4,6,6,14,4,6,6,8,6,12,4,6,2,10,2,6,10,2,10,2,6,18,4,2,4,6,6,8,6,6,22,2,10,
8,10,6,6,8,12,4,6,6,2,6,12,10,18,2,4,6,2,6,4,2,4,12,2,6,34,6,6,8,18,10,14,4,2,4,6,8,4,2,6,12,10,2,4,2,4,6,12,
12,8,12,6,4,6,8,4,8,4,14,4,6,2,4,6,2,6,10,20,6,4,2,24,4,2,10,12,2,10,8,6,6,6,18,6,4,2,12,10,12,8,16,14,6,4,2,4,
2,10,12,6,6,18,2,16,2,22,6,8,6,4,2,4,8,6,10,2,10,14,10,6,12,2,4,2,10,12,2,16,2,6,4,2,10,8,18,24,4,6,8,16,2,4,8,16,
2,4,8,6,6,4,12,2,22,6,2,6,4,6,14,6,4,2,6,4,6,12,6,6,14,4,6,12,8,6,4,26,18,10,8,4,6,2,6,22,12,2,16,8,4,12,14,10,
2,4,8,6,6,4,2,4,6,8,4,2,6,10,2,10,8,4,14,10,12,2,6,4,2,16,14,4,6,8,6,4,18,8,10,6,6,8,10,12,14,4,6,6,2,28,2,10,
8,4,14,4,8,12,6,12,4,6,20,10,2,16,26,4,2,12,6,4,12,6,8,4,8,22,2,4,2,12,28,2,6,6,6,4,6,2,12,4,12,2,10,2,16,2,16,6,
20,16,8,4,2,4,2,22,8,12,6,10,2,4,6,2,6,10,2,12,10,2,10,14,6,4,6,8,6,6,16,12,2,4,14,6,4,8,10,8,6,6,22,6,2,10,14,4,
6,18,2,10,14,4,2,10,14,4,8,18,4,6,2,4,6,2,12,4,20,22,12,2,4,6,6,2,6,22,2,6,16,6,12,2,6,12,16,2,4,6,14,4,2,18,24,10,
6,2,10,2,10,2,10,6,2,10,2,10,6,8,30,10,2,10,8,6,10,18,6,12,12,2,18,6,4,6,6,18,2,10,14,6,4,2,4,24,2,12,6,16,8,6,6,18,
16,2,4,6,2,6,6,10,6,12,12,18,2,6,4,18,8,24,4,2,4,6,2,12,4,14,30,10,6,12,14,6,10,12,2,4,6,8,6,10,2,4,14,6,6,4,6,2,
10,2,16,12,8,18,4,6,12,2,6,6,6,28,6,14,4,8,10,8,12,18,4,2,4,24,12,6,2,16,6,6,14,10,14,4,30,6,6,6,8,6,4,2,12,6,4,2,
6,22,6,2,4,18,2,4,12,2,6,4,26,6,6,4,8,10,32,16,2,6,4,2,4,2,10,14,6,4,8,10,6,20,4,2,6,30,4,8,10,6,6,8,6,12,4,6,
2,6,4,6,2,10,2,16,6,20,4,12,14,28,6,20,4,18,8,6,4,6,14,6,6,10,2,10,12,8,10,2,10,8,12,10,24,2,4,8,6,4,8,18,10,6,6,2,
6,10,12,2,10,6,6,6,8,6,10,6,2,6,6,6,10,8,24,6,22,2,18,4,8,10,30,8,18,4,2,10,6,2,6,4,18,8,12,18,16,6,2,12,6,10,2,10,
2,6,10,14,4,24,2,16,2,10,2,10,20,4,2,4,8,16,6,6,2,12,16,8,4,6,30,2,10,2,6,4,6,6,8,6,4,12,6,8,12,4,14,12,10,24,6,12,
6,2,22,8,18,10,6,14,4,2,6,10,8,6,4,6,30,14,10,2,12,10,2,16,2,18,24,18,6,16,18,6,2,18,4,6,2,10,8,10,6,6,8,4,6,2,10,2,
12,4,6,6,2,12,4,14,18,4,6,20,4,8,6,4,8,4,14,6,4,14,12,4,2,30,4,24,6,6,12,12,14,6,4,2,4,18,6,12,8,6,4,12,2,12,30,16,
2,6,22,14,6,10,12,6,2,4,8,10,6,6,24,14]

private def primeList : List ℕ := undelta 0 primeDeltas

private def prefixSums : ℕ → List ℕ → List ℕ
  | cur, [] => [cur]
  | cur, p :: rest => cur :: prefixSums (cur + p) rest

private def aList : List ℕ := prefixSums 0 primeList

private def allCompositeB : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => decide (hi ≤ lo)
  | fuel + 1, lo, hi => if hi ≤ lo then true else !isPrimeB lo && allCompositeB fuel (lo + 1) hi

private theorem allCompositeB_sound (fuel lo hi : ℕ) (h : allCompositeB fuel lo hi = true) :
    ∀ x, lo ≤ x → x < hi → ¬ x.Prime := by
  induction fuel generalizing lo with
  | zero =>
    simp only [allCompositeB, decide_eq_true_eq] at h
    intro x hx1 hx2; omega
  | succ fuel ih =>
    simp only [allCompositeB] at h
    by_cases hle : hi ≤ lo
    · intro x hx1 hx2; omega
    · simp only [hle, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
      intro x hx1 hx2
      by_cases hxeq : x = lo
      · subst hxeq
        intro hp
        rw [isPrimeB_complete x hp] at h
        exact Bool.false_ne_true h.1.symm
      · exact ih (lo + 1) h.2 x (by omega) hx2

private def checkPrimeSeq : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, p :: rest => decide (prev < p) && isPrimeB p && allCompositeB (p - prev) (prev + 1) p && checkPrimeSeq p rest

private theorem checkPrimeSeq_sound (prev : ℕ) (ps : List ℕ) (i0 : ℕ)
    (hprev : (prev = 0 ∧ i0 = 0) ∨ (i0 > 0 ∧ Nat.nth Nat.Prime (i0 - 1) = prev))
    (hc : checkPrimeSeq prev ps = true) :
    ∀ j, j < ps.length → Nat.nth Nat.Prime (i0 + j) = ps.getD j 0 := by
  induction ps generalizing prev i0 with
  | nil => intro j hj; simp at hj
  | cons p rest ih =>
    simp only [checkPrimeSeq, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hlt, hpB⟩, hcomp⟩, hrest⟩ := hc
    have hp : p.Prime := isPrimeB_sound p hpB
    have hno : ∀ x, prev < x → x < p → ¬ x.Prime := fun x hx1 hx2 =>
      allCompositeB_sound (p - prev) (prev + 1) p hcomp x (by omega) hx2
    have hnth : Nat.nth Nat.Prime i0 = p := by
      rcases hprev with ⟨rfl, rfl⟩ | ⟨hi0, hlast⟩
      · have h2 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
        rw [h2]
        by_contra hne
        have hle : 2 ≤ p := hp.two_le
        exact hno 2 (by omega) (lt_of_le_of_ne hle hne) Nat.prime_two
      · have hgt : prev < Nat.nth Nat.Prime i0 := by
          rw [← hlast]
          exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
        have hle : Nat.nth Nat.Prime i0 ≤ p := by
          by_contra hgtp
          have hlt2 : Nat.count Nat.Prime p < i0 := by
            by_contra hge
            have h1 : i0 ≤ Nat.count Nat.Prime p := not_lt.mp hge
            have h2 := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h1
            rw [Nat.nth_count hp] at h2
            exact absurd h2 (not_le.mpr (lt_of_not_ge hgtp))
          have h3 : p ≤ prev := by
            rw [← hlast, ← Nat.nth_count hp]
            exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
          omega
        by_contra hne
        exact hno (Nat.nth Nat.Prime i0) hgt (lt_of_le_of_ne hle hne) (Nat.prime_nth_prime i0)
    intro j hj
    cases j with
    | zero => simpa using hnth
    | succ j =>
      have hres := ih p (i0 + 1) (Or.inr ⟨by omega, by simpa using hnth⟩) hrest j (by simpa using hj)
      simpa [add_assoc, add_comm 1 j] using hres

private theorem undelta_len (cur : ℕ) (ds : List ℕ) : (undelta cur ds).length = ds.length := by
  induction ds generalizing cur with
  | nil => rfl
  | cons d rest ih => simp [undelta, ih]

private theorem prefixSums_len (cur : ℕ) (ps : List ℕ) : (prefixSums cur ps).length = ps.length + 1 := by
  induction ps generalizing cur with
  | nil => rfl
  | cons p rest ih => simp [prefixSums, ih]

set_option maxRecDepth 20000 in
private theorem primeDeltas_len : primeDeltas.length = 1024 := by decide

private theorem primeList_len : primeList.length = 1024 := by
  rw [primeList, undelta_len, primeDeltas_len]
private theorem aList_len : aList.length = 1025 := by
  rw [aList, prefixSums_len, primeList_len]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem primeList_valid : checkPrimeSeq 0 primeList = true := by
  decide

private theorem nth_prime_eq (i : ℕ) (hi : i < 1024) :
    Nat.nth Nat.Prime i = primeList.getD i 0 := by
  have h := checkPrimeSeq_sound 0 primeList 0 (Or.inl ⟨rfl, rfl⟩) primeList_valid i
  rw [primeList_len] at h
  simpa using h hi

private theorem sum_succ (m : ℕ) : a (m + 1) = a m + Nat.nth Nat.Prime m := by
  have h : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hn : m + 1 ∉ Finset.Icc 1 m := by simp
  unfold a
  rw [← Finset.Ico_insert_right (show 1 ≤ m + 1 by omega), h, Finset.sum_insert hn]
  simp [add_comm]

private theorem sum_mono : StrictMono a :=
  strictMono_nat_of_lt_succ fun m => by
    rw [sum_succ]; exact Nat.lt_add_of_pos_right (Nat.prime_nth_prime m).pos

private theorem prefixSums_getD (cur : ℕ) (ps : List ℕ) (k : ℕ) (hk : k < ps.length) :
    (prefixSums cur ps).getD (k + 1) 0 = (prefixSums cur ps).getD k 0 + ps.getD k 0 := by
  induction ps generalizing cur k with
  | nil => simp at hk
  | cons p rest ih =>
    cases k with
    | zero =>
      cases rest <;> simp [prefixSums]
    | succ k =>
      have hres := ih (cur + p) k (by simpa using hk)
      simpa [prefixSums] using hres

private theorem prefixSums_getD_zero (cur : ℕ) (ps : List ℕ) :
    (prefixSums cur ps).getD 0 0 = cur := by
  cases ps <;> simp [prefixSums]

private theorem a_eq_aList (k : ℕ) (hk : k ≤ 1024) : a k = aList.getD k 0 := by
  induction k with
  | zero =>
    rw [aList, prefixSums_getD_zero]
    simp [a]
  | succ k ih =>
    rw [sum_succ, ih (by omega), nth_prime_eq k (by omega)]
    exact (prefixSums_getD 0 primeList k (by rw [primeList_len]; omega)).symm

private inductive BTree
  | leaf (v : ℕ)
  | node (l r : BTree)

private def BTree.get : BTree → ℕ → ℕ → ℕ
  | .leaf v, _, _ => v
  | .node _ _, 0, _ => 0
  | .node l r, d + 1, i =>
    if i < (1 <<< d) then l.get d i else r.get d (i - (1 <<< d))

private def buildBTree : ℕ → List ℕ → ℕ → BTree
  | 0, xs, i => .leaf (xs.getD i 0)
  | d + 1, xs, i =>
    .node (buildBTree d xs i) (buildBTree d xs (i + (1 <<< d)))

private theorem buildBTree_get (d : ℕ) (xs : List ℕ) (i j : ℕ) (hj : j < 1 <<< d) :
    (buildBTree d xs i).get d j = xs.getD (i + j) 0 := by
  induction d generalizing i j with
  | zero =>
    have : j = 0 := by simp [Nat.shiftLeft_eq] at hj; omega
    subst this; simp [buildBTree, BTree.get]
  | succ d ih =>
    simp only [buildBTree, BTree.get]
    by_cases h : j < 1 <<< d
    · simp only [h, ↓reduceIte]; exact ih i j h
    · simp only [h, ↓reduceIte]
      have hpow : 1 <<< (d + 1) = 1 <<< d + 1 <<< d := by
        simp [Nat.shiftLeft_eq, pow_succ]; omega
      have hsub : j - 1 <<< d < 1 <<< d := by omega
      rw [ih (i + 1 <<< d) (j - 1 <<< d) hsub]
      congr 1; omega

private def aTree : BTree := buildBTree 10 aList 0

private theorem aTree_get (k : ℕ) (hk : k < 1024) : aTree.get 10 k = a k := by
  rw [aTree, buildBTree_get 10 aList 0 k (by simp [Nat.shiftLeft_eq]; omega)]
  simp [a_eq_aList k (by omega)]

private def geom (M b : ℕ) : ℕ := ((1 <<< M) - 1) / ((1 <<< b) - 1)

private def geomRec (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => (geomRec b q <<< b) ||| 1

private theorem testBit_one_eq (k : ℕ) : Nat.testBit 1 k = decide (k = 0) := by
  cases k with
  | zero => decide
  | succ k =>
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h1 : 1 < 2 ^ (k + 1) := Nat.one_lt_pow (Nat.succ_ne_zero k) (by norm_num)
    rw [Nat.div_eq_of_lt h1]
    simp

private theorem geomRec_mul (b q : ℕ) (hb : 0 < b) :
    geomRec b q * (2 ^ b - 1) = 2 ^ (b * q) - 1 := by
  induction q with
  | zero => simp [geomRec]
  | succ q ih =>
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (b * q) := Nat.one_le_two_pow
    have hshift : geomRec b q <<< b = geomRec b q * 2 ^ b := Nat.shiftLeft_eq _ _
    have hor : (geomRec b q * 2 ^ b) ||| 1 = geomRec b q * 2 ^ b + 1 := by
      have h2b : 2 ^ b = 2 * 2 ^ (b - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hb, pow_succ']
      have heven : (geomRec b q * 2 ^ b) % 2 = 0 := by
        rw [h2b, ← mul_assoc, mul_comm (geomRec b q) 2, mul_assoc]; exact Nat.mul_mod_right 2 _
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, testBit_one_eq]
      cases i with
      | zero =>
        rw [Nat.testBit_zero, Nat.testBit_zero]
        simp [heven, Nat.add_mod]
      | succ i =>
        simp only [Nat.succ_ne_zero, decide_false, Bool.or_false]
        rw [Nat.testBit_succ, Nat.testBit_succ]
        congr 1
        omega
    rw [geomRec, hshift, hor, add_mul, one_mul, mul_right_comm, ih, mul_add, mul_one]
    have h3 : 1 ≤ 2 ^ (b * q) * 2 ^ b := Nat.mul_pos (by omega) (by omega)
    rw [pow_add]
    zify [h1, h2, h3]
    ring

private theorem geom_eq_geomRec (M b : ℕ) (hb : 0 < b) (hdvd : b ∣ M) :
    geom M b = geomRec b (M / b) := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : b * q / b = q := Nat.mul_div_right q hb
  rw [hq, geom, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
  have hpos : 0 < 2 ^ b - 1 := by
    have : 1 < 2 ^ b := Nat.one_lt_pow hb.ne' (by norm_num)
    omega
  rw [← geomRec_mul b q hb, Nat.mul_div_cancel _ hpos]

private theorem testBit_geomRec (b q r : ℕ) (hb : 0 < b) (hr : r < b * q) :
    (geomRec b q).testBit r = decide (r % b = 0) := by
  induction q generalizing r with
  | zero => simp at hr
  | succ q ih =>
    rw [geomRec, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hlt : r < b
    · have h1 : ¬ b ≤ r := not_le.mpr hlt
      simp only [h1, decide_false, Bool.false_and, Bool.false_or]
      cases r with
      | zero => simp
      | succ r' =>
        have hne : (r' + 1) % b ≠ 0 := by rw [Nat.mod_eq_of_lt hlt]; omega
        simp [testBit_one_eq, hne]
    · have hge : b ≤ r := le_of_not_gt hlt
      have hpos : r ≠ 0 := by omega
      have hbit1 : Nat.testBit 1 r = false := by simp [testBit_one_eq, hpos]
      rw [hbit1, Bool.or_false]
      simp only [hge, decide_true, Bool.true_and]
      have hr' : r - b < b * q := by rw [mul_add, mul_one] at hr; omega
      rw [ih (r - b) hr']
      congr 1
      rw [Nat.mod_eq_sub_mod hge]

private theorem testBit_geom_shift (M b r0 r : ℕ) (hb : 0 < b) (hdvd : b ∣ M)
    (hr0 : r0 < b) (hr : r < M) (h : ((geom M b) <<< r0).testBit r = true) :
    r % b = r0 := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hge, htb⟩ := h
  rw [geom_eq_geomRec M b hb hdvd] at htb
  have hr' : r - r0 < b * (M / b) := by
    rw [Nat.mul_div_cancel' hdvd]; omega
  rw [testBit_geomRec b (M / b) (r - r0) hb hr', decide_eq_true_eq] at htb
  have h1 : (r - r0) + r0 = r := Nat.sub_add_cancel hge
  rw [← h1, Nat.add_mod, htb, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr0]

private def maskForKs (g b : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | cur, d :: rest, acc =>
    let k := cur + d
    maskForKs g b k rest (acc ||| (g <<< (aTree.get 10 k % b)))

private def buildMask (M : ℕ) : List (ℕ × ℕ × List ℕ) → ℕ
  | [] => 0
  | (b, _, kd) :: rest =>
    maskForKs (geom M b) b 0 kd (buildMask M rest)

private def checkKs (m_lo b sig n_lo n_hi : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | cur, d :: rest =>
    let k := cur + d
    let ak := aTree.get 10 k
    decide (1 ≤ k) && decide (k < m_lo) && decide (ak + 2 * b ≤ n_lo) &&
    decide (n_hi ≤ ak + b * (sig + 1) + 1) && checkKs m_lo b sig n_lo n_hi k rest

private def checkGroups (M m_lo n_lo n_hi : ℕ) : List (ℕ × ℕ × List ℕ) → Bool
  | [] => true
  | (b, sig, kd) :: rest =>
    decide (0 < b) && (M % b == 0) && checkSmooth b sig &&
    checkKs m_lo b sig n_lo n_hi 0 kd && checkGroups M m_lo n_lo n_hi rest

private theorem maskForKs_sound (M b sig m_lo n_lo n_hi n : ℕ) (cur : ℕ) (kd : List ℕ) (acc : ℕ)
    (hMpos : 0 < M) (hm_le : m_lo ≤ 1024) (hb : 0 < b) (hdvd : b ∣ M) (hG : G b) (hσ : σ b = sig)
    (hn_lo : n_lo ≤ n) (hn_hi : n < n_hi)
    (hks : checkKs m_lo b sig n_lo n_hi cur kd = true)
    (hbit : (maskForKs (geom M b) b cur kd acc).testBit (n % M) = true) :
    acc.testBit (n % M) = true ∨
    ∃ k t : ℕ, 1 ≤ k ∧ k < m_lo ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b := by
  induction kd generalizing cur acc with
  | nil => exact Or.inl hbit
  | cons d rest ih =>
    simp only [checkKs, Bool.and_eq_true, decide_eq_true_eq] at hks
    obtain ⟨⟨⟨⟨hk1, hk2⟩, hlo⟩, hhi⟩, hrest⟩ := hks
    have hres := ih (cur + d) (acc ||| (geom M b <<< (aTree.get 10 (cur + d) % b))) hrest hbit
    rcases hres with hor | hex
    · rw [Nat.testBit_or, Bool.or_eq_true] at hor
      rcases hor with ha | hg
      · exact Or.inl ha
      · right
        have hmod := testBit_geom_shift M b (aTree.get 10 (cur + d) % b) (n % M) hb hdvd
          (Nat.mod_lt _ hb) (Nat.mod_lt _ hMpos) hg
        rw [Nat.mod_mod_of_dvd _ hdvd] at hmod
        have hak : aTree.get 10 (cur + d) = a (cur + d) := aTree_get _ (by omega)
        rw [hak] at hmod hlo hhi
        have hsub_mod : (n - a (cur + d)) % b = 0 := by
          have hle : a (cur + d) ≤ n := by omega
          have heq : (n - a (cur + d)) + a (cur + d) = n := Nat.sub_add_cancel hle
          have hadd := Nat.add_mod (n - a (cur + d)) (a (cur + d)) b
          rw [heq, hmod] at hadd
          set r1 := (n - a (cur + d)) % b
          set r2 := a (cur + d) % b
          have hlt1 : r1 < b := Nat.mod_lt _ hb
          have hlt2 : r2 < b := Nat.mod_lt _ hb
          have hsum_lt : r1 + r2 < 2 * b := by omega
          by_cases hc : r1 + r2 < b
          · rw [Nat.mod_eq_of_lt hc] at hadd; omega
          · have : (r1 + r2) % b = r1 + r2 - b := by
              have := Nat.mod_eq_sub_mod (show b ≤ r1 + r2 by omega)
              rw [this, Nat.mod_eq_of_lt (by omega)]
            rw [this] at hadd; omega
        have hdvd_sub : b ∣ n - a (cur + d) := Nat.dvd_of_mod_eq_zero hsub_mod
        refine ⟨cur + d, (n - a (cur + d)) / b, hk1, hk2, (Nat.mul_div_cancel' hdvd_sub).symm, hG, ?_, ?_⟩
        · have : b * 2 ≤ n - a (cur + d) := by omega
          exact (Nat.le_div_iff_mul_le hb).mpr (by rw [mul_comm]; exact this)
        · rw [hσ]
          have : n - a (cur + d) ≤ b * (1 + sig) := by rw [add_comm 1 sig]; omega
          have hmul : (n - a (cur + d)) / b * b = n - a (cur + d) := by
            rw [mul_comm]; exact Nat.mul_div_cancel' hdvd_sub
          have : (n - a (cur + d)) / b * b ≤ (1 + sig) * b := by rw [hmul, mul_comm]; exact this
          exact Nat.le_of_mul_le_mul_right this hb
    · exact Or.inr hex

private theorem buildMask_sound (M m_lo n_lo n_hi n : ℕ) (groups : List (ℕ × ℕ × List ℕ))
    (hMpos : 0 < M) (hm_le : m_lo ≤ 1024)
    (hok : checkGroups M m_lo n_lo n_hi groups = true)
    (hn_lo : n_lo ≤ n) (hn_hi : n < n_hi)
    (hbit : (buildMask M groups).testBit (n % M) = true) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m_lo ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b := by
  induction groups with
  | nil => simp [buildMask] at hbit
  | cons hd rest ih =>
    obtain ⟨b, sig, kd⟩ := hd
    simp only [checkGroups, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hb, hmod⟩, hsm⟩, hks⟩, hrest⟩ := hok
    have ⟨hG, hσ⟩ := checkSmooth_sound hsm
    have hdvd : b ∣ M := Nat.dvd_of_mod_eq_zero hmod
    rcases maskForKs_sound M b sig m_lo n_lo n_hi n 0 kd (buildMask M rest) hMpos hm_le hb hdvd hG hσ hn_lo hn_hi hks hbit with hacc | ⟨k, t, hk1, hk2, heq, hGb, ht1, ht2⟩
    · exact ih hrest hacc
    · exact ⟨k, b, t, hk1, hk2, heq, hGb, ht1, ht2⟩

private def maskOfDeltas : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => acc
  | cur, d :: rest, acc => let r := cur + d; maskOfDeltas r rest (acc ||| (1 <<< r))

private theorem maskOfDeltas_sound (cur : ℕ) (ds : List ℕ) (acc r : ℕ)
    (h : (maskOfDeltas cur ds acc).testBit r = true) :
    acc.testBit r = true ∨ r ∈ undelta cur ds := by
  induction ds generalizing cur acc with
  | nil => exact Or.inl h
  | cons d rest ih =>
    rcases ih (cur + d) (acc ||| (1 <<< (cur + d))) h with hor | hmem
    · rw [Nat.testBit_or, Bool.or_eq_true] at hor
      rcases hor with ha | h1
      · exact Or.inl ha
      · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
        have hpos : r - (cur + d) = 0 := by
          by_contra hne; simp [testBit_one_eq, hne] at h1
        exact Or.inr (by simp [undelta]; left; omega)
    · exact Or.inr (by simp [undelta]; right; exact hmem)

private def checkOneSurv (n : ℕ) (w : ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  let (wn, k, b, sig, t, facs) := w
  (wn == n) && decide (1 ≤ k) && decide (k < 1023) && decide (aTree.get 10 (k + 1) ≤ n) &&
  (n - aTree.get 10 k == b * t) && decide (2 ≤ t) && decide (t ≤ 1 + sig) && checkPract b sig facs

private def checkSurvsList (survs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ))) : Bool :=
  survs.all fun w => checkOneSurv w.1 w

private theorem checkSurvsList_sound (survs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)))
    (h : checkSurvsList survs = true) (m n : ℕ) (_hm : m < 1024) (hn : n < a (m + 1))
    (hmem : (survs.any fun w => w.1 == n) = true) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b := by
  rw [List.any_eq_true] at hmem
  obtain ⟨⟨wn, k, b, sig, t, facs⟩, hwin, hweq⟩ := hmem
  simp only [beq_iff_eq] at hweq
  subst hweq
  rw [checkSurvsList, List.all_eq_true] at h
  have hc := h _ hwin
  simp only [checkOneSurv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hk1⟩, hklt⟩, hak1⟩, hbt⟩, ht1⟩, ht2⟩, hp⟩ := hc
  have ⟨hG, hσ⟩ := checkPract_sound hp
  have hkm : k < m := by
    have hk1_lt : k + 1 < 1024 := by omega
    rw [aTree_get (k + 1) hk1_lt] at hak1
    have : a (k + 1) < a (m + 1) := lt_of_le_of_lt hak1 hn
    have := sum_mono.lt_iff_lt.mp this
    omega
  rw [aTree_get k (by omega)] at hbt
  exact ⟨k, b, t, hk1, hkm, hbt, hG, ht1, hσ.symm ▸ ht2⟩

private def checkRangeQ (fuel n_lo n_hi M1 M2 M3 M4 mask2 mask3 mask4 : ℕ)
    (survs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ))) (n : ℕ) : Bool :=
  match fuel with
  | 0 => decide (n_hi ≤ n)
  | fuel + 1 =>
    if n_hi ≤ n then true
    else
      (mask2.testBit (n % M2) || mask3.testBit (n % M3) || mask4.testBit (n % M4) ||
       survs.any (fun w => w.1 == n)) &&
      checkRangeQ fuel n_lo n_hi M1 M2 M3 M4 mask2 mask3 mask4 survs (n + M1)

private theorem checkRangeQ_sound (fuel n_lo n_hi M1 M2 M3 M4 mask2 mask3 mask4 : ℕ)
    (hM1 : 0 < M1) (survs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ))) (n0 n : ℕ)
    (hc : checkRangeQ fuel n_lo n_hi M1 M2 M3 M4 mask2 mask3 mask4 survs n0 = true)
    (hge : n0 ≤ n) (hlt : n < n_hi) (hmod : n % M1 = n0 % M1) :
    mask2.testBit (n % M2) = true ∨ mask3.testBit (n % M3) = true ∨
    mask4.testBit (n % M4) = true ∨ (survs.any (fun w => w.1 == n)) = true := by
  induction fuel generalizing n0 with
  | zero =>
    simp only [checkRangeQ, decide_eq_true_eq] at hc; omega
  | succ fuel ih =>
    simp only [checkRangeQ] at hc
    by_cases hhi : n_hi ≤ n0
    · omega
    · simp only [hhi, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hc
      by_cases heq : n = n0
      · subst heq; tauto
      · have hgt : n0 + M1 ≤ n := by
          have h1 : (n - n0) % M1 = 0 := by
            have hadd := Nat.add_mod (n - n0) n0 M1
            rw [Nat.sub_add_cancel hge, hmod] at hadd
            set r1 := (n - n0) % M1
            set r2 := n0 % M1
            have hlt1 : r1 < M1 := Nat.mod_lt _ hM1
            have hlt2 : r2 < M1 := Nat.mod_lt _ hM1
            by_cases hcb : r1 + r2 < M1
            · rw [Nat.mod_eq_of_lt hcb] at hadd; omega
            · have : (r1 + r2) % M1 = r1 + r2 - M1 := by
                have := Nat.mod_eq_sub_mod (show M1 ≤ r1 + r2 by omega)
                rw [this, Nat.mod_eq_of_lt (by omega)]
              rw [this] at hadd; omega
          have hd := Nat.dvd_of_mod_eq_zero h1
          have hpos : 0 < n - n0 := by omega
          have := Nat.le_of_dvd hpos hd
          omega
        have hmod' : n % M1 = (n0 + M1) % M1 := by rw [Nat.add_mod_right, hmod]
        exact ih (n0 + M1) hc.2 hgt hmod'

private def firstN (n_lo M1 r1 : ℕ) : ℕ :=
  if r1 ≥ n_lo then r1 else r1 + M1 * ((n_lo - r1 + M1 - 1) / M1)

private theorem firstN_spec (n_lo M1 r1 n : ℕ) (hM1 : 0 < M1) (hr1 : r1 < M1)
    (hn : n_lo ≤ n) (hmod : n % M1 = r1) :
    firstN n_lo M1 r1 ≤ n ∧ n % M1 = (firstN n_lo M1 r1) % M1 := by
  unfold firstN
  split
  · refine ⟨?_, by rw [hmod, Nat.mod_eq_of_lt hr1]⟩
    rw [← hmod]; exact Nat.mod_le n M1
  · rename_i hlt
    have hmod' : (r1 + M1 * ((n_lo - r1 + M1 - 1) / M1)) % M1 = r1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1]
    refine ⟨?_, by rw [hmod, hmod']⟩
    have hsub : n_lo - r1 ≤ n - r1 := by omega
    have hdiv : (n - r1) % M1 = 0 := by
      have hadd := Nat.add_mod (n - r1) r1 M1
      have hr1_le : r1 ≤ n := by rw [← hmod]; exact Nat.mod_le n M1
      rw [Nat.sub_add_cancel hr1_le, hmod, Nat.mod_eq_of_lt hr1] at hadd
      set rem := (n - r1) % M1
      have ha : rem < M1 := Nat.mod_lt (n - r1) hM1
      by_cases hcb : rem + r1 < M1
      · rw [Nat.mod_eq_of_lt hcb] at hadd; omega
      · have : (rem + r1) % M1 = rem + r1 - M1 := by
          have := Nat.mod_eq_sub_mod (show M1 ≤ rem + r1 by omega)
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [this] at hadd; omega
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hdiv
    have hq_ge : (n_lo - r1 + M1 - 1) / M1 ≤ q := by
      rw [Nat.div_le_iff_le_mul_add_pred hM1]
      have : n_lo - r1 ≤ M1 * q := hq ▸ hsub
      omega
    have : M1 * ((n_lo - r1 + M1 - 1) / M1) ≤ M1 * q := Nat.mul_le_mul_left M1 hq_ge
    omega

private def checkUncovList (n_lo n_hi M1 M2 M3 M4 mask2 mask3 mask4 : ℕ)
    (survs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ))) (rs : List ℕ) : Bool :=
  let fuel := (n_hi - n_lo) / M1 + 2
  rs.all fun r1 => checkRangeQ fuel n_lo n_hi M1 M2 M3 M4 mask2 mask3 mask4 survs (firstN n_lo M1 r1)

private theorem band_sound (M1 M2 M3 M4 m_lo n_lo n_hi : ℕ)
    (hM1 : 0 < M1) (hM2 : 0 < M2) (hM3 : 0 < M3) (hM4 : 0 < M4) (hm_le : m_lo ≤ 1024)
    (g1 g2 g3 g4 : List (ℕ × ℕ × List ℕ))
    (u1d : List ℕ)
    (survs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)))
    (hg1 : checkGroups M1 m_lo n_lo n_hi g1 = true)
    (hg2 : checkGroups M2 m_lo n_lo n_hi g2 = true)
    (hg3 : checkGroups M3 m_lo n_lo n_hi g3 = true)
    (hg4 : checkGroups M4 m_lo n_lo n_hi g4 = true)
    (hcov : (buildMask M1 g1 ||| maskOfDeltas 0 u1d 0) == ((1 <<< M1) - 1))
    (hs : checkSurvsList survs = true)
    (hu : checkUncovList n_lo n_hi M1 M2 M3 M4 (buildMask M2 g2) (buildMask M3 g3) (buildMask M4 g4) survs (undelta 0 u1d) = true)
    (m n : ℕ) (hm_lo : m_lo ≤ m) (hm_lt : m < 1024) (hn_lo : n_lo ≤ n) (hn_hi : n < n_hi) (hna : n < a (m + 1)) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b := by
  by_cases h1 : (buildMask M1 g1).testBit (n % M1) = true
  · obtain ⟨k, b, t, hk1, hk2, heq, hG, ht1, ht2⟩ := buildMask_sound M1 m_lo n_lo n_hi n g1 hM1 hm_le hg1 hn_lo hn_hi h1
    exact ⟨k, b, t, hk1, lt_of_lt_of_le hk2 hm_lo, heq, hG, ht1, ht2⟩
  · have hltM1 : n % M1 < M1 := Nat.mod_lt n hM1
    have hEq := beq_iff_eq.mp hcov
    have hfull : (buildMask M1 g1 ||| maskOfDeltas 0 u1d 0).testBit (n % M1) = true := by
      rw [hEq, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hltM1
    rw [Nat.testBit_or, Bool.or_eq_true] at hfull
    have hm1 : (maskOfDeltas 0 u1d 0).testBit (n % M1) = true := by
      rcases hfull with ha | hb; exact absurd ha h1; exact hb
    rcases maskOfDeltas_sound 0 u1d 0 (n % M1) hm1 with h0 | hmem
    · simp at h0
    · rw [checkUncovList, List.all_eq_true] at hu
      have hcr := hu (n % M1) hmem
      have ⟨hge, hmod⟩ := firstN_spec n_lo M1 (n % M1) n hM1 hltM1 hn_lo rfl
      rcases checkRangeQ_sound ((n_hi - n_lo) / M1 + 2) n_lo n_hi M1 M2 M3 M4 _ _ _ hM1 survs _ n hcr hge hn_hi hmod with h2 | h3 | h4 | h5
      · obtain ⟨k, b, t, hk1, hk2, heq, hG, ht1, ht2⟩ := buildMask_sound M2 m_lo n_lo n_hi n g2 hM2 hm_le hg2 hn_lo hn_hi h2
        exact ⟨k, b, t, hk1, lt_of_lt_of_le hk2 hm_lo, heq, hG, ht1, ht2⟩
      · obtain ⟨k, b, t, hk1, hk2, heq, hG, ht1, ht2⟩ := buildMask_sound M3 m_lo n_lo n_hi n g3 hM3 hm_le hg3 hn_lo hn_hi h3
        exact ⟨k, b, t, hk1, lt_of_lt_of_le hk2 hm_lo, heq, hG, ht1, ht2⟩
      · obtain ⟨k, b, t, hk1, hk2, heq, hG, ht1, ht2⟩ := buildMask_sound M4 m_lo n_lo n_hi n g4 hM4 hm_le hg4 hn_lo hn_hi h4
        exact ⟨k, b, t, hk1, lt_of_lt_of_le hk2 hm_lo, heq, hG, ht1, ht2⟩
      · exact checkSurvsList_sound survs hs m n hm_lt hna h5

section Bands
-- Band 0: m in [76, 85), n in [13393, 16840)
private def b0_g1 : List (ℕ × ℕ × List ℕ) := [
(48,124,[70,1,1,1,1,1]),
(54,120,[69,1,2,1,1,1]),
(56,120,[68,1,1,1,1,1,1,1]),
(60,168,[57,1,1,1,1,1,2,1,1,1,1,2,1,3,1]),
(64,127,[64,1,1,1,1,1,1,1,4]),
(72,195,[38,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,2,2,3,1,2]),
(80,186,[33,1,1,1,1,2,2,1,1,1,1,1,2,1,1,2,2,1,1,3,1,1,1,1,1,1,1,1,1,3,1,1,2]),
(84,224,[1,1,2,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,1,1,4,1,2,3,2,1,2,2,9,2,2,2,2,1,1,1,1,5,1]),
(90,234,[1,1,1,1,2,2,2,4,2,2,2,1,1,1,1,3,2,5,1,1,2,2,3,2,12,4,2,4,5,1]),
(96,252,[1,1,1,1,2,1,1,2,4,2,2,4,4,2,2,3,5,1,6,3,2,6,1,1,1,1,4,5]),
(108,280,[2,2,2,1,1,2,2,1,1,2,2,4,6,10,19,6,1,4]),
(112,248,[1,1,3,1,1,1,1,2,1,3,3,1,4,1,1,2,1,1,1,3,2,6,2,2,2,1,1,2,3,5,6]),
(120,360,[24,6,5,17]),
(126,312,[1,1,10,2,6,20,4,13]),
(140,336,[2,3,4,2,8,1,1,3,1,2,3,1,4,2,4,3,1,4,4,9,1,2,9]),
(144,403,[4,6,6,2,4]),
(160,378,[1,1,2,5,1,1,10,2,4,1]),
(210,576,[2,19,39])
]
private def b0_g2 : List (ℕ × ℕ × List ℕ) := [
(100,217,[1,1,2,4,1,2,10,6,2,1,1,4,2,2,22,1,3,1]),
(150,372,[62])
]
private def b0_g3 : List (ℕ × ℕ × List ℕ) := [
(66,144,[62]),
(88,180,[24,1,1,1,2,1,1,2,2,4,16,14]),
(132,336,[58]),
(176,372,[5,2,2,8,4]),
(198,468,[8]),
(220,504,[21,40]),
(308,672,[11,4,30])
]
private def b0_g4 : List (ℕ × ℕ × List ℕ) := [
(78,168,[57]),
(104,210,[5,5,5,2,4,3,8,1,2,10,26]),
(260,588,[2]),
(364,784,[33])
]
private def b0_u1 : List ℕ := [60,72,24,156,24,60,96,30,18,36,60,36,12,48,11,31,30,60,1,47,60,133,59,12,36,132,12,109,59,12,1,35,60,12,12,24,132,24,6,30,144,60,47,49,30,18,36,23,37,6,30,12,30,18,72,61,35,12,60,30,
17,110,35,48,85,59,30,126,12,48,11,1,18,30,12,12,18,66,35,2,35,24,36,120,24,47,13,96,37,47,60,36,12,48,72,108,60,30,161,1,12,36,132,11,1,30,79,59,12,36,60,12,12,24,60,72,24,6,174,60,
68,28,30,18,36,60,13,23,12,30,18,72,61,35,12,48,12,30,113,49,12,18,18,85,59,30,113,13,12,12,36,12,18,30,12,30,101,37,24,36,120,24,47,13,96,30,18,36,49,11,36,12,1,47,42,30,60,1,47,21,
39,192,12,36,132,12,129,39,48,11,49,12,12,1,83,35,37,24,6,30,144,60,47,14,35,79,5,49,11,6,30,12,30,18,72,108,48,12,30,17,86,59,30,18,144,156,12,12,36,12,48,12,12,18,66,5,32,35,24,49,
107,24,60,96,48,36,60,36,12,48,42,30,60,48,60,133,59,12,36,132,12,30,138,12,1,35,60,12,12,1,23,37,95,24,6,30,144,60,47,49,30,18,36,49,11,6,30,12,30,18,72,96,12,60,30,77,85,12,18,18,
144,30,126,12,48,11,1,18,30,12,30,66,72,24,36,120,24,47,13,96,30,54,49,11,36,12,48,72,108,23,37,133,58,1,12,36,132,11,1,109,59,12,1,35,60,12,12,24,60,72,24,6,63,64,47,60,61,35,30,18,
36,23,37,6,7,23,12,48,72,61,35,12,48,12,30,71,32,59,30,18,70,15,59,30,113,13,12,12,36,12,18,30,12,12,18,138,24,36,120,24,47,13,96,48,36,60,36,12,48,42,30,60,1,47,60,30,43,119,12,36,
132,12,30,138,48,60,12,12,84,72,24,36,113,31,47,13,47,2,47,30,54,60,6,30,12,30,18,72,108,48,12,30,17,145,12,18,18,144,30,126,12,12,36,12,18,30,12,96,5,32,35,24,49,107,24,60,96,30,18,36,
60,36,12,48,11,31,30,60,1,47,60,192,12,36,132,12,109,59,12,36,60,12,12,1,23,37,58,37,24,6,30,144,60,96,30,18,36,23,26,11,6,30,12,30,18,72,61,35,12,60,30,17,110,35,30,18,85,59,30,126,
12,48,11,1,18,30,12,12,18,66,35,2,35,24,36,120,24,60,96,37,47,49,11,36,12,48,72,108,60,30,103,58,1,12,36,11,121,12,168,12,1,35,60,12,12,24,60,72,24,6,63,64,47,60,61,7,28,30,18,36,
60,6,30,12,30,18,72,96,12,48,12,101,32,10,49,12,18,18,144,30,113,13,12,12,36,12,18,30,12,30,101,37,24,36,120,24,60,96,30,18,36,49,11,36,12,1,47,42,30,60,48,60,73,119,12,36,132,12,168,48,
11,49,12,12,1,83,72,24,6,30,113,31,60,47,2,12,35,30,49,5,49,11,6,30,12,9,21,18,72,108,48,12,30,17,86,59,30,18,144,30,126,12,12,36,12,18,30,12,12,18,66,72,24,156,24,60,96,48,36,60,
36,12,48,42,30,60,1,47,60,30,103,59,12,36,132,12,30,79,59,12,1,35,60,12,12,24,132,24,6,30,144,47,13,47,49,30,18,36,60,6,30,12,30,18,72,61,35,12,60,30,17,60,50,35,12,36,85,59,30,126,
12,48,11,1,18,30,12,30,66,35,2,35,24,36,120,24,47,13,96,30,7,47,60,36,12,48,72,108,23,37,191,1,12,36,132,11,1,109,59,12,36,60,12,12,24,60,72,24,6,174,60,68,28,30,18,36,23,37,13,23,
12,30,18,72,61,35,12,48,12,30,113,49,30,18,85,59,30,113,13,12,12,36,12,18,30,12,12,18,101,37,24,36,120,24,47,13,96,48,36,49,11,36,12,1,47,42,30,60,1,47,21,39,30,162,12,36,132,12,30,99,
39,48,60,12,12,1,83,72,24,6,30,144,60,47,14,35,79,5,49,11,6,30,12,30,18,72,108,48,12,30,17,86,59,12,18,18,144,156,12,12,36,12,48,12,30,66,5,32,35,24,49,107,24,60,96,30,18,36,60,36,
12,48,11,31,30,60,48,60,133,59,12,36,132,12,168,12,1,35,60,12,12,1,23,37,58,37,24,6,30,144,60,47,49,30,18,36,49,11,6,30,12,30,18,72,96,12,60,30,162,30,18,144,30,126,12,48,11,1,18,30,
12,12,18,66,72,24,36,120,24,47,13,96,84,49,11,36,12,48,72,108,60,30,103,58,1,12,36,11,121,11,1,30,79,59,12,1,35,60,12,12,24,60,72,24,6,63,64,47,60,61,35,30,18,36,60,6,7,23,12,48,
72,61,35,12,48,12,30,71,32,59,12,18,18,70,15,59,30,113,13,12,12,36,12,18,30,12,30,138,24,36,120,24,47,13,96,30,18,36,60,36,12,48,42,30,60,1,47,60,73,119,12,36,132,12,168,48,11,49,12,12,
84,35,37,24,36,113,31,60,47,2,47,30,54,60,6,30,12,30,18,72,108,48,12,30,17,145,30,18,144,30,126,12,12,36,12,18,30,12,12,84,5,32,35,24,49,107,24,60,96,48,36,60,36,12,48,42,30,60,1,47,
60,30,162,12,36,132,12,30,79,59,12,36,60,12,12,1,23,37,95,24,6,30,144,47,13,96,30,18,36,49,11,6,30,12,30,18,72,61,35,12,60,30,17,60,50,35,12,18,18,85,59,30,126,12,48,11,1,18,30,12,
30,66,35,2,35,24,36,120,24,60,96,37,47,49,11,36,12,48,72,108,60,133,58,1,12,36,132,12,168,12,1,35,60,12,12,24,60,72,24,6,63,64,47,60,61,7,28,30,18,36,23,37,6,30,12,30,18,72,96,12,
48,12,101,32,10,49,30,18,144,30,113,13,12,12,36,12,18,30,12,12,18,101,37,24,36,120,24,60,96,48,36,49,11,36,12,1,47,42,30,60,48,60,30,43,119,12,36,132,12,30,138,48,60,12,12,1,83,72,24,6,
30,113,31,47,13,47,2,12,35,30,49,5,49,11,6,30,12,9,21,18,72,108,48,12,30,17,86,59,12,18,18,144,30,126,12,12,36,12,18,30,12,30]
private def b0_s : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(13836,35,5780,12894,2,[(2,2),(5,1),(17,2)]),
(14016,9,196,399,71,[(2,2),(7,2)]),
(14604,9,7252,15162,2,[(2,2),(7,2),(37,1)]),
(15072,79,392,855,2,[(2,3),(7,2)]),
(15852,81,368,744,2,[(2,4),(23,1)]),
(16692,35,272,558,53,[(2,4),(17,1)]),
(16794,77,56,120,59,[(2,3),(7,1)])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem band0_ok (m n : ℕ) (hm_lo : 76 ≤ m) (hm_lt : m < 1024)
    (hn_lo : 13393 ≤ n) (hn_hi : n < 16840) (hna : n < a (m + 1)) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b :=
  band_sound 60480 50400 55440 65520 76 13393 16840 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    b0_g1 b0_g2 b0_g3 b0_g4 b0_u1 b0_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m n hm_lo hm_lt hn_lo hn_hi hna

-- Band 1: m in [85, 100), n in [16840, 24133)
private def b1_g1 : List (ℕ × ℕ × List ℕ) := [
(60,168,[79,1,1,3]),
(64,127,[83,1]),
(72,195,[68,1,1,1,1,1,1,1,1,2,1,1,1,1,1]),
(80,186,[65,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2]),
(84,224,[51,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,2,3,2,3]),
(90,234,[43,1,1,1,1,1,2,1,1,1,3,1,3,1,1,1,1,3,1,1,2,1,1,9]),
(96,252,[1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,3,2,2,1,1,2,3,5,1,4,2,2,1,2,1,5,1,1,1,1,1,2,1,3,2,3,2,2,1,4,1]),
(108,280,[2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,5,1,3,1,1,1,4,4,2,1,17,1,3,2,2,2,2,2,2,3,5,2,1]),
(112,248,[1,1,2,1,1,1,2,2,1,1,2,3,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,4,1,1,1,1,1,1,1,1,1,2,2,1,1,4,2,1,3,1,1,6,1,1,1,1,2,3,2]),
(120,360,[5,2,15,1,1,14,18,1,1,2,2,2,2,6,2]),
(126,312,[2,2,1,1,1,1,3,1,1,1,1,5,1,1,5,11,1,9,9,3,22,2]),
(140,336,[2,3,4,2,2,2,4,1,1,1,1,1,1,2,4,6,4,2,1,5,11,2,1,2,1,1,3,2,2,1,2,4]),
(144,403,[4,9,9,3,13,1,17,1,1,6]),
(160,378,[1,2,2,3,1,1,1,4,4,2,1,1,4,1,2,3,2,1,1,2,2,11,9,1,1]),
(168,480,[6]),
(180,546,[27]),
(210,576,[2,12,7,39]),
(270,720,[1,1,4])
]
private def b1_g2 : List (ℕ × ℕ × List ℕ) := [
(100,217,[37,2,2,3,1,4,4,6,1,1,1,2,1,1,1,4,3,3,4,2]),
(150,372,[2,54,1,5,4]),
(200,465,[1,2,5,1,12,2,4,8])
]
private def b1_g3 : List (ℕ × ℕ × List ℕ) := [
(88,180,[65,1,3,1,1,6,2,1,1,2]),
(132,336,[22,5,30]),
(176,372,[3,2,2,2,4,4,3,3,2,4,4,2,9,10]),
(198,468,[50,8]),
(220,504,[20,1,6,46,8]),
(308,672,[9,2,2,2,2,2,2,5,7,2,14,22]),
(330,864,[2,60]),
(462,1152,[14])
]
private def b1_g4 : List (ℕ × ℕ × List ℕ) := [
(78,168,[79]),
(104,210,[35,2,4,2,2,2,1,1,5,8,9,4,6,2]),
(156,392,[57]),
(208,434,[5,4,8,10]),
(234,546,[48,9]),
(260,588,[27,41]),
(364,784,[11,36,24])
]
private def b1_u1 : List ℕ := [60,35,8,29,73,101,6,24,156,30,18,36,108,48,11,31,30,108,60,30,43,5,18,96,12,36,24,30,78,42,74,5,30,29,6,24,18,72,12,24,37,59,36,60,36,47,73,35,50,10,49,12,12,6,18,31,5,23,43,30,
12,30,18,72,96,42,30,30,17,60,32,4,14,35,12,12,24,174,36,54,36,12,48,11,1,18,13,29,12,18,17,49,35,1,36,174,6,24,46,1,109,30,130,20,12,48,72,103,5,23,37,30,48,18,95,1,12,36,24,30,
89,31,79,59,30,18,61,11,12,24,37,23,36,36,96,47,61,12,90,54,12,12,6,18,6,30,23,50,23,12,30,18,43,29,11,85,12,30,30,30,102,1,10,49,12,12,6,18,174,36,54,19,4,13,12,48,30,42,12,18,
101,37,60,114,6,24,47,50,59,30,18,36,49,59,1,47,42,30,108,23,37,30,43,23,96,12,36,24,30,78,42,138,6,42,11,61,12,84,35,1,36,60,36,120,90,5,49,12,12,30,25,5,49,17,13,17,12,30,18,72,
138,30,30,17,86,59,12,12,6,18,210,54,36,12,48,12,49,11,12,18,66,5,30,1,36,73,101,6,24,156,30,18,112,20,12,48,11,31,1,29,11,47,2,43,5,60,73,5,18,37,59,12,36,24,30,89,31,79,59,6,
24,18,61,11,12,24,37,58,1,36,60,36,108,12,85,10,49,12,12,6,18,6,30,49,17,30,12,30,18,72,96,12,60,30,77,25,11,49,11,1,12,6,18,174,36,54,36,12,48,11,19,13,29,12,18,17,24,25,72,60,
114,6,24,47,109,30,54,49,59,48,72,103,5,23,37,30,48,18,95,1,12,36,11,13,30,78,11,31,79,59,30,18,61,11,12,24,60,35,1,7,21,8,96,61,59,90,14,40,12,12,6,18,6,30,23,43,7,23,12,48,
72,96,42,30,30,71,32,59,12,12,6,18,174,36,54,19,4,13,12,48,12,18,42,12,18,102,36,40,134,6,24,47,109,30,18,132,12,1,47,42,30,60,43,5,23,37,30,43,23,96,12,36,24,30,98,22,138,6,24,18,
11,61,12,84,35,1,36,19,41,36,47,61,12,35,55,5,49,11,1,12,6,24,30,49,17,30,12,30,18,72,108,30,30,30,17,85,60,12,12,6,18,174,36,54,36,12,48,30,42,12,84,5,67,73,101,6,24,156,30,18,
36,108,48,11,31,1,29,11,47,45,5,60,30,48,18,96,12,36,24,30,78,11,31,40,34,5,30,29,6,24,18,61,11,12,24,37,58,1,36,60,36,47,73,35,50,59,12,12,6,18,6,25,5,23,26,17,30,12,30,18,
72,96,42,1,29,30,17,60,32,18,35,11,1,12,6,18,174,36,54,36,12,48,11,1,18,34,8,12,18,41,25,35,1,36,180,24,46,110,180,12,8,40,72,108,60,30,48,18,37,58,1,12,36,11,13,30,258,30,18,61,
11,12,24,37,23,35,1,36,96,47,61,12,90,54,12,12,6,18,6,30,23,43,30,12,30,18,43,29,11,85,12,30,30,101,31,1,10,49,12,12,6,18,174,36,54,23,13,12,48,30,42,12,18,101,37,60,114,6,24,97,
59,30,18,36,49,59,1,47,42,30,108,60,30,43,23,96,12,36,24,108,20,22,138,6,24,18,11,61,12,84,36,36,19,41,36,47,73,35,55,5,49,11,1,12,6,24,25,5,49,17,13,17,12,30,18,72,138,30,30,17,
86,59,12,12,6,18,174,90,36,12,48,12,18,31,11,12,18,66,35,1,7,29,73,101,6,24,156,30,18,132,12,48,11,31,30,60,48,60,30,43,5,18,37,59,12,36,24,30,120,74,5,30,29,6,24,18,72,12,24,37,
59,36,60,36,47,61,12,35,50,10,49,12,12,6,18,31,5,23,43,30,12,30,18,72,96,12,30,30,30,17,60,25,7,4,14,35,12,12,24,174,36,54,36,12,48,11,19,13,29,12,18,17,49,35,37,60,114,6,24,46,
1,109,30,54,49,27,32,48,72,103,5,23,37,30,48,18,95,1,12,36,24,30,78,11,31,79,59,30,18,61,11,12,24,37,23,36,36,96,47,73,90,54,12,12,6,18,6,30,23,50,23,12,30,18,43,29,11,85,42,30,
30,103,10,49,12,12,6,18,174,36,54,19,4,13,12,48,12,18,31,11,12,18,101,1,36,174,6,24,47,109,30,18,132,12,1,47,42,30,60,48,23,37,30,43,23,96,12,36,24,30,120,138,6,42,11,61,12,84,35,1,
36,60,36,108,12,90,5,49,12,12,30,25,5,49,17,13,17,12,30,18,72,108,30,30,30,17,85,1,59,12,12,6,18,210,54,36,12,48,72,12,18,66,5,30,37,73,101,6,24,156,30,18,36,76,32,48,11,31,1,29,
11,47,45,5,60,73,5,18,96,12,36,24,30,78,11,31,79,59,6,24,18,61,11,12,24,37,58,1,36,60,36,120,85,10,49,12,12,6,18,6,30,49,17,30,12,30,18,72,96,72,30,77,36,49,11,1,12,6,18,174,
36,54,36,12,48,11,1,18,13,29,12,18,17,24,25,36,36,174,6,24,47,109,30,150,12,48,72,103,5,23,37,30,48,18,37,58,1,12,36,11,13,30,89,31,79,59,30,18,61,11,12,24,60,35,1,7,21,8,96,108,
12,90,14,40,12,12,6,18,6,30,23,43,7,23,12,48,72,96,12,30,30,30,71,31,1,59,12,12,6,18,174,36,54,19,4,13,12,48,30,42,12,18,138,40,20,114,6,24,47,50,59,30,18,36,108,1,47,42,30,103,
5,23,37,30,43,23,96,12,36,24,30,78,20,22,138,6,24,18,11,61,12,84,35,1,36,19,41,36,47,73,35,55,5,49,11,1,12,6,24,30,49,17,30,12,30,18,72,138,30,30,17,145,12,12,6,18,174,36,54,36,
12,48,12,18,31,11,12,84,5,31,36,73,101,6,24,156,30,18,132,12,48,11,31,1,29,11,47,2,43,5,60,30,48,18,37,59,12,36,24,30,89,31,40,34,5,30,29,6,24,18,61,11,12,24,37,58,1,36,60,36,
47,61,12,35,50,59,12,12,6,18,6,25,5,23,26,17,30,12,30,18,72,96,12,30,1,29,30,17,60,25,7,18,35,11,1,12,6,18,174,36,54,36,12,48,11,19,34,8,12,18,41,25,35,37,60,120,24,46,110,84,
49,59,8,40,72,108,60,30,48,18,95,1,12,36,11,13,30,78,180,30,18,61,11,12,24,37,23,35,1,36,96,47,14,59,90,54,12,12,6,18,6,30,23,43,30,12,30,18,43,29,11,85,42,30,101,32,10,49,12,12,
6,18,174,36,54,23,13,12,48,12,18,31,11,12,18,101,1,36,174,6,24,156,30,18,132,12,1,47,42,30,60,48,60,30,43,23,96,12,36,24,128,22,138,6,24,18,11,61,12,84,36,36,19,41,36,47,61,12,35,55,
5,49,11,1,12,6,24,25,5,49,17,13,17,12,30,18,72,108,30,30,30,17,85,1,59,12,12,6,18,174,90,36,12,48,30,42,12,18]
private def b1_s : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(16896,83,464,930,2,[(2,4),(29,1)]),
(17532,27,196,399,83,[(2,2),(7,2)]),
(18012,45,6992,14880,2,[(2,4),(19,1),(23,1)]),
(18036,81,40,90,73,[(2,3),(5,1)]),
(18863,40,7888,16740,2,[(2,4),(17,1),(29,1)]),
(19902,73,3968,8160,2,[(2,7),(31,1)]),
(20124,91,272,558,2,[(2,4),(17,1)]),
(20652,87,40,90,73,[(2,3),(5,1)]),
(20935,58,726,1596,19,[(2,1),(3,1),(11,2)]),
(21022,61,80,186,163,[(2,4),(5,1)]),
(21132,87,1700,3906,2,[(2,2),(5,2),(17,1)]),
(21162,93,308,672,2,[(2,2),(7,1),(11,1)]),
(21655,92,798,1920,2,[(2,1),(3,1),(7,1),(19,1)]),
(21972,87,2120,4860,2,[(2,3),(5,1),(53,1)]),
(22386,93,920,2160,2,[(2,3),(5,1),(23,1)]),
(22572,91,1496,3240,2,[(2,3),(11,1),(17,1)]),
(23004,81,272,558,29,[(2,4),(17,1)]),
(23424,95,32,63,59,[(2,5)])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem band1_ok (m n : ℕ) (hm_lo : 85 ≤ m) (hm_lt : m < 1024)
    (hn_lo : 16840 ≤ n) (hn_hi : n < 24133) (hna : n < a (m + 1)) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b :=
  band_sound 60480 50400 55440 65520 85 16840 24133 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    b1_g1 b1_g2 b1_g3 b1_g4 b1_u1 b1_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m n hm_lo hm_lt hn_lo hn_hi hna

-- Band 2: m in [100, 128), n in [24133, 41741)
private def b2_g1 : List (ℕ × ℕ × List ℕ) := [
(84,224,[98,1]),
(90,234,[94,1,1,1,1,1]),
(96,252,[87,1,1,1,1,1,1,1,1,1,1,1,1]),
(108,280,[72,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1]),
(112,248,[78,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1]),
(120,360,[1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,3,1,1,1,1,2,1,1,2,3,1,1,1,2,3,2,1,4,3,1,3,1,1,1,2,1,1,2,1,1,1,5,2,3,2,1,7,4,3,1,2,1,1]),
(126,312,[36,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,2,1,2,1,1,2,1,1,3,2,1,1,2,1,1,2,1,1,1,4,1,2,2,2,1,1,1]),
(140,336,[1,1,1,1,1,2,1,2,1,1,1,2,4,1,1,1,1,1,1,2,1,3,1,2,1,1,1,1,1,1,1,2,1,1,6,2,2,5,2,1,1,1,1,1,3,2,1,1,1,2,4,5,5,1,2,1,1,2,1]),
(144,403,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,4,1,1,4,1,2,1,1,1,1,2,4,1,1,1,2,1,1,1,1,1,2,1,1,1,3,4,2,1,3,4,3,1,1,2,
4,1,2,1,1]),
(160,378,[1,1,1,1,3,2,1,1,1,1,4,2,1,1,2,1,3,1,2,4,1,2,2,2,1,1,9,3,5,1,1,1,2,1,1,1,1,1,2,1,4,1,1,1,1,2,4,2,1,1,1,3,1]),
(168,480,[2,1,1,1,1,2,4,1,1,2,1,3,2,1,2,8,5,2,1,7,8,1,1,4,1,9,22,1,1]),
(180,546,[2,20,5,12,18,5,2,2,16,4,1,2]),
(192,508,[2,1,1,1,1,1,3,3,1,1,3,1,1,2,1,5,2,2,2,3,1,4,6,4,4,1,1,6,6,1,1,9,1,2]),
(210,576,[2,12,7,37,2,2,5,5,25]),
(216,600,[3,1,2,1,3,1,5,6,2,1,1,8,1,3,1,5,9,3,1,3,2,2,2,2,2]),
(224,504,[2,1,1,1,1,4,1,1,1,1,3,1,2,3,1,1,3,5,3,5,2,1,2,1,1,3,2,1,2,3,2,2,2,2,3,3,1,1]),
(252,728,[2,11,2,2,5,5]),
(270,720,[2,4,8,25,17,1]),
(378,960,[2,2,2,6,2,8,5])
]
private def b2_g2 : List (ℕ × ℕ × List ℕ) := [
(100,217,[93,1,1,1,2,1]),
(150,372,[2,12,7,35,1,1,2,2,2,2,1,25,4,1,1,1]),
(200,465,[1,1,1,1,3,2,1,3,10,1,1,2,1,1,1,5,2,2,2,3,11,5,1,1,2,1,1,1,5,1,2,2,3,1,5,1,2,1,1])
]
private def b2_g3 : List (ℕ × ℕ × List ℕ) := [
(132,336,[2,3,17,8,8,18,1,1,2,2,2,8,20,5,2]),
(176,372,[1,2,1,1,1,1,2,1,1,2,4,3,3,2,2,1,2,1,1,2,1,4,1,2,2,1,2,4,1,1,1,5,4,2,2,1,1,6,2,6,1,7,1,1,3]),
(198,468,[8,42,48,1]),
(220,504,[8,5,10,1,3,12,22,1,5,6,8,5]),
(308,672,[13,10,1,4,3,10,3,1,10,6,2,4,1,1,27]),
(330,864,[56,6]),
(462,1152,[60,38])
]
private def b2_g4 : List (ℕ × ℕ × List ℕ) := [
(104,210,[93,3,1]),
(156,392,[6,32,10,49,2]),
(208,434,[3,2,6,8,4,1,1,2,8,6,6,15,1,5,2,2,5]),
(234,546,[12,2,84]),
(260,588,[1,22,12,26,6]),
(364,784,[13,2,18,52,10])
]
private def b2_u1 : List ℕ := [18,77,2,6,21,7,175,30,66,120,114,37,11,59,19,12,1,89,108,19,18,64,32,10,61,66,18,6,12,86,22,40,39,17,72,29,31,29,1,13,23,102,49,21,38,24,18,13,10,79,29,31,12,7,10,60,19,24,23,56,
17,17,25,30,18,11,62,58,61,11,2,6,29,30,54,23,32,4,14,17,7,22,19,162,30,36,102,11,31,17,19,13,21,14,24,101,2,209,30,46,1,19,41,182,11,19,77,30,24,10,8,187,11,72,31,58,13,6,41,31,
12,78,18,24,79,17,72,29,31,19,10,1,36,55,5,5,24,7,138,18,19,4,14,65,29,31,12,12,84,24,103,24,11,30,12,48,41,48,60,1,13,5,30,51,81,1,6,4,31,48,162,30,23,13,43,30,4,32,4,31,
36,42,30,24,288,30,47,50,89,47,56,11,48,48,42,12,18,60,71,8,28,1,30,72,55,34,19,60,12,6,6,12,66,18,24,103,65,29,31,43,83,35,1,6,49,59,55,6,4,79,72,12,5,60,43,79,17,13,4,25,
30,12,6,131,61,18,60,54,17,31,1,41,7,10,31,162,30,113,25,7,4,31,17,50,11,6,48,47,30,2,6,203,36,41,19,120,114,13,16,8,11,59,19,12,1,21,19,36,11,2,108,19,15,3,96,70,1,66,18,6,
12,108,79,17,72,29,31,30,13,23,151,59,24,18,13,89,29,31,12,7,10,60,19,24,79,17,17,25,1,29,18,42,89,74,6,29,30,54,23,25,7,4,14,17,7,22,19,29,163,36,102,11,31,17,19,13,21,8,6,24,
103,72,137,30,47,19,101,113,9,11,96,30,24,18,11,69,21,97,72,31,58,13,6,41,31,12,78,18,24,79,17,11,61,60,19,10,1,36,55,5,35,1,28,110,18,19,18,65,60,1,11,12,84,24,103,24,11,30,12,17,
59,61,60,1,13,5,30,101,31,1,6,4,31,48,162,30,36,73,4,36,31,17,19,42,30,24,113,41,134,30,6,41,50,9,1,79,103,59,48,11,31,12,18,60,69,2,37,30,72,101,7,41,19,12,6,6,12,66,18,24,
103,65,29,31,1,42,83,35,1,55,59,55,10,79,29,43,12,5,60,43,79,17,13,4,55,12,6,131,42,19,18,60,54,17,31,1,41,48,29,133,30,79,34,25,59,50,9,2,6,48,47,32,6,203,77,19,120,114,37,11,
59,19,12,1,40,36,11,2,108,19,18,96,10,61,66,18,6,12,66,42,40,39,17,7,65,89,1,13,23,96,6,108,24,18,13,10,79,29,31,12,7,10,79,24,23,56,17,42,30,18,73,58,72,2,6,29,30,54,23,32,
18,17,7,10,12,19,192,36,102,11,31,17,19,13,21,14,24,101,2,209,30,46,20,41,150,32,11,19,29,48,30,24,10,8,187,11,72,31,58,13,6,41,31,12,78,18,24,79,17,72,29,31,19,10,1,36,55,5,5,30,
1,138,18,19,4,14,65,29,31,12,12,84,24,103,24,11,30,12,48,41,109,13,5,30,84,17,31,1,10,31,29,19,162,30,36,43,30,4,32,35,17,19,42,30,24,154,134,30,47,50,70,19,103,59,48,11,31,12,18,60,
79,29,30,72,41,14,34,19,41,19,12,6,6,12,66,18,24,103,65,29,31,30,13,83,36,6,49,59,55,6,4,79,29,43,12,5,60,43,79,17,13,4,55,12,6,70,13,48,61,18,60,54,48,1,41,17,31,162,30,107,
31,11,31,29,38,11,6,48,71,6,2,6,28,175,30,6,60,120,114,13,24,11,59,19,12,1,21,30,38,108,19,15,3,96,71,66,18,6,12,86,22,40,39,17,72,29,31,29,1,13,23,151,59,24,18,13,10,79,29,31,
12,7,10,60,19,24,79,17,17,25,1,29,18,42,31,58,61,13,6,29,30,54,23,32,4,14,17,7,22,19,29,133,30,36,102,11,31,17,19,13,21,14,24,101,2,72,137,30,46,1,19,101,113,9,11,96,30,24,18,101,
86,11,71,1,31,58,13,6,41,31,12,78,18,24,79,17,11,61,29,31,19,10,1,36,55,5,36,138,18,19,4,14,65,29,31,1,11,12,84,24,103,24,11,30,12,17,72,48,60,1,13,5,30,132,1,6,4,31,48,162,
30,36,73,4,32,4,31,36,42,30,24,288,30,6,41,50,9,1,79,103,11,48,48,42,12,18,60,71,36,1,30,72,89,12,7,60,12,6,6,12,66,18,24,103,65,29,31,1,42,83,35,1,55,59,55,6,4,79,72,12,
5,60,43,79,17,13,4,25,30,12,6,131,61,18,60,54,17,31,1,41,7,41,29,133,30,79,34,25,7,4,31,17,50,11,6,48,47,30,2,6,203,39,38,19,120,114,37,11,59,19,12,1,40,36,11,2,108,19,18,64,
32,10,61,66,18,6,12,108,79,17,72,29,31,30,13,23,102,49,21,38,24,18,13,89,29,31,12,7,10,60,19,24,79,17,17,25,30,18,11,120,74,6,29,30,54,23,25,7,4,14,17,7,10,12,19,192,36,102,11,31,
17,19,13,21,8,6,24,103,209,30,47,19,41,150,32,11,19,77,30,24,18,11,69,118,72,31,58,13,6,41,31,12,78,18,24,79,17,72,60,19,10,1,36,55,5,29,6,1,28,110,18,19,18,65,60,12,12,84,24,103,
24,11,30,12,48,28,61,60,1,13,5,30,101,31,1,6,4,31,48,162,30,23,13,43,30,4,36,31,17,19,42,30,24,113,41,134,30,47,50,70,19,47,56,59,48,11,31,12,18,60,69,2,8,29,30,72,41,14,53,41,
19,12,6,6,12,66,18,24,103,65,29,31,43,83,35,1,6,49,59,55,10,79,29,43,12,5,60,43,79,17,13,4,55,12,6,131,61,18,60,54,17,31,1,41,17,31,162,30,107,6,25,59,50,11,6,48,47,24,8,6,
203,36,41,19,120,2,112,13,24,11,59,19,12,1,21,19,11,25,11,2,108,19,18,14,41,41,71,66,18,6,12,66,42,40,39,17,7,65,89,1,13,23,96,114,24,18,13,10,79,29,31,12,7,10,79,24,79,17,42,1,
29,18,42,31,58,74,6,29,30,54,23,32,18,17,7,22,19,192,36,102,11,31,17,19,13,21,14,24,101,2,72,137,30,46,20,101,122,11,48,48,30,24,18,187,11,71,1,31,58,13,6,41,31,12,78,18,24,79,17,72,
29,31,19,10,1,36,55,5,35,1,138,18,19,4,14,65,29,31,1,11,12,84,24,103,24,11,30,12,17,72,109,13,5,30,84,17,31,1,10,31,29,19,162,30,36,73,4,32,35,17,19,42,30,24,154,134,30,6,41,50,
10,79,103,59,48,11,31,12,18,60,108,30,72,89,12,7,41,19,12,6,6,12,66,18,24,103,65,29,31,1,29,13,83,36,55,59,55,6,4,54,25,29,43,12,5,60,43,79,17,13,4,55,12,6,70,13,48,42,19,18,
60,54,48,1,41,48,29,133,30,79,59,11,31,29,38,9,2,6]
private def b2_s : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(24786,93,2120,4860,2,[(2,3),(5,1),(53,1)]),
(24985,94,1974,4608,2,[(2,1),(3,1),(7,1),(47,1)]),
(25153,100,510,1296,2,[(2,1),(3,1),(5,1),(17,1)]),
(25164,11,532,1120,47,[(2,2),(7,1),(19,1)]),
(25884,5,12928,26010,2,[(2,7),(101,1)]),
(26305,54,10112,20400,2,[(2,7),(79,1)]),
(26844,103,522,1170,2,[(2,1),(3,2),(29,1)]),
(27052,25,12996,34671,2,[(2,2),(3,2),(19,2)]),
(27954,77,7232,14478,2,[(2,6),(113,1)]),
(28062,105,66,144,17,[(2,1),(3,1),(11,1)]),
(28103,42,368,744,67,[(2,4),(23,1)]),
(28494,75,7888,16740,2,[(2,4),(17,1),(29,1)]),
(28986,89,5168,11160,2,[(2,4),(17,1),(19,1)]),
(29106,77,7808,15810,2,[(2,7),(61,1)]),
(29484,107,690,1728,2,[(2,1),(3,1),(5,1),(23,1)]),
(29502,57,11316,28224,2,[(2,2),(3,1),(23,1),(41,1)]),
(29616,107,756,2240,2,[(2,2),(3,3),(7,1)]),
(31212,107,1554,3648,2,[(2,1),(3,1),(7,1),(37,1)]),
(32154,57,12642,30096,2,[(2,1),(3,1),(7,2),(43,1)]),
(32545,112,714,1728,2,[(2,1),(3,1),(7,1),(17,1)]),
(32652,105,2856,8640,2,[(2,3),(3,1),(7,1),(17,1)]),
(34386,113,1326,3024,2,[(2,1),(3,1),(13,1),(17,1)]),
(35214,113,1740,5040,2,[(2,2),(3,1),(5,1),(29,1)]),
(35695,118,390,1008,2,[(2,1),(3,1),(5,1),(13,1)]),
(36023,96,6992,14880,2,[(2,4),(19,1),(23,1)]),
(36252,119,342,780,2,[(2,1),(3,2),(19,1)]),
(40105,122,1272,3240,2,[(2,3),(3,1),(53,1)]),
(40626,113,4446,10920,2,[(2,1),(3,2),(13,1),(19,1)]),
(40703,124,162,363,11,[(2,1),(3,4)])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem band2_ok (m n : ℕ) (hm_lo : 100 ≤ m) (hm_lt : m < 1024)
    (hn_lo : 24133 ≤ n) (hn_hi : n < 41741) (hna : n < a (m + 1)) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b :=
  band_sound 60480 50400 55440 65520 100 24133 41741 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    b2_g1 b2_g2 b2_g3 b2_g4 b2_u1 b2_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m n hm_lo hm_lt hn_lo hn_hi hna

-- Band 3: m in [128, 160), n in [41741, 68341)
private def b3_g1 : List (ℕ × ℕ × List ℕ) := [
(108,280,[123,1,1,1,1]),
(112,248,[127]),
(120,360,[102,1,1,1,2,1,1,4,1,1,1,1,1,1,1,2,1,1,1,1,1]),
(126,312,[109,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1]),
(140,336,[95,1,1,1,1,1,1,1,2,1,1,1,1,1,2,2,1,1,1,1,1,2,1,1,1,1,1,1,1]),
(144,403,[68,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,3,1,1,3,1,2,2,1,1,2,1,3,1]),
(160,378,[61,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,4,1,1,1,1,1,2,1,1,1,1,1,1,1]),
(168,480,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,2,1,1,1,2,3,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,5,1,1,4,
2,5,2,6,2,1,1,1,1,2,3,1,1,1,1,7,1,4,1,3,2,2]),
(180,546,[1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,2,1,1,1,1,2,1,1,1,1,2,2,1,1,1,1,1,1,1,2,2,2,1,3,1,1,4,3,1,1,1,1,2,1,2,3,1,4,3,1,1,4,1,2,
1,1,3,4,1,2,1,2,3,2,4,1,1,1,3,2,2,3,1]),
(192,508,[1,1,1,1,1,2,1,1,1,1,2,2,1,2,1,1,2,1,1,2,1,1,4,1,1,1,2,1,1,3,1,2,2,1,2,1,1,1,3,1,1,1,1,1,2,1,2,3,1,2,4,1,3,1,1,2,4,1,3,2,
2,1,1,1,1,2,1,1,1,7,1,3,1,1,1,1,1,1]),
(210,576,[2,2,1,1,6,2,1,2,1,1,1,1,1,2,3,6,1,2,1,4,3,10,2,1,1,2,2,10,2,22,1,1,2,3,1,1,1,1,1,1,6,6,1,3,1]),
(216,600,[1,1,1,4,1,3,1,1,2,1,2,2,2,2,1,1,1,1,4,1,1,1,1,2,1,1,3,1,1,2,1,3,1,1,1,1,1,1,3,2,1,1,2,2,2,3,1,1,1,4,1,5,1,1,2,2,6,4,1,4,
7,2,3,2,1]),
(224,504,[1,1,1,2,2,2,3,1,7,3,1,1,3,5,1,2,5,1,1,1,1,1,4,2,1,2,2,2,4,2,5,4,1,2,1,10,4,1,1,3,5,13,5,4,1]),
(240,744,[2,3,15,2,1,5,11,2,2,1,8,3,2,1,2,7,5,2,3,5,5,2,3,4,3]),
(252,728,[11,2,2,5,4,2,1,9,2,6,3,10,1,4,9,3,10,11,7]),
(270,720,[2,2,2,2,6,36,6,16,20,2,2,1,1,1,1,2,1,1,3,2,2,1,4,6,3,1]),
(280,720,[2,5,16,1,10,2,3,2,18,1,2,3,2,6,1,3,4,6,2,4]),
(288,819,[7,4,2,3,6,3,2,11,1,3,5,7,9,1]),
(320,762,[1,1,1,4,13,3,9,2,1,4,3,2,11,2]),
(378,960,[1,1,2,2,2,4,2,4,2,7,1,3,9,4,4,2,18,29,1,1,1,2,5,1])
]
private def b3_g2 : List (ℕ × ℕ × List ℕ) := [
(150,372,[86,2,4,4,1,1,1,1,3,2,2,2,4,1,1,1,3,2,1,2,1,1,1]),
(200,465,[1,1,5,13,2,1,5,4,3,4,1,1,1,2,16,1,5,1,5,1,8,5,6,1,25,7]),
(300,868,[22,35]),
(450,1209,[2,12,7]),
(700,1736,[62,1,3])
]
private def b3_g3 : List (ℕ × ℕ × List ℕ) := [
(132,336,[103,2,2,2,8,1,2,3,4]),
(176,372,[39,1,2,2,15,6,3,1,1,7,12,2,1,1,2,1,1]),
(198,468,[2,2,4,3,1,2,11,2,11,1,9,2,4,3,3,16,10,12,1,5,1,3,16,2,1]),
(220,504,[22,12,27,1,11,45,9]),
(264,720,[22,1,10,1]),
(308,672,[13,7,16,67,15,2]),
(330,864,[2,19,78,27]),
(462,1152,[2,106,3])
]
private def b3_g4 : List (ℕ × ℕ × List ℕ) := [
(156,392,[120,7]),
(208,434,[7,13,2,5,14,31,21,3]),
(234,546,[39,9,50]),
(260,588,[118]),
(364,784,[3,72,20]),
(390,1008,[126])
]
private def b3_u1 : List ℕ := [42,53,168,139,312,42,19,11,53,96,427,64,128,29,60,132,48,67,173,43,5,72,43,173,24,120,60,20,168,35,16,32,192,5,168,56,11,10,19,120,17,146,5,115,5,192,168,43,10,139,4,63,10,211,132,31,40,217,164,16,
128,51,61,163,29,139,101,48,60,100,80,8,107,116,1,51,29,116,4,91,29,67,101,120,253,39,201,83,43,53,36,132,60,79,113,134,65,192,29,115,48,173,72,19,192,5,204,12,48,67,29,24,253,30,145,4,24,24,139,19,
42,203,77,192,200,11,10,19,120,67,4,3,94,115,5,132,31,29,168,22,170,48,240,120,13,30,256,61,80,40,128,35,72,5,163,5,108,55,82,19,11,8,17,33,112,107,68,52,120,72,211,29,24,43,2,118,101,163,89,31,
40,217,52,27,53,176,83,337,23,88,61,43,17,73,54,29,19,437,24,24,53,139,48,29,91,112,8,59,301,139,48,221,43,29,163,29,200,21,110,29,163,5,120,163,29,408,19,221,163,113,143,32,17,28,64,40,163,77,19,173,
139,42,59,24,12,88,70,94,120,43,120,29,11,63,154,79,101,67,74,121,21,120,57,4,112,83,61,72,168,8,13,39,31,24,397,11,10,30,109,17,146,73,191,221,53,43,96,36,41,91,120,43,89,31,197,60,79,85,144,51,
32,29,120,43,29,200,27,13,91,96,101,115,4,164,5,24,116,28,24,43,10,139,48,29,211,120,13,240,174,13,208,12,60,19,144,29,74,65,89,31,277,112,43,5,72,43,29,116,111,13,108,60,19,48,29,24,253,30,149,24,
136,27,19,34,36,132,115,24,373,11,10,30,13,96,71,356,64,128,29,22,38,132,48,67,29,136,8,43,5,72,13,30,317,19,41,20,168,35,48,28,1,163,5,168,56,11,10,6,13,120,61,107,120,192,168,43,69,80,4,63,
10,211,132,31,40,217,31,109,40,128,51,61,32,131,29,116,23,101,48,60,73,107,8,107,168,145,4,91,29,67,4,97,120,179,77,36,284,43,53,36,132,60,31,24,24,113,134,65,51,10,21,110,29,115,29,19,173,72,19,192,
209,60,96,24,120,163,145,4,24,24,139,61,122,81,77,192,181,19,11,29,120,67,7,94,120,132,31,29,168,192,48,141,99,120,43,61,52,143,61,80,40,128,35,16,1,55,168,5,108,137,19,11,8,17,252,68,47,5,192,211,
29,24,43,2,118,101,163,89,31,40,217,79,53,168,8,83,360,61,27,61,43,17,156,143,112,201,19,5,24,53,91,48,48,29,91,120,120,13,227,13,126,48,13,208,72,163,29,331,29,163,125,163,29,116,28,136,80,48,19,354,
30,113,175,17,50,42,40,163,72,5,19,173,221,19,11,13,12,88,70,14,80,115,5,43,69,51,29,11,63,154,79,101,67,29,187,90,30,57,199,61,19,221,8,13,70,24,336,61,11,10,6,24,109,61,175,172,19,192,29,96,
96,36,41,91,120,43,89,31,197,60,79,61,9,159,51,32,29,120,43,29,32,112,83,13,40,51,90,6,96,5,115,147,21,5,140,28,24,43,10,90,49,48,29,211,547,221,12,55,5,19,144,29,74,65,82,7,300,8,112,43,
5,72,43,29,227,13,67,41,60,19,77,24,283,149,24,83]
private def b3_s : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(51503,72,19952,40920,2,[(2,4),(29,1),(43,1)]),
(53695,142,588,1596,2,[(2,2),(3,1),(7,2)]),
(56436,131,6248,12960,2,[(2,3),(11,1),(71,1)])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem band3_ok (m n : ℕ) (hm_lo : 128 ≤ m) (hm_lt : m < 1024)
    (hn_lo : 41741 ≤ n) (hn_hi : n < 68341) (hna : n < a (m + 1)) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b :=
  band_sound 60480 50400 55440 65520 128 41741 68341 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    b3_g1 b3_g2 b3_g3 b3_g4 b3_u1 b3_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m n hm_lo hm_lt hn_lo hn_hi hna

-- Band 4: m in [160, 200), n in [68341, 111587)
private def b4_g1 : List (ℕ × ℕ × List ℕ) := [
(140,336,[156,1,1,1]),
(144,403,[144,1,1,1,1,1,1,2,2,1,1,1,1,1]),
(160,378,[141,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]),
(168,480,[112,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,3]),
(180,546,[77,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,2,1,1,2,2,1,1,1,3,1,1,2,1,1,1,4,
1,2,3,2,2]),
(192,508,[78,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,3,1,1,1,1,1,3,1,3,
8,1,1]),
(210,576,[1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,4,2,1,1,1,1,2,1,1,1,1,1,10,2,1,1,2,2,1,1,3,3,1,1,1,1,3,2,1,4,2,1,3,2,2,
2,1,1,1,1,3,1,1,1,1,1,1,2,2,1,1,1,2,2,1,1,1,2,1,3,1,2,1,2,3,2,2,3,1,3,2,1,4,2]),
(216,600,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,3,1,1,1,1,1,2,1,1,1,2,1,1,2,1,2,1,1,1,1,1,1,1,3,1,1,2,1,1,2,1,1,2,
2,1,1,1,2,1,1,1,1,3,1,1,2,2,3,1,1,1,1,2,1,1,2,2,1,2,3,1,2,3,2,1,1,3,2,1,1,1,4,2,3,2,4,2,4]),
(224,504,[1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,
3,3,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,2,1,1,1,2,2,1,9,1,5,2,1,1,1,1,1,2,1,2,1,1,2,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,2,3,
1]),
(240,744,[1,1,1,1,1,1,1,2,2,1,1,2,5,1,1,1,1,3,3,3,1,1,1,1,2,2,1,3,2,1,3,1,5,1,3,1,1,4,5,2,3,4,6,1,1,6,1,3,3,2,1,3,1,4,1,11,1,1,1,2,
28]),
(252,728,[2,1,2,1,1,2,1,1,2,1,1,4,1,1,1,1,1,1,1,1,1,1,3,6,1,1,2,1,1,2,1,1,4,1,1,3,9,12,6,2,4,4,2,1,2,3,1,2,6,2,6,1,3,2,2,9,2,1,3,2,
4,1,9]),
(270,720,[2,2,1,1,1,1,1,2,2,1,7,1,1,2,2,2,1,9,8,1,2,1,1,4,1,6,1,33,1,1,4,1,1,2,2,2,1,1,3,3,6,1,1,1,2,24]),
(280,720,[1,1,5,2,2,9,1,3,8,2,1,4,2,3,10,5,1,2,3,1,7,1,3,4,6,2,2,1,1,3,3,8,6,2,3,3,4,8,2,1,6,9]),
(288,819,[3,1,3,4,2,2,1,2,2,2,3,1,1,1,2,2,2,4,1,1,2,2,3,4,1,1,17,5,1,3,2,5,2,9,1,6,15,1,9,7]),
(320,762,[1,1,1,4,4,9,3,10,2,6,1,13,6,1,1,1,1,3,1,3,1,8,6,2,3,3,1,1,3,14,2,2,7,4,3,1,1,3]),
(336,992,[3,2,4,15,8,6,2,35,11,19]),
(360,1170,[24,27,2,4,17]),
(378,960,[2,2,2,1,1,4,1,1,2,2,1,6,2,1,3,6,2,5,4,2,7,11,8,6,15,1,5,4,1,3,9,1,2,1,1,1,1,5,2,2,2])
]
private def b4_g2 : List (ℕ × ℕ × List ℕ) := [
(150,372,[150,5,2,1]),
(200,465,[89,3,1,2,1,1,2,1,1,8,5,1,1,1,1,7,2,5,1,8,1,1,4,2,7,2]),
(300,868,[5,16,1,5,10,12,8,5,24,4,9,4,2,2,2,14,4]),
(400,961,[1,2,4,16,2,2,1,4,3,6,18,2,1,12,7,6]),
(450,1209,[2,8,89,4,1,3,4,2,9,2,1,2]),
(700,1736,[53,9,1,3,7,4,4,14,4,12,21,7,10])
]
private def b4_g3 : List (ℕ × ℕ × List ℕ) := [
(132,336,[159]),
(176,372,[134,3,3,2,4,1,1,1,1,3,1,3,1]),
(198,468,[92,5,1,1,4,1,3,1,2,3,6,1,3,1,2,1,1,1,1,6]),
(220,504,[21,3,3,3,5,6,10,2,8,1,1,3,2,5,8,5,6,3,6,8,2,4,3,7,2,5,2,1,14]),
(264,720,[3,2,4,13,1,2,15,11,19,6,21,6,2,15,9]),
(308,672,[5,7,9,2,1,2,2,5,1,7,3,2,1,6,6,3,6,1,2,4,2,16,3,5,2,11,6,13,4,2]),
(330,864,[2,4,15,77,7,20,1]),
(396,1092,[38,13,2,4]),
(440,1080,[2,1]),
(462,1152,[8,5,33,1,29,13,19,17,4])
]
private def b4_g4 : List (ℕ × ℕ × List ℕ) := [
(208,434,[96,9,12,2,10,2,2,1,8,16]),
(234,546,[2,5,7,8,7,21,49,5,1,2,12,2,5,1]),
(260,588,[53,8,4,16,5,49,16,5]),
(364,784,[13,14,20,45,21,2,37]),
(546,1344,[111,13])
]
private def b4_u1 : List ℕ := [0,15,27,53,29,115,97,210,210,9,31,30,378,160,22,96,101,192,61,40,14,216,5,11,61,240,120,60,119,8,96,16,60,164,150,100,38,101,17,266,154,43,50,118,53,56,3,31,78,38,10,38,23,149,133,1,30,99,14,143,
80,154,110,16,2,12,79,11,27,11,111,67,101,72,11,13,23,1,43,240,120,82,38,29,84,36,187,4,47,31,19,13,83,203,74,16,14,40,110,54,132,48,41,71,37,24,61,11,29,38,113,31,226,103,60,115,30,142,38,11,
11,61,61,78,154,127,12,48,13,6,48,113,193,30,149,77,110,48,485,7,124,37,53,19,187,7,41,53,72,43,58,79,31,113,84,192,29,86,96,30,90,77,12,1,29,30,70,31,187,19,101,109,54,16,1,73,30,10,110,113,
97,40,55,145,347,29,14,18,11,11,30,56,143,67,2,46,3,31,38,77,23,1,142,110,31,130,20,76,30,53,27,53,29,139,115,48,186,184,30,37,43,17,127,96,76,164,40,109,49,52,139,48,29,203,67,61,29,211,7,132,
17,31,112,8,101,11,13,61,6,34,110,197,53,17,122,30,85,53,163,16,73,60,349,11,29,19,19,144,120,29,91,29,84,97,84,11,31,101,193,210,29,1,52,115,13,40,17,2,11,25,88,164,283,256,80,82,32,40,14,195,
21,16,170,33,31,187,72,29,78,104,17,1,222,226,24,139,17,391,19,64,56,30,71,7,46,56,119,31,10,38,53,60,52,140,1,30,197,29,110,70,84,14,29,67,16,142,39,72,168,72,47,44,96,220,44,10,110,29,70,14,
85,12,40,90,49,29,19,29,331,13,30,29,11,170,95,31,48,221,11,2,11,29,38,34,110,96,101,70,21,162,84,23,115,42,6,5,72,61,11,240,108,1,40,19,13,6,48,113,132,61,30,149,37,40,110,48,5,29,7,247,
204,183,31,30,73,151,154,160,22,96,101,192,101,14,29,97,78,12,5,11,61,12,1,227,70,50,19,210,54,16,60,14,40,110,210,40,139,61,376,14,29,41,9,118,53,59,109,38,10,61,282,31,130,126,32,45,3,154,126,56,
37,11,27,122,67,101,53,19,11,37,43,17,73,27,123,240,29,11,73,36,187,4,38,6,34,19,299,90,54,164,132,17,31,41,71,61,60,1,11,29,14,18,6,113,31,219,7,24,139,30,85,29,67,125,11,61,139,197,96,48,
19,90,71,103,120,149,61,126,197,307,29,1,52,68,47,13,40,17,2,187,7,94,72,101,79,31,197,112,80,29,86,216,77,42,30,37,33,31,187,120,163,16,1,1,222,113,137,38,17,367,125,29,43,11,86,143,67,2,2,44,
34,38,48,53,60,73,9,58,52,1,30,99,127,30,80,53,29,115,24,43,18,12,90,89,311,13,24,43,240,76,126,38,149,49,52,139,48,13,16,67,136,67,61,13,16,14,82,68,47,7,6,126,48,112,37,72,11,13,67,34,
110,150,47,70,21,101,61,54,53,115,4,38,6,16,133,221,128,11,29,19,19,48,96,149,61,30,29,84,73,102,17,20,11,48,53,235,197,67,64,37,53,19,11,25,35,13,40,164,115,168,113,143,80,82,72,14,29,187,16,73,
1,3,126,31,187,19,53,29,182,17,73,30,120,159,51,40,139,144,264,19,24,18,22,86,71,7,46,175,31,10,67,24,252,31,150,47,29,110,70,84,14,112,181,72,37,131,53,19,91,90,6,48,172,164,29,70,14,73,12,52,
90,38,11,29,19,29,331,72,11,265,31,17,31,221,11,1,1,11,29,14,18,6,34,17,93,96,101,53,17,290,43,120,5,72,72,240,24,43,42,40,19,19,90,71,103,29,91,149]
private def b4_s : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(72916,129,15224,31320,2,[(2,3),(11,1),(173,1)]),
(73836,125,17112,46080,2,[(2,3),(3,1),(23,1),(31,1)]),
(75456,163,2124,5460,2,[(2,2),(3,2),(59,1)]),
(75695,120,19734,48384,2,[(2,1),(3,1),(11,1),(13,1),(23,1)]),
(75724,91,28072,59850,2,[(2,3),(11,2),(29,1)]),
(78023,158,5780,12894,2,[(2,2),(5,1),(17,2)]),
(86255,164,7038,16848,2,[(2,1),(3,2),(17,1),(23,1)]),
(89466,167,7168,16376,2,[(2,10),(7,1)]),
(94175,168,9024,24384,2,[(2,6),(3,1),(47,1)]),
(94626,55,44144,89280,2,[(2,4),(31,1),(89,1)]),
(97295,168,10584,34200,2,[(2,3),(3,3),(7,2)]),
(98543,164,13182,28560,2,[(2,1),(3,1),(13,3)]),
(99245,188,920,2160,2,[(2,3),(5,1),(23,1)]),
(99562,187,1640,3780,2,[(2,3),(5,1),(41,1)]),
(101376,185,3660,10416,2,[(2,2),(3,1),(5,1),(61,1)]),
(103644,179,8064,26520,2,[(2,7),(3,2),(7,1)]),
(103866,187,3792,9920,2,[(2,4),(3,1),(79,1)]),
(106176,185,6060,17136,2,[(2,2),(3,1),(5,1),(101,1)]),
(106355,164,17088,45720,2,[(2,6),(3,1),(89,1)]),
(106986,167,15928,32760,2,[(2,3),(11,1),(181,1)]),
(107424,179,9954,24960,2,[(2,1),(3,2),(7,1),(79,1)]),
(108599,168,16236,45864,2,[(2,2),(3,2),(11,1),(41,1)])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem band4_ok (m n : ℕ) (hm_lo : 160 ≤ m) (hm_lt : m < 1024)
    (hn_lo : 68341 ≤ n) (hn_hi : n < 111587) (hna : n < a (m + 1)) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b :=
  band_sound 60480 50400 55440 65520 160 68341 111587 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    b4_g1 b4_g2 b4_g3 b4_g4 b4_u1 b4_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m n hm_lo hm_lt hn_lo hn_hi hna

-- Band 5: m in [200, 256), n in [111587, 191755)
private def b5_g1 : List (ℕ × ℕ × List ℕ) := [
(180,546,[185,1,1,1,1,1,1,1,1,1,1,1,1,1,1]),
(192,508,[185,1,1,1,1,1,2,1,1,1,1,1,1,1]),
(210,576,[163,1,1,1,1,1,1,1,1,1,2,1,1,3,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1]),
(216,600,[154,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1]),
(224,504,[171,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1]),
(240,744,[76,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,2,
1,1,3,1,1,2,1,3,2,2,2,2,1,1,1,1,1,1,1,2,1,2,1,1,1,5,1,1,1,1,1,1,5,2,2]),
(252,728,[62,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,2,1,1,2,1,1,1,1,1,5,1,
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,3,3,3,1,1,1,1,2,1,1,1,1,1,2,2,1,1,1,1,1,2,1,3,6,1,1,2,1]),
(270,720,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,2,1,3,1,1,1,1,2,1,1,1,1,
2,1,4,4,1,1,3,1,2,1,2,2,1,1,1,1,1,1,1,1,1,1,1,4,2,1,1,1,1,1,2,1,2,1,3,1,2,1,1,2,1,2,2,8,1,2,4,1,2,2,7,1,1,1,2,3,2,1,1,1,
1,1,1,1,2,2,1,1,3,2,3]),
(280,720,[1,1,1,2,2,1,1,1,2,1,2,4,1,1,1,1,1,1,2,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,2,
4,5,1,2,1,2,1,1,1,1,1,2,5,1,2,2,1,1,2,1,1,3,2,1,2,2,1,2,1,3,1,1,1,5,2,4,1,1,1,1,1,1,4,1,1,1,4,1,1,2,2,1,6,1,2,1,2,1,3,1,
2,2,6,2]),
(288,819,[1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,2,1,1,1,1,2,2,2,4,1,1,1,1,2,1,1,1,3,1,1,1,1,3,2,1,3,1,2,3,1,2,1,1,1,1,1,2,2,1,4,
1,1,2,4,3,4,3,2,2,1,4,1,4,1,1,3,4,2,1,6,4,1,1,2,4,7,3,4,2,1,2,1,3,8,1,1,6,1,4,1,5]),
(320,762,[1,1,1,1,1,2,1,2,1,1,1,2,4,1,1,1,1,1,3,1,4,3,1,1,2,2,1,1,1,1,2,2,1,1,1,1,2,2,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,4,1,6,4,2,
2,1,2,1,2,5,4,2,1,2,2,5,2,2,1,4,1,1,3,4,1,1,1,2,2,1,1,1,5,2,3,6,7,1,2,1,1,1,5,1,1,2,1,1,5,1,1,1]),
(336,992,[3,2,1,3,4,6,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,2,2,2,2,1,2,1,1,2,1,1,1,3,3,2,3,6,3,3,9,4,1,1,17,5,1,8,9,1,3,2,27,1,3,24]),
(360,1170,[1,1,1,2,2,3,3,7,1,2,7,1,3,3,1,1,1,5,2,4,1,5,6,3,7,8,6,3,35,17,14,9,3,7,4]),
(378,960,[2,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,4,1,1,1,1,4,2,1,1,1,1,4,3,6,5,2,5,1,2,2,2,8,8,4,1,1,4,3,1,8,1,4,
1,8,2,2,24,3,2,4,1,2,2,1,1,18]),
(420,1344,[2,5,6,8,1,2,3,10,12,11,2,1,14,34,2,5,3,11,4,9,2,8]),
(432,1240,[5,2,2,2,2,1,2,2,4,3,3,4,2,4,1,3,5,4,2,1,3,2,5,2,2,7,1,10,2,9,23,3,3,1,3,6]),
(448,1016,[13,10,1,1,3,6,2,4,2,1,2,2,1,5,2,2,1,1,1,1,1,1,2,1,8,1,2,1,3,11,1,3,9,8,1,1,3,2,3,14,3,1,1,1,2,1,2,1,3,3,9,3,2]),
(480,1512,[13,7,3,16,18,2,10,3]),
(504,1560,[3,3,19,1,1,13,14]),
(630,1872,[2,10,2,7,6,7,48,8,7,11,3,2,6,5,2,3,33])
]
private def b5_g2 : List (ℕ × ℕ × List ℕ) := [
(200,465,[190,3,1,2,1,2]),
(300,868,[1,1,1,2,2,1,2,2,1,6,2,1,1,1,6,2,5,1,1,5,5,2,2,4,3,5,3,7,11,4,1,1,1,3,7,2,2,2,4,2,8,3,1,15,1,1,11,3,6,1,21,1,9]),
(400,961,[1,1,5,4,9,3,1,8,7,2,3,15,2,2,2,1,2,2,2,1,4,4,5,1,2,3,1,3,1,2,28,5,3,6,1,1,7,6,2,9,3,4,1,3,2,1,1,4,1,1]),
(450,1209,[2,8,11,9,27,7,33,2,4,2,4,2,2,6,5,1,1,3,1,35,4,1,3,1,1,3,1,2,3,1,1,10]),
(700,1736,[2,30,28,2,1,4,5,3,20,16,4,3,19,2,10,8,6,19,15]),
(1050,2976,[2,19,2,80,34])
]
private def b5_g3 : List (ℕ × ℕ × List ℕ) := [
(198,468,[195,1]),
(220,504,[174,1,2,1,1,1,2,1,3,1,2,1,1,2,4,2]),
(264,720,[30,1,3,2,2,1,1,4,3,4,1,1,2,13,2,2,3,5,2,4,2,2,2,12,4,2,3,1,6,3,11,31,1,1,1,3,2,14,11]),
(308,672,[6,6,1,10,1,7,1,1,1,2,2,3,1,1,3,1,6,2,2,2,1,2,1,4,1,3,1,2,1,2,8,11,9,13,4,15,2,1,2,3,2,2,2,1,4,7,7,12,15,1]),
(330,864,[2,18,1,3,3,3,19,54,2,4,11,6,1,2,1,34,1,4,5,4,1,4,2,1,10,1]),
(396,1092,[7,6,7,2,16,4,9,31,45,39]),
(440,1080,[1,6,52,3,11,20,2,23,9,6,23,2,9]),
(462,1152,[6,3,4,1,5,11,40,6,8,14,5,5,3,18,2,35,2,2,1,1,24]),
(528,1488,[7,16])
]
private def b5_g4 : List (ℕ × ℕ × List ℕ) := [
(234,546,[166,1,1,2,1,2,1,2,1,19]),
(260,588,[151,5,21,6,3,1,10,2]),
(312,840,[7,13,2,1,21,3,21,52,9,36]),
(364,784,[14,14,10,8,3,14,4,90,40]),
(390,1008,[21,86]),
(468,1274,[98]),
(520,1260,[23,18]),
(546,1344,[14,156])
]
private def b5_u1 : List ℕ := [0,15,7,43,59,59,91,41,92,139,168,125,113,34,218,13,209,157,60,132,163,64,181,36,6,100,98,299,8,96,76,108,12,128,180,15,97,253,91,149,41,19,161,59,31,126,61,78,11,23,33,4,164,99,181,79,59,59,392,67,
101,52,31,13,16,7,30,30,72,29,40,83,16,23,163,67,147,81,83,38,9,79,38,165,29,115,13,14,47,210,12,67,280,13,40,171,85,83,58,68,126,256,60,61,5,6,102,180,19,107,13,149,6,95,201,197,112,157,134,9,
20,408,432,43,48,16,73,31,309,168,27,101,4,7,120,61,42,1,29,60,10,48,189,172,84,37,91,77,211,96,41,11,60,13,160,320,224,4,36,16,27,51,165,4,143,141,99,31,127,52,50,59,2,57,152,72,516,223,25,51,
60,32,112,59,98,67,16,60,36,13,77,86,40,24,53,127,1,29,7,6,41,157,22,122,155,120,13,16,139,29,73,39,112,67,3,92,97,48,232,66,7,31,29,60,220,320,10,158,72,287,43,59,59,31,188,173,139,29,67,5,
24,7,5,101,71,392,228,121,126,48,77,107,103,90,10,170,71,78,251,127,44,293,307,197,83,30,127,53,19,11,29,157,61,17,48,47,30,171,136,32,29,29,83,195,96,9,7,421,83,29,7,60,72,181,47,44,89,60,311,38,
88,38,194,99,43,40,168,128,130,163,240,71,30,38,29,29,150,13,31,129,67,27,29,4,126,52,15,41,75,105,126,128,232,104,269,40,50,118,132,20,91,76,263,158,86,195,78,32,269,67,16,13,96,227,181,16,26,1,99,98,
70,241,92,29,11,36,108,320,15,37,60,30,50,48,336,29,203,21,47,9,157,61,78,11,23,45,156,29,11,59,31,203,26,59,59,152,43,24,173,67,101,52,31,25,71,1,71,29,40,2,81,39,33,64,133,147,164,38,88,86,
40,37,40,29,98,30,13,48,222,67,280,13,40,51,120,27,19,39,83,58,67,1,214,92,136,32,29,5,295,12,24,16,67,13,149,101,50,36,72,179,32,141,157,38,4,60,41,87,341,67,142,223,42,138,31,29,60,143,77,69,
99,27,101,11,13,43,64,61,42,30,60,10,573,124,128,180,5,11,13,12,71,13,160,51,16,253,41,180,59,27,4,336,164,99,37,173,50,59,59,132,231,293,23,124,160,76,92,29,5,295,7,76,36,13,77,203,128,16,13,14,
40,128,29,209,90,120,13,11,5,280,15,30,67,162,17,44,84,168,4,60,66,6,61,41,19,161,254,135,33,168,29,251,79,4,114,152,91,76,73,67,101,22,50,36,72,295,64,280,117,211,232,77,26,1,89,10,170,67,82,22,
189,40,51,279,9,126,93,19,293,98,83,37,120,35,21,4,7,5,11,13,7,9,157,61,17,8,4,83,30,15,156,130,38,29,29,83,69,42,84,112,13,67,341,83,96,72,56,15,153,4,60,133,70,241,23,15,88,150,13,69,
99,42,41,65,103,128,5,125,126,37,43,48,166,122,29,29,38,3,26,96,160,51,16,186,67,116,112,36,16,27,40,600,121]
private def b5_s : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(124110,137,37808,78120,2,[(2,4),(17,1),(139,1)]),
(187642,251,1968,5208,2,[(2,4),(3,1),(41,1)]),
(188706,253,896,2040,2,[(2,7),(7,1)]),
(134274,215,1768,3780,2,[(2,3),(13,1),(17,1)]),
(141142,215,5202,11973,2,[(2,1),(3,2),(17,2)]),
(141935,208,10152,28800,2,[(2,3),(3,3),(47,1)]),
(154530,229,2128,4960,2,[(2,4),(7,1),(19,1)]),
(157066,231,1944,5460,2,[(2,3),(3,5)]),
(159095,226,6570,17316,2,[(2,1),(3,2),(5,1),(73,1)]),
(161122,229,5424,14136,2,[(2,4),(3,1),(113,1)]),
(167542,231,7182,19200,2,[(2,1),(3,3),(7,1),(19,1)]),
(172103,236,5772,14896,2,[(2,2),(3,1),(13,1),(37,1)]),
(115935,166,20898,48048,2,[(2,1),(3,5),(43,1)]),
(176735,226,15390,43560,2,[(2,1),(3,4),(5,1),(19,1)]),
(117646,61,54832,111600,2,[(2,4),(23,1),(149,1)]),
(119375,202,2664,7410,2,[(2,3),(3,2),(37,1)])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem band5_ok (m n : ℕ) (hm_lo : 200 ≤ m) (hm_lt : m < 1024)
    (hn_lo : 111587 ≤ n) (hn_hi : n < 191755) (hna : n < a (m + 1)) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b :=
  band_sound 60480 50400 55440 65520 200 111587 191755 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    b5_g1 b5_g2 b5_g3 b5_g4 b5_u1 b5_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m n hm_lo hm_lt hn_lo hn_hi hna

-- Band 6: m in [256, 320), n in [191755, 312153)
private def b6_g1 : List (ℕ × ℕ × List ℕ) := [
(216,600,[251,1,1,1,1]),
(240,744,[217,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,2,1,1]),
(252,728,[214,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,2]),
(270,720,[205,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,2,1,2,3,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1]),
(280,720,[199,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1]),
(288,819,[168,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,2,1,2,1,1,1,1,1,4,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,
2,1,1,1,1,1,1,1,2,2,2,1,1,1]),
(320,762,[160,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,
2,1,1,1,1,1,2,2,1,1,1,1,2,1,1,1,1,1,2,2,1,1]),
(336,992,[1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,
1,2,2,1,1,1,2,1,2,3,2,2,3,1,1,1,2,1,1,1,1,1,1,2,1,2,1,1,1,1,5,1,1,4,2,1,2,2,2,1,2,1,1,1,1,2,1,1,2,2,1,1,2,2,3,2,3,5,2,1,
2,1,2,3,3,1,1,2,1,1,4,3,1,2,4,1,2,2,4,2,1,1,1,5,1,5,1,1,1,1,2,1,1,1,2,2,1,4,2,1,4,2,2,2]),
(360,1170,[1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,2,4,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,
1,2,1,1,3,2,1,1,1,1,1,2,1,2,1,1,1,2,1,4,1,1,1,1,2,2,1,3,2,1,1,1,3,2,2,2,1,1,2,1,1,1,3,2,3,2,2,1,3,2,2,1,2,1,1,1,8,1,1,1,
4,1,1,1,1,1,1,1,1,2,1,3,1,2,3,2,2,1,1,3,1,4,1,5,4,6,8,6,13,1]),
(378,960,[2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,2,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,2,1,2,1,1,1,1,1,1,1,1,
1,2,1,1,1,1,1,1,1,1,1,4,5,2,1,1,1,1,1,1,1,1,1,2,1,1,1,3,1,1,1,2,3,1,1,2,1,1,2,3,2,1,1,1,1,2,1,1,2,3,1,2,1,3,1,1,1,2,1,1,
2,1,1,1,3,1,1,2,1,2,2,1,1,2,2,2,1,2,6,3,2,1,2,2,2,1,2,1,2,1,1,1,5,2,1,9,8,1,3,1,1,3,2,1]),
(420,1344,[2,1,2,1,1,5,1,1,3,3,1,3,3,5,1,6,4,1,1,6,3,2,1,1,2,2,1,1,2,5,1,2,3,17,2,3,4,2,3,1,2,2,1,1,1,2,2,2,1,4,3,2,3,3,1,1,4,1,1,1,
3,2,3,3,6,6,4,2,3,2,1,5,3,3,3,1,4,2,2,1,2,5,1,2,1,7,1,1,3,1,4,8,7,5]),
(432,1240,[2,1,1,1,1,1,1,1,1,1,2,1,4,2,2,2,1,1,2,4,1,1,1,1,4,2,2,2,1,3,1,1,1,1,2,1,1,2,2,1,1,2,2,2,2,1,1,2,1,3,1,2,3,2,2,2,2,1,1,3,
1,5,3,4,1,1,2,6,1,2,1,1,2,1,1,5,1,2,1,2,2,2,2,1,1,2,2,8,1,2,3,5,2,4,1,2,2,3,1,4,2,3,1,1,1,8,1,3,3,2,2,1,8,1,2,9,2,2,1,4]),
(448,1016,[1,1,1,1,1,2,2,1,1,1,1,1,5,1,2,1,1,1,3,1,4,1,1,1,1,2,2,1,1,1,3,1,3,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,3,2,1,1,1,3,1,4,3,2,2,
1,2,1,5,3,7,1,1,1,5,3,1,1,1,1,3,2,3,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,2,2,3,2,2,2,1,1,1,2,5,1,1,1,4,7,1,3,3,3,2,3,1,2,1,2,
2,2,2,4,2,2,1,3,4,1,4,4,1,6,2,2,1]),
(480,1512,[1,3,2,7,6,1,3,1,4,2,11,2,8,1,5,1,1,1,1,1,6,1,3,1,4,3,1,1,7,1,1,3,1,1,6,2,3,6,3,6,1,4,12,1,2,1,1,7,5,2,4,3,14,1,4,1,2,4,1,3,
2,6,7,5]),
(504,1560,[3,3,3,24,1,11,9,3,3,32,4,12,5,10,1,3,5,2,2,2,6,4,20,11,8,6,12,2,1,1,3]),
(540,1680,[1,1,1,14,4,2,7,8,1,18,6,3,14,2,1,3,2,2,4,4,2,2,7,6,8,5,18,4,2,2,1,11,12,7,13]),
(560,1488,[7,5,1,11,1,3,1,5,5,2,2,1,3,4,2,2,4,2,1,1,4,2,1,5,2,10,2,5,19,1,1,8,9,13,1,1,2,1,1,5,1,7,4,21,2,6]),
(576,1651,[4,3,2,11,2,3,14,1,2,3,2,3,1,2,1,2,1,3,12,1,2,1,3,3,2,3,3,2,4,8,9,5,9,9,3,1,2,6,10,4,2]),
(630,1872,[46,12,4,8,9,21,11,2,6,1,5,17,19,13,1,9,8,1,18,18,17])
]
private def b6_g2 : List (ℕ × ℕ × List ℕ) := [
(300,868,[142,2,2,1,1,1,3,1,1,1,1,2,6,2,1,1,2,2,2,1,6,2,3,1,8,1,1,2,1,2,1,3,2,2,2,1,1,1,1,1,2,3,2,2,3,1,2,3,7,2,1,9,1]),
(400,961,[1,2,1,1,2,1,1,1,1,2,3,4,2,1,1,1,2,1,4,9,2,1,6,1,2,2,2,2,2,2,1,1,1,1,1,1,1,2,1,2,1,1,9,1,1,1,2,2,1,2,4,13,4,8,2,6,6,2,1,1,
10,1,2,2,9,6,1,1,3,2,7,6,3,3,4,4,1,2,7,6,2,1,5,2,3,4,6,4]),
(450,1209,[2,4,4,11,1,2,6,26,1,1,5,1,2,6,14,3,1,1,6,2,1,3,2,1,10,3,1,2,3,1,3,1,7,15,5,6,11,1,3,1,1,1,3,4,2,5,1,8,3,4,2,13,4,5,7,4,6]),
(600,1860,[1,2,54,49,20]),
(700,1736,[23,1,15,5,9,9,4,11,41,16,5,8,4,2,5,12,12,27,1,24,1,7,3,4,5]),
(1050,2976,[21,82,11,16,7,15,22,5,9,8,58])
]
private def b6_g3 : List (ℕ × ℕ × List ℕ) := [
(264,720,[210,1,1,2,3,2,1,2,1,1,1,1,2,2,3,3,4,2,2,1,4,1,1,3,1]),
(308,672,[197,1,4,4,2,1,5,1,1,1,1,1,3,1,1,2,1,2,2,10,1,3,3,1,2,1,1,1]),
(330,864,[105,2,1,2,1,1,2,2,2,5,2,1,1,3,1,9,2,8,3,7,6,3,5,3,1,1,6,1,2,2,5,1,1,1,5,2,6,2,5,8,4,3,9,4,2,5,1,1]),
(396,1092,[2,2,3,3,2,1,1,4,2,12,2,2,2,2,2,8,1,3,12,2,2,2,1,1,2,10,1,4,1,6,4,2,2,7,6,4,3,1,3,2,4,4,2,6,4,10,2,2,2,2,12,14,4,4,3,15,3,1,2,3,
17,1,1,1,1]),
(440,1080,[3,4,25,9,3,7,10,2,2,2,1,2,3,4,12,4,5,6,12,2,14,2,13,2,7,1,1,16,20,16,30,6,3]),
(462,1152,[4,8,6,15,4,45,12,4,1,4,26,9,7,23,2,2,27,12,26]),
(528,1488,[26,8,10,7,1,1,15,59]),
(616,1440,[23,24,4,19,3,60,3]),
(660,2016,[30]),
(990,2808,[2,19,78]),
(1540,4032,[107,32,43])
]
private def b6_g4 : List (ℕ × ℕ × List ℕ) := [
(260,588,[245]),
(312,840,[142,26,19,15,15,1,2,5,11,13]),
(364,784,[132,1,6,2,6,10,72,22]),
(390,1008,[58,2,82,8,19,12,45]),
(468,1274,[8,20,95,44,29,4,40]),
(520,1260,[77]),
(546,1344,[12,7,151,61]),
(728,1680,[34]),
(1820,4704,[62])
]
private def b6_u1 : List ℕ := [15,7,43,118,27,52,61,139,169,120,246,12,14,27,13,108,31,16,42,306,84,53,61,83,16,40,179,48,80,15,1,145,388,127,17,107,140,1,18,176,30,195,53,240,14,29,197,56,56,7,20,181,10,89,60,44,149,287,9,34,
30,88,69,14,23,89,37,215,1,64,48,96,16,168,40,230,116,313,168,127,41,24,75,42,70,4,134,208,9,106,29,96,40,3,195,58,139,40,53,200,155,42,83,7,35,1,148,49,103,9,27,181,10,157,36,109,156,59,5,91,
9,51,106,2,36,267,81,84,49,4,48,67,29,23,104,43,94,157,22,404,59,15,130,336,84,1,62,242,157,18,65,48,32,11,149,56,179,5,194,29,12,293,14,282,83,96,240,4,53,138,2,280,16,34,99,19,232,35,203,209,
161,40,108,47,191,313,125,16,27,165,102,68,1,205,215,104,9,50,286,67,7,161,3,11,81,97,48,53,157,22,61,43,26,241,33,9,7,62,59,67,13,159,44,149,56,231,43,118,106,34,139,62,107,112,96,16,142,26,27,13,
108,46,349,145,53,253,65,13,87,17,11,15,1,29,210,150,9,135,13,23,60,40,3,48,16,131,58,74,110,118,117,4,289,7,36,43,105,49,56,11,45,27,84,57,40,10,193,129,63,228,9,195,420,12,53,48,59,37,16,7,
92,12,43,694,19,127,41,112,56,12,241,120,131,53,9,68,102,61,43,5,192,56,18,94,67,53,200,40,157,83,43,145,3,188,42,54,5,87,148,195,2,175,65,40,50,109,9,27,348,97,72,24,111,104,31,12,14,179,58,22,
176,73,119,197,16,27,113,52,170,1,84,65,355,20,9,144,192,56,179,15,37,43,97,48,293,14,55,171,8,23,25,56,27,96,37,58,89,44,12,4,8,185,36,20,240,34,1,29,88,53,16,37,89,37,135,193,96,7,9,168,
40,2,106,160,78,153,160,168,47,80,67,73,25,17,26,1,43,4,134,58,181,104,9,13,23,60,40,51,147,237,3,11,204,22,4,164,42,22,61,43,300,9,99,12,57,40,203,109,156,59,105,157,38,52,140,60,15,266,96,16,
154,94,114,43,113,330,43,18,139,323,85,251,53,9,47,101,18,5,60,23,20,5,43,204,1,18,4,162,31,204,53,213,27,14,29,145,3,105,83,84,96,8,152,53,67,71,2,9,271,7,9,34,118,27,205,216,24,207,104,43,
14,40,346,122,119,53,19,125,43,165,15,12,75,274,299,29,35,92,17,136,56,56,11,7,161,45,7,43,198,157,30,53,43,197,70,33,9,27,42,54,5,80,10,133,12,12,14,22,149,28,8,19,275,1,117,83,258,171,32,16,
67,29,158,26,435,104,99,50,179,12,297,26,1,29,55,65,240,115,20,9,13,83,40,40,11,205,74,105,5,118,117,168,125,86,154,56,56,27,191,157,145,191,29,100,51,336,48,27,165,49,52,96,16,7,203,266,355,36,23,1,
144,194,142,205,111,20,109,21,80,23,60,91,149,74,94,67,3,215,10,12,53,157,83,43,378,30,12,17,67,172,193,9,166,65]
private def b6_s : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(242130,253,27608,64800,2,[(2,3),(7,1),(17,1),(29,1)]),
(304626,299,17776,37944,2,[(2,4),(11,1),(101,1)]),
(246343,274,12036,30240,2,[(2,2),(3,1),(17,1),(59,1)]),
(307462,295,23120,57102,2,[(2,4),(5,1),(17,2)]),
(254226,251,35260,77616,2,[(2,2),(5,1),(41,1),(43,1)]),
(198407,240,15928,32760,2,[(2,3),(11,1),(181,1)]),
(260610,291,3536,7812,2,[(2,4),(13,1),(17,1)]),
(203826,219,33856,70231,2,[(2,6),(23,2)]),
(209495,240,21472,46872,2,[(2,5),(11,1),(61,1)]),
(271895,298,2400,7812,2,[(2,5),(3,1),(5,2)]),
(281526,295,10152,28800,2,[(2,3),(3,3),(47,1)]),
(282450,303,2700,8680,2,[(2,2),(3,3),(5,2)]),
(225095,272,3168,9828,2,[(2,5),(3,2),(11,1)]),
(296479,286,26180,72576,2,[(2,2),(5,1),(7,1),(11,1),(17,1)]),
(236795,280,1888,3780,2,[(2,5),(59,1)])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem band6_ok (m n : ℕ) (hm_lo : 256 ≤ m) (hm_lt : m < 1024)
    (hn_lo : 191755 ≤ n) (hn_hi : n < 312153) (hna : n < a (m + 1)) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b :=
  band_sound 60480 50400 55440 65520 256 191755 312153 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    b6_g1 b6_g2 b6_g3 b6_g4 b6_u1 b6_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m n hm_lo hm_lt hn_lo hn_hi hna

-- Band 7: m in [320, 400), n in [312153, 507825)
private def b7_g1 : List (ℕ × ℕ × List ℕ) := [
(280,720,[318,1]),
(288,819,[301,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]),
(320,762,[297,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,1,1]),
(336,992,[245,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,3,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,1,1,1,1,3]),
(360,1170,[178,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,4,1,1,2,1,1,
2,1,1,1,1,2,1,1,1,1,2,3,1,4,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,2,3,2,1,2,2,2,1,2,1,1,1,1,2,3]),
(378,960,[226,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,3,1,1,
1,1,1,1,1,1,1,1,4,1,1,1,1,1,1,1,1,1,1,1,2,2,1]),
(420,1344,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,2,2,1,1,1,1,1,2,2,1,1,1,1,1,3,1,
1,1,1,1,2,2,1,1,3,2,1,2,1,1,1,2,1,1,1,1,1,1,3,1,1,1,1,1,1,2,2,1,1,1,2,2,1,1,1,2,1,1,1,1,1,2,1,1,1,1,2,1,1,2,2,1,1,1,1,1,
1,1,1,3,1,1,1,1,2,1,1,1,1,4,1,1,3,2,3,1,1,1,1,1,1,1,1,2,1,3,2,1,1,1,1,1,1,2,2,1,2,1,1,3,1,2,1,1,4,1,1,1,1,1,2,1,1,3,1,1,
3,1,2,4,3,2,3,2,3,1,3,3,1,1,1,5,1,1,4,1,2,3,2,4,1,1,1,3,1,2,2,1,1,3,1,1,3,2]),
(432,1240,[1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,1,2,1,1,1,1,1,2,1,1,1,1,3,1,1,2,2,2,1,1,1,1,1,1,1,1,1,2,2,1,1,1,2,1,1,1,1,3,1,1,1,1,2,1,1,2,1,1,4,1,1,2,1,2,2,2,2,1,
1,2,2,1,7,1,1,1,2,1,1,1,1,2,2,1,1,2,1,1,1,1,1,3,1,1,1,2,1,1,2,1,1,1,1,1,1,1,5,1,1,1,1,2,1,1,1,1,1,1,3,1,3,1,1,1,1,4,1,1,
1,1,1,1,1,2,1,2,2,1,1,1,2,2,3,2,1,4,1,1,1,3,1,1,2,1,1,1,2,1,2,2,2,1,1,2,1,2,1,1,1,3,2,4,1,2,1,1,1]),
(448,1016,[142,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,2,1,1,2,1,2,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,
1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,1,2,1,1,1,1,1,2,1,2,1,1,1,2,1,1,1,1,1,2,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,3,1,2,1,2,2,1,3,1,1,2,1,1,1,2,3,2,5,1,2]),
(480,1512,[1,2,1,1,1,1,1,1,1,1,2,1,3,3,2,1,1,3,3,1,2,1,1,2,2,4,2,2,3,1,1,3,1,1,1,1,1,1,1,1,2,1,1,2,3,1,1,3,1,1,1,1,1,1,4,1,1,1,1,1,
2,1,1,2,2,2,1,2,1,2,1,1,3,1,1,1,2,1,2,1,1,2,1,1,3,1,1,1,4,2,1,1,1,1,1,4,1,1,2,1,3,2,2,1,3,1,2,1,1,2,8,1,3,1,1,1,1,2,2,1,
3,2,1,1,4,1,4,2,2,2,2,1,2,2,2,2,1,4,6,1,2,2,1,1,4,3,1,2,1,1,1,2,1,1,5,1,1,4,1,2,7,1,8,3,2,1,1,1,4,1,5,1,1,1,2,2]),
(504,1560,[5,1,1,2,1,1,2,1,2,2,4,1,2,1,4,2,1,1,1,1,3,2,2,1,1,2,4,2,1,1,4,1,1,1,1,1,1,1,1,2,3,1,1,1,2,1,8,1,4,1,3,1,1,1,1,2,1,6,6,1,
4,1,2,1,1,3,5,1,1,4,1,1,2,2,1,1,2,1,3,3,3,3,2,1,1,1,1,2,5,3,4,2,2,6,2,1,1,2,1,2,1,3,1,2,1,1,2,3,1,2,1,3,1,2,1,1,4,1,8,1,
2,1,10,3,9,2,24,5,2,1,6,1,1,4]),
(540,1680,[1,8,2,2,1,7,1,5,1,1,4,5,14,1,4,3,1,1,4,3,4,1,1,2,3,1,1,1,4,1,2,2,2,1,6,11,1,2,1,2,5,8,1,3,5,8,2,1,3,1,2,1,7,1,1,1,5,1,2,2,
5,4,7,3,1,2,8,1,1,6,1,5,3,6,7,4,12,2,9,9,1,13,2,3,2,1,5,2,6,4,6]),
(560,1488,[3,4,4,5,4,3,1,1,3,1,5,5,4,3,1,4,2,4,2,2,1,1,2,1,2,2,7,9,1,2,13,2,1,4,4,1,2,4,1,2,2,7,2,10,1,2,2,1,1,6,1,5,1,1,1,1,1,14,5,6,
6,7,1,3,1,4,2,2,6,1,8,9,8,2,1,2,2,1,7,2,3,5,5,2,3,5,3,1,1,1,1,1,5,5,4]),
(576,1651,[7,2,1,3,1,4,4,2,1,3,5,2,10,1,1,4,2,1,3,3,1,4,1,1,5,1,1,2,3,2,1,2,2,1,3,6,13,4,1,3,1,1,4,3,1,2,2,5,1,2,1,1,1,1,2,3,16,4,1,5,
3,3,1,6,3,2,1,2,1,2,4,2,1,8,2,2,2,2,2,2,2,6,2,1,6,25,4,1,2,4,3,1,7,4,2,2,1]),
(630,1872,[14,9,8,3,24,9,12,8,10,3,3,10,6,3,2,1,1,11,1,4,4,3,3,9,5,4,5,4,5,2,6,4,3,10,10,20,25,9,6,19,6,1,4,5]),
(672,2016,[5,1,7,3,6,2,1,1,8,8,3,2,4,2,1,1,6,1,1,2,9,4,3,13,2,22,9,5,2,4,3,4,7,16,15,25,6,3,7,2,16]),
(720,2418,[9,4,9,13,10,6,12,10,13,1,4,11,3,8,14,13,4,8,4,9,3]),
(756,2240,[13,23,4,14,3,3,6,28,1,3,3,11,1,1,6,12,4,6,2,2,2,1,6,2,1,1,28,9,2,3,7,1,9,4])
]
private def b7_g2 : List (ℕ × ℕ × List ℕ) := [
(300,868,[290,2,1,2,1,2,1,2,1,1,3,2,1,1,3,1,1,4]),
(400,961,[210,1,1,3,2,3,1,2,2,1,1,3,1,2,2,1,3,1,1,2,2,1,5,3,2,2,5,2,1,1,1,2,2,2,2,1,1,3,1,4,3,4,1,1,1,1,5,2,4,3,2,2,3]),
(450,1209,[1,1,1,4,6,1,7,3,5,1,1,3,3,1,1,2,4,6,5,2,1,1,1,1,2,1,1,1,5,1,6,6,1,1,2,1,1,2,1,1,1,1,2,1,1,2,3,7,2,1,2,1,1,1,1,3,1,3,1,1,
2,2,2,2,3,2,5,3,1,1,1,2,2,6,1,3,2,2,1,2,1,1,1,4,1,1,1,4,5,1,1,2,4,1,3,3,3,9,1,2,1,4,1,10,1,1,8,2,1,1,1,7,3,1,1,3,6,12,9,7,
1,3,4,1]),
(600,1860,[3,7,20,5,10,12,1,14,5,4,5,7,3,7,2,1,8,17,9,2,2,9,1,2,2,1,10,13,3,2,6,24,25,12,4,7,3,15,3]),
(700,1736,[1,1,11,10,1,10,5,2,3,9,8,1,1,3,2,5,2,2,10,24,3,1,3,16,5,10,2,2,3,1,1,24,2,3,3,9,10,1,5,4,6,9,1,6,4,3,1,4,1,2,2,7,18,11,4,6,14]),
(800,1953,[3,8,1,10,6,13,12,8,1,1,1,1,1,2,4,5,9,7,3,4,16,2,9,5,9,8,2,27,8,1,12,5]),
(1050,2976,[17,41,2,54,23,21,16,5,1,4,12,17,41,13,37,2,3,1])
]
private def b7_g3 : List (ℕ × ℕ × List ℕ) := [
(308,672,[316,1,1]),
(330,864,[282,1,3,1,3,2,3,3,5,1,1,4,2,2,1,1]),
(396,1092,[167,1,2,6,1,4,6,1,4,1,4,1,2,2,2,3,1,1,1,4,2,1,1,2,2,1,1,1,1,4,6,4,2,4,3,1,1,1,4,11,2,3,2,2,2,3,3,2,4,2,1,2,2,4,2,2,13]),
(440,1080,[116,2,7,1,1,4,1,3,5,4,3,2,2,2,1,2,2,15,1,10,2,10,3,5,9,2,2,2,6,1,19,1,3,2,5,2,8,2,1,1,28,6,14]),
(462,1152,[1,5,6,2,3,1,1,7,2,1,1,3,1,12,8,9,3,1,1,6,8,12,2,1,1,1,4,3,1,1,3,11,2,1,2,2,43,1,2,4,1,8,2,5,1,3,14,7,4,1,3,5,1,3,9,2,14,10,5,1,
6,2,7,3,9,2,5,4,3]),
(528,1488,[3,19,4,8,1,3,7,6,1,5,9,1,15,2,8,4,1,16,14,37,4,14,28,15,10,13,6,6,12,12,11,6,10]),
(616,1440,[13,10,11,6,5,2,14,2,7,23,19,8,19,6,6,17,5,25,17,9,5,24,19,5,9,2,23,2]),
(660,2016,[24,6,27,9,37,2,112,9]),
(792,2340,[44,1,15,22,45]),
(880,2232,[9,56,24]),
(990,2808,[99,27,3,1,39,27,37,2,6,6,21]),
(1540,4032,[13,33,136,7,1])
]
private def b7_g4 : List (ℕ × ℕ × List ℕ) := [
(312,840,[293,2,2,4,1,1,16]),
(364,784,[288,8,2,1,10]),
(390,1008,[204,62,5,16,5,11,1,2,7]),
(468,1274,[11,11,14,15,15,47,10,4,37,4,19,10,18,2,2,64]),
(520,1260,[3,22,16,20,25,3,69,9,32,26,20,4,29,3]),
(546,1344,[59,52,21,107,68]),
(624,1736,[22,195,28]),
(728,1680,[34,80,20]),
(1170,3276,[126]),
(1820,4704,[139])
]
private def b7_u1 : List ℕ := [0,22,20,82,199,127,3,50,7,121,112,82,238,108,47,425,59,9,35,60,46,51,13,170,44,95,1,84,61,14,38,190,33,249,8,43,64,116,24,1,194,37,188,95,59,51,27,75,29,26,119,23,29,56,83,48,133,99,202,49,
2,43,31,96,24,56,30,7,9,30,5,29,141,30,23,89,252,1,15,47,146,94,130,108,172,240,52,51,36,101,67,47,78,31,12,26,46,277,23,13,119,84,104,41,95,9,3,170,25,132,65,40,192,61,17,23,157,83,7,5,
67,161,120,91,58,51,92,20,21,10,60,192,73,52,7,216,159,21,60,49,47,229,119,2,123,31,16,121,119,166,255,43,60,46,111,100,8,5,42,13,122,11,21,37,111,237,288,5,247,1,74,141,89,59,1,55,221,45,84,115,
124,72,11,84,85,47,120,5,190,170,83,45,95,38,72,87,92,35,53,7,65,168,69,238,13,108,47,125,43,72,244,188,148,92,96,26,142,10,19,7,49,26,141,14,2,129,155,64,85,31,24,19,176,225,121,47,37,5,22,73,
31,76,53,39,89,60,67,24,96,13,92,16,4,43,157,38,45,12,19,206,7,25,19,9,191,40,17,55,75,178,157,22,15,21,33,118,66,35,73,46,245,181,68,258,102,13,46,45,51,84,75,64,57,140,240,9,3,48,109,96,
74,120,108,62,55,96,37,99,68,233,56,47,84,133,203,147,2,31,12,125,223,224,28,37,88,21,106,16,166,142,12,57,39,41,115,4,360,14,39,51,60,108,83,66,55,12,14,46,74,239,62,57,98,238,170,27,130,105,60,87,
106,40,157,126,106,39,112,163,84,20,83,65,98,54,73,140,7,76,36,102,2,159,130,160,152,85,13,37,596,73,112,59,9,35,60,84,13,13,27,282,1,159,9,219,282,8,69,178,1,194,37,168,20,307,55,103,68,56,83,221,
59,44,12,146,49,76,106,14,102,35,29,141,53,33,1,55,252,216,204,13,108,25,147,115,177,51,36,101,67,168,13,59,96,140,41,23,132,84,16,88,41,155,122,25,197,4,36,15,225,13,40,80,77,22,22,39,7,5,348,21,
22,24,24,109,92,20,238,33,12,125,7,396,60,12,72,3,50,21,167,52,45,22,144,12,57,80,114,1,170,74,181,103,46,60,51,99,1,68,13,2,44,63,32,653,20,5,43,77,106,21,1,74,141,149,55,133,88,45,70,145,
108,83,169,19,343,9,161,2,117,9,95,38,72,179,88,7,121,181,50,201,108,47,125,239,98,66,144,53,127,60,122,119,23,10,19,7,49,26,141,14,131,104,77,123,31,43,213,95,45,216,37,5,95,31,76,69,23,29,60,60,
91,96,13,40,50,2,7,13,21,10,12,26,131,83,12,125,100,7,25,28,20,171,40,421,83,15,21,33,103,15,438,23,125,60,43,25,179,79,42,47,13,155,159,64,57,204,40,145,3,157,96,74,120,108,62,55,96,197,57,183,
56,72,335,207,33,137,223,46,206,37,35,53,127,61,52,69,142,69,195,4,164,20,229,51,106,62,204,13,59,375,37,20,48,50,286,122,27,55,180,60,65,31,84,13,40,80,77,126,106,23,128,81,82,84,168,5,93,54,43,30,
140,7,85]
private def b7_s : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(424103,350,22218,53088,2,[(2,1),(3,1),(7,1),(23,2)]),
(365106,331,14532,38976,2,[(2,2),(3,1),(7,1),(173,1)]),
(369810,339,7854,20736,2,[(2,1),(3,1),(7,1),(11,1),(17,1)]),
(312895,274,45312,122640,2,[(2,8),(3,1),(59,1)]),
(377986,331,20972,43092,2,[(2,2),(7,2),(107,1)]),
(321322,323,1380,4032,2,[(2,2),(3,1),(5,1),(23,1)]),
(407106,331,35532,107520,2,[(2,2),(3,3),(7,1),(47,1)]),
(347924,335,1456,3472,2,[(2,4),(7,1),(13,1)]),
(415170,331,39564,115024,2,[(2,2),(3,2),(7,1),(157,1)]),
(360402,339,3150,9672,2,[(2,1),(3,2),(5,2),(7,1)]),
(483835,388,4256,10080,2,[(2,5),(7,1),(19,1)])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem band7_ok (m n : ℕ) (hm_lo : 320 ≤ m) (hm_lt : m < 1024)
    (hn_lo : 312153 ≤ n) (hn_hi : n < 507825) (hna : n < a (m + 1)) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b :=
  band_sound 60480 50400 55440 65520 320 312153 507825 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    b7_g1 b7_g2 b7_g3 b7_g4 b7_u1 b7_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m n hm_lo hm_lt hn_lo hn_hi hna

-- Band 8: m in [400, 512), n in [507825, 868151)
private def b8_g1 : List (ℕ × ℕ × List ℕ) := [
(360,1170,[378,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]),
(378,960,[399]),
(420,1344,[316,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1]),
(432,1240,[330,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,3,1,1,1,
1,1,1,1,1,1,1]),
(448,1016,[364,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,4,2,1,1,1]),
(480,1512,[224,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,2,1,2,1,2,
1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,3,2,1,1,1,1,2,1,1,3,1,1,2,2,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,2,1,1,
1,1,1,1,3,1,1,2,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,2,2,1]),
(504,1560,[174,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,2,
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,2,1,1,1,1,1,1,1,2,2,1,1,1,1,2,1,1,2,1,1,1,1,2,1,1,1,2,1,2,1,2,1,1,2,1,1,1,
1,2,1,2,2,2,1,1,4,1,1,1,1,1,2,1,2,1,3,1,1,1,1,1,1,2,1,1,3,1,1,1,4,1,1,2,1,2,1,1,2,2,1,2,1,2,1,1,1,1,1,1,1,1,1,2,1,1,2,2,
2,1,1,1]),
(540,1680,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,2,1,3,1,1,1,1,2,1,1,1,
1,2,1,1,1,2,3,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,1,1,2,1,2,1,1,2,1,1,2,1,1,1,1,2,2,3,4,1,1,2,2,1,
1,1,1,1,2,1,6,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,2,1,2,1,1,1,1,1,2,4,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,
2,1,2,4,2,1,1,3,2,3,2,3,5,1,1,2,2,1,1,2,1,1,4,2,4,1,1,1,1,3,1,1,1,2,3,2,1,3,2,4,1,2,3,1,1,2,2,1,1,5,2,1,5,1,3,2,1,1,3,1,
1,1,1,2,5,2,1,1,1,1,1,1,1,2,1,1,1,1,2,2,1,1,2,2,1,2,1,1,3,1,1]),
(560,1488,[118,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,
1,1,2,1,1,2,1,3,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,2,2,2,1,1,1,3,1,2,1,1,2,2,1,2,2,1,1,1,1,1,
1,1,1,1,2,2,1,1,3,1,2,1,1,5,1,1,2,1,1,3,1,1,2,1,1,1,1,1,3,1,1,1,3,1,4,2,1,2,1,1,1,2,1,6,1,1,3,1,3,2,1,2,1,2,1,1,3,1,1,1,
2,1,1,1,3,1,2,1,1,1,2,3,1,1,1,3,1,1,2,3,2,2,1,1,3,1,1,1]),
(576,1651,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,3,3,1,1,2,2,1,1,1,1,1,1,1,2,2,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,
1,1,1,1,2,2,1,1,1,2,1,1,1,1,2,2,1,1,1,1,1,1,1,1,2,1,1,2,1,1,2,1,1,1,1,1,1,1,2,1,1,1,2,1,1,2,1,1,2,2,1,2,1,1,1,1,1,1,1,2,
1,3,3,3,1,1,2,1,1,1,2,1,1,1,1,1,2,2,1,2,1,1,2,4,1,1,1,2,1,3,2,2,2,2,1,1,3,2,1,1,1,1,2,1,1,2,3,1,2,2,1,1,2,1,1,1,1,2,1,1,
1,1,4,3,3,1,1,5,1,4,2,1,1,2,1,1,1,1,1,1,1,3,1,2,2,1,2,3,1,2,2,1,1,2,2,5,2,1,2,2,1,1,1,10,1,1,1,1,1,3,3,1,2,2,2,2,3,2,1,2,
1,2,4,4,1,1,5,1,1,3,2,2,1,1,1,1,2,1,6,2]),
(630,1872,[1,1,1,2,2,1,1,2,1,1,2,2,1,5,1,3,1,3,1,1,1,1,1,2,1,1,2,2,1,1,5,3,1,1,1,1,2,1,1,1,1,3,3,1,2,4,1,1,1,4,3,2,2,3,3,2,1,1,1,1,
3,1,1,3,2,1,1,3,1,1,1,1,2,1,1,1,4,1,1,1,1,1,1,1,1,3,3,1,1,1,1,1,1,1,1,3,1,1,3,1,6,1,1,1,2,1,3,2,1,2,1,1,1,1,1,2,1,2,2,1,
1,1,1,1,4,2,4,2,2,5,1,1,1,1,1,3,9,4,1,1,4,1,6,1,1,5,1,1,2,1,2,1,3,1,1,1,2,4,3,2,2,4,1,1,3,3,6,1,4,5,7,5,2,3,12,1,8,3,2,5,
1,4,3,1,3,1,2,3,3,3,3,1,1,1,1,1,4,1]),
(672,2016,[2,1,1,1,1,1,1,1,1,3,1,5,3,2,1,1,7,1,1,3,3,2,2,1,1,4,3,1,2,2,1,1,1,2,1,2,2,2,1,2,1,1,1,1,1,4,1,2,2,1,2,1,1,1,1,1,1,1,2,4,
4,1,1,4,4,2,1,1,2,1,2,2,3,1,1,1,2,1,1,1,1,1,1,1,3,1,1,2,1,1,5,4,2,4,1,5,2,1,5,1,6,6,1,1,1,2,2,2,1,3,2,1,3,2,1,4,1,2,2,3,
6,1,1,1,3,6,3,1,2,1,2,3,1,3,3,6,2,1,1,2,8,5,1,3,1,1,1,3,1,2,2,1,3,4,8,6,3,1,3,1,1,1,1,4,1,1,3,2,4,5,8,1,3,5,1,4,5,12,1]),
(720,2418,[4,5,4,9,1,1,3,6,8,10,3,7,1,4,3,4,4,9,1,4,9,2,1,2,2,3,1,2,3,10,1,3,10,5,4,8,8,1,7,6,1,7,1,2,3,4,1,2,2,1,4,10,24,1,9,5,3,3,4,8,
7,6,3,2,5,1,3,2,5,5,2,21,13,3,1,4,6,2,2]),
(756,2240,[2,1,2,2,2,4,1,3,2,7,2,7,1,1,5,1,2,3,1,4,1,3,3,2,1,1,2,2,5,4,4,7,6,4,2,8,4,1,1,5,1,2,1,1,2,1,5,1,1,5,3,2,4,1,8,1,1,2,1,2,
3,9,3,2,1,5,7,2,2,2,1,4,3,1,7,2,3,1,4,10,3,1,11,13,10,7,7,1,4,2,2,4,1,2,10,5,1,11,1,7,1,10,1,4,5,11,4,3,1,3,4,12]),
(840,2880,[13,3,17,6,12,8,4,11,30,4,2,4,4,4,10,8,4,14,11,26,3,5,6,15,18,7,17,26,7,2,4]),
(864,2520,[4,1,2,2,13,3,21,5,3,3,3,2,4,4,3,2,6,11,5,7,2,3,4,1,4,9,5,8,2,2,4,14,6,2,9,1,2,10,1,1,4,2,1,1,3,3,6,3,19,3,5,15,2,4,2,1,1,12,5,7,
1,3,1,3,2,8]),
(960,3048,[4,16,2,1,24,10,4,5,8,3,11,1,2,3,10,1,5,2,3,11,3,2,1,8,1,10,2,3,2,6,1,19,3,5,3,4,3,1,8,3,3,5]),
(1008,3224,[3,10,46,4,1,50,5,4,4,7,5,3,2,13,1]),
(1120,3024,[4,3,16,1,1,3,6,5,18,2,1,5,5,6,1,1,8,1,4,14,8,1])
]
private def b8_g2 : List (ℕ × ℕ × List ℕ) := [
(400,961,[391,1,1,2,1,2,1]),
(450,1209,[326,1,1,1,3,1,1,1,4,2,2,1,1,2,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,2,2,2,4,2,2,2,3,1,1,1,2,2,1,1,1,2,1,1,1,1]),
(600,1860,[2,1,5,1,1,2,1,2,4,2,1,3,10,3,1,2,8,2,2,2,2,1,3,3,1,1,1,6,2,2,3,1,1,5,2,1,1,2,5,2,3,1,1,2,1,5,2,1,4,6,1,4,1,5,3,1,2,1,4,4,
1,2,2,1,9,1,1,1,2,1,1,5,1,2,3,1,1,1,2,3,3,3,1,2,1,5,4,2,2,1,5,2,2,4,2,4,9,1,10,10,1,1,3,3,5,1,2,3,2,3,2,2,3,1,3,2,2,3,1,4,
1,6,1,2,1,7,1,7,7,3,4,4,5,3,2,1,4,8,3,1,2,4,1,5]),
(700,1736,[1,1,5,1,1,2,5,7,1,1,1,1,1,3,1,2,2,3,1,3,7,1,2,6,2,1,3,1,1,1,5,1,3,1,8,1,4,2,8,2,2,2,4,1,1,3,2,8,1,4,1,1,1,3,2,1,6,1,2,2,
1,1,2,2,1,1,10,4,9,3,4,8,2,9,1,8,2,3,1,1,5,6,1,5,4,3,1,4,1,2,2,3,3,3,16,9,5,2,4,2,7,1,3,5,10,8,15,6,6,2,3,3,13,1,8,1,2]),
(800,1953,[3,1,5,1,2,10,1,1,4,3,4,4,1,1,1,2,7,2,2,10,1,1,1,1,1,3,3,1,3,2,4,1,6,7,8,5,14,5,1,4,2,2,2,6,2,5,8,1,10,11,1,2,4,7,2,1,12,4,6,4,
1,5,5,11,3,2,2,1,4,2,11,1,1,4,11,2,1,3,9,10,4,3,2,11,7,4,1,8,2,2,4,4,2,3,4,8]),
(900,2821,[1,6,32,18,9,11,36,13,22,7,15,9,17,1,1,2,17,14,23,13,15,1,18,13,5,4]),
(1050,2976,[17,13,1,5,22,6,21,16,2,4,7,4,4,4,7,4,9,7,21,5,5,5,1,6,13,15,13,4,26,31,6,2,3,43,4,1,7,16,11])
]
private def b8_g3 : List (ℕ × ℕ × List ℕ) := [
(396,1092,[373,3,1,3,1,1,2,1,1,2,1,1,7]),
(440,1080,[357,1,4,2,1,1,1,1,1,1,1,1,1,2,2,2,1,1,4,1,1,1,1,2,1,1,2,1,1,1,1]),
(462,1152,[331,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,3,1,2,1,1,2,2,1,1,1,4,2,1,1,2,2,4,1,3,2,2,2,2,3]),
(528,1488,[174,1,5,3,1,3,2,3,1,1,1,2,3,2,1,5,2,1,1,2,1,2,1,4,2,1,1,5,2,1,2,1,4,1,2,1,2,1,1,4,12,1,2,4,2,1,2,14,4,2,1,3,1,1,3,1,1,2,2,2,
1,2,3,5,2,1,3,1,1,2,1,6,2,1,1,2,1,2,1,2,5,5,9,3,1,7,2,3,2,7,1]),
(616,1440,[5,1,1,6,1,2,4,3,1,1,1,4,4,2,3,2,2,1,2,1,1,3,2,1,5,1,1,2,2,2,1,2,4,3,5,5,2,4,3,1,6,2,9,8,2,1,2,2,5,2,1,2,1,1,1,7,3,4,23,18,
3,2,4,1,4,4,2,3,1,1,2,1,2,1,1,7,5,4,6,2,1,8,3,1,2,1,1,1,6,3,6,5,3,12,7,7,3,4,7,1,2,10,1,3,8,6,1,1,3,2,2,5,1,6,3,2,7]),
(660,2016,[2,2,3,1,4,1,4,4,2,1,14,13,2,4,5,4,5,6,12,5,1,7,4,2,14,4,6,1,7,7,1,4,3,17,6,1,3,4,2,9,1,2,2,15,5,7,5,10,15,12,15,9,6,2,5,5,4,2,20,1,
9,2,28]),
(792,2340,[5,5,3,9,13,10,6,2,4,13,17,4,5,17,1,4,8,1,10,11,10,10,11,21,14,10,1,11,59,8,33,8,2,3,2,1]),
(880,2232,[9,14,1,10,7,3,9,14,3,12,5,2,4,12,5,4,2,9,2,20,2,7,2,9,8,14,5,9,22,19,5,3,2,4,2,9,32,7,33,8]),
(924,2688,[12,26,5,17,2,4,29,6,47,4,30,15,11,9,1,2,2,2,10,6,22,21,12,1,3,2]),
(990,2808,[1,1,21,68,8,4,2,7,14,26,8,14,7,101,22,5,14,31,3,34]),
(1386,3744,[2,31,15,25,26,4,11,5,3,2,1,28,32,14,4,8,15,38]),
(1540,4032,[24,4,18,21,44,23,15,9,31,151,35,12]),
(2310,6912,[103,138])
]
private def b8_g4 : List (ℕ × ℕ × List ℕ) := [
(390,1008,[391,4]),
(468,1274,[301,2,8,16,1,2,1,1,1,5,1,2,10,3,1,2,1,5,8,14,1,11]),
(520,1260,[269,22,7,4,1,49,16,3,4,11,2,11]),
(546,1344,[222,2,2,11,20,7,9,19,4,9,5,1,5,14,1,3,1,2,1,5,1,2,1,4,5]),
(624,1736,[4,3,13,2,13,18,43,31,13,2,9,7,35,6,1,2,1,2,12,1,26,28,2,19,2,2,1,29,4,13,5,2]),
(728,1680,[1,33,2,17,9,15,1,3,8,49,4,84,3,48,14]),
(780,2352,[57,9,47,19,50,44,107,16,2]),
(936,2730,[51,107,29]),
(1040,2604,[3,21,134,71]),
(1092,3136,[115]),
(1170,3276,[113,83,161]),
(1638,4368,[2,56,102,46]),
(1820,4704,[303])
]
private def b8_u1 : List ℕ := [120,89,1,75,21,17,43,60,24,13,37,3,128,39,86,29,32,29,16,147,54,10,144,1,240,127,58,92,11,18,88,51,23,60,52,33,59,95,1,145,78,355,74,25,43,26,51,127,156,137,31,41,35,20,95,1,37,48,51,81,
60,108,3,49,181,6,24,109,10,1,23,133,36,68,30,58,38,125,10,14,56,37,9,35,51,9,300,37,39,1,128,62,50,13,58,249,59,48,47,3,346,16,68,24,89,33,141,36,42,55,14,46,13,67,16,197,7,110,2,75,
29,104,41,13,135,7,24,125,75,93,31,36,60,97,35,144,114,30,93,8,101,39,3,9,37,3,60,27,99,25,67,65,4,84,1,91,37,67,215,5,5,294,97,60,108,72,85,179,36,41,43,79,200,8,366,60,103,18,15,13,
1,59,51,11,12,11,49,9,21,55,59,95,1,85,138,118,223,14,74,68,37,199,64,29,180,19,41,35,20,210,200,74,49,42,145,97,24,54,118,7,36,37,27,130,63,60,26,84,18,95,38,45,1,36,38,31,135,53,20,107,
97,16,13,11,3,293,59,73,23,240,43,65,137,61,30,2,27,31,49,83,52,32,12,2,46,96,178,26,112,22,96,131,87,68,31,117,1,17,121,97,60,65,31,1,37,46,96,85,51,81,168,49,63,27,16,41,43,24,120,12,
84,5,141,133,136,5,5,132,19,47,157,36,17,103,37,11,157,39,86,29,26,6,13,16,83,8,29,43,54,64,90,217,24,85,100,7,34,80,88,74,30,115,35,24,95,1,145,78,91,264,99,43,79,125,75,21,60,24,53,60,
72,12,139,37,48,59,24,49,20,151,49,87,54,70,119,150,7,36,24,13,31,261,14,138,283,100,53,43,84,184,116,37,178,25,10,37,146,60,78,65,16,164,17,16,14,1,24,36,83,49,17,12,31,24,3,11,16,30,96,85,
119,75,37,22,82,14,90,36,5,155,31,45,73,211,24,7,7,46,59,28,45,48,66,78,66,22,109,101,39,3,9,11,89,27,100,91,65,23,66,31,60,37,13,267,2,5,33,169,14,83,1,75,17,4,17,43,65,14,18,37,
62,69,39,57,29,29,61,16,147,64,144,1,240,127,58,103,18,88,51,23,17,43,85,59,82,5,8,1,115,108,355,74,25,43,26,178,293,31,13,28,9,26,20,95,1,85,214,89,49,187,121,22,1,29,103,24,36,98,96,135,
14,28,74,35,47,13,158,22,197,60,164,16,13,58,16,16,83,134,59,98,238,108,16,35,33,114,32,29,112,133,1,13,46,96,64,76,8,33,16,7,69,43,104,104,41,155,37,112,199,36,60,97,179,37,48,29,30,14,10,69,
109,39,12,37,16,47,27,54,22,48,67,2,63,89,195,80,135,5,5,85,67,60,82,97,52,8,60,24,24,29,43,85,54,161,41,43,24,12,43,34,166,8,217,209,103,18,28,1,27,32,51,11,12,60,9,76,35,24,95,1,
85,138,118,133,90,14,74,68,77,128,95,60,24,53,91,41,35,20,13,360,35,73,3,49,42,45,16,78,6,167,8,6,112,7,36,24,13,157,42,81,2,24,93,9,95,38,46,216,24,13,40,127,1,112,13,11,95,105,96,59,
95,1,145,138,65,114,66,48,2,22,36,132,17,67,12,2,46,80,16,145,33,26,112,22,27,69,131,13,142,31,118,138,30,43,24,60,97,35,2,46,96,136,249,49,3,60,27,57,42,1,24,109,11,12,4,13,67,5,31,110,
133,136,5,5,151,47,157,36,17,140,11,88,69,39,57,29,29,25,36,91,72,118,90,241,125,60,5,2,34,80,14,1,55,18,74,11,134,59,13,74,8,1,148,75,252,49,16,38,99,43,79,125,75,21,29,62,106,43,1,28,
12,139,85,29,30,244,49,141,189,30,71,49,7,36,37,220,72,14,28,170,82,37,60,144,24,29,43,17,44,8,15,184,32,84,24,191,59,243,54,65,16,2,180,28,1,1,29,31,49,34,49,84,1,13,46,96,204,75,37,9,
13,22,60,14,90,41,87,68,31,6,39,73,19,216,14,46,59,6,115,13,53,78,66,22,210,39,12,16,84,27,100,91,6,59,89,48,84,9,186,83,5]
private def b8_s : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(544530,375,51712,104346,2,[(2,9),(101,1)]),
(547223,410,5776,11811,2,[(2,4),(19,2)]),
(668183,448,9492,25536,2,[(2,2),(3,1),(7,1),(113,1)]),
(669383,448,10092,24388,2,[(2,2),(3,1),(29,2)]),
(731543,460,21888,66300,2,[(2,7),(3,2),(19,1)]),
(737743,468,11792,25296,2,[(2,4),(11,1),(67,1)]),
(617758,435,4422,9792,2,[(2,1),(3,1),(11,1),(67,1)]),
(741090,471,8464,17143,2,[(2,4),(23,2)]),
(862343,488,40040,120960,2,[(2,3),(5,1),(7,1),(11,1),(13,1)]),
(571283,368,73984,156877,2,[(2,8),(17,2)]),
(511043,388,17860,40320,2,[(2,2),(5,1),(19,1),(47,1)]),
(815010,471,45424,93744,2,[(2,4),(17,1),(167,1)]),
(574055,366,77860,173880,2,[(2,2),(5,1),(17,1),(229,1)]),
(816803,442,93210,241920,2,[(2,1),(3,1),(5,1),(13,1),(239,1)]),
(517554,349,70122,161280,2,[(2,1),(3,1),(13,1),(29,1),(31,1)]),
(517595,360,56992,121716,2,[(2,5),(13,1),(137,1)]),
(759515,454,45588,110880,2,[(2,2),(3,1),(29,1),(131,1)]),
(761783,460,37008,103974,2,[(2,4),(3,2),(257,1)]),
(643914,435,17500,43736,2,[(2,2),(5,4),(7,1)]),
(585143,418,13312,28658,2,[(2,10),(13,1)]),
(588743,366,85204,181440,2,[(2,2),(7,1),(17,1),(179,1)]),
(589266,371,79180,172368,2,[(2,2),(5,1),(37,1),(107,1)]),
(531426,327,102114,238080,2,[(2,1),(3,3),(31,1),(61,1)]),
(653826,441,13266,31824,2,[(2,1),(3,2),(11,1),(67,1)]),
(533303,404,7216,15624,2,[(2,4),(11,1),(41,1)]),
(775223,442,72420,217728,2,[(2,2),(3,1),(5,1),(17,1),(71,1)]),
(595476,425,8256,22352,2,[(2,6),(3,1),(43,1)]),
(719783,460,16008,43200,2,[(2,3),(3,1),(23,1),(29,1)]),
(662886,433,30016,69088,2,[(2,6),(7,1),(67,1)]),
(602743,410,33536,67452,2,[(2,8),(131,1)]),
(784770,461,46872,153600,2,[(2,3),(3,3),(7,1),(31,1)]),
(543082,401,16254,42240,2,[(2,1),(3,3),(7,1),(43,1)]),
(845843,498,14140,34272,2,[(2,2),(5,1),(7,1),(101,1)])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem band8_ok (m n : ℕ) (hm_lo : 400 ≤ m) (hm_lt : m < 1024)
    (hn_lo : 507825 ≤ n) (hn_hi : n < 868151) (hna : n < a (m + 1)) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b :=
  band_sound 60480 50400 55440 65520 400 507825 868151 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    b8_g1 b8_g2 b8_g3 b8_g4 b8_u1 b8_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m n hm_lo hm_lt hn_lo hn_hi hna

-- Band 9: m in [512, 640), n in [868151, 1406395)
private def b9_g1 : List (ℕ × ℕ × List ℕ) := [
(420,1344,[505,1,1,1,1,1,1]),
(480,1512,[458,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,2,1,1,1,2,1,2,1,1,1]),
(504,1560,[439,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,
1,1,1,1,1,1,1,2,1,1]),
(540,1680,[397,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,2,1,1,1,2,1,1]),
(560,1488,[423,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,
1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,2]),
(576,1651,[381,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,2,1,2,3,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,2,1,1,3,1,1,1,1,1,1,1,1,1,1,2]),
(630,1872,[277,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,2,1,1,4,1,1,1,1,1,1,
1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,2,1,1,3,1,5,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,4,2,2,1,1,2,2,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,4,1,1,2,
1,1,1,2,1,1,1,2,1,1,1,1,1,2,1,1]),
(672,2016,[141,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,
1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,
1,1,1,2,1,1,1,1,1,2,1,2,1,1,2,2,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,2,1,1,3,2,3,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,
2,1,1,1,1,2,1,3,2,1,1,1,1,3,1,1,2,1,2,1,2,1,1,2,1,1,1,3,1,2,1,4,2,2,1,1,1,1,1,1,1,1,2,4,3,2,5,2,2,1,2,1,1,2,2,1,1,1,2,2,
1,1,1,2,3,1,1,1,1,1,1,2,3,3,1,2,6,3,1,1,2,1,1,3,1,1,1,3,2,1,1,4,1,2,2,2,2,1,1,1]),
(720,2418,[1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,2,
1,1,1,1,2,1,2,1,1,2,1,1,1,1,1,2,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,3,1,1,1,3,1,1,2,2,1,1,1,1,1,1,1,1,3,1,2,1,2,2,
1,1,2,2,2,1,2,1,1,1,4,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,2,1,2,2,1,1,1,2,2,3,1,1,1,2,1,1,1,1,1,1,3,2,2,1,
1,1,1,1,1,1,1,1,2,1,4,1,5,1,2,1,2,1,1,1,3,3,2,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,2,2,1,3,2,1,2,2,1,3,1,1,1,4,3,1,1,2,1,5,2,
2,3,1,4,3,1,5,2,2,1,4,1,1,1,3,1,1,3,1,1,1,1,2,1,2,1,2,1,1,1,1,2,5,3,2,1,1,3,1,1,3,1,4,1,1,2,5,1,2,1,4,5,3,3,4,3,2,1,1,4,
4,3,1,1,3,1,1,1,1,1,1,1,2,2,2,2,2,3,2,2,8,3,3,2,1,1,7,1,1]),
(756,2240,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,3,1,1,1,1,1,1,1,2,1,1,1,1,1,3,1,1,1,1,1,1,
1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,2,2,1,1,2,2,2,2,2,1,1,1,1,1,1,1,1,2,1,1,1,1,2,3,1,1,1,1,1,1,1,1,1,2,2,1,1,1,2,1,1,1,2,2,1,
1,2,1,3,1,1,1,2,1,3,1,1,1,1,2,1,1,3,4,1,1,1,1,1,1,1,2,2,1,1,4,1,1,1,1,1,1,1,1,1,3,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,5,
3,2,3,1,2,2,1,2,2,1,2,4,2,5,1,1,1,1,1,1,1,3,1,2,1,4,5,2,1,1,1,1,1,2,1,1,2,2,1,1,1,1,3,1,1,2,4,3,1,5,2,1,4,2,1,4,1,1,1,4,
2,2,1,3,1,2,3,1,2,1,2,5,2,2,2,1,2,2,3,1,2,1,1,7,1,3,3,11,1,1,1,2,1,6,1,1,2,2,3,4,1,1,6,2,1,1,9,2,4,2,3,1,1,1,2,2,3,2,4,2,
4,2,1,2,2,1,1,2,1]),
(840,2880,[2,1,3,1,2,2,1,1,1,1,4,3,5,1,2,1,2,6,2,3,1,6,2,1,1,3,2,2,1,3,1,1,3,2,1,3,2,5,2,3,2,1,2,1,1,8,1,2,2,2,2,1,1,1,2,1,1,2,1,4,
3,2,1,2,4,1,2,2,1,1,1,2,3,1,2,1,7,6,1,3,1,8,3,2,3,1,3,3,1,1,1,1,2,2,2,1,1,3,1,3,1,1,3,2,1,2,1,1,2,1,3,2,4,2,5,2,4,3,4,3,
3,1,2,6,1,1,13,6,2,3,1,1,1,1,1,2,1,1,4,10,4,3,1,5,2,1,2,6,3,1,7,5,2,1,4,1,3,3,2,2,4,1,3,1,1,6,7,12,5,6,4,1,15,6,3,2,6,8,8,5,
3,3,6,1,4]),
(864,2520,[3,1,1,1,4,1,3,1,2,1,1,3,4,1,3,1,2,2,3,2,3,1,1,1,2,4,1,1,2,1,1,2,1,1,1,3,4,1,1,1,2,7,1,4,5,2,2,2,2,1,3,2,2,1,1,2,1,1,2,2,
1,1,2,1,3,1,2,1,1,1,3,1,1,3,2,1,3,2,1,1,2,2,1,3,5,1,3,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,2,2,1,1,1,1,3,3,2,
1,1,2,1,1,1,1,1,4,1,3,2,1,1,4,1,2,3,1,1,1,1,1,1,2,6,1,5,3,1,1,1,2,2,1,1,1,3,1,3,1,4,4,3,2,1,1,1,1,2,2,4,1,3,1,1,7,1,6,1,
3,1,1,1,1,1,1,2,1,1,1,1,1,2,2,2,1,3,1,1,1,4,2,2,1,2,1,2,1,1,3,3,2,3,1,1,5,4,8,2,2,6,2,7,2,6,1,4,2,1,1,3,1,1,3,1,4,1,3,2,
2,1,3,9,1,1,4,3,3,1,1,1,4,2,7,4,1,1,2]),
(960,3048,[2,1,3,4,1,9,3,1,9,4,1,3,1,3,1,1,3,1,2,2,2,1,1,1,1,1,4,2,1,1,1,1,5,3,2,6,3,1,3,1,8,1,2,4,2,1,1,1,1,1,1,3,1,1,2,1,4,1,1,1,
5,2,1,1,1,4,3,1,1,3,2,6,4,3,9,4,1,1,1,1,1,3,3,2,1,1,3,1,5,7,1,1,1,4,1,1,1,1,1,3,7,2,2,1,1,2,4,2,2,3,4,5,1,1,2,3,2,3,4,1,
6,4,1,2,2,1,4,1,6,1,5,16,1,1,6,5,4,2,1,1,2,7,1,6,3,4,1,10,7,1,2,2,1,1,3,3,1,6,3,6,2,3,3,3,3,1,1,2,2,8,2,1,2,2]),
(1008,3224,[3,2,2,6,1,8,11,6,12,3,1,5,4,9,4,7,2,4,2,2,7,7,6,5,1,2,1,4,5,1,4,1,1,3,2,2,12,6,15,4,15,3,15,1,1,2,2,4,2,7,18,6,4,4,14,5,9,2,1,3,
1,3,27,3,6,9,1,4,4,4,3,1,4,2,10,6,12]),
(1080,3600,[1,8,4,3,6,3,12,4,17,2,3,2,12,5,1,4,3,13,4,6,3,5,5,1,13,2,2,4,3,1,1,3,1,8,8,6,1,2,2,6,4,2,1,1,1,37,30,8,10,5,6,3,5,10,8,2,18,7,6,3,
1,4,8,1,3,12,10]),
(1120,3024,[1,3,5,11,3,1,3,1,6,3,2,2,5,5,4,5,1,4,3,6,3,1,8,3,1,1,13,1,2,3,1,2,1,1,8,4,7,7,6,4,5,8,3,1,12,9,2,17,4,3,10,1,5,13,1,6,3,2,2,4,
1,14,4,1,9,4,1,3,12,7,5,18,17,1,1,3,2,1,2,3,1,4,10,1,4,2,3,2,2,2,2,2,8,3,3]),
(1260,4368,[24,23,4,9,4,7,2,40,5,5,19,7,3,18,20,6,1,33,9,20,5]),
(1344,4064,[3,2,8,1,8,11,6,14,2,5,5,2,17,2,6,1,1,9,9,2,3,2,5,3,5,5]),
(1890,5760,[79,18,3,3,4,6,11,1,13,1,3,4,7,8,14,7,10,7,7,5,2,7,13,4,9,7])
]
private def b9_g2 : List (ℕ × ℕ × List ℕ) := [
(450,1209,[511]),
(600,1860,[313,1,1,4,1,3,1,3,1,1,2,2,6,2,1,1,1,2,2,1,1,1,1,1,3,1,1,2,1,1,2,1,1,1,1,1,2,1,1,1,2,2,1,1,6,2,2,1,1,1,3,4,1,2,2,1,3,2,1,1,
1,1,5,2,1,1,1,3,2,3,1,2,2,2,1,1,5,2,3,1,2,1,1,1,2,1,1,3,1,6,1,1,2,1,5,4,1,1,2,1,4,3,1,1,3,2,1,1,2,1,1]),
(700,1736,[256,1,1,3,1,2,2,1,5,4,1,4,1,1,5,1,2,1,3,1,1,2,2,2,1,1,5,3,3,1,1,5,2,1,4,1,3,5,1,1,2,8,7,2,3,3,2,1,2,3,2,1,1,2,1,6,1,2,1,2,
3,4,3,1,2,7,1,8,7,1,1,1,2,1,1,1,1,4,2,1,3,5,6,2,1,3,1,2,3,1,2,3,1,1,1,3,5,3,2,5,1,3,1,1,3,4]),
(800,1953,[2,1,1,5,1,2,1,1,6,2,1,1,1,2,1,2,2,3,2,2,1,1,1,2,2,4,1,2,2,2,1,3,1,1,3,1,1,1,4,3,1,2,3,4,3,1,1,2,1,6,4,1,3,5,1,2,3,4,3,1,
1,3,1,1,8,2,1,2,2,3,2,1,2,1,1,15,2,5,2,3,1,1,1,1,1,1,9,3,5,4,3,2,2,6,4,1,3,4,2,1,5,1,2,3,3,2,2,7,1,4,4,2,1,5,10,1,2,1,2,1,
3,6,10,3,4,7,1,6,6,4,1,2,6,4,2,1,1,2,2,2,3,5,6,1,1,3,1,4,2,1,1,1,3,1,1,2,6,8,3,5,6,1,1,1,3,10,1,7,1,2,1,1,12,1,4,4,2,2,1,7,
4,3]),
(900,2821,[1,2,4,2,1,6,1,5,2,3,2,2,7,19,3,3,1,9,4,5,2,1,4,1,1,9,3,4,6,13,1,13,8,2,3,2,2,2,6,8,4,2,1,8,2,5,1,1,1,2,2,2,4,1,8,14,8,7,12,7,
9,5,2,12,2,3,3,2,11,3,6,4,4,2,6,5,5,8,19,2,2,7,3,6,24,2,12,1,6,1,14,1,2,2,5,5,4,5,12,3,5,5,2,2]),
(1050,2976,[2,3,12,7,3,3,10,4,14,6,2,7,4,9,11,4,2,2,2,6,2,3,1,7,6,5,5,4,1,9,2,11,5,5,3,4,4,5,1,3,10,2,6,11,5,6,24,29,6,8,3,1,14,4,12,5,2,9,4,20,
18,7,2,18,3,13,11,27,21,2,1,6]),
(1200,3844,[10,35,21,30,9,11,11,4,1,11,42,1,1,1,2,5,8,14,13,16,20,8,16,7,1,3]),
(1400,3720,[1,6,17,29,1,5,9,21,1,14,1,4,9,25,4,4,5,10,1,13,9,20,10,10,16,6])
]
private def b9_g3 : List (ℕ × ℕ × List ℕ) := [
(528,1488,[439,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,2,2,2,1,2,2,2,1,1,1,1,1,1,1,2,1,1,2,2,1,1,1,1,1,1,1,3,2]),
(616,1440,[404,2,3,1,1,3,1,1,2,1,1,1,9,2,1,1,1,1,1,1,2,1,1,6,2,2,1,1,2,3,1,1,2,1,3,3,1,1,2,3,1,3,1,1,2,1,1,1,3,2,2,1,1,1,1,2,2,3,1,2,
1]),
(660,2016,[170,3,1,6,2,3,1,1,1,1,1,2,1,3,1,1,1,4,2,3,1,1,2,5,1,4,4,4,4,7,1,7,2,2,1,4,2,6,8,3,4,2,10,1,1,2,1,3,2,1,1,1,4,3,1,1,2,7,1,6,
8,1,1,6,2,1,1,2,4,8,11,4,7,2,3,1,7,13,3,6,6,2,6,1,1,3,1,4,11,2,2,10,10,5,2,1,1,1,1,7,1,3,8]),
(792,2340,[1,2,7,3,7,2,8,3,5,2,2,2,3,4,3,2,1,2,1,1,1,1,3,1,3,3,3,6,2,3,4,1,8,2,2,4,8,2,1,3,2,2,1,5,4,1,3,2,6,1,3,12,4,2,5,2,2,5,3,5,
8,4,3,1,6,3,6,1,1,1,1,2,7,4,12,4,9,6,1,9,3,6,2,1,2,2,1,3,2,4,4,2,2,10,1,1,1,3,5,3,2,3,2,8,3,1,4,2,3,1,1,10,2,5,3,10,1,20,7,9,
1,4,1,2,4,6,4,2,1,2,21,1,12,8,1]),
(880,2232,[1,5,3,1,2,10,1,1,1,2,1,2,9,1,2,5,4,2,8,5,7,4,7,2,7,9,2,1,5,3,1,2,11,5,1,4,4,3,3,2,7,1,18,7,7,5,5,4,5,4,17,11,6,3,2,5,9,1,1,15,
12,2,7,5,17,13,1,10,3,13,1,20,1,4,8,6,1,4,4,2,9,5,5,3,4,2,20,22,2,10,3,4]),
(924,2688,[22,5,6,5,2,3,8,14,1,11,15,1,3,5,12,7,7,10,2,7,3,7,8,4,11,2,10,6,11,8,2,4,6,9,4,15,21,4,5,9,1,5,1,3,1,10,16,8,5,1,4,1,1,15,12,14,26,22,28,1,
12,6,17]),
(990,2808,[2,19,12,9,4,12,9,24,12,2,2,12,2,1,4,16,18,1,20,20,20,5,29,18,9,22,10,10,4,9,8,2,1,5,4,12,69,47,20]),
(1232,2976,[1,45,5,9,12,66,13,17,15,19,13,9,2,14,21,1,24,15,5,7,8,2,12,31,1,31]),
(1320,4320,[137,7]),
(1386,3744,[6,2,26,16,49,1,8,17,16,29,29,7,27,79,4,3,21,6,1,54,44,1]),
(1540,4032,[39,34,16,10,35,15,40,19,33,58,47,28,13,101]),
(2310,6912,[83,43,33])
]
private def b9_g4 : List (ℕ × ℕ × List ℕ) := [
(468,1274,[505,1]),
(520,1260,[482,4,15]),
(546,1344,[457,5,25,1,15,6,2]),
(624,1736,[326,20,4,1,1,21,8,43,1,15,3,17,1,20,8,2,18]),
(728,1680,[251,14,12,19,3,14,3,25,7,2,5,10,1,1,8,4,22,13,18,3,26,5,4,2,2,24,11]),
(780,2352,[1,56,9,47,10,4,21,9,31,15,5,9,57,22,2,3,12,20,107,17]),
(936,2730,[55,7,4,9,82,11,19,6,5,7,12,1,6,43,30,6,43,8,2,49,39]),
(1040,2604,[22,1,36,18,27,29,49,6,57,6,5,38,2,90,41]),
(1092,3136,[38,39,80,33,18,143]),
(1170,3276,[184,153,163]),
(1456,3472,[1]),
(1638,4368,[48,50,26,46,33,154]),
(1820,4704,[115,52])
]
private def b9_u1 : List ℕ := [114,50,45,182,59,24,24,36,20,17,47,266,26,13,86,208,207,34,5,27,274,80,10,139,42,143,47,37,109,78,214,37,66,77,17,86,29,50,53,65,8,18,77,224,4,41,12,128,21,306,189,51,62,6,24,24,73,104,20,31,
78,138,27,160,17,28,11,34,3,9,30,52,4,41,45,103,120,29,36,63,77,7,148,60,72,35,109,120,3,273,24,7,77,16,35,33,24,69,20,62,89,59,20,53,60,24,65,15,15,37,56,45,60,26,56,129,116,33,8,149,
30,168,95,59,2,37,113,33,8,181,144,20,4,69,39,91,18,12,71,56,45,49,133,106,12,11,34,46,104,21,11,82,47,64,7,15,272,76,17,15,6,35,8,9,99,175,161,120,35,20,24,53,147,8,43,174,55,150,125,29,
70,31,20,264,157,45,69,17,28,140,54,12,83,7,96,54,6,192,5,39,29,64,55,53,72,18,1,29,3,9,70,132,63,36,74,57,62,42,120,19,4,12,25,107,13,60,54,185,132,21,80,86,41,61,133,17,28,1,12,24,
69,111,24,24,24,109,2,22,13,125,1,15,1,124,26,239,15,102,71,95,73,129,43,43,18,30,53,7,37,55,92,92,48,146,111,44,12,112,111,21,434,64,73,24,14,126,108,64,24,192,45,79,27,24,18,139,16,41,187,29,
7,61,4,7,24,217,26,146,7,100,73,19,84,11,57,41,16,43,89,19,80,64,20,11,14,129,121,96,18,38,88,107,174,24,24,168,114,50,49,51,192,73,46,93,53,78,17,284,16,16,164,79,53,60,25,1,82,4,25,108,
60,72,12,224,59,3,21,69,59,228,4,12,25,35,17,31,151,50,20,31,209,19,32,143,229,64,24,39,21,44,98,7,19,149,128,35,60,84,23,1,104,4,108,10,80,103,39,45,14,1,20,102,11,168,30,1,41,111,100,54,
24,54,47,37,173,27,43,59,70,26,75,11,4,393,26,137,24,125,10,12,66,93,78,66,54,69,148,12,82,45,45,12,37,99,51,89,12,5,26,60,104,90,71,52,67,194,45,76,17,148,24,24,120,13,13,111,30,138,42,44,
166,42,241,222,84,11,69,149,137,13,35,146,47,78,213,1,37,1,65,60,17,17,86,29,44,6,118,26,77,228,41,12,138,115,78,36,48,5,18,86,120,51,68,24,24,13,60,23,24,186,138,187,90,3,9,30,52,4,41,6,
17,22,6,97,120,44,21,140,7,6,99,42,1,60,90,21,45,120,43,17,276,159,33,114,61,89,59,42,31,84,233,60,67,15,129,116,432,51,17,194,33,8,157,24,144,24,7,62,130,18,12,127,45,31,18,133,106,12,45,46,
104,32,13,8,108,64,7,15,247,14,11,114,43,108,80,95,36,84,77,84,24,55,200,8,43,103,25,46,55,1,35,239,29,21,40,9,51,264,47,37,80,38,62,7,17,168,66,83,7,96,60,192,5,68,64,34,21,53,61,11,
15,4,41,202,292,162,19,4,12,25,53,54,73,54,317,38,42,21,86,102,179,12,24,39,30,111,24,24,24,109,24,120,18,17,124,8,257,85,33,28,42,95,73,129,43,43,48,53,99,47,45,92,48,17,15,15,146,64,56,112,
132,56,378,64,73,24,1,80,255,114,78,45,39,40,51,18,139,57,43,24,120,12,17,7,61,4,7,24,27,216,35,111,7,23,1,39,110,35,79,6,11,40,57,43,89,19,144,13,13,5,106,30,7,18,103,96,53,113,85,174,
24,39,153,20,94,99,51,229,36,139,53,78,17,24,172,39,49,16,16,164,79,113,25,19,64,29,7,10,91,60,63,9,12,253,30,3,111,18,248,4,12,25,52,31,144,7,48,137,125,19,32,143,229,51,13,24,56,4,44,124,
135,14,163,60,84,5,1,18,3,28,17,120,48,10,29,154,39,45,14,123,209,1,37,4,17,39,55,100,132,257,59,11,59,70,80,21,11,4,136,228,55,34,103,24,140,7,66,42,117,132,69,106,42,12,127,45,12,37,150,89,
12,5,26,60,104,45,87,29,52,67]
private def b9_s : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(1397754,615,53760,196416,2,[(2,9),(3,1),(5,1),(7,1)]),
(1096463,542,57252,144256,2,[(2,2),(3,1),(13,1),(367,1)]),
(975690,535,10488,28800,2,[(2,3),(3,1),(19,1),(23,1)]),
(1098524,485,163344,437472,2,[(2,4),(3,1),(41,1),(83,1)]),
(1404594,617,52632,154440,2,[(2,3),(3,2),(17,1),(43,1)]),
(1284511,610,8428,17556,2,[(2,2),(7,2),(43,1)]),
(1225506,559,87904,179928,2,[(2,5),(41,1),(67,1)]),
(1296450,615,3108,8512,2,[(2,2),(3,1),(7,1),(37,1)]),
(994475,538,14070,39168,2,[(2,1),(3,1),(5,1),(7,1),(67,1)]),
(1055195,550,20844,54320,2,[(2,2),(3,3),(193,1)]),
(876443,498,29440,73584,2,[(2,8),(5,1),(23,1)]),
(1061243,560,3744,11466,2,[(2,5),(3,2),(13,1)]),
(1365090,625,14500,32760,2,[(2,2),(5,3),(29,1)]),
(1066074,541,44016,130944,2,[(2,4),(3,1),(7,1),(131,1)]),
(1310723,618,3416,7440,2,[(2,3),(7,1),(61,1)]),
(1011515,548,2982,6912,2,[(2,1),(3,1),(7,1),(71,1)]),
(1320395,580,91806,217728,2,[(2,1),(3,1),(11,1),(13,1),(107,1)]),
(1260323,582,57528,168480,2,[(2,3),(3,2),(17,1),(47,1)]),
(1143690,569,26500,58968,2,[(2,2),(5,3),(53,1)]),
(966649,520,34452,100800,2,[(2,2),(3,3),(11,1),(29,1)]),
(1269815,608,5568,15240,2,[(2,6),(3,1),(29,1)]),
(1088491,564,9200,23064,2,[(2,4),(5,2),(23,1)])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem band9_ok (m n : ℕ) (hm_lo : 512 ≤ m) (hm_lt : m < 1024)
    (hn_lo : 868151 ≤ n) (hn_hi : n < 1406395) (hna : n < a (m + 1)) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b :=
  band_sound 60480 50400 55440 65520 512 868151 1406395 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    b9_g1 b9_g2 b9_g3 b9_g4 b9_u1 b9_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m n hm_lo hm_lt hn_lo hn_hi hna

-- Band 10: m in [640, 800), n in [1406395, 2277959)
private def b10_g1 : List (ℕ × ℕ × List ℕ) := [
(540,1680,[633,1,1,1,1,1,1]),
(576,1651,[623,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]),
(630,1872,[571,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,
1,1,1,1,1,1,1,1]),
(672,2016,[527,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1]),
(720,2418,[411,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,2,
1,1,2,1,1,1,1,3,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,3,1,2,1,1,1,1,2,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,2,1,1,3,1,2,1,1,1,
1,2,3,1,1,2,1,1,1,1,1,1,1,2,1,4,1,1]),
(756,2240,[427,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,
1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,2,1,1,2,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,3,1,2,1,1,1,1,1,1,1,2,1,1,2,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,2,4,1,2,1,1,1,1,1,1,1,1,1,1,1,
1,1,2,2,1,2]),
(840,2880,[1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,1,1,1,2,1,1,1,1,1,2,2,1,1,3,2,1,2,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,
2,1,1,2,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,2,
1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,3,1,1,3,1,2,1,3,1,2,1,1,1,1,1,2,1,2,1,3,3,1,1,1,2,1,2,1,1,1,3,1,2,1,2,2,
2,2,1,1,1,1,2,1,2,1,1,1,1,1,2,1,1,3,1,1,5,1,2,1,4,3,1,3,2,1,1,1,2,3,2,1,3,1,1,1,1,2,1,1,1,4,1,1,1,1,1,2,1,3,1,1,1,2,2,2,
1,1,1,1,2,1,1,1,1,2,1,1,1,2,2,1,1,1,8,1,2,1,4,4,2,2,2,1,1,2,3,1,2,4,2,1,1,2,2,2,1,2,2,1,2,1,2,1,2,3,3,1,1,2,1,2,2,1,2,1,
2,1,1,3,2,1,1,3,1,2,2,1,1,1,1,1,1,2,1,2,2,1,1,1,3,1,2,1,1,1,1,1,3,1,1,1,1,1,5,2,3,2,2,1,2,4,4,3,3,2,1,1,1,1,4,1,7,1,1,1,
1,2,2,1,1,1,3,1,2,1,1,4,3,1,4,3,3,1,1,1,1,4,2]),
(864,2520,[191,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,
1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,2,1,1,1,1,2,1,1,
1,2,1,1,2,2,3,2,1,1,3,2,1,2,2,1,1,2,1,2,1,1,1,1,2,1,2,2,1,1,1,1,3,1,1,2,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,8,1,1,1,3,1,1,2,
2,1,1,1,1,3,1,2,1,1,1,2,2,1,1,1,1,1,1,1,1,3,2,1,1,1,4,1,1,1,1,1,5,2,2,1,1,1,1,4,1,2,3,1,1,1,3,1,1,1,4,1,1,4,2,1,1,1,3,1,
3,1,2,2,1,1,1,1,1,1,1,1,1,1,2,2,1,2,1,2,1,1,4,1,1,1,1,3,1,1,1,2,2,2,2,1,3,2,4]),
(960,3048,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,2,2,1,1,1,1,1,1,3,2,1,3,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,
4,1,1,1,1,1,1,1,1,3,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,2,1,1,2,1,1,1,1,
1,2,2,2,1,1,1,3,2,1,1,1,1,3,2,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,3,1,1,1,1,3,1,1,1,2,1,2,1,1,1,1,1,1,1,2,2,2,
1,1,1,1,1,1,1,3,1,3,4,1,1,2,2,2,1,1,2,1,1,1,2,1,1,1,4,1,1,1,1,2,1,2,1,2,1,1,2,1,4,2,1,1,2,1,2,1,1,1,1,3,1,4,1,1,1,1,1,3,
5,1,4,6,1,1,4,2,1,4,3,1,1,2,1,1,1,2,3,3,3,1,1,1,3,4,1,1,1,2,2,1,1,2,3,1,1,2,1,2,2,1,1,2,1,3,1,5,1,2,1,2,1,2,1,2,3,1,2,3,
3,1,1,1,1,6,3,1,1,1,1,2,2,1,2,1,1,1,2,1,1,1,5,2,1,1,5,3,1,1,1,1,2,1,1,2,3,4,3,1,1,2,1,1,1,1,2,1,1,2,1,2,2,2,3,2,1,3,2,1,
1,1,1,6,1,1,3,3,1,1,3,2,1,1,1,3,2,1,3,4,3,8,1,2,3,1,2,2,2,1,3,1,1,2,2,2,1,5,2,1,1,1,1,1,1,2,2,3,4]),
(1008,3224,[1,1,1,2,1,1,1,1,1,2,1,1,2,1,1,2,2,2,2,4,2,1,1,1,3,1,1,2,1,1,1,3,3,1,1,1,1,1,2,1,1,1,3,1,2,2,2,2,2,1,2,4,1,1,2,1,1,1,1,1,
1,2,2,2,2,1,1,1,2,2,1,3,3,1,1,3,3,1,1,1,2,1,1,1,2,1,2,1,1,1,2,2,2,1,1,2,1,6,3,1,2,1,1,1,1,1,1,1,1,1,1,4,1,1,2,1,1,1,1,2,
2,3,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,4,1,1,2,1,1,2,1,1,1,3,1,2,1,1,3,1,1,1,1,1,2,2,1,1,7,2,2,1,2,1,1,1,2,1,2,1,1,1,1,1,1,3,
1,1,1,2,1,1,4,1,1,3,1,1,1,3,1,1,1,1,1,1,2,1,1,4,3,2,4,5,1,1,1,1,2,4,4,2,3,1,3,2,1,1,3,2,2,2,1,1,3,1,2,2,1,1,1,1,1,1,2,1,
2,1,2,1,4,1,1,6,1,2,1,2,1,3,1,8,1,2,17,3,2,1,1,4,2,1,1,2,2,1,1,2,1,2,1,1,4,2,2,1,1,1,5,1,2,1,1,2,3,3,8,1,1,1,1,1,3,1,6,2,
2,2,1,4,3,4,1,4,1,1,1,3,3,1,1,1,4,6,6,2,2,10,7,3,4,2,2,2,1,1,1,1,1,1,3,2,13,1,4]),
(1080,3600,[1,1,3,1,1,2,1,3,1,1,1,1,1,2,2,1,1,1,8,2,2,2,1,1,1,3,2,3,3,3,1,1,2,1,1,1,1,2,1,2,1,2,4,1,2,1,1,1,1,1,5,1,2,2,2,4,2,1,1,1,
4,3,1,1,1,1,2,1,2,1,1,3,1,3,1,1,1,4,3,2,2,1,1,2,2,1,1,1,1,1,1,1,1,2,5,4,10,1,1,1,1,1,1,1,1,1,2,2,1,1,1,2,1,1,2,1,1,1,6,7,
2,2,2,1,1,3,3,5,5,1,4,1,1,1,2,5,8,3,1,1,2,2,1,1,9,2,3,3,1,2,2,1,10,1,4,1,5,1,1,2,11,1,7,1,1,2,5,4,2,1,4,2,2,1,2,2,1,2,1,1,
1,4,2,3,3,1,1,2,3,3,1,3,2,1,3,9,4,3,2,1,2,3,4,3,2,2,8,3,1,1,2,1,1,2,1,1,3,7,4,1,4,1,1,1,1,3,4,2,2,6,4,1,6,1,2,1,3,3,2,1,
2,1,3,12,1,3,2,2,2,3,10,10,8,6,6,1,2,9,2,1,2,1,9,3]),
(1120,3024,[3,1,3,2,6,5,3,1,1,3,4,2,1,1,1,2,3,2,2,5,1,1,1,3,4,2,2,1,2,1,3,2,2,2,6,2,1,1,2,1,5,4,2,2,3,3,1,2,3,2,7,2,1,1,3,2,6,1,8,1,
1,2,3,2,4,1,4,1,3,2,6,1,2,5,2,4,4,5,1,1,4,1,3,6,1,2,4,4,2,2,8,1,2,1,2,4,3,4,4,3,1,2,3,11,4,5,1,2,1,1,3,5,5,9,2,1,1,1,1,1,
5,1,8,1,1,3,3,1,4,1,6,1,1,1,1,2,5,1,6,4,6,1,1,2,1,1,3,2,2,1,1,2,10,3,3,4,5,3,2,1,2,1,3,4,7,4,1,1,1,4,1,1,2,9,2,8,1,1,10,2,
2,1,1,2,10,4,2,1,4,1,1,1,4,1,3,7,2,1,2,1,1,3,14,10,1,6,2,5,1,2,2,1,1,3,3,1,1,7,5,6,4,1,6]),
(1260,4368,[2,11,3,8,12,1,8,9,6,3,1,3,6,13,17,5,1,4,3,6,1,7,2,10,7,3,4,3,11,4,2,11,3,2,18,16,4,5,4,2,8,18,2,14,20,7,13,5,12,28,1,6,1,1,9,1,1,1,7,2,
13,1,2,8,2,5,2,11,2,25,10,3,6,10,1,1,3,2,21,12,12,5,15]),
(1344,4064,[3,1,9,9,1,3,7,1,1,4,1,5,6,2,1,1,4,2,6,2,6,2,4,6,2,4,1,2,1,2,4,9,3,2,3,2,5,8,6,1,2,3,4,4,3,4,2,4,3,11,5,4,6,16,1,3,5,13,2,3,
2,4,14,5,1,4,2,1,1,1,2,4,5,5,7,1,3,1,4,28,2,2,5,4,3,3,11,2,10,9,3,9,3,1,11,3,8,6,10,3,2,2,3,3,5,3,3,1,8,2,3,3,1,3,14,3,2,15,2,5]),
(1440,4914,[10,1,1,30,15,1,6,5,8,6,3,3,13,12,12,1,5,1,15,9,6,21,6,3,2,3,6,10,3,6,18,14,2,3,8,27,3,10,13,7,1,2,22,13,1,2,3,3,9,6,10]),
(1512,4800,[7,2,1,4,3,13,12,5,8,4,1,2,2,2,5,2,4,4,3,9,5,2,14,5,4,10,9,6,1,9,3,1,1,17,20,4,3,8,5,5,28,14,9,1,2,2,3,19,25,12,2,24,16,4,12,3]),
(1728,5080,[1,2,1,18,1,12,10,7,2,5,1,6,3,1,3,5,18,4,12,5,1,1,3,8,1,5,1,2,1,2,2,2,2,1,1,4,6,8,8,1,3,2,5]),
(1890,5760,[1,43,11,2,1,9,12,7,1,4,3,6,1,1,1,4,6,1,6,1,3,1,14,6,3,5,5,3,4,10,2,5,6,4,6,1,22,9,20,13,26,18,7,23,15,1,3,20,22,4,30,7,18,7,11,4,1,7,13,5,
12,11,3,8,1])
]
private def b10_g2 : List (ℕ × ℕ × List ℕ) := [
(600,1860,[588,1,1,1,2,1,1,2,1,3,1,1,1,1,3,1,1,2,1,1,1,2,1,2,1,3,2,1,1,4,2,2,1,2]),
(700,1736,[563,1,1,2,1,1,1,4,2,1,1,1,1,1,1,1,2,3,2,1,1,2,1,1,2,1,4,1,2,1,2,1,1,4,1,1,4,1,3,1,3,3,1,1,3,1]),
(800,1953,[469,4,2,3,1,3,2,1,1,2,2,3,2,3,2,1,1,1,2,1,2,1,2,1,2,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,3,1,4,1,1,1,1,1,3,1,1,2,1,1,
1,2,2,1,3,1,1,1,2,1,3,2,1,1,1,2,4,2,1,1,1,2,1,1,1,1,1,2,2,1,3,1,5,1,3,6,1,1,1,4,1,1,1,1,1,2]),
(900,2821,[1,6,2,4,2,6,1,1,1,2,5,2,4,1,3,17,2,4,1,1,3,3,5,2,1,2,1,2,2,2,1,2,1,1,2,2,2,2,1,1,1,1,1,6,2,1,1,2,1,1,2,2,1,1,2,1,1,1,3,2,
3,2,6,2,2,1,1,1,2,2,4,2,5,1,2,1,4,1,1,1,3,4,2,5,1,1,1,1,5,3,5,5,3,1,1,3,5,1,11,1,3,1,4,2,1,1,1,1,1,5,5,3,1,2,1,2,4,2,3,1,
2,3,3,3,3,6,6,6,4,8,1,5,2,3,2,5,4,1,3,1,8,1,4,3,2,2,2,1,2,2,2,1,2,1,1,1,2,1,4,5,3,7,2,3,2,10,3,1,4,1,1,2,8,1,2,1,1,1,1,2,
1,9,4,1,4,3,3,2,5,1,5,1,3,2,4,1,1,6,7,3,1,2,2,3,3,1,1,1,7,1,2,4,15,4,1,4,15,2,6,7,1,8,3]),
(1050,2976,[2,5,12,5,6,4,5,10,8,3,3,1,2,1,3,3,4,3,6,5,1,2,7,2,2,2,1,4,1,1,1,3,1,3,2,1,5,2,3,2,3,2,1,3,1,1,1,3,1,2,1,2,1,2,8,1,4,1,4,3,
2,1,1,3,5,4,1,1,11,3,3,6,7,3,2,2,4,7,5,5,6,19,6,4,10,2,1,3,1,4,14,12,5,4,3,5,9,2,8,1,3,7,3,3,5,7,9,14,4,9,1,10,5,4,1,4,1,2,10,1,
2,2,4,10,1,1,9,1,3,4,1,7,4,2,4,2,2,1,3,1,3,8,20,1,1,2,3,7,12,15,3,8,12]),
(1200,3844,[12,1,5,6,17,4,2,3,6,1,29,4,12,1,2,9,2,6,4,1,4,1,3,2,6,1,4,5,5,24,2,1,3,2,3,2,1,3,2,2,9,5,8,5,11,5,6,14,1,1,6,1,20,6,2,5,1,30,9,11,
5,16,3,17,20,5,16,1,10,5,4,1,5,9,23,10,2,8,13,3,2,3,7,31]),
(1400,3720,[1,2,4,2,14,4,1,25,4,8,1,6,17,1,4,4,6,1,4,3,22,9,6,6,1,11,5,1,3,4,2,7,10,8,2,16,20,6,3,29,3,9,9,26,9,2,12,5,11,2,9,1,6,6,20,11,10,1,7,3,
11,3,2,5,4,10,10,3,9,2,2,16,2,1,2,3,1,10,4,3,3,3])
]
private def b10_g3 : List (ℕ × ℕ × List ℕ) := [
(616,1440,[637,1,1]),
(660,2016,[533,2,1,1,1,1,1,1,2,2,2,2,1,3,2,2,2,1,5,5,1,1,1,1,1,3,1,1,2,1,2,5,4,1,6,2,4,3,1,2,1,1,2,1,2,1,1,2,2,4,7,2]),
(792,2340,[370,2,1,1,1,2,3,1,1,1,1,2,1,1,3,3,2,5,1,1,5,4,2,2,2,2,1,1,3,1,7,1,4,1,1,1,1,1,1,1,2,1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,5,
5,2,2,2,1,1,1,1,3,1,1,2,2,2,3,1,1,1,1,3,1,1,1,1,1,1,1,1,3,2,1,1,5,2,2,2,2,1,2,1,1,1,3,1,1,1,1,2,1,3,1,2,4,2,4,1,1,4,2,4,
1,1,3,3,3,4,3,1,2,1,2,1,1,3,1,2,1,1,2,1,1,7,6,3]),
(880,2232,[321,1,1,1,3,4,2,5,3,4,2,2,9,2,2,1,4,3,1,1,1,2,1,1,3,6,2,1,1,3,3,2,1,1,2,1,1,1,3,1,3,2,1,1,6,3,2,3,3,1,1,1,1,1,2,1,1,2,1,3,
4,1,3,2,2,2,2,1,2,11,3,1,4,2,2,1,6,1,1,2,1,1,2,2,1,3,3,2,4,1,1,2,1,3,3,1,1,1,1,10,1,1,1,1,3,2,2,2,1,12,2,3,2,5,8,1,1,1,4,1,
1,3,3,4,5,10,5,2,5,1]),
(924,2688,[2,2,2,6,1,1,9,3,1,6,8,2,8,2,1,1,2,1,1,1,2,1,1,1,1,1,2,3,1,1,1,2,7,2,7,1,1,4,4,11,4,2,2,2,3,5,1,1,1,2,2,1,2,4,2,4,2,1,1,1,
4,2,5,11,2,4,2,1,2,1,6,3,1,6,4,2,1,1,5,2,6,5,1,3,4,15,7,1,6,2,4,1,4,3,7,2,2,1,5,2,2,1,1,5,7,8,1,6,1,1,2,2,5,1,1,1,2,1,1,12,
3,1,6,4,2,13,8,15,1,2,1,2,10,1,1,2,5,1,8,4,3,3,1,2,7,2,5,3,17,6,2,14,2,2,3,2,2,3,2,2,4,2,5,4,4,3,4,4,3,8,14,8,2,7,2,1,1,5,1,3,
8,4,1,1]),
(990,2808,[2,7,29,15,3,2,4,2,2,23,1,1,11,1,3,1,5,4,2,5,3,3,4,7,2,6,4,3,2,17,4,1,2,4,5,3,1,2,3,6,12,3,1,1,4,25,20,2,30,1,4,6,14,13,4,3,4,1,4,17,
6,7,1,1,3,4,24,2,20,3,3,7,2,2,3,1,1,15,10,11,5,10,5,8,3,1,1,8,4,30,5,22,15,14,5]),
(1232,2976,[1,4,1,4,6,5,2,3,2,5,11,2,2,6,16,5,14,7,9,21,6,6,13,17,16,9,22,3,1,2,15,8,1,17,15,9,16,17,2,2,4,3,1,3,1,1,17,6,8,7,6,6,3,9,4,1,9,5,18,4,
7,21,3,11,16,4,1,1,9,36,1,2,7,10,18,16,10,21]),
(1320,4320,[41,53,11,1,6,14,32,3,33,1,8,22,17,32,21,8,6,44,88,1,15,4,7,48,13,2]),
(1386,3744,[8,1,16,11,30,37,11,5,5,3,11,3,22,27,9,4,23,11,7,9,11,32,1,9,6,4,27,42,14,23,3,18,2,3,20,32,23,6,2,12,9,23,38,8]),
(1540,4032,[46,59,10,36,17,81,5,2,43,18,17,41,11,1,13,41,37,50,26,10]),
(1584,4836,[18,8,18,10,5,3,8,3,23,6,20,53,4,21,4,32,1,30,20,14,11,50]),
(2310,6912,[102,53,29,273,56,18,24])
]
private def b10_g4 : List (ℕ × ℕ × List ℕ) := [
(624,1736,[595,5,1,5,2,3,6,2,1,6]),
(728,1680,[571,7,13,5,6,1,5,1,3,14,1,3,3,2]),
(780,2352,[382,11,2,1,45,1,11,2,2,4,14,9,13,3,11,2,4,8,4,2,2,2,2,3,7,33,3,18,8,30]),
(936,2730,[6,39,12,11,36,13,8,4,4,7,1,11,2,2,23,5,1,2,9,4,3,5,19,9,4,26,8,29,3,2,3,12,4,4,3,10,8,1,3,64,6,15,32,7,6,9,21,13,2,10,10,24,1,5,3,33]),
(1040,2604,[55,8,13,2,8,46,21,15,18,60,11,1,8,105,34,64,53,13,12]),
(1092,3136,[51,7,4,3,30,32,55,8,115,175,55,27]),
(1170,3276,[148,33,4,102,33,29,43,113,69,62]),
(1456,3472,[41,36,37,222,34,45,51]),
(1560,5040,[77]),
(1638,4368,[226,105,157]),
(1820,4704,[209,341])
]
private def b10_u1 : List ℕ := [114,50,111,31,52,196,64,13,7,72,64,278,21,349,36,5,301,229,42,13,12,46,24,109,35,50,47,106,90,80,16,37,1,242,29,18,139,40,56,21,62,166,202,137,45,72,52,41,148,19,94,336,24,50,88,38,93,22,34,1,
44,11,15,22,34,5,44,39,18,18,145,138,28,113,40,99,13,90,162,65,107,141,89,48,31,191,63,51,38,82,79,53,27,33,263,164,129,88,190,30,168,31,1,63,61,89,299,32,72,44,152,37,8,6,30,203,18,133,8,98,
80,52,138,145,204,25,37,16,105,73,17,88,222,89,25,64,21,125,156,306,18,150,102,52,223,114,504,13,41,12,93,12,140,138,55,44,22,21,112,3,133,1,13,11,95,7,7,59,114,36,74,173,75,10,6,186,106,68,106,6,
24,83,52,18,23,184,61,82,68,41,18,75,21,24,247,2,35,91,219,211,118,10,17,64,9,27,97,257,61,89,32,70,22,92,2,3,39,4,19,45,82,155,15,70,22,1,73,3,51,77,23,64,65,193,33,64,224,80,6,102,
40,6,262,29,81,127,100,156,24,37,276,26,18,145,45,90,42,5,13,148,91,97,91,64,13,32,250,65,31,64,61,19,107,198,212,94,336,6,90,175,292,38,36,29,29,334,40,113,55,137,277,62,64,26,27,32,190,38,45,9,
22,79,72,9,8,31,179,50,168,51,29,27,41,86,124,105,57,107,14,101,52,47,22,181,88,242,178,8,20,15,30,165,181,253,54,6,30,42,53,3,106,29,93,29,14,230,15,419,121,93,74,8,100,141,8,66,237,46,40,181,
6,233,17,26,184,57,19,59,269,50,51,121,22,249,11,13,13,5,114,11,509,9,105,25,36,288,79,168,67,70,2,11,181,47,72,51,73,80,15,1,37,1,90,104,50,27,157,12,25,3,35,21,21,7,41,175,4,1,69,64,
19,50,9,128,23,22,84,81,40,77,31,180,163,106,6,156,1,20,17,93,57,44,11,46,5,25,44,8,49,19,58,252,103,50,19,80,103,90,229,15,230,37,42,275,30,31,7,82,132,84,157,156,36,11,4,169,38,13,226,198,
13,18,64,61,19,120,75,174,32,72,26,18,94,58,37,14,18,12,127,45,31,18,133,90,29,247,10,69,148,30,67,60,158,73,17,51,37,91,131,89,37,73,39,86,43,437,123,8,50,93,1,29,61,162,108,6,241,263,13,53,
95,10,404,16,83,32,104,29,1,2,11,11,95,337,79,226,31,18,56,5,120,155,58,148,79,105,52,8,192,93,21,24,247,37,8,33,71,110,88,119,187,61,53,9,14,13,97,407,32,47,45,98,42,19,45,15,203,104,3,50,
43,90,41,23,6,349,64,150,60,14,234,122,140,29,81,227,156,24,53,43,243,11,7,108,3,79,132,5,13,53,35,71,80,97,155,13,13,5,14,42,158,50,65,31,125,31,95,32,96,24,46,39,246,3,79,211,64,6,22,15,
15,213,72,219,1,38,36,29,60,52,41,127,49,34,9,44,22,78,55,137,133,59,85,29,33,64,47,18,121,127,54,182,8,79,113,24,133,227,30,31,150,268,160,7,47,273,18,171,2,3,26,9,44,74,27,64,73,346,210,13,
30,84,44,4,316,11,82,114,13,123,289,25,18,56,9,56,55,88,24,8,220,17,12,25,41,32,78,33,1,139,127,45,49,6,250,86,181,203]
private def b10_s : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(1875186,721,27468,80080,2,[(2,2),(3,2),(7,1),(109,1)]),
(1581306,647,70700,177072,2,[(2,2),(5,2),(7,1),(101,1)]),
(2189994,779,19560,59040,2,[(2,3),(3,1),(5,1),(163,1)]),
(1958994,741,13944,40320,2,[(2,3),(3,1),(7,1),(83,1)]),
(2205649,764,71424,212576,2,[(2,8),(3,2),(31,1)]),
(1907821,726,30080,73440,2,[(2,7),(5,1),(47,1)]),
(2150209,776,8544,22680,2,[(2,5),(3,1),(89,1)]),
(2029374,757,3584,8184,2,[(2,9),(7,1)]),
(2090103,760,25272,76440,2,[(2,3),(3,5),(13,1)]),
(1910903,736,3936,10584,2,[(2,5),(3,1),(41,1)]),
(2159767,778,7410,20160,2,[(2,1),(3,1),(5,1),(13,1),(19,1)]),
(2160460,763,51740,117600,2,[(2,2),(5,1),(13,1),(199,1)]),
(1746666,705,6432,17136,2,[(2,5),(3,1),(67,1)]),
(2170866,781,4050,11253,2,[(2,1),(3,4),(5,2)]),
(1505700,631,70854,165528,2,[(2,1),(3,1),(7,2),(241,1)])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem band10_ok (m n : ℕ) (hm_lo : 640 ≤ m) (hm_lt : m < 1024)
    (hn_lo : 1406395 ≤ n) (hn_hi : n < 2277959) (hna : n < a (m + 1)) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b :=
  band_sound 60480 50400 55440 65520 640 1406395 2277959 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    b10_g1 b10_g2 b10_g3 b10_g4 b10_u1 b10_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m n hm_lo hm_lt hn_lo hn_hi hna

-- Band 11: m in [800, 1024), n in [2277959, 3875933)
private def b11_g1 : List (ℕ × ℕ × List ℕ) := [
(720,2418,[777,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1]),
(756,2240,[785,1,1,1,1,1,1,1,1,1,1,1,1,1,1]),
(840,2880,[651,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,3,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,1,1,1,5,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,
1,1,1,1,1,1,1,1,1,1,1,3,1]),
(864,2520,[699,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1]),
(960,3048,[534,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,2,1,1,1,1,
1,2,1,1,2,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,2,1,1,2,1,1,2,1,2,1,2,3,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,
1,2,1,2,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,2,1,1,1,1,1,2,1,1,2,1,1,2,1,1,2,1,1,4,1,1,1,1,1,1,1,1,1]),
(1008,3224,[441,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,
1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,2,2,1,1,1,1,2,1,1,1,1,3,
1,1,1,2,1,1,1,2,1,1,1,2,2,1,3,3,1,1,2,1,2,1,2,2,1,1,1,1,2,1,1,1,3,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,4,1,1,2,1,3,1,1,3,1,2,1,
2,1,2,1,2,1,1,2,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,2,1,1,1,2,1,2,1,1,1,2,1,2,1,1,1,2,1,1,1,1,2,2,1,1,2,1,1,2,1,1,1]),
(1080,3600,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,
1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,2,1,2,1,1,2,1,1,1,1,1,1,
1,1,1,1,2,3,2,2,1,1,2,2,1,1,1,1,1,1,1,1,2,4,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,3,
1,1,1,1,2,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,1,1,2,2,3,5,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,
2,2,1,1,1,1,2,1,1,1,1,1,1,2,1,2,1,3,1,1,1,1,1,1,1,1,4,1,1,2,2,1,1,5,2,1,2,1,2,1,1,1,1,2,1,1,3,1,1,1,1,2,1,3,1,1,1,1,1,1,
1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,2,1,1,2,1,1,2,2,1,1,2,1,2,1,1,1,1,2,1,3,2,1,1,1,1,2,2,1,3,1,1,2,2,2,1,3,
4,1,2,1,1,2,1,1,2,1,1,1,2,1,2,4,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,2,1,2,2,1,1,1,3,4,1,1,5,1,2,1,2,1,3,2,1,1,1,1,3,2,1,1,2,2,
2,2,1,2,1,2,2,2,3,4,1,4,1,3,3,1,1,2,1,3,1,3,6,1,1,3,1,1,1,1,5,3,1,2,1,2,1,1,3,1,4,1,1,1,1,4,4,1,2,1,1,1,1,1,1,1,5,2,1,2,
1,1,1,2,2,1,1,2,2,2,1,1,2,1,2,1,2,2,2,3,1,1,1,1,1,3,1,1,1,3,2,1,3,1,1,1,1,3,1,2,3,1,1,1,5,2,1,2,1,1,1,1,1,1,1,4,1,3,3,1,
2,1,1,2,3,4,1,1,2,1,1,2,2,2,1,1,7,1,7,1]),
(1120,3024,[393,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,
1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,2,1,1,2,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,3,3,1,1,3,2,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,
1,1,1,1,1,1,1,1,1,2,2,1,2,1,2,1,1,1,1,1,1,1,2,1,3,2,1,1,1,1,1,1,1,3,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,3,2,1,2,1,1,1,1,1,1,1,
4,2,1,2,1,1,1,1,4,2,1,1,1,2,3,1,1,2,1,1,1,1,2,1,3,1,1,1,1,1,1,2,1,1,1,2,1,5,1,1,1,1,2,2,2,2,1,1,1,2,1,1,1,2,1,1,2,1,1,1,
1,1,1,2,1,1,1,1,1,1,3,4,1,2,4,2,3,2,1,1,1,1,1,1,2,1,1,1]),
(1260,4368,[1,1,1,1,1,1,1,1,1,2,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,2,2,3,1,1,1,1,1,1,1,2,1,1,
1,1,1,3,1,1,1,2,1,1,2,1,2,1,2,3,1,1,1,1,1,3,2,1,1,1,1,1,1,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,3,1,3,1,
1,1,1,2,2,1,1,2,1,1,1,1,1,2,1,1,1,2,1,2,1,1,1,1,1,1,1,1,2,1,2,1,2,1,2,1,1,1,1,1,1,1,2,1,3,1,2,2,1,1,1,1,1,3,1,1,1,2,1,2,
1,1,3,1,1,2,1,1,1,1,3,1,1,2,2,1,1,1,2,3,1,1,2,1,2,1,1,1,1,1,1,1,1,1,1,3,2,1,1,1,2,4,1,4,1,2,1,2,1,1,1,1,3,1,3,1,1,1,5,3,
3,1,1,1,2,1,7,2,2,1,4,3,1,1,1,3,1,1,1,2,3,1,1,1,1,2,4,1,1,1,1,1,3,3,1,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,3,1,1,1,2,1,1,7,2,
3,1,1,1,1,1,1,1,2,1,2,2,1,2,2,2,8,1,1,1,1,1,3,2,1,3,1,4,1,1,2,3,4,2,1,1,1,1,2,2,2,1,1,2,1,1,1,1,1,2,1,1,2,6,2,1,5,1,2,1,
1,1,5,1,1,1,1,1,1,1,3,3,1,1,2,2,1,2,2,2,3,3,1,2,1,2,1,1,1,2,2,8,1,1,2,1,3,3,1,3,1,2,1,2,3,1,1,1,2,1,2,2,2,1,1,1,1,1,1,6,
2,1,2,1,1,1,4,1,8,2,3,1,1,2,1,4,2,1,1,3,3,2,9,3,8,9,4,4,2,2,4,4,4,2,1,2,1,5,3,2,2,1,4,1,1,3,6,1,1,6,1,1,2,5,6,2]),
(1344,4064,[1,1,1,1,1,1,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,1,1,1,1,1,1,1,2,1,2,
1,1,2,1,1,1,1,1,2,1,1,2,2,1,2,1,1,1,1,1,1,1,2,1,1,2,1,1,1,1,1,1,2,1,1,1,1,1,2,1,2,1,1,1,1,1,1,1,2,1,2,1,1,1,1,4,1,1,1,1,
1,1,1,1,1,1,1,1,1,1,1,3,1,1,2,1,1,1,2,1,1,3,3,1,1,2,2,1,2,3,2,1,1,1,1,1,2,1,1,2,2,2,1,1,1,2,1,1,2,1,2,1,4,1,1,1,1,1,1,1,
2,1,2,1,1,1,1,1,2,2,1,1,2,1,2,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,2,2,1,1,1,1,2,1,1,1,2,3,2,2,1,1,1,1,1,1,1,1,2,1,2,1,1,1,1,1,
1,2,1,1,1,1,1,2,3,1,1,1,3,1,2,1,1,1,4,1,1,1,1,3,1,1,1,3,1,1,1,2,1,2,3,1,3,2,1,1,1,2,1,2,3,1,1,2,1,2,3,1,1,1,1,4,2,1,2,1,
1,1,2,1,1,7,2,5,2,2,2,1,1,1,1,1,2,2,1,1,1,2,3,7,2,1,1,1,1,8,1,2,8,1,2,2,1,1,3,3,5,6,1,2,2,1,1,3,1,1,6,1,1,1,1,2,2,1,1,1,
1,1,2,1,2,1,3,1,1,1,1,1,2,2,1,1,2,1,3,2,4,1,1,3,1,2,1,1,2,3,1,6,2,1,2,1,2,3,6,1,1,1,1,2,1,1,3,1,2,2,6,2,1,4,1,2,2,1,3,2,
2,1,1,5,1,1,1,3,1,1,2,2,1,1,1,2,1,1,2,3,2,2,3,5,5,7,1,2,1,1,1,3,2,2,1,4,6,8,1,3,1,2,2,2,3,2,1,3,2,2,2,1,1,1,1,2,2,1,1,2,
4,1,5,3,2,2,7,3,2,2]),
(1440,4914,[2,1,3,1,1,1,2,1,2,3,2,3,1,2,1,2,1,2,1,1,2,5,2,2,1,6,3,1,2,2,1,1,2,1,1,1,1,2,1,1,2,5,2,4,1,1,1,2,3,3,1,2,1,4,4,2,1,1,2,5,
1,2,2,3,1,3,1,1,1,2,1,4,2,1,2,3,1,1,2,1,4,3,1,2,1,1,2,1,2,3,2,2,1,2,3,1,2,2,2,5,2,1,1,1,4,1,2,1,1,5,1,4,4,1,2,3,2,1,5,4,
1,5,3,1,4,1,1,2,3,3,1,2,2,1,1,1,1,3,1,1,2,3,3,3,2,1,2,3,3,7,3,2,2,4,4,2,2,1,1,2,2,3,3,3,7,3,1,4,1,6,1,1,1,1,1,2,1,3,2,1,
3,2,4,1,1,1,1,1,2,1,1,9,1,3,1,5,2,1,9,3,1,6,1,1,3,1,1,4,1,2,1,1,2,1,2,1,1,1,1,2,1,2,2,2,2,2,1,6,2,3,1,3,1,1,1,1,3,3,4,2,
3,1,1,3,2,3,3,1,1,1,1,1,1,3,5,12,3,4,4,4,7,3,4,2,10,2,3,1,2,4,6,2,2,2,5,6,2,1,4,1,6,4,1,2,12,4,4,5,2,8,10,10,3,4,2,1,1,2,2,2,
6,3,4,4,2,1,1,1,3,2,3,2,6,2,2,2,2,3]),
(1512,4800,[3,2,2,2,2,1,1,1,3,1,2,2,1,2,1,1,3,3,1,1,1,5,1,1,2,2,2,2,4,4,1,1,1,2,4,2,1,2,1,2,1,3,1,1,8,3,3,2,2,2,4,1,1,5,1,1,1,3,3,1,
2,1,1,3,2,1,2,1,1,2,1,2,2,2,1,1,1,3,6,4,1,1,2,1,1,2,6,1,4,3,2,1,4,1,1,5,2,2,2,1,1,1,2,1,4,1,2,3,1,1,2,1,6,5,3,1,2,1,1,4,
1,3,1,1,6,3,1,1,2,1,4,4,2,6,2,3,2,1,2,1,1,1,1,1,2,1,2,1,1,2,1,2,2,8,3,3,5,2,6,1,1,2,1,1,2,3,1,2,2,1,2,3,2,2,5,2,1,1,2,1,
1,1,2,2,1,1,3,8,4,14,2,1,2,2,5,1,3,2,4,5,2,4,1,1,1,5,2,2,2,7,7,6,4,2,9,4,2,1,1,1,14,4,4,2,16,2,3,6,1,3,2,4,3,3,3,17,2,1,2,8,
1,3,1,5,4,3,9,5,9,5,2,4,5,2,11,1,2,10,6,2,2,8,10,4,6,3,3,2,1,4,6,9,1,9,8,4,1,1,1,4]),
(1680,5952,[2,1,3,1,3,7,5,11,3,3,8,4,5,1,1,1,1,3,3,3,15,7,2,5,1,6,4,4,3,2,1,4,3,1,5,4,15,2,3,5,1,3,2,6,6,1,1,1,3,3,1,1,7,6,8,1,2,3,5,2,
2,4,4,8,5,2,2,3,1,3,10,13,10,3,2,1,4,1,3,5,3,1,1,18,4,2,1,5,6,2,1,3,1,3,5,1,2,2,4,1,6,4,1,4,16,10,7,4,2,2,7,1,10,14,1,3,21,2,8,1,
4,5,4,3,5,15,6,1,2,7,8,11,7,15,1,2,4,1,16,9,3,2,1,1]),
(1728,5080,[1,2,2,1,1,1,2,3,4,1,2,2,1,3,1,3,1,2,2,2,5,2,1,3,8,3,1,1,2,1,2,5,1,1,3,3,3,7,1,4,1,3,4,4,6,1,2,2,1,1,3,1,3,1,3,1,1,2,6,1,
1,1,3,6,7,1,4,3,2,4,4,2,1,1,1,4,2,1,1,2,4,1,1,1,1,4,1,3,5,1,1,2,2,3,3,6,3,2,4,1,3,1,1,15,4,1,2,3,1,1,3,3,2,3,2,2,2,2,1,2,
6,2,5,3,3,4,3,6,4,1,1,1,1,2,2,1,2,1,5,3,3,2,1,10,1,3,1,2,1,1,3,2,2,3,1,3,1,3,2,6,1,9,1,15,2,1,6,6,1,8,6,2,1,7,6,4,1,1,5,1,
2,3,1,7,2,4,2,1,1,3,3,2,3,4,2,9,3,3,1,7,3,3,2,5,5,13,6,1,2,3,3,2,3,1,1,1,2,1,1,5,2,2,1,2,1,7,11,1,1,6,1,5,4,1,1,1,1,2,10,3,
1,1,4,14,1]),
(1890,5760,[1,1,26,20,7,3,9,2,10,7,4,10,1,2,6,4,1,1,3,1,5,1,5,8,4,3,1,7,3,1,13,7,11,4,6,1,5,18,8,5,5,17,7,2,11,14,5,8,3,2,5,1,6,3,4,4,12,2,2,6,
2,7,2,2,6,3,4,2,7,1,2,4,2,11,2,9,22,6,8,22,2,9,1,9,1,2,10,1,4,13,1,7,2,3,31,3,2,2,12,1,1,6,1,4,10,2,2,3,2,2,7,1,2,15,17,7,32,6,29,6,
3,4,8,6,3,2,4,6,5,5]),
(2016,6552,[11,2,4,3,2,11,6,8,4,8,1,2,9,9,2,20,6,10,9,5,10,1,17,3,1,4,22,3,17,7,6,17,2,7,18,11,8,13,3,3,2,4,18,11,12,2,12,1,19,38,7,4]),
(2240,6096,[3,6,15,9,3,8,2,5,2,8,2,7,3,1,3,13,1,7,2,2,16,3,6,16,10,3,1,9,4,1,1,3,1,4,2,7,10,2,8,8,9,3,12,1,1,10,1,2,6,11,8,5,10,15,7,21,6,2,7,6,
5,5,1,5,1,10,4])
]
private def b11_g2 : List (ℕ × ℕ × List ℕ) := [
(900,2821,[627,2,1,3,1,1,1,3,2,1,1,1,2,1,7,1,4,2,1,1,2,1,1,1,1,2,2,1,1,1,1,2,1,1,1,1,1,2,2,1,1,4,1,1,1,5,1,1,1,1,1,4,2,1,3,1,1,2,3,1,
1,1,1,1,1,1,2,2,1,2,1,1,1,2,2,1,1,1,1,1,1,1,1,2,3,1,2,2,1,1,3,4,1,1,5,2,1,3,2,3,5,3,1]),
(1050,2976,[480,3,1,1,1,1,1,1,4,4,1,1,1,2,1,1,2,3,1,1,1,1,2,2,1,1,1,2,1,3,2,1,1,1,1,1,2,2,1,1,1,2,1,1,3,5,2,1,3,1,2,8,2,2,1,1,1,1,1,1,
1,1,2,2,4,4,1,1,1,3,1,1,1,4,1,2,1,4,1,1,1,1,2,1,3,1,1,1,2,1,1,1,1,1,1,1,2,2,1,1,1,3,1,4,1,1,8,1,3,1,3,1,5,1,4,1,1,1,2,1,
1,2,6,4,1,2,1,2,2,1,4,9,6,4,2,2,1,1,2,2,1,2,1,1,6,1,1,2,3,3,1,1,1,3,2,2,1,1,1,1,3,1,1,1,1,4,2,2,6,1,1]),
(1200,3844,[1,1,1,2,1,1,2,2,4,2,1,1,2,1,1,1,1,5,3,5,1,2,1,1,2,4,2,2,3,1,1,2,3,3,6,1,8,5,1,2,2,1,1,1,2,1,2,1,1,1,1,1,1,4,4,1,3,2,2,1,
1,1,2,1,2,1,1,1,1,2,1,3,1,1,1,2,1,3,2,3,5,5,1,1,2,1,1,1,3,1,5,2,1,2,1,1,1,1,1,1,3,2,1,1,2,2,2,4,3,1,3,2,1,5,2,2,1,2,1,3,
1,2,1,4,1,3,2,4,4,1,9,1,2,4,2,5,3,1,2,2,5,1,2,1,2,3,1,1,2,1,3,1,3,1,1,5,3,1,3,4,2,1,2,3,1,2,6,1,2,1,1,1,3,8,1,1,1,1,4,3,
4,2,1,7,1,1,1,1,2,2,2,1,4,1,8,5,1,4,1,2,3,3,1,2,2,2,1,1,4,2,2,2,2,1,2,3,1,4,2,6,9,3,1,2,1,1,1,9,5,1,1,2,1,2,1,3,1,1,1,10,
2,1,1,4,1,2,3,2,2,2,3,4,3,1,5,9,1,3,1,4,8,2,2,2,5,5,2,1,4,1,3,2,5,2,1,4,2,5,4,2,1,10,6,1,6,2,2,2,6,4,9,1,1,5,2,5,1,1,1,16,
7,1,3,3,3,4,5,5,1,3,1,2,9,2,4,1,2,4,2,4,2,2,1]),
(1400,3720,[1,1,2,3,2,5,1,3,4,2,3,1,2,3,3,8,1,1,2,1,2,2,1,3,3,3,2,1,1,1,2,2,2,5,7,3,1,3,3,2,6,1,8,1,2,2,8,1,4,1,2,3,3,3,8,2,2,3,1,9,
4,1,2,1,3,1,4,1,1,1,3,11,2,5,1,2,1,3,2,6,1,3,3,3,1,6,2,1,2,2,3,1,2,1,2,1,9,1,3,5,7,1,1,2,1,4,1,3,2,13,4,4,2,1,3,2,4,3,5,1,
2,3,1,1,1,5,1,1,2,2,2,4,1,1,1,1,1,1,1,4,1,1,2,1,1,6,1,3,1,6,7,4,2,2,1,1,3,2,2,2,6,2,1,4,1,4,3,2,2,5,2,4,1,4,5,2,2,9,1,4,
2,8,1,8,15,2,3,1,3,3,4,3,7,4,2,1,3,1,1,4,5,9,1,1,5,11,10,4,6,5,5,4,4,3,1,2,1,1,1,1,1,5,9,5,10,1,4,1,11,3,5,6,3,4,3,1,10,1,2,2,
32,9,1,1,6,8,1,1,4]),
(1800,6045,[2,1,6,16,8,2,18,9,10,15,9,22,1,2,5,5,32,5,5,6,1,8,2,3,7,14,3,7,18,5,6,10,5,6,10,65,17,1,1,9,7,4,3,1,8,9,3,3,2,13,10,1,1,21,24,6,6,1,9,1,
18,4,6,2,3,12,9,11,14,4,3,5,9,2,2]),
(2100,6944,[24,12,32,5,32,4,23,10,9,23,7,20,62,4,16,20,7,4,14,9,3,28,15,20,30,8,13]),
(3150,9672,[27,16,47,10,13,5,1,5,18,1,18,17,1,51,27,2,5,2,16,22,2,4,5,6,7,29,11,7,5,1,15,2,17,33,8,1,4])
]
private def b11_g3 : List (ℕ × ℕ × List ℕ) := [
(792,2340,[757,2,1,1,1,1,1,1,1,1,1,1,1,2,2,2,1,1,1,2,1,1,1,1,1,1,1,1,1,1,4,1,1,1,1]),
(880,2232,[738,1,1,1,1,1,2,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,4,2,2,1,1,1,1,2,2,2,1,2,2,1,1,1,3,1,1,1,1,1,1]),
(924,2688,[637,1,1,1,1,1,1,1,1,3,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,2,1,1,1,3,1,2,1,2,1,1,2,2,1,1,2,1,1,1,1,1,1,
1,2,2,1,1,1,1,2,1,2,2,1,4,1,1,1,2,1,1,3,1,1,2,1,3,1,1,1,2,1,1,1,1,2,1,2,1,2,1,1,1,1,1,3,1,1,2,1,2,2,1,1,1,1,2,3,2,1,1,1,
1,1,1,1]),
(990,2808,[571,1,2,1,2,1,1,1,1,2,2,1,1,1,2,3,1,1,4,1,1,1,4,2,1,1,2,2,2,1,1,2,3,1,1,1,1,2,1,2,2,1,1,3,1,2,2,5,1,3,1,3,1,2,1,1,3,1,2,2,
4,1,1,1,3,2,1,1,1,1,2,1,1,1,4,2,2,1,2,2,1,2,1,3,2,4,1,2,1,1,2,1,3,2,3,1,1,2,1,1,1,1,2,1,1,1,2,1,1,2,1,1,2,2,4,1,1,4,4,2,
1,1,3,1,3,1,1,7,2,1,1]),
(1232,2976,[266,1,1,2,1,1,6,1,1,3,3,2,1,1,1,1,1,2,1,2,2,1,1,2,1,1,1,1,2,1,1,1,2,4,1,1,1,4,1,3,1,1,1,1,1,2,3,1,1,2,1,1,2,1,1,1,1,1,1,1,
3,1,1,2,1,1,2,1,3,2,4,1,2,2,2,3,1,4,1,1,1,2,2,1,1,1,1,1,1,1,2,1,6,2,1,1,1,1,1,1,4,3,1,1,1,1,3,1,1,1,1,1,1,3,1,2,4,2,1,1,
2,1,1,3,1,1,1,1,3,6,1,1,3,1,1,1,1,3,2,1,1,2,2,1,3,1,1,1,2,1,1,5,1,1,2,2,1,4,3,1,1,1,1,4,1,3,3,1,2,4,1,1,1,2,1,1,1,1,1,1,
1,2,2,8,3,2,2,5,1,1,2,1,1,2,2,4,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,3,6,1,1,1,1,1,1,3,1,1,3,4,1,1,6,1,1,3,2,3,4,1,3,3,2,3,2,2,
1,2,3,2,1,1,1,2,4,1,1,3,2,1,1,1,3,1,2,2,1,5,2,6,2,1,8,9,1,1,1,2,4,9,1,6,2,2,1,5,2,4,1,3,2,2]),
(1320,4320,[2,1,1,5,16,1,9,4,2,2,8,2,4,3,3,9,1,4,4,8,2,1,1,1,3,7,1,1,1,1,3,2,1,2,3,3,4,1,2,2,1,7,4,1,6,6,2,2,1,3,3,1,1,4,6,1,2,2,1,1,
2,2,2,1,2,1,1,2,2,1,1,5,4,1,4,2,6,1,4,7,5,2,5,2,3,9,2,1,2,3,3,7,9,4,1,1,7,2,2,1,1,1,3,1,7,3,2,1,1,1,8,2,2,1,2,2,3,2,1,1,
2,2,10,4,5,3,1,6,5,1,4,4,2,1,2,3,7,5,1,2,7,3,2,1,2,2,1,1,2,8,2,1,2,2,1,1,4,4,2,2,14,4,2,6,2,4,1,1,2,1,1,2,3,3,9,1,2,1,1,4,
1,1,6,2,2,3,8,3,2,4,2,3,1,3,2,9,3,2,6,2,5,7,1,2,1,7,2,9,1,6,3,1,8,6,1,1,31,6,8,13,11,6,1,4,5,14,6,5,1,7,17,1]),
(1386,3744,[2,2,2,1,1,11,5,1,2,1,1,1,3,1,2,1,2,4,1,3,2,1,1,2,1,1,3,1,1,1,1,4,4,3,1,1,2,7,4,2,4,5,1,1,1,1,3,3,3,1,1,3,2,1,2,2,2,1,1,4,
1,2,1,2,5,3,2,5,4,1,3,1,1,1,2,2,8,1,2,5,1,1,4,1,3,1,3,2,1,2,2,3,7,5,1,2,1,1,1,2,5,7,4,2,1,6,3,4,3,1,2,1,3,1,1,10,2,8,4,1,
6,1,1,1,1,5,2,1,4,5,1,2,1,1,2,5,3,1,6,2,1,5,3,14,3,4,2,2,1,3,12,1,2,11,3,1,4,8,3,2,3,6,2,1,1,2,2,7,3,1,3,4,9,11,12,3,3,6,3,8,
5,1,1,1,6,1,2,2,1,5,1,2,5,5,2,17,7,15,2,2,17,2,3,3,20,17,2,6,3,1,3,5,1,15,1,17,23,5,3,1,2,6,15,2,9,8,1]),
(1540,4032,[5,19,4,5,2,1,8,5,8,6,2,1,7,16,1,3,6,10,3,3,18,1,11,3,1,2,2,3,2,20,4,4,2,1,7,7,6,13,4,9,5,1,5,3,4,7,4,2,20,1,7,3,2,3,3,1,7,7,3,8,
6,2,1,7,5,8,5,1,2,7,5,6,10,13,15,5,1,7,1,3,1,14,9,7,5,1,10,10,5,23,2,3,3,7,1,6,2,8,1,3,2,6,13,2,3,8,2,1,21,4,1,8,31,1,10,3,12,5,10,17,
11,5,5,25,1,5,16,7]),
(1584,4836,[5,10,8,3,3,6,7,9,7,1,2,1,1,1,2,4,14,5,7,10,7,3,8,2,1,15,1,20,4,1,7,4,1,7,7,6,5,2,7,3,7,1,3,1,2,6,3,11,5,11,3,14,2,1,5,11,22,3,4,8,
1,10,6,29,4,12,18,14,1,2,4,1,2,3,1,4,9,1,3,1,36,2,1,7,3,20,7,1,4,3,3,4,10,3,16,3,2,15,1,10,8,11,6,24,6,24,2,32,6,10,7]),
(1848,5760,[3,19,11,7,17,12,5,3,19,14,17,37,44,6,12,14,30,16,10,31,2,37,67,9,6,20,31,39,10,1,2,7,63,4]),
(1980,6552,[24,14,28,19,1,33,16,24,20,17,21,42,58,6,13,15,6,19,15,51,58,28,4]),
(2310,6912,[54,4,31,3,27,36,15,24,9,30,70,7,14,59,74,56,1,1,16,6,42,129,60])
]
private def b11_g4 : List (ℕ × ℕ × List ℕ) := [
(780,2352,[762,1,1,4,4,2,3,2,2,12,2,2,1,1]),
(936,2730,[638,5,3,2,2,8,3,1,2,8,3,1,4,1,2,1,12,3,6,4,10,2,2,4,1,2,1,1,3,1,3,7,1,5,5,3,2,6,4,5,1,1,3,16]),
(1040,2604,[593,1,1,2,2,4,1,2,3,1,8,1,13,5,8,1,3,4,7,14,12,2,17,1,3,6,2,10,2,6,1,1,1,1,4,1,14,9,3,1,1,2,19,4]),
(1092,3136,[381,5,11,16,5,8,7,3,3,3,3,3,6,3,2,5,6,4,8,15,1,4,4,3,1,8,10,1,1,3,5,1,1,1,1,6,1,1,2,1,5,4,9,5,2,12,5,11,1,18,2,4,30,3,12,7,3,14,3,2,
1,8,19,8,3,1,2,7,6,5,3,4,7,4,10,2,3]),
(1170,3276,[129,1,26,7,16,4,7,5,2,4,25,21,4,3,2,2,13,2,14,11,6,10,2,4,8,4,21,2,11,22,7,1,2,1,2,39,2,3,2,10,25,8,10,5,4,2,21,6,2,1,8,16,9,1,2,29,4,6,8,52,
5,9,18,31,1,3,4,11,10,4,7,5,1,3]),
(1456,3472,[7,13,8,2,3,18,9,9,49,24,1,10,64,48,5,2,8,6,10,6,39,9,4,16,3,4,4,33,1,2,46,8,27,43,11,3,12,5,8,3,5,21,21,1,2,1,45,4,50,64]),
(1560,5040,[109,4,6,8,31,27,18,14,9,70,2,1,2,212,24,43,34,121,3]),
(1638,4368,[29,22,1,46,4,36,52,42,3,10,1,18,5,15,22,25,174,19,92,124,3,2,11,32,8]),
(1820,4704,[66,27,6,16,27,122,39,164,31,140,7,33,5,12,88]),
(1872,5642,[42,77,13,43,4,58,35,39,20,1,38,33,36,18,3,5,39,25,2,11,1,28,4,11]),
(2184,6720,[201,149]),
(2730,8064,[118,43,483,64,45,5,1])
]
private def b11_u1 : List ℕ := [19,145,111,10,51,4,122,176,11,61,64,206,72,21,109,35,34,10,7,53,30,5,107,36,12,32,93,98,29,98,2,12,71,56,58,64,6,60,49,100,71,28,7,122,96,37,151,94,27,11,183,3,94,108,72,81,40,83,13,5,
35,136,106,16,51,14,131,114,16,186,113,10,15,15,21,6,31,13,47,39,9,14,7,125,40,65,22,97,12,13,59,42,16,10,14,40,11,76,43,7,29,127,125,13,38,129,6,49,30,65,8,21,32,46,43,73,25,168,60,33,
9,93,80,22,39,89,82,11,13,156,92,160,51,106,125,81,22,128,34,44,192,22,150,3,57,121,8,93,17,31,38,16,74,178,32,53,41,70,35,34,6,241,21,223,8,5,38,130,68,16,102,96,125,140,168,54,41,48,25,71,
30,23,26,45,15,57,45,28,26,24,37,95,29,4,9,5,94,9,18,10,16,28,69,40,81,10,120,31,32,90,44,13,146,239,62,48,38,22,1,59,58,30,52,112,5,38,100,80,6,94,12,65,98,77,8,20,50,14,132,77,
95,32,4,31,31,94,119,44,18,16,146,24,138,42,17,14,9,5,115,16,143,79,22,84,69,39,53,10,51,139,122,38,28,19,9,44,16,34,10,71,35,9,255,41,11,43,105,2,33,364,158,24,57,13,108,8,3,76,43,14,
177,34,88,19,28,74,103,143,11,27,11,186,14,106,71,26,4,76,49,9,40,36,45,40,118,91,53,6,29,37,4,245,15,1,78,84,24,53,83,123,46,7,168,1,3,18,45,8,124,166,91,57,19,176,13,18,13,1,80,170,
67,93,14,63,30,9,34,240,80,191,30,59,93,10,234,92,52,67,74,183,35,132,343,25,87,12,14,64,31,13,59,56,161,5,84,2,29,36,60,66,36,174,37,16,30,49,142,3,157,11,37,9,1,43,23,78,4,177,5,1,
50,117,42,36,42,49,60,11,120,41,113,6,13,28,22,118,37,26,21,11,10,2,5,8,100,133,24,16,10,145,12,39,15,82,44,69,160,91,15,16,52,70,39,45,21,90,8,2,10,32,110,42,76,14,37,43,66,59,81,22,
121,41,188,6,26,188,7,75,63,37,50,21,29,37,4,261,15,8,35,38,40,42,139,16,162,78,46,77,87,38,19,9,7,3,59,114,143,41,9,12,121,51,4,122,135,47,5,14,62,49,59,90,216,43,7,71,23,9,46,124,
37,17,199,19,71,206,5,44,63,91,5,65,55,71,26,109,22,96,128,71,25,58,10,13,4,47,147,3,35,29,42,19,77,59,39,46,8,1,19,104,53,50,86,106,5,76,72,4,164,3,18,58,165,68,205,30,160,78,22,101,
108,99,124,1,10,18,153,99,38,27,200,73,21,78,43,37,61,44,70,12,2,40,93,104,78,56,5,89,514,51,71,35,29,49,128,145,4,155,88,21,85,5,92,47,67,15,49,43,75,20,101,121,50,45,26,6,94,44,26,20,
20,29,239,13,69,93,77,167,75,8,117,96,192,14,245,14,22,89,25,12,104,94,43,14,32,163,60,30,12,5,103,18,10,16,97,40,111,1,85,14,5,26,32,60,30,67,41,180,154,170,60,12,95,2,143,5,20,98,75,28,
109,1,64,103,121,79,22,137,14,107,20,35,31,167,13,46,31,2,16,16,65,243,42,31,9,5,51,42,1,37,199,45,72,81,20,19,49,14,51,119,7,41,113,19,50,6,60,5,29,9,46,26,57,1,149,61,72,54,32,4,
55,112,36,44,191,30,22,12,2,63,64,19,273,44,5,186,25,26,62,18,1,102,22,8,55,18,94,49,65,20,142,8,64,56,30,41,61,22,23,62,36,71,1,9,20,26,72,33,45,112,4,10,15,8,73,41,115,251,82,31,
61,43,248,15,199,176,157,3,17,1,23,118,14,13,13,5,14,63,38,106,30,23,6,210,11,3,29,7,34,37,32,73,47,35,15,219,5,29,18,10,82,10,91,236,52,38,110,9,34,223,6,29,128,37,191,64,12,68,1,47,
22,17,12,14,64,31,12,1,46,3,11,21,34,13,3,92,119,16,9,28,1,162,103,54,35,208,84,81,73,54,61,88,5,181,55,16,331,11,121,153,6,13,28,33,47,60,63,4,28,110,73,34,10,40,15,26,148,9,84,3,
313,1,239,13,84,24,54,33,204,28,2,97,8,35,66,95,54,134,6,5,224,14,12,195,43,32,35,15,28,21,43,95,37,33,65,74,12,1,23,35,69,22,72,44,46,20,11,2,16,186,53,17,46,5,72,4,115,41,128]
private def b11_s : List (ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(2481740,819,42752,85848,2,[(2,8),(167,1)]),
(2785343,800,253692,688800,2,[(2,2),(3,7),(29,1)]),
(3210121,924,51884,110880,2,[(2,2),(7,1),(17,1),(109,1)]),
(2545095,838,13936,29512,2,[(2,4),(13,1),(67,1)]),
(3154956,891,141120,564642,2,[(2,6),(3,2),(5,1),(7,2)]),
(2308643,782,69948,185640,2,[(2,2),(3,2),(29,1),(67,1)]),
(3518383,960,72488,158760,2,[(2,3),(13,1),(17,1),(41,1)]),
(3700728,1001,4944,12896,2,[(2,4),(3,1),(103,1)]),
(2915640,893,14508,40768,2,[(2,2),(3,2),(13,1),(31,1)]),
(3339743,912,159796,344960,2,[(2,2),(7,1),(13,1),(439,1)]),
(2977115,898,27816,74400,2,[(2,3),(3,1),(19,1),(61,1)]),
(2917098,853,150900,437472,2,[(2,2),(3,1),(5,2),(503,1)]),
(3219498,935,16492,35840,2,[(2,2),(7,1),(19,1),(31,1)]),
(2554343,838,18560,45900,2,[(2,7),(5,1),(29,1)]),
(3219623,938,5520,17856,2,[(2,4),(3,1),(5,1),(23,1)]),
(2797383,876,13872,38068,2,[(2,4),(3,1),(17,2)]),
(2435002,817,25676,52668,2,[(2,2),(7,2),(131,1)]),
(3100860,891,114072,335160,2,[(2,3),(3,1),(7,2),(97,1)]),
(3343965,942,52864,122400,2,[(2,7),(7,1),(59,1)]),
(3465271,956,61040,163680,2,[(2,4),(5,1),(7,1),(109,1)]),
(3224843,898,151680,489600,2,[(2,7),(3,1),(5,1),(79,1)]),
(3648443,994,6448,13888,2,[(2,4),(13,1),(31,1)]),
(2623245,846,26980,60480,2,[(2,2),(5,1),(19,1),(71,1)]),
(3470860,961,44940,145152,2,[(2,2),(3,1),(5,1),(7,1),(107,1)]),
(2685060,793,224940,661248,2,[(2,2),(3,1),(5,1),(23,1),(163,1)]),
(2866662,879,38272,85680,2,[(2,7),(13,1),(23,1)]),
(3291986,935,52736,106392,2,[(2,9),(103,1)]),
(3775847,996,62272,142240,2,[(2,6),(7,1),(139,1)]),
(2627046,853,5874,12960,2,[(2,1),(3,1),(11,1),(89,1)]),
(2508545,818,59304,169920,2,[(2,3),(3,1),(7,1),(353,1)]),
(3053303,912,16576,38608,2,[(2,6),(7,1),(37,1)]),
(3537143,956,96976,223200,2,[(2,4),(11,1),(19,1),(29,1)]),
(3839543,1014,22360,55440,2,[(2,3),(5,1),(13,1),(43,1)]),
(3115643,908,61952,136059,2,[(2,9),(11,2)]),
(3297420,945,18408,50400,2,[(2,3),(3,1),(13,1),(59,1)]),
(2874515,866,86268,250880,2,[(2,2),(3,1),(7,1),(13,1),(79,1)]),
(3298951,912,139400,351540,2,[(2,3),(5,2),(17,1),(41,1)]),
(3661831,996,5264,11904,2,[(2,4),(7,1),(47,1)]),
(3481143,968,23496,64800,2,[(2,3),(3,1),(11,1),(89,1)]),
(2877375,886,19620,60060,2,[(2,2),(3,2),(5,1),(109,1)]),
(2576700,835,39402,93600,2,[(2,1),(3,2),(11,1),(199,1)]),
(2578231,838,30504,80640,2,[(2,3),(3,1),(31,1),(41,1)]),
(2941609,894,24012,65520,2,[(2,2),(3,2),(23,1),(29,1)]),
(3849020,1015,23058,59520,2,[(2,1),(3,3),(7,1),(61,1)]),
(3005703,874,124830,346320,2,[(2,1),(3,2),(5,1),(19,1),(73,1)]),
(2402178,813,21804,53760,2,[(2,2),(3,1),(23,1),(79,1)]),
(3612618,983,31536,91760,2,[(2,4),(3,3),(73,1)]),
(3189546,933,8848,19840,2,[(2,4),(7,1),(79,1)]),
(3673420,953,176418,436107,2,[(2,1),(3,6),(11,2)]),
(2585856,821,88504,191520,2,[(2,3),(13,1),(23,1),(37,1)]),
(3131046,917,37576,89280,2,[(2,3),(7,1),(11,1),(61,1)]),
(2467351,800,94696,216000,2,[(2,3),(7,1),(19,1),(89,1)]),
(2467494,817,41922,96876,2,[(2,1),(3,2),(17,1),(137,1)]),
(3376695,958,9204,23520,2,[(2,2),(3,1),(13,1),(59,1)]),
(2954071,900,9300,27776,2,[(2,2),(3,1),(5,2),(31,1)]),
(3562020,981,13984,30240,2,[(2,5),(19,1),(23,1)]),
(2716303,860,27248,57288,2,[(2,4),(13,1),(131,1)]),
(3080075,898,79296,243840,2,[(2,6),(3,1),(7,1),(59,1)]),
(2898743,868,91656,265200,2,[(2,3),(3,2),(19,1),(67,1)]),
(3142462,877,183000,580320,2,[(2,3),(3,1),(5,3),(61,1)]),
(2357452,789,73272,190080,2,[(2,3),(3,1),(43,1),(71,1)]),
(2842183,872,49856,106680,2,[(2,6),(19,1),(41,1)])]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem band11_ok (m n : ℕ) (hm_lo : 800 ≤ m) (hm_lt : m < 1024)
    (hn_lo : 2277959 ≤ n) (hn_hi : n < 3875933) (hna : n < a (m + 1)) :
    ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ n - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b :=
  band_sound 60480 50400 55440 65520 800 2277959 3875933 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    b11_g1 b11_g2 b11_g3 b11_g4 b11_u1 b11_s
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    m n hm_lo hm_lt hn_lo hn_hi hna

end Bands

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem main : OMA.R_oeis_a007504_R1_H3_R1.H1 := by
  intro m r hm hm_lt hr hn _
  have hna : a m + r < a (m + 1) := by rw [sum_succ]; omega
  have hm76 : 76 ≤ m := by
    by_contra hlt
    have hle : m + 1 ≤ 76 := by omega
    have ha76 : a 76 = 13101 := by rw [← aTree_get 76 (by omega)]; decide
    have := sum_mono.monotone hle
    omega
  have hcov : ∃ k b t : ℕ, 1 ≤ k ∧ k < m ∧ a m + r - a k = b * t ∧ G b ∧ 2 ≤ t ∧ t ≤ 1 + σ b := by
    by_cases h0 : m < 85
    · exact band0_ok m (a m + r) (by omega) hm_lt (by omega) (by have h_a : a 85 = 16840 := (by rw [← aTree_get 85 (by omega)]; decide); have h_m := sum_mono.monotone (show m + 1 ≤ 85 by omega); omega) hna
    by_cases h1 : m < 100
    · exact band1_ok m (a m + r) (by omega) hm_lt (by have h_a : a 85 = 16840 := (by rw [← aTree_get 85 (by omega)]; decide); have h_m := sum_mono.monotone (show 85 ≤ m by omega); omega) (by have h_a : a 100 = 24133 := (by rw [← aTree_get 100 (by omega)]; decide); have h_m := sum_mono.monotone (show m + 1 ≤ 100 by omega); omega) hna
    by_cases h2 : m < 128
    · exact band2_ok m (a m + r) (by omega) hm_lt (by have h_a : a 100 = 24133 := (by rw [← aTree_get 100 (by omega)]; decide); have h_m := sum_mono.monotone (show 100 ≤ m by omega); omega) (by have h_a : a 128 = 41741 := (by rw [← aTree_get 128 (by omega)]; decide); have h_m := sum_mono.monotone (show m + 1 ≤ 128 by omega); omega) hna
    by_cases h3 : m < 160
    · exact band3_ok m (a m + r) (by omega) hm_lt (by have h_a : a 128 = 41741 := (by rw [← aTree_get 128 (by omega)]; decide); have h_m := sum_mono.monotone (show 128 ≤ m by omega); omega) (by have h_a : a 160 = 68341 := (by rw [← aTree_get 160 (by omega)]; decide); have h_m := sum_mono.monotone (show m + 1 ≤ 160 by omega); omega) hna
    by_cases h4 : m < 200
    · exact band4_ok m (a m + r) (by omega) hm_lt (by have h_a : a 160 = 68341 := (by rw [← aTree_get 160 (by omega)]; decide); have h_m := sum_mono.monotone (show 160 ≤ m by omega); omega) (by have h_a : a 200 = 111587 := (by rw [← aTree_get 200 (by omega)]; decide); have h_m := sum_mono.monotone (show m + 1 ≤ 200 by omega); omega) hna
    by_cases h5 : m < 256
    · exact band5_ok m (a m + r) (by omega) hm_lt (by have h_a : a 200 = 111587 := (by rw [← aTree_get 200 (by omega)]; decide); have h_m := sum_mono.monotone (show 200 ≤ m by omega); omega) (by have h_a : a 256 = 191755 := (by rw [← aTree_get 256 (by omega)]; decide); have h_m := sum_mono.monotone (show m + 1 ≤ 256 by omega); omega) hna
    by_cases h6 : m < 320
    · exact band6_ok m (a m + r) (by omega) hm_lt (by have h_a : a 256 = 191755 := (by rw [← aTree_get 256 (by omega)]; decide); have h_m := sum_mono.monotone (show 256 ≤ m by omega); omega) (by have h_a : a 320 = 312153 := (by rw [← aTree_get 320 (by omega)]; decide); have h_m := sum_mono.monotone (show m + 1 ≤ 320 by omega); omega) hna
    by_cases h7 : m < 400
    · exact band7_ok m (a m + r) (by omega) hm_lt (by have h_a : a 320 = 312153 := (by rw [← aTree_get 320 (by omega)]; decide); have h_m := sum_mono.monotone (show 320 ≤ m by omega); omega) (by have h_a : a 400 = 507825 := (by rw [← aTree_get 400 (by omega)]; decide); have h_m := sum_mono.monotone (show m + 1 ≤ 400 by omega); omega) hna
    by_cases h8 : m < 512
    · exact band8_ok m (a m + r) (by omega) hm_lt (by have h_a : a 400 = 507825 := (by rw [← aTree_get 400 (by omega)]; decide); have h_m := sum_mono.monotone (show 400 ≤ m by omega); omega) (by have h_a : a 512 = 868151 := (by rw [← aTree_get 512 (by omega)]; decide); have h_m := sum_mono.monotone (show m + 1 ≤ 512 by omega); omega) hna
    by_cases h9 : m < 640
    · exact band9_ok m (a m + r) (by omega) hm_lt (by have h_a : a 512 = 868151 := (by rw [← aTree_get 512 (by omega)]; decide); have h_m := sum_mono.monotone (show 512 ≤ m by omega); omega) (by have h_a : a 640 = 1406395 := (by rw [← aTree_get 640 (by omega)]; decide); have h_m := sum_mono.monotone (show m + 1 ≤ 640 by omega); omega) hna
    by_cases h10 : m < 800
    · exact band10_ok m (a m + r) (by omega) hm_lt (by have h_a : a 640 = 1406395 := (by rw [← aTree_get 640 (by omega)]; decide); have h_m := sum_mono.monotone (show 640 ≤ m by omega); omega) (by have h_a : a 800 = 2277959 := (by rw [← aTree_get 800 (by omega)]; decide); have h_m := sum_mono.monotone (show m + 1 ≤ 800 by omega); omega) hna
    exact band11_ok m (a m + r) (by omega) hm_lt (by have h_a : a 800 = 2277959 := (by rw [← aTree_get 800 (by omega)]; decide); have h_m := sum_mono.monotone (show 800 ≤ m by omega); omega) (by have h_a : a 1024 = 3875933 := (by rw [sum_succ 1023, ← aTree_get 1023 (by omega), nth_prime_eq 1023 (by omega)]; decide); have h_m := sum_mono.monotone (show m + 1 ≤ 1024 by omega); omega) hna
  obtain ⟨k, b, t, hk1, hk2, heq, hGb, ht1, ht2⟩ := hcov
  exact ⟨k, ⟨hk1, hk2⟩, b, t, heq, hGb, ht1, ht2⟩

end OMA.R_oeis_a007504_R1_H3_R1.H1Cert

theorem OMA.solution : OMA.R_oeis_a007504_R1_H3_R1.H1 :=
  OMA.R_oeis_a007504_R1_H3_R1.H1Cert.main
