import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1
import Mathlib

/-!
# Erdős 200 via lower deviations of a polynomial prime sieve

For a length k and a fixed power C, count primes in [k,k^C) hitting
one of the terms with index 1 through k-1. The benchmark μ is the sum
of (k-1)/p over the sieve range. The actual center excludes primes
dividing b, which costs at most Kk by a product estimate. We ask for a high moment estimate over
the two parameters in an exponential box, with no prescribed exceptional
set. Only deficits enter this moment.

A lower bound on reciprocal mass in [x,x²) amplifies to arbitrarily
large μ/k by adjoining disjoint blocks. This absorbs both exponential
side lengths when passing from the moment to a pointwise lower bound
of μ/4. Iterated Bertrand ensures that the entire polynomial sieve lies
below the square root of every positive-index term, even for b = 1.

The starting form of the progression is from @Alewawa's parent reduction.
-/

open Finset

namespace OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R3

/-- A fixed positive amount of reciprocal mass on each squaring interval. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    c ≤ ∑ p ∈ (Ico x (x^2)).filter Nat.Prime, (1 : ℝ) / p

/-- A one-sided moment bound, with A independent of the fixed sieve power.
The threshold at which the estimate starts may depend on that power. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ A : ℝ, 0 < A ∧ ∀ C : ℕ, 2 ≤ C →
    ∃ M : ℕ, ∀ k : ℕ, M ≤ k →
      let P := primorial (k-1)
      let N := 2 ^ (K*k)
      let S := (Ico k (k^C)).filter Nat.Prime
      let μ := ((k : ℝ) - 1) * ∑ p ∈ S, (1 : ℝ) / p
      let center := fun b : ℕ =>
        ((k : ℝ) - 1) * ∑ p ∈ S.filter (fun p => ¬ p ∣ b), (1 : ℝ) / p
      let count := fun a b : ℕ =>
        (S.filter (fun p => ¬ p ∣ b ∧ ∃ i ∈ Ico 1 k, p ∣ a + i * (P*b))).card
      (∑ a ∈ (Ico k N).filter (fun a => Nat.Coprime a P), ∑ b ∈ Ico 1 N,
        ((max (center b - (count a b : ℝ)) 0)^2)^k) ≤
          (N : ℝ) * N * (A * k * μ)^k

lemma bertrand_product (r n : ℕ) (hn : 0 < n) : n^r ≤ primorial (2^r*n) := by
  induction r with
  | zero => simpa using (show 1 ≤ primorial n from primorial_pos n)
  | succ r ih =>
    let t := 2^r*n
    have ht : n ≤ t := Nat.le_mul_of_pos_left n (by positivity)
    obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul t (by omega)
    have co : p.Coprime (primorial t) := hp.coprime_iff_not_dvd.mpr (by
      rw [hp.dvd_primorial_iff]
      omega)
    have hd := co.mul_dvd_of_dvd_of_dvd (hp.dvd_primorial_iff.mpr hhi)
      (primorial_dvd_primorial (show t ≤ 2*t by omega))
    rw [pow_succ', pow_succ' 2, mul_assoc]
    exact (Nat.mul_le_mul (ht.trans hlo.le) ih).trans (Nat.le_of_dvd (primorial_pos _) hd)

lemma polynomial (s : ℕ) :
    ∃ L : ℕ, ∀ k : ℕ, L ≤ k → k^s ≤ primorial (k-1) := by
  let D := 2^(2*s)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨2*D*D+1, ?_⟩
  intro k hk
  let n := (k-1)/D
  have hn : 2*D ≤ n := (Nat.le_div_iff_mul_le hD).mpr (by omega)
  have hlow : D*n ≤ k-1 := Nat.mul_div_le _ _
  have hhigh : k-1 < (n+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  have hk' : k ≤ n^2 := by
    calc
      k ≤ (n+1)*D := by omega
      _ ≤ (2*n)*D := Nat.mul_le_mul_right D (by omega)
      _ = n*(2*D) := by ring
      _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_left n hn
  calc
    k^s ≤ (n^2)^s := Nat.pow_le_pow_left hk' s
    _ = n^(2*s) := (pow_mul _ _ _).symm
    _ ≤ primorial (D*n) := bertrand_product _ _ (by omega)
    _ ≤ primorial (k-1) := primorial_mono hlow

lemma amplify {c : ℝ} {N : ℕ}
    (h : ∀ x : ℕ, N ≤ x → c ≤ ∑ p ∈ (Ico x (x^2)).filter Nat.Prime, (1 : ℝ) / p)
    (k : ℕ) (hk : 2 ≤ k) (hn : N ≤ k) (j : ℕ) :
    (j : ℝ) * c ≤ ∑ p ∈ (Ico k (k^(2^j))).filter Nat.Prime, (1 : ℝ) / p := by
  induction j with
  | zero => simp
  | succ j ih =>
    let x := k^(2^j)
    have hx : k ≤ x := by
      simpa using Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ (2:ℕ)^j from Nat.one_le_pow _ _ (by decide))
    have hxx : x ≤ x^2 := by nlinarith
    have he : (Ico k (x^2)).filter Nat.Prime =
        (Ico k x).filter Nat.Prime ∪ (Ico x (x^2)).filter Nat.Prime := by
      ext p
      simp only [mem_filter, mem_Ico, mem_union]
      grind
    have dis : Disjoint ((Ico k x).filter Nat.Prime) ((Ico x (x^2)).filter Nat.Prime) := by
      rw [disjoint_left]
      intro p hp hq
      exact (not_lt_of_ge (mem_Ico.mp (mem_filter.mp hq).1).1)
        (mem_Ico.mp (mem_filter.mp hp).1).2
    rw [pow_succ 2 j, pow_mul, Nat.cast_succ, add_mul, one_mul, he, sum_union dis]
    exact add_le_add ih (h x (hn.trans hx))

lemma box_power (k K : ℕ) : (2 : ℝ) ^ (K*k) * 2 ^ (K*k) = (2 ^ (2*K) : ℝ)^k := by
  rw [← pow_add, ← pow_mul]
  congr 1
  ring

/-- Extract a pointwise estimate from the whole-box moment. -/
lemma many_hits {k K : ℕ} (hk : 2 ≤ k) {A μ : ℝ} (hA : 0 < A)
    (hμ : 4 * 2^(2*K) * A * k < μ)
    {U V : Finset ℕ} (ν : ℕ → ℝ) (f : ℕ → ℕ → ℕ)
    (h : (∑ x ∈ U, ∑ y ∈ V, ((max (ν y - (f x y : ℝ)) 0)^2)^k) ≤
      (2 : ℝ) ^ (K*k) * 2^(K*k) * (A * k * μ)^k)
    {a b : ℕ} (ha : a ∈ U) (hb : b ∈ V) : ν b - μ/2 < (f a b : ℝ) := by
  have hμ0 : 0 < μ := lt_trans (by positivity) hμ
  have hbnd : ((max (ν b - (f a b : ℝ)) 0)^2)^k ≤
      (2^(2*K) * (A * k * μ))^k := by
    rw [mul_pow, ← box_power]
    refine le_trans ?_ h
    apply le_trans _ (single_le_sum (f := fun x => ∑ y ∈ V,
      ((max (ν y - (f x y : ℝ)) 0)^2)^k) (fun _ _ => sum_nonneg (fun _ _ => by positivity)) ha)
    exact single_le_sum (f := fun y => ((max (ν y - (f a y : ℝ)) 0)^2)^k)
      (fun _ _ => by positivity) hb
  by_contra! hbad
  have hsmall : 2^(2*K) * (A * k * μ) < (μ/2)^2 := by
    nlinarith only [mul_lt_mul_of_pos_right hμ hμ0]
  have hlarge : μ/2 ≤ max (ν b - (f a b : ℝ)) 0 := le_max_of_le_left (by linarith)
  have hsq := pow_le_pow_left₀ (show (0:ℝ) ≤ μ/2 by positivity) hlarge 2
  exact (not_lt_of_ge hbnd) (pow_lt_pow_left₀ (hsmall.trans_le hsq) (by positivity) (by omega))

lemma center_loss {k K C b : ℕ} (hb : 0 < b) (hB : b < 2^(K*k)) :
    let S := (Ico k (k^C)).filter Nat.Prime
    ((k : ℝ) - 1) * (∑ p ∈ S, (1 : ℝ) / p) ≤
      (K : ℝ) * k + ((k : ℝ) - 1) * ∑ p ∈ S.filter (fun p => ¬ p ∣ b), (1 : ℝ) / p := by
  intro S
  let D := S.filter (fun p => p ∣ b)
  have sub : D ⊆ b.primeFactors := by
    intro p hp
    obtain ⟨hs,hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hs).2,hd,hb.ne'⟩
  have hc : D.card ≤ K*k := by
    have hprod : 2^D.card ≤ b := by
      calc
        2^D.card = ∏ _p ∈ D, (2:ℕ) := by simp
        _ ≤ ∏ p ∈ D, p := prod_le_prod' (fun p hp =>
          (Nat.prime_of_mem_primeFactors (sub hp)).two_le)
        _ ≤ b := Nat.le_of_dvd hb ((prod_dvd_prod_of_subset D b.primeFactors
          (fun p => p) sub).trans (Nat.prod_primeFactors_dvd b))
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hprod.trans_lt hB)).le
  rw [← sum_filter_add_sum_filter_not S (fun p => p ∣ b), mul_add]
  apply add_le_add_left
  rw [mul_sum]
  calc
    _ ≤ ∑ _p ∈ D, (1 : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hr,hprime⟩ := mem_filter.mp (mem_filter.mp hp).1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
      have hl : (k : ℝ) ≤ p := by exact_mod_cast (mem_Ico.mp hr).1
      rw [← mul_div_assoc, mul_one, div_le_iff₀ hp0, one_mul]
      linarith
    _ = (D.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hc

lemma benchmark {c B : ℝ} {N : ℕ} (hc : 0 < c) (hB : 0 < B)
    (h : ∀ x : ℕ, N ≤ x → c ≤ ∑ p ∈ (Ico x (x^2)).filter Nat.Prime, (1 : ℝ) / p) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, 2 ≤ k → N ≤ k →
      B * k < ((k : ℝ) - 1) * ∑ p ∈ (Ico k (k^C)).filter Nat.Prime, (1 : ℝ) / p := by
  obtain ⟨j,hj⟩ := exists_nat_gt (2*B/c)
  have hj0 : (0 : ℝ) < j := lt_trans (by positivity) hj
  have hj1 : 1 ≤ j := by exact_mod_cast hj0
  refine ⟨2^j, ?_, ?_⟩
  · simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj1
  intro k hk hn
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ht := (div_lt_iff₀ hc).mp hj
  have hs := amplify h k hk hn j
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hs (show 0 ≤ (k:ℝ)-1 by linarith))
  nlinarith only [mul_lt_mul_of_pos_left ht (show 0 < (k:ℝ)-1 by linarith),
    mul_le_mul_of_nonneg_left hk' hB.le]

theorem main : H1 → H2 → OMA.R_Erdos200_erdos_200_R1_H2_R1.H2 := by
  rintro ⟨c,hc,N,hrec⟩ moments K hK
  obtain ⟨A,hA,havg⟩ := moments K hK
  obtain ⟨C,hC,hμ⟩ := benchmark hc (show 0 < 4 * (2:ℝ)^(2*K) * A + 4 * K by positivity) hrec
  obtain ⟨M,hm⟩ := havg C hC
  obtain ⟨L,hl⟩ := polynomial (C*2)
  refine ⟨N+M+L+2, by omega, ?_⟩
  intro a b k hk ha hb hcop hlast
  have hk2 : 2 ≤ k := by omega
  let P := primorial (k-1)
  let B := 2^(K*k)
  let S := (Ico k (k^C)).filter Nat.Prime
  let μ := ((k : ℝ) - 1) * ∑ p ∈ S, (1 : ℝ) / p
  let center := fun y : ℕ =>
    ((k : ℝ) - 1) * ∑ p ∈ S.filter (fun p => ¬ p ∣ y), (1 : ℝ) / p
  let count := fun x y : ℕ =>
    (S.filter (fun p => ¬ p ∣ y ∧ ∃ i ∈ Ico 1 k, p ∣ x + i * (P*y))).card
  have ha' : a ∈ (Ico k B).filter (fun x => Nat.Coprime x P) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨ha, (Nat.le_add_right _ _).trans_lt hlast⟩,hcop⟩
  have hb' : b ∈ Ico 1 B := by
    have hbp : b ≤ P*b := Nat.le_mul_of_pos_left _ (primorial_pos _)
    have hbd : P*b ≤ (k-1)*(P*b) := Nat.le_mul_of_pos_left _ (by omega)
    exact mem_Ico.mpr ⟨hb, (hbp.trans (hbd.trans (Nat.le_add_left _ _))).trans_lt hlast⟩
  have hrate : (4 * (2:ℝ)^(2*K) * A + 4*K) * k < μ := hμ k hk2 (by omega)
  have height : 4 * (2:ℝ)^(2*K) * A * k < μ := by
    nlinarith only [hrate, show 0 ≤ (K : ℝ) * k by positivity]
  have cost : 4 * (K:ℝ) * k < μ := by
    nlinarith only [hrate, show 0 ≤ 4 * (2:ℝ)^(2*K) * A * k by positivity]
  have hav := hm k (by omega)
  dsimp only at hav
  push_cast at hav
  have hit := many_hits hk2 hA height center count hav ha' hb'
  have hpos : 0 < μ := lt_trans (by positivity) height
  have loss : μ ≤ (K:ℝ) * k + center b :=
    center_loss (C := C) hb (mem_Ico.mp hb').2
  have many : μ/4 < (count a b : ℝ) := by linarith only [loss, hit, cost]
  have hn : 0 < count a b := by
    exact_mod_cast (lt_trans (by positivity : (0:ℝ) < μ/4) many)
  obtain ⟨p,hp⟩ := card_pos.mp hn
  obtain ⟨hmem,_,i,hi,hdiv⟩ := mem_filter.mp hp
  obtain ⟨hr,hprime⟩ := mem_filter.mp hmem
  obtain ⟨hpk,hpC⟩ := mem_Ico.mp hr
  obtain ⟨hi1,hik⟩ := mem_Ico.mp hi
  refine ⟨i,hik,p,hprime,hpk,hdiv,?_⟩
  calc
    p*p ≤ (k^C)^2 := by rw [sq]; exact Nat.mul_le_mul hpC.le hpC.le
    _ = k^(C*2) := (pow_mul _ _ _).symm
    _ ≤ P := hl k (by omega)
    _ ≤ P*b := Nat.le_mul_of_pos_right _ hb
    _ ≤ i*(P*b) := Nat.le_mul_of_pos_left _ hi1
    _ ≤ a + i*(P*b) := Nat.le_add_left _ _

end OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R3
