import OMAReductions.R_oeis_a282175_R1
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.PrimeCounting

-- Reduction oeis-a282175.R1.H3.R1 of step oeis-a282175.R1.H3
-- Credit: @queelius

/-!
Reduction of `oeis-a282175.R1.H3` following Goldston, Graham, Panidapu, Pintz,
Schettler and Yildirim (arXiv:2003.03661, Theorem 2: adjoining primes) and
Goldston, Graham, Pintz and Yildirim (arXiv:math/0609615, Theorem 2: two E2
numbers in any admissible triple of linear forms).
-/

namespace OMA.R_oeis_a282175_R1_H3_R1

open Finset

private lemma nth_prime_ge_seven (j : ℕ) : 7 ≤ Nat.nth Nat.Prime (j + 3) := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have h2 : Nat.nth Nat.Prime 2 = 5 := by
    have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime 1 := hmono (by omega)
    have hlt2 : Nat.nth Nat.Prime 1 < Nat.nth Nat.Prime 2 := hmono (by omega)
    have hp0 : (Nat.nth Nat.Prime 0).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
    have hp1 : (Nat.nth Nat.Prime 1).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 1
    have hp2 : (Nat.nth Nat.Prime 2).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 2
    have h0ge : 2 ≤ Nat.nth Nat.Prime 0 := hp0.two_le
    have h1ge : 3 ≤ Nat.nth Nat.Prime 1 := by omega
    have h2ge : 5 ≤ Nat.nth Nat.Prime 2 := by
      by_contra hlt5
      have h4 : Nat.nth Nat.Prime 2 = 4 := by omega
      rw [h4] at hp2
      exact absurd hp2 (by decide)
    have h2le : Nat.nth Nat.Prime 2 ≤ 5 := by
      have hcnt : Nat.count Nat.Prime 6 = 3 := by decide
      have hlt6 := Nat.nth_lt_of_lt_count (p := Nat.Prime) (n := 6) (by rw [hcnt]; omega : 2 < Nat.count Nat.Prime 6)
      omega
    omega
  have hgt : 5 < Nat.nth Nat.Prime (j + 3) := h2 ▸ hmono (by omega)
  have hp : (Nat.nth Nat.Prime (j + 3)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  by_contra hlt7
  have h6 : Nat.nth Nat.Prime (j + 3) = 6 := by omega
  rw [h6] at hp
  exact absurd hp (by decide)

private lemma prime_coprime_30 {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) : p.Coprime 30 := by
  refine hp.coprime_iff_not_dvd.mpr ?_
  intro hd
  have hle := Nat.le_of_dvd (by decide : 0 < 30) hd
  interval_cases p <;> first | exact absurd hd (by decide) | exact absurd hp (by decide)

private lemma prod_primes_props (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S ∧ 0 < ∏ p ∈ S, p := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨hsf, hpf, hpos⟩ := ih hs
    rw [prod_insert hps]
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp := hs q hq
      exact (Nat.coprime_primes hp hqp).mpr (fun heq => hps (heq ▸ hq))
    refine ⟨(Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsf⟩, ?_, Nat.mul_pos hp.pos hpos⟩
    rw [Nat.primeFactors_mul hp.ne_zero hpos.ne', hp.primeFactors, hpf, insert_eq]

private lemma prod_primes_coprime_disjoint {S T : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hT : ∀ q ∈ T, q.Prime) (hdisj : Disjoint S T) :
    Nat.Coprime (∏ p ∈ S, p) (∏ q ∈ T, q) := by
  refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
  exact (Nat.coprime_primes (hS p hp) (hT q hq)).mpr (fun heq =>
    Finset.disjoint_left.mp hdisj hp (heq ▸ hq))

private lemma exists_crt_finset (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℕ) :
    ∃ B : ℕ, ∀ p ∈ S, B ≡ f p [MOD p] := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨B₀, hB₀⟩ := ih hs
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hs q hq)).mpr (fun heq => hps (heq ▸ hq))
    let c := Nat.chineseRemainder hcop (f p) B₀
    refine ⟨c.val, fun q hq => ?_⟩
    rcases mem_insert.mp hq with rfl | hqs
    · exact c.property.1
    · exact c.property.2.of_dvd (Finset.dvd_prod_of_mem _ hqs) |>.trans (hB₀ q hqs)

private lemma exists_affine_sol {a b c m : ℕ} (hm : 0 < m) (hcop : a.Coprime m) :
    ∃ x : ℕ, a * x + b ≡ c [MOD m] := by
  have : NeZero m := ⟨hm.ne'⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime a hcop
  let z : ZMod m := (u⁻¹ : (ZMod m)ˣ) * ((c : ZMod m) - (b : ZMod m))
  refine ⟨z.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [z]
  have hu : (a : ZMod m) = (u : ZMod m) := (ZMod.coe_unitOfCoprime a hcop).symm
  rw [← mul_assoc, hu, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel]

private lemma mul_e2_hit {r p₁ p₂ C cardR : ℕ}
    (hr_sf : Squarefree r) (hr_30 : r.Coprime 30) (hr_card : r.primeFactors.card = cardR)
    (hr_le : r ≤ C) (h30_le : 30 ≤ C)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hC : C < p₁) (h12 : p₁ < p₂) :
    Squarefree (r * (p₁ * p₂)) ∧ (r * (p₁ * p₂)).Coprime 30 ∧
      (r * (p₁ * p₂)).primeFactors.card = cardR + 2 := by
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_sf.ne_zero
  have hp₁_30 : p₁.Coprime 30 := prime_coprime_30 hp₁ (by omega)
  have hp₂_30 : p₂.Coprime 30 := prime_coprime_30 hp₂ (by omega)
  have hp₁_not_r : ¬ p₁ ∣ r := fun hd => absurd (Nat.le_of_dvd hr_pos hd) (by omega)
  have hp₂_not_r : ¬ p₂ ∣ r := fun hd => absurd (Nat.le_of_dvd hr_pos hd) (by omega)
  have hcop12 : p₁.Coprime p₂ := (Nat.coprime_primes hp₁ hp₂).mpr (by omega)
  have hcop_r1 : r.Coprime p₁ := (hp₁.coprime_iff_not_dvd.mpr hp₁_not_r).symm
  have hcop_r2 : r.Coprime p₂ := (hp₂.coprime_iff_not_dvd.mpr hp₂_not_r).symm
  have hcop_r12 : r.Coprime (p₁ * p₂) := hcop_r1.mul_right hcop_r2
  have hsf12 : Squarefree (p₁ * p₂) := (Nat.squarefree_mul hcop12).mpr ⟨hp₁.squarefree, hp₂.squarefree⟩
  have hsf : Squarefree (r * (p₁ * p₂)) := (Nat.squarefree_mul hcop_r12).mpr ⟨hr_sf, hsf12⟩
  have hcop30 : (r * (p₁ * p₂)).Coprime 30 := hr_30.mul_left (hp₁_30.mul_left hp₂_30)
  have hpf12 : (p₁ * p₂).primeFactors = {p₁, p₂} := by
    rw [Nat.primeFactors_mul hp₁.ne_zero hp₂.ne_zero, hp₁.primeFactors, hp₂.primeFactors]
    ext x; simp
  have hdisj : Disjoint r.primeFactors {p₁, p₂} := by
    rw [Finset.disjoint_right]
    intro q hq hqr
    have hq_dvd : q ∣ r := Nat.dvd_of_mem_primeFactors hqr
    rcases mem_insert.mp hq with rfl | hq2
    · exact hp₁_not_r hq_dvd
    · rw [mem_singleton.mp hq2] at hq_dvd; exact hp₂_not_r hq_dvd
  have hpf : (r * (p₁ * p₂)).primeFactors.card = cardR + 2 := by
    rw [Nat.primeFactors_mul hr_pos.ne' (Nat.mul_pos hp₁.pos hp₂.pos).ne', hpf12,
      Finset.card_union_of_disjoint hdisj, hr_card, Finset.card_pair (by omega : p₁ ≠ p₂)]
  exact ⟨hsf, hcop30, hpf⟩

private lemma primeFactors_mul_of_dvd {x A : ℕ} (hx : 0 < x) (hA : 0 < A) (hdvd : x ∣ A) :
    (x * A).primeFactors = A.primeFactors := by
  rw [Nat.primeFactors_mul hx.ne' hA.ne']
  exact Finset.union_eq_right.mpr (Nat.primeFactors_mono hdvd hA.ne')

/-- Common level-1/2 maximal Bombieri-Vinogradov theorem for primes and E2(Y, S) numbers. -/
def H1 : Prop :=
  (∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∀ X : ℕ, 16 ≤ X →
    let Q := ⌊(X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log X) ^ C⌋₊
    ∃ M : ℕ → ℝ,
      (∀ q ∈ Finset.Icc 1 Q, ∀ a : ℕ, a.Coprime q → ∀ t ≤ X,
        |(((Finset.Icc 1 t).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ)
          - (Nat.primeCounting t : ℝ) / (q.totient : ℝ)| ≤ M q) ∧
      ∑ q ∈ Finset.Icc 1 Q, M q ≤ K * (X : ℝ) / (Real.log X) ^ A) ∧
  (∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∃ K > (0 : ℝ), ∀ X Y S : ℕ, 16 ≤ X →
    (X : ℝ) ^ ((1 : ℝ) / 1000) ≤ (Y : ℝ) → Y ≤ S → S * S ≤ X →
    let e2 := fun n => ∃ p₁ ∈ Finset.Ioc Y S, p₁.Prime ∧ p₁ ∣ n ∧ (n / p₁).Prime ∧ S < n / p₁
    let Q := min S ⌊(X : ℝ) ^ ((1 : ℝ) / 2) / (Real.log X) ^ C⌋₊
    ∃ M : ℕ → ℝ,
      (∀ q ∈ Finset.Icc 1 Q, ∀ a : ℕ, a.Coprime q → ∀ t ≤ X,
        |(((Finset.Icc 1 t).filter (fun n => e2 n ∧ n % q = a % q)).card : ℝ)
          - (((Finset.Icc 1 t).filter (fun n => e2 n ∧ n.Coprime q)).card : ℝ) / (q.totient : ℝ)| ≤ M q) ∧
      ∑ q ∈ Finset.Icc 1 Q, M q ≤ K * (X : ℝ) / (Real.log X) ^ A)

open scoped Classical

/-- Prime Number Theorem, Mertens First Theorem, and Euler-product asymptotics for GGPY sieve weights. -/
def H2 : Prop :=
  let L := Real.log
  let φ := Nat.totient
  Filter.Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ) * L X / X) Filter.atTop (nhds 1) ∧
  (∃ C > (0 : ℝ), ∀ N ≥ 1, |∑ p ∈ (Icc 1 N).filter Nat.Prime, L p / p - L N| ≤ C) ∧
  ∀ A ≥ 1, 6 ∣ A →
    let c1 := (φ A : ℝ) / A
    let sf (n : ℕ) := Squarefree n ∧ n.Coprime A
    let g (k : ℝ) (n : ℕ) : ℝ := if sf n then ∏ p ∈ n.primeFactors, k / ((p : ℝ) - 3) else 0
    ∃ c2 c3 C : ℝ, 0 < C ∧ c3 = c1 * c2 ∧ c1 ^ 3 ≤ c3 ∧
    (∀ N ≥ 1, |∑ n ∈ Icc 1 N, g 2 n - c2 * (L N) ^ 2 / 2| ≤ C * (1 + L N)) ∧
    (∀ N ≥ 1, |∑ n ∈ Icc 1 N, g 3 n - c3 * (L N) ^ 3 / 6| ≤ C * (1 + L N) ^ 2) ∧
    (∀ q : ℕ, Squarefree q → q.Coprime A → ∀ N ≥ 1, let r := (q : ℝ) / φ q
      |r * (∑ m ∈ (Icc 1 N).filter (·.Coprime q), if sf m then (1 : ℝ) / φ m else 0) - c1 * L N| ≤
      r * (C + ∑ p ∈ q.primeFactors, L p / p))

/-- GGPY (2009) Theorem 2 for Hypothesis A triples, conditional on level-1/2 BV and PNT/Mertens/sieve asymptotics. -/
def H3 : Prop :=
  let L := Real.log; let φ := Nat.totient; let P := Nat.Prime; let Sq := Squarefree; let I := Icc 1
  let B (X : ℕ) (C : ℝ) := ⌊(X:ℝ)^((1:ℝ)/2)/(L X)^C⌋₊
  let F (t : ℕ) (p : ℕ → Prop) := (((I t).filter p).card : ℝ)
  ((∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ X : ℕ, 16 ≤ X → ∃ M : ℕ → ℝ,
   (∀ q ∈ I (B X C), ∀ a : ℕ, a.Coprime q → ∀ t ≤ X, |F t (fun p => P p ∧ p % q = a % q) - (Nat.primeCounting t : ℝ) / φ q| ≤ M q) ∧
   ∑ q ∈ I (B X C), M q ≤ K * X / (L X) ^ (200:ℝ)) ∧
  (∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ X Y S : ℕ, 16 ≤ X → (X:ℝ)^((1:ℝ)/1000) ≤ Y → Y ≤ S → S * S ≤ X →
   let e2 (n : ℕ) := ∃ p ∈ Ioc Y S, P p ∧ p ∣ n ∧ P (n / p) ∧ S < n / p
   let Q := min S (B X C)
   ∃ M : ℕ → ℝ, (∀ q ∈ I Q, ∀ a : ℕ, a.Coprime q → ∀ t ≤ X,
    |F t (fun n => e2 n ∧ n % q = a % q) - F t (fun n => e2 n ∧ n.Coprime q) / φ q| ≤ M q) ∧
   ∑ q ∈ I Q, M q ≤ K * X / (L X) ^ (200:ℝ))) →
  (Filter.Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ) * L X / X) Filter.atTop (nhds 1) ∧
  (∃ C > (0:ℝ), ∀ N ≥ 1, |∑ p ∈ (I N).filter P, L p / p - L N| ≤ C) ∧
  ∀ A ≥ 1, 6 ∣ A → let c1 := (φ A : ℝ) / A; let sf (n : ℕ) := Sq n ∧ n.Coprime A
   let g (k : ℝ) (n : ℕ) : ℝ := if sf n then ∏ p ∈ n.primeFactors, k / ((p:ℝ) - 3) else 0
   ∃ c2 c3 C : ℝ, 0 < C ∧ c3 = c1 * c2 ∧ c1 ^ 3 ≤ c3 ∧
   (∀ N ≥ 1, |∑ n ∈ I N, g 2 n - c2 * (L N) ^ 2 / 2| ≤ C * (1 + L N)) ∧
   (∀ N ≥ 1, |∑ n ∈ I N, g 3 n - c3 * (L N) ^ 3 / 6| ≤ C * (1 + L N) ^ 2) ∧
   (∀ q : ℕ, Sq q → q.Coprime A → ∀ N ≥ 1, let r := (q:ℝ) / φ q
    |r * (∑ m ∈ (I N).filter (·.Coprime q), if sf m then (1:ℝ) / φ m else 0) - c1 * L N| ≤ r * (C + ∑ p ∈ q.primeFactors, L p / p))) →
  ∀ a b : Fin 3 → ℕ, (∀ i, 0 < a i ∧ 0 < b i) → (∀ i j, (a i).primeFactors = (a j).primeFactors) →
  (∀ i, (a i).Coprime (b i)) → (∀ p, P p → p ≤ 3 → p ∣ a 0) →
  (∀ i j, i ≠ j → (a i : ℤ) * b j ≠ a j * b i ∧ ∀ p, P p → (p:ℤ) ∣ a i * b j - a j * b i → p ∣ a 0) →
  ∀ C, ∃ n, ∃ i j : Fin 3, i ≠ j ∧ let h (x : ℕ) := ∃ p q, P p ∧ P q ∧ C < p ∧ p < q ∧ x = p * q; h (a i * n + b i) ∧ h (a j * n + b j)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a282175_R1.H3 := by
  intro h1 h2 h3 k
  let d : ℕ := 2 ^ (k + 4)
  let a₀ : Fin 3 → ℕ := ![1, 3, 5]
  let b₀ : Fin 3 → ℕ := ![2 ^ (k + 3), d, 2 * d]
  let pth (m : ℕ) : ℕ := Nat.nth Nat.Prime (m + 3)
  have hpth_prime : ∀ m, (pth m).Prime := fun m =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (m + 3)
  have hpth_ge7 : ∀ m, 7 ≤ pth m := nth_prime_ge_seven
  have hpth_inj : Function.Injective pth := fun m₁ m₂ h => by
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    omega
  let S₀ : Finset ℕ := (Finset.range k).image pth
  let S₁ : Finset ℕ := (Finset.range (k + 1)).image (fun i => pth (k + i))
  let S₂ : Finset ℕ := (Finset.range (k + 1)).image (fun i => pth (2 * k + 1 + i))
  have hS₀_p : ∀ p ∈ S₀, p.Prime := fun p hp => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact hpth_prime i
  have hS₁_p : ∀ p ∈ S₁, p.Prime := fun p hp => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact hpth_prime _
  have hS₂_p : ∀ p ∈ S₂, p.Prime := fun p hp => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact hpth_prime _
  have hS₀_card : S₀.card = k := by
    rw [Finset.card_image_of_injective _ hpth_inj, Finset.card_range]
  have hS₁_card : S₁.card = k + 1 := by
    rw [Finset.card_image_of_injective _ (fun i j h => by have := hpth_inj h; omega), Finset.card_range]
  have hS₂_card : S₂.card = k + 1 := by
    rw [Finset.card_image_of_injective _ (fun i j h => by have := hpth_inj h; omega), Finset.card_range]
  have hdisj01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp0
    obtain ⟨j, hj, hij⟩ := mem_image.mp hp1
    have := hpth_inj hij
    have := mem_range.mp hi; omega
  have hdisj02 : Disjoint S₀ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp0 hp2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp0
    obtain ⟨j, hj, hij⟩ := mem_image.mp hp2
    have := hpth_inj hij
    have := mem_range.mp hi; omega
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp1
    obtain ⟨j, hj, hij⟩ := mem_image.mp hp2
    have := hpth_inj hij
    have := mem_range.mp hi; omega
  let r₀ : ℕ := ∏ p ∈ S₀, p
  let r₁ : ℕ := ∏ p ∈ S₁, p
  let r₂ : ℕ := ∏ p ∈ S₂, p
  let r : Fin 3 → ℕ := ![r₀, r₁, r₂]
  obtain ⟨hr₀_sf, hr₀_pf, hr₀_pos⟩ := prod_primes_props S₀ hS₀_p
  obtain ⟨hr₁_sf, hr₁_pf, hr₁_pos⟩ := prod_primes_props S₁ hS₁_p
  obtain ⟨hr₂_sf, hr₂_pf, hr₂_pos⟩ := prod_primes_props S₂ hS₂_p
  have hr₀_30 : r₀.Coprime 30 := Nat.Coprime.prod_left fun p hp => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact prime_coprime_30 (hpth_prime i) (hpth_ge7 i)
  have hr₁_30 : r₁.Coprime 30 := Nat.Coprime.prod_left fun p hp => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact prime_coprime_30 (hpth_prime _) (hpth_ge7 _)
  have hr₂_30 : r₂.Coprime 30 := Nat.Coprime.prod_left fun p hp => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact prime_coprime_30 (hpth_prime _) (hpth_ge7 _)
  have hcop01 : r₀.Coprime r₁ := prod_primes_coprime_disjoint hS₀_p hS₁_p hdisj01
  have hcop02 : r₀.Coprime r₂ := prod_primes_coprime_disjoint hS₀_p hS₂_p hdisj02
  have hcop12 : r₁.Coprime r₂ := prod_primes_coprime_disjoint hS₁_p hS₂_p hdisj12
  have hcop_a0 : ∀ i : Fin 3, (a₀ i).Coprime (r i ^ 2) := by
    intro i; fin_cases i
    · simp [a₀]
    · exact (hr₁_30.symm.coprime_dvd_left (by decide : 3 ∣ 30)).pow_right 2
    · exact (hr₂_30.symm.coprime_dvd_left (by decide : 5 ∣ 30)).pow_right 2
  have hr_pos : ∀ i : Fin 3, 0 < r i := fun i => by fin_cases i <;> assumption
  obtain ⟨x₀₀, hx₀₀⟩ := exists_affine_sol (a := a₀ 0) (b := b₀ 0) (c := r 0) (m := r 0 ^ 2)
    (pow_pos (hr_pos 0) 2) (hcop_a0 0)
  obtain ⟨x₀₁, hx₀₁⟩ := exists_affine_sol (a := a₀ 1) (b := b₀ 1) (c := r 1) (m := r 1 ^ 2)
    (pow_pos (hr_pos 1) 2) (hcop_a0 1)
  obtain ⟨x₀₂, hx₀₂⟩ := exists_affine_sol (a := a₀ 2) (b := b₀ 2) (c := r 2) (m := r 2 ^ 2)
    (pow_pos (hr_pos 2) 2) (hcop_a0 2)
  have hcop01_sq : (r₀ ^ 2).Coprime (r₁ ^ 2) := (hcop01.pow_left 2).pow_right 2
  let c01 := Nat.chineseRemainder hcop01_sq x₀₀ x₀₁
  have hcop012_sq : (r₀ ^ 2 * r₁ ^ 2).Coprime (r₂ ^ 2) :=
    ((hcop02.pow_left 2).pow_right 2).mul_left ((hcop12.pow_left 2).pow_right 2)
  let c012 := Nat.chineseRemainder hcop012_sq c01.val x₀₂
  let x₀ : ℕ := c012.val
  have hx₀_mod : ∀ i : Fin 3, a₀ i * x₀ + b₀ i ≡ r i [MOD r i ^ 2] := by
    intro i; fin_cases i
    · have h1 : x₀ ≡ x₀₀ [MOD r₀ ^ 2] :=
        (c012.property.1.of_dvd (dvd_mul_right _ _)).trans c01.property.1
      exact ((h1.mul_left (a₀ 0)).add_right (b₀ 0)).trans hx₀₀
    · have h1 : x₀ ≡ x₀₁ [MOD r₁ ^ 2] :=
        (c012.property.1.of_dvd (dvd_mul_left _ _)).trans c01.property.2
      exact ((h1.mul_left (a₀ 1)).add_right (b₀ 1)).trans hx₀₁
    · have h1 : x₀ ≡ x₀₂ [MOD r₂ ^ 2] := c012.property.2
      exact ((h1.mul_left (a₀ 2)).add_right (b₀ 2)).trans hx₀₂
  let R : ℕ := (r₀ * r₁ * r₂) ^ 2
  have hR_pos : 0 < R := pow_pos (Nat.mul_pos (Nat.mul_pos hr₀_pos hr₁_pos) hr₂_pos) 2
  have hr_dvd_R : ∀ i : Fin 3, r i ^ 2 ∣ R := by
    intro i; fin_cases i
    · dsimp [r, R]; exact pow_dvd_pow_of_dvd (dvd_trans (dvd_mul_right r₀ r₁) (dvd_mul_right _ r₂)) 2
    · dsimp [r, R]; exact pow_dvd_pow_of_dvd (dvd_trans (dvd_mul_left r₁ r₀) (dvd_mul_right _ r₂)) 2
    · dsimp [r, R]; exact pow_dvd_pow_of_dvd (dvd_mul_left r₂ (r₀ * r₁)) 2
  have hr_dvd_aR : ∀ i : Fin 3, r i ∣ a₀ i * R := fun i =>
    dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self (r i) (by decide : 2 ≠ 0)) (hr_dvd_R i)) (a₀ i)
  have hr_dvd_Lx0 : ∀ i : Fin 3, r i ∣ a₀ i * x₀ + b₀ i := fun i => by
    have hmod := (hx₀_mod i).of_dvd (dvd_pow_self (r i) (by decide : 2 ≠ 0))
    exact (Nat.ModEq.dvd_iff hmod (dvd_refl (r i))).mpr (dvd_refl (r i))
  let a₁ : Fin 3 → ℕ := fun i => a₀ i * R / r i
  let b₁ : Fin 3 → ℕ := fun i => (a₀ i * x₀ + b₀ i) / r i
  have hK_eq : ∀ (i : Fin 3) (m : ℕ), r i * (a₁ i * m + b₁ i) = a₀ i * (R * m + x₀) + b₀ i := by
    intro i m
    have h1 : r i * a₁ i = a₀ i * R := Nat.mul_div_cancel' (hr_dvd_aR i)
    have h2 : r i * b₁ i = a₀ i * x₀ + b₀ i := Nat.mul_div_cancel' (hr_dvd_Lx0 i)
    calc r i * (a₁ i * m + b₁ i)
        = (r i * a₁ i) * m + r i * b₁ i := by ring
      _ = (a₀ i * R) * m + (a₀ i * x₀ + b₀ i) := by rw [h1, h2]
      _ = a₀ i * (R * m + x₀) + b₀ i := by ring
  have ha₀_pos : ∀ i : Fin 3, 0 < a₀ i := fun i => by fin_cases i <;> decide
  have hb₀_pos : ∀ i : Fin 3, 0 < b₀ i := fun i => by
    fin_cases i <;> dsimp [b₀, d] <;> positivity
  have ha₁_pos : ∀ i : Fin 3, 0 < a₁ i := fun i => by
    have h1 : r i * a₁ i = a₀ i * R := Nat.mul_div_cancel' (hr_dvd_aR i)
    have hpos : 0 < r i * a₁ i := h1 ▸ Nat.mul_pos (ha₀_pos i) hR_pos
    exact Nat.pos_of_mul_pos_left hpos
  have hb₁_pos : ∀ i : Fin 3, 0 < b₁ i := fun i => by
    have h2 : r i * b₁ i = a₀ i * x₀ + b₀ i := Nat.mul_div_cancel' (hr_dvd_Lx0 i)
    have hpos : 0 < r i * b₁ i := h2 ▸ Nat.add_pos_right _ (hb₀_pos i)
    exact Nat.pos_of_mul_pos_left hpos
  have hK_adm : ∀ p : ℕ, p.Prime → ∃ m : ℕ, ∀ i : Fin 3, ¬ p ∣ (a₁ i * m + b₁ i) := by
    intro p hp
    by_cases hpR : p ∣ r₀ * r₁ * r₂
    · refine ⟨0, fun i hd => ?_⟩
      simp only [mul_zero, zero_add] at hd
      have hex_l : ∃ l : Fin 3, p ∣ r l := by
        rcases hp.dvd_mul.mp hpR with h01 | h2
        · rcases hp.dvd_mul.mp h01 with h0 | h1
          · exact ⟨0, h0⟩
          · exact ⟨1, h1⟩
        · exact ⟨2, h2⟩
      obtain ⟨l, hpl⟩ := hex_l
      by_cases hil : i = l
      · subst hil
        have hmod := hx₀_mod i
        have h2 : r i * b₁ i = a₀ i * x₀ + b₀ i := Nat.mul_div_cancel' (hr_dvd_Lx0 i)
        rw [← h2] at hmod
        have hdiv : r i ^ 2 ∣ r i * b₁ i - r i := by
          have hge : r i ≤ r i * b₁ i := Nat.le_mul_of_pos_right (r i) (hb₁_pos i)
          exact (Nat.modEq_iff_dvd' hge).mp hmod.symm
        have hdiv' : r i ∣ b₁ i - 1 := by
          have hfac : r i * b₁ i - r i = r i * (b₁ i - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one]
          rw [hfac, sq] at hdiv
          exact (Nat.mul_dvd_mul_iff_left (hr_pos i)).mp hdiv
        have hp_sub : p ∣ b₁ i - 1 := dvd_trans hpl hdiv'
        have hp_one : p ∣ 1 := by
          have h1 : b₁ i - 1 + 1 = b₁ i := Nat.sub_add_cancel (hb₁_pos i)
          exact (Nat.dvd_add_right hp_sub).mp (h1.symm ▸ hd)
        exact hp.not_dvd_one hp_one
      · have hp_Li : p ∣ a₀ i * x₀ + b₀ i := by
          have h2 : r i * b₁ i = a₀ i * x₀ + b₀ i := Nat.mul_div_cancel' (hr_dvd_Lx0 i)
          exact h2 ▸ dvd_mul_of_dvd_right hd (r i)
        have hp_Ll : p ∣ a₀ l * x₀ + b₀ l := dvd_trans hpl (hr_dvd_Lx0 l)
        have hp_det : (p : ℤ) ∣ (a₀ i : ℤ) * (b₀ l : ℤ) - (a₀ l : ℤ) * (b₀ i : ℤ) := by
          have h1 : (p : ℤ) ∣ (a₀ i : ℤ) * (x₀ : ℤ) + (b₀ i : ℤ) := by exact_mod_cast hp_Li
          have h2 : (p : ℤ) ∣ (a₀ l : ℤ) * (x₀ : ℤ) + (b₀ l : ℤ) := by exact_mod_cast hp_Ll
          have hcomb : (a₀ i : ℤ) * ((a₀ l : ℤ) * (x₀ : ℤ) + (b₀ l : ℤ))
              - (a₀ l : ℤ) * ((a₀ i : ℤ) * (x₀ : ℤ) + (b₀ i : ℤ))
              = (a₀ i : ℤ) * (b₀ l : ℤ) - (a₀ l : ℤ) * (b₀ i : ℤ) := by ring
          rw [← hcomb]
          exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
        have hp_not2 : p ≠ 2 := by
          intro h2; subst h2
          have hcop2 : (r l).Coprime 2 := by
            fin_cases l
            · exact hr₀_30.coprime_dvd_right (by decide : 2 ∣ 30)
            · exact hr₁_30.coprime_dvd_right (by decide : 2 ∣ 30)
            · exact hr₂_30.coprime_dvd_right (by decide : 2 ∣ 30)
          exact Nat.Prime.not_dvd_one hp (hcop2 ▸ Nat.dvd_gcd hpl (dvd_refl 2))
        have hpow : d = 2 * 2 ^ (k + 3) := by dsimp [d]; rw [pow_succ']
        have hp_dvd_pow : p ∣ 2 ^ (k + 4) := by
          fin_cases i <;> fin_cases l
          · exact absurd rfl hil
          · change (p : ℤ) ∣ ((1 : ℕ) : ℤ) * (d : ℤ) - ((3 : ℕ) : ℤ) * ((2 ^ (k + 3) : ℕ) : ℤ) at hp_det
            have heq : ((1 : ℕ) : ℤ) * (d : ℤ) - ((3 : ℕ) : ℤ) * ((2 ^ (k + 3) : ℕ) : ℤ) = -((2 ^ (k + 3) : ℕ) : ℤ) := by
              rw [hpow]; push_cast; ring
            rw [heq, dvd_neg] at hp_det
            exact dvd_trans (Int.ofNat_dvd.mp hp_det) (pow_dvd_pow 2 (by omega))
          · change (p : ℤ) ∣ ((1 : ℕ) : ℤ) * ((2 * d : ℕ) : ℤ) - ((5 : ℕ) : ℤ) * ((2 ^ (k + 3) : ℕ) : ℤ) at hp_det
            have heq : ((1 : ℕ) : ℤ) * ((2 * d : ℕ) : ℤ) - ((5 : ℕ) : ℤ) * ((2 ^ (k + 3) : ℕ) : ℤ) = -((2 ^ (k + 3) : ℕ) : ℤ) := by
              rw [hpow]; push_cast; ring
            rw [heq, dvd_neg] at hp_det
            exact dvd_trans (Int.ofNat_dvd.mp hp_det) (pow_dvd_pow 2 (by omega))
          · change (p : ℤ) ∣ ((3 : ℕ) : ℤ) * ((2 ^ (k + 3) : ℕ) : ℤ) - ((1 : ℕ) : ℤ) * (d : ℤ) at hp_det
            have heq : ((3 : ℕ) : ℤ) * ((2 ^ (k + 3) : ℕ) : ℤ) - ((1 : ℕ) : ℤ) * (d : ℤ) = ((2 ^ (k + 3) : ℕ) : ℤ) := by
              rw [hpow]; push_cast; ring
            rw [heq] at hp_det
            exact dvd_trans (Int.ofNat_dvd.mp hp_det) (pow_dvd_pow 2 (by omega))
          · exact absurd rfl hil
          · change (p : ℤ) ∣ ((3 : ℕ) : ℤ) * ((2 * d : ℕ) : ℤ) - ((5 : ℕ) : ℤ) * (d : ℤ) at hp_det
            have heq : ((3 : ℕ) : ℤ) * ((2 * d : ℕ) : ℤ) - ((5 : ℕ) : ℤ) * (d : ℤ) = ((2 ^ (k + 4) : ℕ) : ℤ) := by
              dsimp [d]; push_cast; ring
            rw [heq] at hp_det
            exact Int.ofNat_dvd.mp hp_det
          · change (p : ℤ) ∣ ((5 : ℕ) : ℤ) * ((2 ^ (k + 3) : ℕ) : ℤ) - ((1 : ℕ) : ℤ) * ((2 * d : ℕ) : ℤ) at hp_det
            have heq : ((5 : ℕ) : ℤ) * ((2 ^ (k + 3) : ℕ) : ℤ) - ((1 : ℕ) : ℤ) * ((2 * d : ℕ) : ℤ) = ((2 ^ (k + 3) : ℕ) : ℤ) := by
              rw [hpow]; push_cast; ring
            rw [heq] at hp_det
            exact dvd_trans (Int.ofNat_dvd.mp hp_det) (pow_dvd_pow 2 (by omega))
          · change (p : ℤ) ∣ ((5 : ℕ) : ℤ) * (d : ℤ) - ((3 : ℕ) : ℤ) * ((2 * d : ℕ) : ℤ) at hp_det
            have heq : ((5 : ℕ) : ℤ) * (d : ℤ) - ((3 : ℕ) : ℤ) * ((2 * d : ℕ) : ℤ) = -((2 ^ (k + 4) : ℕ) : ℤ) := by
              dsimp [d]; push_cast; ring
            rw [heq, dvd_neg] at hp_det
            exact Int.ofNat_dvd.mp hp_det
          · exact absurd rfl hil
        have hp2 := hp.dvd_of_dvd_pow hp_dvd_pow
        exact hp_not2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2)
    · have hp_not_R : ¬ p ∣ R := fun h => hpR (hp.dvd_of_dvd_pow h)
      have hcop_Rp : R.Coprime p := (hp.coprime_iff_not_dvd.mpr hp_not_R).symm
      let tp : ℕ := if p = 2 then 1 else 0
      obtain ⟨mp, hmp⟩ := exists_affine_sol (a := R) (b := x₀) (c := tp) (m := p) hp.pos hcop_Rp
      refine ⟨mp, fun i hd => ?_⟩
      have hdivL : p ∣ a₀ i * (R * mp + x₀) + b₀ i := by
        rw [← hK_eq i mp]; exact dvd_mul_of_dvd_right hd (r i)
      have hmodL : a₀ i * (R * mp + x₀) + b₀ i ≡ a₀ i * tp + b₀ i [MOD p] :=
        (hmp.mul_left (a₀ i)).add_right (b₀ i)
      have hdiv_tp : p ∣ a₀ i * tp + b₀ i := (Nat.ModEq.dvd_iff hmodL (dvd_refl p)).mp hdivL
      by_cases hp2 : p = 2
      · subst hp2
        dsimp [tp] at hdiv_tp
        have h2d : 2 ∣ 2 ^ (k + 3) := dvd_pow_self 2 (by omega)
        have h2d4 : 2 ∣ d := dvd_pow_self 2 (by omega)
        fin_cases i <;> dsimp [a₀, b₀] at hdiv_tp
        · have : 2 ∣ 1 := (Nat.dvd_add_left h2d).mp hdiv_tp; omega
        · have : 2 ∣ 3 := (Nat.dvd_add_left h2d4).mp hdiv_tp; omega
        · have : 2 ∣ 5 := (Nat.dvd_add_left (dvd_mul_of_dvd_right h2d4 2)).mp hdiv_tp; omega
      · dsimp [tp] at hdiv_tp
        rw [if_neg hp2, mul_zero, zero_add] at hdiv_tp
        have hp_dvd2 : p ∣ 2 := by
          fin_cases i <;> dsimp [a₀, b₀, d] at hdiv_tp
          · exact hp.dvd_of_dvd_pow hdiv_tp
          · exact hp.dvd_of_dvd_pow hdiv_tp
          · rcases hp.dvd_mul.mp hdiv_tp with h | h
            · exact h
            · exact hp.dvd_of_dvd_pow h
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd2)
  have hdet1_ne : ∀ i j : Fin 3, i ≠ j →
      (a₁ i : ℤ) * (b₁ j : ℤ) ≠ (a₁ j : ℤ) * (b₁ i : ℤ) := by
    intro i j hij heq
    have hmul : ((r i : ℤ) * (r j : ℤ)) * ((a₁ i : ℤ) * (b₁ j : ℤ) - (a₁ j : ℤ) * (b₁ i : ℤ))
        = (R : ℤ) * ((a₀ i : ℤ) * (b₀ j : ℤ) - (a₀ j : ℤ) * (b₀ i : ℤ)) := by
      have ha_i : (r i : ℤ) * (a₁ i : ℤ) = (a₀ i : ℤ) * (R : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (hr_dvd_aR i)
      have ha_j : (r j : ℤ) * (a₁ j : ℤ) = (a₀ j : ℤ) * (R : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (hr_dvd_aR j)
      have hb_i : (r i : ℤ) * (b₁ i : ℤ) = (a₀ i : ℤ) * (x₀ : ℤ) + (b₀ i : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (hr_dvd_Lx0 i)
      have hb_j : (r j : ℤ) * (b₁ j : ℤ) = (a₀ j : ℤ) * (x₀ : ℤ) + (b₀ j : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (hr_dvd_Lx0 j)
      calc ((r i : ℤ) * (r j : ℤ)) * ((a₁ i : ℤ) * (b₁ j : ℤ) - (a₁ j : ℤ) * (b₁ i : ℤ))
          = ((r i : ℤ) * (a₁ i : ℤ)) * ((r j : ℤ) * (b₁ j : ℤ))
            - ((r j : ℤ) * (a₁ j : ℤ)) * ((r i : ℤ) * (b₁ i : ℤ)) := by ring
        _ = ((a₀ i : ℤ) * (R : ℤ)) * ((a₀ j : ℤ) * (x₀ : ℤ) + (b₀ j : ℤ))
            - ((a₀ j : ℤ) * (R : ℤ)) * ((a₀ i : ℤ) * (x₀ : ℤ) + (b₀ i : ℤ)) := by
              rw [ha_i, ha_j, hb_i, hb_j]
        _ = (R : ℤ) * ((a₀ i : ℤ) * (b₀ j : ℤ) - (a₀ j : ℤ) * (b₀ i : ℤ)) := by ring
    rw [heq, sub_self, mul_zero] at hmul
    have hR0 : (R : ℤ) ≠ 0 := by exact_mod_cast hR_pos.ne'
    have hdet0 : (a₀ i : ℤ) * (b₀ j : ℤ) - (a₀ j : ℤ) * (b₀ i : ℤ) = 0 :=
      (mul_eq_zero.mp hmul.symm).resolve_left hR0
    have hpow : d = 2 * 2 ^ (k + 3) := by dsimp [d]; rw [pow_succ']
    have hpos3 : (0 : ℤ) < (2 ^ (k + 3) : ℤ) := by positivity
    have hpos4 : (0 : ℤ) < (d : ℤ) := by dsimp [d]; positivity
    fin_cases i <;> fin_cases j <;> dsimp [a₀, b₀] at hdet0
    · exact hij rfl
    · rw [hpow] at hdet0; push_cast at hdet0; linarith
    · rw [hpow] at hdet0; push_cast at hdet0; linarith
    · rw [hpow] at hdet0; push_cast at hdet0; linarith
    · exact hij rfl
    · push_cast at hdet0; linarith
    · rw [hpow] at hdet0; push_cast at hdet0; linarith
    · push_cast at hdet0; linarith
    · exact hij rfl
  let D₀₁ : ℕ := ((a₁ 0 : ℤ) * (b₁ 1 : ℤ) - (a₁ 1 : ℤ) * (b₁ 0 : ℤ)).natAbs
  let D₀₂ : ℕ := ((a₁ 0 : ℤ) * (b₁ 2 : ℤ) - (a₁ 2 : ℤ) * (b₁ 0 : ℤ)).natAbs
  let D₁₂ : ℕ := ((a₁ 1 : ℤ) * (b₁ 2 : ℤ) - (a₁ 2 : ℤ) * (b₁ 1 : ℤ)).natAbs
  have hD₀₁ : 0 < D₀₁ := Int.natAbs_pos.mpr (sub_ne_zero.mpr (hdet1_ne 0 1 (by decide)))
  have hD₀₂ : 0 < D₀₂ := Int.natAbs_pos.mpr (sub_ne_zero.mpr (hdet1_ne 0 2 (by decide)))
  have hD₁₂ : 0 < D₁₂ := Int.natAbs_pos.mpr (sub_ne_zero.mpr (hdet1_ne 1 2 (by decide)))
  let A : ℕ := 6 * a₁ 0 * a₁ 1 * a₁ 2 * D₀₁ * D₀₂ * D₁₂
  have hA_pos : 0 < A := by
    dsimp [A]
    have := ha₁_pos 0; have := ha₁_pos 1; have := ha₁_pos 2
    positivity
  let mp (p : ℕ) : ℕ := if hp : p.Prime then (hK_adm p hp).choose else 0
  have hmp : ∀ p, p.Prime → ∀ i : Fin 3, ¬ p ∣ (a₁ i * mp p + b₁ i) := fun p hp => by
    dsimp only [mp]; rw [dif_pos hp]; exact (hK_adm p hp).choose_spec
  obtain ⟨B, hB⟩ := exists_crt_finset A.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp) mp
  let a₂ : Fin 3 → ℕ := fun i => a₁ i * A
  let b₂ : Fin 3 → ℕ := fun i => a₁ i * B + b₁ i
  have ha₁_dvd_A : ∀ i : Fin 3, a₁ i ∣ A := by
    intro i; fin_cases i <;> dsimp [A]
    · exact ⟨6 * a₁ 1 * a₁ 2 * D₀₁ * D₀₂ * D₁₂, by ring⟩
    · exact ⟨6 * a₁ 0 * a₁ 2 * D₀₁ * D₀₂ * D₁₂, by ring⟩
    · exact ⟨6 * a₁ 0 * a₁ 1 * D₀₁ * D₀₂ * D₁₂, by ring⟩
  have hpf_a₂ : ∀ i : Fin 3, (a₂ i).primeFactors = A.primeFactors := fun i =>
    primeFactors_mul_of_dvd (ha₁_pos i) hA_pos (ha₁_dvd_A i)
  have hpos2 : ∀ i, 0 < a₂ i ∧ 0 < b₂ i := fun i =>
    ⟨Nat.mul_pos (ha₁_pos i) hA_pos, Nat.add_pos_right _ (hb₁_pos i)⟩
  have hsame2 : ∀ i j, (a₂ i).primeFactors = (a₂ j).primeFactors := fun i j => by
    rw [hpf_a₂ i, hpf_a₂ j]
  have hcop2 : ∀ i, Nat.Coprime (a₂ i) (b₂ i) := by
    intro i
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp_a2 : p ∣ a₂ i := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hp_b2 : p ∣ b₂ i := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have hp_mem : p ∈ A.primeFactors := by
      rw [← hpf_a₂ i]; exact Nat.mem_primeFactors.mpr ⟨hp, hp_a2, (Nat.mul_pos (ha₁_pos i) hA_pos).ne'⟩
    have hBmod : B ≡ mp p [MOD p] := hB p hp_mem
    have hmod2 : a₁ i * B + b₁ i ≡ a₁ i * mp p + b₁ i [MOD p] :=
      (hBmod.mul_left (a₁ i)).add_right (b₁ i)
    have hp_mp : p ∣ a₁ i * mp p + b₁ i := (Nat.ModEq.dvd_iff hmod2 (dvd_refl p)).mp hp_b2
    exact hmp p hp i hp_mp
  have hsmall2 : ∀ p : ℕ, p.Prime → p ≤ 3 → p ∣ a₂ 0 := by
    intro p hp hp3
    have hp6 : p ∣ 6 := by
      have h2le := hp.two_le
      interval_cases p <;> decide
    have hpA : p ∣ A := dvd_trans hp6 ⟨a₁ 0 * a₁ 1 * a₁ 2 * D₀₁ * D₀₂ * D₁₂, by dsimp [A]; ring⟩
    exact dvd_mul_of_dvd_right hpA (a₁ 0)
  have hdet2 : ∀ i j : Fin 3, i ≠ j →
      (a₂ i : ℤ) * (b₂ j : ℤ) ≠ (a₂ j : ℤ) * (b₂ i : ℤ) ∧
      ∀ p : ℕ, p.Prime →
        (p : ℤ) ∣ (a₂ i : ℤ) * (b₂ j : ℤ) - (a₂ j : ℤ) * (b₂ i : ℤ) → p ∣ a₂ 0 := by
    intro i j hij
    have hd2 : (a₂ i : ℤ) * (b₂ j : ℤ) - (a₂ j : ℤ) * (b₂ i : ℤ) =
        (A : ℤ) * ((a₁ i : ℤ) * (b₁ j : ℤ) - (a₁ j : ℤ) * (b₁ i : ℤ)) := by
      dsimp [a₂, b₂]; push_cast; ring
    refine ⟨?_, ?_⟩
    · intro heq
      rw [heq, sub_self] at hd2
      exact hdet1_ne i j hij (sub_eq_zero.mp ((mul_eq_zero.mp hd2.symm).resolve_left (by exact_mod_cast hA_pos.ne')))
    · intro p hp hpdvd
      rw [hd2] at hpdvd
      have hpA_or : (p : ℤ) ∣ (A : ℤ) ∨ (p : ℤ) ∣ (a₁ i : ℤ) * (b₁ j : ℤ) - (a₁ j : ℤ) * (b₁ i : ℤ) :=
        (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpdvd
      rcases hpA_or with hpA | hpD
      · exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mp hpA) (a₁ 0)
      · have hp_nat : p ∣ ((a₁ i : ℤ) * (b₁ j : ℤ) - (a₁ j : ℤ) * (b₁ i : ℤ)).natAbs :=
          Int.natCast_dvd.mp hpD
        have hD_dvd_A : ((a₁ i : ℤ) * (b₁ j : ℤ) - (a₁ j : ℤ) * (b₁ i : ℤ)).natAbs ∣ A := by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact ⟨6 * a₁ 0 * a₁ 1 * a₁ 2 * D₀₂ * D₁₂, by dsimp [A, D₀₁]; ring⟩
          · exact ⟨6 * a₁ 0 * a₁ 1 * a₁ 2 * D₀₁ * D₁₂, by dsimp [A, D₀₂]; ring⟩
          · change ((a₁ 1 : ℤ) * (b₁ 0 : ℤ) - (a₁ 0 : ℤ) * (b₁ 1 : ℤ)).natAbs ∣ A
            have hsym : ((a₁ 1 : ℤ) * (b₁ 0 : ℤ) - (a₁ 0 : ℤ) * (b₁ 1 : ℤ)).natAbs = D₀₁ := by
              dsimp [D₀₁]; rw [← Int.natAbs_neg]; congr 1; ring
            rw [hsym]; exact ⟨6 * a₁ 0 * a₁ 1 * a₁ 2 * D₀₂ * D₁₂, by dsimp [A, D₀₁]; ring⟩
          · exact absurd rfl hij
          · exact ⟨6 * a₁ 0 * a₁ 1 * a₁ 2 * D₀₁ * D₀₂, by dsimp [A, D₁₂]; ring⟩
          · change ((a₁ 2 : ℤ) * (b₁ 0 : ℤ) - (a₁ 0 : ℤ) * (b₁ 2 : ℤ)).natAbs ∣ A
            have hsym : ((a₁ 2 : ℤ) * (b₁ 0 : ℤ) - (a₁ 0 : ℤ) * (b₁ 2 : ℤ)).natAbs = D₀₂ := by
              dsimp [D₀₂]; rw [← Int.natAbs_neg]; congr 1; ring
            rw [hsym]; exact ⟨6 * a₁ 0 * a₁ 1 * a₁ 2 * D₀₁ * D₁₂, by dsimp [A, D₀₂]; ring⟩
          · change ((a₁ 2 : ℤ) * (b₁ 1 : ℤ) - (a₁ 1 : ℤ) * (b₁ 2 : ℤ)).natAbs ∣ A
            have hsym : ((a₁ 2 : ℤ) * (b₁ 1 : ℤ) - (a₁ 1 : ℤ) * (b₁ 2 : ℤ)).natAbs = D₁₂ := by
              dsimp [D₁₂]; rw [← Int.natAbs_neg]; congr 1; ring
            rw [hsym]; exact ⟨6 * a₁ 0 * a₁ 1 * a₁ 2 * D₀₁ * D₀₂, by dsimp [A, D₁₂]; ring⟩
          · exact absurd rfl hij
        exact dvd_mul_of_dvd_right (dvd_trans hp_nat hD_dvd_A) (a₁ 0)
  let C : ℕ := max 30 (r₀ * r₁ * r₂)
  obtain ⟨n, i, j, hij, hi, hj⟩ := h3 (by
    refine ⟨?_, ?_⟩
    · obtain ⟨C, hC, K, hK, hP⟩ := h1.1 200 (by norm_num)
      refine ⟨C, hC, K, hK, fun X hX => ?_⟩
      obtain ⟨M, hM1, hM2⟩ := hP X hX
      exact ⟨M, fun q hq a ha t ht => by convert hM1 q hq a ha t ht, hM2⟩
    · obtain ⟨C, hC, K, hK, hE⟩ := h1.2 200 (by norm_num)
      refine ⟨C, hC, K, hK, fun X Y S hX hY hYS hS2 => ?_⟩
      obtain ⟨M, hM1, hM2⟩ := hE X Y S hX hY hYS hS2
      exact ⟨M, fun q hq a ha t ht => by convert hM1 q hq a ha t ht, hM2⟩)
    h2 a₂ b₂ hpos2 hsame2 hcop2 hsmall2 hdet2 C
  let t : ℕ := R * (A * n + B) + x₀
  have ht_eq : ∀ i : Fin 3, a₀ i * t + b₀ i = r i * (a₂ i * n + b₂ i) := by
    intro i
    calc a₀ i * t + b₀ i
        = a₀ i * (R * (A * n + B) + x₀) + b₀ i := rfl
      _ = r i * (a₁ i * (A * n + B) + b₁ i) := (hK_eq i (A * n + B)).symm
      _ = r i * (a₂ i * n + b₂ i) := by dsimp [a₂, b₂]; ring
  have hr₀_le : r₀ ≤ C := le_trans (Nat.le_mul_of_pos_right r₀ (Nat.mul_pos hr₁_pos hr₂_pos) |>.trans_eq (by ring)) (le_max_right _ _)
  have hr₁_le : r₁ ≤ C := le_trans (by
    calc r₁ ≤ r₁ * (r₀ * r₂) := Nat.le_mul_of_pos_right r₁ (Nat.mul_pos hr₀_pos hr₂_pos)
      _ = r₀ * r₁ * r₂ := by ring) (le_max_right _ _)
  have hr₂_le : r₂ ≤ C := le_trans (Nat.le_mul_of_pos_left r₂ (Nat.mul_pos hr₀_pos hr₁_pos)) (le_max_right _ _)
  have h30_le : 30 ≤ C := le_max_left _ _
  have hhit0 : (∃ p₁ p₂, p₁.Prime ∧ p₂.Prime ∧ C < p₁ ∧ p₁ < p₂ ∧ a₂ 0 * n + b₂ 0 = p₁ * p₂) →
      Squarefree (t + 2 ^ (k + 3)) ∧ (t + 2 ^ (k + 3)).Coprime 30 ∧ (t + 2 ^ (k + 3)).primeFactors.card = k + 2 := by
    rintro ⟨p₁, p₂, hp₁, hp₂, hC, h12, heq⟩
    have hL : t + 2 ^ (k + 3) = r₀ * (p₁ * p₂) := by
      have := ht_eq 0; dsimp [a₀, b₀, r] at this; rw [one_mul] at this; rw [this, heq]
    rw [hL]
    exact mul_e2_hit hr₀_sf hr₀_30 (hr₀_pf.symm ▸ hS₀_card) hr₀_le h30_le hp₁ hp₂ hC h12
  have hhit1 : (∃ p₁ p₂, p₁.Prime ∧ p₂.Prime ∧ C < p₁ ∧ p₁ < p₂ ∧ a₂ 1 * n + b₂ 1 = p₁ * p₂) →
      Squarefree (3 * t + d) ∧ (3 * t + d).Coprime 30 ∧ (3 * t + d).primeFactors.card = k + 3 := by
    rintro ⟨p₁, p₂, hp₁, hp₂, hC, h12, heq⟩
    have hL : 3 * t + d = r₁ * (p₁ * p₂) := by
      have := ht_eq 1; dsimp [a₀, b₀, r] at this; rw [this, heq]
    rw [hL]
    exact mul_e2_hit hr₁_sf hr₁_30 (hr₁_pf.symm ▸ hS₁_card) hr₁_le h30_le hp₁ hp₂ hC h12
  have hhit2 : (∃ p₁ p₂, p₁.Prime ∧ p₂.Prime ∧ C < p₁ ∧ p₁ < p₂ ∧ a₂ 2 * n + b₂ 2 = p₁ * p₂) →
      Squarefree (5 * t + 2 * d) ∧ (5 * t + 2 * d).Coprime 30 ∧ (5 * t + 2 * d).primeFactors.card = k + 3 := by
    rintro ⟨p₁, p₂, hp₁, hp₂, hC, h12, heq⟩
    have hL : 5 * t + 2 * d = r₂ * (p₁ * p₂) := by
      have := ht_eq 2; dsimp [a₀, b₀, r] at this; rw [this, heq]
    rw [hL]
    exact mul_e2_hit hr₂_sf hr₂_30 (hr₂_pf.symm ▸ hS₂_card) hr₂_le h30_le hp₁ hp₂ hC h12
  refine ⟨t, ?_⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact Or.inl ⟨hhit0 hi, hhit1 hj⟩
  · exact Or.inr (Or.inl ⟨hhit0 hi, hhit2 hj⟩)
  · exact Or.inl ⟨hhit0 hj, hhit1 hi⟩
  · exact absurd rfl hij
  · exact Or.inr (Or.inr ⟨hhit1 hi, hhit2 hj⟩)
  · exact Or.inr (Or.inl ⟨hhit0 hj, hhit2 hi⟩)
  · exact Or.inr (Or.inr ⟨hhit1 hj, hhit2 hi⟩)
  · exact absurd rfl hij

end OMA.R_oeis_a282175_R1_H3_R1
