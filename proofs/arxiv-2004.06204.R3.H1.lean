import OMAReductions.R_arxiv_2004_06204_R3

-- Proof of arxiv-2004.06204.R3.H1:
-- Over F₂[[X]], let E = ∏ (1 + X^k) (Euler pentagonal series), ψ = ∑ X^{j(j+1)/2},
-- and A = ∑ a(n) X^n. We prove:
--   1. E^3 * A = inflate 3 E (from finite-product generating functions mod X^{N+1});
--   2. E^3 = E * inflate 2 E = ψ (elementary involution + recurrence F = E(X^3) + X * F(X^9));
--   3. evenPart (E * inflate 3 ψ) = E * inflate 4 E (exact integer bijection on quadratic forms);
--   4. Three 2-dissection steps yield ψ * oddPart^3 A = inflate 24 E.

namespace OMA.R_arxiv_2004_06204_R3_H1_Proof

open Finset PowerSeries OMA.S_arxiv_2004_06204
open scoped Classical

private abbrev S2 := PowerSeries (ZMod 2)

private lemma S2_add_self (x : S2) : x + x = 0 :=
  PowerSeries.ext fun n => by simp [CharTwo.add_self_eq_zero]

private lemma S2_sub_eq_add (x y : S2) : x - y = x + y :=
  PowerSeries.ext fun n => by simp [CharTwo.sub_eq_add]

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private noncomputable def inflate (k : ℕ) (f : S2) : S2 :=
  PowerSeries.mk fun n => if k ∣ n then PowerSeries.coeff (n / k) f else 0

private lemma coeff_inflate (k n : ℕ) (f : S2) :
    PowerSeries.coeff n (inflate k f) = if k ∣ n then PowerSeries.coeff (n / k) f else 0 :=
  PowerSeries.coeff_mk n _

private lemma inflate_add (k : ℕ) (f g : S2) : inflate k (f + g) = inflate k f + inflate k g := by
  apply PowerSeries.ext; intro n
  simp only [coeff_inflate, map_add]
  split_ifs <;> simp

private lemma inflate_one {k : ℕ} (_hk : 0 < k) : inflate k 1 = 1 := by
  apply PowerSeries.ext; intro n
  simp only [coeff_inflate, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · subst hn; simp
  · by_cases hkn : k ∣ n
    · have hdiv : n / k ≠ 0 := by
        intro h0
        have := Nat.mul_div_cancel' hkn
        rw [h0, mul_zero] at this
        exact hn this.symm
      rw [if_pos hkn, if_neg hdiv, if_neg hn]
    · rw [if_neg hkn, if_neg hn]

private lemma inflate_X_pow {k : ℕ} (hk : 0 < k) (d : ℕ) :
    inflate k (PowerSeries.X ^ d) = PowerSeries.X ^ (k * d) := by
  apply PowerSeries.ext; intro n
  simp only [coeff_inflate, PowerSeries.coeff_X_pow]
  by_cases hn : n = k * d
  · subst hn
    rw [if_pos (dvd_mul_right k d), Nat.mul_div_cancel_left d hk, if_pos rfl, if_pos rfl]
  · rw [if_neg hn]
    by_cases hkn : k ∣ n
    · rw [if_pos hkn, if_neg]
      intro hdiv
      exact hn (by rw [← hdiv, Nat.mul_div_cancel' hkn])
    · rw [if_neg hkn]

private lemma inflate_mul {k : ℕ} (hk : 0 < k) (f g : S2) :
    inflate k (f * g) = inflate k f * inflate k g := by
  apply PowerSeries.ext; intro n
  rw [coeff_inflate, PowerSeries.coeff_mul]
  by_cases hkn : k ∣ n
  · rw [if_pos hkn, PowerSeries.coeff_mul]
    have hfil : ∑ p ∈ antidiagonal n, PowerSeries.coeff p.1 (inflate k f) *
        PowerSeries.coeff p.2 (inflate k g) =
        ∑ p ∈ (antidiagonal n).filter (fun p => k ∣ p.1 ∧ k ∣ p.2),
          PowerSeries.coeff (p.1 / k) f * PowerSeries.coeff (p.2 / k) g := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [coeff_inflate]
      by_cases h1 : k ∣ p.1 <;> by_cases h2 : k ∣ p.2 <;> simp [h1, h2]
    rw [hfil]
    refine Finset.sum_nbij' (fun q => (k * q.1, k * q.2)) (fun p => (p.1 / k, p.2 / k))
      ?_ ?_ ?_ ?_ ?_
    · intro q hq
      rw [HasAntidiagonal.mem_antidiagonal] at hq
      rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, dvd_mul_right k q.1, dvd_mul_right k q.2⟩
      rw [← mul_add, hq, Nat.mul_div_cancel' hkn]
    · intro p hp
      rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
      rw [HasAntidiagonal.mem_antidiagonal]
      refine Nat.eq_of_mul_eq_mul_left hk ?_
      rw [mul_add, Nat.mul_div_cancel' hp.2.1, Nat.mul_div_cancel' hp.2.2, hp.1,
        Nat.mul_div_cancel' hkn]
    · intro q _
      exact Prod.ext (Nat.mul_div_cancel_left q.1 hk) (Nat.mul_div_cancel_left q.2 hk)
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Prod.ext (Nat.mul_div_cancel' hp.2.1) (Nat.mul_div_cancel' hp.2.2)
    · intro q _
      rw [Nat.mul_div_cancel_left q.1 hk, Nat.mul_div_cancel_left q.2 hk]
  · rw [if_neg hkn, PowerSeries.coeff_mul]; symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    simp only [coeff_inflate]
    by_cases h1 : k ∣ p.1
    · by_cases h2 : k ∣ p.2
      · exact absurd (hp ▸ dvd_add h1 h2) hkn
      · simp [h1, h2]
    · simp [h1]

private lemma inflate_prod {k : ℕ} (hk : 0 < k) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → S2) : inflate k (∏ i ∈ s, f i) = ∏ i ∈ s, inflate k (f i) := by
  induction s using Finset.induction with
  | empty => simp [inflate_one hk]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, inflate_mul hk, ih]

private lemma inflate_inflate {a b : ℕ} (ha : 0 < a) (_hb : 0 < b) (f : S2) :
    inflate a (inflate b f) = inflate (a * b) f := by
  apply PowerSeries.ext; intro n
  simp only [coeff_inflate]
  by_cases hab : a * b ∣ n
  · rcases hab with ⟨q, rfl⟩
    have ha' : a ∣ a * b * q := ⟨b * q, by ring⟩
    have hb' : b ∣ a * b * q / a := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ ha]; exact ⟨q, rfl⟩
    rw [if_pos ha', if_pos hb', if_pos ⟨q, rfl⟩, Nat.div_div_eq_div_mul]
  · rw [if_neg hab]
    by_cases ha' : a ∣ n
    · rw [if_pos ha', if_neg]
      intro hb'
      rcases ha' with ⟨r, rfl⟩
      rw [Nat.mul_div_cancel_left r ha] at hb'
      rcases hb' with ⟨q, rfl⟩
      exact hab ⟨q, by ring⟩
    · rw [if_neg ha']

private lemma sq_eq_inflate_two (f : S2) : f ^ 2 = inflate 2 f := by
  apply PowerSeries.ext; intro n
  rw [sq, PowerSeries.coeff_mul, coeff_inflate,
    ← Finset.sum_filter_add_sum_filter_not (antidiagonal n) (fun p => p.1 = p.2)]
  have hoff : ∑ p ∈ (antidiagonal n).filter (fun p => ¬ p.1 = p.2),
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p _
      rw [Prod.fst_swap, Prod.snd_swap, mul_comm, CharTwo.add_self_eq_zero]
    · intro p hp _
      rw [Finset.mem_filter] at hp
      intro h; exact hp.2 (congrArg Prod.fst h).symm
    · intro p hp
      rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hp ⊢
      exact ⟨by rw [Prod.fst_swap, Prod.snd_swap, add_comm]; exact hp.1, Ne.symm hp.2⟩
    · intro p _; exact Prod.swap_swap p
  rw [hoff, add_zero]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    rcases h2 with ⟨m, rfl⟩
    have hsing : (antidiagonal (2 * m)).filter (fun p => p.1 = p.2) = {(m, m)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hsing, Finset.sum_singleton, Nat.mul_div_cancel_left m (by decide), zmod2_mul_self]
  · rw [if_neg h2]
    have hemp : (antidiagonal n).filter (fun p => p.1 = p.2) = ∅ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal, Finset.notMem_empty, iff_false]
      rintro ⟨hxy, rfl⟩
      exact h2 ⟨x, by omega⟩
    rw [hemp, Finset.sum_empty]

private noncomputable def evenPart (f : S2) : S2 :=
  PowerSeries.mk fun n => PowerSeries.coeff (2 * n) f

private noncomputable def oddPart (f : S2) : S2 :=
  PowerSeries.mk fun n => PowerSeries.coeff (2 * n + 1) f

private lemma oddPart_add (f g : S2) : oddPart (f + g) = oddPart f + oddPart g :=
  PowerSeries.ext fun n => by simp [oddPart]

private lemma oddPart_inflate_two (f : S2) : oddPart (inflate 2 f) = 0 :=
  PowerSeries.ext fun n => by
    simp only [oddPart, PowerSeries.coeff_mk, coeff_inflate, map_zero]
    rw [if_neg]; rintro ⟨m, hm⟩; omega

private lemma oddPart_X_mul (f : S2) : oddPart (PowerSeries.X * f) = evenPart f :=
  PowerSeries.ext fun n => by
    simp only [oddPart, evenPart, PowerSeries.coeff_mk]
    simpa [pow_one] using PowerSeries.coeff_X_pow_mul f 1 (2 * n)

private lemma oddPart_inflate_two_mul (f g : S2) :
    oddPart (inflate 2 f * g) = f * oddPart g := by
  apply PowerSeries.ext; intro n
  simp only [oddPart, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have hfil : ∑ p ∈ antidiagonal (2 * n + 1),
      PowerSeries.coeff p.1 (inflate 2 f) * PowerSeries.coeff p.2 g =
      ∑ p ∈ (antidiagonal (2 * n + 1)).filter (fun p => 2 ∣ p.1),
        PowerSeries.coeff (p.1 / 2) f * PowerSeries.coeff p.2 g := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [coeff_inflate]
    by_cases h : 2 ∣ p.1 <;> simp [h]
  rw [hfil]
  refine Finset.sum_nbij' (fun p => (p.1 / 2, p.2 / 2)) (fun q => (2 * q.1, 2 * q.2 + 1))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
    rw [HasAntidiagonal.mem_antidiagonal]; rcases hp.2 with ⟨r, hr⟩; omega
  · intro q hq
    rw [HasAntidiagonal.mem_antidiagonal] at hq
    rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal]
    exact ⟨by omega, dvd_mul_right 2 q.1⟩
  · intro p hp
    rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
    rcases hp.2 with ⟨r, hr⟩; exact Prod.ext (by omega) (by omega)
  · intro q _
    exact Prod.ext (by omega) (by omega)
  · intro p hp
    rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at hp
    rcases hp.2 with ⟨r, hr⟩
    have hp2 : 2 * (p.2 / 2) + 1 = p.2 := by omega
    rw [hp2]

private lemma evenPart_inflate_three (f : S2) :
    evenPart (inflate 3 f) = inflate 3 (evenPart f) := by
  apply PowerSeries.ext; intro n
  simp only [evenPart, coeff_inflate, PowerSeries.coeff_mk]
  by_cases h3 : 3 ∣ n
  · rcases h3 with ⟨m, rfl⟩
    rw [if_pos ⟨2 * m, by ring⟩, if_pos ⟨m, rfl⟩]
    have h1 : 2 * (3 * m) / 3 = 2 * m := by omega
    have h2 : 3 * m / 3 = m := by omega
    rw [h1, h2]
  · rw [if_neg (by rintro ⟨m, hm⟩; exact h3 ⟨m / 2, by omega⟩), if_neg h3]

/-! ### Part 1: Generating function `E ^ 3 * A = inflate 3 E` -/

private noncomputable def E : S2 := PowerSeries.pentagonalSeries (ZMod 2)

private noncomputable def A : S2 := PowerSeries.mk fun n => (a n : ZMod 2)

private noncomputable def oddFactor (M d : ℕ) : S2 :=
  1 + ∑ r ∈ Finset.range M, (PowerSeries.X : S2) ^ ((2 * r + 1) * d)

private lemma coeff_mul_eq_of_le {N : ℕ} {f₁ f₂ g₁ g₂ : S2}
    (hf : ∀ k ≤ N, PowerSeries.coeff k f₁ = PowerSeries.coeff k f₂)
    (hg : ∀ k ≤ N, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) :
    ∀ k ≤ N, PowerSeries.coeff k (f₁ * g₁) = PowerSeries.coeff k (f₂ * g₂) := by
  intro k hk
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

private lemma coeff_prod_eq_of_le {ι : Type*} [DecidableEq ι] {N : ℕ} (s : Finset ι)
    (f g : ι → S2) (h : ∀ i ∈ s, ∀ k ≤ N, PowerSeries.coeff k (f i) = PowerSeries.coeff k (g i)) :
    ∀ k ≤ N, PowerSeries.coeff k (∏ i ∈ s, f i) = PowerSeries.coeff k (∏ i ∈ s, g i) := by
  induction s using Finset.induction with
  | empty => intro k _; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact coeff_mul_eq_of_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma coeff_E_eq_finprod (N : ℕ) :
    ∀ m ≤ N, PowerSeries.coeff m E =
      PowerSeries.coeff m (∏ k ∈ Finset.range (N + 1), (1 + PowerSeries.X ^ (k + 1) : S2)) := by
  intro m hm
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp
    (PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq (ZMod 2) m)
  let s : Finset ℕ := s₀ ∪ Finset.range (N + 1)
  have heq : PowerSeries.coeff m (∏ k ∈ s, (1 - PowerSeries.X ^ (k + 1) : S2)) =
      PowerSeries.coeff m E := hs₀ s Finset.subset_union_left
  rw [← heq]
  have hsub : ∏ k ∈ s, (1 - PowerSeries.X ^ (k + 1) : S2) =
      ∏ k ∈ s, (1 + PowerSeries.X ^ (k + 1) : S2) :=
    Finset.prod_congr rfl fun k _ => S2_sub_eq_add _ _
  have hsub_s : Finset.range (N + 1) ⊆ s := Finset.subset_union_right
  rw [hsub, ← Finset.union_sdiff_of_subset hsub_s, Finset.prod_union Finset.disjoint_sdiff]
  have htail : ∀ j ≤ N, PowerSeries.coeff j
      (∏ k ∈ s \ Finset.range (N + 1), (1 + PowerSeries.X ^ (k + 1) : S2)) =
      PowerSeries.coeff j (1 : S2) := by
    intro j hj
    have h1 : (1 : S2) = ∏ _k ∈ s \ Finset.range (N + 1), (1 : S2) := by simp
    conv_rhs => rw [h1]
    refine coeff_prod_eq_of_le (s \ Finset.range (N + 1)) _ _ (fun k hk i hi => ?_) j hj
    rw [Finset.mem_sdiff, Finset.mem_range] at hk
    simp only [map_add, PowerSeries.coeff_X_pow, if_neg (by omega : i ≠ k + 1), add_zero]
  simpa only [mul_one] using coeff_mul_eq_of_le (fun _ _ => rfl) htail m hm

private lemma oddFactor_mul (M d : ℕ) :
    (1 + PowerSeries.X ^ (2 * d) : S2) *
      (∑ r ∈ Finset.range M, (PowerSeries.X : S2) ^ ((2 * r + 1) * d)) =
      PowerSeries.X ^ d + PowerSeries.X ^ ((2 * M + 1) * d) := by
  induction M with
  | zero =>
    simp only [Finset.sum_range_zero, mul_zero, zero_add, one_mul, S2_add_self]
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : (PowerSeries.X : S2) ^ (2 * d) * PowerSeries.X ^ ((2 * M + 1) * d) =
        PowerSeries.X ^ ((2 * (M + 1) + 1) * d) := by
      rw [← pow_add]; congr 1; ring
    calc
      (PowerSeries.X : S2) ^ d + PowerSeries.X ^ ((2 * M + 1) * d) +
          (1 + PowerSeries.X ^ (2 * d)) * PowerSeries.X ^ ((2 * M + 1) * d)
        = (PowerSeries.X : S2) ^ d +
            (PowerSeries.X ^ ((2 * M + 1) * d) + PowerSeries.X ^ ((2 * M + 1) * d)) +
            PowerSeries.X ^ (2 * d) * PowerSeries.X ^ ((2 * M + 1) * d) := by ring
      _ = (PowerSeries.X : S2) ^ d + PowerSeries.X ^ ((2 * (M + 1) + 1) * d) := by
            rw [S2_add_self, add_zero, hpow]

private lemma coeff_oddFactor_mul_cube (N d : ℕ) (hd : 1 ≤ d) :
    ∀ m ≤ N, PowerSeries.coeff m ((1 + PowerSeries.X ^ d : S2) ^ 3 * oddFactor (N + 1) d) =
      PowerSeries.coeff m (1 + PowerSeries.X ^ (3 * d) : S2) := by
  intro m hm
  have hsq : (1 + PowerSeries.X ^ d : S2) ^ 2 = 1 + PowerSeries.X ^ (2 * d) := by
    have h2 : (PowerSeries.X : S2) ^ d * PowerSeries.X ^ d = PowerSeries.X ^ (2 * d) := by
      rw [← pow_add, two_mul]
    calc (1 + PowerSeries.X ^ d : S2) ^ 2
        = 1 + (PowerSeries.X ^ d + PowerSeries.X ^ d) + PowerSeries.X ^ d * PowerSeries.X ^ d := by ring
      _ = 1 + PowerSeries.X ^ (2 * d) := by rw [S2_add_self, add_zero, h2]
  have hcube : (1 + PowerSeries.X ^ d : S2) * (1 + PowerSeries.X ^ d + PowerSeries.X ^ (2 * d)) =
      1 + PowerSeries.X ^ (3 * d) := by
    have h2 : (PowerSeries.X : S2) ^ d * PowerSeries.X ^ d = PowerSeries.X ^ (2 * d) := by
      rw [← pow_add, two_mul]
    have h3 : (PowerSeries.X : S2) ^ d * PowerSeries.X ^ (2 * d) = PowerSeries.X ^ (3 * d) := by
      rw [← pow_add]; congr 1; ring
    calc (1 + PowerSeries.X ^ d : S2) * (1 + PowerSeries.X ^ d + PowerSeries.X ^ (2 * d))
        = 1 + (PowerSeries.X ^ d + PowerSeries.X ^ d) +
            (PowerSeries.X ^ d * PowerSeries.X ^ d + PowerSeries.X ^ (2 * d)) +
            PowerSeries.X ^ d * PowerSeries.X ^ (2 * d) := by ring
      _ = 1 + PowerSeries.X ^ (3 * d) := by rw [h2, h3, S2_add_self, S2_add_self, add_zero, add_zero]
  have hprod : (1 + PowerSeries.X ^ d : S2) ^ 3 * oddFactor (N + 1) d =
      (1 + PowerSeries.X ^ (3 * d)) +
        (1 + PowerSeries.X ^ d) * PowerSeries.X ^ ((2 * (N + 1) + 1) * d) := by
    calc (1 + PowerSeries.X ^ d : S2) ^ 3 * oddFactor (N + 1) d
        = (1 + PowerSeries.X ^ d) * ((1 + PowerSeries.X ^ d) ^ 2 * oddFactor (N + 1) d) := by ring
      _ = (1 + PowerSeries.X ^ d) *
            ((1 + PowerSeries.X ^ (2 * d)) * 1 +
              (1 + PowerSeries.X ^ (2 * d)) *
                ∑ r ∈ Finset.range (N + 1), (PowerSeries.X : S2) ^ ((2 * r + 1) * d)) := by
            rw [hsq, oddFactor, mul_add]
      _ = (1 + PowerSeries.X ^ d) * (1 + PowerSeries.X ^ d + PowerSeries.X ^ (2 * d)) +
            (1 + PowerSeries.X ^ d) * PowerSeries.X ^ ((2 * (N + 1) + 1) * d) := by
            rw [mul_one, oddFactor_mul]; ring
      _ = _ := by rw [hcube]
  rw [hprod, map_add, PowerSeries.coeff_mul_X_pow', if_neg (by nlinarith), add_zero]

private lemma coeff_A_eq_finprod (N : ℕ) :
    ∀ m ≤ N, PowerSeries.coeff m A =
      PowerSeries.coeff m (∏ k ∈ Finset.range (N + 1), oddFactor (N + 1) (k + 1)) := by
  classical
  intro m hm
  set M := N + 1
  set V : Finset ℕ := insert 0 ((Finset.range M).image (fun r => 2 * r + 1))
  have hfac : ∀ d, oddFactor M d = ∑ e ∈ V, (PowerSeries.X : S2) ^ (e * d) := by
    intro d
    rw [Finset.sum_insert (by simp only [Finset.mem_image]; rintro ⟨r, _, hr⟩; omega),
      Finset.sum_image (by intro x _ y _ h; dsimp only at h; omega)]
    simp [oddFactor]
  have hexp : ∏ k ∈ Finset.range M, oddFactor M (k + 1) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin M => V),
        (PowerSeries.X : S2) ^ (∑ k : Fin M, f k * (k.val + 1)) := by
    rw [← Fin.prod_univ_eq_prod_range (fun k => oddFactor M (k + 1)) M]
    simp_rw [hfac]
    rw [← Finset.sum_prod_piFinset]
    refine Finset.sum_congr rfl fun f _ => Finset.prod_pow_eq_pow_sum _ _ _
  rw [hexp, map_sum]
  simp only [PowerSeries.coeff_X_pow]
  have hboole : ∑ f ∈ Fintype.piFinset (fun _ : Fin M => V),
      (if m = ∑ k : Fin M, f k * (k.val + 1) then (1 : ZMod 2) else 0) =
      ((((Fintype.piFinset (fun _ : Fin M => V)).filter
        (fun f => ∑ k : Fin M, f k * (k.val + 1) = m)).card : ℕ) : ZMod 2) := by
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl fun f _ => by simp only [eq_comm]
  rw [hboole]
  simp only [A, PowerSeries.coeff_mk, a]
  congr 1; symm
  have hcount : ∀ (f : Fin M → ℕ) (x : ℕ),
      (∑ k : Fin M, Multiset.replicate (f k) (k.val + 1)).count x =
        if h : 1 ≤ x ∧ x ≤ M then f ⟨x - 1, by omega⟩ else 0 := by
    intro f x
    rw [Multiset.count_sum']
    simp only [Multiset.count_replicate]
    split_ifs with hx
    · rw [Finset.sum_eq_single ⟨x - 1, by omega⟩]
      · rw [if_pos (by dsimp only; omega)]
      · intro k _ hk; rw [if_neg]; intro heq; exact hk (Fin.ext (by dsimp only; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]; intro heq; exact hx ⟨by omega, by omega⟩
  refine Finset.card_bij'
    (fun f hf =>
      { parts := ∑ k : Fin M, Multiset.replicate (f k) (k.val + 1)
        parts_pos := by
          intro x hx; rw [Multiset.mem_sum] at hx
          obtain ⟨k, _, hk⟩ := hx; rw [Multiset.mem_replicate] at hk; omega
        parts_sum := by
          rw [Multiset.sum_sum]
          simp only [Multiset.sum_replicate, smul_eq_mul]
          exact (Finset.mem_filter.mp hf).2 })
    (fun p _ => fun k : Fin M => p.parts.count (k.val + 1)) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
    rw [Multiset.mem_sum] at hx
    obtain ⟨k, _, hk⟩ := hx
    rw [Multiset.mem_replicate] at hk
    rw [hcount f x, dif_pos ⟨by omega, by omega⟩]
    have hfk : f k ∈ V := hf.1 k
    simp only [V, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hfk
    have hfin : (⟨x - 1, by omega⟩ : Fin M) = k := Fin.ext (by dsimp only; omega)
    rw [hfin]
    rcases hfk with h0 | ⟨r, _, hr⟩
    · exact absurd h0 hk.1
    · exact ⟨r, hr.symm⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hc : p.parts.count (k.val + 1) = 0
      · rw [hc]; exact Finset.mem_insert_self 0 _
      · have hmem : k.val + 1 ∈ p.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hc)
        obtain ⟨r, hr⟩ := hp.2 (k.val + 1) hmem
        have hle : p.parts.count (k.val + 1) * (k.val + 1) ≤ m := by
          have hsum := Finset.sum_multiset_count p.parts
          rw [p.parts_sum] at hsum
          have hs := Finset.single_le_sum (f := fun b => p.parts.count b • b)
            (fun _ _ => Nat.zero_le _) (Multiset.mem_toFinset.mpr hmem)
          rw [← hsum] at hs
          simpa [smul_eq_mul] using hs
        rw [hr] at hle
        have hrlt : r < M := by
          have h1 : 2 * r + 1 ≤ (2 * r + 1) * (k.val + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          omega
        exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hrlt, hr.symm⟩)
    · have hsub : p.parts.toFinset ⊆ Finset.Icc 1 M := by
        intro a ha
        rw [Multiset.mem_toFinset] at ha
        rw [Finset.mem_Icc]
        exact ⟨p.parts_pos ha, le_trans (Nat.Partition.le_of_mem_parts ha) (by omega)⟩
      have hsum := Finset.sum_multiset_count_of_subset p.parts (Finset.Icc 1 M) hsub
      rw [p.parts_sum] at hsum
      conv_rhs => rw [hsum]
      refine Finset.sum_bij' (fun k _ => k.val + 1) (fun a ha => ⟨a - 1, by
        rw [Finset.mem_Icc] at ha; omega⟩)
        (fun k _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k _ => Fin.ext (by dsimp only; omega))
        (fun a ha => by rw [Finset.mem_Icc] at ha; dsimp only; omega)
        (fun k _ => by simp [smul_eq_mul])
  · intro f hf
    funext k
    simp only [hcount, dif_pos (show 1 ≤ k.val + 1 ∧ k.val + 1 ≤ M by omega)]
    congr 1
  · intro p hp
    apply Nat.Partition.ext
    ext x
    simp only [hcount]
    by_cases hx : 1 ≤ x ∧ x ≤ M
    · rw [dif_pos hx]; congr 1; omega
    · rw [dif_neg hx]; symm
      refine Multiset.count_eq_zero.mpr fun hmem => hx ⟨p.parts_pos hmem,
        le_trans (Nat.Partition.le_of_mem_parts hmem) (by omega)⟩

private lemma E_cube_mul_A : E ^ 3 * A = inflate 3 E := by
  apply PowerSeries.ext; intro N
  set P : S2 := ∏ k ∈ Finset.range (N + 1), (1 + PowerSeries.X ^ (k + 1) : S2)
  set Q : S2 := ∏ k ∈ Finset.range (N + 1), oddFactor (N + 1) (k + 1)
  have hE3 : ∀ m ≤ N, PowerSeries.coeff m (E ^ 3) = PowerSeries.coeff m (P ^ 3) := by
    have hE1 : ∀ m ≤ N, PowerSeries.coeff m E = PowerSeries.coeff m P := coeff_E_eq_finprod N
    have hE2 := coeff_mul_eq_of_le hE1 hE1
    have hE3' := coeff_mul_eq_of_le hE2 hE1
    intro m hm
    rw [show E ^ 3 = E * E * E by ring, show P ^ 3 = P * P * P by ring]
    exact hE3' m hm
  have hL : PowerSeries.coeff N (E ^ 3 * A) = PowerSeries.coeff N (P ^ 3 * Q) :=
    coeff_mul_eq_of_le hE3 (coeff_A_eq_finprod N) N le_rfl
  have hPQ : P ^ 3 * Q =
      ∏ k ∈ Finset.range (N + 1), ((1 + PowerSeries.X ^ (k + 1) : S2) ^ 3 *
        oddFactor (N + 1) (k + 1)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow]
  have hR : PowerSeries.coeff N (P ^ 3 * Q) =
      PowerSeries.coeff N (∏ k ∈ Finset.range (N + 1), (1 + PowerSeries.X ^ (3 * (k + 1)) : S2)) := by
    rw [hPQ]
    exact coeff_prod_eq_of_le _ _ _ (fun k _ => coeff_oddFactor_mul_cube N (k + 1) (by omega)) N le_rfl
  have hinf : ∏ k ∈ Finset.range (N + 1), (1 + PowerSeries.X ^ (3 * (k + 1)) : S2) =
      inflate 3 P := by
    rw [inflate_prod (by decide)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [inflate_add, inflate_one (by decide), inflate_X_pow (by decide)]
  rw [hL, hR, hinf, coeff_inflate, coeff_inflate]
  split_ifs with h3
  · exact (coeff_E_eq_finprod N (N / 3) (Nat.div_le_self N 3)).symm
  · rfl

/-! ### Part 2: `E ^ 3 = ψ` via an elementary involution -/

private noncomputable def ψ : S2 :=
  PowerSeries.mk fun n => if ∃ j : ℕ, j * (j + 1) / 2 = n then 1 else 0

private lemma two_mul_tri (j : ℕ) : 2 * (j * (j + 1) / 2) = j * (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
    rw [h]
    omega

private lemma le_of_tri_le {j n : ℕ} (h : j * (j + 1) / 2 ≤ n) : j ≤ n := by
  rcases j with _ | j
  · exact Nat.zero_le n
  · have h2 : (j + 1) * (j + 1 + 1) ≤ 2 * n := by have := two_mul_tri (j + 1); omega
    nlinarith

private lemma tri_injective : Function.Injective (fun j : ℕ => j * (j + 1) / 2) := by
  intro a b h
  dsimp only at h
  have h2 : a * (a + 1) = b * (b + 1) := by
    rw [← two_mul_tri a, ← two_mul_tri b, h]
  nlinarith

private lemma coeff_E_eq_ite (n : ℕ) :
    PowerSeries.coeff n E = if ∃ k : ℤ, pentagonal k = n then 1 else 0 := by
  by_cases h : ∃ k : ℤ, pentagonal k = n
  · obtain ⟨k, rfl⟩ := h
    rw [if_pos ⟨k, rfl⟩, E, PowerSeries.coeff_pentagonalSeries_pentagonal]
    rcases Int.units_eq_one_or (Int.negOnePow k) with hu | hu
    · rw [hu]; simp
    · rw [hu]; simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; decide
  · rw [if_neg h, E, PowerSeries.coeff_pentagonalSeries_eq_zero]
    simpa [Set.mem_range] using h

private lemma pentagonal_mem_B {k : ℤ} {n : ℕ} (h : pentagonal k ≤ n) :
    k ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1) := by
  rw [Finset.mem_Icc]
  have h2 := two_mul_natCast_pentagonal k
  have hle : k * (3 * k - 1) ≤ 2 * (n : ℤ) := by omega
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  constructor
  · by_contra hk; push Not at hk
    have h1 : k ≤ -(n : ℤ) - 2 := by omega
    nlinarith
  · by_contra hk; push Not at hk
    have h1 : (n : ℤ) + 2 ≤ k := by omega
    nlinarith

private lemma coeff_E_card {m n : ℕ} (hmn : m ≤ n) :
    PowerSeries.coeff m E =
      ((((Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)).filter
        (fun k => pentagonal k = m)).card : ℕ) : ZMod 2) := by
  rw [coeff_E_eq_ite]
  by_cases h : ∃ k : ℤ, pentagonal k = m
  · obtain ⟨k, rfl⟩ := h
    rw [if_pos ⟨k, rfl⟩]
    have hsing : (Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)).filter
        (fun j => pentagonal j = pentagonal k) = {k} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_singleton, pentagonal_inj]
      exact ⟨fun hj => hj.2, fun hj => ⟨hj ▸ pentagonal_mem_B hmn, hj⟩⟩
    rw [hsing, Finset.card_singleton, Nat.cast_one]
  · rw [if_neg h]
    have hemp : (Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)).filter
        (fun j => pentagonal j = m) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, hj⟩; exact h ⟨j, hj⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero]

private lemma coeff_inflate_E_card {c m n : ℕ} (hc : 0 < c) (hmn : m ≤ n) :
    PowerSeries.coeff m (inflate c E) =
      ((((Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)).filter
        (fun k => c * pentagonal k = m)).card : ℕ) : ZMod 2) := by
  rw [coeff_inflate]
  by_cases hcm : c ∣ m
  · rw [if_pos hcm, coeff_E_card (le_trans (Nat.div_le_self m c) hmn)]
    congr 2; ext k
    simp only [Finset.mem_filter]
    refine ⟨fun ⟨hk, heq⟩ => ⟨hk, by rw [heq, Nat.mul_div_cancel' hcm]⟩,
      fun ⟨hk, heq⟩ => ⟨hk, Nat.eq_of_mul_eq_mul_left hc
        (by rw [heq, Nat.mul_div_cancel' hcm])⟩⟩
  · rw [if_neg hcm]
    have hemp : (Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)).filter
        (fun k => c * pentagonal k = m) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, hk⟩; exact hcm ⟨pentagonal k, hk.symm⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero]

private lemma coeff_inflate_ψ_card {c m n : ℕ} (hc : 0 < c) (hmn : m ≤ n) :
    PowerSeries.coeff m (inflate c ψ) =
      ((((Finset.range (n + 1)).filter (fun j => c * (j * (j + 1) / 2) = m)).card : ℕ) : ZMod 2) := by
  rw [coeff_inflate]
  by_cases hcm : c ∣ m
  · rw [if_pos hcm]; simp only [ψ, PowerSeries.coeff_mk]
    by_cases h : ∃ j : ℕ, j * (j + 1) / 2 = m / c
    · obtain ⟨j, hj⟩ := h
      rw [if_pos ⟨j, hj⟩]
      have hjle : j ≤ n := le_of_tri_le (hj ▸ le_trans (Nat.div_le_self m c) hmn)
      have hsing : (Finset.range (n + 1)).filter (fun i => c * (i * (i + 1) / 2) = m) = {j} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hi⟩
          exact tri_injective (Nat.eq_of_mul_eq_mul_left hc
            (by dsimp only; rw [hi, hj, Nat.mul_div_cancel' hcm]))
        · rintro rfl; exact ⟨by omega, by rw [hj, Nat.mul_div_cancel' hcm]⟩
      rw [hsing, Finset.card_singleton, Nat.cast_one]
    · rw [if_neg h]
      have hemp : (Finset.range (n + 1)).filter (fun i => c * (i * (i + 1) / 2) = m) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, hi⟩
        exact h ⟨i, Nat.eq_of_mul_eq_mul_left hc (by rw [hi, Nat.mul_div_cancel' hcm])⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  · rw [if_neg hcm]
    have hemp : (Finset.range (n + 1)).filter (fun i => c * (i * (i + 1) / 2) = m) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, hi⟩; exact hcm ⟨i * (i + 1) / 2, hi.symm⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero]

private lemma coeff_mul_card {ι κ : Type*} (f g : S2) (n : ℕ)
    (s : Finset ι) (t : Finset κ) (u : ι → ℕ) (v : κ → ℕ)
    (hf : ∀ m ≤ n, PowerSeries.coeff m f = (((s.filter fun i => u i = m).card : ℕ) : ZMod 2))
    (hg : ∀ m ≤ n, PowerSeries.coeff m g = (((t.filter fun j => v j = m).card : ℕ) : ZMod 2)) :
    PowerSeries.coeff n (f * g) =
      ((((s ×ˢ t).filter fun p => u p.1 + v p.2 = n).card : ℕ) : ZMod 2) := by
  classical
  rw [PowerSeries.coeff_mul]
  have h1 : ∀ p ∈ antidiagonal n,
      PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g =
        ∑ q ∈ s ×ˢ t, if u q.1 = p.1 ∧ v q.2 = p.2 then (1 : ZMod 2) else 0 := by
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [hf p.1 (by omega), hg p.2 (by omega), ← Finset.sum_boole, ← Finset.sum_boole,
      Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : u i = p.1 <;> by_cases hj : v j = p.2 <;> simp [hi, hj]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : u q.1 + v q.2 = n
  · rw [if_pos hq, Finset.sum_eq_single (u q.1, v q.2)]
    · simp
    · intro p _ hpne; rw [if_neg]; rintro ⟨h1, h2⟩; exact hpne (Prod.ext h1.symm h2.symm)
    · intro h; exact absurd (HasAntidiagonal.mem_antidiagonal.mpr hq) h
  · rw [if_neg hq]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    rw [if_neg]; rintro ⟨h1, h2⟩; exact hq (by omega)

private def isFixF (p : ℤ × ℤ) : Bool :=
  decide (p.1 = p.2) ||
    decide ((p.2 - p.1) % 3 = 2 ∧ (-4 * p.1 - 2 * p.2 + 1) % 9 ≠ 0 ∧ (8 * p.2 - 2 * p.1 - 1) % 9 ≠ 0)

private def involF (p : ℤ × ℤ) : ℤ × ℤ :=
  let a := p.1; let b := p.2
  if (b - a) % 3 = 0 then
    if a = b then (a, b) else ((4 * b - a) / 3, (2 * a + b) / 3)
  else if (b - a) % 3 = 1 then
    ((1 + a - 4 * b) / 3, (1 - 2 * a - b) / 3)
  else if (-4 * a - 2 * b + 1) % 9 = 0 then
    ((-7 * a - 8 * b + 4) / 9, (-4 * a + 7 * b + 1) / 9)
  else if (8 * b - 2 * a - 1) % 9 = 0 then
    ((7 * a + 8 * b - 1) / 9, (4 * a - 7 * b + 2) / 9)
  else (a, b)

private lemma involF_preserves (p : ℤ × ℤ) :
    pentagonal (involF p).1 + 2 * pentagonal (involF p).2 = pentagonal p.1 + 2 * pentagonal p.2 := by
  rcases p with ⟨a, b⟩
  rcases h : involF (a, b) with ⟨a', b'⟩
  suffices hq : a' * (3 * a' - 1) + 2 * (b' * (3 * b' - 1)) =
      a * (3 * a - 1) + 2 * (b * (3 * b - 1)) by
    have h1 := two_mul_natCast_pentagonal a'
    have h2 := two_mul_natCast_pentagonal b'
    have h3 := two_mul_natCast_pentagonal a
    have h4 := two_mul_natCast_pentagonal b
    dsimp only
    omega
  unfold involF at h; dsimp only at h
  split_ifs at h with h0 heq h1 h3a h3b
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    set u := (4 * b - a) / 3; set v := (2 * a + b) / 3
    have ha : 3 * u = 4 * b - a := by omega
    have hb : 3 * v = 2 * a + b := by omega
    have h9 : (3 * u) * (3 * (3 * u) - 3) + 2 * ((3 * v) * (3 * (3 * v) - 3)) =
        9 * (a * (3 * a - 1) + 2 * (b * (3 * b - 1))) := by rw [ha, hb]; ring
    linarith [h9, show (3 * u) * (3 * (3 * u) - 3) + 2 * ((3 * v) * (3 * (3 * v) - 3)) =
      9 * (u * (3 * u - 1) + 2 * (v * (3 * v - 1))) by ring]
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    set u := (1 + a - 4 * b) / 3; set v := (1 - 2 * a - b) / 3
    have ha : 3 * u = 1 + a - 4 * b := by omega
    have hb : 3 * v = 1 - 2 * a - b := by omega
    have h9 : (3 * u) * (3 * (3 * u) - 3) + 2 * ((3 * v) * (3 * (3 * v) - 3)) =
        9 * (a * (3 * a - 1) + 2 * (b * (3 * b - 1))) := by rw [ha, hb]; ring
    linarith [h9, show (3 * u) * (3 * (3 * u) - 3) + 2 * ((3 * v) * (3 * (3 * v) - 3)) =
      9 * (u * (3 * u - 1) + 2 * (v * (3 * v - 1))) by ring]
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    set u := (-7 * a - 8 * b + 4) / 9; set v := (-4 * a + 7 * b + 1) / 9
    have ha : 9 * u = -7 * a - 8 * b + 4 := by omega
    have hb : 9 * v = -4 * a + 7 * b + 1 := by omega
    have h81 : (9 * u) * (3 * (9 * u) - 9) + 2 * ((9 * v) * (3 * (9 * v) - 9)) =
        81 * (a * (3 * a - 1) + 2 * (b * (3 * b - 1))) := by rw [ha, hb]; ring
    linarith [h81, show (9 * u) * (3 * (9 * u) - 9) + 2 * ((9 * v) * (3 * (9 * v) - 9)) =
      81 * (u * (3 * u - 1) + 2 * (v * (3 * v - 1))) by ring]
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    set u := (7 * a + 8 * b - 1) / 9; set v := (4 * a - 7 * b + 2) / 9
    have ha : 9 * u = 7 * a + 8 * b - 1 := by omega
    have hb : 9 * v = 4 * a - 7 * b + 2 := by omega
    have h81 : (9 * u) * (3 * (9 * u) - 9) + 2 * ((9 * v) * (3 * (9 * v) - 9)) =
        81 * (a * (3 * a - 1) + 2 * (b * (3 * b - 1))) := by rw [ha, hb]; ring
    linarith [h81, show (9 * u) * (3 * (9 * u) - 9) + 2 * ((9 * v) * (3 * (9 * v) - 9)) =
      81 * (u * (3 * u - 1) + 2 * (v * (3 * v - 1))) by ring]
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl

private lemma involF_invol (p : ℤ × ℤ) : involF (involF p) = p := by
  rcases p with ⟨a, b⟩
  by_cases h0 : (b - a) % 3 = 0
  · by_cases heq : a = b
    · simp only [involF, if_pos h0, if_pos heq]
    · set u := (4 * b - a) / 3; set v := (2 * a + b) / 3
      have h1 : involF (a, b) = (u, v) := by simp only [involF, if_pos h0, if_neg heq]; rfl
      rw [h1]
      have hv0 : (v - u) % 3 = 0 := by omega
      have hne : u ≠ v := by omega
      simp only [involF, if_pos hv0, if_neg hne]
      exact Prod.ext (by omega) (by omega)
  · by_cases h1 : (b - a) % 3 = 1
    · set u := (1 + a - 4 * b) / 3; set v := (1 - 2 * a - b) / 3
      have hi : involF (a, b) = (u, v) := by simp only [involF, if_neg h0, if_pos h1]; rfl
      rw [hi]
      have hv0 : ¬ (v - u) % 3 = 0 := by omega
      have hv1 : (v - u) % 3 = 1 := by omega
      simp only [involF, if_neg hv0, if_pos hv1]
      exact Prod.ext (by omega) (by omega)
    · by_cases h3a : (-4 * a - 2 * b + 1) % 9 = 0
      · set u := (-7 * a - 8 * b + 4) / 9; set v := (-4 * a + 7 * b + 1) / 9
        have hi : involF (a, b) = (u, v) := by simp only [involF, if_neg h0, if_neg h1, if_pos h3a]; rfl
        rw [hi]
        have hv0 : ¬ (v - u) % 3 = 0 := by omega
        have hv1 : ¬ (v - u) % 3 = 1 := by omega
        have hv3a : (-4 * u - 2 * v + 1) % 9 = 0 := by omega
        simp only [involF, if_neg hv0, if_neg hv1, if_pos hv3a]
        exact Prod.ext (by omega) (by omega)
      · by_cases h3b : (8 * b - 2 * a - 1) % 9 = 0
        · set u := (7 * a + 8 * b - 1) / 9; set v := (4 * a - 7 * b + 2) / 9
          have hi : involF (a, b) = (u, v) := by
            simp only [involF, if_neg h0, if_neg h1, if_neg h3a, if_pos h3b]; rfl
          rw [hi]
          have hv0 : ¬ (v - u) % 3 = 0 := by omega
          have hv1 : ¬ (v - u) % 3 = 1 := by omega
          have hv3a : ¬ (-4 * u - 2 * v + 1) % 9 = 0 := by omega
          have hv3b : (8 * v - 2 * u - 1) % 9 = 0 := by omega
          simp only [involF, if_neg hv0, if_neg hv1, if_neg hv3a, if_pos hv3b]
          exact Prod.ext (by omega) (by omega)
        · simp only [involF, if_neg h0, if_neg h1, if_neg h3a, if_neg h3b]

private lemma involF_fix_iff (p : ℤ × ℤ) : involF p = p ↔ isFixF p = true := by
  rcases p with ⟨a, b⟩
  simp only [isFixF, Bool.or_eq_true, decide_eq_true_eq]
  unfold involF; dsimp only
  split_ifs with h0 heq h1 h3a h3b
  · simp [heq]
  · simp only [Prod.mk.injEq]; constructor <;> omega
  · simp only [Prod.mk.injEq]; constructor <;> omega
  · simp only [Prod.mk.injEq]; constructor <;> omega
  · simp only [Prod.mk.injEq]; constructor <;> omega
  · simp only [true_iff]; right; omega

private lemma fixF2_div9 {a b : ℤ}
    (h1 : (b - a) % 3 = 2)
    (h2 : (-4 * a - 2 * b + 1) % 9 ≠ 0)
    (h3 : (8 * b - 2 * a - 1) % 9 ≠ 0) :
    (4 * b - a + 1) % 9 = 0 ∧ (2 - 2 * a - b) % 9 = 0 := by
  have hmod : (a + (b - a) / 3) % 3 = 0 ∨ (a + (b - a) / 3) % 3 = 1 ∨
      (a + (b - a) / 3) % 3 = 2 := by omega
  rcases hmod with h | h | h <;> omega

private lemma E_mul_inflate2_rec :
    E * inflate 2 E = inflate 3 E + PowerSeries.X * inflate 9 (E * inflate 2 E) := by
  apply PowerSeries.ext; intro n
  set B : Finset ℤ := Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)
  set S := (B ×ˢ B).filter (fun p => pentagonal p.1 + 2 * pentagonal p.2 = n)
  have hL : PowerSeries.coeff n (E * inflate 2 E) = (S.card : ZMod 2) :=
    coeff_mul_card E (inflate 2 E) n B B pentagonal (fun b => 2 * pentagonal b)
      (fun _ hm => coeff_E_card hm) (fun _ hm => coeff_inflate_E_card (by decide) hm)
  rw [hL, map_add, coeff_inflate_E_card (by decide) le_rfl]
  have hsplit : (S.card : ZMod 2) =
      ((S.filter fun p => isFixF p = true).card : ZMod 2) +
        ((S.filter fun p => ¬ isFixF p = true).card : ZMod 2) := by
    rw [← Nat.cast_add, Finset.card_filter_add_card_filter_not]
  have hpair : ((S.filter fun p => ¬ isFixF p = true).card : ZMod 2) = 0 := by
    rw [show ((S.filter fun p => ¬ isFixF p = true).card : ZMod 2) =
        ∑ _p ∈ S.filter (fun p => ¬ isFixF p = true), (1 : ZMod 2) by simp]
    refine Finset.sum_involution (fun p _ => involF p)
      (fun _ _ => by decide) ?_ ?_ (fun p _ => involF_invol p)
    · intro p hp _
      rw [Finset.mem_filter] at hp
      exact mt (involF_fix_iff p).mp hp.2
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      have hS := Finset.mem_filter.mp hp.1
      have hval : pentagonal (involF p).1 + 2 * pentagonal (involF p).2 = n :=
        (involF_preserves p).trans hS.2
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨pentagonal_mem_B (by omega), pentagonal_mem_B (by omega)⟩, hval⟩, ?_⟩
      intro hfix
      have hinv := (involF_fix_iff (involF p)).mpr hfix
      rw [involF_invol p] at hinv
      exact hp.2 ((involF_fix_iff p).mp hinv.symm)
  rw [hsplit, hpair, add_zero]
  set F1 := S.filter (fun p => p.1 = p.2)
  set F2 := S.filter (fun p => p.1 ≠ p.2 ∧ isFixF p = true)
  have hF : (S.filter fun p => isFixF p = true) = F1 ∪ F2 := by
    ext p; simp only [F1, F2, Finset.mem_union, Finset.mem_filter, isFixF, Bool.or_eq_true,
      decide_eq_true_eq]
    tauto
  have hdisj : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2
  rw [hF, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  have hF1 : F1.card = (B.filter (fun k => 3 * pentagonal k = n)).card := by
    refine Finset.card_nbij' (fun p => p.1) (fun k => (k, k)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [F1, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
      rcases hp with ⟨⟨⟨hB, _⟩, hsum⟩, heq⟩
      rw [← heq] at hsum
      exact ⟨hB, by omega⟩
    · intro k hk
      simp only [F1, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hk ⊢
      exact ⟨⟨⟨hk.1, hk.1⟩, by omega⟩, trivial⟩
    · intro p hp; simp only [F1, Finset.mem_coe, Finset.mem_filter] at hp; dsimp only; exact Prod.ext rfl hp.2
    · intro _ _; rfl
  rw [hF1]; congr 1
  rw [show PowerSeries.coeff n (PowerSeries.X * inflate 9 (E * inflate 2 E)) =
      if 1 ≤ n then PowerSeries.coeff (n - 1) (inflate 9 (E * inflate 2 E)) else 0 by
    simpa [pow_one] using PowerSeries.coeff_X_pow_mul' (inflate 9 (E * inflate 2 E)) 1 n]
  by_cases h9 : 1 ≤ n ∧ 9 ∣ (n - 1)
  · rw [if_pos h9.1, coeff_inflate, if_pos h9.2]
    set m := (n - 1) / 9
    have hnm : n = 9 * m + 1 := by
      have := Nat.mul_div_cancel' h9.2; omega
    set Bm : Finset ℤ := Finset.Icc (-(m : ℤ) - 1) ((m : ℤ) + 1)
    have hRm : PowerSeries.coeff m (E * inflate 2 E) =
        (((Bm ×ˢ Bm).filter (fun q => pentagonal q.1 + 2 * pentagonal q.2 = m)).card : ZMod 2) :=
      coeff_mul_card E (inflate 2 E) m Bm Bm pentagonal (fun b => 2 * pentagonal b)
        (fun _ hm => coeff_E_card hm) (fun _ hm => coeff_inflate_E_card (by decide) hm)
    rw [hRm]; congr 1
    refine Finset.card_nbij'
      (fun p => ((4 * p.2 - p.1 + 1) / 9, (2 - 2 * p.1 - p.2) / 9))
      (fun q => (1 - q.1 - 4 * q.2, 2 * q.1 - q.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [F2, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, isFixF,
        Bool.or_eq_true, decide_eq_true_eq] at hp ⊢
      rcases p with ⟨a, b⟩; dsimp only at hp ⊢
      have hcond : (b - a) % 3 = 2 ∧ (-4 * a - 2 * b + 1) % 9 ≠ 0 ∧ (8 * b - 2 * a - 1) % 9 ≠ 0 :=
        hp.2.2.resolve_left hp.2.1
      have ⟨hdiv1, hdiv2⟩ := fixF2_div9 hcond.1 hcond.2.1 hcond.2.2
      set a' := (4 * b - a + 1) / 9; set b' := (2 - 2 * a - b) / 9
      have ha : 9 * a' = 4 * b - a + 1 := by omega
      have hb : 9 * b' = 2 - 2 * a - b := by omega
      have hval : pentagonal a' + 2 * pentagonal b' = m := by
        have h1 := two_mul_natCast_pentagonal a'; have h2 := two_mul_natCast_pentagonal b'
        have h3 := two_mul_natCast_pentagonal a; have h4 := two_mul_natCast_pentagonal b
        have h81 : 9 * (9 * a' * (3 * (9 * a') - 9) + 2 * (9 * b' * (3 * (9 * b') - 9))) + 162 =
            81 * (a * (3 * a - 1) + 2 * (b * (3 * b - 1))) := by rw [ha, hb]; ring
        have h81' : 9 * (9 * a' * (3 * (9 * a') - 9) + 2 * (9 * b' * (3 * (9 * b') - 9))) =
            729 * (a' * (3 * a' - 1) + 2 * (b' * (3 * b' - 1))) := by ring
        omega
      exact ⟨⟨pentagonal_mem_B (by omega), pentagonal_mem_B (by omega)⟩, hval⟩
    · intro q hq
      simp only [F2, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, isFixF,
        Bool.or_eq_true, decide_eq_true_eq] at hq ⊢
      rcases q with ⟨a', b'⟩; dsimp only at hq ⊢
      have hval : pentagonal (1 - a' - 4 * b') + 2 * pentagonal (2 * a' - b') = n := by
        have h1 := two_mul_natCast_pentagonal (1 - a' - 4 * b')
        have h2 := two_mul_natCast_pentagonal (2 * a' - b')
        have h3 := two_mul_natCast_pentagonal a'; have h4 := two_mul_natCast_pentagonal b'
        have hid : (1 - a' - 4 * b') * (3 * (1 - a' - 4 * b') - 1) +
            2 * ((2 * a' - b') * (3 * (2 * a' - b') - 1)) =
            9 * (a' * (3 * a' - 1) + 2 * (b' * (3 * b' - 1))) + 2 := by ring
        omega
      refine ⟨⟨⟨pentagonal_mem_B (by omega), pentagonal_mem_B (by omega)⟩, hval⟩, by omega,
        Or.inr ⟨by omega, by omega, by omega⟩⟩
    · intro p hp
      simp only [F2, Finset.mem_coe, Finset.mem_filter, isFixF, Bool.or_eq_true,
        decide_eq_true_eq] at hp
      rcases p with ⟨a, b⟩; dsimp only at hp ⊢
      have hcond := hp.2.2.resolve_left hp.2.1
      have ⟨hdiv1, hdiv2⟩ := fixF2_div9 hcond.1 hcond.2.1 hcond.2.2
      exact Prod.ext (by omega) (by omega)
    · intro q _
      rcases q with ⟨a', b'⟩; dsimp only
      exact Prod.ext (by omega) (by omega)
  · have hR0 : (if 1 ≤ n then PowerSeries.coeff (n - 1) (inflate 9 (E * inflate 2 E)) else 0) = 0 := by
      split_ifs with h1
      · rw [coeff_inflate, if_neg (fun h => h9 ⟨h1, h⟩)]
      · rfl
    rw [hR0]
    have hemp : F2 = ∅ := by
      ext ⟨a, b⟩
      simp only [F2, S, Finset.mem_filter, Finset.notMem_empty, iff_false, isFixF,
        Bool.or_eq_true, decide_eq_true_eq]
      rintro ⟨⟨_, hval⟩, hne, hfix⟩
      have hcond := hfix.resolve_left hne
      have ⟨hdiv1, hdiv2⟩ := fixF2_div9 hcond.1 hcond.2.1 hcond.2.2
      set a' := (4 * b - a + 1) / 9; set b' := (2 - 2 * a - b) / 9
      have ha : 9 * a' = 4 * b - a + 1 := by omega
      have hb : 9 * b' = 2 - 2 * a - b := by omega
      have h1 := two_mul_natCast_pentagonal a'; have h2 := two_mul_natCast_pentagonal b'
      have h3 := two_mul_natCast_pentagonal a; have h4 := two_mul_natCast_pentagonal b
      have h81 : 9 * (9 * a' * (3 * (9 * a') - 9) + 2 * (9 * b' * (3 * (9 * b') - 9))) + 162 =
          81 * (a * (3 * a - 1) + 2 * (b * (3 * b - 1))) := by rw [ha, hb]; ring
      have h81' : 9 * (9 * a' * (3 * (9 * a') - 9) + 2 * (9 * b' * (3 * (9 * b') - 9))) =
          729 * (a' * (3 * a' - 1) + 2 * (b' * (3 * b' - 1))) := by ring
      exact h9 ⟨by omega, ⟨pentagonal a' + 2 * pentagonal b', by omega⟩⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero]

private lemma ψ_rec : ψ = inflate 3 E + PowerSeries.X * inflate 9 ψ := by
  apply PowerSeries.ext; intro n
  rw [map_add, coeff_inflate,
    show PowerSeries.coeff n (PowerSeries.X * inflate 9 ψ) =
      if 1 ≤ n then PowerSeries.coeff (n - 1) (inflate 9 ψ) else 0 by
      simpa [pow_one] using PowerSeries.coeff_X_pow_mul' (inflate 9 ψ) 1 n]
  simp only [ψ, PowerSeries.coeff_mk, coeff_inflate, coeff_E_eq_ite]
  by_cases h : ∃ j : ℕ, j * (j + 1) / 2 = n
  · obtain ⟨j, rfl⟩ := h
    rw [if_pos ⟨j, rfl⟩]
    have h2 := two_mul_tri j
    have hm3 : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
    rcases hm3 with r0 | r1 | r2
    · set k : ℤ := ((j / 3 : ℕ) : ℤ)
      have hkn : j * (j + 1) / 2 = 3 * pentagonal (-k) := by
        have h2z : 2 * ((j * (j + 1) / 2 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by
          exact_mod_cast h2
        have hp := two_mul_natCast_pentagonal_neg k
        have hj : (j : ℤ) = 3 * k := by omega
        have hid : (j : ℤ) * ((j : ℤ) + 1) = 3 * (k * (3 * k + 1)) := by rw [hj]; ring
        omega
      have hR0 : (if 1 ≤ j * (j + 1) / 2 then if 9 ∣ j * (j + 1) / 2 - 1 then
          if ∃ i : ℕ, i * (i + 1) / 2 = (j * (j + 1) / 2 - 1) / 9 then (1 : ZMod 2) else 0
          else 0 else 0) = 0 := by
        split_ifs with h1 h9 _
        · rcases h9 with ⟨q, hq⟩; omega
        · rfl
        · rfl
        · rfl
      rw [if_pos ⟨pentagonal (-k), hkn⟩, if_pos ⟨-k, by omega⟩, hR0, add_zero]
    · set k : ℕ := j / 3
      have hkn : j * (j + 1) / 2 = 9 * (k * (k + 1) / 2) + 1 := by
        have hk2 := two_mul_tri k
        have hj : j = 3 * k + 1 := by omega
        have hid : j * (j + 1) = 9 * (k * (k + 1)) + 2 := by rw [hj]; ring
        omega
      rw [if_neg (by rintro ⟨q, hq⟩; omega), zero_add, if_pos (by omega),
        if_pos ⟨k * (k + 1) / 2, by omega⟩, if_pos ⟨k, by omega⟩]
    · set k : ℤ := ((j / 3 + 1 : ℕ) : ℤ)
      have hkn : j * (j + 1) / 2 = 3 * pentagonal k := by
        have h2z : 2 * ((j * (j + 1) / 2 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by
          exact_mod_cast h2
        have hp := two_mul_natCast_pentagonal k
        have hj : (j : ℤ) = 3 * k - 1 := by omega
        have hid : (j : ℤ) * ((j : ℤ) + 1) = 3 * (k * (3 * k - 1)) := by rw [hj]; ring
        omega
      have hR0 : (if 1 ≤ j * (j + 1) / 2 then if 9 ∣ j * (j + 1) / 2 - 1 then
          if ∃ i : ℕ, i * (i + 1) / 2 = (j * (j + 1) / 2 - 1) / 9 then (1 : ZMod 2) else 0
          else 0 else 0) = 0 := by
        split_ifs with h1 h9 _
        · rcases h9 with ⟨q, hq⟩; omega
        · rfl
        · rfl
        · rfl
      rw [if_pos ⟨pentagonal k, hkn⟩, if_pos ⟨k, by omega⟩, hR0, add_zero]
  · rw [if_neg h]
    have h1 : (if 3 ∣ n then if ∃ k : ℤ, pentagonal k = n / 3 then (1 : ZMod 2) else 0 else 0) = 0 := by
      split_ifs with h3 hk
      · obtain ⟨k, hk⟩ := hk
        have hpn := two_mul_natCast_pentagonal k
        have hn3 : 3 * pentagonal k = n := by rw [hk, Nat.mul_div_cancel' h3]
        by_cases hpos : 0 < k
        · refine absurd ⟨(3 * k - 1).toNat, ?_⟩ h
          have ht : 2 * (((3 * k - 1).toNat * ((3 * k - 1).toNat + 1) / 2 : ℕ) : ℤ) =
              ((3 * k - 1).toNat : ℤ) * (((3 * k - 1).toNat : ℤ) + 1) := by
            exact_mod_cast two_mul_tri (3 * k - 1).toNat
          have hcast : ((3 * k - 1).toNat : ℤ) = 3 * k - 1 := by omega
          rw [hcast] at ht
          have hid : (3 * k - 1) * (3 * k - 1 + 1) = 3 * (k * (3 * k - 1)) := by ring
          omega
        · refine absurd ⟨(-3 * k).toNat, ?_⟩ h
          have ht : 2 * (((-3 * k).toNat * ((-3 * k).toNat + 1) / 2 : ℕ) : ℤ) =
              ((-3 * k).toNat : ℤ) * (((-3 * k).toNat : ℤ) + 1) := by
            exact_mod_cast two_mul_tri (-3 * k).toNat
          have hcast : ((-3 * k).toNat : ℤ) = -3 * k := by omega
          rw [hcast] at ht
          have hid : (-3 * k) * (-3 * k + 1) = 3 * (k * (3 * k - 1)) := by ring
          omega
      · rfl
      · rfl
    have h2 : (if 1 ≤ n then if 9 ∣ n - 1 then
        if ∃ j : ℕ, j * (j + 1) / 2 = (n - 1) / 9 then (1 : ZMod 2) else 0 else 0 else 0) = 0 := by
      split_ifs with hn h9 hj
      · obtain ⟨k, hk⟩ := hj
        refine absurd ⟨3 * k + 1, ?_⟩ h
        have ht1 := two_mul_tri (3 * k + 1); have ht2 := two_mul_tri k
        have hn9 : 9 * (k * (k + 1) / 2) = n - 1 := by rw [hk, Nat.mul_div_cancel' h9]
        have hid : (3 * k + 1) * (3 * k + 1 + 1) = 9 * (k * (k + 1)) + 2 := by ring
        omega
      · rfl
      · rfl
      · rfl
    rw [h1, h2, add_zero]

private lemma E_cube_eq_ψ : E ^ 3 = ψ := by
  have hcube : E ^ 3 = E * inflate 2 E := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one, sq_eq_inflate_two]
  rw [hcube]
  apply PowerSeries.ext; intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [E_mul_inflate2_rec, ψ_rec, map_add, map_add]
    congr 1
    simp only [show ∀ f : S2, PowerSeries.coeff n (PowerSeries.X * inflate 9 f) =
        if 1 ≤ n then PowerSeries.coeff (n - 1) (inflate 9 f) else 0 from
      fun f => by simpa [pow_one] using PowerSeries.coeff_X_pow_mul' (inflate 9 f) 1 n]
    split_ifs with hn
    · simp only [coeff_inflate]
      split_ifs with h9
      · exact ih ((n - 1) / 9) (by omega)
      · rfl
    · rfl

/-! ### Part 3: `evenPart (E * inflate 3 ψ) = E * inflate 4 E` and 3-step descent -/

private lemma mod4_of_even_sum (k j : ℤ) (h : (k * (3 * k - 1) + 3 * (j * (j + 1))) % 4 = 0) :
    (k + j + 1) % 4 = 0 ∨ (k - j) % 4 = 0 := by
  obtain ⟨rk, hrk⟩ : ∃ rk, rk = k % 4 := ⟨k % 4, rfl⟩
  obtain ⟨rj, hrj⟩ : ∃ rj, rj = j % 4 := ⟨j % 4, rfl⟩
  have heq : k * (3 * k - 1) + 3 * (j * (j + 1)) -
      (rk * (3 * rk - 1) + 3 * (rj * (rj + 1))) =
      4 * ((k / 4) * (12 * (k / 4) + 6 * rk - 1) +
        3 * (j / 4) * (4 * (j / 4) + 2 * rj + 1)) := by
    have hk : k = 4 * (k / 4) + rk := by omega
    have hj : j = 4 * (j / 4) + rj := by omega
    conv_lhs => rw [hk, hj]
    ring
  have hmod : (rk * (3 * rk - 1) + 3 * (rj * (rj + 1))) % 4 = 0 := by omega
  have hkr : rk = 0 ∨ rk = 1 ∨ rk = 2 ∨ rk = 3 := by omega
  have hjr : rj = 0 ∨ rj = 1 ∨ rj = 2 ∨ rj = 3 := by omega
  rcases hkr with rfl | rfl | rfl | rfl <;> rcases hjr with rfl | rfl | rfl | rfl <;> omega

private lemma evenPart_E_mul_inflate3_ψ : evenPart (E * inflate 3 ψ) = E * inflate 4 E := by
  apply PowerSeries.ext; intro n
  simp only [evenPart, PowerSeries.coeff_mk]
  set B2 := Finset.Icc (-((2 * n : ℕ) : ℤ) - 1) (((2 * n : ℕ) : ℤ) + 1)
  set B1 := Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)
  have hL : PowerSeries.coeff (2 * n) (E * inflate 3 ψ) =
      (((B2 ×ˢ Finset.range (2 * n + 1)).filter
        (fun p => pentagonal p.1 + 3 * (p.2 * (p.2 + 1) / 2) = 2 * n)).card : ZMod 2) :=
    coeff_mul_card E (inflate 3 ψ) (2 * n) B2 (Finset.range (2 * n + 1))
      pentagonal (fun j => 3 * (j * (j + 1) / 2))
      (fun _ hm => coeff_E_card hm) (fun _ hm => coeff_inflate_ψ_card (by decide) hm)
  have hR : PowerSeries.coeff n (E * inflate 4 E) =
      (((B1 ×ˢ B1).filter (fun p => pentagonal p.1 + 4 * pentagonal p.2 = n)).card : ZMod 2) :=
    coeff_mul_card E (inflate 4 E) n B1 B1 pentagonal (fun b => 4 * pentagonal b)
      (fun _ hm => coeff_E_card hm) (fun _ hm => coeff_inflate_E_card (by decide) hm)
  rw [hL, hR]; congr 1; symm
  refine Finset.card_nbij'
    (fun p => (2 * p.2 - p.1,
      if 0 < 2 * p.2 + p.1 then (2 * p.2 + p.1 - 1).toNat else (-(2 * p.2 + p.1)).toNat))
    (fun q => if (q.1 + (q.2 : ℤ) + 1) % 4 = 0
      then (((q.2 : ℤ) + 1 - q.1) / 2, (q.1 + (q.2 : ℤ) + 1) / 4)
      else ((-(q.2 : ℤ) - q.1) / 2, (q.1 - (q.2 : ℤ)) / 4)) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    set k := 2 * b - a
    set j := if 0 < 2 * b + a then (2 * b + a - 1).toNat else (-(2 * b + a)).toNat
    have hval : pentagonal k + 3 * (j * (j + 1) / 2) = 2 * n := by
      have ha := two_mul_natCast_pentagonal a; have hb := two_mul_natCast_pentagonal b
      have hk := two_mul_natCast_pentagonal k
      have hj : 2 * ((j * (j + 1) / 2 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by
        exact_mod_cast two_mul_tri j
      by_cases hpos : 0 < 2 * b + a
      · have hjz : (j : ℤ) = 2 * b + a - 1 := by simp only [j, if_pos hpos]; omega
        have hid : k * (3 * k - 1) + 3 * ((j : ℤ) * ((j : ℤ) + 1)) =
            2 * (a * (3 * a - 1) + 4 * (b * (3 * b - 1))) := by rw [hjz]; dsimp only [k]; ring
        omega
      · have hjz : (j : ℤ) = -(2 * b + a) := by simp only [j, if_neg hpos]; omega
        have hid : k * (3 * k - 1) + 3 * ((j : ℤ) * ((j : ℤ) + 1)) =
            2 * (a * (3 * a - 1) + 4 * (b * (3 * b - 1))) := by rw [hjz]; dsimp only [k]; ring
        omega
    have hjle : j < 2 * n + 1 := Nat.lt_succ_of_le (le_of_tri_le (by omega))
    exact ⟨⟨pentagonal_mem_B (by omega), hjle⟩, hval⟩
  · intro ⟨k, j⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
    have hk := two_mul_natCast_pentagonal k
    have hj : 2 * ((j * (j + 1) / 2 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by
      exact_mod_cast two_mul_tri j
    have hmod4 := mod4_of_even_sum k (j : ℤ) (by omega)
    by_cases h1 : (k + (j : ℤ) + 1) % 4 = 0
    · rw [if_pos h1]; dsimp only
      set a := ((j : ℤ) + 1 - k) / 2; set b := (k + (j : ℤ) + 1) / 4
      have h2a : 2 * a = (j : ℤ) + 1 - k := by omega
      have h4b : 4 * b = k + (j : ℤ) + 1 := by omega
      have ha := two_mul_natCast_pentagonal a; have hb := two_mul_natCast_pentagonal b
      have hid : 2 * ((2 * a) * (3 * (2 * a) - 2) + (4 * b) * (3 * (4 * b) - 4)) =
          4 * (k * (3 * k - 1) + 3 * ((j : ℤ) * ((j : ℤ) + 1))) := by rw [h2a, h4b]; ring
      have hid' : 2 * ((2 * a) * (3 * (2 * a) - 2) + (4 * b) * (3 * (4 * b) - 4)) =
          8 * (a * (3 * a - 1) + 4 * (b * (3 * b - 1))) := by ring
      have hval : pentagonal a + 4 * pentagonal b = n := by omega
      exact ⟨⟨pentagonal_mem_B (by omega), pentagonal_mem_B (by omega)⟩, hval⟩
    · rw [if_neg h1]; dsimp only
      have h2 : (k - (j : ℤ)) % 4 = 0 := hmod4.resolve_left h1
      set a := (-(j : ℤ) - k) / 2; set b := (k - (j : ℤ)) / 4
      have h2a : 2 * a = -(j : ℤ) - k := by omega
      have h4b : 4 * b = k - (j : ℤ) := by omega
      have ha := two_mul_natCast_pentagonal a; have hb := two_mul_natCast_pentagonal b
      have hid : 2 * ((2 * a) * (3 * (2 * a) - 2) + (4 * b) * (3 * (4 * b) - 4)) =
          4 * (k * (3 * k - 1) + 3 * ((j : ℤ) * ((j : ℤ) + 1))) := by rw [h2a, h4b]; ring
      have hid' : 2 * ((2 * a) * (3 * (2 * a) - 2) + (4 * b) * (3 * (4 * b) - 4)) =
          8 * (a * (3 * a - 1) + 4 * (b * (3 * b - 1))) := by ring
      have hval : pentagonal a + 4 * pentagonal b = n := by omega
      exact ⟨⟨pentagonal_mem_B (by omega), pentagonal_mem_B (by omega)⟩, hval⟩
  · intro ⟨a, b⟩ _
    dsimp only
    by_cases hpos : 0 < 2 * b + a
    · rw [if_pos hpos, if_pos (by omega)]
      exact Prod.ext (by omega) (by omega)
    · rw [if_neg hpos, if_neg (by omega)]
      exact Prod.ext (by omega) (by omega)
  · intro ⟨k, j⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter] at hq
    dsimp only at hq ⊢
    have hk := two_mul_natCast_pentagonal k
    have hj : 2 * ((j * (j + 1) / 2 : ℕ) : ℤ) = (j : ℤ) * ((j : ℤ) + 1) := by
      exact_mod_cast two_mul_tri j
    have hmod4 := mod4_of_even_sum k (j : ℤ) (by omega)
    by_cases h1 : (k + (j : ℤ) + 1) % 4 = 0
    · rw [if_pos h1]; dsimp only
      have hpos : 0 < 2 * ((k + (j : ℤ) + 1) / 4) + ((j : ℤ) + 1 - k) / 2 := by omega
      rw [if_pos hpos]; exact Prod.ext (by omega) (by omega)
    · rw [if_neg h1]; dsimp only
      have h2 : (k - (j : ℤ)) % 4 = 0 := hmod4.resolve_left h1
      have hnpos : ¬ 0 < 2 * ((k - (j : ℤ)) / 4) + (-(j : ℤ) - k) / 2 := by omega
      rw [if_neg hnpos]; exact Prod.ext (by omega) (by omega)

private lemma ψ_mul_odd3_A : ψ * oddPart (oddPart (oddPart A)) = inflate 24 E := by
  have hE3ψ : ψ * A = inflate 3 E := by rw [← E_cube_eq_ψ]; exact E_cube_mul_A
  have hQ : evenPart (inflate 3 E * inflate 9 ψ) = inflate 3 E * inflate 12 E := by
    rw [← inflate_inflate (by decide : 0 < 3) (by decide : 0 < 3) ψ,
      ← inflate_mul (by decide : 0 < 3), evenPart_inflate_three, evenPart_E_mul_inflate3_ψ,
      inflate_mul (by decide : 0 < 3), inflate_inflate (by decide : 0 < 3) (by decide : 0 < 4)]
  have hstep1 : ψ * oddPart A = inflate 3 E * inflate 12 E := by
    have hmul : inflate 2 ψ * A = inflate 3 E * inflate 3 E + PowerSeries.X * (inflate 3 E * inflate 9 ψ) := by
      calc inflate 2 ψ * A = ψ * (ψ * A) := by rw [← sq_eq_inflate_two, sq, mul_assoc]
        _ = (inflate 3 E + PowerSeries.X * inflate 9 ψ) * inflate 3 E := by rw [hE3ψ, ← ψ_rec]
        _ = _ := by ring
    have heven : inflate 3 E * inflate 3 E = inflate 2 (inflate 3 E) := by
      rw [← sq, sq_eq_inflate_two]
    have h := congrArg oddPart hmul
    rw [oddPart_inflate_two_mul, heven, oddPart_add, oddPart_inflate_two, zero_add,
      oddPart_X_mul, hQ] at h
    exact h
  have hstep2 : ψ * oddPart (oddPart A) = inflate 3 E * inflate 6 ψ := by
    have hmul : inflate 2 ψ * oddPart A =
        inflate 2 (inflate 3 E * inflate 6 E) +
          inflate 2 (inflate 6 E) * (PowerSeries.X * (inflate 3 E * inflate 9 ψ)) := by
      have h12 : inflate 12 E = inflate 2 (inflate 6 E) :=
        (inflate_inflate (by decide : 0 < 2) (by decide : 0 < 6) E).symm
      have h3sq : inflate 3 E * inflate 3 E = inflate 2 (inflate 3 E) := by
        rw [← sq, sq_eq_inflate_two]
      calc inflate 2 ψ * oddPart A = ψ * (ψ * oddPart A) := by rw [← sq_eq_inflate_two, sq, mul_assoc]
        _ = (inflate 3 E + PowerSeries.X * inflate 9 ψ) * (inflate 3 E * inflate 12 E) := by
              rw [hstep1, ← ψ_rec]
        _ = (inflate 3 E * inflate 3 E) * inflate 12 E +
              inflate 12 E * (PowerSeries.X * (inflate 3 E * inflate 9 ψ)) := by ring
        _ = _ := by rw [h3sq, h12, ← inflate_mul (by decide : 0 < 2)]
    have h := congrArg oddPart hmul
    rw [oddPart_inflate_two_mul, oddPart_add, oddPart_inflate_two, zero_add,
      oddPart_inflate_two_mul, oddPart_X_mul, hQ] at h
    have h6ψ : inflate 6 E * inflate 12 E = inflate 6 ψ := by
      rw [← E_cube_eq_ψ, show E ^ 3 = E * E ^ 2 by ring, sq_eq_inflate_two,
        inflate_mul (by decide : 0 < 6), inflate_inflate (by decide : 0 < 6) (by decide : 0 < 2)]
    rw [h, ← h6ψ]; ring
  have hmul : inflate 2 ψ * oddPart (oddPart A) =
      inflate 2 (inflate 3 E * inflate 3 ψ) +
        inflate 2 (inflate 3 ψ) * (PowerSeries.X * (inflate 3 E * inflate 9 ψ)) := by
    have h6 : inflate 6 ψ = inflate 2 (inflate 3 ψ) :=
      (inflate_inflate (by decide : 0 < 2) (by decide : 0 < 3) ψ).symm
    have h3sq : inflate 3 E * inflate 3 E = inflate 2 (inflate 3 E) := by
      rw [← sq, sq_eq_inflate_two]
    calc inflate 2 ψ * oddPart (oddPart A)
        = ψ * (ψ * oddPart (oddPart A)) := by rw [← sq_eq_inflate_two, sq, mul_assoc]
      _ = (inflate 3 E + PowerSeries.X * inflate 9 ψ) * (inflate 3 E * inflate 6 ψ) := by
            rw [hstep2, ← ψ_rec]
      _ = (inflate 3 E * inflate 3 E) * inflate 6 ψ +
            inflate 6 ψ * (PowerSeries.X * (inflate 3 E * inflate 9 ψ)) := by ring
      _ = _ := by rw [h3sq, h6, ← inflate_mul (by decide : 0 < 2)]
  have h := congrArg oddPart hmul
  rw [oddPart_inflate_two_mul, oddPart_add, oddPart_inflate_two, zero_add,
    oddPart_inflate_two_mul, oddPart_X_mul, hQ] at h
  rw [h]
  have hE4 : inflate 3 ψ * inflate 3 E = inflate 12 E := by
    rw [← inflate_mul (by decide : 0 < 3), ← E_cube_eq_ψ,
      show E ^ 3 * E = (E ^ 2) ^ 2 by ring, sq_eq_inflate_two, sq_eq_inflate_two,
      inflate_inflate (by decide : 0 < 2) (by decide : 0 < 2),
      inflate_inflate (by decide : 0 < 3) (by decide : 0 < 4)]
  calc inflate 3 ψ * (inflate 3 E * inflate 12 E)
      = (inflate 3 ψ * inflate 3 E) * inflate 12 E := by ring
    _ = inflate 12 E * inflate 12 E := by rw [hE4]
    _ = inflate 24 E := by
        rw [← sq, sq_eq_inflate_two, inflate_inflate (by decide : 0 < 2) (by decide : 0 < 12)]

end OMA.R_arxiv_2004_06204_R3_H1_Proof

open scoped Classical in
open Finset OMA.S_arxiv_2004_06204 OMA.R_arxiv_2004_06204_R3_H1_Proof in
theorem OMA.solution : OMA.R_arxiv_2004_06204_R3.H1 := by
  intro n
  have hcoeff := congrArg (PowerSeries.coeff n) ψ_mul_odd3_A
  have hodd3 : ∀ m, PowerSeries.coeff m (oddPart (oddPart (oddPart A))) = (a (8 * m + 7) : ZMod 2) := by
    intro m
    simp only [oddPart, A, PowerSeries.coeff_mk]
    congr 2; ring
  have hL : PowerSeries.coeff n (ψ * oddPart (oddPart (oddPart A))) =
      ∑ j ∈ range (n + 1), if j * (j + 1) / 2 ≤ n then (a (8 * (n - j * (j + 1) / 2) + 7) : ZMod 2) else 0 := by
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i ψ * PowerSeries.coeff j (oddPart (oddPart (oddPart A))))]
    simp_rw [hodd3, ψ, PowerSeries.coeff_mk]
    have hfil : ∑ k ∈ range (n + 1),
        (if ∃ j : ℕ, j * (j + 1) / 2 = k then (1 : ZMod 2) else 0) * (a (8 * (n - k) + 7) : ZMod 2) =
        ∑ k ∈ (range (n + 1)).filter (fun k => ∃ j : ℕ, j * (j + 1) / 2 = k),
          (a (8 * (n - k) + 7) : ZMod 2) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    rw [hfil, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun j _ => j * (j + 1) / 2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨by omega, ⟨j, rfl⟩⟩
    · intro j₁ _ j₂ _ heq; exact tri_injective heq
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨j, rfl⟩ := hk.2
      have hjle : j ≤ n := le_of_tri_le (by omega)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, rfl⟩
  have hR : PowerSeries.coeff n (inflate 24 E) =
      (((range (n + 1)).filter (fun j => n = 12 * j * (3 * j - 1) ∨ n = 12 * j * (3 * j + 1))).card : ZMod 2) := by
    rw [coeff_inflate, coeff_E_eq_ite]
    have hnat : ∀ j : ℕ, 24 * pentagonal (j : ℤ) = 12 * j * (3 * j - 1) ∧
        24 * pentagonal (-(j : ℤ)) = 12 * j * (3 * j + 1) := by
      intro j
      have h1 := two_mul_natCast_pentagonal (j : ℤ)
      have h2 := two_mul_natCast_pentagonal_neg (j : ℤ)
      cases j with
      | zero => simp [pentagonal]
      | succ j =>
        have hsub : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
        rw [hsub]
        constructor
        · have hid : 12 * (2 * (pentagonal ((j + 1 : ℕ) : ℤ) : ℤ)) =
              ((12 * (j + 1) * (3 * j + 2) : ℕ) : ℤ) := by
            rw [h1]; push_cast; ring
          omega
        · have hid : 12 * (2 * (pentagonal (-((j + 1 : ℕ) : ℤ)) : ℤ)) =
              ((12 * (j + 1) * (3 * (j + 1) + 1) : ℕ) : ℤ) := by
            rw [h2]; push_cast; ring
          omega
    by_cases hex : ∃ k : ℤ, 24 * pentagonal k = n
    · obtain ⟨k, hk⟩ := hex
      rw [if_pos ⟨pentagonal k, hk.symm⟩, if_pos ⟨k, by omega⟩]
      have hsing : (range (n + 1)).filter
          (fun j => n = 12 * j * (3 * j - 1) ∨ n = 12 * j * (3 * j + 1)) = {k.natAbs} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hj | hj⟩
          · have heq : pentagonal (j : ℤ) = pentagonal k := by
              have := (hnat j).1; omega
            have hjk := pentagonal_injective heq
            omega
          · have heq : pentagonal (-(j : ℤ)) = pentagonal k := by
              have := (hnat j).2; omega
            have hjk := pentagonal_injective heq
            omega
        · rintro rfl
          have hkj : (k.natAbs : ℤ) = k ∨ -(k.natAbs : ℤ) = k := by omega
          have hle : k.natAbs ≤ n := by
            have h2 := two_mul_natCast_pentagonal k
            have hkz : 24 * (pentagonal k : ℤ) = (n : ℤ) := by exact_mod_cast hk
            have hle_z : (k.natAbs : ℤ) ≤ (n : ℤ) := by
              rcases hkj with h | h
              · by_cases hk0 : k = 0
                · omega
                · have hk1 : 1 ≤ k := by omega
                  nlinarith
              · have hk0 : k ≤ 0 := by omega
                nlinarith
            exact_mod_cast hle_z
          refine ⟨by omega, ?_⟩
          rcases hkj with h | h
          · left; rw [← (hnat k.natAbs).1, h, hk]
          · right; rw [← (hnat k.natAbs).2, h, hk]
      rw [hsing, Finset.card_singleton, Nat.cast_one]
    · have hl0 : (if 24 ∣ n then if ∃ k : ℤ, pentagonal k = n / 24 then (1 : ZMod 2) else 0 else 0) = 0 := by
        split_ifs with h24 hexk
        · obtain ⟨k, hk⟩ := hexk
          exact absurd ⟨k, by rw [hk, Nat.mul_div_cancel' h24]⟩ hex
        · rfl
        · rfl
      rw [hl0]
      have hemp : (range (n + 1)).filter
          (fun j => n = 12 * j * (3 * j - 1) ∨ n = 12 * j * (3 * j + 1)) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨_, hj | hj⟩
        · exact hex ⟨(j : ℤ), by rw [(hnat j).1, hj]⟩
        · exact hex ⟨-(j : ℤ), by rw [(hnat j).2, hj]⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  rw [← hL, ← hR]
  exact hcoeff
