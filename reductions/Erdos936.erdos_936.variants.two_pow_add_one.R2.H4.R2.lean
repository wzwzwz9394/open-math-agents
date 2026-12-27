import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

-- Credit: @PythonProgrammer77

/-! Fermat numbers F3 through F10 have known prime factors occurring exactly
once. Odd-power lifting forces the corresponding primes to divide the odd
parts of exceptional exponents. The factor table is classical, as recorded
in MathWorld, Fermat Number. The large primes below have Lucas certificates.
The final count uses positive multiples, so its bound holds for every X. -/

namespace Erdos936FermatSieve

open scoped Classical

private lemma prime_274177 : Nat.Prime 274177 := by
  apply lucas_primality 274177 (5 : ZMod 274177)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro q hq hd
  rw [show 274177 - 1 = (2^8 * 3^2 * 7 * 17 : ℕ) by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with (((h | h) | h) | h)
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num1))).mp (hq.dvd_of_dvd_pow h)
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num1))).mp (hq.dvd_of_dvd_pow h)
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 17 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide

private lemma prime_1896229 : Nat.Prime 1896229 := by
  apply lucas_primality 1896229 (2 : ZMod 1896229)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro q hq hd
  rw [show 1896229 - 1 = (2^2 * 3^2 * 52673 : ℕ) by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with ((h | h) | h)
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num1))).mp (hq.dvd_of_dvd_pow h)
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num1))).mp (hq.dvd_of_dvd_pow h)
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 52673 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide

private lemma prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas_primality 18533742247 (6 : ZMod 18533742247)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro q hq hd
  rw [show 18533742247 - 1 = (2 * 3^3 * 181 * 1896229 : ℕ) by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with (((h | h) | h) | h)
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3 from (by norm_num1))).mp (hq.dvd_of_dvd_pow h)
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 181 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 1896229 from prime_1896229)).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide

private lemma prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas_primality 116503103764643 (2 : ZMod 116503103764643)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro q hq hd
  rw [show 116503103764643 - 1 = (2 * 7 * 449 * 18533742247 : ℕ) by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with (((h | h) | h) | h)
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 7 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 449 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 18533742247 from prime_18533742247)).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide

private lemma prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas_primality 59649589127497217 (3 : ZMod 59649589127497217)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro q hq hd
  rw [show 59649589127497217 - 1 = (2^9 * 116503103764643 : ℕ) by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with (h | h)
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num1))).mp (hq.dvd_of_dvd_pow h)
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 116503103764643 from prime_116503103764643)).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide

private lemma prime_3853149761 : Nat.Prime 3853149761 := by
  apply lucas_primality 3853149761 (6 : ZMod 3853149761)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro q hq hd
  rw [show 3853149761 - 1 = (2^6 * 5 * 719 * 16747 : ℕ) by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with (((h | h) | h) | h)
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num1))).mp (hq.dvd_of_dvd_pow h)
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 5 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 719 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 16747 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide

private lemma prime_1238926361552897 : Nat.Prime 1238926361552897 := by
  apply lucas_primality 1238926361552897 (3 : ZMod 1238926361552897)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro q hq hd
  rw [show 1238926361552897 - 1 = (2^11 * 157 * 3853149761 : ℕ) by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with ((h | h) | h)
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num1))).mp (hq.dvd_of_dvd_pow h)
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 157 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 3853149761 from prime_3853149761)).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide

private lemma prime_2424833 : Nat.Prime 2424833 := by
  apply lucas_primality 2424833 (3 : ZMod 2424833)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro q hq hd
  rw [show 2424833 - 1 = (2^16 * 37 : ℕ) by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with (h | h)
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num1))).mp (hq.dvd_of_dvd_pow h)
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 37 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide

private lemma prime_45592577 : Nat.Prime 45592577 := by
  apply lucas_primality 45592577 (3 : ZMod 45592577)
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  intro q hq hd
  rw [show 45592577 - 1 = (2^12 * 11131 : ℕ) by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with (h | h)
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 2 from (by norm_num1))).mp (hq.dvd_of_dvd_pow h)
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hq (show Nat.Prime 11131 from (by norm_num1))).mp h
    subst q
    norm_num only [Nat.reduceSub, Nat.reduceDiv]
    reduce_mod_char <;> decide


/-! The odd-power lifting step follows the merged parent reduction of
@thegeomain. We apply it to the odd part of m on eight additional layers. -/
private lemma forced {p d m : ℕ} (hp : p.Prime) (hpo : Odd p)
    (hd : d ∣ m) (ho : Odd (m/d)) (h1 : p ∣ 2^(8*d)+1)
    (h2 : ¬ p^2 ∣ 2^(8*d)+1) (hpow : (2^(8*m)+1 : ℕ).Powerful) : p ∣ m := by
  let _ : Fact p.Prime := ⟨hp⟩
  have prod : (8*d)*(m/d) = 8*m := by rw [Nat.mul_assoc, Nat.mul_div_cancel' hd]
  by_contra hpm
  have hq : ¬ p ∣ m/d := fun h => hpm ((Nat.mul_div_cancel' hd) ▸ dvd_mul_of_dvd_right h d)
  have hx : ¬ p ∣ 2^(8*d) := fun h => hp.not_dvd_one (by simpa using Nat.dvd_sub h1 h)
  have val := padicValNat.pow_add_pow (p := p) (x := 2^(8*d)) (y := 1) hpo h1 hx ho
  simp only [one_pow, ← pow_mul, prod, padicValNat.eq_zero_of_not_dvd hq, add_zero] at val
  have factor : 2^(8*d)+1 ∣ 2^(8*m)+1 := by
    simpa only [one_pow, ← pow_mul, prod] using ho.nat_add_dvd_pow_add_pow (2^(8*d)) 1
  have sq := hpow p (hp.mem_primeFactors (h1.trans factor) (Nat.succ_ne_zero _))
  apply h2
  apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.succ_ne_zero _)).mpr
  calc
    2 ≤ padicValNat p (2^(8*m)+1) :=
      (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.succ_ne_zero _)).mp sq
    _ = padicValNat p (2^(8*d)+1) := val

theorem exponent_cover : ∀ m : ℕ, (2^(8*m)+1 : ℕ).Powerful →
    ∃ d ∈ ({256, 257, 65537, 641, 274177, 59649589127497217, 1238926361552897, 2424833, 45592577} : Finset ℕ), d ∣ m := by
  intro m hpow
  by_cases h256 : 256 ∣ m
  · exact ⟨256, by decide, h256⟩
  by_cases h128 : 128 ∣ m
  · refine ⟨45592577, by decide, forced (d := 128) prime_45592577 (by decide) h128 ?_ (by decide +kernel) (by decide +kernel) hpow⟩
    exact Nat.odd_iff.mpr (by omega)
  by_cases h64 : 64 ∣ m
  · refine ⟨2424833, by decide, forced (d := 64) prime_2424833 (by decide) h64 ?_ (by decide +kernel) (by decide +kernel) hpow⟩
    exact Nat.odd_iff.mpr (by omega)
  by_cases h32 : 32 ∣ m
  · refine ⟨1238926361552897, by decide, forced (d := 32) prime_1238926361552897 (by decide) h32 ?_ (by decide +kernel) (by decide +kernel) hpow⟩
    exact Nat.odd_iff.mpr (by omega)
  by_cases h16 : 16 ∣ m
  · refine ⟨59649589127497217, by decide, forced (d := 16) prime_59649589127497217 (by decide) h16 ?_ (by decide +kernel) (by decide +kernel) hpow⟩
    exact Nat.odd_iff.mpr (by omega)
  by_cases h8 : 8 ∣ m
  · refine ⟨274177, by decide, forced (d := 8) prime_274177 (by decide) h8 ?_ (by decide +kernel) (by decide +kernel) hpow⟩
    exact Nat.odd_iff.mpr (by omega)
  by_cases h4 : 4 ∣ m
  · refine ⟨641, by decide, forced (d := 4) (by norm_num1) (by decide) h4 ?_ (by decide +kernel) (by decide +kernel) hpow⟩
    exact Nat.odd_iff.mpr (by omega)
  by_cases h2 : 2 ∣ m
  · refine ⟨65537, by decide, forced (d := 2) (by norm_num1) (by decide) h2 ?_ (by decide +kernel) (by decide +kernel) hpow⟩
    exact Nat.odd_iff.mpr (by omega)
  refine ⟨257, by decide, forced (d := 1) (by norm_num1) (by decide) (one_dvd _) ?_ (by decide +kernel) (by decide +kernel) hpow⟩
  exact Nat.odd_iff.mpr (by omega)

/-- The explicit covering progressions together contain at most one percent
of every positive initial interval, even if all overlaps are counted. -/
theorem progression_count (X : ℕ) :
    100 * ((Finset.Ioc 0 X).filter (fun m => ∃ d ∈ ({256, 257, 65537, 641, 274177, 59649589127497217, 1238926361552897, 2424833, 45592577} : Finset ℕ), d ∣ m)).card ≤ X := by
  classical
  let S (d : ℕ) := (Finset.Ioc 0 X).filter (fun m => d ∣ m)
  have hs : ((Finset.Ioc 0 X).filter (fun m => ∃ d ∈ ({256, 257, 65537, 641, 274177, 59649589127497217, 1238926361552897, 2424833, 45592577} : Finset ℕ), d ∣ m)) ⊆ ({256, 257, 65537, 641, 274177, 59649589127497217, 1238926361552897, 2424833, 45592577} : Finset ℕ).biUnion S := by
    intro m hm
    obtain ⟨hm, d, hd, hdm⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hm, hdm⟩⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  have cardS (d : ℕ) : (S d).card = X/d := Nat.Ioc_filter_dvd_card_eq_div X d
  simp_rw [cardS] at hc
  apply (Nat.mul_le_mul_left 100 hc).trans
  norm_num [Finset.sum_insert]
  linarith only [Nat.div_mul_le_self X 256, Nat.div_mul_le_self X 257,
    Nat.div_mul_le_self X 65537, Nat.div_mul_le_self X 641, Nat.div_mul_le_self X 274177,
    Nat.div_mul_le_self X 59649589127497217, Nat.div_mul_le_self X 1238926361552897,
    Nat.div_mul_le_self X 2424833, Nat.div_mul_le_self X 45592577, Nat.zero_le X]

/-- For at most one percent of the positive m up to X can 2^(8m)+1 be powerful. -/
theorem powerful_count (X : ℕ) :
    100 * ((Finset.Ioc 0 X).filter (fun m => (2^(8*m)+1 : ℕ).Powerful)).card ≤ X := by
  apply le_trans _ (progression_count X)
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hm, hpow⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hm, exponent_cover m hpow⟩

end Erdos936FermatSieve

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R2
open Filter

/-- Exponents from the first remaining two-adic layer and all its multiples. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, 2048 ∣ n → ¬ (2^n+1 : ℕ).Powerful

/-- Exponents surviving the eight simple Fermat factors. -/
def H2 : Prop := ∀ d ∈ ({257, 65537, 641, 274177, 59649589127497217, 1238926361552897, 2424833, 45592577} : Finset ℕ), ∀ᶠ n : ℕ in atTop, 8*d ∣ n → ¬ (2^n+1 : ℕ).Powerful

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2.H4 := by
  intro even_layer odd_layers
  filter_upwards [even_layer, (eventually_all_finset ({257, 65537, 641, 274177, 59649589127497217, 1238926361552897, 2424833, 45592577} : Finset ℕ)).mpr odd_layers] with n he ho
  rintro ⟨m, rfl⟩ hpow
  obtain ⟨d, hd, hm⟩ := Erdos936FermatSieve.exponent_cover m hpow
  rcases Finset.mem_insert.mp hd with rfl | h
  · exact he (Nat.mul_dvd_mul_left 8 hm) hpow
  · exact ho d h (Nat.mul_dvd_mul_left 8 hm) hpow

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H4_R2
