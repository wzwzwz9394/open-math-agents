import OMAReductions.R_Erdos687_erdos_687_parts_iii_R3
import Mathlib

/-!
# A collision criterion for the large-prime part of the primorial sieve

First sieve up to the square root. In a covering, assigning each survivor to one
of its remaining prime divisors gives disjoint sets, each in a single residue class.
The mass of the large primes is strictly below one, even with Chebyshev's constant:
log 4 times log 2 is less than one. Abel summation proves the needed strict bound.

A cover must therefore have more than N² weighted ordered pairs of *distinct*
survivors in common classes, where N counts the survivors. The bound persists
when each summand is capped at twice N times its class size. This limits the
effect of sparse exceptional primes in the remaining packing problem.
-/

-- Credit: @kumagi

namespace OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R3

open Filter Finset Real MeasureTheory

/-- The lower-bound sieve problem at level √x. The block has length at least
(√x)^(2+2ε), and only a linear number of survivors is required. -/
def H1 : Prop := ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
  let y := ⌈(x : ℝ) ^ (1 + ε)⌉₊
  ∀ b : ℕ, y ^ 3 < b ^ 2 → 2 * b + y < primorial x →
    200 * x < ((Icc 1 y).filter fun m => (b + m).Coprime (primorial x.sqrt)).card

/-- Capped pair count for a packing of congruence classes on the sifted set.
There is no requirement that the packing exhaust the set or that the classes
correspond to any prescribed shift modulo the large primes. -/
def H2 : Prop := ∀ ε > (0 : ℝ), ∀ᶠ x : ℕ in atTop,
  let y := ⌈(x : ℝ) ^ (1 + ε)⌉₊
  let P := (Ioc x.sqrt x).filter Nat.Prime
  ∀ b : ℕ, y ^ 3 < b ^ 2 → 2 * b + y < primorial x →
    let S := (Icc 1 y).filter fun m => (b + m).Coprime (primorial x.sqrt)
    200 * x < S.card →
    ∀ C : ℕ → Finset ℕ, (∀ p ∈ P, C p ⊆ S) →
      (∀ p ∈ P, ∀ m ∈ C p, ∀ n ∈ C p, m ≡ n [MOD p]) →
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (C p) (C q)) →
      ∑ p ∈ P, min (p * (C p).card * ((C p).card - 1))
        (2 * S.card * (C p).card) ≤ S.card ^ 2

theorem pi_bound :
    ∀ᶠ t : ℝ in atTop, (⌊t⌋₊.primeCounting : ℝ) ≤ (7/5) * t / log t := by
  filter_upwards [Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1/100),
    eventually_gt_atTop 1] with t ht ht1
  have c : log 4 + 1/100 ≤ (7/5 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  exact ht.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right c (by linarith)) (log_pos ht1).le)

private theorem reciprocal_interval {x : ℝ} (hx : 1 < √x) (hl : 140 ≤ log x)
    (hp : ∀ t ≥ √x, (⌊t⌋₊.primeCounting : ℝ) ≤ (7/5) * t / log t) :
    (∑ p ∈ (Ioc ⌊√x⌋₊ ⌊x⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) ≤ 99/100 := by
  have xpos : 0 < x := sqrt_pos.mp (by linarith)
  have le : √x ≤ x := by nlinarith [sq_sqrt xpos.le]
  let c : ℕ → ℝ := fun n => if n.Prime then 1 else 0
  have count (t : ℝ) : ∑ n ∈ Icc 0 ⌊t⌋₊, c n = (⌊t⌋₊.primeCounting : ℝ) := by
    rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range, Nat.range_succ_eq_Icc_zero]
    simp [c]
  have hd : ∀ t ∈ Set.Icc (√x) x, DifferentiableAt ℝ (fun u : ℝ => u⁻¹) t := by
    intro t ht
    fun_prop (disch := linarith [ht.1])
  have hi : IntegrableOn (deriv (fun u : ℝ => u⁻¹)) (Set.Icc (√x) x) := by
    simp_rw [deriv_inv']
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have tp : 0 < t := by linarith [ht.1]
    fun_prop (disch := positivity)
  have abel := sum_mul_eq_sub_sub_integral_mul c (sqrt_nonneg x) le hd hi
  rw [← intervalIntegral.integral_of_le le] at abel
  simp_rw [count, deriv_inv] at abel
  have heq : (∑ p ∈ (Ioc ⌊√x⌋₊ ⌊x⌋₊).filter Nat.Prime, (p : ℝ)⁻¹) =
      ∑ p ∈ Ioc ⌊√x⌋₊ ⌊x⌋₊, (p : ℝ)⁻¹ * c p := by
    rw [sum_filter]
    simp [c]
  rw [heq, abel]
  have hi' := integrableOn_mul_sum_Icc c (m := 0) (sqrt_nonneg x) hi
  simp_rw [count, deriv_inv] at hi'
  have hi'' : IntervalIntegrable (fun t : ℝ => -(t ^ 2)⁻¹ * ⌊t⌋₊.primeCounting)
      volume (√x) x := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le le]
    exact hi'.mono_set Set.Ioc_subset_Icc_self
  have hg : IntervalIntegrable (fun t : ℝ => (t * log t)⁻¹) volume (√x) x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le le]
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have lt := log_pos ht1
    fun_prop (disch := positivity)
  have hg' : (∫ t in (√x)..x, (t * log t)⁻¹) = log 2 := by
    have hdg : ∀ t ∈ Set.uIcc (√x) x, HasDerivAt (fun z => log (log z)) ((t * log t)⁻¹) t := by
      rw [Set.uIcc_of_le le]
      intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have lt := log_pos ht1
      convert (hasDerivAt_log (by linarith : t ≠ 0)).log lt.ne' using 1
      field
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdg hg, log_sqrt xpos.le,
      log_div (by linarith : log x ≠ 0) (by norm_num)]
    ring
  have hcomp := intervalIntegral.integral_mono_on le (hg.const_mul (-(7/5 : ℝ))) hi''
    (by
      intro t ht
      have tpos : 0 < t := by linarith [ht.1]
      have lp : 0 < log t := log_pos (by linarith [ht.1])
      have h := hp t ht.1
      field_simp at h ⊢
      linarith)
  rw [intervalIntegral.integral_const_mul, hg'] at hcomp
  have top : x⁻¹ * (⌊x⌋₊.primeCounting : ℝ) ≤ 1/100 := by
    have lp : 0 < log x := by linarith
    calc
      _ ≤ x⁻¹ * (7/5 * x / log x) := mul_le_mul_of_nonneg_left (hp x le) (by positivity)
      _ ≤ 1/100 := by field_simp; linarith
  have bot : 0 ≤ (√x)⁻¹ * (⌊√x⌋₊.primeCounting : ℝ) := by positivity
  linarith only [bot, top, hcomp, log_two_lt_d9]

theorem reciprocal_mass :
    ∀ᶠ x : ℕ in atTop, (∑ p ∈ (Ioc x.sqrt x).filter Nat.Prime, (p : ℝ)⁻¹) ≤ 99/100 := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 pi_bound
  have h := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_gt_atTop 1), h.eventually (eventually_ge_atTop a),
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 140)] with x hx hx' hl
  simpa only [nat_floor_real_sqrt_eq_nat_sqrt, Nat.floor_natCast] using
    reciprocal_interval (x := x) hx hl (fun t ht => ha t (le_trans hx' ht))

/-- The tangent inequality stays valid after clipping the quadratic term.
The diagonal pairs cost at most x per assigned survivor. -/
private theorem one_class {p x : ℕ} (hp : 0 < p) (hpx : p ≤ x) (N n : ℕ) :
    2 * (N : ℝ) * n ≤
      ((min (p * n * (n - 1)) (2 * N * n) : ℕ) : ℝ) + (x : ℝ) * n + (N : ℝ)^2 * (p : ℝ)⁻¹ := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp
  have xp : (p : ℝ) ≤ x := by exact_mod_cast hpx
  have hsq : 2 * (N : ℝ) * n ≤ (p : ℝ) * n * n + (N : ℝ)^2 * (p : ℝ)⁻¹ := by
    field_simp
    nlinarith only [sq_nonneg ((p : ℝ) * n - N)]
  rcases le_total (p * n * (n - 1)) (2 * N * n) with h | h
  · rw [min_eq_left h]
    have eq : p * n * (n - 1) + p * n = p * n * n := by
      cases n with
      | zero => simp
      | succ n => rw [Nat.succ_sub_one]; ring
    have re : ((p * n * (n - 1) : ℕ) : ℝ) + (p : ℝ) * n = (p : ℝ) * n * n := by
      exact_mod_cast eq
    linarith only [hsq, re, mul_le_mul_of_nonneg_right xp (Nat.cast_nonneg (α := ℝ) n)]
  · rw [min_eq_right h, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

/-- In fact the packing leaves more than a 1/400 fraction of the survivors free. -/
theorem packing_bound {P : Finset ℕ} {x N : ℕ} (n : ℕ → ℕ)
    (hp : ∀ p ∈ P, 0 < p ∧ p ≤ x)
    (hm : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 99/100)
    (hN : 200 * x < N) (hs : ∑ p ∈ P, n p ≤ N)
    (hc : ∑ p ∈ P, min (p * n p * (n p - 1)) (2 * N * n p) ≤ N ^ 2) :
    400 * (∑ p ∈ P, n p) < 399 * N := by
  have sum := sum_le_sum (s := P) fun p h =>
    one_class (hp p h).1 (hp p h).2 N (n p)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at sum
  have rc : (∑ p ∈ P, ((min (p * n p * (n p - 1)) (2 * N * n p) : ℕ) : ℝ)) ≤
      (N : ℝ) ^ 2 := by exact_mod_cast hc
  have rs : ∑ p ∈ P, (n p : ℝ) ≤ N := by exact_mod_cast hs
  have rn : 200 * (x : ℝ) < N := by exact_mod_cast hN
  have np : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) rn
  have r : 400 * (∑ p ∈ P, (n p : ℝ)) < 399 * (N : ℝ) := by
    apply lt_of_mul_lt_mul_left _ np.le
    linarith only [sum, rc, mul_le_mul_of_nonneg_left rs (Nat.cast_nonneg (α := ℝ) x),
      mul_lt_mul_of_pos_right rn np, mul_le_mul_of_nonneg_left hm (sq_nonneg (N : ℝ))]
  exact_mod_cast r

/-- Assign each eliminated survivor to just one large prime, so that even
a packing estimate for disjoint classes suffices. -/
theorem survival_fraction (h₁ : H1) (h₂ : H2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      let y := ⌈(x : ℝ) ^ (1 + ε)⌉₊
      ∀ b : ℕ, y ^ 3 < b ^ 2 → 2 * b + y < primorial x →
        let S := (Icc 1 y).filter fun m => (b + m).Coprime (primorial x.sqrt)
        S.card < 400 * (S.filter fun m => (b + m).Coprime (primorial x)).card := by
  filter_upwards [h₁ ε hε, h₂ ε hε, reciprocal_mass] with x hsize hpack hmass
  intro y b hb hhalf S
  let P := (Ioc x.sqrt x).filter Nat.Prime
  let D := S.filter fun m => ¬ (b + m).Coprime (primorial x)
  have sub : D ⊆ S := filter_subset _ _
  have hn : 200 * x < S.card := hsize b hb hhalf
  have pick : ∀ m ∈ D, ∃ p ∈ P, p ∣ b + m := by
    intro m hm
    obtain ⟨hs, hbad⟩ := mem_filter.mp hm
    obtain ⟨p, hp, hdiv, hprim⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    have hlarge : x.sqrt < p := by
      by_contra! hsmall
      exact Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, hp, hdiv, hp.dvd_primorial_iff.mpr hsmall⟩ (mem_filter.mp hs).2
    exact ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlarge, hp.dvd_primorial_iff.mp hprim⟩, hp⟩, hdiv⟩
  choose! f hf hd using pick
  let C := fun p => D.filter fun m => f m = p
  have cs : ∀ p ∈ P, C p ⊆ S := fun p _ => Subset.trans (filter_subset _ _) sub
  have cong : ∀ p ∈ P, ∀ m ∈ C p, ∀ n ∈ C p, m ≡ n [MOD p] := by
    intro p _ m hm n hn'
    obtain ⟨hm, em⟩ := mem_filter.mp hm
    obtain ⟨hn', en⟩ := mem_filter.mp hn'
    have dm : p ∣ b + m := em ▸ hd m hm
    have dn : p ∣ b + n := en ▸ hd n hn'
    exact Nat.ModEq.add_left_cancel' b
      ((Nat.modEq_zero_iff_dvd.mpr dm).trans (Nat.modEq_zero_iff_dvd.mpr dn).symm)
  have disj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (C p) (C q) := by
    intro p _ q _ h
    exact disjoint_left.mpr fun _ hm hn' =>
      h ((mem_filter.mp hm).2.symm.trans (mem_filter.mp hn').2)
  have pc : ∀ p ∈ P, 0 < p ∧ p ≤ x := by
    intro p hp
    exact ⟨(mem_filter.mp hp).2.pos, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩
  have total : D.card = ∑ p ∈ P, (C p).card :=
    card_eq_sum_card_fiberwise (f := f) (s := D) (t := P) (fun m hm => hf m hm)
  have lost := packing_bound (fun p => (C p).card) pc hmass hn
    (total ▸ card_le_card sub) (hpack b hb hhalf hn C cs cong disj)
  rw [← total] at lost
  have split := card_filter_add_card_filter_not (s := S)
    (fun m => (b + m).Coprime (primorial x))
  dsimp only [D] at lost
  omega

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_parts_iii_R3.H2 := by
  intro h₁ h₂ ε hε
  filter_upwards [survival_fraction h₁ h₂ ε hε] with x hx
  intro b hb hhalf
  have h := hx b hb hhalf
  dsimp only at h
  have hit := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  obtain ⟨m, hm⟩ := card_pos.mp hit
  exact ⟨m, (mem_filter.mp (mem_filter.mp hm).1).1, (mem_filter.mp hm).2⟩

end OMA.R_Erdos687_erdos_687_parts_iii_R3_H2_R3
