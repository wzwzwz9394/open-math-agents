import OMAStatements.S_oeis_a260411
import Mathlib

-- Reduction oeis-a260411.R2
-- Credit: @Falcury
-- uses note #3147650
-- Thanks to @perturbedmuffin for discussing the two degenerate cases.
-- The norm lemmas below are from my reduction of A262956, PR 379290.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379290

namespace OMA.R_oeis_a260411_R2

open OMA.S_oeis_a260411

/-- A collision in the square box gives a nonzero norm below 3p.
If the norm is 2p, interchange the coordinates and halve the even one. -/
private theorem split_norm {p : ℕ} (hp : p.Prime) (hz : IsSquare (-2 : ZMod p)) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := hz
  let f : Fin (p.sqrt + 1) × Fin (p.sqrt + 1) → ZMod p :=
    fun i => i.1.val + z * i.2.val
  have hn : ¬ Function.Injective f := by
    intro h
    have hc := Fintype.card_le_of_injective f h
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at hc
    exact (Nat.not_le_of_lt (Nat.lt_succ_sqrt p)) hc
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i, j, he, hij⟩ := hn
  let a := (i.1.val : ℤ) - j.1.val
  let b := (i.2.val : ℤ) - j.2.val
  have hzero : (a : ZMod p) + z * b = 0 := by
    dsimp [a, b]
    push_cast
    dsimp [f] at he
    linear_combination he
  have hd : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [eq_neg_of_add_eq_zero_left hzero]
    linear_combination - (b : ZMod p) ^ 2 * hz
  have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb
        apply hij
        dsimp [a] at ha
        dsimp [b] at hb
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      nlinarith [sq_pos_of_ne_zero hb]
    · nlinarith [sq_pos_of_ne_zero ha]
  have hs : p.sqrt * p.sqrt < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le p) ?_
    exact fun h => (Nat.prime_iff.mp hp).not_isSquare ⟨_, h.symm⟩
  have bound (u v : Fin (p.sqrt + 1)) : ((u.val : ℤ) - v.val) ^ 2 < p := by
    have hu := u.isLt
    have hv := v.isLt
    have ht : (p.sqrt : ℤ) * p.sqrt < p := by exact_mod_cast hs
    nlinarith [mul_nonneg (show 0 ≤ (p.sqrt : ℤ) + (u.val - (v.val : ℤ)) by omega)
      (show 0 ≤ (p.sqrt : ℤ) - (u.val - (v.val : ℤ)) by omega)]
  have ha : a ^ 2 < p := bound _ _
  have hb : b ^ 2 < p := bound _ _
  obtain ⟨t, ht⟩ := hd
  have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have ht0 : 0 < t := by nlinarith
  have ht3 : t < 3 := by nlinarith
  rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
  · exact ⟨a, b, by linarith⟩
  · have hae : Even (a ^ 2) := ⟨(p : ℤ) - b ^ 2, by linarith⟩
    obtain ⟨c, hc⟩ := (Int.even_pow.mp hae).1
    refine ⟨b, c, ?_⟩
    rw [hc] at ht
    linarith

private theorem mul_norm {m n : ℕ}
    (hm : ∃ a b : ℤ, (m : ℤ) = a ^ 2 + 2 * b ^ 2)
    (hn : ∃ a b : ℤ, (n : ℤ) = a ^ 2 + 2 * b ^ 2) :
    ∃ a b : ℤ, ((m * n : ℕ) : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  obtain ⟨a, b, ha⟩ := hm
  obtain ⟨c, d, hc⟩ := hn
  refine ⟨a*c - 2*b*d, a*d + b*c, ?_⟩
  push_cast
  rw [ha, hc]
  ring

private theorem sieve_norm {m : ℕ} (hm : m ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → Even (m.factorization p)) :
    ∃ a b : ℤ, (m : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  have hpw (p : ℕ) (hp : p.Prime) :
      ∃ a b : ℤ, ((p ^ m.factorization p : ℕ) : ℤ) = a ^ 2 + 2 * b ^ 2 := by
    by_cases h : p % 8 = 5 ∨ p % 8 = 7
    · obtain ⟨k, hk⟩ := hs p hp h
      refine ⟨(p : ℤ) ^ k, 0, ?_⟩
      rw [hk, pow_add]
      push_cast
      ring
    have hr : ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2 := by
      rcases hp.eq_two_or_odd with h2 | ho
      · subst p
        exact ⟨0, 1, by norm_num⟩
      · let : Fact p.Prime := ⟨hp⟩
        apply split_norm hp
        rw [ZMod.exists_sq_eq_neg_two_iff (by omega)]
        omega
    induction m.factorization p with
    | zero => exact ⟨1, 0, by norm_num⟩
    | succ k ih => rw [pow_succ]; exact mul_norm ih hr
  have hprod (s : Finset ℕ) (h : s ⊆ m.primeFactors) :
      ∃ a b : ℤ, ((∏ p ∈ s, p ^ m.factorization p : ℕ) : ℤ) = a ^ 2 + 2 * b ^ 2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, by norm_num⟩
    | @insert p s hn ih =>
      rw [Finset.prod_insert hn]
      exact mul_norm (hpw p (Nat.mem_primeFactors.mp (h (by simp))).1)
        (ih (fun _ hx => h (Finset.mem_insert_of_mem hx)))
  have ht := hprod m.primeFactors (by rfl)
  rwa [← Nat.prod_primeFactors_pow_factorization hm] at ht

private theorem triangular {m : ℕ} {a b : ℤ}
    (h : ((8*m+1 : ℕ) : ℤ) = a^2 + 2*b^2) :
    ∃ w y : ℕ, m = w^2 + y*(y+1)/2 ∧ a.natAbs = 2*y+1 := by
  have hn : 8*m+1 = a.natAbs^2 + 2*b.natAbs^2 := by
    have hh : ((8*m+1 : ℕ) : ℤ) = (a.natAbs : ℤ)^2 + 2*(b.natAbs : ℤ)^2 := by
      rwa [Int.natAbs_sq, Int.natAbs_sq]
    exact_mod_cast hh
  rcases Nat.even_or_odd a.natAbs with ⟨k, hk⟩ | ⟨y, hy⟩
  · rw [hk] at hn
    ring_nf at hn
    omega
  rw [hy] at hn
  rcases Nat.even_or_odd b.natAbs with ⟨w, hw⟩ | ⟨k, hk⟩
  · refine ⟨w, y, ?_, hy⟩
    rw [hw] at hn
    ring_nf at hn ⊢
    omega
  · rw [hk] at hn
    ring_nf at hn
    omega

private theorem sq_ne_two (u : ℕ) : u^2 % 5 ≠ 2 := by
  rw [pow_two, Nat.mul_mod]
  have h : u % 5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases u % 5 <;> decide

/-- The residue m = 2 mod 5 rules out both forbidden axes:
y = 0 would make 8m+1 a square, and z = 0 would make m a square. -/
theorem good_of_mod_five {m : ℕ} (hm : m % 5 = 2) :
    ∀ u : ℕ, m ≠ u^2 ∧ 8*m+1 ≠ u^2 := by
  intro u
  constructor
  · intro hu
    exact sq_ne_two u (by rwa [← hu])
  · intro hu
    exact sq_ne_two u (by rw [← hu]; omega)

private theorem positive_pair {m : ℕ} (hm : ∀ u : ℕ, m ≠ u^2 ∧ 8*m+1 ≠ u^2)
    (h : ∃ a b : ℤ, ((8*m+1 : ℕ) : ℤ) = a^2 + 2*b^2) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ m = y^2 + z*(z+1)/2 := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨y, z, he, _⟩ := triangular hab
  refine ⟨y, z, ?_, ?_, he⟩
  · by_contra! hy
    have hy0 : y = 0 := by omega
    rw [hy0, zero_pow (by decide : 2 ≠ 0), zero_add] at he
    have ht := Nat.even_mul_succ_self z
    obtain ⟨k, hk⟩ := ht
    have hsq : (2*z+1)^2 = 8*m+1 := by
      have hh : z*(z+1) = 2*m := by omega
      nlinarith
    exact (hm (2*z+1)).2 hsq.symm
  · by_contra! hz
    have hz0 : z = 0 := by omega
    simp [hz0] at he
    exact (hm y).1 he

/-- Project to the cube coordinate, so multiplicities never need to be estimated. -/
private theorem count_shifts (n : ℕ) (s : Finset ℕ)
    (hs : ∀ x ∈ s, 0 < x ∧ ∃ m : ℕ, n = x^3 + m ∧ (∀ u : ℕ, m ≠ u^2 ∧ 8*m+1 ≠ u^2) ∧
      ∃ a b : ℤ, ((8*m+1 : ℕ) : ℤ) = a^2 + 2*b^2) :
    s.card ≤ a n := by
  let r := ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter
    (fun t => t.1 ^ 3 + t.2.1 ^ 2 + t.2.2 * (t.2.2 + 1) / 2 = n))
  change s.card ≤ r.card
  suffices hs' : s ⊆ r.image Prod.fst from
    (Finset.card_le_card hs').trans Finset.card_image_le
  intro x hx
  obtain ⟨hx0, m, hn, hm, hab⟩ := hs x hx
  obtain ⟨y, z, hy, hz, he⟩ := positive_pair hm hab
  have hx3 : x ≤ x^3 := Nat.le_self_pow (by decide) _
  have hy2 : y ≤ y^2 := Nat.le_self_pow (by decide) _
  have hz2 : 2*z ≤ z*(z+1) := by nlinarith
  refine Finset.mem_image.mpr ⟨(x, y, z), ?_, rfl⟩
  simp only [r, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

private theorem cube_residue {t n : ℕ} (h : 8*n+1 = t^3) : t % 8 = 1 := by
  have he : (t % 8)^3 % 8 = 1 := by rw [← Nat.pow_mod, ← h]; omega
  have ht := Nat.mod_lt t (by decide : 0 < 8)
  interval_cases t % 8 <;> first | rfl | norm_num at he

private theorem factor_cube {t x m : ℕ} (he : t^3 = (2*x)^3 + 8*m + 1) :
    8*m+1 = (t-2*x) * (t^2 + 2*x*t + 4*x^2) := by
  rw [Nat.sub_mul]
  have hid : t^3 + 2*x*(t^2 + 2*x*t + 4*x^2) =
      (2*x)^3 + t*(t^2 + 2*x*t + 4*x^2) := by ring
  omega

/-- Sieve the irreducible cubic 8n+1−8X³ for distinct shifts.
We only need arbitrarily slow growth in their number. -/
def H1 : Prop := ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, (¬ ∃ t : ℕ, 8*n+1 = t^3) →
  ∃ s : Finset ℕ, k ≤ s.card ∧ ∀ x ∈ s, 0 < x ∧
    ∃ m : ℕ, n = x^3 + m ∧ (∀ u : ℕ, m ≠ u^2 ∧ 8*m+1 ≠ u^2) ∧
      ∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → Even ((8*m+1).factorization p)

/-- In the reducible family it suffices to sieve the linear and
quadratic factors simultaneously, without any coprimality condition. -/
def H2 : Prop := ∀ k : ℕ, ∃ T : ℕ, ∀ t ≥ T, t % 8 = 1 →
  ∃ s : Finset ℕ, k ≤ s.card ∧ ∀ x ∈ s, 0 < x ∧
    ∃ m : ℕ, t^3 = (2*x)^3 + 8*m + 1 ∧ (∀ u : ℕ, m ≠ u^2 ∧ 8*m+1 ≠ u^2) ∧
      ∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 →
        Even ((t - 2*x).factorization p) ∧
        Even ((t^2 + 2*x*t + 4*x^2).factorization p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260411.main := by
  intro h1 h2 k
  obtain ⟨N, hN⟩ := h1 (k+1)
  obtain ⟨T, hT⟩ := h2 (k+1)
  refine (Set.finite_Iio (max N (T^3))).subset ?_
  intro n hn
  change a n = k at hn
  change n < max N (T^3)
  by_contra! h
  obtain ⟨hnN, hnT⟩ := max_le_iff.mp h
  suffices hk : k+1 ≤ a n by omega
  by_cases hc : ∃ t : ℕ, 8*n+1 = t^3
  · obtain ⟨t, ht⟩ := hc
    have htT : T ≤ t := by
      by_contra! hlt
      have := Nat.pow_le_pow_left hlt.le 3
      omega
    obtain ⟨s, hs, hxs⟩ := hT t htT (cube_residue ht)
    refine hs.trans (count_shifts n s ?_)
    intro x hx
    obtain ⟨hx0, m, he, hm, hp⟩ := hxs x hx
    have hf := factor_cube he
    have hne : (t-2*x) * (t^2 + 2*x*t + 4*x^2) ≠ 0 := by rw [← hf]; omega
    obtain ⟨hl, hr⟩ := mul_ne_zero_iff.mp hne
    refine ⟨hx0, m, by linarith, hm, ?_⟩
    rw [hf]
    exact mul_norm (sieve_norm hl (fun p hpr hmod => (hp p hpr hmod).1))
      (sieve_norm hr (fun p hpr hmod => (hp p hpr hmod).2))
  · obtain ⟨s, hs, hxs⟩ := hN n hnN hc
    refine hs.trans (count_shifts n s ?_)
    intro x hx
    obtain ⟨hx0, m, he, hm, hp⟩ := hxs x hx
    exact ⟨hx0, m, he, hm, sieve_norm (by omega) hp⟩

end OMA.R_oeis_a260411_R2
