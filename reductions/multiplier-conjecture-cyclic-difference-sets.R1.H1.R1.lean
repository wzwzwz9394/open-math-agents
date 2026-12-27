import OMAReductions.R_multiplier_conjecture_cyclic_difference_sets_R1
import Mathlib

-- Reduction multiplier-conjecture-cyclic-difference-sets.R1.H1.R1 of step multiplier-conjecture-cyclic-difference-sets.R1.H1
-- Credit: @sbkoth
--
-- Proves the Second Multiplier Theorem (Hall–Ryser / Mann) for cyclic (v, k, lam) difference sets:
-- if m | k - lam, gcd(m, v) = 1, lam < m, gcd(t, v) = 1, and every prime q | m satisfies
-- q^f ≡ t (mod v) for some f : ℕ, then t is a multiplier of D (including the prime-power case
-- p^e | k - lam, p^e > lam via q = p, f = 1).
--
-- Proof outline:
-- * Work in K = CyclotomicField v ℚ with ring of integers 𝓞 K and primitive v-th root ζ : 𝓞 K.
-- * Set S = (tD) (-D) - lam G ∈ ℤ[ZMod v]. For every character χ_j(g) = ζ^(j*g):
--   - At j = 0, χ_0(S) = k^2 - lam * v = k - lam = n, divisible by q^e for every q^e | m.
--   - At j ≠ 0, χ_j(G) = 0, χ_j(D) * χ_j(-D) = n, and χ_j(tD) = σ_t • χ_j(D).
--     For each prime q | m with q^e | m, since q ∤ v, q is unramified in 𝓞 K and by
--     IsCyclotomicExtension.Rat.galEquivZMod_stabilizer the automorphism σ_t fixes every prime
--     ideal P above q. Hence v_P(σ_t • χ_j(D)) = v_P(χ_j(D)), so
--     v_P(σ_t • χ_j(D) * χ_j(-D)) = v_P(n) ≥ e. Since q is unramified,
--     Ideal.map_algebraMap_eq_finsetProd_pow gives (q^e) = ∏ P^e, so q^e | χ_j(S) in 𝓞 K.
-- * Fourier inversion gives q^e | v * (s g - lam) in 𝓞 K; since ℤ is integrally closed and
--   gcd(q, v) = 1, q^e | s g - lam in ℤ. Combining prime powers gives m | s g - lam.
-- * Since s g ≥ 0 and lam < m, s g = lam + m * t_g with t_g : ℕ.
-- * Expanding S S' = (n + lam G)^2 gives ∑_g t_g * t_(g - h) = 0 for h ≠ 0, so t is supported
--   at a single point g0, and comparing S D yields t D = D + g0.
--
-- Remaining open cases (where no divisor m | k - lam coprime to v with lam < m satisfies the
-- Second Multiplier condition for p) are split into two distinct regimes:
--   H1: v is prime (ZMod v is a field; Gauss/Jacobi sums apply, no proper quotients exist).
--   H2: v is composite (proper quotient groups ZMod d exist).

namespace OMA.R_multiplier_conjecture_cyclic_difference_sets_R1_H1_R1

open OMA.S_multiplier_conjecture_cyclic_difference_sets
open OMA.R_multiplier_conjecture_cyclic_difference_sets_R1
open Finset AddMonoidAlgebra NumberField IsCyclotomicExtension
open scoped Pointwise

/-- Remaining odd-prime cases not covered by the Second Multiplier Theorem, for prime v. -/
def H1 : Prop :=
  ∀ (v k lam : ℕ), lam < k → k < v → v.Prime →
    ∀ D : Finset (ZMod v), IsDifferenceSet v k lam D →
      ∀ p : ℕ, p.Prime → p ∣ k - lam → ¬ p ∣ v → p ≤ lam → p ≠ 2 →
        (∀ m : ℕ, m ∣ k - lam → Nat.Coprime m v → lam < m →
          ¬ ∀ q : ℕ, q.Prime → q ∣ m → ∃ f : ℕ, (q : ZMod v) ^ f = (p : ZMod v)) →
        IsMultiplier D (p : ℤ)

/-- Remaining odd-prime cases not covered by the Second Multiplier Theorem, for composite v. -/
def H2 : Prop :=
  ∀ (v k lam : ℕ), lam < k → k < v → ¬ v.Prime →
    ∀ D : Finset (ZMod v), IsDifferenceSet v k lam D →
      ∀ p : ℕ, p.Prime → p ∣ k - lam → ¬ p ∣ v → p ≤ lam → p ≠ 2 →
        (∀ m : ℕ, m ∣ k - lam → Nat.Coprime m v → lam < m →
          ¬ ∀ q : ℕ, q.Prime → q ∣ m → ∃ f : ℕ, (q : ZMod v) ^ f = (p : ZMod v)) →
        IsMultiplier D (p : ℤ)

lemma unit_pair_eq {v k lam : ℕ} [NeZero v] (hlk : lam < k)
    (D : Finset (ZMod v)) (hD : IsDifferenceSet v k lam D) (u : (ZMod v)ˣ) :
    (∑ a ∈ D, single ((u : ZMod v) * a) (1 : ℤ)) *
      (∑ b ∈ D, single (-((u : ZMod v) * b)) (1 : ℤ)) =
      ((k - lam : ℕ) : ℤ) • (1 : AddMonoidAlgebra ℤ (ZMod v)) +
        (lam : ℤ) • ∑ g : ZMod v, single g (1 : ℤ) := by
  rw [prod_ind]
  apply alg_ext
  intro x
  rw [ind_coeff, unit_count D hD u x, coeff_add, Finsupp.add_apply,
    coeff_smul_apply, coeff_smul_apply, univ_coeff, one_def, coeff_single,
    Finsupp.single_apply, smul_eq_mul, smul_eq_mul, mul_one]
  by_cases hx : x = 0
  · subst hx
    simp only [if_true, mul_one, Int.ofNat_sub hlk.le]
    ring
  · simp [hx, Ne.symm hx]

lemma diff_param_eq {v k lam : ℕ} (hlk : lam < k) (hkv : k < v)
    (D : Finset (ZMod v)) (hD : IsDifferenceSet v k lam D) :
    k * (k - 1) = lam * (v - 1) := by
  have : NeZero v := ⟨by omega⟩
  have hsum : ∑ d : ZMod v, ((D ×ˢ D).filter (fun ab => ab.1 - ab.2 = d)).card = k * k := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
      Finset.card_product, hD.1]
  have hsplit : ∑ d : ZMod v, ((D ×ˢ D).filter (fun ab => ab.1 - ab.2 = d)).card =
      k + (v - 1) * lam := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod v))]
    congr 1
    · have := diff_count D hD 0
      simp only [if_true] at this
      convert this using 2
      exact Finset.filter_congr fun ab _ => by rw [sub_eq_add_neg]
    · have hconst : ∀ d ∈ Finset.univ.erase (0 : ZMod v),
          ((D ×ˢ D).filter (fun ab => ab.1 - ab.2 = d)).card = lam :=
        fun d hd => hD.2 d (Finset.ne_of_mem_erase hd)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card, smul_eq_mul]
  have hk2 : k * k = k + (v - 1) * lam := by omega
  have hkk : k * k = k * (k - 1) + k := by
    have hk1 : 1 ≤ k := by omega
    zify [hk1]
    ring
  have hmul : k * (k - 1) = (v - 1) * lam := by omega
  rw [hmul, mul_comm]

lemma dvd_int_of_dvd_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    {d z : ℤ} (hd : d ≠ 0) (h : (d : 𝓞 K) ∣ (z : 𝓞 K)) : d ∣ z := by
  obtain ⟨β, hβ⟩ := h
  have hβK : (d : K) * (β : K) = (z : K) := by
    have := congrArg (algebraMap (𝓞 K) K) hβ
    simpa [map_mul, map_intCast] using this.symm
  have hrat : algebraMap ℚ K ((z : ℚ) / (d : ℚ)) = (β : K) := by
    have hdK : (d : K) ≠ 0 := by exact_mod_cast hd
    have h1 : (z : K) / (d : K) = (β : K) := by
      rw [div_eq_iff hdK, mul_comm]
      exact hβK.symm
    simpa [map_div₀, map_intCast] using h1
  have hintK : IsIntegral ℤ (algebraMap ℚ K ((z : ℚ) / (d : ℚ))) := by
    rw [hrat]
    exact (RingOfIntegers.isIntegral β).map (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
  have hintQ : IsIntegral ℤ ((z : ℚ) / (d : ℚ)) := by
    rwa [← isIntegral_algebraMap_iff (RingHom.injective (algebraMap ℚ K))]
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintQ
  refine ⟨c, ?_⟩
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hcz : (z : ℚ) = (d : ℚ) * (c : ℚ) := by
    have := congrArg (· * (d : ℚ)) hc
    simp only [eq_intCast, div_mul_cancel₀ _ hdQ] at this
    linarith
  exact_mod_cast hcz

lemma prime_dvd_sigma_mul {v : ℕ} [NeZero v]
    {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {v} ℚ K]
    {q e : ℕ} (hq : q.Prime) (hndvd : ¬ q ∣ v)
    (σ : Gal(K/ℚ)) {f : ℕ}
    (hf : IsCyclotomicExtension.Rat.galEquivZMod v K σ =
      (ZMod.unitOfCoprime q ((Nat.Prime.coprime_iff_not_dvd hq).mpr hndvd)) ^ f)
    {α β : 𝓞 K} {n : ℕ} (hαβ : α * β = (n : 𝓞 K)) (hn : q ^ e ∣ n) :
    (q : 𝓞 K) ^ e ∣ (σ • α) * β := by
  have : Fact q.Prime := ⟨hq⟩
  have hqv : Nat.Coprime q v := (Nat.Prime.coprime_iff_not_dvd hq).mpr hndvd
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {v} ℚ K
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  set pZ : Ideal ℤ := Ideal.span {(q : ℤ)} with hpZ_def
  have hpZ_prime : pZ.IsPrime := by
    rw [hpZ_def, Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)]
    exact Nat.prime_iff_prime_int.mp hq
  have : pZ.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  have hpZ_ne0 : pZ ≠ 0 := by
    rw [hpZ_def, ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hq.ne_zero
  set I : Ideal (𝓞 K) := Ideal.map (algebraMap ℤ (𝓞 K)) pZ with hI_def
  have hI_eq : I = Ideal.span {(q : 𝓞 K)} := by
    simp [hI_def, hpZ_def, Ideal.map_span]
  have hprimes_ne0 : ∀ P ∈ pZ.primesOver (𝓞 K), P ≠ 0 := by
    intro P hP h0
    have hover : P.LiesOver pZ := hP.2
    have hq_mem : (q : ℤ) ∈ pZ := Ideal.subset_span (Set.mem_singleton _)
    have h1 : pZ = Ideal.comap (algebraMap ℤ (𝓞 K)) ⊥ := by
      have := hover.over
      rw [h0] at this
      exact this
    rw [h1, Ideal.mem_comap, Ideal.mem_bot] at hq_mem
    have hq0K : (algebraMap ℤ (𝓞 K)) (q : ℤ) = 0 := hq_mem
    rw [eq_intCast] at hq0K
    have hqZ : (q : ℤ) = 0 := by exact_mod_cast hq0K
    exact hq.ne_zero (by exact_mod_cast hqZ)
  have hI_prod : I = ∏ P ∈ pZ.primesOver (𝓞 K), P := by
    rw [hI_def, Ideal.map_algebraMap_eq_finsetProd_pow (S := ℤ) (R := 𝓞 K) hpZ_ne0]
    refine Finset.prod_congr rfl fun P hP => ?_
    have hPmem : P ∈ pZ.primesOver (𝓞 K) := Set.mem_toFinset.mp hP
    have : P.IsPrime := hPmem.1
    have : P.LiesOver pZ := hPmem.2
    rw [IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd q K P hndvd, pow_one]
  -- Show P ^ e ∣ Ideal.span {(σ • α) * β} for every prime ideal P ∈ pZ.primesOver (𝓞 K)
  have hP_mem : ∀ P ∈ pZ.primesOver (𝓞 K), P ^ e ∣ Ideal.span {(σ • α) * β} := by
    intro P hP
    have hPne : P ≠ 0 := hprimes_ne0 P hP
    have : P.IsPrime := hP.1
    have : P.LiesOver pZ := hP.2
    have : P.IsMaximal := hP.1.isMaximal hPne
    have hstab_grp := IsCyclotomicExtension.Rat.galEquivZMod_stabilizer v K q P hqv
    have hσ_mem : σ ∈ MulAction.stabilizer Gal(K/ℚ) P := by
      have hmem : IsCyclotomicExtension.Rat.galEquivZMod v K σ ∈
          Subgroup.zpowers (ZMod.unitOfCoprime q hqv) := by
        rw [hf]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) f
      rw [← hstab_grp, MulEquiv.mapSubgroup_apply, Subgroup.mem_map] at hmem
      obtain ⟨τ, hτ, hτeq⟩ := hmem
      have : τ = σ := (IsCyclotomicExtension.Rat.galEquivZMod v K).injective hτeq
      rwa [← this]
    have hσ_pow : ∀ (r : ℕ) (x : 𝓞 K), x ∈ P ^ r → σ • x ∈ P ^ r := by
      intro r
      induction r with
      | zero => intro x _; simp
      | succ r ih =>
        intro x hx
        rw [pow_succ] at hx ⊢
        refine Submodule.mul_induction_on hx ?_ ?_
        · intro a ha b hb
          rw [smul_mul']
          have ha' : σ • a ∈ P ^ r := ih a ha
          have hb' : σ • b ∈ P := by
            have hPeq : σ • P = P := hσ_mem
            change σ • b ∈ P
            rw [← hPeq]
            exact Ideal.mem_map_of_mem _ hb
          exact Ideal.mul_mem_mul ha' hb'
        · intro a b ha hb
          rw [smul_add]
          exact add_mem ha hb
    have hIP : I ≤ P := by
      rw [hI_def, Ideal.map_le_iff_le_comap]
      exact le_of_eq hP.2.over
    have hmul_mem : α * β ∈ P ^ e := by
      rw [hαβ]
      have hdvd : (q : 𝓞 K) ^ e ∣ (n : 𝓞 K) := by
        have : ((q ^ e : ℕ) : 𝓞 K) ∣ (n : 𝓞 K) := Nat.cast_dvd_cast hn
        simpa [Nat.cast_pow] using this
      have : Ideal.span {(n : 𝓞 K)} ≤ I ^ e := by
        rw [hI_eq, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        exact hdvd
      exact (le_trans this (Ideal.pow_right_mono hIP e)) (Ideal.subset_span (Set.mem_singleton _))
    have hαβ_dvd : P ^ e ∣ Ideal.span {α} * Ideal.span {β} := by
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_span_singleton]
      exact hmul_mem
    have hsplit : ∃ a b : ℕ, a + b = e ∧ α ∈ P ^ a ∧ β ∈ P ^ b := by
      by_cases hα0 : α = 0
      · exact ⟨e, 0, add_zero e, by simp [hα0], by simp⟩
      · by_cases hβ0 : β = 0
        · exact ⟨0, e, zero_add e, by simp, by simp [hβ0]⟩
        · have hA0 : Ideal.span {α} ≠ 0 := by
            rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hα0
          have hP_prime : Prime P := Ideal.prime_of_isPrime hPne hP.1
          have hsum_mult : (e : ℕ∞) ≤ emultiplicity P (Ideal.span {α}) +
              emultiplicity P (Ideal.span {β}) := by
            rw [← emultiplicity_mul hP_prime]
            exact le_emultiplicity_of_pow_dvd hαβ_dvd
          set a := min e (emultiplicity P (Ideal.span {α})).toNat with ha_def
          refine ⟨a, e - a, by omega, ?_, ?_⟩
          · rw [← Ideal.dvd_span_singleton, pow_dvd_iff_le_emultiplicity]
            cases hma : emultiplicity P (Ideal.span {α}) with
            | top => exact le_top
            | coe m =>
              simp only [ha_def, hma, ENat.toNat_natCast, Nat.cast_le]
              exact Nat.min_le_right e m
          · rw [← Ideal.dvd_span_singleton, pow_dvd_iff_le_emultiplicity]
            cases hma : emultiplicity P (Ideal.span {α}) with
            | top =>
              obtain ⟨r, hr⟩ := FiniteMultiplicity.of_prime_left hP_prime hA0
              exact absurd (pow_dvd_of_le_emultiplicity (hma ▸ le_top)) hr
            | coe m =>
              cases hmb : emultiplicity P (Ideal.span {β}) with
              | top => exact le_top
              | coe r =>
                rw [hma, hmb] at hsum_mult
                simp only [ha_def, hma, ENat.toNat_natCast]
                have : e ≤ m + r := by exact_mod_cast hsum_mult
                exact_mod_cast (by omega : e - min e m ≤ r)
    obtain ⟨a, b, hab, hαa, hβb⟩ := hsplit
    rw [Ideal.dvd_span_singleton, ← hab, pow_add]
    exact Ideal.mul_mem_mul (hσ_pow a α hαa) hβb
  have hcop : Set.Pairwise ((pZ.primesOver (𝓞 K)).toFinset : Set (Ideal (𝓞 K)))
      (fun P Q => IsCoprime (P ^ e) (Q ^ e)) := by
    intro P hP Q hQ hne
    have hPmem : P ∈ pZ.primesOver (𝓞 K) := by simpa using hP
    have hQmem : Q ∈ pZ.primesOver (𝓞 K) := by simpa using hQ
    have hPm : P.IsMaximal := hPmem.1.isMaximal (hprimes_ne0 P hPmem)
    have hQm : Q.IsMaximal := hQmem.1.isMaximal (hprimes_ne0 Q hQmem)
    exact (Ideal.isCoprime_iff_sup_eq.mpr (hPm.coprime_of_ne hQm hne)).pow
  have hprod_dvd : (∏ P ∈ (pZ.primesOver (𝓞 K)).toFinset, P ^ e) ∣ Ideal.span {(σ • α) * β} :=
    Finset.prod_dvd_of_coprime hcop (fun P hP => hP_mem P (Set.mem_toFinset.mp hP))
  have hIpow : I ^ e = ∏ P ∈ (pZ.primesOver (𝓞 K)).toFinset, P ^ e := by
    conv_lhs => rw [hI_prod]
    exact (Finset.prod_pow _ _ _).symm
  rw [← hIpow, hI_eq] at hprod_dvd
  exact Ideal.dvd_span_singleton.mp hprod_dvd

lemma char_sum_zero {v : ℕ} [NeZero v] {R : Type*} [CommRing R] [IsDomain R]
    {ξ : R} (hξv : ξ ^ v = 1) (hξ1 : ξ ≠ 1) :
    ∑ g : ZMod v, ξ ^ g.val = 0 := by
  have heq : ∑ g : ZMod v, ξ ^ g.val = ∑ i ∈ Finset.range v, ξ ^ i := by
    refine Finset.sum_bij (fun g _ => g.val) ?_ ?_ ?_ ?_
    · intro g _; exact Finset.mem_range.mpr (ZMod.val_lt g)
    · intro a _ b _ h; exact ZMod.val_injective v h
    · intro i hi
      refine ⟨(i : ZMod v), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
    · intro g _; rfl
  rw [heq]
  have hmul : (∑ i ∈ Finset.range v, ξ ^ i) * (ξ - 1) = ξ ^ v - 1 := geom_sum_mul ξ v
  rw [hξv, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hξ1)

lemma prim_pow_eq_of_modEq {R : Type*} [CommRing R] [IsDomain R] {v : ℕ} [NeZero v]
    {ζ : R} (hζ : IsPrimitiveRoot ζ v) {a b : ℕ} (h : a % v = b % v) :
    ζ ^ a = ζ ^ b := by
  rw [← Nat.div_add_mod a v, ← Nat.div_add_mod b v, pow_add, pow_add,
    pow_mul, pow_mul, hζ.pow_eq_one, one_pow, one_pow, one_mul, one_mul, h]

lemma second_multiplier_core {v k lam : ℕ} (hlk : lam < k) (hkv : k < v)
    (D : Finset (ZMod v)) (hD : IsDifferenceSet v k lam D)
    {t m : ℕ} (hm : m ∣ k - lam) (hcop_m : Nat.Coprime m v) (hlam_m : lam < m)
    (hcop_t : Nat.Coprime t v)
    (hpow : ∀ q : ℕ, q.Prime → q ∣ m → ∃ f : ℕ, (q : ZMod v) ^ f = (t : ZMod v)) :
    IsMultiplier D (t : ℤ) := by
  have : NeZero v := ⟨by omega⟩
  have : NeZero (v : ℚ) := ⟨by exact_mod_cast (show v ≠ 0 by omega)⟩
  have hn0 : 0 < k - lam := by omega
  set n := k - lam
  have hm_pos : 0 < m := by omega
  set u : (ZMod v)ˣ := ZMod.unitOfCoprime t hcop_t
  have hu : (u : ZMod v) = (t : ZMod v) := ZMod.coe_unitOfCoprime t hcop_t
  set s : ZMod v → ℕ := fun g => ((D ×ˢ D).filter (fun ab => (u : ZMod v) * ab.1 + -ab.2 = g)).card
  -- Step 1: m | s g - lam for every g : ZMod v
  have hdiv_pp : ∀ q e : ℕ, q.Prime → q ^ e ∣ m → ∀ g : ZMod v, (q : ℤ) ^ e ∣ (s g : ℤ) - (lam : ℤ) := by
    intro q e hq hqem
    by_cases he0 : e = 0
    · intro g; simp [he0]
    have hqm : q ∣ m := dvd_trans (dvd_pow_self q he0) hqem
    have hqv : Nat.Coprime q v := hcop_m.coprime_dvd_left hqm
    have hndvd : ¬ q ∣ v := (Nat.Prime.coprime_iff_not_dvd hq).mp hqv
    obtain ⟨f, hf⟩ := hpow q hq hqm
    let K := CyclotomicField v ℚ
    have : IsCyclotomicExtension {v} ℚ K := CyclotomicField.isCyclotomicExtension v ℚ
    have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta v ℚ K) v :=
      IsCyclotomicExtension.zeta_spec v ℚ K
    set ζ : 𝓞 K := hζ.toInteger
    have hζ_prim : IsPrimitiveRoot ζ v := hζ.toInteger_isPrimitiveRoot
    have hζv : ζ ^ v = 1 := hζ_prim.pow_eq_one
    set σ : Gal(K/ℚ) := (IsCyclotomicExtension.Rat.galEquivZMod v K).symm u
    have hσu : IsCyclotomicExtension.Rat.galEquivZMod v K σ =
        (ZMod.unitOfCoprime q hqv) ^ f := by
      rw [MulEquiv.apply_symm_apply]
      ext
      simp only [hu, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
      exact hf.symm
    have hpow_add : ∀ (j x y : ZMod v), ζ ^ (j * (x + y)).val = ζ ^ (j * x).val * ζ ^ (j * y).val := by
      intro j x y
      rw [← pow_add, mul_add]
      exact prim_pow_eq_of_modEq hζ_prim (by rw [ZMod.val_add, Nat.mod_mod])
    have hchar_dvd : ∀ j : ZMod v,
        (q : 𝓞 K) ^ e ∣ ∑ g : ZMod v, ((s g : ℤ) - (lam : ℤ) : 𝓞 K) * ζ ^ (j * g).val := by
      intro j
      by_cases hj : j = 0
      · subst hj
        simp only [zero_mul, ZMod.val_zero, pow_zero, mul_one]
        have hsum_s : ∑ g : ZMod v, s g = k * k := by
          rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
            Finset.card_product, hD.1]
        have hsum_eq : ∑ g : ZMod v, ((s g : ℤ) - (lam : ℤ) : 𝓞 K) = ((k - lam : ℕ) : 𝓞 K) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          have hparam := diff_param_eq hlk hkv D hD
          have hkz : (k : ℤ) * k - (v : ℤ) * lam = (k : ℤ) - lam := by
            have hk1 : 1 ≤ k := by omega
            have hv1 : 1 ≤ v := by omega
            have hpz : (k : ℤ) * (k - 1) = lam * (v - 1) := by
              zify [hk1, hv1] at hparam
              exact hparam
            linarith
          have hs_cast : ∑ g : ZMod v, ((s g : ℤ) : 𝓞 K) = (k : 𝓞 K) * k := by
            have : ∑ g : ZMod v, (s g : 𝓞 K) = (k : 𝓞 K) * k := by exact_mod_cast hsum_s
            simpa using this
          rw [hs_cast, Nat.cast_sub hlk.le]
          have := congrArg (Int.cast (R := 𝓞 K)) hkz
          simpa using this
        rw [hsum_eq]
        have : ((q ^ e : ℕ) : 𝓞 K) ∣ ((k - lam : ℕ) : 𝓞 K) :=
          Nat.cast_dvd_cast (dvd_trans hqem hm)
        simpa [Nat.cast_pow] using this
      · set α : 𝓞 K := ∑ a ∈ D, ζ ^ (j * a).val
        set β : 𝓞 K := ∑ b ∈ D, ζ ^ (j * (-b)).val
        have hG0 : ∑ g : ZMod v, ζ ^ (j * g).val = 0 := by
          have hbij : ∑ g : ZMod v, ζ ^ (j * g).val = ∑ g : ZMod v, (ζ ^ j.val) ^ g.val := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [← pow_mul]
            exact prim_pow_eq_of_modEq hζ_prim (by rw [ZMod.val_mul, Nat.mod_mod])
          rw [hbij]
          refine char_sum_zero ?_ ?_
          · rw [← pow_mul, mul_comm, pow_mul, hζv, one_pow]
          · intro h1
            have hdvd_j : v ∣ j.val := hζ_prim.dvd_of_pow_eq_one j.val h1
            exact hj ((ZMod.val_eq_zero j).mp (Nat.eq_zero_of_dvd_of_lt hdvd_j (ZMod.val_lt j)))
        have hαβ : α * β = (n : 𝓞 K) := by
          calc α * β
              = ∑ ab ∈ D ×ˢ D, ζ ^ (j * (ab.1 + -ab.2)).val := by
                rw [Finset.sum_mul_sum, Finset.sum_product]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                exact (hpow_add j a (-b)).symm
            _ = ∑ g : ZMod v, (((D ×ˢ D).filter (fun ab => ab.1 + -ab.2 = g)).card : 𝓞 K) *
                  ζ ^ (j * g).val := by
                rw [← Finset.sum_fiberwise_of_maps_to (g := fun ab : ZMod v × ZMod v => ab.1 + -ab.2)
                  (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [Finset.sum_congr rfl fun ab hab => by rw [(Finset.mem_filter.mp hab).2]]
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ∑ g : ZMod v, ((if g = 0 then k else lam : ℕ) : 𝓞 K) * ζ ^ (j * g).val := by
                refine Finset.sum_congr rfl fun g _ => by rw [diff_count D hD g]
            _ = (n : 𝓞 K) + (lam : 𝓞 K) * ∑ g : ZMod v, ζ ^ (j * g).val := by
                have hsplit : ∀ g : ZMod v,
                    ((if g = 0 then k else lam : ℕ) : 𝓞 K) * ζ ^ (j * g).val =
                    (if g = 0 then (n : 𝓞 K) else 0) + (lam : 𝓞 K) * ζ ^ (j * g).val := by
                  intro g
                  by_cases hg : g = 0
                  · subst hg
                    simp only [if_true, mul_zero, ZMod.val_zero, pow_zero, mul_one, n]
                    rw [Nat.cast_sub hlk.le]
                    ring
                  · simp [hg]
                rw [Finset.sum_congr rfl fun g _ => hsplit g, Finset.sum_add_distrib,
                  Finset.sum_ite_eq', if_pos (Finset.mem_univ _), ← Finset.mul_sum]
            _ = (n : 𝓞 K) := by rw [hG0, mul_zero, add_zero]
        have hσα : σ • α = ∑ a ∈ D, ζ ^ (j * ((u : ZMod v) * a)).val := by
          change σ • (∑ a ∈ D, ζ ^ (j * a).val) = _
          rw [smul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq v K σ
            (by rw [← pow_mul, mul_comm, pow_mul, hζv, one_pow]),
            MulEquiv.apply_symm_apply, ← pow_mul]
          exact prim_pow_eq_of_modEq hζ_prim (by
            rw [← ZMod.val_mul, show j * a * (u : ZMod v) = j * ((u : ZMod v) * a) by ring, Nat.mod_eq_of_lt (ZMod.val_lt _)])
        have hsum_eq : ∑ g : ZMod v, ((s g : ℤ) - (lam : ℤ) : 𝓞 K) * ζ ^ (j * g).val =
            (σ • α) * β := by
          calc ∑ g : ZMod v, ((s g : ℤ) - (lam : ℤ) : 𝓞 K) * ζ ^ (j * g).val
              = (∑ g : ZMod v, (s g : 𝓞 K) * ζ ^ (j * g).val) -
                  (lam : 𝓞 K) * ∑ g : ZMod v, ζ ^ (j * g).val := by
                simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
                push_cast; rfl
            _ = ∑ g : ZMod v, (s g : 𝓞 K) * ζ ^ (j * g).val := by rw [hG0, mul_zero, sub_zero]
            _ = ∑ ab ∈ D ×ˢ D, ζ ^ (j * ((u : ZMod v) * ab.1 + -ab.2)).val := by
                rw [← Finset.sum_fiberwise_of_maps_to
                  (g := fun ab : ZMod v × ZMod v => (u : ZMod v) * ab.1 + -ab.2)
                  (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [Finset.sum_congr rfl fun ab hab => by rw [(Finset.mem_filter.mp hab).2]]
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = (σ • α) * β := by
                rw [hσα, Finset.sum_mul_sum, Finset.sum_product]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                exact hpow_add j ((u : ZMod v) * a) (-b)
        rw [hsum_eq]
        exact prime_dvd_sigma_mul hq hndvd σ hσu hαβ (dvd_trans hqem hm)
    intro g
    have hinv : ∑ j : ZMod v, ζ ^ (-(j * g)).val *
        (∑ h : ZMod v, ((s h : ℤ) - (lam : ℤ) : 𝓞 K) * ζ ^ (j * h).val) =
        (v : 𝓞 K) * ((s g : ℤ) - (lam : ℤ) : 𝓞 K) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ h : ZMod v, ∑ j : ZMod v,
            ζ ^ (-(j * g)).val * (((s h : ℤ) - (lam : ℤ) : 𝓞 K) * ζ ^ (j * h).val)
          = ∑ h : ZMod v, ((s h : ℤ) - (lam : ℤ) : 𝓞 K) *
              ∑ j : ZMod v, ζ ^ (j * (h - g)).val := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have : ζ ^ (-(j * g)).val * ζ ^ (j * h).val = ζ ^ (j * (h - g)).val := by
              rw [← pow_add]
              exact prim_pow_eq_of_modEq hζ_prim (by
                rw [← ZMod.val_add, show -(j * g) + j * h = j * (h - g) by ring, Nat.mod_eq_of_lt (ZMod.val_lt _)])
            rw [← this]; ring
        _ = (v : 𝓞 K) * ((s g : ℤ) - (lam : ℤ) : 𝓞 K) := by
            have hinner : ∀ h : ZMod v,
                ∑ j : ZMod v, ζ ^ (j * (h - g)).val = if h = g then (v : 𝓞 K) else 0 := by
              intro h
              split_ifs with hhg
              · subst hhg; simp [ZMod.card]
              · have hbij : ∑ j : ZMod v, ζ ^ (j * (h - g)).val =
                    ∑ j : ZMod v, (ζ ^ (h - g).val) ^ j.val := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [← pow_mul]
                  exact prim_pow_eq_of_modEq hζ_prim (by
                    rw [ZMod.val_mul, mul_comm, Nat.mod_mod])
                rw [hbij]
                refine char_sum_zero ?_ ?_
                · rw [← pow_mul, mul_comm, pow_mul, hζv, one_pow]
                · intro h1
                  have hdvd_d : v ∣ (h - g).val := hζ_prim.dvd_of_pow_eq_one _ h1
                  have h0 : (h - g).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_d (ZMod.val_lt _)
                  exact hhg (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h0))
            rw [Finset.sum_congr rfl fun h _ => by rw [hinner h]]
            simp [mul_comm]
    have hdvd_O : ((q : ℤ) ^ e : 𝓞 K) ∣ ((v : ℤ) * ((s g : ℤ) - (lam : ℤ)) : 𝓞 K) := by
      have : (q : 𝓞 K) ^ e ∣ (v : 𝓞 K) * ((s g : ℤ) - (lam : ℤ) : 𝓞 K) := by
        rw [← hinv]
        exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hchar_dvd j) _
      simpa using this
    have hdvd_Z : (q : ℤ) ^ e ∣ (v : ℤ) * ((s g : ℤ) - (lam : ℤ)) :=
      dvd_int_of_dvd_ringOfIntegers (pow_ne_zero e (by exact_mod_cast hq.ne_zero))
        (by simpa using hdvd_O)
    exact (hqv.pow_left e).isCoprime.dvd_of_dvd_mul_left hdvd_Z
  -- Combine all prime powers dividing m
  have hdiv_m : ∀ g : ZMod v, (m : ℤ) ∣ (s g : ℤ) - (lam : ℤ) := by
    intro g
    by_cases hzero : (s g : ℤ) - (lam : ℤ) = 0
    · simp [hzero]
    · have hna_pos : ((s g : ℤ) - (lam : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hzero
      have hnat_dvd : m ∣ ((s g : ℤ) - (lam : ℤ)).natAbs := by
        rw [← Nat.factorization_le_iff_dvd hm_pos.ne' hna_pos]
        intro q
        by_cases hq : q.Prime
        · have hqe : q ^ (m.factorization q) ∣ m := Nat.ordProj_dvd m q
          have hd := hdiv_pp q (m.factorization q) hq hqe g
          have hdn : q ^ (m.factorization q) ∣ ((s g : ℤ) - (lam : ℤ)).natAbs := by
            have := Int.natAbs_dvd_natAbs.mpr hd
            simpa [Int.natAbs_pow] using this
          exact (hq.pow_dvd_iff_le_factorization hna_pos).mp hdn
        · simp [Nat.factorization_eq_zero_of_not_prime m hq]
      exact Int.natCast_dvd.mpr hnat_dvd
  -- Step 2: deduce s g = lam + m * t_g with t_g : ℕ (using lam < m)
  have ht_ex : ∀ g : ZMod v, ∃ a : ℕ, s g = lam + m * a := by
    intro g
    obtain ⟨c, hc⟩ := hdiv_m g
    have hc0 : 0 ≤ c := by
      by_contra hneg
      have hc1 : c ≤ -1 := by omega
      have : (m : ℤ) * c ≤ -(m : ℤ) := by nlinarith
      omega
    refine ⟨c.toNat, ?_⟩
    have : (m : ℤ) * (c.toNat : ℤ) = (m : ℤ) * c := by rw [Int.toNat_of_nonneg hc0]
    omega
  choose tf hst using ht_ex
  -- Step 3: correlation argument with m in place of p
  have hsum_s : ∑ g : ZMod v, s g = k * k := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _),
      Finset.card_product, hD.1]
  have hT : m * ∑ g : ZMod v, tf g = n := by
    have h1 : ∑ g : ZMod v, s g = v * lam + m * ∑ g : ZMod v, tf g := by
      rw [Finset.sum_congr rfl fun g _ => hst g, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, ZMod.card, ← Finset.mul_sum, smul_eq_mul]
    have hparam := diff_param_eq hlk hkv D hD
    have hkz : (k : ℤ) * k = (v : ℤ) * lam + n := by
      have hk1 : 1 ≤ k := by omega
      have hv1 : 1 ≤ v := by omega
      have hpz : (k : ℤ) * (k - 1) = lam * (v - 1) := by
        zify [hk1, hv1] at hparam
        exact hparam
      have : (n : ℤ) = k - lam := Int.ofNat_sub hlk.le
      linarith
    omega
  set S : AddMonoidAlgebra ℤ (ZMod v) :=
    (∑ a ∈ D, single ((u : ZMod v) * a) (1 : ℤ)) * (∑ b ∈ D, single (-b) (1 : ℤ))
  have eS : S = ∑ ab ∈ D ×ˢ D, single ((u : ZMod v) * ab.1 + -ab.2) (1 : ℤ) := prod_ind ..
  have hcoefS : ∀ g, S.coeff g = (s g : ℤ) := fun g => by rw [eS, ind_coeff]
  have hXX : (∑ a ∈ D, single a (1 : ℤ)) * (∑ b ∈ D, single (-b) (1 : ℤ)) =
      (n : ℤ) • (1 : AddMonoidAlgebra ℤ (ZMod v)) +
        (lam : ℤ) • ∑ g : ZMod v, single g (1 : ℤ) := by
    simpa using unit_pair_eq hlk D hD 1
  have huXX : (∑ a ∈ D, single ((u : ZMod v) * a) (1 : ℤ)) *
      (∑ b ∈ D, single (-((u : ZMod v) * b)) (1 : ℤ)) =
      (n : ℤ) • (1 : AddMonoidAlgebra ℤ (ZMod v)) +
        (lam : ℤ) • ∑ g : ZMod v, single g (1 : ℤ) := unit_pair_eq hlk D hD u
  have hGG : (∑ g : ZMod v, single g (1 : ℤ)) * (∑ g : ZMod v, single g (1 : ℤ)) =
      (v : ℤ) • ∑ g : ZMod v, single g (1 : ℤ) := by
    have := ind_mul_univ (R := ℤ) (Finset.univ : Finset (ZMod v)) id
    simpa [ZMod.card] using this
  have hSS' : S * (∑ ab ∈ D ×ˢ D, single (-((u : ZMod v) * ab.1 + -ab.2)) (1 : ℤ)) =
      (n : ℤ) ^ 2 • (1 : AddMonoidAlgebra ℤ (ZMod v)) +
        (2 * (n : ℤ) * lam + (v : ℤ) * lam ^ 2) • ∑ g : ZMod v, single g (1 : ℤ) := by
    have hS' : ∑ ab ∈ D ×ˢ D, single (-((u : ZMod v) * ab.1 + -ab.2)) (1 : ℤ) =
        (∑ b ∈ D, single b (1 : ℤ)) * (∑ a ∈ D, single (-((u : ZMod v) * a)) (1 : ℤ)) := by
      rw [prod_ind]
      exact Finset.sum_equiv (Equiv.prodComm _ _) (fun _ => by simp [and_comm]) (fun ab _ => by
        simp [add_comm])
    rw [hS']
    calc S * ((∑ b ∈ D, single b (1 : ℤ)) * (∑ a ∈ D, single (-((u : ZMod v) * a)) (1 : ℤ)))
        = ((∑ a ∈ D, single ((u : ZMod v) * a) (1 : ℤ)) *
            (∑ a ∈ D, single (-((u : ZMod v) * a)) (1 : ℤ))) *
          ((∑ a ∈ D, single a (1 : ℤ)) * (∑ b ∈ D, single (-b) (1 : ℤ))) := by ring
      _ = ((n : ℤ) • (1 : AddMonoidAlgebra ℤ (ZMod v)) +
            (lam : ℤ) • ∑ g : ZMod v, single g (1 : ℤ)) *
          ((n : ℤ) • (1 : AddMonoidAlgebra ℤ (ZMod v)) +
            (lam : ℤ) • ∑ g : ZMod v, single g (1 : ℤ)) := by rw [huXX, hXX]
      _ = _ := by
        rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
          smul_mul_smul_comm, smul_mul_smul_comm, mul_one, one_mul, mul_one, hGG, smul_smul]
        rw [show (n : ℤ) * n = (n : ℤ) ^ 2 by ring]
        rw [add_assoc, ← add_smul, ← add_smul]
        congr 2; ring
  have hcorr : ∀ h : ZMod v,
      ∑ g : ZMod v, (s g : ℤ) * (s (g - h) : ℤ) =
        (if h = 0 then (n : ℤ) ^ 2 else 0) + (2 * (n : ℤ) * lam + (v : ℤ) * lam ^ 2) := by
    intro h
    have e := congrArg (fun z : AddMonoidAlgebra ℤ (ZMod v) => z.coeff h) hSS'
    rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at e
    have hcoeff' : ∀ x, (∑ ab ∈ D ×ˢ D, single (-((u : ZMod v) * ab.1 + -ab.2)) (1 : ℤ)).coeff x =
        (s (-x) : ℤ) := by
      intro x
      rw [ind_coeff]
      congr 1; congr 1
      ext ab
      simp only [Finset.mem_filter, neg_eq_iff_eq_neg]
    simp only [hcoefS, hcoeff'] at e
    rw [coeff_add, Finsupp.add_apply, coeff_smul_apply, coeff_smul_apply, univ_coeff, one_def,
      coeff_single, Finsupp.single_apply, smul_eq_mul, smul_eq_mul, mul_one] at e
    rw [show ∑ g : ZMod v, (s g : ℤ) * (s (g - h) : ℤ) = ∑ x : ZMod v, (s x : ℤ) * (s (-(-x + h)) : ℤ) from
      Finset.sum_congr rfl fun g _ => by rw [show -(-g + h) = g - h by ring], e]
    by_cases hh : h = 0
    · subst hh; simp
    · simp [hh, Ne.symm hh]
  have hC : ∀ h, h ≠ 0 → ∑ g : ZMod v, tf g * tf (g - h) = 0 := by
    intro h h0
    have hc := hcorr h
    rw [if_neg h0, zero_add] at hc
    have hshift : ∑ g : ZMod v, (tf (g - h) : ℤ) = ∑ g : ZMod v, (tf g : ℤ) :=
      Fintype.sum_equiv (Equiv.subRight h) _ _ (fun _ => rfl)
    have E : ∑ g : ZMod v, (s g : ℤ) * (s (g - h) : ℤ) = (v : ℤ) * lam ^ 2 +
        2 * lam * ((m : ℤ) * ∑ g : ZMod v, (tf g : ℤ)) +
        (m : ℤ) ^ 2 * ∑ g : ZMod v, ((tf g * tf (g - h) : ℕ) : ℤ) := by
      have hx : ∀ g, (s g : ℤ) * (s (g - h) : ℤ) = (lam : ℤ) ^ 2 + lam * m * tf g +
          lam * m * tf (g - h) + m ^ 2 * ((tf g * tf (g - h) : ℕ) : ℤ) := by
        intro g; rw [hst g, hst (g - h)]; push_cast; ring
      rw [Finset.sum_congr rfl (fun g _ => hx g)]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        ← Finset.mul_sum, hshift, nsmul_eq_mul]
      ring
    have hTz : (m : ℤ) * ∑ g : ZMod v, (tf g : ℤ) = n := by exact_mod_cast hT
    have hm2 : (m : ℤ) ^ 2 * ∑ g : ZMod v, ((tf g * tf (g - h) : ℕ) : ℤ) = 0 := by
      push_cast at hc E ⊢
      linear_combination hc - E - 2 * (lam : ℤ) * hTz
    have hm0 : (m : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hm_pos.ne')
    have := (mul_eq_zero.1 hm2).resolve_left hm0
    exact_mod_cast this
  have hTne : ∑ x : ZMod v, tf x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hT; omega
  obtain ⟨g0, -, hg0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hTne
  have htz : ∀ g, g ≠ g0 → tf g = 0 := by
    intro g hg
    have h1 := hC (g - g0) (sub_ne_zero.2 hg)
    have h2 := (Finset.sum_eq_zero_iff.1 h1) g (Finset.mem_univ _)
    rw [show g - (g - g0) = g0 by ring] at h2
    exact (mul_eq_zero.1 h2).resolve_right hg0
  have htg0 : m * tf g0 = n := by
    rw [← hT, Finset.sum_eq_single g0 (fun g _ hg => htz g hg) (fun h => absurd (Finset.mem_univ _) h)]
  have hs' : ∀ g, (s g : ℤ) = lam + if g = g0 then (n : ℤ) else 0 := by
    intro g
    rw [hst g]
    by_cases hg : g = g0
    · subst hg; rw [if_pos rfl, ← htg0]; push_cast; ring
    · rw [if_neg hg, htz g hg]; simp
  have hSX : S * (∑ d ∈ D, single d (1 : ℤ)) =
      (n : ℤ) • (∑ a ∈ D, single ((u : ZMod v) * a) (1 : ℤ)) +
        ((lam * k : ℕ) : ℤ) • ∑ g : ZMod v, single g (1 : ℤ) := by
    calc S * (∑ d ∈ D, single d (1 : ℤ))
        = (∑ a ∈ D, single ((u : ZMod v) * a) (1 : ℤ)) *
            ((∑ d ∈ D, single d (1 : ℤ)) * (∑ b ∈ D, single (-b) (1 : ℤ))) := by ring
      _ = (∑ a ∈ D, single ((u : ZMod v) * a) (1 : ℤ)) *
            ((n : ℤ) • (1 : AddMonoidAlgebra ℤ (ZMod v)) +
              (lam : ℤ) • ∑ g : ZMod v, single g (1 : ℤ)) := by rw [hXX]
      _ = _ := by
        rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one,
          ind_mul_univ D (fun a => (u : ZMod v) * a), smul_smul, hD.1]
        push_cast; rfl
  have hX : ∀ z, (∑ d ∈ D, single d (1 : ℤ)).coeff z = ((D.filter (fun d => d = z)).card : ℤ) :=
    fun z => ind_coeff D (fun d => d) z
  have hXsum : ∀ y, ∑ g : ZMod v, ((D.filter (fun d => d = -g + y)).card : ℤ) = k := by
    intro y
    have e1 : ∀ g : ZMod v, D.filter (fun d => d = -g + y) = D.filter (fun d => y - d = g) := by
      intro g; exact Finset.filter_congr fun d _ => ⟨fun h => by rw [h]; ring, fun h => by rw [← h]; ring⟩
    simp only [e1]; rw [← hD.1]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
  have hPy : ∀ y, ((D.filter (fun d => (u : ZMod v) * d = y)).card : ℤ) =
      ((D.filter (fun d => d = -g0 + y)).card : ℤ) := by
    intro y
    have e := congrArg (fun z : AddMonoidAlgebra ℤ (ZMod v) => z.coeff y) hSX
    rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at e
    simp only [hcoefS, hs', hX, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hXsum,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
    rw [coeff_add, Finsupp.add_apply, coeff_smul_apply, coeff_smul_apply, univ_coeff, ind_coeff,
      smul_eq_mul, smul_eq_mul, mul_one] at e
    have hn0' : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
    apply mul_left_cancel₀ hn0'
    push_cast at e
    linarith
  refine ⟨?_, g0, ?_⟩
  · rw [Int.gcd_natCast_natCast]; exact hcop_t
  · ext y
    simp only [Finset.mem_image]
    rw [Int.cast_natCast, ← hu]
    have h1 : (∃ a ∈ D, (u : ZMod v) * a = y) ↔ 0 < (D.filter (fun d => (u : ZMod v) * d = y)).card := by
      rw [Finset.card_pos, Finset.filter_nonempty_iff]
    have h2 : (∃ a ∈ D, a + g0 = y) ↔ 0 < (D.filter (fun d => d = -g0 + y)).card := by
      rw [Finset.card_pos, Finset.filter_nonempty_iff]
      exact ⟨fun ⟨a, ha, hr⟩ => ⟨a, ha, by rw [← hr]; ring⟩,
        fun ⟨a, ha, hr⟩ => ⟨a, ha, by rw [hr]; ring⟩⟩
    rw [h1, h2]
    have := hPy y
    omega

theorem main : H1 → H2 → OMA.R_multiplier_conjecture_cyclic_difference_sets_R1.H1 := by
  intro h1 h2 v k lam hlk hkv D hD p hp hpn hpv hplam hp2
  by_cases hsm : ∃ m : ℕ, m ∣ k - lam ∧ Nat.Coprime m v ∧ lam < m ∧
      ∀ q : ℕ, q.Prime → q ∣ m → ∃ f : ℕ, (q : ZMod v) ^ f = (p : ZMod v)
  · obtain ⟨m, hm, hcop_m, hlam_m, hpow⟩ := hsm
    exact second_multiplier_core hlk hkv D hD hm hcop_m hlam_m
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpv) hpow
  · by_cases hv : v.Prime
    · exact h1 v k lam hlk hkv hv D hD p hp hpn hpv hplam hp2 (fun m hm hcm hlm hall =>
        hsm ⟨m, hm, hcm, hlm, hall⟩)
    · exact h2 v k lam hlk hkv hv D hD p hp hpn hpv hplam hp2 (fun m hm hcm hlm hall =>
        hsm ⟨m, hm, hcm, hlm, hall⟩)

end OMA.R_multiplier_conjecture_cyclic_difference_sets_R1_H1_R1
