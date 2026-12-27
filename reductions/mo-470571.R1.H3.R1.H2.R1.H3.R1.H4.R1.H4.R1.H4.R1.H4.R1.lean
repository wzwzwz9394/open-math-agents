import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1

private def p (m : ℕ) : ℕ := (2 * m) ^ 4 + 1
private noncomputable def phi (k : ℕ) : ℤ := Polynomial.eval 2 (Polynomial.cyclotomic (8 * k) ℤ)
private def expo (k : ℕ) : ℕ := if k % 4 = 1 then k + 1 else k - 1
private def offset (m k : ℕ) : ℕ :=
  if k % 4 = 1 then m * (p m + 4) else m ^ 3 * (3 * p m + 4)
private def signedOffset (m k : ℕ) : ℤ :=
  if (m / 2 + k / 4) % 2 = 0 then offset m k else -(offset m k : ℤ)
private def liftDifference (m k : ℕ) : ℤ := 2 ^ expo k - signedOffset m k
private def divisor (m : ℕ) : ℤ := (p m : ℤ) ^ 2

private def Dual (m k : ℕ) : Prop :=
  if m % 4 = 1 then
    orderOf (m : ZMod (p m)) = k ∧ (4 * m ^ k + k * p m) % p m ^ 2 = 4
  else
    orderOf (m : ZMod (p m)) = 2 * k ∧ (4 * m ^ k + 4) % p m ^ 2 = k * p m

private structure Residual (m k : ℕ) (c q : ℤ) : Prop where
  m_large : 120000 < m
  m_odd : Odd m
  prime : (p m).Prime
  k_odd : Odd k
  k_large : 181 < k
  totient_large : 80 ≤ k.totient
  k_dvd : k ∣ m ^ 4
  order_two : orderOf (2 : ZMod (p m)) = 8 * k
  dual_congruence : Dual m k
  order_bound : (if k % 4 = 1 then 3 * p m ^ 2 else p m ^ 2) < 2 ^ k
  cyclotomic_quotient : phi k = divisor m * c
  c_large : 1000000 ≤ c
  c_bound : (15 : ℤ) ^ k.totient < c * (2 : ℤ) ^ k
  prime_factors : ∀ r : ℕ, r.Prime → (r : ℤ) ∣ c →
    Odd r ∧ (8 * k ∣ r - 1 ∨
      (r ∣ k ∧ (∀ s : ℕ, s.Prime → s ∣ k → s ≤ r) ∧ ¬ (r : ℤ) ^ 2 ∣ c))
  power_quotient : liftDifference m k = divisor m * q
  q_pos : 0 < q
  q_mod_256 : q % 256 = (-225 * signedOffset m k) % 256
  q_mod_p_minus_one_sq :
    q ≡ (3 - 2 * (p m : ℤ)) * liftDifference m k [ZMOD ((p m : ℤ) - 1) ^ 2]

private lemma bounded_div_of_phi (m k : ℕ) (hk : 0 < k) (hkm : k ∣ m ^ 4)
    (hodd : Odd m) (hp : (p m).Prime)
    (hord : orderOf (2 : ZMod (p m)) = 8 * k)
    (hdvd : divisor m ∣ phi k) :
    p m ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1 := by
  let p' := p m
  have hfactor := Polynomial.cyclotomic.dvd_X_pow_sub_one (8 * k) ℤ
  have hpow : divisor m ∣ (2 : ℤ) ^ (8 * k) - 1 := by
    have hh := Polynomial.eval_dvd (x := (2 : ℤ)) hfactor
    simp [phi] at hdvd
    exact dvd_trans hdvd (by simpa using hh)
  have hsplit : (2 : ℤ) ^ (8 * k) - 1 = (2 ^ (4 * k) - 1) * (2 ^ (4 * k) + 1) := by
    rw [show 8 * k = (4 * k) * 2 by omega, pow_mul]
    ring
  have hnot : ¬ p' ∣ (2 : ℕ) ^ (4 * k) - 1 := by
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ p').mpr hd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 1 ≤ (2 : ℕ))), Nat.cast_pow,
      Nat.cast_one, sub_eq_zero] at hz
    norm_num at hz
    have hh := orderOf_dvd_of_pow_eq_one hz
    rw [hord] at hh
    exact (by omega : ¬ 8 * k ≤ 4 * k) (Nat.le_of_dvd (by omega) hh)
  have hc : Nat.Coprime (p' ^ 2) ((2 : ℕ) ^ (4 * k) - 1) :=
    (hp.coprime_iff_not_dvd.mpr hnot).pow_left 2
  rw [hsplit] at hpow
  have hnat : p' ^ 2 ∣ ((2 : ℕ) ^ (4 * k) - 1) * (2 ^ (4 * k) + 1) := by
    have hcast : ((p' ^ 2 : ℕ) : ℤ) ∣
        ((((2 : ℕ) ^ (4 * k) - 1) * (2 ^ (4 * k) + 1) : ℕ) : ℤ) := by
      push_cast [Nat.one_le_pow _ _ (by decide : 1 ≤ (2 : ℕ))]
      exact hpow
    exact_mod_cast hcast
  have hd := hc.dvd_of_dvd_mul_left hnat
  obtain ⟨t, ht⟩ := hkm
  have hodd_t : Odd t := by
    have hm4 : Odd (m ^ 4) := hodd.pow
    rw [ht, Nat.odd_mul] at hm4
    exact hm4.2
  have hplus := hodd_t.add_dvd_pow_add_pow ((2 : ℤ) ^ (4 * k)) 1
  rw [one_pow, ← pow_mul, show (4 * k) * t = 4 * (k * t) by ring, ← ht] at hplus
  have hN : (2 : ℕ) ^ (4 * k) + 1 ∣ 2 ^ (4 * m ^ 4) + 1 := by exact_mod_cast hplus
  exact dvd_trans hd hN

private lemma primitive_root_of_factor (k r : ℕ) (hk : 0 < k) (hr : r.Prime)
    (hdvd : (r : ℤ) ∣ phi k) :
    IsPrimitiveRoot (2 : ZMod r) (ordCompl[r] (8 * k)) := by
  let : Fact r.Prime := ⟨hr⟩
  let d := ordCompl[r] (8 * k)
  let a := (8 * k).factorization r
  have he : r ^ a * d = 8 * k := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hdnd : ¬r ∣ d := Nat.not_dvd_ordCompl hr (by omega)
  let : NeZero (d : ZMod r) := ⟨fun hz => hdnd ((ZMod.natCast_eq_zero_iff _ _).mp hz)⟩
  have hzPhi : (phi k : ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  have hzRoot : (Polynomial.cyclotomic (8 * k) (ZMod r)).IsRoot 2 := by
    rw [Polynomial.IsRoot.def]
    simpa [phi] using
      (Polynomial.cyclotomic.eval_apply (2 : ℤ) (8 * k) (Int.castRingHom (ZMod r))).trans hzPhi
  rw [← he] at hzRoot
  exact Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hzRoot

private lemma factor_order_half (m k : ℕ) (c q : ℤ) (h : Residual m k c q)
    (r : ℕ) (hr : r.Prime) (hrc : (r : ℤ) ∣ c) :
    (8 ∣ ordCompl[r] (8 * k)) ∧ (2 * ordCompl[r] (8 * k) ∣ r - 1) := by
  have hk : 0 < k := by have := h.k_large; omega
  have hrOdd := (h.prime_factors r hr hrc).1
  have hr2 : r ≠ 2 := by obtain ⟨j, hj⟩ := hrOdd; omega
  let _ : Fact r.Prime := ⟨hr⟩
  let d := ordCompl[r] (8 * k)
  let a := (8 * k).factorization r
  have he : r ^ a * d = 8 * k := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hr8 : ¬r ∣ 8 := by
    intro hd
    have hpow : r ∣ 2 ^ 3 := by simpa using hd
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))
  have hcop : Nat.Coprime 8 (r ^ a) := hr.coprime_pow_of_not_dvd hr8
  have h8d : 8 ∣ d := hcop.dvd_of_dvd_mul_left (he ▸ dvd_mul_right 8 k)
  have hprim : IsPrimitiveRoot (2 : ZMod r) d := by
    apply primitive_root_of_factor k r hk hr
    rw [h.cyclotomic_quotient]
    exact dvd_mul_of_dvd_right hrc _
  have htwo : (2 : ZMod r) ≠ 0 := by
    intro hz
    have hh := hprim.pow_eq_one
    rw [hz, zero_pow (Nat.ordCompl_pos r (by omega : 8 * k ≠ 0)).ne'] at hh
    exact zero_ne_one hh
  have hord := hprim.eq_orderOf
  have hd : d ∣ r - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one htwo
  have hr8one : r % 8 = 1 := by
    have := hr.two_le
    obtain ⟨j, hj⟩ := dvd_trans h8d hd
    omega
  obtain ⟨x, hx⟩ := (ZMod.exists_sq_eq_two_iff hr2).mpr (Or.inl hr8one)
  have hx0 : x ≠ 0 := by
    intro hz
    apply htwo
    simp [hx, hz]
  have hpow : (2 : ZMod r) ^ ((r - 1) / 2) = 1 := by
    rw [hx, ← pow_two, ← pow_mul, show 2 * ((r - 1) / 2) = r - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx0
  have hdiv : d ∣ (r - 1) / 2 := hord ▸ orderOf_dvd_of_pow_eq_one hpow
  obtain ⟨s, hs⟩ := hdiv
  refine ⟨h8d, s, ?_⟩
  rw [mul_assoc, ← hs]
  omega

private lemma regular_factor (m k : ℕ) (c q : ℤ) (h : Residual m k c q)
    (r : ℕ) (hr : r.Prime) (hrc : (r : ℤ) ∣ c) (hrk : ¬ r ∣ k) :
    16 * k ∣ r - 1 := by
  have hr2 : r ≠ 2 := by
    obtain ⟨j, hj⟩ := (h.prime_factors r hr hrc).1
    omega
  have hr8k : ¬ r ∣ 8 * k := by
    intro hd
    rcases hr.dvd_mul.mp hd with hd | hd
    · have hpow : r ∣ 2 ^ 3 := by simpa using hd
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hpow))
    · exact hrk hd
  have hhalf := (factor_order_half m k c q h r hr hrc).2
  simpa only [Nat.factorization_eq_zero_of_not_dvd hr8k, pow_zero, Nat.div_one,
    show 2 * (8 * k) = 16 * k by ring] using hhalf

private lemma congruence_of_factors (N n : ℕ) (hn : 0 < n)
    (h : ∀ r : ℕ, r.Prime → r ∣ n → N ∣ r - 1) :
    n ≡ 1 [MOD N] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst n; exact Nat.ModEq.refl _
    let r := n.minFac
    have hr : r.Prime := Nat.minFac_prime h1
    obtain ⟨t, ht⟩ := Nat.minFac_dvd n
    have htPos : 0 < t := by
      by_contra! h0
      have : t = 0 := by omega
      simp [this] at ht
      omega
    have htLt : t < n := by nlinarith [hr.two_le]
    have hrMod : 1 ≡ r [MOD N] := Nat.modEq_of_dvd' (by have := hr.two_le; omega)
      (h r hr ⟨t, ht⟩)
    have htMod : t ≡ 1 [MOD N] := ih t htLt htPos fun s hs hst =>
      h s hs (ht ▸ dvd_mul_of_dvd_right hst r)
    rw [ht]
    simpa only [mul_one] using hrMod.symm.mul htMod

def H1 : Prop :=
  ∀ m : ℕ, 120000 < m → m ≤ 121000 → Odd m →
    ¬ (((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1)

def H2 : Prop :=
  ∀ (m k r : ℕ) (q : ℤ), 121000 < m → r.Prime → 16 * k ∣ r - 1 →
    Residual m k r q → False

def H3 : Prop :=
  ∀ (m k c : ℕ) (q : ℤ), 121000 < m → (16 * k + 1) ^ 2 ≤ c →
    c ≡ 1 [MOD 16 * k] → (∀ r : ℕ, r.Prime → r ∣ c → ¬ r ∣ k) →
    Residual m k c q → False

def H4 : Prop :=
  ∀ (m k r t : ℕ) (q : ℤ), 121000 < m → r.Prime → r ∣ k →
    2 * ordCompl[r] (8 * k) ∣ r - 1 → 17 ≤ r →
    (∀ s : ℕ, s.Prime → s ∣ k → s ≤ r) →
    16 * k + 1 ≤ t → t ≡ 1 [MOD 16 * k] →
    (∀ s : ℕ, s.Prime → s ∣ t → ¬ s ∣ k) →
    Residual m k (r * t : ℕ) q → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m k c q hc hParent
  obtain ⟨hmLarge, hmOdd, hp, hkOdd, hkLarge, ht, hkd, ho, hdual, hb, hcEq,
    hcLarge, hcBound, hf, hqEq, hqPos, hq256, hqMod⟩ := hParent
  have h : Residual m k c q :=
    ⟨hmLarge, hmOdd, hp, hkOdd, hkLarge, ht, hkd, ho, hdual, hb, hcEq,
      hcLarge, hcBound, hf, hqEq, hqPos, hq256, hqMod⟩
  have hk : 0 < k := by have := h.k_large; omega
  by_cases hm : m ≤ 121000
  · apply h1 m h.m_large hm h.m_odd
    apply bounded_div_of_phi m k hk h.k_dvd h.m_odd h.prime h.order_two
    rw [h.cyclotomic_quotient]
    exact dvd_mul_right _ _
  have hm' : 121000 < m := by omega
  let n := c.toNat
  have hcast : (n : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hn : 1 < n := by omega
  have toInt {r : ℕ} (hd : r ∣ n) : (r : ℤ) ∣ c := by
    rw [← hcast]
    exact_mod_cast hd
  have exceptional {r : ℕ} (hr : r.Prime) (hrn : r ∣ n) (hrk : r ∣ k) :
      (∀ s : ℕ, s.Prime → s ∣ k → s ≤ r) ∧ ¬ (r : ℤ) ^ 2 ∣ c := by
    apply ((h.prime_factors r hr (toInt hrn)).2.resolve_left ?_).2
    intro hdiv
    have hle := Nat.le_of_dvd (show 0 < r - 1 by have := hr.two_le; omega) hdiv
    have hrle := Nat.le_of_dvd hk hrk
    omega
  by_cases hex : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ r ∣ k
  · obtain ⟨r, hr, hrn, hrk⟩ := hex
    obtain ⟨hmax, hsimple⟩ := exceptional hr hrn hrk
    obtain ⟨t, ht⟩ := hrn
    have ht1 : 1 < t := by
      have hrle := Nat.le_of_dvd hk hrk
      have hnLargeZ : 8 * (k : ℤ) + 1 ≤ (n : ℤ) := by rw [hcast]; exact hc
      have hnLarge : 8 * k + 1 ≤ n := by exact_mod_cast hnLargeZ
      by_contra! hle
      rcases show t = 0 ∨ t = 1 by omega with h0 | h1
      · simp [h0] at ht; omega
      · simp [h1] at ht; omega
    have htReg (s : ℕ) (hs : s.Prime) (hst : s ∣ t) : ¬ s ∣ k := by
      intro hsk
      have hsn : s ∣ n := ht ▸ dvd_mul_of_dvd_right hst r
      obtain ⟨hsmax, _⟩ := exceptional hs hsn hsk
      have hrs : r = s := le_antisymm (hsmax r hr hrk) (hmax s hs hsk)
      rw [← hrs] at hst
      apply hsimple
      have hsq : r ^ 2 ∣ n := by rw [ht, sq]; exact Nat.mul_dvd_mul_left _ hst
      rw [← hcast]
      exact_mod_cast hsq
    have htLaw (s : ℕ) (hs : s.Prime) (hst : s ∣ t) : 16 * k ∣ s - 1 :=
      regular_factor m k c q h s hs (toInt (ht ▸ dvd_mul_of_dvd_right hst r)) (htReg s hs hst)
    have htLower : 16 * k + 1 ≤ t := by
      let s := t.minFac
      have hs : s.Prime := Nat.minFac_prime (by omega)
      have hst : s ∣ t := Nat.minFac_dvd t
      have hle := Nat.le_of_dvd (show 0 < s - 1 by have := hs.two_le; omega) (htLaw s hs hst)
      have hstLe := Nat.le_of_dvd (show 0 < t by omega) hst
      omega
    obtain ⟨h8d, hrHalf⟩ := factor_order_half m k c q h r hr (toInt ⟨t, ht⟩)
    have hr17 : 17 ≤ r := by
      have h16 : 16 ∣ r - 1 := dvd_trans (Nat.mul_dvd_mul_left 2 h8d) hrHalf
      have := Nat.le_of_dvd (show 0 < r - 1 by have := hr.two_le; omega) h16
      omega
    apply h4 m k r t q hm' hr hrk hrHalf hr17 hmax htLower
      (congruence_of_factors _ _ (by omega) htLaw) htReg
    simpa only [← ht, hcast] using h
  · have hReg (r : ℕ) (hr : r.Prime) (hrn : r ∣ n) : ¬ r ∣ k :=
      fun hrk => hex ⟨r, hr, hrn, hrk⟩
    have hLaw (r : ℕ) (hr : r.Prime) (hrn : r ∣ n) : 16 * k ∣ r - 1 :=
      regular_factor m k c q h r hr (toInt hrn) (hReg r hr hrn)
    by_cases hp : n.Prime
    · exact h2 m k n q hm' hp (hLaw n hp dvd_rfl) (hcast.symm ▸ h)
    · have hLower : (16 * k + 1) ^ 2 ≤ n := by
        let r := n.minFac
        have hr : r.Prime := Nat.minFac_prime (by omega)
        have hrn : r ∣ n := Nat.minFac_dvd n
        have hrl := Nat.le_of_dvd (show 0 < r - 1 by have := hr.two_le; omega) (hLaw r hr hrn)
        have hsq : r * r ≤ n := by
          have hle := Nat.minFac_le_div (show 0 < n by omega) hp
          exact (Nat.le_div_iff_mul_le hr.pos).mp hle
        nlinarith [Nat.mul_le_mul (show 16 * k + 1 ≤ r by omega)
          (show 16 * k + 1 ≤ r by omega)]
      exact h3 m k n q hm' hLower (congruence_of_factors _ _ (by omega) hLaw) hReg
        (hcast.symm ▸ h)

end OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1
