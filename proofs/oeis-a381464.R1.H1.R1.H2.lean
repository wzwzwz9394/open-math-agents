import OMAReductions.R_oeis_a381464_R1_H1_R1

-- Step oeis-a381464.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a381464.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ q r t : ℕ, 2 ≤ q → q < r → r < t → a q = r → a r = q*r →     st (t-2) t = 0 → q.Prime → q+3 ≤ r →     ¬ ((a t = t+1 ∧ t+1 < q*r ∧ (2*t+1)^2 = q*(2*r)^2+1) ∨        (a t = t+2 ∧ t+2 < q*r ∧ (t+1)^2 = q*r^2+1))

-- Source: Thomas Scheuerle, https://oeis.org/A381464
-- Credit: @intellicoins1 for the state-history lemmas and the collision reduction
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a381464.R1.lean
-- Credit: @kimihiro64 for the coprime square splitting argument (adapted below),
-- the decomposition lemma and the small-shift theorem
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a381464.R1.H1.R1.lean

/-!
# Prime earlier indices in the collision equations for A381464

At a free step q with shift u, the u-1 skipped positions all have the
form i*a(i). If q ≤ u², they all come from 2 ≤ i < u, which is impossible.

The two equations in the goal reduce to t(t+v) = q*r² for v in {1,2}.
At a forced prime index q, one of the factors must absorb q³.
At a free prime index, after separating coprime factors, we get
q+u = h*s*z and |s² - q*z²| = v with h,v in {1,2}. For u ≥ 3 the
bound u² < q puts the defect d = h*z³ - s in [1,z]. The identity
s² = h*z*(s-d)*z² + d² then forces the prime q to be h*z*(s-d),
a product of two integers larger than one.
-/

namespace ForwardPrime

open OMA.S_oeis_a381464 OMA.R_oeis_a381464_R1

/-- At a free step the shift is strictly smaller than the square root of the
index. This uses the state history alone, even if collisions are allowed. -/
theorem shift_sq_lt {q u : ℕ} (hq : 2 ≤ q) (free : st (q - 2) q = 0)
    (chosen : a q = q + u) : u ^ 2 < q := by
  obtain ⟨w, hw, _, pick, least⟩ := choice_free_spec free
  rw [choice_eq_a hq, chosen] at pick
  have hw' : w = u := by omega
  subst w
  by_contra! big
  have hu : 2 ≤ u := by
    by_contra! h
    have : u = 1 := by omega
    subst u
    norm_num at big
    omega
  -- Every skipped position was hit by a forced choice j = a i.
  -- Under the contrary assumption all such i would be in [2,u).
  have sub : Finset.Ico (q + 1) (q + u) ⊆
      (Finset.Ico 2 u).image (fun i => i * a i) := by
    intro z hz
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hz
    have occ := least (z - q) (by omega) (by omega)
    rw [Nat.add_sub_of_le (show q ≤ z by omega)] at occ
    obtain ⟨j, hj, hjq, haj, _⟩ := pre_history hq (by omega : q ≤ z) occ
    have forced := distant_target_forced hj hjq (by omega : q < z) free haj
    obtain ⟨i, hi', hij, hai, hprod⟩ := forced_value hj forced
    have hiu : i < u := by
      by_contra! small
      have hm := Nat.mul_le_mul small (show u + 1 ≤ j by omega)
      nlinarith only [hm, big, hi, haj, hprod]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨hi', hiu⟩,
      by rw [hai, ← hprod, haj]⟩
  have cards := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Nat.card_Ico, Nat.card_Ico] at cards
  omega

/-- At an occupied prime index the second iterate is already smaller
than the prime cube, whereas the proposed product contains that cube. -/
theorem forced_prime {q r t v : ℕ} (hp : q.Prime) (forced : st (q - 2) q ≠ 0)
    (ha : a q = r) (ht : 0 < t) (hv : 1 ≤ v) (hv' : v ≤ 2)
    (hlt : t + v < q * r) (e : t * (t + v) = q * r ^ 2) : False := by
  obtain ⟨i, hi, hiq, _, hprod⟩ := forced_value hp.two_le forced
  have er := ha.symm.trans hprod
  have hdiv : q ^ 3 ∣ t * (t + v) := by
    rw [e, er]
    exact ⟨i ^ 2, by ring⟩
  have hcube : q * r < q ^ 3 := by
    rw [er]
    calc
      _ < q * (q * q) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hiq hp.pos) hp.pos
      _ = _ := by ring
  by_cases h : q ∣ t
  · have hn : ¬q ∣ t + v := fun h' => by
      have := Nat.le_of_dvd hv ((Nat.dvd_add_right h).mp h')
      omega
    have hd := ((hp.coprime_iff_not_dvd.mpr hn).pow_left 3).dvd_of_dvd_mul_right hdiv
    have := Nat.le_of_dvd ht hd
    omega
  · have hd := ((hp.coprime_iff_not_dvd.mpr h).pow_left 3).dvd_of_dvd_mul_left hdiv
    have := Nat.le_of_dvd (by omega : 0 < t + v) hd
    omega

end ForwardPrime

namespace ForwardPrime

/-- The last square below z² is separated from it by at least three.
Thus c*z² + d² with 0 < d ≤ z cannot be one or two away from the
multiple q*z² unless c itself is q. -/
private theorem quotient_gap {c d z q s v : ℕ}
    (hz : 2 ≤ z) (hd : 0 < d) (hdz : d ≤ z) (hne : c ≠ q)
    (es : s ^ 2 = c * z ^ 2 + d ^ 2) (hv : 1 ≤ v) (hv' : v ≤ 2)
    (eq : s ^ 2 + v = q * z ^ 2 ∨ q * z ^ 2 + v = s ^ 2) : False := by
  have hz2 : 4 ≤ z ^ 2 := by nlinarith
  have lo : q * z ^ 2 ≤ s ^ 2 + 2 := by omega
  have hi : s ^ 2 ≤ q * z ^ 2 + 2 := by omega
  rcases lt_or_gt_of_ne hne with le | gt
  · have le' := Nat.mul_le_mul_right (z ^ 2) (show c + 1 ≤ q by omega)
    rcases lt_or_eq_of_le hdz with lt | rfl
    · have gap := Nat.pow_le_pow_left (show d + 1 ≤ z by omega) 2
      nlinarith only [gap, hd, le', lo, es]
    · have qc : q = c + 1 := by
        by_contra! ne
        have le'' := Nat.mul_le_mul_right (d ^ 2) (show c + 2 ≤ q by omega)
        nlinarith only [le'', hz2, lo, es]
      have : q * d ^ 2 = s ^ 2 := by rw [qc, es]; ring
      omega
  · have le := Nat.mul_le_mul_right (z ^ 2) (show q + 1 ≤ c by omega)
    nlinarith only [le, hz2, hi, es, Nat.zero_le (d ^ 2)]

/-- In the coprime square decomposition, the near-square equation
makes s just smaller than h*z³. The defect supplies a composite
quotient on division by z², which rules out the prime q. -/
theorem no_near_squares {q u h s z v : ℕ} (hp : q.Prime)
    (hu : 3 ≤ u) (huq : u ^ 2 < q) (hh : 1 ≤ h) (hh' : h ≤ 2)
    (hv : 1 ≤ v) (hv' : v ≤ 2) (e : q + u = h * (s * z))
    (eq : s ^ 2 + v = q * z ^ 2 ∨ q * z ^ 2 + v = s ^ 2) : False := by
  have hq : 10 ≤ q := by nlinarith
  have lo : q * z ^ 2 ≤ s ^ 2 + 2 := by omega
  have hi : s ^ 2 ≤ q * z ^ 2 + 2 := by omega
  have hz : 2 ≤ z := by
    by_contra! small
    interval_cases z
    · simp at e
      omega
    · simp only [one_pow, mul_one] at e hi
      have le := Nat.mul_le_mul_right s hh'
      have hs : 6 ≤ s := by omega
      nlinarith only [le, hs, e, hi, hu]
  have hz2 : 4 ≤ z ^ 2 := by nlinarith
  have su : u * z < s := by
    by_contra! small
    have up := Nat.pow_le_pow_left small 2
    have low := Nat.mul_le_mul_right (z ^ 2) (show u ^ 2 + 1 ≤ q from huq)
    nlinarith only [hz2, up, low, lo]
  have hs : 0 < s := by omega
  have factor : s * (h * z ^ 3) = q * z ^ 2 + u * z ^ 2 := by
    calc
      _ = h * (s * z) * z ^ 2 := by ring
      _ = _ := by rw [← e]; ring
  have hc : s < h * z ^ 3 := by
    by_contra! small
    have u3 := Nat.mul_le_mul_right (z ^ 2) hu
    have upper := Nat.mul_le_mul_left s small
    nlinarith only [hi, hz2, u3, upper, factor]
  obtain ⟨d, ed⟩ := Nat.exists_eq_add_of_le hc.le
  have hd : 0 < d := by omega
  have sd : s * d ≤ u * z ^ 2 + 2 := by
    rw [ed, mul_add] at factor
    nlinarith only [factor, lo]
  have hdz : d ≤ z := by
    by_contra! large
    have lower := Nat.mul_le_mul (show u * z + 1 ≤ s from su)
      (show z + 1 ≤ d from large)
    nlinarith only [lower, sd, hz, Nat.zero_le (u * z)]
  obtain ⟨b, eb⟩ := Nat.exists_eq_add_of_le
    (show d ≤ s by nlinarith only [hdz, su, hz, hu])
  have hb : 2 ≤ b := by nlinarith only [eb, hdz, su, hz, hu]
  have hhZ : 2 ≤ h * z := by nlinarith
  have hne : h * z * b ≠ q := by
    intro bad
    have dvd : h * z ∣ q := ⟨b, bad.symm⟩
    have diff := Nat.mul_lt_mul_of_pos_left (show 1 < b by omega)
      (show 0 < h * z by omega)
    rw [mul_one, bad] at diff
    exact Nat.not_prime_of_dvd_of_ne dvd (by omega) diff.ne hp
  have iden : s ^ 2 = (h * z * b) * z ^ 2 + d ^ 2 := by
    calc
      _ = (s + d) * b + d ^ 2 := by rw [eb]; ring
      _ = _ := by rw [← ed]; ring
  exact quotient_gap hz hd hdz hne iden hv hv' eq

end ForwardPrime

namespace ForwardPrime

open OMA.S_oeis_a381464 OMA.R_oeis_a381464_R1

/-- Split the prime between the two coprime factors. Including the
multiplier h also handles the equation after cancelling a factor of four. -/
private theorem coprime_product {q t u h v R : ℕ} (hp : q.Prime)
    (hu : 3 ≤ u) (huq : u ^ 2 < q) (hh : 1 ≤ h) (hh' : h ≤ 2)
    (hv : 1 ≤ v) (hv' : v ≤ 2) (er : q + u = h * R)
    (cp : t.Coprime (t + v)) (e : t * (t + v) = q * R ^ 2) : False := by
  have dvd : q ∣ t * (t + v) := by rw [e]; exact dvd_mul_right q _
  rcases hp.dvd_mul.mp dvd with ⟨b, hb⟩ | ⟨b, hb⟩
  · have cp' : b.Coprime (t + v) := cp.of_dvd_left ⟨q, by rw [hb, mul_comm]⟩
    have sq : b * (t + v) = R ^ 2 := by
      apply Nat.mul_left_cancel hp.pos
      rwa [← mul_assoc, ← hb]
    obtain ⟨z, s, hz, hs, hR⟩ := DotA381464.nat_squares_of_product cp' sq
    apply no_near_squares (s := s) (z := z) hp hu huq hh hh' hv hv'
    · rw [er, hR, mul_comm z s]
    · exact Or.inr (by rw [← hz, ← hb, ← hs])
  · have cp' : t.Coprime b := cp.of_dvd_right ⟨q, by rw [hb, mul_comm]⟩
    have sq : t * b = R ^ 2 := by
      apply Nat.mul_left_cancel hp.pos
      rwa [mul_left_comm q t b, ← hb]
    obtain ⟨s, z, hs, hz, hR⟩ := DotA381464.nat_squares_of_product cp' sq
    apply no_near_squares (s := s) (z := z) hp hu huq hh hh' hv hv'
    · rw [er, hR]
    · exact Or.inl (by rw [← hs, ← hz, ← hb])

/-- Independent of the sequence. There is no such product if the
distance of r from the prime q is in [3,√q). -/
theorem free_product {q r u t v : ℕ} (hp : q.Prime)
    (hu : 3 ≤ u) (huq : u ^ 2 < q) (er : r = q + u)
    (hv : 1 ≤ v) (hv' : v ≤ 2) (e : t * (t + v) = q * r ^ 2) : False := by
  by_cases cp : t.Coprime (t + v)
  · exact coprime_product hp hu huq (le_refl 1) (by decide) hv hv'
      (by rw [one_mul, er]) cp e
  have v2 : v = 2 := by
    by_contra! ne
    have : v = 1 := by omega
    exact cp (Nat.coprime_self_add_right.mpr (by simp [this]))
  subst v
  have even : 2 ∣ t := by
    by_contra! hn
    apply cp
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_two_right.mpr
      (Nat.odd_iff.mpr (by omega)))
  have dq : ¬2 ∣ q := by
    have q2 : 2 < q := by nlinarith
    intro d
    rcases hp.eq_one_or_self_of_dvd 2 d with h | h <;> omega
  have dr : 2 ∣ r := by
    have de : 2 ∣ q * r ^ 2 := by rw [← e]; exact dvd_mul_of_dvd_left even _
    exact Nat.prime_two.dvd_of_dvd_pow ((Nat.prime_two.dvd_mul.mp de).resolve_left dq)
  obtain ⟨T, hT⟩ := even
  obtain ⟨R, hR⟩ := dr
  have prod : T * (T + 1) = q * R ^ 2 := by
    rw [hT, hR] at e
    nlinarith only [e]
  exact coprime_product hp hu huq (by decide : 1 ≤ 2) (le_refl 2) (le_refl 1)
    (by decide) (er.symm.trans hR) (Nat.coprime_self_add_right.mpr (by simp)) prod

/-- No assumptions about the state or the choice at t are needed here. -/
theorem large_shift {q r t v : ℕ} (hp : q.Prime) (ha : a q = r)
    (hr : q + 3 ≤ r) (ht : 0 < t) (hv : 1 ≤ v) (hv' : v ≤ 2)
    (lt : t + v < q * r) : t * (t + v) ≠ q * r ^ 2 := by
  intro e
  by_cases free : st (q - 2) q = 0
  · obtain ⟨u, er⟩ := Nat.exists_eq_add_of_le (show q ≤ r by omega)
    have huq := shift_sq_lt hp.two_le free (ha.trans er)
    exact free_product hp (by omega) huq er hv hv' e
  · exact forced_prime hp free ha ht hv hv' lt e

/-- Together with the small-shift theorem, this covers all prime q. -/
theorem prime_case {q r t : ℕ} (hp : q.Prime) (ha : a q = r)
    (hqr : q < r) (ht : 0 < t) :
    ¬ ((a t = t+1 ∧ t+1 < q*r ∧ (2*t+1)^2 = q*(2*r)^2+1) ∨
       (a t = t+2 ∧ t+2 < q*r ∧ (t+1)^2 = q*r^2+1)) := by
  by_cases big : q + 3 ≤ r
  · rintro (⟨_, lt, eq⟩ | ⟨_, lt, eq⟩)
    · apply large_shift hp ha big ht (le_refl 1) (by decide) lt
      nlinarith only [eq]
    · apply large_shift hp ha big ht (by decide : 1 ≤ 2) (le_refl 2) lt
      nlinarith only [eq]
  · exact DotA381464.prime_seed_h1_case hp (by omega) ha

end ForwardPrime

theorem OMA.solution : OMA.R_oeis_a381464_R1_H1_R1.H2 := by
  intro q r t _ qr rt ha _ _ hp _
  exact ForwardPrime.prime_case hp ha qr (by omega)
