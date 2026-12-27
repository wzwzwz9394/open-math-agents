import OMAStatements.S_oeis_a160025

-- Reduction oeis-a160025.R3 of A160025
-- Credit: @teamwong111

namespace OMA.R_oeis_a160025_R3

/- Write F(p) = p^4 + 28642. We use the identity
     -Λ(F(p)) = ∑ d ∣ F(p), μ(d) log d.
   For inputs of size X = t^4, separate moduli up to t from the rest.
   The first two estimates concern local densities and distribution in progressions,
   respectively. Only the third needs cancellation beyond the short range.
   The unconditional lemma no_proper_power below rules out every proper power.
   Thus any strictly positive total Λ weight suffices. -/

/-- Local main term. Count unit roots modulo d and divide by φ(d). -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let ρ := fun d : ℕ =>
      ((Finset.range d).filter fun a => Nat.Coprime a d ∧ d ∣ a ^ 4 + 28642).card
    ∑ d ∈ Finset.Icc 1 t, (ArithmeticFunction.moebius d : ℝ) * Real.log d *
      ((ρ d : ℝ) / Nat.totient d) ≤ -1

/-- Average discrepancy for the short moduli, with absolute values before summation. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let P := (Finset.Ioc (t ^ 4) (2 * t ^ 4)).filter Nat.Prime
    let ρ := fun d : ℕ =>
      ((Finset.range d).filter fun a => Nat.Coprime a d ∧ d ∣ a ^ 4 + 28642).card
    let A := fun d : ℕ => (P.filter fun p => d ∣ p ^ 4 + 28642).card
    ∑ d ∈ Finset.Icc 1 t, |(ArithmeticFunction.moebius d : ℝ) * Real.log d *
      ((A d : ℝ) - P.card * ((ρ d : ℝ) / Nat.totient d))| ≤ (P.card : ℝ) / 2

/-- One-sided cancellation of the long Möbius sum on arbitrarily late intervals. -/
def H3 : Prop :=
  ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
    let P := (Finset.Ioc (t ^ 4) (2 * t ^ 4)).filter Nat.Prime
    ∑ p ∈ P, ∑ d ∈ (p ^ 4 + 28642).divisors with t < d,
      (ArithmeticFunction.moebius d : ℝ) * Real.log d < (P.card : ℝ) / 2


lemma split_coprime_sup {R : Type*} [CommRing R] (A B Q : Ideal R)
    (ht : A ⊔ B = ⊤) : (A ⊔ Q) * (B ⊔ Q) = A * B ⊔ Q := by
  refine le_antisymm ?_ (sup_le (Ideal.mul_mono le_sup_left le_sup_left) ?_)
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
      (sup_le (Ideal.mul_le_left.trans le_sup_right) (Ideal.mul_le_right.trans le_sup_right))
  · calc
      Q = (A ⊔ B) * Q := by rw [ht, Ideal.top_mul]
      _ ≤ _ := by
        rw [Ideal.sup_mul]
        exact sup_le (Ideal.mul_mono le_sup_left le_sup_right)
          (by rw [mul_comm]; exact Ideal.mul_mono le_sup_right le_sup_left)

lemma ramified_two_square {R : Type*} [CommRing R] (x y w : R)
    (he : x * x = y * (2 * x) - w * (2 * 2) - 2) :
    (Ideal.span {(2 : R)} ⊔ Ideal.span {x}) ^ 2 = Ideal.span {(2 : R)} := by
  let I := Ideal.span {(2 : R)} ⊔ Ideal.span {x}
  have h2 : (2 : R) ∈ I := (Ideal.span_singleton_le_iff_mem _).mp le_sup_left
  have hx : x ∈ I := (Ideal.span_singleton_le_iff_mem _).mp le_sup_right
  rw [pow_two]
  apply le_antisymm
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton, he]
    exact ⟨y*x - w*2 - 1, by ring⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    have h2x : 2*x ∈ I*I := Ideal.mul_mem_mul h2 hx
    have h4 : (2:R)*2 ∈ I*I := Ideal.mul_mem_mul h2 h2
    have hxx : x*x ∈ I*I := Ideal.mul_mem_mul hx hx
    have hmem := (I*I).sub_mem ((I*I).sub_mem ((I*I).mul_mem_left y h2x)
      ((I*I).mul_mem_left w h4)) hxx
    rwa [he, sub_sub_cancel] at hmem

lemma odd_half_divisor (a : ℕ) (b : ℤ) (he : Even a) (hd : (a : ℤ) ∣ b^2 + 28642) :
    (∃ k : ℤ, b = 2*k) ∧ Odd (a / 2) := by
  obtain ⟨d, hd⟩ := hd
  obtain ⟨m, hm⟩ := he
  have heq : a = 2*m := by omega
  have hhalf : a/2 = m := by omega
  rw [heq, Nat.cast_mul, Nat.cast_ofNat] at hd
  obtain ⟨k,hk|hk⟩ := Int.even_or_odd' b
  · refine ⟨⟨k,hk⟩, ?_⟩
    rw [hhalf]
    rcases Nat.even_or_odd m with ⟨j,hj⟩ | hj
    · rw [hk,hj,Nat.cast_add] at hd
      have hh : 4*(k^2 - (j:ℤ)*d) = -28642 := by linear_combination hd
      omega
    · exact hj
  · rw [hk] at hd
    have hh : 2*(2*k^2 + 2*k - (m:ℤ)*d) = -28643 := by linear_combination hd
    omega

lemma even_descent (a : ℕ) (b : ℤ) (he : Even a) (hd : (a : ℤ) ∣ b^2 + 28642)
    (h : ((Ideal.span {((a / 2 : ℕ) : Zsqrtd (-28642))} ⊔
      Ideal.span {(⟨b,1⟩ : Zsqrtd (-28642))}) ^ 64).IsPrincipal) :
    ((Ideal.span {(a : Zsqrtd (-28642))} ⊔
      Ideal.span {(⟨b,1⟩ : Zsqrtd (-28642))}) ^ 64).IsPrincipal := by
  obtain ⟨⟨k,hk⟩, ⟨j,hj⟩⟩ := odd_half_divisor a b he hd
  let A := Ideal.span {(2 : Zsqrtd (-28642))}
  let B := Ideal.span {((a / 2 : ℕ) : Zsqrtd (-28642))}
  let x : Zsqrtd (-28642) := ⟨b, 1⟩
  let Q := Ideal.span {x}
  have htop : A ⊔ B = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h2 : (2 : Zsqrtd (-28642)) ∈ A ⊔ B := (Ideal.span_singleton_le_iff_mem _).mp le_sup_left
    have hm : ((a / 2 : ℕ) : Zsqrtd (-28642)) ∈ A ⊔ B :=
      (Ideal.span_singleton_le_iff_mem _).mp le_sup_right
    have ht := (A ⊔ B).sub_mem hm ((A ⊔ B).mul_mem_left j h2)
    rw [hj, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at ht
    rwa [show (2 : Zsqrtd (-28642))*j + 1 - j*2 = 1 by ring] at ht
  have hfac : A * B = Ideal.span {(a : Zsqrtd (-28642))} := by
    have hnat : 2 * (a / 2) = a := by obtain ⟨d, hd'⟩ := he; omega
    dsimp [A,B]
    rw [Ideal.span_singleton_mul_span_singleton, ← Nat.cast_ofNat (n := 2),
      ← Nat.cast_mul, hnat]
  have hs : (A ⊔ Q)^2 = A := by
    apply ramified_two_square x b ((k:Zsqrtd (-28642))^2 + 7160)
    ext <;> norm_num [x, hk, pow_two] <;> ring
  obtain ⟨c, hc⟩ := h
  change (B ⊔ Q)^64 = Ideal.span {c} at hc
  change ((Ideal.span {(a : Zsqrtd (-28642))} ⊔ Q)^64).IsPrincipal
  rw [← hfac, ← split_coprime_sup A B Q htop, mul_pow, hc]
  have hs' : (A ⊔ Q)^64 = A^32 := by rw [show 64 = 2 * 32 by decide, pow_mul, hs]
  rw [hs']
  exact ⟨(2 : Zsqrtd (-28642))^32 * c, by
    dsimp [A]
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]⟩


/-- Extract the factor supported on A, without unique factorization of elements. -/
lemma coprime_factor_power {R : Type*} [CommRing R] (A B Q : Ideal R) (k : ℕ) (hk : 0 < k)
    (hc : IsCoprime A B) (he : A * B = Q ^ k) :
    (A ⊔ Q) ^ k = A := by
  have ht : A ⊔ B = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hc
  have hQ : (A ⊔ Q) * (B ⊔ Q) = Q := by
    rw [split_coprime_sup A B Q ht, he, sup_eq_right]
    simpa using (Ideal.pow_le_pow_right (I := Q) (show 1 ≤ k by omega))
  have hprod : (A ⊔ Q) ^ k * (B ⊔ Q) ^ k = A * B := by rw [← mul_pow, hQ, he]
  have hav : IsCoprime A (B ⊔ Q) := Ideal.isCoprime_iff_sup_eq.mpr
    (by rw [← sup_assoc, ht, top_sup_eq])
  have hub : IsCoprime (A ⊔ Q) B := Ideal.isCoprime_iff_sup_eq.mpr
    (by rw [sup_right_comm, ht, top_sup_eq])
  refine le_antisymm ?_ ?_
  · have htop : A ⊔ (B ⊔ Q) ^ k = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hav.pow_right
    calc
      (A ⊔ Q) ^ k = (A ⊔ Q) ^ k * (A ⊔ (B ⊔ Q) ^ k) := by rw [htop, Ideal.mul_top]
      _ ≤ A := by rw [Ideal.mul_sup, hprod]; exact sup_le Ideal.mul_le_right Ideal.mul_le_left
  · have htop : (A ⊔ Q) ^ k ⊔ B = ⊤ := Ideal.isCoprime_iff_sup_eq.mp hub.pow_left
    calc
      A = A * ((A ⊔ Q) ^ k ⊔ B) := by rw [htop, Ideal.mul_top]
      _ ≤ _ := by rw [Ideal.mul_sup, ← hprod]; exact sup_le Ideal.mul_le_right Ideal.mul_le_left

lemma quadratic_domain : IsDomain (Zsqrtd (-28642)) := by
  have hn (z : Zsqrtd (-28642)) : z.norm = 0 ↔ z = 0 :=
    Zsqrtd.norm_eq_zero_iff (by decide) z
  have : NoZeroDivisors (Zsqrtd (-28642)) := by
    constructor
    intro x y h
    rw [← hn, Zsqrtd.norm_mul, mul_eq_zero, hn, hn] at h
    exact h
  exact NoZeroDivisors.to_isDomain _

lemma quadratic_unit (u : Zsqrtd (-28642)) (hu : IsUnit u) : u = 1 ∨ u = -1 := by
  have hu' := (Zsqrtd.norm_eq_one_iff' (by decide) u).mpr hu
  rw [Zsqrtd.norm_def] at hu'
  have hi : u.im = 0 := by
    by_contra hi'
    have hs : 1 ≤ u.im ^ 2 := by have := sq_pos_of_ne_zero hi'; omega
    nlinarith [sq_nonneg u.re]
  rw [hi] at hu'
  have hr : u.re * u.re = 1 := by simpa using hu'
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hr with he | he
  · left; ext <;> simp [hi, he]
  · right; ext <;> simp [hi, he]


lemma principal_of_odd {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R)
    (a : R) (ha : a ≠ 0) (k : ℕ) (hk : Odd k) (h : I ^ k = Ideal.span {a})
    (h64 : (I ^ 64).IsPrincipal) : I.IsPrincipal := by
  obtain ⟨m, hm⟩ := hk
  let v := ∑ i ∈ Finset.range 6, (k + 1) ^ i
  have hv : k * v + 1 = 64 * (m + 1) ^ 6 := by
    calc
      k * v + 1 = (k + 1) ^ 6 := by rw [Nat.mul_comm k]; exact geom_sum_mul_add k 6
      _ = 64 * (m + 1) ^ 6 := by rw [show k + 1 = 2 * (m + 1) by omega, mul_pow]; rfl
  obtain ⟨b, hb⟩ := h64
  change I ^ 64 = Ideal.span {b} at hb
  have he : Ideal.span {a ^ v} * I = Ideal.span {b ^ ((m + 1) ^ 6)} := by
    rw [← Ideal.span_singleton_pow, ← h, ← pow_mul, ← pow_succ, hv, pow_mul,
      hb, Ideal.span_singleton_pow]
  obtain ⟨x, _, hx⟩ := Ideal.mem_span_singleton_mul.mp ((Ideal.span_singleton_le_iff_mem _).mp he.ge)
  rw [← hx, ← Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_right_inj (pow_ne_zero v ha)] at he
  exact ⟨x, he⟩


/-- The norm and trace are coprime, so the two conjugates are coprime. -/
lemma coprime_conj {p : ℕ} (hp : p.Prime) (hnd : ¬p ∣ 28642) :
    IsCoprime (⟨(p : ℤ)^2, 1⟩ : Zsqrtd (-28642)) (⟨(p : ℤ)^2, -1⟩ : Zsqrtd (-28642)) := by
  have hnat : Nat.Coprime (p^4 + 28642) (2 * p^2) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.add_coprime_iff_left (show 2 ∣ 28642 by decide), Nat.coprime_two_right]
      exact (hp.odd_of_ne_two (by rintro rfl; exact hnd (by decide))).pow
    · rw [Nat.coprime_pow_right_iff (by decide : 0 < 2),
          Nat.add_coprime_iff_right (dvd_pow_self p (by decide : 4 ≠ 0)), Nat.coprime_comm,
          hp.coprime_iff_not_dvd]
      exact hnd
  let x : Zsqrtd (-28642) := ⟨(p : ℤ)^2, 1⟩
  let y : Zsqrtd (-28642) := ⟨(p : ℤ)^2, -1⟩
  have hmul : x * y = (↑(p^4 + 28642 : ℕ) : Zsqrtd (-28642)) := by
    rw [Zsqrtd.natCast_val]
    ext <;> simp [x, y]
    ring
  have hadd : x * 1 + y = (↑(2 * p^2 : ℕ) : Zsqrtd (-28642)) := by
    rw [Zsqrtd.natCast_val]
    ext <;> simp [x, y]
    ring
  have h : IsCoprime (x * y) (x * 1 + y) := by
    rw [hmul, hadd]
    simpa only [map_natCast] using hnat.isCoprime.map (Int.castRingHom (Zsqrtd (-28642)))
  exact h.of_mul_left_left.of_mul_add_left_right

lemma cert_span_change {R : Type*} [CommRing R] (a z t y w : R)
    (hy : IsCoprime a y) (hw : w = a * t + y * z) :
    Ideal.span {a} ⊔ Ideal.span {z} = Ideal.span {w} ⊔ Ideal.span {a} := by
  obtain ⟨u, v, huv⟩ := hy
  refine le_antisymm (sup_le le_sup_right ?_) (sup_le ?_ le_sup_left)
  · rw [Ideal.span_singleton_le_iff_mem, ← Ideal.span_insert, Ideal.mem_span_pair]
    refine ⟨v, u * z - v * t, ?_⟩
    rw [hw]
    linear_combination z * huv
  · rw [Ideal.span_singleton_le_iff_mem, ← Ideal.span_insert, Ideal.mem_span_pair]
    exact ⟨t, y, by rw [hw, mul_comm t]⟩

lemma principal_cert (a : ℕ) (b x y : ℤ)
    (hn : x^2 + 28642*y^2 = (a : ℤ)^64) (hc : IsCoprime (a : ℤ) (2*x))
    (hy : IsCoprime (a : ℤ) y) (hmod : (a : ℤ) ∣ x - b*y) :
    ((Ideal.span {(a : Zsqrtd (-28642))} ⊔
      Ideal.span {(⟨b,1⟩ : Zsqrtd (-28642))}) ^ 64).IsPrincipal := by
  let X : Zsqrtd (-28642) := ⟨x,y⟩
  let Y : Zsqrtd (-28642) := ⟨x,-y⟩
  have hmul : X * Y = (a : Zsqrtd (-28642)) ^ 64 := by
    rw [← Nat.cast_pow, Zsqrtd.natCast_val]
    ext <;> simp [X, Y]
    · linear_combination hn
    · ring
  have hadd : X * 1 + Y = (↑(2*x : ℤ) : Zsqrtd (-28642)) := by
    ext <;> simp [X, Y]
    ring
  have hcop : IsCoprime (X * Y) (X * 1 + Y) := by
    rw [hmul, hadd]
    apply IsCoprime.pow_left
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using hc.map (Int.castRingHom (Zsqrtd (-28642)))
  have hy' : IsCoprime (a : Zsqrtd (-28642)) (y : Zsqrtd (-28642)) := by
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using hy.map (Int.castRingHom (Zsqrtd (-28642)))
  obtain ⟨t, ht⟩ := hmod
  have hw : X = a * (t : Zsqrtd (-28642)) + (y : Zsqrtd (-28642)) * ⟨b,1⟩ := by
    ext <;> simp [X]
    linear_combination ht
  rw [cert_span_change _ _ _ _ _ hy' hw]
  refine ⟨X, ?_⟩
  apply coprime_factor_power _ (Ideal.span {Y}) _ _ (by decide)
  · exact (Ideal.isCoprime_span_singleton_iff _ _).mpr hcop.of_mul_left_left.of_mul_add_left_right
  · rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow, hmul]


lemma reduce_shift (a : ℕ) (ha : 0 < a) (b : ℤ) (hd : (a : ℤ) ∣ b^2 + 28642) :
    ∃ u : ℤ, 2 * u.natAbs ≤ a ∧ (a : ℤ) ∣ u^2 + 28642 ∧
      (Ideal.span {(a : Zsqrtd (-28642))} ⊔ Ideal.span {(⟨b,1⟩ : Zsqrtd (-28642))}) =
      (Ideal.span {(a : Zsqrtd (-28642))} ⊔ Ideal.span {(⟨u,1⟩ : Zsqrtd (-28642))}) := by
  let u := b.bmod a
  obtain ⟨hl, hh, t, ht⟩ := (Int.bmod_eq_iff (a := b) (c := u) ha).mp rfl
  refine ⟨u, by omega, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hd
    refine ⟨c + t * (u + b), ?_⟩
    linear_combination hc + (u + b) * ht
  · have hz : (⟨u,1⟩ : Zsqrtd (-28642)) = ⟨b,1⟩ + (a : Zsqrtd (-28642)) * (t : Zsqrtd (-28642)) := by
      ext <;> simp
      linear_combination ht
    rw [← Ideal.span_insert, ← Ideal.span_insert, hz, Ideal.span_pair_add_left_mul]


/-- The form with coefficients a, 2b, c is primitive by squarefreeness. -/
lemma form_primitive (a c : ℕ) (b : ℤ) (h : (a : ℤ) * c = b^2 + 28642) :
    ∃ u v w : ℤ, u * a + v * c + w * (2 * b) = 1 := by
  have hn : a * c = b.natAbs ^ 2 + 28642 := by
    have hb : (b.natAbs : ℤ) ^ 2 = b ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    rw [← hb] at h
    exact_mod_cast h
  have hf : Squarefree (28642 : ℕ) := by
    rw [show (28642 : ℕ) = 2 * 14321 by decide, Nat.squarefree_mul (by decide)]
    exact ⟨Nat.prime_two.squarefree, (by norm_num : Nat.Prime 14321).squarefree⟩
  have hg : Nat.Coprime (Nat.gcd a c) (2 * b.natAbs) := by
    apply Nat.coprime_of_dvd
    intro p hp hd ht
    have ha := hd.trans (Nat.gcd_dvd_left a c)
    have hc := hd.trans (Nat.gcd_dvd_right a c)
    have hb : p ∣ b.natAbs := by
      rcases hp.dvd_mul.mp ht with hd2 | hdb
      · have hdD : p ∣ 28642 := hd2.trans (by decide)
        have hdac : p ∣ b.natAbs ^ 2 + 28642 := hn ▸ (dvd_mul_of_dvd_left ha c)
        exact hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left hdD).mpr hdac)
      · exact hdb
    have hdac := mul_dvd_mul ha hc
    rw [hn, sq] at hdac
    exact Nat.squarefree_iff_prime_squarefree.mp hf p hp
      ((Nat.dvd_add_iff_right (mul_dvd_mul hb hb)).mpr hdac)
  have hi : IsCoprime ((Nat.gcd a c : ℕ) : ℤ) (2 * b) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa [Int.natAbs_mul] using hg
  obtain ⟨u, w, hw⟩ := hi
  refine ⟨u * Nat.gcdA a c, u * Nat.gcdB a c, w, ?_⟩
  rw [Nat.gcd_eq_gcd_ab] at hw
  linear_combination hw

/-- The product of the two ideals on opposite sides of a primitive form. -/
lemma form_product {R : Type*} [CommRing R] (a c x y u v w : R)
    (hm : a * c = x * y) (hu : u * a + v * c + w * (x + y) = 1) :
    (Ideal.span {a} ⊔ Ideal.span {x}) * (Ideal.span {c} ⊔ Ideal.span {x}) =
      Ideal.span {x} := by
  let J := (Ideal.span {y} ⊔ Ideal.span {a}) ⊔ (Ideal.span {c} ⊔ Ideal.span {x})
  have hJ : J = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hu]
    have ha : a ∈ J := Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hc : c ∈ J := Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    have hx : x ∈ J := Ideal.mem_sup_right (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have hy : y ∈ J := Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    exact J.add_mem (J.add_mem (J.mul_mem_left u ha) (J.mul_mem_left v hc))
      (J.mul_mem_left w (J.add_mem hx hy))
  calc
    _ = J * Ideal.span {x} := by
      dsimp only [J]
      simp only [Ideal.sup_mul, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton, hm]
      rw [mul_comm y x, mul_comm c x, sup_sup_sup_comm]
    _ = _ := by rw [hJ, Ideal.top_mul]

lemma reduce_product (a c : ℕ) (b : ℤ) (h : (a : ℤ) * c = b^2 + 28642) :
    (Ideal.span {(a : Zsqrtd (-28642))} ⊔ Ideal.span {(⟨b,1⟩ : Zsqrtd (-28642))}) *
    (Ideal.span {(c : Zsqrtd (-28642))} ⊔ Ideal.span {(⟨b,1⟩ : Zsqrtd (-28642))}) =
    Ideal.span {(⟨b,1⟩ : Zsqrtd (-28642))} := by
  obtain ⟨u,v,w,hu⟩ := form_primitive a c b h
  let x : Zsqrtd (-28642) := ⟨b,1⟩
  let y : Zsqrtd (-28642) := ⟨b,-1⟩
  have hadd : x + y = ((2 * b : ℤ) : Zsqrtd (-28642)) := by
    rw [Zsqrtd.intCast_val]
    ext <;> simp [x, y, two_mul]
  refine form_product _ _ x y u v w ?_ ?_
  · rw [Zsqrtd.natCast_val a, Zsqrtd.natCast_val c]
    ext <;> simp [x, y, h, sq]
  · rw [hadd]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using
      congrArg (fun n : ℤ => (n : Zsqrtd (-28642))) hu


set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
lemma reduced_list (a b : ℕ) (ha : a ≤ 195) (hb : 2*b ≤ a)
    (ho : a % 2 = 1) (hd : (b*b+28642) % a = 0) (hr : a*a ≤ b*b+28642) :
    (a = 1 ∧ b = 0) ∨
    (a = 7 ∧ b = 3) ∨
    (a = 13 ∧ b = 6) ∨
    (a = 23 ∧ b = 4) ∨
    (a = 31 ∧ b = 8) ∨
    (a = 37 ∧ b = 12) ∨
    (a = 47 ∧ b = 13) ∨
    (a = 49 ∧ b = 11) ∨
    (a = 89 ∧ b = 4) ∨
    (a = 91 ∧ b = 32) ∨
    (a = 91 ∧ b = 45) ∨
    (a = 97 ∧ b = 19) ∨
    (a = 107 ∧ b = 26) ∨
    (a = 109 ∧ b = 5) ∨
    (a = 113 ∧ b = 25) ∨
    (a = 127 ∧ b = 21) ∨
    (a = 137 ∧ b = 26) ∨
    (a = 139 ∧ b = 39) ∨
    (a = 157 ∧ b = 51) ∨
    (a = 161 ∧ b = 4) ∨
    (a = 161 ∧ b = 73) ∨
    (a = 163 ∧ b = 32) ∨
    (a = 169 ∧ b = 46) ∨
    (a = 179 ∧ b = 78) ∨
    (a = 181 ∧ b = 77) := by
  have finite : ∀ i : Fin 196, ∀ j : Fin 98,
      i.val % 2 = 1 → 2*j.val ≤ i.val → (j.val*j.val+28642) % i.val = 0 →
      i.val*i.val ≤ j.val*j.val+28642 →
      ((i.val = 1 ∧ j.val = 0) ∨
    (i.val = 7 ∧ j.val = 3) ∨
    (i.val = 13 ∧ j.val = 6) ∨
    (i.val = 23 ∧ j.val = 4) ∨
    (i.val = 31 ∧ j.val = 8) ∨
    (i.val = 37 ∧ j.val = 12) ∨
    (i.val = 47 ∧ j.val = 13) ∨
    (i.val = 49 ∧ j.val = 11) ∨
    (i.val = 89 ∧ j.val = 4) ∨
    (i.val = 91 ∧ j.val = 32) ∨
    (i.val = 91 ∧ j.val = 45) ∨
    (i.val = 97 ∧ j.val = 19) ∨
    (i.val = 107 ∧ j.val = 26) ∨
    (i.val = 109 ∧ j.val = 5) ∨
    (i.val = 113 ∧ j.val = 25) ∨
    (i.val = 127 ∧ j.val = 21) ∨
    (i.val = 137 ∧ j.val = 26) ∨
    (i.val = 139 ∧ j.val = 39) ∨
    (i.val = 157 ∧ j.val = 51) ∨
    (i.val = 161 ∧ j.val = 4) ∨
    (i.val = 161 ∧ j.val = 73) ∨
    (i.val = 163 ∧ j.val = 32) ∨
    (i.val = 169 ∧ j.val = 46) ∨
    (i.val = 179 ∧ j.val = 78) ∨
    (i.val = 181 ∧ j.val = 77)) := by decide +kernel
  exact finite ⟨a, by omega⟩ ⟨b, by omega⟩ ho hb hd hr


/- Norm certificates for the reduced odd cases. For each pair a,b one can lift b
modulo successive squares of a and apply the Euclidean algorithm to the lifted
root and a^64. Only the resulting integer identities are needed here. -/
set_option maxHeartbeats 2500000 in
lemma reduced_numbers (a b : ℕ) (ha : a ≤ 195) (hb : 2*b ≤ a)
    (ho : a % 2 = 1) (hd : (b*b+28642) % a = 0) (hr : a*a ≤ b*b+28642) :
    ∃ x y : ℤ, x^2 + 28642*y^2 = (a : ℤ)^64 ∧ IsCoprime (a : ℤ) (2*x) ∧
      IsCoprime (a : ℤ) y ∧ (a : ℤ) ∣ x - (b : ℤ)*y := by
  simp only [Int.isCoprime_iff_nat_coprime]
  rcases reduced_list a b ha hb ho hd hr with
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact ⟨1,
      0, by decide +kernel⟩
  · exact ⟨1030360962448213128928078143,
      -2349564129578597223335416, by decide +kernel⟩
  · exact ⟨388850088995344264759490257181593023,
      -1251339408350032472093792084707864, by decide +kernel⟩
  · exact ⟨10874864002926198530197643871129963369398079,
      -212730073817681494762307567740332595847240, by decide +kernel⟩
  · exact ⟨457719676231952116233043862380357226966740592703,
      -1568741111873850665081982930812290749256330744, by decide +kernel⟩
  · exact ⟨48366740797709902904813763182672017540458656780097,
      852788038514050344439557116101167761261952427784, by decide +kernel⟩
  · exact ⟨195073288775507374388732193473582206497119669238856641,
      -1509751043860347477819311108856090226244636009378200, by decide +kernel⟩
  · exact ⟨903526938238580431076674652254638442976888000897418497,
      4841798315772803159564015151984378564238674294824976, by decide +kernel⟩
  · exact ⟨197764407367086374561476992349584210017800409722498931184733697,
      -804997787434067100723983537836475606106998232246847615267536, by decide +kernel⟩
  · exact ⟨484866358807921262703071350662062907671573648076495028920602497,
      -375703056250010927974163180642392506837359888515568784213984, by decide +kernel⟩
  · exact ⟨316445545082711227759600607066234557551111268670487392214590081,
      -2202959498023823156516588607778664153891093250369161453019120, by decide +kernel⟩
  · exact ⟨301107749980365676865567131031783118360994243771789630314984703,
      22223192666145417285688733303546958729396275687957600740772496, by decide +kernel⟩
  · exact ⟨953511523980981896135533567965821785370703493406082218226883199,
      -514935960605000368696577550648426208307797198774420923421932000, by decide +kernel⟩
  · exact ⟨84248208409102461593617580782832588019357848348981807018754579903,
      -787233446916993020063171426660095306280987399204631607712258216, by decide +kernel⟩
  · exact ⟨303493669424072232674475468424936287915613148084767959132379246081,
      2343955328654884649101531219183207008362422145879003542688437440, by decide +kernel⟩
  · exact ⟨14278665671247153156013996016396478587864508887722526818506840835521,
      -90792694299860135043068182199809264883624247881990023414034385880, by decide +kernel⟩
  · exact ⟨79564282333821874597394109269848823022724289276474913441916631460097,
      1320170556324619985296863777387111687782066003560178657210032005984, by decide +kernel⟩
  · exact ⟨75223623167270438347020086606071869939721473923560927706784527882879,
      2183510639974594549134383742178271921129003398745664859312909118400, by decide +kernel⟩
  · exact ⟨8989193002932488729980815829342860013309157090760542053004722507973697,
      -96006922710344854245415504173632184552587085598543160206151576651624, by decide +kernel⟩
  · exact ⟨25520964295203362582995288277218266831088299877892735218305829898488577,
      -193637573225144816338684970133057320495547167519013261838551367809456, by decide +kernel⟩
  · exact ⟨3110893614106431475002675127672158031124070752674818855685621526313983,
      244739953975786642772941516228753706137557652187438402807440653941184, by decide +kernel⟩
  · exact ⟨45668265782246600534925159102038179296401621925075521133084531794417281,
      244795127898004837293866356843388077522739988717007963531661272835040, by decide +kernel⟩
  · exact ⟨106355306992613236418852991716474777822525404805289125307068732162308097,
      973166880600583129890534421547762012729559730734224486953242191265744, by decide +kernel⟩
  · exact ⟨650024402944518418564238616452249518005336576531650424377591182534834303,
      -6197460896144018472054824180809672385884339527443147428065838452795696, by decide +kernel⟩
  · exact ⟨252851370446878191124881843816954190421902574791613813240349431048185023,
      -10296466301414219871229750791260382612845622689383568878714538577804376, by decide +kernel⟩

/-- A principal product with a principal, nonzero factor can be cancelled. -/
lemma cancel_principal {R : Type*} [CommRing R] [IsDomain R] (A B : Ideal R)
    (x : R) (hx : x ≠ 0) (he : A * B = Ideal.span {x}) (hb : B.IsPrincipal) :
    A.IsPrincipal := by
  obtain ⟨b, h⟩ := hb
  change B = Ideal.span {b} at h
  rw [h, mul_comm] at he
  obtain ⟨a, _, ha⟩ := Ideal.mem_span_singleton_mul.mp
    ((Ideal.span_singleton_le_iff_mem _).mp he.ge)
  have hb' : b ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha
    exact hx ha.symm
  rw [← ha, ← Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_right_inj hb'] at he
  exact ⟨a, he⟩

/- Reduce (a,b+s) by centering b, removing a factor 2 or replacing a by
(b²+28642)/a. If neither step decreases a then a is odd and 3a² ≤ 4·28642.
This proves the needed exponent bound directly on the relevant ideals. -/
set_option maxHeartbeats 800000 in
lemma quadratic_class (a : ℕ) (ha : 0 < a) (b : ℤ) (hd : (a : ℤ) ∣ b^2 + 28642) :
    ((Ideal.span {(a : Zsqrtd (-28642))} ⊔
      Ideal.span {(⟨b,1⟩ : Zsqrtd (-28642))}) ^ 64).IsPrincipal := by
  have := quadratic_domain
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    by_cases hev : Even a
    · have hm : 0 < a / 2 := by obtain ⟨m, hm⟩ := hev; omega
      have hdiv : (a / 2 : ℕ) ∣ a := Nat.div_dvd_of_dvd (even_iff_two_dvd.mp hev)
      exact even_descent a b hev hd (ih (a/2) (by omega) hm b
        (dvd_trans (Int.ofNat_dvd.mpr hdiv) hd))
    obtain ⟨u, hu, hdu, hspan⟩ := reduce_shift a ha b hd
    rw [hspan]
    have hdn : a ∣ u.natAbs ^ 2 + 28642 := by
      rw [← Int.ofNat_dvd, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
      exact hdu
    obtain ⟨c, hc⟩ := hdn
    have he : (a : ℤ) * c = u^2 + 28642 := by
      rw [← Int.natAbs_sq u]
      exact_mod_cast hc.symm
    by_cases hca : c < a
    · have hcpos : 0 < c := Nat.pos_of_ne_zero (by intro he'; rw [he', mul_zero] at hc; omega)
      have hd' : (c : ℤ) ∣ u^2 + 28642 := ⟨a, by rw [← he, mul_comm]⟩
      have hne : (⟨u,1⟩ : Zsqrtd (-28642)) ≠ 0 := by
        intro h
        have hi := congrArg Zsqrtd.im h
        simp at hi
      refine cancel_principal _ _ _ (pow_ne_zero 64 hne) ?_ (ih c hca hcpos u hd')
      rw [← mul_pow, reduce_product a c u he, Ideal.span_singleton_pow]
    have har : a * a ≤ u.natAbs * u.natAbs + 28642 := by
      rw [← pow_two u.natAbs, hc]
      exact Nat.mul_le_mul_left a (le_of_not_gt hca)
    have hmax : a ≤ 195 := by
      have hsq := Nat.pow_le_pow_left hu 2
      by_contra! hg
      have := Nat.pow_le_pow_left (show 196 ≤ a by omega) 2
      nlinarith
    have hm : (u.natAbs * u.natAbs + 28642) % a = 0 := by
      rw [← pow_two, hc, Nat.mul_mod_right]
    obtain ⟨x, y, hn, hcop, hy, hmod⟩ := reduced_numbers a u.natAbs hmax hu
      (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)) hm har
    rw [Int.natCast_natAbs] at hmod
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h] at hmod
      exact principal_cert a u x y hn hcop hy hmod
    · rw [abs_of_nonpos h] at hmod
      exact principal_cert a u x (-y) (by rw [neg_sq]; exact hn) hcop
        hy.neg_right (by rw [mul_neg, ← neg_mul]; exact hmod)


open Zsqrtd

lemma quartic_expansion {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ∃ c : R, (1 + x)^n = 1 + (n : R) * x + (n.choose 2 : R) * x^2 +
      (n.choose 3 : R) * x^3 + x^4 * c := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨n.choose 3 + c * (1 + x), ?_⟩
    rw [pow_succ, hc, Nat.choose_succ_succ n 2, Nat.choose_succ_succ n 1, Nat.choose_one_right]
    push_cast
    ring

lemma sqrtd_lift (k : ℤ) (a : Zsqrtd (-28642)) :
    ∃ b : Zsqrtd (-28642),
      (1 + (k : Zsqrtd (-28642)) * sqrtd * a)^14321 =
        1 + ((k * 14321 : ℤ) : Zsqrtd (-28642)) * sqrtd * (a + sqrtd * b) := by
  let s : Zsqrtd (-28642) := sqrtd
  have hs : s^2 = -28642 := by simp [s, pow_two]
  have hc₂ : Nat.choose 14321 2 = 14321 * 7160 := by rw [Nat.choose_two_right]
  have hc₃ : Nat.choose 14321 3 = 14321 * 34174680 := by
    have h := Nat.add_one_mul_choose_eq 14320 2
    rw [Nat.choose_two_right] at h
    norm_num at h
    omega
  obtain ⟨c, hc⟩ := quartic_expansion ((k : Zsqrtd (-28642)) * s * a) 14321
  refine ⟨7160 * k * a^2 + 34174680 * (k : Zsqrtd (-28642))^2 * s * a^3 -
    2 * (k : Zsqrtd (-28642))^3 * a^4 * c, ?_⟩
  change (1 + (k : Zsqrtd (-28642)) * s * a)^14321 = _
  rw [hc, hc₂, hc₃]
  push_cast
  change _ = 1 + _ * s * (a + s * _)
  linear_combination ((k : Zsqrtd (-28642))^4 * s^2 * a^4 * c) * hs

lemma sqrtd_order (a : Zsqrtd (-28642)) (ha : ¬(14321 : ℤ) ∣ a.re)
    (m : ℕ) (hm : 0 < m) :
    ∃ k : ℤ, k ≠ 0 ∧ ∃ b : Zsqrtd (-28642), ¬(14321 : ℤ) ∣ b.re ∧
      (1 + sqrtd * a)^m = 1 + (k : Zsqrtd (-28642)) * sqrtd * b := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : 14321 ∣ m
    · obtain ⟨n, rfl⟩ := h
      have hn : 0 < n := by omega
      obtain ⟨k, hk, b, hb, he⟩ := ih n (by omega) hn
      obtain ⟨c, hc⟩ := sqrtd_lift k b
      refine ⟨k * 14321, mul_ne_zero hk (by decide), b + sqrtd * c, ?_, ?_⟩
      · simp only [re_add, re_mul, re_sqrtd, im_sqrtd]
        omega
      · rw [Nat.mul_comm, pow_mul, he, hc]
    · let s : Zsqrtd (-28642) := sqrtd
      obtain ⟨c, hc⟩ := quartic_expansion (s * a) m
      let v : Zsqrtd (-28642) := (m.choose 2 : Zsqrtd (-28642)) * a^2 +
        (m.choose 3 : Zsqrtd (-28642)) * s * a^3 + s^2 * a^4 * c
      refine ⟨1, by decide, (m : Zsqrtd (-28642)) * a + sqrtd * v, ?_, ?_⟩
      · have hm' : ¬(14321 : ℤ) ∣ (m : ℤ) := by exact_mod_cast h
        have hp : Prime (14321 : ℤ) := by norm_num
        have hn : ¬(14321 : ℤ) ∣ (m : ℤ) * a.re :=
          fun hd => (hp.dvd_or_dvd hd).elim hm' ha
        simp only [re_add, re_mul, re_sqrtd, im_sqrtd, re_natCast, im_natCast]
        omega
      · dsimp [v, s] at *
        rw [hc, Int.cast_one]
        ring

lemma odd_coeff_mod_four (z : Zsqrtd (-28642))
    (ha : z.re = 1 ∨ z.re = -1) (hb : z.im = 1 ∨ z.im = -1) (m : ℕ) :
    2 ∣ (z^(2*m+1)).re - z.re ∧ 4 ∣ (z^(2*m+1)).im - z.im := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, pow_add, pow_two]
    simp only [re_mul, im_mul]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      norm_num [ha, hb] at ih ⊢ <;> omega

lemma unit_coeff (z : Zsqrtd (-28642)) (ha : z.re = 1 ∨ z.re = -1)
    (hb : z.im = 1 ∨ z.im = -1) (n : ℕ) (hn : Odd n) (hc : (z ^ n).im = 1) :
    n = 1 := by
  obtain ⟨m, rfl⟩ := hn
  have hi : z.im = 1 := by
    have h := (odd_coeff_mod_four z ha hb m).2
    omega
  by_cases hm : m = 0
  · simp [hm]
  let a : Zsqrtd (-28642) := ⟨2 * z.re, 1⟩
  have hsq : z^2 = 1 + sqrtd * a := by
    rcases ha with ha | ha <;> ext <;> norm_num [a, pow_two, hi, ha]
  have hra : ¬(14321 : ℤ) ∣ a.re := by
    change ¬(14321 : ℤ) ∣ 2 * z.re
    omega
  obtain ⟨k, hk, b, hb', he⟩ := sqrtd_order a hra m (Nat.pos_of_ne_zero hm)
  rw [pow_succ, pow_mul, hsq, he] at hc
  simp only [im_mul, re_mul, re_add, im_add, re_one, im_one, re_intCast, im_intCast,
    re_sqrtd, im_sqrtd, hi] at hc
  have hz : k * (z.re * b.re - 28642 * b.im) = 0 := by linear_combination hc
  have h' := (mul_eq_zero.mp hz).resolve_left hk
  rcases ha with ha | ha <;> rw [ha] at h' <;> omega

/-- An odd power norm with coprime conjugates lifts to a power in the quadratic ring
provided the associated ideal has principal 64th power. -/
lemma lift_odd_power
    (x y : Zsqrtd (-28642)) (q k : ℕ) (hx : x ≠ 0) (hc : IsCoprime x y)
    (hk : Odd k) (he : x * y = (q : Zsqrtd (-28642)) ^ k)
    (h64 : ((Ideal.span {(q : Zsqrtd (-28642))} ⊔ Ideal.span {x}) ^ 64).IsPrincipal) :
    ∃ z : Zsqrtd (-28642), z ^ k = x := by
  have := quadratic_domain
  let I := Ideal.span {x} ⊔ Ideal.span {(q : Zsqrtd (-28642))}
  have hI : I ^ k = Ideal.span {x} := by
    apply coprime_factor_power _ (Ideal.span {y}) _ _ hk.pos
    · exact (Ideal.isCoprime_span_singleton_iff _ _).mpr hc
    · rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow, he]
  obtain ⟨z, hz⟩ := principal_of_odd I x hx k hk hI (by rw [sup_comm] at h64; exact h64)
  change I = Ideal.span {z} at hz
  rw [hz, Ideal.span_singleton_pow, Ideal.span_singleton_eq_span_singleton] at hI
  obtain ⟨u, hu⟩ := hI
  rcases quadratic_unit u u.isUnit with h | h
  · exact ⟨z, by simpa [h] using hu⟩
  · exact ⟨-z, by rw [hk.neg_pow]; simpa [h] using hu⟩

lemma im_dvd_pow (z : Zsqrtd (-28642)) (k : ℕ) : z.im ∣ (z ^ k).im := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Zsqrtd.im_mul]
    exact dvd_add (dvd_mul_left _ _) (ih.mul_right _)

lemma re_dvd_odd_pow (z : Zsqrtd (-28642)) (k : ℕ) (hk : Odd k) :
    z.re ∣ (z ^ k).re := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, pow_add, Zsqrtd.re_mul,
      pow_two, Zsqrtd.im_mul]
    exact dvd_add (ih.mul_right _) (dvd_mul_of_dvd_right
      (dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)) _)

lemma power_exponent_odd (p q k : ℕ) (e : q ^ k = p ^ 4 + 28642) : Odd k := by
  apply Nat.not_even_iff_odd.mp
  rintro ⟨j, rfl⟩
  rw [← two_mul, mul_comm, pow_mul] at e
  have hs (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt x (by decide : 0 < 4)
    interval_cases x % 4 <;> decide
  have ha := hs (q ^ j)
  have hb := hs (p ^ 2)
  rw [← pow_mul, show 2 * 2 = 4 by rfl] at hb
  omega

lemma norm_forces_unit_coordinates (p : ℕ) (hp : p.Prime)
    (z : Zsqrtd (-28642)) (k : ℕ) (hk : Odd k) (hk' : 2 ≤ k)
    (hz : z ^ k = ⟨(p : ℤ) ^ 2, 1⟩) :
    (z.re = 1 ∨ z.re = -1) ∧ (z.im = 1 ∨ z.im = -1) := by
  have hi := im_dvd_pow z k
  rw [hz] at hi
  have hb := Int.isUnit_iff.mp (isUnit_of_dvd_one hi)
  refine ⟨?_, hb⟩
  have hr := re_dvd_odd_pow z k hk
  rw [hz, ← Int.natAbs_dvd_natAbs] at hr
  change z.re.natAbs ∣ ((p : ℤ) ^ 2).natAbs at hr
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hr
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hr
  by_cases hj0 : j = 0
  · have hh : z.re.natAbs = 1 := by simpa [hj0] using hj
    simpa using Int.natAbs_eq_iff.mp hh
  have hle : p ≤ z.re.natAbs := by rw [hj]; exact Nat.le_self_pow hj0 p
  have hsq : (p : ℤ)^2 ≤ z.re^2 := by
    rw [← Int.natAbs_sq z.re]
    exact_mod_cast Nat.pow_le_pow_left hle 2
  have hnorm : z.norm = z.re^2 + 28642 := by
    rcases hb with h | h <;> rw [Zsqrtd.norm_def, h] <;> ring
  have he : z.norm ^ k = (p : ℤ)^4 + 28642 := by
    change Zsqrtd.normMonoidHom z ^ k = _
    rw [← map_pow, hz]
    change (⟨(p : ℤ)^2, 1⟩ : Zsqrtd (-28642)).norm = _
    rw [Zsqrtd.norm_def]
    dsimp
    ring
  have hl : (p : ℤ)^2 + 28642 ≤ z.norm := by omega
  have hn : 1 ≤ z.norm := by nlinarith [sq_nonneg z.re]
  have hpow : ((p : ℤ)^2 + 28642)^2 ≤ z.norm ^ k :=
    (pow_le_pow_left₀ (by positivity) hl 2).trans (pow_le_pow_right₀ hn hk')
  nlinarith [sq_nonneg (p : ℤ)]

/-- All proper powers are excluded, with no congruence condition on the prime input. -/
lemma no_proper_power
    {p q k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (e : q ^ k = p ^ 4 + 28642) : False := by
  have hnd : ¬p ∣ 28642 := by
    intro hd
    have hdq : p ∣ q := hp.dvd_of_dvd_pow (e.symm ▸
      (dvd_add (dvd_pow_self p (by decide : 4 ≠ 0)) hd) : p ∣ q ^ k)
    have hh : p ^ 2 ∣ p ^ 4 + 28642 := e ▸
      (pow_dvd_pow_of_dvd hdq 2).trans (pow_dvd_pow q hk)
    have hh' := (Nat.dvd_add_right (pow_dvd_pow p (by decide : 2 ≤ 4))).mp hh
    have hsf : Squarefree (28642 : ℕ) := by
      rw [show 28642 = 2 * 14321 by rfl, Nat.squarefree_mul_iff]
      exact ⟨by decide, Nat.prime_two.prime.squarefree,
        (show Nat.Prime 14321 by norm_num).prime.squarefree⟩
    exact hp.prime.not_isUnit (hsf p (by rwa [← pow_two]))
  have ho := power_exponent_odd p q k e
  have hc := coprime_conj hp hnd
  have hpos : 0 < q := by
    by_contra! h
    rw [show q = 0 by omega, zero_pow (by omega : k ≠ 0)] at e
    omega
  have hdiv : (q : ℤ) ∣ ((p : ℤ)^2)^2 + 28642 := by
    rw [← pow_mul, show 2 * 2 = 4 by rfl]
    have h : q ∣ p ^ 4 + 28642 := e ▸ dvd_pow_self q (by omega : k ≠ 0)
    exact_mod_cast h
  obtain ⟨z, hz⟩ := lift_odd_power _ _ q k (by
    intro h
    have h' := congrArg Zsqrtd.im h
    simp at h') hc ho (by
      rw [← Nat.cast_pow q k, e, Zsqrtd.natCast_val]
      ext <;> simp
      ring) (quadratic_class q hpos _ hdiv)
  obtain ⟨ha, hb⟩ := norm_forces_unit_coordinates p hp z k ho hk hz
  have := unit_coeff z ha hb k ho (by rw [hz])
  omega

/-- Switching the short divisor sum gives counts in arithmetic progressions. -/
lemma switch_short (P : Finset ℕ) (t : ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ P, ∑ d ∈ (p ^ 4 + 28642).divisors with d ≤ t, w d) =
      ∑ d ∈ Finset.Icc 1 t, w d * ((P.filter fun p => d ∣ p ^ 4 + 28642).card : ℝ) := by
  have sets (p : ℕ) :
      ((p ^ 4 + 28642).divisors.filter fun d => d ≤ t) =
        (Finset.Icc 1 t).filter (fun d => d ∣ p ^ 4 + 28642) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, hle⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by positivity), hle⟩, hd⟩
    · rintro ⟨⟨_, hle⟩, hd⟩
      exact ⟨⟨hd, by positivity⟩, hle⟩
  simp_rw [sets, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma short_bound {D : Finset ℕ} {w A r : ℕ → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (hloc : ∑ d ∈ D, w d * r d ≤ -1)
    (herr : ∑ d ∈ D, |w d * (A d - m * r d)| ≤ m / 2) :
    ∑ d ∈ D, w d * A d ≤ -(m / 2) := by
  have h := (Finset.sum_le_sum (s := D)
    (fun d _ => le_abs_self (w d * (A d - m * r d)))).trans herr
  simp_rw [mul_sub, mul_left_comm (w _) m, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  linarith [mul_le_mul_of_nonneg_left hloc hm]

/-- This identity holds before any of the estimates are applied. -/
lemma split_sum (P : Finset ℕ) (t : ℕ) (w : ℕ → ℝ)
    (hw : ∀ d, w d = (ArithmeticFunction.moebius d : ℝ) * Real.log d) :
    (∑ d ∈ Finset.Icc 1 t, w d * ((P.filter fun p => d ∣ p ^ 4 + 28642).card : ℝ)) +
    (∑ p ∈ P, ∑ d ∈ (p ^ 4 + 28642).divisors with t < d, w d) =
      -∑ p ∈ P, ArithmeticFunction.vonMangoldt (p ^ 4 + 28642) := by
  rw [← switch_short, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp_rw [← not_le, Finset.sum_filter_add_sum_filter_not, hw]
  exact ArithmeticFunction.sum_moebius_mul_log_eq

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a160025.main := by
  rintro ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ h₃
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨t, ht, hlong⟩ := h₃ (max N (max T₁ T₂))
  let P := (Finset.Ioc (t ^ 4) (2 * t ^ 4)).filter Nat.Prime
  let w := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log d
  let r := fun d : ℕ =>
    (((Finset.range d).filter fun a => Nat.Coprime a d ∧ d ∣ a ^ 4 + 28642).card : ℝ) /
      Nat.totient d
  let A := fun d : ℕ => ((P.filter fun p => d ∣ p ^ 4 + 28642).card : ℝ)
  have hshort := short_bound (D := Finset.Icc 1 t) (w := w) (A := A) (r := r)
    (m := P.card) (by positivity) (h₁ t (by omega)) (h₂ t (by omega))
  have htotal : (∑ p ∈ P, ArithmeticFunction.vonMangoldt (p ^ 4 + 28642)) ≠ 0 := by
    have hneg : -(∑ p ∈ P, ArithmeticFunction.vonMangoldt (p ^ 4 + 28642)) < 0 := by
      rw [← split_sum P t w (fun _ => rfl)]
      exact (add_lt_add_of_le_of_lt hshort hlong).trans_eq (neg_add_cancel _)
    exact ne_of_gt (neg_neg_iff_pos.mp hneg)
  obtain ⟨p, hmem, hval⟩ := Finset.exists_ne_zero_of_sum_ne_zero htotal
  obtain ⟨hpI, hp⟩ := Finset.mem_filter.mp hmem
  have hgt := (Finset.mem_Ioc.mp hpI).1
  refine ⟨p, ⟨hp, ?_⟩, lt_of_le_of_lt ((show N ≤ t by omega).trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) t)) hgt⟩
  obtain ⟨q, k, hq, hk, he⟩ := (isPrimePow_nat_iff _).mp
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hval)
  have hone : k = 1 := by
    by_contra h
    exact no_proper_power hp (by omega : 2 ≤ k) he
  rw [hone, pow_one] at he
  rw [show p ^ 4 + 13 ^ 4 + 3 ^ 4 = p ^ 4 + 28642 by ring, ← he]
  exact hq

end OMA.R_oeis_a160025_R3
