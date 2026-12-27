import OMAStatements.S_oeis_a140601

/-!
# A residue test for Steinerberger's conjecture (OEIS A140601)

Write the row as a+b+r with a < b. The only r-dependent binomial in the
modulus has lower index b-a. In particular it is linear for adjacent
columns and quadratic at gap two. For each prime of this modulus the two
columns may be tried independently, and only one of them must work.

H1 is a single-column arithmetic lemma. Count carries up to the number
of digits of the column, then test just the last required higher carry.
H2 is the simultaneous residue problem. Neither of the two large
binomial coefficients whose valuations are tested occurs in H2.
-/

namespace OMA.R_oeis_a140601_R2

/-- A sufficient local test. After level j the successful carry levels
form an initial segment, since the column then fits in one residue. -/
def H1 : Prop :=
  ∀ p r x e : ℕ, p.Prime →
    let j := Nat.log p x
    let c := ((Finset.Icc 1 j).filter fun i =>
      p^i ≤ r % p^i + x % p^i).card
    let q := p^(j + (e-c))
    (e ≤ c ∨ q ≤ r % q + x) → e ≤ ((r+x).choose x).factorization p

/-- Find unbounded rows meeting the two alternative residue tests at
each prime dividing the explicit modulus Z. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ a b r : ℕ, a < b ∧ N < a+b+r ∧
    let X := (r+b).choose (b-a)
    let Y := b.choose (b-a)
    let Z := (a+b).choose a * ((X+Y) / Nat.gcd X Y)
    ∀ p : ℕ, p.Prime → p ∣ Z →
      ∃ x : ℕ, (x = a ∨ x = b) ∧
        let j := Nat.log p x
        let c := ((Finset.Icc 1 j).filter fun i =>
          p^i ≤ r % p^i + x % p^i).card
        let e := Z.factorization p
        let q := p^(j + (e-c))
        e ≤ c ∨ q ≤ r % q + x

/-- If A K = B L = D T, the quotient T / (A+B) has a symmetric expression
in K and L. No division in a field is needed. -/
theorem harmonic {A B D K L T : ℕ} (ht : 0 < T) (hk : 0 < K) (hl : 0 < L)
    (ha : A * K = D * T) (hb : B * L = D * T) :
    A + B ∣ T ↔ D * (K + L) ∣ K * L := by
  have he : (K * L) * (A + B) = T * (D * (K + L)) := by
    calc
      _ = (A * K) * L + (B * L) * K := by
        rw [Nat.mul_add]
        congr 1 <;> ac_rfl
      _ = _ := by
        rw [ha, hb, ← Nat.mul_add, Nat.add_comm L K]
        ac_rfl
  rw [← Nat.mul_dvd_mul_iff_left (Nat.mul_pos hk hl), he, Nat.mul_comm (K * L) T,
    Nat.mul_dvd_mul_iff_left ht]

/-- Reducing a ratio commutes with replacing both entries by another pair
with the same ratio. Only the sum of the two reduced entries is needed. -/
theorem primitive_sum {K L X Y : ℕ} (hx : 0 < X)
    (h : K * Y = X * L) :
    Nat.gcd K L * ((X + Y) / Nat.gcd X Y) = K + L := by
  have hg : K * Nat.gcd X Y = X * Nat.gcd K L := by
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, h, Nat.mul_comm K X]
  have hd : Nat.gcd X Y ∣ X + Y :=
    Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  apply Nat.mul_left_cancel hx
  calc
    _ = K * (Nat.gcd X Y * ((X + Y) / Nat.gcd X Y)) := by
      rw [← Nat.mul_assoc, ← hg, Nat.mul_assoc]
    _ = K * (X + Y) := by rw [Nat.mul_div_cancel' hd]
    _ = X * (K + L) := by rw [Nat.mul_add, Nat.mul_add, h, Nat.mul_comm K X]

theorem lcm_test {D K L X Y : ℕ} (hk : 0 < K) (hx : 0 < X)
    (h : K * Y = X * L) :
    D * (K + L) ∣ K * L ↔
      D * ((X + Y) / Nat.gcd X Y) ∣ Nat.lcm K L := by
  have hg : 0 < Nat.gcd K L := Nat.gcd_pos_of_pos_left L hk
  rw [← Nat.gcd_mul_lcm K L, ← primitive_sum hx h,
    Nat.mul_left_comm D, Nat.mul_dvd_mul_iff_left hg]

/-- The gap b-a is the only column needed in the varying part of the
modulus. Neither side of the lcm uses the original row. -/
theorem row_iff (a b r : ℕ) (hab : a ≤ b) :
    ((a+b+r).choose a + (a+b+r).choose b ∣ (a+b+r).choose (a+b)) ↔
      (a+b).choose a * (((r+b).choose (b-a) + b.choose (b-a)) /
        Nat.gcd ((r+b).choose (b-a)) (b.choose (b-a))) ∣
          Nat.lcm ((r+b).choose b) ((r+a).choose a) := by
  have ha := Nat.choose_mul (n := a+b+r) (k := a+b) (s := a) (by omega)
  have hb := Nat.choose_mul (n := a+b+r) (k := a+b) (s := b) (by omega)
  rw [show a+b+r-a = r+b by omega, show a+b-a = b by omega,
    Nat.mul_comm ((a+b+r).choose (a+b))] at ha
  rw [show a+b+r-b = r+a by omega, show a+b-b = a by omega,
    ← Nat.choose_symm_add (a := a) (b := b), Nat.mul_comm ((a+b+r).choose (a+b))] at hb
  have h := Nat.choose_mul (n := r+b) (k := b) (s := b-a) (by omega)
  rw [show r+b-(b-a) = r+a by omega, show b-(b-a) = a by omega] at h
  have hk : 0 < (r+b).choose b := Nat.choose_pos (by omega)
  have hl : 0 < (r+a).choose a := Nat.choose_pos (by omega)
  have ht : 0 < (a+b+r).choose (a+b) := Nat.choose_pos (by omega)
  exact (harmonic ht hk hl ha.symm hb.symm).trans
    (lcm_test hk (Nat.choose_pos (by omega)) h)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a140601.main := by
  intro liftTest rows
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  obtain ⟨a, b, r, hab, hlarge, h⟩ := rows N
  apply hlarge.not_ge
  apply hN
  change OMA.S_oeis_a140601.IsTerm (a+b+r)
  refine ⟨a, b, hab.ne, by omega, (row_iff a b r hab.le).mpr ?_⟩
  let X := (r+b).choose (b-a)
  let Y := b.choose (b-a)
  let Z := (a+b).choose a * ((X+Y) / Nat.gcd X Y)
  have hx : 0 < X := Nat.choose_pos (by omega)
  have hd : 0 < Nat.gcd X Y := Nat.gcd_pos_of_pos_left Y hx
  have hw : 0 < (X+Y) / Nat.gcd X Y :=
    Nat.div_pos ((Nat.le_of_dvd hx (Nat.gcd_dvd_left X Y)).trans
      (Nat.le_add_right X Y)) hd
  have hz : 0 < Z := Nat.mul_pos (Nat.choose_pos (by omega)) hw
  have hk : 0 < (r+b).choose b := Nat.choose_pos (by omega)
  have hl : 0 < (r+a).choose a := Nat.choose_pos (by omega)
  apply (Nat.factorization_prime_le_iff_dvd hz.ne'
    (Nat.lcm_ne_zero hk.ne' hl.ne')).mp
  intro p hp
  by_cases hpz : p ∣ Z
  · obtain ⟨x, hxab, htest⟩ := h p hp hpz
    have hgood := liftTest p r x (Z.factorization p) hp htest
    rw [Nat.factorization_lcm hk.ne' hl.ne']
    change Z.factorization p ≤
      max (((r+b).choose b).factorization p) (((r+a).choose a).factorization p)
    rcases hxab with rfl | rfl
    · exact le_max_of_le_right hgood
    · exact le_max_of_le_left hgood
  · rw [Nat.factorization_eq_zero_of_not_dvd hpz]
    exact Nat.zero_le _

end OMA.R_oeis_a140601_R2
