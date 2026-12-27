import OMAReductions.R_oeis_a214321_R1

-- Reduction oeis-a214321.R1.H2.R2 of @baenregod's parity-window criterion
-- Credit: @bjquinn
-- Separate lower and upper growth bounds for the cumulative gcd product.
-- The lower bound controls the two most recent factors when combined with the upper.

namespace OMA.R_oeis_a214321_R1_H2_R2
open OMA.S_oeis_a214321
open OMA.R_oeis_a214321_R1 (all_pos)

set_option maxRecDepth 2048 in
lemma product_gap (n : ℕ) (hn : 500 ≤ n) :
    121^n * 933^2 * 49 < 126^n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have base : 121^250 * 933 * 7 < 126^250 := by decide
    calc
      _ = (121^250 * 933 * 7)^2 := by rw [mul_pow, mul_pow, ← pow_mul]; rfl
      _ < (126^250)^2 := Nat.pow_lt_pow_left base (by decide)
      _ = _ := by rw [← pow_mul]
  | succ k _ ih =>
    calc
      _ = (121^k * 933^2 * 49) * 121 := by rw [pow_succ]; ring
      _ < 126^k * 121 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ 126^k * 126 := Nat.mul_le_mul_left _ (by decide)
      _ = _ := (pow_succ ..).symm

def H1 : Prop :=
  ∀ P : ℕ → ℕ, P 0 = 1 → (∀ n, P (n+1) = P n * Nat.gcd (a (n+2)) (a n)) →
    ∀ n : ℕ, 9999 ≤ n → 7^n ≤ 4^n * P n

def H2 : Prop :=
  ∀ P : ℕ → ℕ, P 0 = 1 → (∀ n, P (n+1) = P n * Nat.gcd (a (n+2)) (a n)) →
    ∀ n : ℕ, 9999 ≤ n → 6^n * P n ≤ 11^n

theorem main : H1 → H2 → OMA.R_oeis_a214321_R1.H2 := by
  intro lower upper
  let d (n : ℕ) : ℕ := Nat.gcd (a (n+2)) (a n)
  let P : ℕ → ℕ := Nat.rec 1 (fun n t => t * d n)
  have hP (n : ℕ) : P (n+1) = P n * d n := by rfl
  let E (n : ℕ) := a n * a (n+1) * a (n+2)^2
  have h : ∀ n : ℕ, 9999 ≤ n → 7^n ≤ 4^n * P n ∧ 6^n * P n ≤ 11^n :=
    fun n hn => ⟨lower P rfl hP n hn, upper P rfl hP n hn⟩
  have step (n : ℕ) : a (n+3) * d n = a (n+2) + a n := by
    change ((a (n+2) + a n) / d n) * d n = _
    exact Nat.div_mul_cancel (Nat.dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..))

  have energy (n : ℕ) : 4^n ≤ P n ^ 2 * E n := by
    induction n with
    | zero => exact Nat.le_refl 1
    | succ n ih =>
      have h : 4 * a n * a (n+2) ≤ (a (n+2) + a n)^2 := by
        nlinarith [sq_nonneg ((a n : ℤ) - (a (n+2) : ℤ))]
      calc
        4^(n+1) = 4^n * 4 := pow_succ ..
        _ ≤ P n ^ 2 * E n * 4 := Nat.mul_le_mul_right _ ih
        _ = (P n ^ 2 * a (n+1) * a (n+2)) * (4 * a n * a (n+2)) := by unfold E; ring
        _ ≤ (P n ^ 2 * a (n+1) * a (n+2)) * (a (n+2)+a n)^2 :=
          Nat.mul_le_mul_left _ h
        _ = P (n+1)^2 * E (n+1) := by
          rw [← step n, hP]
          unfold E
          ring

  have bottleneck (k : ℕ) (hk : 1 ≤ k) :
      4^(k+1) ≤ (P (k+1)*d k)^2 * d (k-1) * a (k+3)^4 := by
    have h : a (k+2) ≤ a (k+3)*d k := by rw [step]; omega
    have h' : a (k+1) ≤ a (k+2)*d (k-1) := by
      have h0 := step (k-1)
      rw [show k-1+3=k+2 by omega, show k-1+2=k+1 by omega] at h0
      omega
    calc
      4^(k+1) ≤ P (k+1)^2 * E (k+1) := energy _
      _ ≤ P (k+1)^2 * ((a (k+3)*d k*d (k-1)) * (a (k+3)*d k) * a (k+3)^2) := by
        unfold E
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul (h'.trans (Nat.mul_le_mul_right _ h)) h))
      _ = (P (k+1)*d k)^2 * d (k-1) * a (k+3)^4 := by ring

  have comparison (l : ℕ) (hl : 9999 ≤ l) :
      P (l+2)^2 * 933^2 < 2^(l+2) * P l := by
    have ha := (h (l+2) (by omega)).2
    have hb := (h l hl).1
    have hu : 36^(l+2) * P (l+2)^2 ≤ 121^(l+2) := by
      convert Nat.pow_le_pow_left ha 2 using 1
      · rw [show 36=6^2 by decide, mul_pow (6^(l+2)) (P (l+2)), ← pow_mul, ← pow_mul, Nat.mul_comm 2]
      · rw [show 121=11^2 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm 2]
    have hd : 7^(l+2) ≤ 49 * (4^(l+2)*P l) := by
      calc
        _ = 49 * 7^l := by rw [pow_add]; ring
        _ ≤ 49 * (4^l * P l) := Nat.mul_le_mul_left _ hb
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    apply Nat.lt_of_mul_lt_mul_left (a := 36^(l+2)*49)
    calc
      _ = 36^(l+2)*P (l+2)^2 * 933^2 * 49 := by ring
      _ ≤ 121^(l+2) * 933^2 * 49 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)
      _ < 126^(l+2) := product_gap _ (by omega)
      _ = 2^(l+2)*9^(l+2)*7^(l+2) := by rw [← mul_pow, ← mul_pow]; rfl
      _ ≤ 2^(l+2)*9^(l+2)*(49*(4^(l+2)*P l)) := Nat.mul_le_mul_left _ hd
      _ = _ := by rw [show 36=9*4 by decide, mul_pow]; ring

  have budget : ∀ k : ℕ, 10000 ≤ k → (P (k+1)*d k)^2 * d (k-1) * 933^4 < 4^(k+1) := by
    intro k hk
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hl : 9999 ≤ l := by omega
    have hq : 0 < d l :=
      Nat.gcd_pos_of_pos_right _ (OMA.R_oeis_a214321_R1.all_pos l).1
    have ha : P (l+2)*d (l+1)*d l*933^2 < 2^(l+2) := by
      apply Nat.lt_of_mul_lt_mul_right (a := P l)
      calc
        _ = P (l+2)^2*933^2 := by rw [show P (l+2) = P l * d l * d (l+1) by rfl]; ring
        _ < _ := comparison l hl
    change (P (l+2)*d (l+1))^2 * d l * 933^4 < 4^(l+2)
    calc
      _ ≤ (P (l+2)*d (l+1))^2 * (d l)^2 * 933^4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _))
      _ = (P (l+2)*d (l+1)*d l*933^2)^2 := by ring
      _ < (2^(l+2))^2 := Nat.pow_lt_pow_left ha (by decide)
      _ = _ := by rw [show 4=2^2 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm (l+2)]

  have escape (k : ℕ) (hk : 10000 ≤ k) : 933 < a (k+3) := by
    by_contra! hsmall
    exact (budget k hk).not_ge ((bottleneck k (by omega)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall 4)))

  intro j hj _ i _ u v huv hsum _ heq
  let k := j+i
  change a k*v = a (k+2)*u at heq
  have hx := (all_pos k).1
  have hu : u ≠ 0 := by
    intro h0
    subst u
    have h1 : v = 1 := (Nat.coprime_zero_left v).mp huv
    rw [h1, Nat.mul_one, Nat.mul_zero] at heq
    omega
  have hd : u ∣ a k := huv.dvd_of_dvd_mul_right (heq.symm ▸ Nat.dvd_mul_left u (a (k+2)))
  obtain ⟨t,ht⟩ := hd
  have hz : a (k+2) = v*t := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hu)
    calc
      u*a (k+2) = a k*v := by rw [heq, Nat.mul_comm]
      _ = u*(v*t) := by rw [ht]; ring
  have ht' : t ≤ d k := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hx)
    (Nat.dvd_gcd (hz.symm ▸ Nat.dvd_mul_left t v) (ht.symm ▸ Nat.dvd_mul_left t u))
  have he : a (k+3) * d k ≤ 933 * d k := by
    rw [step, hz, ht]
    calc
      v*t + u*t = (u+v)*t := by ring
      _ ≤ 933 * d k := Nat.mul_le_mul hsum ht'
  exact (escape k (by unfold k; omega)).not_ge
    (Nat.le_of_mul_le_mul_right he (Nat.gcd_pos_of_pos_right _ hx))

end OMA.R_oeis_a214321_R1_H2_R2
