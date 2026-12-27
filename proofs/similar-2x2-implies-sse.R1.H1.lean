import OMAReductions.R_similar_2x2_implies_sse_R1

-- Credit: @longvvy

/-!
We extend the nonnegative conjugator descent of the R1 reduction by
@circular-reference-101. If a lower shear would produce a negative
diagonal entry, that entry must be -1. The remaining conjugator then
starts with an upper shear. The product of the two shears can be
realized by three elementary strong shift equivalences through size 3.
The construction works for the full bound det ≥ -2 tr.
-/

namespace DoubleShear

open OMA.S_similar_2x2_implies_sse
open OMA.R_similar_2x2_implies_sse_R1

/-- Conjugation by the product of the lower and upper unit shears.
The intervening signed matrix would be [[x+y+z+3,z+1],[y+1,-1]]. -/
private theorem bridge (x y z : ℕ) :
    SSE (m2 (x+y+2) (z+1) (x+2*y+4) z)
        (m2 (x+z+2) (x+2*z+4) (y+1) y) := by
  refine sse_trans (sse_of (![![1,1,1], ![0,2,1]] : Mat 2 3) ![![0,1], ![y+2,0], ![x,z]] ?_ rfl)
    (sse_trans (sse_of (![![1,0,0], ![1,1,0], ![0,0,1]] : Mat 3 3)
      ![![0,2,1], ![y+2,y,y+1], ![x,x+2*z,x+z]] ?_ rfl)
      (sse_of (![![1,2], ![y+1,y], ![x+z,x+2*z]] : Mat 3 2) ![![2,0,1], ![0,1,0]] ?_ ?_)) <;>
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mul, m2, List.finRange_succ] <;> omega

/-- At the exceptional intermediate matrix, the first row of the
remaining conjugator dominates its second row. -/
private theorem nextRow (p q u v e f g h k : ℤ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : 0 < f) (hg : 0 < g) (hk : 0 < k) (ht : k ≤ e+h)
    (he : 0 ≤ e) (hh : 0 ≤ h) (hn : e*h < f*g)
    (hd : p*v - q*u = 1 ∨ p*v - q*u = -1)
    (F : k*p - u = u*e + v*g) (G : k*q - v = u*f + v*h) :
    u ≤ p ∧ v ≤ q := by
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra! hz
    rw [hz.1, hz.2] at hd
    simp at hd
  have hnot : p ≤ u → q ≤ v → False := by
    intro hpu hqv
    obtain ⟨_, _, hfg⟩ := key u v e f g h (e+h) hu hv huv hf hg
      (by linarith [mul_le_mul ht hpu hp (by linarith : 0 ≤ e+h)])
      (by linarith [mul_le_mul ht hqv hq (by linarith : 0 ≤ e+h)])
    linarith
  constructor
  · by_contra! hpu
    have hvq : v < q := lt_of_not_ge (hnot hpu.le)
    have hp' : 0 < p := by
      by_contra! hp'
      have hz : p = 0 := by omega
      rw [hz] at F
      linarith [mul_nonneg hu he, mul_nonneg hv hg.le]
    have w := mul_le_mul (show p+1 ≤ u by omega) (show v+1 ≤ q by omega)
      (by omega : 0 ≤ v+1) hu
    rcases hd with hd | hd <;> linarith
  · by_contra! hqv
    have hup : u < p := lt_of_not_ge (fun hpu => hnot hpu hqv.le)
    have hq' : 0 < q := by
      by_contra! hq'
      have hz : q = 0 := by omega
      rw [hz] at G
      linarith [mul_nonneg hu hf.le, mul_nonneg hv hh]
    have w := mul_le_mul (show u+1 ≤ p by omega) (show q+1 ≤ v by omega)
      (by omega : 0 ≤ q+1) hp
    rcases hd with hd | hd <;> linarith

private def Smaller (N : ℕ) : Prop :=
  ∀ a b c d e f g h p q r s : ℕ, p+q+r+s < N → 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      b*c ≤ a*d + 2*(a+d) → SSE (m2 a b c d) (m2 e f g h)

/-- The determinant bound gives d-b ≥ -1. In the equality case it
also guarantees x ≥ 0 in the parametrization used by the bridge. -/
private theorem alternatives (a b c d : ℕ)
    (hc : a+b < c+d) (hreg : b*c ≤ a*d + 2*(a+d)) :
    b ≤ d ∨ ∃ x y : ℕ, a = x+y+2 ∧ b = d+1 ∧ c = x+2*y+4 := by
  rcases le_or_gt b d with h | h
  · exact Or.inl h
  right
  have he : b = d+1 := by
    by_contra hh
    have h1 := Nat.mul_le_mul (show d+2 ≤ b by omega) (show a+3 ≤ c by omega)
    nlinarith
  subst b
  obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show a+2 ≤ c by omega)
  rw [hy] at hreg
  have ha : y+2 ≤ a := by nlinarith [Nat.zero_le (d*y)]
  exact ⟨a-(y+2), y, by omega, rfl, by omega⟩

/-- One lower shear, or, in the exceptional case, the two shears of the
bridge; the residual rows are (p,q),(u,v), resp. (p-u,q-v),(u,v). -/
private theorem lower (a b c d e f g h p q r s : ℕ) (ih : Smaller (p+q+r+s))
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (hg : 0 < g) (hdet : (p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1)
    (E1 : a*p + b*r = p*e + q*g) (E2 : a*q + b*s = p*f + q*h)
    (E3 : c*p + d*r = r*e + s*g) (E4 : c*q + d*s = r*f + s*h)
    (hreg : b*c ≤ a*d + 2*(a+d)) (hpr : p ≤ r) (hqs : q ≤ s) :
    SSE (m2 a b c d) (m2 e f g h) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hpr
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hqs
  have hpq : 0 < p + q := by
    by_contra!
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    simp at hdet
  have huv : (u:ℤ) ≠ 0 ∨ (v:ℤ) ≠ 0 := by
    by_contra!
    obtain ⟨rfl, rfl⟩ : u = 0 ∧ v = 0 := by omega
    simp [mul_comm] at hdet
  zify at E1 E2 E3 E4 hreg hb hc hf hg hdet
  have hd : (p:ℤ)*v - q*u = 1 ∨ (p:ℤ)*v - q*u = -1 := by
    cases hdet <;> [left; right] <;> linarith
  obtain ⟨htr, hdt⟩ := trdet a b c d e f g h p q (p+u) (q+v) hdet E1 E2 E3 E4
  have F3 : ((c:ℤ)+d-a-b)*p + (d-b)*u = u*e + v*g := by linear_combination E3 - E1
  have F4 : ((c:ℤ)+d-a-b)*q + (d-b)*v = u*f + v*h := by linear_combination E4 - E2
  have hp0 : (0:ℤ) ≤ p := by positivity
  have hq0 : (0:ℤ) ≤ q := by positivity
  have hc' : (0:ℤ) < (c:ℤ)+d-a-b := by
    by_contra! hh
    obtain ⟨k1, k2, k3⟩ := key u v e f g h (d-b) (by positivity) (by positivity) huv hf hg
      (by linarith [mul_nonneg (neg_nonneg.2 hh) hp0]) (by linarith [mul_nonneg (neg_nonneg.2 hh) hq0])
    have k5 : (b:ℤ)*c = f*g - (d-e)*(d-h) := by linear_combination d*htr - hdt
    linarith [mul_pos hb hc, mul_nonneg hb.le (sub_nonneg.2 k1),
      mul_nonneg hb.le (show (0:ℤ) ≤ d - h by linarith)]
  rcases alternatives a b c d (by omega) (by exact_mod_cast hreg) with hd' | ⟨x,y,rfl,rfl,rfl⟩
  · obtain ⟨c', hc1⟩ := Int.eq_ofNat_of_zero_le hc'.le
    obtain ⟨d', hd1⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ d - b by omega)
    rw [hc1] at F3 F4 hc'; rw [hd1] at F3 F4
    refine sse_trans (step_low a b c d (a+b) c' d' (by omega) (by omega) rfl (by omega) (by omega))
      (ih (a+b) b c' d' e f g h p q u v (by omega) (by omega) (by omega) (by omega) (by omega) hd
        (by linarith) (by linarith) (by linarith) (by linarith) ?_)
    zify
    rw [show (c:ℤ) = c' + a + b - d by linarith, show (d:ℤ) = d' + b by linarith] at hreg
    linarith
  · push_cast at *
    obtain ⟨hup, hvq⟩ := nextRow p q u v e f g h (y+1) (by positivity) (by positivity)
      (by positivity) (by positivity) hf hg (by positivity) (by omega) (by positivity) (by positivity)
      (by linarith [show (0:ℤ) ≤ y*d by positivity]) hd
      (by linear_combination E3 - E1) (by linear_combination E4 - E2)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show u ≤ p by omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show v ≤ q by omega)
    push_cast at *
    refine sse_trans (bridge x y d) (ih (x+d+2) (x+2*d+4) (y+1) y e f g h i j u v
      (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
    cases hd <;> [left; right] <;> linarith

private theorem descend (n : ℕ) : Smaller n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c d e f g h p q r s hN hb hc hf hg hdet E1 E2 E3 E4 hreg
  by_cases H : p ≤ r ∧ q ≤ s
  · exact lower a b c d e f g h p q r s (ih _ hN) hb hc hf hg hdet E1 E2 E3 E4 hreg H.1 H.2
  by_cases H' : r ≤ p ∧ s ≤ q
  · refine sse_trans (sse_swap a b c d) (lower d c b a e f g h r s p q (ih _ (by omega)) hc hb hf hg
      ?_ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) H'.1 H'.2)
    cases hdet <;> [right; left] <;> linarith
  rcases lt_or_ge p r with hpr | hpr
  · -- p < r, s < q : the swap
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hpr
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt (show s < q by omega)
    obtain ⟨rfl, rfl, rfl, rfl⟩ : p = 0 ∧ s = 0 ∧ u = 0 ∧ v = 0 := by
      have : (p:ℤ)+s+u+v ≤ 0 := by
        push_cast at hdet
        rcases hdet with h | h <;> nlinarith only [h]
      omega
    convert sse_swap a b c d using 2 <;> omega
  · -- r < p, q < s : the identity
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt (show r < p by omega)
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt (show q < s by omega)
    obtain ⟨rfl, rfl, rfl, rfl⟩ : r = 0 ∧ q = 0 ∧ u = 0 ∧ v = 0 := by
      have : (r:ℤ)+q+u+v ≤ 0 := by
        push_cast at hdet
        rcases hdet with h | h <;> nlinarith only [h]
      omega
    convert SSE.refl (m2 a b c d) using 2 <;> omega

/-- a nonnegative unimodular `P` with `P A = B P` -/
private theorem positiveCase {a b c d e f g h : ℕ} {p q r s : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : f*g ≤ e*h + 2*(e+h))
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    SSE (m2 a b c d) (m2 e f g h) := by
  lift p to ℕ using hp
  lift q to ℕ using hq
  lift r to ℕ using hr
  lift s to ℕ using hs
  exact sse_symm (descend _ e f g h a b c d p q r s (lt_add_one _) hf hg hb hc hdet
    (by linarith) (by linarith) (by linarith) (by linarith) hreg)

/-- a unimodular `P` with `P A = B P` whose adjugate is nonnegative -/
private theorem adjugateCase {a b c d e f g h : ℕ} {p q r s : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : b*c ≤ a*d + 2*(a+d))
    (hp : 0 ≤ p) (hq : q ≤ 0) (hr : r ≤ 0) (hs : 0 ≤ s) :
    SSE (m2 a b c d) (m2 e f g h) := by
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs
  obtain ⟨q, rfl⟩ := Int.exists_eq_neg_ofNat hq
  obtain ⟨r, rfl⟩ := Int.exists_eq_neg_ofNat hr
  -- entries of `A * adj P = adj P * B`, i.e. of `(det P) * (A Q - Q B) = 0`
  have hne : (p:ℤ)*s - -q * -r ≠ 0 := by omega
  refine descend _ a b c d e f g h s q r p (lt_add_one _) hb hc hf hg ?_ ?_ ?_ ?_ ?_ hreg
  · cases hdet <;> [left; right] <;> linarith
  all_goals (zify; apply mul_left_cancel₀ hne)
  · linear_combination s*s*E1 + s*r*E2 + q*s*E3 + q*r*E4
  · linear_combination s*q*E1 + s*p*E2 + q*q*E3 + q*p*E4
  · linear_combination r*s*E1 + r*r*E2 + p*s*E3 + p*r*E4
  · linear_combination r*q*E1 + r*p*E2 + p*q*E3 + p*p*E4

/-- Similarity implies strong shift equivalence when det ≥ -2 tr: up to sign,
the conjugator or its adjugate is nonnegative, since `p*s` and `q*r` have the same sign. -/
private theorem connected {a b c d e f g h : ℕ} {p q r s : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : b*c ≤ a*d + 2*(a+d)) :
    SSE (m2 a b c d) (m2 e f g h) := by
  have SS : (0 ≤ p*s ∧ 0 ≤ q*r) ∨ (p*s ≤ 0 ∧ q*r ≤ 0) := by omega
  obtain ⟨t1, t2⟩ := trdet (e:ℤ) f g h a b c d p q r s hdet E1.symm E2.symm E3.symm E4.symm
  have hreg' : f*g ≤ e*h + 2*(e+h) := by zify at hreg ⊢; linarith
  have hb' : (0:ℤ) < b := by omega
  have hc' : (0:ℤ) < c := by omega
  have hf' : (0:ℤ) < f := by omega
  have hg' : (0:ℤ) < g := by omega
  have hdetn : (-p)*(-s) - (-q)*(-r) = 1 ∨ (-p)*(-s) - (-q)*(-r) = -1 := by
    simpa only [neg_mul_neg] using hdet
  have N1 : (-p)*a + (-q)*c = e*(-p) + f*(-r) := by linear_combination -E1
  have N2 : (-p)*b + (-q)*d = e*(-q) + f*(-s) := by linear_combination -E2
  have N3 : (-r)*a + (-s)*c = g*(-p) + h*(-r) := by linear_combination -E3
  have N4 : (-r)*b + (-s)*d = g*(-q) + h*(-s) := by linear_combination -E4
  have P1 := positiveCase hb hc hf hg hdet E1 E2 E3 E4 hreg'
  have P2 := positiveCase hb hc hf hg hdetn N1 N2 N3 N4 hreg'
  have Q1 := adjugateCase hb hc hf hg hdet E1 E2 E3 E4 hreg
  have Q2 := adjugateCase hb hc hf hg hdetn N1 N2 N3 N4 hreg
  have R1 := no_rows a b c d e f g h p q r s hb' hc' hf' hg' hdet t1.symm t2.symm E3 E4
  have R2 := no_rows _ _ _ _ _ _ _ _ _ _ _ _ hb' hc' hf' hg' hdetn t1.symm t2.symm N3 N4
  have C1 := no_cols a b c d e f g h p q r s hb' hc' hf' hg' hdet t1.symm t2.symm E2 E4
  have C2 := no_cols _ _ _ _ _ _ _ _ _ _ _ _ hb' hc' hf' hg' hdetn t1.symm t2.symm N2 N4
  rcases SS with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases Int.mul_nonneg_iff.1 h1 with ⟨hp, hs⟩ | ⟨hp, hs⟩ <;>
      rcases Int.mul_nonneg_iff.1 h2 with ⟨hq, hr⟩ | ⟨hq, hr⟩
    · exact P1 hp hq hr hs
    · exact Q1 hp hq hr hs
    · exact Q2 (neg_nonneg.2 hp) (neg_nonpos.2 hq) (neg_nonpos.2 hr) (neg_nonneg.2 hs)
    · exact P2 (neg_nonneg.2 hp) (neg_nonneg.2 hq) (neg_nonneg.2 hr) (neg_nonneg.2 hs)
  · rcases Int.mul_nonpos_iff.1 h1 with ⟨hp, hs⟩ | ⟨hp, hs⟩ <;>
      rcases Int.mul_nonpos_iff.1 h2 with ⟨hq, hr⟩ | ⟨hq, hr⟩
    · exact (R1 hp hq hr hs).elim
    · exact (C1 hp hr hq hs).elim
    · exact (C2 (neg_nonneg.2 hp) (neg_nonneg.2 hr) (neg_nonpos.2 hq) (neg_nonpos.2 hs)).elim
    · exact (R2 (neg_nonneg.2 hp) (neg_nonneg.2 hq) (neg_nonpos.2 hr) (neg_nonpos.2 hs)).elim

end DoubleShear

theorem OMA.solution : OMA.R_similar_2x2_implies_sse_R1.H1 := by
  rintro a b c d e f g h hA hB - hreg - ⟨p,q,r,s,hdet,E1,E2,E3,E4⟩
  exact DoubleShear.connected hA.1 hA.2.1 hB.1 hB.2.1 hdet E1 E2 E3 E4 hreg
