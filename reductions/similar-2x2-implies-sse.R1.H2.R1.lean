import OMAReductions.R_similar_2x2_implies_sse_R1
import Mathlib

/-!
Reduction similar-2x2-implies-sse.R1.H2.R1 of step similar-2x2-implies-sse.R1.H2.

Let `A W = W B` with `W = [[p,q],[r,s]] ≥ 0` and `det W = 1`, and put `T = W⁻¹ A`, so `A = W T` and `B = T W`.
Proved here:
* `det A ≥ -2 tr A` is settled, whether or not `|det A|` is prime (`descent`), so that case of the step is closed;
* if `T ≥ 0`, one move joins `A` and `B`; if exactly one entry of `T` is negative, it is on the diagonal and three
  moves through 3x3 matrices join them, for every `W` (`one_neg`);
* a pair with a nonnegative matrix strictly between splits into two shorter pairs (`gap_descent`).
Left open: gaps, that is, pairs with nothing between, where both diagonal entries of `T` are negative,
`T = [[-x,y],[z,-w]]`. With `t = tr A`, H1 is the part `|det A| ≤ C t` for some `C` with `2 C^3 ≤ t` (every fixed
band `det A ≥ -C t` once `t` is large), and H2 is the part beyond that curve.
Both follow from the step, so nothing is lost.

Credit: the reduction R1 and the lemmas imported from it are by @circular-reference-101. The range
`-2 tr A ≤ det A < -tr A` with `|det A|` not prime is due to Choe and Shin, Mathematika 44 (1997); another Lean
proof of H1 of R1 was submitted earlier by @longvvy (pull request 374959). Nonnegative shears and their
components go back to Baker, Linear Algebra Appl. 93 (1987).
-/

namespace OMA.R_similar_2x2_implies_sse_R1_H2_R1
open OMA.S_similar_2x2_implies_sse
open OMA.R_similar_2x2_implies_sse_R1 (sse_trans sse_symm sse_of step_low sse_swap key trdet no_rows no_cols)

/-- Double-negative gaps with `-C tr A ≤ det A < -2 tr A` for some `C` with `2 C^3 ≤ tr A`. The pair is `A = W T`, `B = T W` with
`W = [[p,q],[r,s]]`, `T = [[-x,y],[z,-w]]`; the inner `∀ … → False` says that no nonnegative matrix lies
strictly between: `W = W₁ W₂` with both factors shorter and `W₁⁻¹ A W₁ ≥ 0` is impossible. -/
def H1 : Prop := ∀ p q r s x y z w a b c d a' b' c' d' : Nat, p*s = q*r + 1 → 0 < x → 0 < w →
    a + p*x = q*z → b + q*w = p*y → c + r*x = s*z → d + s*w = r*y →
    a' + p*x = r*y → b' + q*x = s*y → c' + r*w = p*z → d' + s*w = q*z →
    0 < b → 0 < c → 0 < b' → 0 < c' → 0 < a + d →
    (∀ p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ a₁ b₁ c₁ d₁ : Nat, p₁*s₁ = q₁*r₁ + 1 →
      p = p₁*p₂ + q₁*r₂ → q = p₁*q₂ + q₁*s₂ → r = r₁*p₂ + s₁*r₂ → s = r₁*q₂ + s₁*s₂ →
      p₁ + q₁ + r₁ + s₁ < p + q + r + s → p₂ + q₂ + r₂ + s₂ < p + q + r + s → 0 < b₁ → 0 < c₁ →
      a*p₁ + b*r₁ = p₁*a₁ + q₁*c₁ → a*q₁ + b*s₁ = p₁*b₁ + q₁*d₁ →
      c*p₁ + d*r₁ = r₁*a₁ + s₁*c₁ → c*q₁ + d*s₁ = r₁*b₁ + s₁*d₁ → False) →
    (a*d + 2*(a + d) < b*c ∧ ∃ C : Nat, 2*C^3 ≤ a + d ∧ b*c ≤ a*d + C*(a + d)) →
    SSE (m2 a b c d) (m2 a' b' c' d')

/-- Double-negative gaps with `det A < -2 tr A` and `det A < -C tr A` for every `C` with `2 C^3 ≤ tr A`;
notation as in `H1`. -/
def H2 : Prop := ∀ p q r s x y z w a b c d a' b' c' d' : Nat, p*s = q*r + 1 → 0 < x → 0 < w →
    a + p*x = q*z → b + q*w = p*y → c + r*x = s*z → d + s*w = r*y →
    a' + p*x = r*y → b' + q*x = s*y → c' + r*w = p*z → d' + s*w = q*z →
    0 < b → 0 < c → 0 < b' → 0 < c' → 0 < a + d →
    (∀ p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ a₁ b₁ c₁ d₁ : Nat, p₁*s₁ = q₁*r₁ + 1 →
      p = p₁*p₂ + q₁*r₂ → q = p₁*q₂ + q₁*s₂ → r = r₁*p₂ + s₁*r₂ → s = r₁*q₂ + s₁*s₂ →
      p₁ + q₁ + r₁ + s₁ < p + q + r + s → p₂ + q₂ + r₂ + s₂ < p + q + r + s → 0 < b₁ → 0 < c₁ →
      a*p₁ + b*r₁ = p₁*a₁ + q₁*c₁ → a*q₁ + b*s₁ = p₁*b₁ + q₁*d₁ →
      c*p₁ + d*r₁ = r₁*a₁ + s₁*c₁ → c*q₁ + d*s₁ = r₁*b₁ + s₁*d₁ → False) →
    (a*d + 2*(a + d) < b*c ∧ ∀ C : Nat, 2*C^3 ≤ a + d → a*d + C*(a + d) < b*c) →
    SSE (m2 a b c d) (m2 a' b' c' d')

/-- The three moves through 3x3 matrices, then a swap. In the notation of the paper
proof the parameters are `b+1`, `c+1` and `n`, and `t = b + c + n + 2`. -/
theorem bridge (b c n : ℕ) :
    SSE (m2 (n+c+2) (b+1) (n+2*c+4) b) (m2 (n+b+2) (n+2*b+4) (c+1) c) := by
  have h1 : SSE (m2 (n+c+2) (b+1) (n+2*c+4) b)
      (![![c+2,c+2,c+2],![n+2*b,n+b,n],![2,1,0]] : Mat 3 3) := by
    refine sse_of (![![1,1,1],![2,1,0]] : Mat 2 3) (![![c+2,0],![n,b],![0,1]] : Mat 3 2) ?_ ?_ <;>
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mul, m2, List.finRange_succ] <;> omega
  have h2 : SSE (![![c+2,c+2,c+2],![n+2*b,n+b,n],![2,1,0]] : Mat 3 3)
      (![![c+n,b+2,1],![2*c+n,b+2,2],![n,b+2,0]] : Mat 3 3) := by
    refine sse_of (![![c,1,1],![n,b,0],![0,1,0]] : Mat 3 3)
      (![![1,1,1],![2,1,0],![0,1,2]] : Mat 3 3) ?_ ?_ <;>
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mul, List.finRange_succ] <;> omega
  have h3 : SSE (![![c+n,b+2,1],![2*c+n,b+2,2],![n,b+2,0]] : Mat 3 3)
      (m2 c (c+1) (n+2*b+4) (n+b+2)) := by
    refine sse_of (![![1,1],![2,1],![0,1]] : Mat 3 2) (![![c,0,1],![n,b+2,0]] : Mat 2 3) ?_ ?_ <;>
    · funext i j
      fin_cases i <;> fin_cases j <;> simp [mul, m2, List.finRange_succ] <;> omega
  exact sse_trans h1 (sse_trans h2 (sse_trans h3 (sse_swap _ _ _ _)))

/-- When `d - b = -1`, the first row of `P' = [[p,q],[u,v]]` dominates the second. -/
theorem turn (a b c d e f g h p q u v : ℤ) (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e) (hh : 0 ≤ h)
    (hf : 0 < f) (hg : 0 < g) (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hbd : b = d + 1) (hC : 0 < c - a - 1) (hca : c ≤ 2 * a)
    (hdet : p*v - q*u = 1 ∨ p*v - q*u = -1)
    (htr : a + d = e + h) (hdt : a*d - b*c = e*h - f*g)
    (F3 : (c - a - 1)*p - u = u*e + v*g) (F4 : (c - a - 1)*q - v = u*f + v*h) :
    u ≤ p ∧ v ≤ q := by
  have hD : 0 < b*c - a*d := by
    have w := mul_pos (show (0:ℤ) < d + 1 by linarith) hC
    rw [hbd]
    linarith
  have hK : ¬ (p ≤ u ∧ q ≤ v) := by
    rintro ⟨hpu, hqv⟩
    have hpq : p ≠ 0 ∨ q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      rw [h1, h2] at hdet
      rcases hdet with h0 | h0 <;> linarith
    have w1 := mul_nonneg (sub_nonneg.2 hpu) he
    have w2 := mul_nonneg (sub_nonneg.2 hqv) hg.le
    have w3 := mul_nonneg (sub_nonneg.2 hpu) hf.le
    have w4 := mul_nonneg (sub_nonneg.2 hqv) hh
    obtain ⟨k1, _, k3⟩ := key p q e f g h (c - a - 2) hp hq hpq hf hg (by linarith) (by linarith)
    have w5 := mul_nonneg (he.trans k1) (show 0 ≤ a + d - (c - a - 2) by linarith)
    have w6 : (c - a - 2)*(a + d) = (c - a - 2)*(e + h) := by rw [htr]
    linarith
  rcases le_or_gt u p with h1 | h1 <;> rcases le_or_gt v q with h2 | h2
  · exact ⟨h1, h2⟩
  · exfalso
    rcases h1.lt_or_eq with h3 | h3
    · -- the identity: impossible, `B` would have the entry `-1`
      have x0 : 0 ≤ p - u - 1 := by omega
      have y0 : 0 ≤ v - q - 1 := by omega
      have w1 := mul_nonneg hu y0
      have w2 := mul_nonneg x0 hq
      have w3 := mul_nonneg x0 y0
      have hs : u + q ≤ 0 := by rcases hdet with h0 | h0 <;> linarith
      have hu0 : u = 0 := by omega
      have hq0 : q = 0 := by omega
      rw [hu0, hq0] at F4
      have w4 := mul_nonneg hv hh
      linarith
    · exact hK ⟨h3.ge, h2.le⟩
  · exfalso
    rcases h2.lt_or_eq with h3 | h3
    · -- the swap: impossible for the same reason
      have x0 : 0 ≤ u - p - 1 := by omega
      have y0 : 0 ≤ q - v - 1 := by omega
      have w1 := mul_nonneg hp y0
      have w2 := mul_nonneg x0 hv
      have w3 := mul_nonneg x0 y0
      have hs : p + v ≤ 0 := by rcases hdet with h0 | h0 <;> linarith
      have hp0 : p = 0 := by omega
      have hv0 : v = 0 := by omega
      rw [hp0, hv0] at F3
      have w4 := mul_nonneg hu he
      linarith
    · exact hK ⟨h1.le, h3.ge⟩
  · exact (hK ⟨h1.le, h2.le⟩).elim

theorem core (N : ℕ)
    (ih : ∀ a b c d e f g h p q r s : ℕ, p+q+r+s < N → 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      b*c ≤ a*d + 2*(a + d) → SSE (m2 a b c d) (m2 e f g h))
    (a b c d e f g h p q r s : ℕ) (hN : p+q+r+s = N) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f)
    (hg : 0 < g) (hdet : (p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1)
    (E1 : a*p + b*r = p*e + q*g) (E2 : a*q + b*s = p*f + q*h)
    (E3 : c*p + d*r = r*e + s*g) (E4 : c*q + d*s = r*f + s*h)
    (hreg : b*c ≤ a*d + 2*(a + d)) (hpr : p ≤ r) (hqs : q ≤ s) :
    SSE (m2 a b c d) (m2 e f g h) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hpr
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hqs
  have hpq : 0 < p + q := by
    by_contra hh
    have h1 : p = 0 := by omega
    have h2 : q = 0 := by omega
    subst h1; subst h2; simp at hdet
  have huv : (u:ℤ) ≠ 0 ∨ (v:ℤ) ≠ 0 := by
    by_contra hh
    push Not at hh
    obtain ⟨h1, h2⟩ := hh
    push_cast at hdet
    rw [h1, h2] at hdet
    rcases hdet with h | h <;> ring_nf at h <;> omega
  zify at E1 E2 E3 E4 hreg hb hc hf hg
  obtain ⟨htr, hdt⟩ := trdet a b c d e f g h p q (p+u) (q+v) (by exact_mod_cast hdet) E1 E2 E3 E4
  have F3 : ((c:ℤ)+d-a-b)*p + (d-b)*u = u*e + v*g := by linear_combination E3 - E1
  have F4 : ((c:ℤ)+d-a-b)*q + (d-b)*v = u*f + v*h := by linear_combination E4 - E2
  have hp0 : (0:ℤ) ≤ p := by positivity
  have hq0 : (0:ℤ) ≤ q := by positivity
  have hc' : (0:ℤ) < (c:ℤ)+d-a-b := by
    by_contra hh
    push Not at hh
    obtain ⟨k1, k2, k3⟩ := key u v e f g h (d-b) (by positivity) (by positivity) huv hf hg
      (by have w := mul_nonneg (neg_nonneg.2 hh) hp0; linarith) (by have w := mul_nonneg (neg_nonneg.2 hh) hq0; linarith)
    have k4 : ((d:ℤ)-b-e)*(d-b-h) ≤ (d-e)*(d-h) := by
      have w1 := mul_nonneg hb.le (sub_nonneg.2 k1)
      have w2 := mul_nonneg hb.le (show (0:ℤ) ≤ d - h by linarith)
      linarith
    have k5 : (b:ℤ)*c = f*g - (d-e)*(d-h) := by
      have : (a:ℤ) = e + h - d := by linarith
      rw [this] at hdt
      linear_combination -hdt
    have k6 := mul_pos hb hc
    linarith
  rcases lt_or_ge ((d:ℤ) - b) 0 with hneg | hd'
  · -- `E⁻¹ A E` has a negative entry, which must be `-1`; use `bridge`
    have ha0 : (0:ℤ) ≤ a := by positivity
    have hd0 : (0:ℤ) ≤ d := by positivity
    have hbd : (b:ℤ) = d + 1 := by
      by_contra hne
      have w1 : (0:ℤ) ≤ (b:ℤ) - d - 2 := by omega
      have w2 := mul_nonneg w1 (show (0:ℤ) ≤ (a:ℤ) + b by linarith)
      have w3 := mul_pos hb hc'
      linarith
    have hC : (0:ℤ) < (c:ℤ) - a - 1 := by linarith
    have hca : (c:ℤ) ≤ 2 * a := by
      have w1 : (0:ℤ) ≤ (c:ℤ) - a - 2 := by omega
      have w2 := mul_nonneg hd0 w1
      rw [hbd] at hreg
      linarith
    have hdet' : (p:ℤ)*v - q*u = 1 ∨ (p:ℤ)*v - q*u = -1 := by
      push_cast at hdet
      rcases hdet with h0 | h0
      · left; linear_combination h0
      · right; linear_combination h0
    obtain ⟨hup, hvq⟩ := turn a b c d e f g h p q u v ha0 hd0 (by positivity) (by positivity)
      hf hg hp0 hq0 (by positivity) (by positivity) hbd hC hca hdet' htr hdt
      (by linear_combination F3 + ((p:ℤ) + u) * hbd) (by linear_combination F4 + ((q:ℤ) + v) * hbd)
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (show u ≤ p by exact_mod_cast hup)
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le (show v ≤ q by exact_mod_cast hvq)
    obtain ⟨γ, hγ⟩ : ∃ γ : ℕ, c = a + γ + 2 := ⟨c - a - 2, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, a = n + γ + 2 := ⟨2 * a - c, by omega⟩
    have eb : b = d + 1 := by omega
    have ec : c = n + 2*γ + 4 := by omega
    have s1 : SSE (m2 a b c d) (m2 (n+d+2) (n+2*d+4) (γ+1) γ) := by
      rw [hn, eb, ec]
      exact bridge d γ n
    have za : (a:ℤ) = n + γ + 2 := by exact_mod_cast hn
    have zc : (c:ℤ) = n + 2*γ + 4 := by exact_mod_cast ec
    have zx : (p:ℤ) = u + x := by exact_mod_cast hx
    have zy : (q:ℤ) = v + y := by exact_mod_cast hy
    have D1 : (p:ℤ)*v - q*u = (x:ℤ)*v - y*u := by rw [zx, zy]; ring
    rw [D1] at hdet'
    simp only [za, hbd, zc, zx, zy] at E1 E2 F3 F4 hreg
    refine sse_trans s1 (ih (n+d+2) (n+2*d+4) (γ+1) γ e f g h x y u v (by omega) (by omega)
      (by omega) (by exact_mod_cast hf) (by exact_mod_cast hg) hdet' ?_ ?_ ?_ ?_ ?_)
    · zify; linear_combination E1 - F3
    · zify; linear_combination E2 - F4
    · zify; linear_combination F3
    · zify; linear_combination F4
    · zify; linarith
  obtain ⟨c', hc1⟩ := Int.eq_ofNat_of_zero_le hc'.le
  obtain ⟨d', hd1⟩ := Int.eq_ofNat_of_zero_le hd'
  rw [hc1] at F3 F4 hc'; rw [hd1] at F3 F4
  have s1 : SSE (m2 a b c d) (m2 (a+b) b c' d') :=
    step_low a b c d (a+b) c' d' (by exact_mod_cast hc) (by exact_mod_cast hc') rfl
      (by zify; linarith) (by zify; linarith)
  refine sse_trans s1 (ih (a+b) b c' d' e f g h p q u v (by omega) (by exact_mod_cast hb)
    (by exact_mod_cast hc') (by exact_mod_cast hf) (by exact_mod_cast hg) ?_ ?_ ?_ ?_ ?_ ?_)
  · push_cast at hdet
    rcases hdet with h | h
    · left; linear_combination h
    · right; linear_combination h
  · zify; linear_combination E1
  · zify; linear_combination E2
  · exact_mod_cast F3
  · exact_mod_cast F4
  · zify
    have e1 : (d:ℤ) = d' + b := by linarith
    have e2 : (c:ℤ) = c' + a + b - d := by linarith
    rw [e2, e1] at hreg
    linarith

theorem descent : ∀ N : ℕ, ∀ a b c d e f g h p q r s : ℕ, p+q+r+s = N → 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      b*c ≤ a*d + 2*(a + d) → SSE (m2 a b c d) (m2 e f g h) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a b c d e f g h p q r s hN hb hc hf hg hdet E1 E2 E3 E4 hreg
  have ih' : ∀ a b c d e f g h p q r s : ℕ, p+q+r+s < N → 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      b*c ≤ a*d + 2*(a + d) → SSE (m2 a b c d) (m2 e f g h) :=
    fun a b c d e f g h p q r s hlt => ih _ hlt a b c d e f g h p q r s rfl
  rcases le_or_gt p r with hpr | hpr <;> rcases le_or_gt q s with hqs | hqs
  · exact core N ih' a b c d e f g h p q r s hN hb hc hf hg hdet E1 E2 E3 E4 hreg hpr hqs
  · rcases hpr.lt_or_eq with hpr' | hpr'
    · -- p < r, s < q : the swap
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hpr'
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hqs
      have hz : p = 0 ∧ s = 0 ∧ u = 0 ∧ v = 0 := by
        push_cast at hdet
        have h1 : (0:ℤ) ≤ p := by positivity
        have h2 : (0:ℤ) ≤ s := by positivity
        have h3 : (0:ℤ) ≤ u := by positivity
        have h4 : (0:ℤ) ≤ v := by positivity
        have : (p:ℤ) + s + u + v ≤ 0 := by
          rcases hdet with h | h <;>
          linarith [mul_nonneg h1 h2, mul_nonneg h1 h4, mul_nonneg h2 h3, mul_nonneg h3 h4]
        omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
      have e1 : a = h := by simpa using E2
      have e2 : b = g := by simpa using E1
      have e3 : c = f := by simpa using E4
      have e4 : d = e := by simpa using E3
      subst e1; subst e2; subst e3; subst e4
      exact sse_swap _ _ _ _
    · refine sse_trans (sse_swap a b c d) (core N ih' d c b a e f g h r s p q (by omega) hc hb hf hg ?_ ?_ ?_ ?_ ?_ ?_ hpr'.ge hqs.le)
      · rcases hdet with h | h
        · right; linear_combination -h
        · left; linear_combination -h
      · linarith
      · linarith
      · linarith
      · linarith
      · rw [Nat.mul_comm c b, Nat.mul_comm d a]; linarith
  · rcases hqs.lt_or_eq with hqs' | hqs'
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hpr
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_lt hqs'
      have hz : r = 0 ∧ q = 0 ∧ u = 0 ∧ v = 0 := by
        push_cast at hdet
        have h1 : (0:ℤ) ≤ r := by positivity
        have h2 : (0:ℤ) ≤ q := by positivity
        have h3 : (0:ℤ) ≤ u := by positivity
        have h4 : (0:ℤ) ≤ v := by positivity
        have : (r:ℤ) + q + u + v ≤ 0 := by
          rcases hdet with h | h <;>
          linarith [mul_nonneg h1 h2, mul_nonneg h1 h4, mul_nonneg h2 h3, mul_nonneg h3 h4]
        omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hz
      have e1 : a = e := by simpa using E1
      have e2 : b = f := by simpa using E2
      have e3 : c = g := by simpa using E3
      have e4 : d = h := by simpa using E4
      subst e1; subst e2; subst e3; subst e4
      exact SSE.refl _
    · refine sse_trans (sse_swap a b c d) (core N ih' d c b a e f g h r s p q (by omega) hc hb hf hg ?_ ?_ ?_ ?_ ?_ ?_ hpr.le hqs'.ge)
      · rcases hdet with h | h
        · right; linear_combination -h
        · left; linear_combination -h
      · linarith
      · linarith
      · linarith
      · linarith
      · rw [Nat.mul_comm c b, Nat.mul_comm d a]; linarith
  · refine sse_trans (sse_swap a b c d) (core N ih' d c b a e f g h r s p q (by omega) hc hb hf hg ?_ ?_ ?_ ?_ ?_ ?_ hpr.le hqs.le)
    · rcases hdet with h | h
      · right; linear_combination -h
      · left; linear_combination -h
    · linarith
    · linarith
    · linarith
    · linarith
    · rw [Nat.mul_comm c b, Nat.mul_comm d a]; linarith

/-- `A = W T`, `B = T W` with `T ≥ 0`: one move. -/
theorem one_move (p q r s i j k l : ℕ) :
    SSE (m2 (p*i+q*k) (p*j+q*l) (r*i+s*k) (r*j+s*l)) (m2 (i*p+j*r) (i*q+j*s) (k*p+l*r) (k*q+l*s)) := by
  refine sse_of (![![p,q],![r,s]] : Mat 2 2) (![![i,j],![k,l]] : Mat 2 2) ?_ ?_ <;>
  · funext u v
    fin_cases u <;> fin_cases v <;> simp [mul, m2, List.finRange_succ]

/-- From 2x2 to 3x3. -/
theorem open_step (e f k u v p q : ℕ) :
    SSE (m2 e f (u+k*p) (v+k*q)) (![![v,v*k,u],![q,q*k,p],![f,f*k,e]] : Mat 3 3) := by
  refine sse_of (![![0,0,1],![1,k,0]] : Mat 2 3) (![![u,v],![p,q],![e,f]] : Mat 3 2) ?_ ?_ <;>
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mul, m2, List.finRange_succ]

/-- Conjugation of a 3x3 matrix by a shear. -/
theorem shear_step (x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ n : ℕ) :
    SSE (![![x₁,y₁+z₁*n,z₁],![x₂,y₂+z₂*n,z₂],![x₃,y₃+z₃*n,z₃]] : Mat 3 3)
        (![![x₁,y₁,z₁],![x₂,y₂,z₂],![n*x₂+x₃,n*y₂+y₃,n*z₂+z₃]] : Mat 3 3) := by
  refine sse_of (![![x₁,y₁,z₁],![x₂,y₂,z₂],![x₃,y₃,z₃]] : Mat 3 3)
    (![![1,0,0],![0,1,0],![0,n,1]] : Mat 3 3) ?_ ?_ <;>
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mul, List.finRange_succ]

/-- From 3x3 back to 2x2. -/
theorem close_step (p q r s a c h y : ℕ) :
    SSE (![![h*s,h*c,h*r],![q,a,p],![y*s,y*c,y*r]] : Mat 3 3) (m2 a (q*h+p*y) c (s*h+r*y)) := by
  refine sse_of (![![0,h],![1,0],![0,y]] : Mat 3 2) (![![q,a,p],![s,c,r]] : Mat 2 3) ?_ ?_ <;>
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mul, m2, List.finRange_succ]

/-- `T = [[-n,y],[z,l]]` with exactly one negative entry: three moves join `B = T W` and `A = W T`. -/
theorem one_neg (p q r s n y z l a b c d e f g h : ℕ) (hdet : p*s = q*r + 1) (hn : 0 < n) (hy : 0 < y)
    (ha : a + n*p = z*q) (hb : b = q*l + p*y) (hc : c + n*r = z*s) (hd : d = s*l + r*y)
    (he : e + n*p = y*r) (hf : f + n*q = y*s) (hg : g = l*r + z*p) (hh : h = l*s + z*q) :
    SSE (m2 e f g h) (m2 a b c d) := by
  have hle : n*e ≤ z*f := by
    zify at hdet hn hy ha he hf ⊢
    by_contra hlt
    push Not at hlt
    have hq0 : (0:ℤ) ≤ q := by positivity
    have w1 := mul_nonneg hq0 (sub_nonneg.2 hlt.le)
    have w2 : (q:ℤ)*(n*e - z*f) = -((a:ℤ)*f + n*y) := by
      linear_combination (f:ℤ)*ha + (n:ℤ)*q*he - (n:ℤ)*p*hf - (n:ℤ)*y*hdet
    have w3 : (0:ℤ) ≤ (a:ℤ)*f := by positivity
    have w4 := mul_pos hn hy
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  have h1 := open_step e f z (l*r) (l*s) p q
  have k1 : l*s*z = l*c + l*r*n := by zify at hc ⊢; linear_combination -(l:ℤ)*hc
  have k2 : q*z = a + p*n := by zify at ha ⊢; linear_combination -ha
  have k3 : f*z = m + e*n := by zify at hm ⊢; linear_combination hm
  rw [k1, k2, k3] at h1
  have h2 := shear_step (l*s) (l*c) (l*r) q a p f m e n
  have k4 : n*q + f = y*s := by linarith
  have k5 : n*a + m = y*c := by
    zify at ha hc he hf hm ⊢
    linear_combination -hm - (n:ℤ)*he + (z:ℤ)*hf + (n:ℤ)*ha - (y:ℤ)*hc
  have k6 : n*p + e = y*r := by linarith
  rw [k4, k5, k6] at h2
  have h3 := close_step p q r s a c l y
  rw [hb, hd, hg, hh]
  exact sse_trans h1 (sse_trans h2 h3)

/-- the middle matrix `T = W⁻¹ A = B W⁻¹` -/
theorem middle (a b c d e f g h p q r s : ℤ) (hdet : p*s - q*r = 1)
    (E1 : a*p + b*r = p*e + q*g) (E2 : a*q + b*s = p*f + q*h)
    (E3 : c*p + d*r = r*e + s*g) (E4 : c*q + d*s = r*f + s*h) :
    ∃ i j k l : ℤ, a = p*i + q*k ∧ b = p*j + q*l ∧ c = r*i + s*k ∧ d = r*j + s*l ∧
      e = p*i + r*j ∧ f = q*i + s*j ∧ g = p*k + r*l ∧ h = q*k + s*l := by
  refine ⟨s*a - q*c, s*b - q*d, p*c - r*a, p*d - r*b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -a*hdet
  · linear_combination -b*hdet
  · linear_combination -c*hdet
  · linear_combination -d*hdet
  · linear_combination -s*E1 + q*E3 - e*hdet
  · linear_combination -s*E2 + q*E4 - f*hdet
  · linear_combination -p*E3 + r*E1 - g*hdet
  · linear_combination -p*E4 + r*E2 - h*hdet

/-- If the diagonal of `T` is nonnegative, so are the other two entries. -/
theorem off_nonneg (p q r s i j k l : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hdet : p*s - q*r = 1) (hi : 0 ≤ i) (hl : 0 ≤ l) (hb : 0 < p*j + q*l) (hc : 0 < r*i + s*k)
    (hT : i*l < j*k) : 0 ≤ j ∧ 0 ≤ k := by
  have hil := mul_nonneg hi hl
  have both : ¬ (j < 0 ∧ k < 0) := by
    rintro ⟨hj, hk⟩
    have w1 : (p*(-j)) * (s*(-k)) < (q*l) * (r*i) :=
      mul_lt_mul'' (by linarith) (by linarith) (mul_nonneg hp (by linarith)) (mul_nonneg hs (by linarith))
    have w2 : (p*(-j)) * (s*(-k)) = (q*r + 1)*(j*k) := by linear_combination (j*k)*hdet
    have w3 := mul_nonneg (mul_nonneg hq hr) (sub_nonneg.2 hT.le)
    linarith
  constructor
  · by_contra hj
    push Not at hj
    rcases lt_or_ge k 0 with hk | hk
    · exact both ⟨hj, hk⟩
    · have w := mul_nonneg (show (0:ℤ) ≤ -j by linarith) hk
      linarith
  · by_contra hk
    push Not at hk
    rcases lt_or_ge j 0 with hj | hj
    · exact both ⟨hj, hk⟩
    · have w := mul_nonneg hj (show (0:ℤ) ≤ -k by linarith)
      linarith

/-- Either `A` and `B` are joined, or both diagonal entries of `T` are negative. -/
theorem joined (a b c d e f g h p q r s : ℕ) (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : (p:ℤ)*s - q*r = 1)
    (E1 : a*p + b*r = p*e + q*g) (E2 : a*q + b*s = p*f + q*h)
    (E3 : c*p + d*r = r*e + s*g) (E4 : c*q + d*s = r*f + s*h) (hneg : a*d < b*c) :
    SSE (m2 a b c d) (m2 e f g h) ∨ ∃ x y z w : ℕ, 0 < x ∧ 0 < w ∧
      a + p*x = q*z ∧ b + q*w = p*y ∧ c + r*x = s*z ∧ d + s*w = r*y ∧
      e + p*x = r*y ∧ f + q*x = s*y ∧ g + r*w = p*z ∧ h + s*w = q*z := by
  have hdet' : p*s = q*r + 1 := by zify; linarith
  zify at E1 E2 E3 E4 hneg hb hc hf hg
  obtain ⟨i, j, k, l, ia, ib, ic, id, ie, jf, ig, ih⟩ := middle a b c d e f g h p q r s hdet E1 E2 E3 E4
  have hp : (0:ℤ) ≤ p := by positivity
  have hq : (0:ℤ) ≤ q := by positivity
  have hr : (0:ℤ) ≤ r := by positivity
  have hs : (0:ℤ) ≤ s := by positivity
  have hT : i*l < j*k := by
    have w : (a:ℤ)*d - b*c = i*l - j*k := by
      rw [ia, ib, ic, id]; linear_combination (i*l - j*k)*hdet
    linarith
  have hb' : 0 < (p:ℤ)*j + q*l := by rw [← ib]; exact hb
  have hc' : 0 < (r:ℤ)*i + s*k := by rw [← ic]; exact hc
  have hf' : 0 < (q:ℤ)*i + s*j := by rw [← jf]; exact hf
  have hg' : 0 < (p:ℤ)*k + r*l := by rw [← ig]; exact hg
  rcases lt_or_ge i 0 with hi | hi
  · have hj : 0 < j := by
      by_contra hj
      push Not at hj
      have w1 := mul_nonneg hq (neg_nonneg.2 hi.le)
      have w2 := mul_nonneg hs (neg_nonneg.2 hj)
      linarith
    have hk : 0 < k := by
      by_contra hk
      push Not at hk
      have w1 := mul_nonneg hr (neg_nonneg.2 hi.le)
      have w2 := mul_nonneg hs (neg_nonneg.2 hk)
      linarith
    obtain ⟨x, rfl⟩ : ∃ x : ℕ, i = -(x:ℤ) := ⟨(-i).toNat, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y : ℕ, j = (y:ℤ) := ⟨j.toNat, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = (z:ℤ) := ⟨k.toNat, by omega⟩
    have hx : 0 < x := by omega
    have hy : 0 < y := by omega
    rcases lt_or_ge l 0 with hl | hl
    · right
      obtain ⟨w, rfl⟩ : ∃ w : ℕ, l = -(w:ℤ) := ⟨(-l).toNat, by omega⟩
      refine ⟨x, y, z, w, hx, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> zify <;> linarith
    · left
      obtain ⟨l, rfl⟩ : ∃ n : ℕ, l = (n:ℤ) := ⟨l.toNat, by omega⟩
      refine sse_symm (one_neg p q r s x y z l a b c d e f g h hdet' hx hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
        zify <;> linarith
  · rcases lt_or_ge l 0 with hl | hl
    · left
      have hj : 0 < j := by
        by_contra hj
        push Not at hj
        have w1 := mul_nonneg hq (neg_nonneg.2 hl.le)
        have w2 := mul_nonneg hp (neg_nonneg.2 hj)
        linarith
      have hk : 0 < k := by
        by_contra hk
        push Not at hk
        have w1 := mul_nonneg hr (neg_nonneg.2 hl.le)
        have w2 := mul_nonneg hp (neg_nonneg.2 hk)
        linarith
      obtain ⟨w, rfl⟩ : ∃ w : ℕ, l = -(w:ℤ) := ⟨(-l).toNat, by omega⟩
      obtain ⟨x, rfl⟩ : ∃ x : ℕ, i = (x:ℤ) := ⟨i.toNat, by omega⟩
      obtain ⟨y, rfl⟩ : ∃ y : ℕ, j = (y:ℤ) := ⟨j.toNat, by omega⟩
      obtain ⟨z, rfl⟩ : ∃ z : ℕ, k = (z:ℤ) := ⟨k.toNat, by omega⟩
      have hw : 0 < w := by omega
      have hz : 0 < z := by omega
      have S : SSE (m2 h g f e) (m2 d c b a) := by
        refine one_neg s r q p w z y x d c b a h g f e (by linarith) hw hz ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          zify <;> linarith
      exact sse_trans (sse_swap a b c d) (sse_trans (sse_symm S) (sse_swap h g f e))
    · left
      obtain ⟨hj, hk⟩ := off_nonneg p q r s i j k l hp hq hr hs hdet hi hl hb' hc' hT
      obtain ⟨i, rfl⟩ : ∃ n : ℕ, i = (n:ℤ) := ⟨i.toNat, by omega⟩
      obtain ⟨j, rfl⟩ : ∃ n : ℕ, j = (n:ℤ) := ⟨j.toNat, by omega⟩
      obtain ⟨k, rfl⟩ : ∃ n : ℕ, k = (n:ℤ) := ⟨k.toNat, by omega⟩
      obtain ⟨l, rfl⟩ : ∃ n : ℕ, l = (n:ℤ) := ⟨l.toNat, by omega⟩
      have ea : a = p*i + q*k := by exact_mod_cast ia
      have eb : b = p*j + q*l := by exact_mod_cast ib
      have ec : c = r*i + s*k := by exact_mod_cast ic
      have ed : d = r*j + s*l := by exact_mod_cast id
      have ee : e = i*p + j*r := by zify; linarith
      have ef : f = i*q + j*s := by zify; linarith
      have eg : g = k*p + l*r := by zify; linarith
      have eh : h = k*q + l*s := by zify; linarith
      rw [ea, eb, ec, ed, ee, ef, eg, eh]
      exact one_move p q r s i j k l

/-- If `A W₁ = W₁ M` and `A (W₁ W₂) = (W₁ W₂) B`, then `M W₂ = W₂ B`. -/
theorem split_right (a b c d e f g h p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ a₁ b₁ c₁ d₁ : ℤ) (D : p₁*s₁ - q₁*r₁ = 1)
    (F1 : a*p₁ + b*r₁ = p₁*a₁ + q₁*c₁) (F2 : a*q₁ + b*s₁ = p₁*b₁ + q₁*d₁)
    (F3 : c*p₁ + d*r₁ = r₁*a₁ + s₁*c₁) (F4 : c*q₁ + d*s₁ = r₁*b₁ + s₁*d₁)
    (E1 : a*(p₁*p₂ + q₁*r₂) + b*(r₁*p₂ + s₁*r₂) = (p₁*p₂ + q₁*r₂)*e + (p₁*q₂ + q₁*s₂)*g)
    (E2 : a*(p₁*q₂ + q₁*s₂) + b*(r₁*q₂ + s₁*s₂) = (p₁*p₂ + q₁*r₂)*f + (p₁*q₂ + q₁*s₂)*h)
    (E3 : c*(p₁*p₂ + q₁*r₂) + d*(r₁*p₂ + s₁*r₂) = (r₁*p₂ + s₁*r₂)*e + (r₁*q₂ + s₁*s₂)*g)
    (E4 : c*(p₁*q₂ + q₁*s₂) + d*(r₁*q₂ + s₁*s₂) = (r₁*p₂ + s₁*r₂)*f + (r₁*q₂ + s₁*s₂)*h) :
    a₁*p₂ + b₁*r₂ = p₂*e + q₂*g ∧ a₁*q₂ + b₁*s₂ = p₂*f + q₂*h ∧
    c₁*p₂ + d₁*r₂ = r₂*e + s₂*g ∧ c₁*q₂ + d₁*s₂ = r₂*f + s₂*h := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination s₁*(E1 - p₂*F1 - r₂*F2) - q₁*(E3 - p₂*F3 - r₂*F4) - (a₁*p₂ + b₁*r₂ - p₂*e - q₂*g)*D
  · linear_combination s₁*(E2 - q₂*F1 - s₂*F2) - q₁*(E4 - q₂*F3 - s₂*F4) - (a₁*q₂ + b₁*s₂ - p₂*f - q₂*h)*D
  · linear_combination p₁*(E3 - p₂*F3 - r₂*F4) - r₁*(E1 - p₂*F1 - r₂*F2) - (c₁*p₂ + d₁*r₂ - r₂*e - s₂*g)*D
  · linear_combination p₁*(E4 - q₂*F3 - s₂*F4) - r₁*(E2 - q₂*F1 - s₂*F2) - (c₁*q₂ + d₁*s₂ - r₂*f - s₂*h)*D

/-- Conjugators `W ≥ 0` with `det W = 1`, by induction on the sum of the entries of `W`. -/
theorem gap_descent (h1 : H1) (h2 : H2) : ∀ N : ℕ, ∀ a b c d e f g h p q r s : ℕ, p+q+r+s = N →
      0 < b → 0 < c → 0 < f → 0 < g → 0 < a + d → (p:ℤ)*s - q*r = 1 →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h → SSE (m2 a b c d) (m2 e f g h) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a b c d e f g h p q r s hN hb hc hf hg htr hdet E1 E2 E3 E4
  rcases Nat.lt_or_ge (a*d + 2*(a + d)) (b*c) with hbig | hsmall
  swap
  · exact descent _ a b c d e f g h p q r s rfl hb hc hf hg (Or.inl hdet) E1 E2 E3 E4 hsmall
  by_cases hs : ∃ p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ a₁ b₁ c₁ d₁ : ℕ, p₁*s₁ = q₁*r₁ + 1 ∧
      p = p₁*p₂ + q₁*r₂ ∧ q = p₁*q₂ + q₁*s₂ ∧ r = r₁*p₂ + s₁*r₂ ∧ s = r₁*q₂ + s₁*s₂ ∧
      p₁ + q₁ + r₁ + s₁ < p + q + r + s ∧ p₂ + q₂ + r₂ + s₂ < p + q + r + s ∧ 0 < b₁ ∧ 0 < c₁ ∧
      a*p₁ + b*r₁ = p₁*a₁ + q₁*c₁ ∧ a*q₁ + b*s₁ = p₁*b₁ + q₁*d₁ ∧
      c*p₁ + d*r₁ = r₁*a₁ + s₁*c₁ ∧ c*q₁ + d*s₁ = r₁*b₁ + s₁*d₁
  · obtain ⟨p₁, q₁, r₁, s₁, p₂, q₂, r₂, s₂, a₁, b₁, c₁, d₁, D, ep, eq, er, es, l1, l2, hb1, hc1,
      F1, F2, F3, F4⟩ := hs
    have D1 : (p₁:ℤ)*s₁ - q₁*r₁ = 1 := by
      have D' : (p₁:ℤ)*s₁ = q₁*r₁ + 1 := by exact_mod_cast D
      linarith
    have S1 := ih _ (lt_of_lt_of_eq l1 hN) a b c d a₁ b₁ c₁ d₁ p₁ q₁ r₁ s₁ rfl hb hc hb1 hc1 htr D1 F1 F2 F3 F4
    have l2' := lt_of_lt_of_eq l2 hN
    subst ep eq er es
    zify at F1 F2 F3 F4 E1 E2 E3 E4
    push_cast at hdet
    have D2 : (p₂:ℤ)*s₂ - q₂*r₂ = 1 := by linear_combination hdet - ((p₂:ℤ)*s₂ - q₂*r₂)*D1
    obtain ⟨G1, G2, G3, G4⟩ := split_right a b c d e f g h p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ a₁ b₁ c₁ d₁ D1
      F1 F2 F3 F4 E1 E2 E3 E4
    obtain ⟨t1, _⟩ := trdet (a:ℤ) b c d a₁ b₁ c₁ d₁ p₁ q₁ r₁ s₁ (Or.inl D1) F1 F2 F3 F4
    have htr1 : 0 < a₁ + d₁ := by omega
    exact sse_trans S1 (ih _ l2' a₁ b₁ c₁ d₁ e f g h p₂ q₂ r₂ s₂ rfl hb1 hc1 hf hg htr1 D2
      (by exact_mod_cast G1) (by exact_mod_cast G2) (by exact_mod_cast G3) (by exact_mod_cast G4))
  · rcases joined a b c d e f g h p q r s hb hc hf hg hdet E1 E2 E3 E4 (by omega) with hJ | hJ
    · exact hJ
    · obtain ⟨x, y, z, w, hx, hw, e1, e2, e3, e4, e5, e6, e7, e8⟩ := hJ
      have hd : p*s = q*r + 1 := by zify; linarith
      have hgap : ∀ p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ a₁ b₁ c₁ d₁ : ℕ, p₁*s₁ = q₁*r₁ + 1 →
          p = p₁*p₂ + q₁*r₂ → q = p₁*q₂ + q₁*s₂ → r = r₁*p₂ + s₁*r₂ → s = r₁*q₂ + s₁*s₂ →
          p₁ + q₁ + r₁ + s₁ < p + q + r + s → p₂ + q₂ + r₂ + s₂ < p + q + r + s → 0 < b₁ → 0 < c₁ →
          a*p₁ + b*r₁ = p₁*a₁ + q₁*c₁ → a*q₁ + b*s₁ = p₁*b₁ + q₁*d₁ →
          c*p₁ + d*r₁ = r₁*a₁ + s₁*c₁ → c*q₁ + d*s₁ = r₁*b₁ + s₁*d₁ → False :=
        fun p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ a₁ b₁ c₁ d₁ u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 =>
          hs ⟨p₁, q₁, r₁, s₁, p₂, q₂, r₂, s₂, a₁, b₁, c₁, d₁, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13⟩
      by_cases hC : ∃ C : ℕ, 2*C^3 ≤ a + d ∧ b*c ≤ a*d + C*(a + d)
      · exact h1 p q r s x y z w a b c d e f g h hd hx hw e1 e2 e3 e4 e5 e6 e7 e8 hb hc hf hg htr hgap ⟨hbig, hC⟩
      · exact h2 p q r s x y z w a b c d e f g h hd hx hw e1 e2 e3 e4 e5 e6 e7 e8 hb hc hf hg htr hgap
          ⟨hbig, fun C h3 => lt_of_not_ge fun h4 => hC ⟨C, h3, h4⟩⟩

/-- Both signs of `det W`. -/
theorem all_nonneg (h1 : H1) (h2 : H2) : ∀ a b c d e f g h p q r s : ℕ, 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      0 < a + d → SSE (m2 a b c d) (m2 e f g h) := by
  intro a b c d e f g h p q r s hb hc hf hg hdet E1 E2 E3 E4 htr
  rcases hdet with hD | hD
  · exact gap_descent h1 h2 _ a b c d e f g h p q r s rfl hb hc hf hg htr hD E1 E2 E3 E4
  · exact sse_trans (sse_swap a b c d) (gap_descent h1 h2 _ d c b a e f g h r s p q rfl hc hb hf hg
      (by omega) (by linear_combination -hD) (by linarith) (by linarith) (by linarith) (by linarith))

/-- a nonnegative unimodular `P` with `P A = B P` -/
theorem nonneg_case
    (hK : ∀ a b c d e f g h p q r s : ℕ, 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      0 < a + d → SSE (m2 a b c d) (m2 e f g h))
    (a b c d e f g h : ℕ) (p q r s : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : 0 < e + h)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    SSE (m2 a b c d) (m2 e f g h) := by
  lift p to ℕ using hp
  lift q to ℕ using hq
  lift r to ℕ using hr
  lift s to ℕ using hs
  exact sse_symm (hK e f g h a b c d p q r s hf hg hb hc hdet
    (by exact_mod_cast E1.symm) (by exact_mod_cast E2.symm)
    (by exact_mod_cast E3.symm) (by exact_mod_cast E4.symm) hreg)

/-- a unimodular `P` with `P A = B P` whose adjugate is nonnegative -/
theorem adj_case
    (hK : ∀ a b c d e f g h p q r s : ℕ, 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      0 < a + d → SSE (m2 a b c d) (m2 e f g h))
    (a b c d e f g h : ℕ) (p q r s : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : 0 < a + d)
    (hp : 0 ≤ p) (hq : q ≤ 0) (hr : r ≤ 0) (hs : 0 ≤ s) :
    SSE (m2 a b c d) (m2 e f g h) := by
  obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs
  obtain ⟨q', hq'⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hq)
  obtain ⟨r', hr'⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hr)
  have e1 : q = -(q':ℤ) := by linarith
  have e2 : r = -(r':ℤ) := by linarith
  subst e1; subst e2
  -- entries of `A * adj P = adj P * B`, i.e. of `(det P) * (A Q - Q B) = 0`
  have key1 : ∀ x y : ℤ, ((p:ℤ)*s - -(q':ℤ) * -(r':ℤ)) * x = ((p:ℤ)*s - -(q':ℤ) * -(r':ℤ)) * y → x = y := by
    intro x y hxy
    rcases hdet with h | h <;> rw [h] at hxy <;> linarith
  refine hK a b c d e f g h s q' r' p hb hc hf hg ?_ ?_ ?_ ?_ ?_ hreg
  · rcases hdet with h | h
    · left; linear_combination h
    · right; linear_combination h
  · zify; apply key1; linear_combination (s:ℤ)*(s:ℤ)*E1 + (s:ℤ)*(r':ℤ)*E2 + (q':ℤ)*(s:ℤ)*E3 + (q':ℤ)*(r':ℤ)*E4
  · zify; apply key1; linear_combination (s:ℤ)*(q':ℤ)*E1 + (s:ℤ)*(p:ℤ)*E2 + (q':ℤ)*(q':ℤ)*E3 + (q':ℤ)*(p:ℤ)*E4
  · zify; apply key1; linear_combination (r':ℤ)*(s:ℤ)*E1 + (r':ℤ)*(r':ℤ)*E2 + (p:ℤ)*(s:ℤ)*E3 + (p:ℤ)*(r':ℤ)*E4
  · zify; apply key1; linear_combination (r':ℤ)*(q':ℤ)*E1 + (r':ℤ)*(p:ℤ)*E2 + (p:ℤ)*(q':ℤ)*E3 + (p:ℤ)*(p:ℤ)*E4

/-- An integer conjugator whose first entry is nonnegative reduces to the nonnegative conjugators of `hK`. -/
theorem region_aux
    (hK : ∀ a b c d e f g h p q r s : ℕ, 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      0 < a + d → SSE (m2 a b c d) (m2 e f g h))
    (a b c d e f g h : ℕ) (p q r s : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : 0 < a + d) (hp : 0 ≤ p) :
    SSE (m2 a b c d) (m2 e f g h) := by
  obtain ⟨t1, t2⟩ := trdet (e:ℤ) f g h a b c d p q r s hdet E1.symm E2.symm E3.symm E4.symm
  have hreg' : 0 < e + h := by zify at hreg ⊢; linarith
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  have hc' : (0:ℤ) < c := by exact_mod_cast hc
  have hf' : (0:ℤ) < f := by exact_mod_cast hf
  have hg' : (0:ℤ) < g := by exact_mod_cast hg
  have hdetn : (-p)*(-s) - (-q)*(-r) = 1 ∨ (-p)*(-s) - (-q)*(-r) = -1 := by
    simpa only [neg_mul_neg] using hdet
  have N1 : (-p)*a + (-q)*c = e*(-p) + f*(-r) := by linear_combination -E1
  have N2 : (-p)*b + (-q)*d = e*(-q) + f*(-s) := by linear_combination -E2
  have N3 : (-r)*a + (-s)*c = g*(-p) + h*(-r) := by linear_combination -E3
  have N4 : (-r)*b + (-s)*d = g*(-q) + h*(-s) := by linear_combination -E4
  have P1 := nonneg_case hK a b c d e f g h p q r s hb hc hf hg hdet E1 E2 E3 E4 hreg'
  have P2 := nonneg_case hK a b c d e f g h (-p) (-q) (-r) (-s) hb hc hf hg hdetn N1 N2 N3 N4 hreg'
  have Q1 := adj_case hK a b c d e f g h p q r s hb hc hf hg hdet E1 E2 E3 E4 hreg
  have Q2 := adj_case hK a b c d e f g h (-p) (-q) (-r) (-s) hb hc hf hg hdetn N1 N2 N3 N4 hreg
  have R1 := no_rows a b c d e f g h p q r s hb' hc' hf' hg' hdet t1.symm t2.symm E3 E4
  have R2 := no_rows a b c d e f g h (-p) (-q) (-r) (-s) hb' hc' hf' hg' hdetn t1.symm t2.symm N3 N4
  have C1 := no_cols a b c d e f g h p q r s hb' hc' hf' hg' hdet t1.symm t2.symm E2 E4
  have C2 := no_cols a b c d e f g h (-p) (-q) (-r) (-s) hb' hc' hf' hg' hdetn t1.symm t2.symm N2 N4
  have small : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → x + y = 1 → x = 0 ∨ y = 0 := by
    intro x y _ _ _; omega
  rcases le_total 0 q with hq | hq <;> rcases le_total 0 r with hr | hr <;>
    rcases le_total 0 s with hs | hs
  · exact P1 hp hq hr hs
  · have h1 := mul_nonneg hp (neg_nonneg.2 hs)
    have h2 := mul_nonneg hq hr
    rcases small (p * -s) (q*r) h1 h2 (by rcases hdet with h | h <;> linarith) with h | h <;>
      rcases mul_eq_zero.1 h with h | h
    · exact Q2 (by omega) (by omega) (by omega) (by omega)
    · exact P1 hp hq hr (by omega)
    · exact (C1 hp hr (by omega) hs).elim
    · exact (R1 hp hq (by omega) hs).elim
  · have h1 := mul_nonneg hp hs
    have h2 := mul_nonneg hq (neg_nonneg.2 hr)
    rcases small (p * s) (q * -r) h1 h2 (by rcases hdet with h | h <;> linarith) with h | h <;>
      rcases mul_eq_zero.1 h with h | h
    · exact (C2 (by omega) (by omega) (by omega) (by omega)).elim
    · exact (R1 hp hq hr (by omega)).elim
    · exact Q1 hp (by omega) hr hs
    · exact P1 hp hq (by omega) hs
  · exact (R1 hp hq hr hs).elim
  · have h1 := mul_nonneg hp hs
    have h2 := mul_nonneg (neg_nonneg.2 hq) hr
    rcases small (p * s) (-q * r) h1 h2 (by rcases hdet with h | h <;> linarith) with h | h <;>
      rcases mul_eq_zero.1 h with h | h
    · exact (R2 (by omega) (by omega) (by omega) (by omega)).elim
    · exact (C1 hp hr hq (by omega)).elim
    · exact P1 hp (by omega) hr hs
    · exact Q1 hp hq (by omega) hs
  · exact (C1 hp hr hq hs).elim
  · exact Q1 hp hq hr hs
  · have h1 := mul_nonneg hp (neg_nonneg.2 hs)
    have h2 := mul_nonneg (neg_nonneg.2 hq) (neg_nonneg.2 hr)
    rcases small (p * -s) (-q * -r) h1 h2 (by rcases hdet with h | h <;> linarith) with h | h <;>
      rcases mul_eq_zero.1 h with h | h
    · exact P2 (by omega) (by omega) (by omega) (by omega)
    · exact Q1 hp hq hr (by omega)
    · exact (R1 hp (by omega) hr hs).elim
    · exact (C1 hp (by omega) hq hs).elim

/-- The same for every integer conjugator. -/
theorem region
    (hK : ∀ a b c d e f g h p q r s : ℕ, 0 < b → 0 < c → 0 < f → 0 < g →
      ((p:ℤ)*s - q*r = 1 ∨ (p:ℤ)*s - q*r = -1) →
      a*p + b*r = p*e + q*g → a*q + b*s = p*f + q*h →
      c*p + d*r = r*e + s*g → c*q + d*s = r*f + s*h →
      0 < a + d → SSE (m2 a b c d) (m2 e f g h))
    (a b c d e f g h : ℕ) (p q r s : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hdet : p*s - q*r = 1 ∨ p*s - q*r = -1)
    (E1 : p*a + q*c = e*p + f*r) (E2 : p*b + q*d = e*q + f*s)
    (E3 : r*a + s*c = g*p + h*r) (E4 : r*b + s*d = g*q + h*s)
    (hreg : 0 < a + d) :
    SSE (m2 a b c d) (m2 e f g h) := by
  rcases le_total 0 p with hp | hp
  · exact region_aux hK a b c d e f g h p q r s hb hc hf hg hdet E1 E2 E3 E4 hreg hp
  · exact region_aux hK a b c d e f g h (-p) (-q) (-r) (-s) hb hc hf hg
      (by simpa only [neg_mul_neg] using hdet)
      (by linear_combination -E1) (by linear_combination -E2)
      (by linear_combination -E3) (by linear_combination -E4) hreg (by omega)

theorem main : H1 → H2 → OMA.R_similar_2x2_implies_sse_R1.H2 := by
  intro h1 h2 a b c d a' b' c' d' hA hB _ _ hP
  obtain ⟨p, q, r, s, hdet, E1, E2, E3, E4⟩ := hP
  have h0 : 0 < a ∨ 0 < d := hA.2.2
  exact region (all_nonneg h1 h2) a b c d a' b' c' d' p q r s hA.1 hA.2.1 hB.1 hB.2.1 hdet E1 E2 E3 E4 (by omega)

end OMA.R_similar_2x2_implies_sse_R1_H2_R1
