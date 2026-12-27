import OMAStatements.S_integral_points_applegate_pratt_sextic_cube_curve
import Mathlib

/-!
Applegate and Pratt, arXiv:2609.20505, §5 after (5.2).

Expand at (0,2) using P = 3x² - 2x + 2. The error in the cube has a
factor 9x³, but the error in the root is strictly between 0 and x²
away from the two small cases. Normalize by δ = gcd(x,2) and write
X = x/δ = m*n. We extract m³ from the root error and n³ from the
complementary quadratic norm. Every prime of n is 1 modulo 3.
In particular, for each fixed signed n, both m and u below are bounded.

Credit: @kumagi
-/

namespace OMA.R_integral_points_applegate_pratt_sextic_cube_curve_R1

open OMA.S_integral_points_applegate_pratt_sextic_cube_curve

/-- Odd abscissae, with no factor of two removed. -/
def H1 : Prop :=
  ∀ m n u : ℤ, 0 < m → 0 < u → (m*n)%2 = 1 →
    3*m*u < n^2 → IsCoprime n (m*u) →
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ n → p%3 = 1) →
    let x := m*n
    let A := 3*x^2-2*x+2
    let Z := m^3*u
    let T := A^2+3*Z*(A+Z)
    let H := 3*x^3-6*x^2+4*x-3
    n^3 ∣ T → u ∣ H → u*T ≠ n^3*H

/-- Even abscissae, with 2 removed from both coordinates. -/
def H2 : Prop :=
  ∀ m n u : ℤ, 0 < m → 0 < u →
    3*m*u < 2*n^2 → IsCoprime n (m*u) →
    (∀ p : ℕ, p.Prime → (p:ℤ) ∣ n → p%3 = 1) →
    let X := m*n
    let A := 6*X^2-2*X+1
    let Z := m^3*u
    let T := A^2+3*Z*(A+Z)
    let H := 24*X^3-24*X^2+8*X-3
    n^3 ∣ T → u ∣ H → u*T ≠ n^3*H

lemma split_prime {A Z n : ℤ} (ha : IsCoprime n A)
    (ht : n ∣ A^2+3*Z*(A+Z)) (p : ℕ) (hp : p.Prime) (hn : (p:ℤ) ∣ n) :
    p%3 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ha' : (A : ZMod p) ≠ 0 := by
    obtain ⟨r,s,h⟩ := ha
    have h₀ : (n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hn
    have h₁ := congrArg (fun t : ℤ => (t : ZMod p)) h
    intro h₂
    simp [h₀,h₂] at h₁
  have hT := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hn.trans ht)
  push_cast at hT
  let a : ZMod p := A
  let z : ZMod p := Z
  change a^2+3*z*(a+z) = 0 at hT
  have hne : a ≠ 0 := ha'
  have hc : ((a+3*z)/a)^3 = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 3 hne)]
    linear_combination 9*z*hT
  have hnot : (a+3*z)/a ≠ 1 := by
    intro hh
    have hz : 3*z = 0 := by simpa using (div_eq_one_iff_eq hne).mp hh
    rw [hz,zero_mul,add_zero] at hT
    exact pow_ne_zero 2 hne hT
  have ho := orderOf_eq_prime hc hnot
  have hpos : (a+3*z)/a ≠ 0 := by
    intro h
    simp [h] at hc
  have hd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hpos)
  rw [ho] at hd
  have := hp.two_le
  omega


lemma split_factors {X Z A H δ : ℤ} (hx : X ≠ 0) (hz : 0 < Z)
    (hb : 3*Z < δ*X^2) (ha : IsCoprime X A)
    (he : Z*(A^2+3*Z*(A+Z)) = X^3*H) :
    ∃ m n u : ℤ, X = m*n ∧ Z = m^3*u ∧ 0 < m ∧ 0 < u ∧ 3*m*u < δ*n^2 ∧
      IsCoprime n (m*u) ∧ (∀ p : ℕ, p.Prime → (p:ℤ) ∣ n → p%3 = 1) ∧
      n^3 ∣ A^2+3*Z*(A+Z) ∧ u ∣ H ∧ u*(A^2+3*Z*(A+Z)) = n^3*H := by
  let T := A^2+3*Z*(A+Z)
  let m : ℤ := X.gcd Z
  have hm : 0 < m := by unfold m; exact_mod_cast Int.gcd_pos_of_ne_zero_left Z hx
  obtain ⟨n,hx'⟩ : m ∣ X := Int.gcd_dvd_left X Z
  obtain ⟨r,hz'⟩ : m ∣ Z := Int.gcd_dvd_right X Z
  have hnr : IsCoprime n r := by
    refine ⟨X.gcdA Z,X.gcdB Z,mul_left_cancel₀ hm.ne' ?_⟩
    have h : m = X*X.gcdA Z+Z*X.gcdB Z := Int.gcd_eq_gcd_ab X Z
    linear_combination -h - X.gcdA Z*hx' - X.gcdB Z*hz'
  have hnt : n ∣ T := by
    apply hnr.dvd_of_dvd_mul_left
    refine ⟨m^2*n^2*H, mul_left_cancel₀ hm.ne' ?_⟩
    change Z*T = X^3*H at he
    rw [hx',hz'] at he
    linear_combination he
  have hma := ha.of_isCoprime_of_dvd_left (show m ∣ X from ⟨n,hx'⟩)
  have hna := ha.of_isCoprime_of_dvd_left (show n ∣ X from ⟨m,by rw [hx',mul_comm]⟩)
  have hmt : IsCoprime m T := by
    rw [show T = A^2+(3*r*(A+Z))*m by dsimp [T]; rw [hz']; ring]
    exact (hma.pow_right (n := 2)).add_mul_right_right _
  have hnz : IsCoprime n Z := by
    obtain ⟨s,hs⟩ := hnt
    obtain ⟨v,w,hw⟩ := hna.pow_right (n := 2)
    refine ⟨v+w*s,-3*w*(A+Z),?_⟩
    dsimp [T] at hs
    linear_combination hw - w*hs
  have hm₃ : m^3 ∣ Z := by
    apply (hmt.pow_left (m := 3)).dvd_of_dvd_mul_right
    refine ⟨n^3*H,?_⟩
    change Z*T = X^3*H at he
    rw [he,hx',mul_pow,mul_assoc]
  obtain ⟨u,hu⟩ := hm₃
  have hn₃ : n^3 ∣ T := by
    apply (hnz.pow_left (m := 3)).dvd_of_dvd_mul_left
    refine ⟨m^3*H,?_⟩
    change Z*T = X^3*H at he
    rw [he,hx',mul_pow]
    ring
  have hu' : 0 < u := pos_of_mul_pos_right (hu ▸ hz : 0 < m^3*u) (by positivity)
  have hnu : IsCoprime n (m*u) := by
    apply hnz.of_isCoprime_of_dvd_right
    exact ⟨m^2,by rw [hu]; ring⟩
  have hres : u*T = n^3*H := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hm.ne')
    change Z*T = X^3*H at he
    rw [hx',hu] at he
    linear_combination he
  have hud : u ∣ H := by
    have hcu := hnu.of_isCoprime_of_dvd_right (dvd_mul_left u m)
    exact hcu.symm.pow_right.dvd_of_dvd_mul_left ⟨T,hres.symm⟩
  have hb' : 3*m*u < δ*n^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg m)
    rw [hu,hx'] at hb
    linarith only [hb]
  exact ⟨m,n,u,hx',hu,hm,hu',hb',hnu,split_prime hna hnt,hn₃,hud,hres⟩


lemma error_window {x c : ℤ} (hc : c^3 = f x) (hx : x ≠ 0) :
    0 < c-(3*x^2-2*x+2) ∧ c-(3*x^2-2*x+2) < x^2 := by
  have cube := (show Odd (3 : ℕ) by decide).strictMono_pow (R := ℤ)
  have h1 : x ≠ 1 := by
    rintro rfl
    norm_num [f] at hc
    rcases le_or_gt c 2 with h|h
    · have h₂ : c^3 ≤ (2:ℤ)^3 := cube.monotone h
      omega
    · have h₃ : (3:ℤ)^3 ≤ c^3 := cube.monotone (by omega)
      omega
  unfold f at hc
  constructor
  · apply sub_pos.mpr
    apply cube.lt_iff_lt.mp
    rw [hc]
    apply sub_pos.mp
    rw [show 54*x^6-108*x^5+126*x^4-107*x^3+60*x^2-24*x+8-(3*x^2-2*x+2)^3 =
      9*x^3*(3*x^2*(x-2)+4*x-3) by ring]
    rcases lt_or_ge x 0 with h|h
    · apply mul_pos_of_neg_of_neg
      · have h₃ : x^3 < 0 := by simpa using cube h
        linarith
      · linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (show x-2 ≤ 0 by omega)]
    · have h₂ : 0 < x := by omega
      have h₃ : 0 ≤ x-2 := by omega
      exact mul_pos (by positivity) (by linarith [mul_nonneg (sq_nonneg x) h₃])
  · apply sub_lt_iff_lt_add.mpr
    apply cube.lt_iff_lt.mp
    have hp : 0 < 10*x^4+12*x^3+18*x^2+3*x+12 := by
      linarith only [sq_nonneg (3*x^2+2*x),sq_nonneg (x+2),sq_nonneg x,sq_nonneg (x^2)]
    linarith only [hc,mul_pos (sq_pos_of_ne_zero hx) hp]

lemma cube_three (c : ℤ) : c^3 ≡ c [ZMOD 3] := by
  have h := Int.mod_modEq c 3
  have hr : (c%3)^3 ≡ c%3 [ZMOD 3] := by
    have hl : 0 ≤ c%3 := by omega
    have hu : c%3 < 3 := by omega
    interval_cases c%3 <;> decide
  exact (h.pow 3).symm.trans (hr.trans h)


lemma normalized_error {x c : ℤ} (hc : c^3 = f x) :
    3 ∣ c-(3*x^2-2*x+2) := by
  let P := 3*x^2-2*x+2
  have h : P^3 ≡ c^3 [ZMOD 3] := by
    apply Int.modEq_iff_dvd.mpr
    rw [hc]
    exact ⟨3*x^3*(3*x^3-6*x^2+4*x-3),by dsimp [P,f]; ring⟩
  exact ((cube_three P).symm.trans (h.trans (cube_three c))).dvd

lemma error_equation {x c δ A X H Z : ℤ} (hc : c^3 = f x)
    (hd : 0 < δ) (hx : x = δ*X) (ha : 3*x^2-2*x+2 = δ*A)
    (hz : c-(3*x^2-2*x+2) = 3*δ*Z) (hh : H = 3*x^3-6*x^2+4*x-3) :
    Z*(A^2+3*Z*(A+Z)) = X^3*H := by
  have hf : c^3-(3*x^2-2*x+2)^3 = 9*x^3*H := by
    rw [hc,hh]; unfold f; ring
  have h : c = δ*A+3*δ*Z := by linarith only [ha,hz]
  rw [h,ha,hx] at hf
  apply mul_left_cancel₀ (show 9*δ^3 ≠ 0 by positivity)
  linear_combination hf


lemma odd_descent {x c : ℤ} (hc : c^3 = f x) (ho : x%2 = 1) :
    ∃ m n u : ℤ, x = m*n ∧ 0 < m ∧ 0 < u ∧ 3*m*u < n^2 ∧
      IsCoprime n (m*u) ∧ (∀ p : ℕ, p.Prime → (p:ℤ) ∣ n → p%3 = 1) ∧
      (let A := 3*x^2-2*x+2
       let Z := m^3*u
       let T := A^2+3*Z*(A+Z)
       let H := 3*x^3-6*x^2+4*x-3
       n^3 ∣ T ∧ u ∣ H ∧ u*T = n^3*H) := by
  have hx : x ≠ 0 := by omega
  obtain ⟨hl,hu⟩ := error_window hc hx
  obtain ⟨Z,hz⟩ := normalized_error hc
  have ha : IsCoprime x (3*x^2-2*x+2) := by
    have h₂ : IsCoprime x 2 := ⟨1,-(x/2),by omega⟩
    rw [show 3*x^2-2*x+2 = 2+(3*x-2)*x by ring]
    exact h₂.add_mul_right_right _
  have he := error_equation (A := 3*x^2-2*x+2) (X := x) (Z := Z)
    hc (by decide : (0:ℤ) < 1) (by ring) (by ring) (by omega) rfl
  obtain ⟨m,n,u,hx',hz',hm,hup,hb,hnu,hp,ht,hd,heq⟩ :=
    split_factors hx (by omega : 0 < Z) (by omega : 3*Z < 1*x^2) ha he
  rw [hz'] at ht heq
  exact ⟨m,n,u,hx',hm,hup,by simpa using hb,hnu,hp,ht,hd,heq⟩

lemma even_descent {X c : ℤ} (hc : c^3 = f (2*X)) (hx : X ≠ 0) :
    ∃ m n u : ℤ, X = m*n ∧ 0 < m ∧ 0 < u ∧ 3*m*u < 2*n^2 ∧
      IsCoprime n (m*u) ∧ (∀ p : ℕ, p.Prime → (p:ℤ) ∣ n → p%3 = 1) ∧
      (let A := 6*X^2-2*X+1
       let Z := m^3*u
       let T := A^2+3*Z*(A+Z)
       let H := 24*X^3-24*X^2+8*X-3
       n^3 ∣ T ∧ u ∣ H ∧ u*T = n^3*H) := by
  obtain ⟨hl,hu⟩ := error_window hc (by omega)
  have heven : 2 ∣ c := by
    apply (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow (n := 3)
    rw [hc]
    unfold f
    ring_nf
    omega
  have h₃ := normalized_error hc
  have hA : 3*(2*X)^2-2*(2*X)+2 = 2*(6*X^2-2*X+1) := by ring
  obtain ⟨Z,hz⟩ : 6 ∣ c-(3*(2*X)^2-2*(2*X)+2) := by omega
  have ha : IsCoprime X (6*X^2-2*X+1) := by
    rw [show 6*X^2-2*X+1 = 1+(6*X-2)*X by ring]
    exact (show IsCoprime X 1 from ⟨0,1,by ring⟩).add_mul_right_right _
  have he := error_equation (Z := Z) (H := 24*X^3-24*X^2+8*X-3)
    hc (by decide : (0:ℤ) < 2) rfl hA hz (by ring)
  have hb : 3*Z < 2*X^2 := by linarith only [hu,hz]
  obtain ⟨m,n,u,hx',hz',hm,hup,hb',hnu,hp,ht,hd,heq⟩ :=
    split_factors hx (by omega : 0 < Z) hb ha he
  rw [hz'] at ht heq
  exact ⟨m,n,u,hx',hm,hup,hb',hnu,hp,ht,hd,heq⟩


/-- Any other integral point has a divisor supported on primes 1 mod 3
whose cube exceeds three quarters of the absolute abscissa. -/
theorem obstruction {x c : ℤ} (hc : c^3 = f x) (hx : x ≠ 0) :
    ∃ n : ℤ, n ∣ x ∧ 1 < |n| ∧ 3*|x| < 4*|n|^3 ∧
      ∀ p : ℕ, p.Prime → (p:ℤ) ∣ n → p%3 = 1 := by
  suffices aux : ∃ M n : ℤ, x = M*n ∧ 0 < M ∧ 3*M < 4*n^2 ∧ 3 ≤ 2*n^2 ∧
      ∀ p : ℕ, p.Prime → (p:ℤ) ∣ n → p%3 = 1 by
    obtain ⟨M,n,he,hm,hb,hmin,hp⟩ := aux
    have hn : n ≠ 0 := by intro h; rw [h,mul_zero] at he; contradiction
    have hnn : 1 < |n| := by
      by_contra! h
      have he' : |n| = 1 := by have := abs_pos.mpr hn; omega
      have h₂ : n^2 = 1 := by rw [← sq_abs,he']; norm_num
      omega
    refine ⟨n,⟨M,by rw [he,mul_comm]⟩,hnn,?_,hp⟩
    rw [he,abs_mul,abs_of_pos hm]
    rw [← sq_abs n] at hb
    linarith only [mul_lt_mul_of_pos_right hb (abs_pos.mpr hn)]
  rcases Int.emod_two_eq_zero_or_one x with hev|ho
  · obtain ⟨X,rfl⟩ := Int.dvd_of_emod_eq_zero hev
    obtain ⟨m,n,u,h,hm,hu,hb,_,hp,_⟩ := even_descent hc (by omega)
    exact ⟨2*m,n,by rw [h,mul_assoc],by omega,by nlinarith,by nlinarith,hp⟩
  · obtain ⟨m,n,u,h,hm,hu,hb,_,hp,_⟩ := odd_descent hc ho
    exact ⟨m,n,h,hm,by nlinarith,by nlinarith,hp⟩

theorem converse (h : type_of% @OMA.S_integral_points_applegate_pratt_sextic_cube_curve.main) : H1 ∧ H2 := by
  constructor
  · intro m n u hm hu _ hb _ _ x A Z T H _ _ he
    have hc : (A+3*Z)^3 = f x := by
      dsimp [f,T,A,Z,H,x] at *
      linear_combination 9*m^3*he
    have hx : m*n = 0 := ((h x _).mp hc).1
    have hn := (mul_eq_zero.mp hx).resolve_left hm.ne'
    rw [hn] at hb
    nlinarith
  · intro m n u hm hu hb _ _ X A Z T H _ _ he
    have hc : (2*(A+3*Z))^3 = f (2*X) := by
      dsimp [f,T,A,Z,H,X] at *
      linear_combination 72*m^3*he
    have hx : 2*(m*n) = 0 := ((h (2*X) _).mp hc).1
    have hn := (mul_eq_zero.mp (show m*n = 0 by omega)).resolve_left hm.ne'
    rw [hn] at hb
    nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_integral_points_applegate_pratt_sextic_cube_curve.main := by
  intro h₁ h₂ x c
  constructor
  · intro hc
    by_cases hx : x = 0
    · refine ⟨hx,?_⟩
      apply (show Odd (3 : ℕ) by decide).strictMono_pow.injective
      change c^3 = (2:ℤ)^3
      rw [hc,hx]
      norm_num [f]
    exfalso
    rcases Int.emod_two_eq_zero_or_one x with hev|ho
    · obtain ⟨X,rfl⟩ := Int.dvd_of_emod_eq_zero hev
      obtain ⟨m,n,u,rfl,hm,hu,hb,hcu,hp,ht,hd,he⟩ := even_descent hc (by omega)
      exact h₂ m n u hm hu hb hcu hp ht hd he
    · obtain ⟨m,n,u,rfl,hm,hu,hb,hcu,hp,ht,hd,he⟩ := odd_descent hc ho
      exact h₁ m n u hm hu ho hb hcu hp ht hd he
  · rintro ⟨rfl,rfl⟩
    norm_num [f]

end OMA.R_integral_points_applegate_pratt_sextic_cube_curve_R1
