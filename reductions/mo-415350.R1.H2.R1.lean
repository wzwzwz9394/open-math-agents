import OMAReductions.R_mo_415350_R1

-- Reduction mo-415350.R1.H2.R1 of step mo-415350.R1.H2
-- Credit: @MonMothma1ABY

/-!
# A fundamental Pell solution criterion for the positive cubic equation

H1 is proved below as three_lifts. H2 is the remaining existence question.
For each nonsquare N one can take the least positive Pell solution (U,V)
and test V ∣ 2N, U = 2x³+1, 2N < xV. There is no search among higher powers.

The lemma necessary proves the converse. A positive solution with d = x-k produces
N = dxy and V = 2xy. A smaller Pell solution would factor the constructed
unit. Unequal factors give too large a first coordinate, and equal factors
would force N ∣ x³.

In the other direction V/(2x) can have a denominator. Cancel its cube from
the multiplier before splitting the integral cube between the two factors.
-/

namespace OMA.R_mo_415350_R1_H2_R1

/-- Restrict the quadratic search to three lifts per root modulo v³.
A controls which of the lifts must be inspected. -/
def H1 : Prop :=
  ∀ x y : ℕ, 2 ≤ x → y^3 ∣ x^3+1 → x^2 < y^3 →
    ∃ u v A : ℕ, y = u*v ∧ 2 ≤ u ∧ 0 < A ∧ 3*(x+1) = u^3*A ∧
      v^3 ∣ x^2-x+1 ∧ x ≤ 3*v^3 ∧ A*(x-1) < 3*v^3


/-- Only the fundamental positive solution needs to be inspected for each N.
The denominator need not be required to be divisible by 2*x. -/
def H2 : Prop :=
  ∃ N x V : ℕ, 2 ≤ x ∧ 0 < N ∧ 0 < V ∧
    (2*x^3+1)^2 = 1 + N*V^2 ∧
    (∀ a b : ℕ, 0 < b → a^2 = 1 + N*b^2 → V ≤ b) ∧
    V ∣ 2*N ∧ 2*N < x*V



theorem cube_split (x y : ℕ) (hx : 2 ≤ x) (_hy : 0 < y) (hd : y ^ 3 ∣ x ^ 3 + 1) :
    ∃ u v : ℕ, y = u*v ∧ u^3 ∣ 3*(x+1) ∧ v^3 ∣ x^2-x+1 := by
  let F := x^2-x+1
  have fac : x^3+1 = (x+1)*F := OMA.R_mo_415350_R1.factor x hx
  have eqF : F = 3+(x+1)*(x-2) := by
    dsimp [F]
    have he : x^2 = x+(2+(x+1)*(x-2)) := by
      nlinarith [congrArg (fun n : ℕ => (x+1)*n) (Nat.sub_add_cancel hx)]
    rw [he, Nat.add_sub_cancel_left]
    omega
  have split (A B : ℕ) (co : Nat.Coprime A B) (hA : A ∣ 3*(x+1)) (hB : B ∣ F)
      (eq : x^3+1 = A*B) : ∃ u v : ℕ, y = u*v ∧ u^3 ∣ 3*(x+1) ∧ v^3 ∣ F := by
    rw [eq] at hd
    have dy : y ∣ A*B := dvd_trans (dvd_pow_self y (by decide : 3 ≠ 0)) hd
    obtain ⟨u,v,hu,hv,huv⟩ := exists_dvd_and_dvd_of_dvd_mul dy
    have du : u^3 ∣ A*B :=
      dvd_trans (pow_dvd_pow_of_dvd (show u ∣ y by rw [huv]; exact dvd_mul_right u v) 3) hd
    have dv : v^3 ∣ A*B :=
      dvd_trans (pow_dvd_pow_of_dvd (show v ∣ y by rw [huv]; exact dvd_mul_left v u) 3) hd
    exact ⟨u,v,huv, (((co.coprime_dvd_left hu).pow_left 3).dvd_of_dvd_mul_right du).trans hA,
      (((co.symm.coprime_dvd_left hv).pow_left 3).dvd_of_dvd_mul_left dv).trans hB⟩
  by_cases h3 : 3 ∣ x+1
  · obtain ⟨w,hw⟩ := h3
    let z := 1+w*(x-2)
    have hz : F = 3*z := by
      dsimp [z]
      rw [eqF, hw]
      ring
    have cw : Nat.Coprime w z := by
      dsimp [z]
      rw [mul_comm w, Nat.coprime_add_mul_right_right]
      simp
    have c3 : Nat.Coprime 3 z := by
      have e : x-2 = (w-1)*3 := by omega
      dsimp [z]
      rw [e, ← mul_assoc, Nat.coprime_add_mul_right_right]
      simp
    have co : Nat.Coprime (3*(x+1)) z := by
      rw [hw, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left]
      exact ⟨c3,c3,cw⟩
    apply split _ _ co (dvd_refl _) ⟨3, hz.trans (mul_comm _ _)⟩
    rw [fac, hz]
    ring
  · have co : Nat.Coprime (x+1) F := by
      rw [eqF, mul_comm (x+1), Nat.coprime_add_mul_right_right]
      exact (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    exact split _ _ co (dvd_mul_left _ _) (dvd_refl _) fac


/-- Transfer one factor of three to the quadratic factor whenever the cube
has a nontrivial power of three. -/
theorem shift_three (x u : ℕ) (hx : 2 ≤ x) (hu : 0 < u) (hd : u ^ 3 ∣ 3 * (x + 1)) :
    ∃ a w t : ℕ, u = a*w ∧ (∃ k, w = 3^k) ∧ ¬ 3 ∣ a ∧ a^3 ∣ x+1 ∧ 3^t ∣ x+1 ∧ w^3 ∣ 3^t * (x^2-x+1) := by
  let v := u.factorization 3
  let a := u / 3^v
  have hu' : u = a * 3^v := by
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self u 3).symm
  have h3 : ¬ 3 ∣ a := Nat.not_dvd_ordCompl Nat.prime_three hu.ne'
  rw [hu', mul_pow] at hd
  have ha : a^3 ∣ x+1 := by
    have hc := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    exact (hc.pow_left 3).dvd_of_dvd_mul_left ((dvd_mul_right _ _).trans hd)
  by_cases hv : v = 0
  · exact ⟨a, 3^v, 0, hu', ⟨v, rfl⟩, h3, ha, by simp, by simp [hv]⟩
  let t := v*3 - 1
  have ht : 3^t ∣ x+1 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3)
    rw [← pow_succ', show t+1 = v*3 by omega, pow_mul]
    exact (dvd_mul_left _ _).trans hd
  have hlin : 3 ∣ x+1 := (dvd_pow_self 3 (by omega : t ≠ 0)).trans ht
  have hquad : 3 ∣ x^2-x+1 := by
    apply (Nat.dvd_add_left (dvd_mul_of_dvd_left hlin 2)).mp
    have hsq : x ≤ x^2 := by nlinarith
    rw [show x^2-x+1 + (x+1)*2 = (x+1)*x + 3 by nlinarith [Nat.sub_add_cancel hsq]]
    exact dvd_add (dvd_mul_of_dvd_left hlin x) (dvd_refl _)
  refine ⟨a, 3^v, t, hu', ⟨v, rfl⟩, h3, ha, ht, ?_⟩
  rw [← pow_mul, show v*3 = t+1 by omega, pow_succ]
  exact mul_dvd_mul (dvd_refl _) hquad


theorem prime_to_three (x v : ℕ) (hx : 2 ≤ x) (hv : v^3 ∣ x^2-x+1) : ¬ 3 ∣ v := by
  intro h
  have h9 : 9 ∣ x^2-x+1 := dvd_trans (show 9 ∣ 3^3 by decide)
    ((pow_dvd_pow_of_dvd h 3).trans hv)
  have he : x*x+1 = x^2-x+1+x := by
    have : x ≤ x^2 := by nlinarith
    rw [← sq]
    omega
  have hh : (x*x+1)%9 = x%9 := by
    rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd h9, zero_add, Nat.mod_mod]
  rw [Nat.add_mod, Nat.mul_mod] at hh
  have hb : x%9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases x%9 <;> norm_num at hh

theorem window (x u v A : ℕ) (hx : 2 ≤ x) (hu : 2 ≤ u)
    (he : 3*(x+1) = u^3*A) :
    x^2 < (u*v)^3 ↔ A*(x-1) < 3*v^3 := by
  have hx1 : x-1+1=x := by omega
  have eq : A*x^2 = A*(x-1)*(x+1)+A := by
    conv => lhs; rw [← hx1]
    conv => rhs; arg 1; arg 2; rw [← hx1]
    ring
  have ha : 0 < A := by
    by_contra! hh
    rw [show A=0 by omega, mul_zero] at he
    omega
  have hb : A < x+1 := by
    have h8 : 8 ≤ u^3 := by exact Nat.pow_le_pow_left hu 3
    have := Nat.mul_le_mul_right A h8
    omega
  have hp : A*(u*v)^3 = 3*v^3*(x+1) := by
    rw [mul_pow, show 3*v^3*(x+1)=3*(x+1)*v^3 by ring, he]
    ring
  rw [← Nat.mul_lt_mul_left ha, eq, hp]
  constructor
  · intro h
    exact (Nat.mul_lt_mul_right (show 0 < x+1 by omega)).mp (by omega)
  · intro h
    have := Nat.mul_le_mul_right (x+1) (show A*(x-1)+1 ≤ 3*v^3 by omega)
    rw [Nat.add_mul, one_mul] at this
    omega

theorem assemble (x u v : ℕ) (hx : 2 ≤ x) (hu : 0 < u)
    (hd : u^3 ∣ 3*(x+1)) (hv : v^3 ∣ x^2-x+1)
    (hs : x^2 < (u*v)^3) : OMA.R_mo_415350_R1.H2 := by
  obtain ⟨a,w,t,hw,⟨i,hi⟩,ha,hlin,ht,hq⟩ := shift_three x u hx hu hd
  have hc : Nat.Coprime w v := by
    rw [hi]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (prime_to_three x v hx hv)).pow_left _
  have hm : (w*v)^3 ∣ 3^t*(x^2-x+1) := by
    rw [mul_pow]
    exact ((hc.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd hq (dvd_mul_of_dvd_right hv _)
  rw [hw, mul_assoc] at hs
  refine ⟨x,a,w*v,t,hx,(dvd_pow_self _ (by decide : 3 ≠ 0)).trans hlin,ha,?_,ht,?_,hm,hs⟩
  · rw [OMA.R_mo_415350_R1.factor x hx]
    exact dvd_mul_of_dvd_left hlin _
  · by_contra! hb
    have hbc := (Nat.prime_three.coprime_iff_not_dvd.mpr hb.2).symm
    have hbq := (hbc.pow_right t).dvd_of_dvd_mul_left
      ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans hm)
    have hb3 : w*v ∣ 3 := by
      have he : x^2-x+1 = 3 + (x+1)*(x-2) := by
        have hz : x ≤ x^2 := by nlinarith
        have hz' := Nat.mul_le_mul_left (x+1) hx
        rw [Nat.mul_sub_left_distrib]
        nlinarith [Nat.sub_add_cancel hz, Nat.sub_add_cancel hz']
      rw [he] at hbq
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_left hb.1 _)).mp hbq
    have one : w*v=1 := hbc.eq_one_of_dvd hb3
    rw [one,mul_one] at hs
    have := Nat.le_of_dvd (show 0 < x+1 by omega) hlin
    nlinarith


theorem cancel_cubes (A B d c : ℕ) (hA : 0 < A) (hB : 0 < B) (hd : 0 < d)
    (he : d * B^3 = A^3 * c) : ∃ k y : ℕ, k ≤ d ∧ 0 < k ∧ 0 < y ∧ c = k * y^3 := by
  obtain ⟨g, x, y, hg, hxy, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left B hA)
  have hx : 0 < x := Nat.pos_of_ne_zero (fun h => by simp [h] at hA)
  have hy : 0 < y := Nat.pos_of_ne_zero (fun h => by simp [h] at hB)
  have reduced : d*y^3 = x^3*c := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 3)
    calc
      _ = d * (y*g)^3 := by ring
      _ = (x*g)^3 * c := he
      _ = _ := by ring
  have hx3 : x^3 ∣ d :=
    ((hxy.pow_left 3).pow_right 3).dvd_of_dvd_mul_right ⟨c, reduced⟩
  obtain ⟨k, hk⟩ := hx3
  have hkpos : 0 < k := Nat.pos_of_ne_zero (fun h => by simp [hk, h] at hd)
  refine ⟨k, y, Nat.le_of_dvd hd ⟨x^3, hk.trans (mul_comm _ _)⟩, hkpos, hy, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hx 3)
  rw [← reduced, hk, mul_assoc]


private lemma pell_factor {N U V a b : ℤ} (hN : 0 < N) (hU : 0 < U) (ha : 0 < a)
    (hb : 0 < b) (hV : 0 < V) (hlt : b < V) (hu : U^2 = 1 + N*V^2) (hae : a^2 = 1 + N*b^2) :
    ∃ c e : ℤ, 0 < c ∧ 0 < e ∧ c^2 = 1 + N*e^2 ∧ U = a*c + N*b*e := by
  refine ⟨U*a - N*V*b, V*a - U*b, ?_, ?_, ?_, ?_⟩
  · apply sub_pos.mpr
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, mul_pow, hu, hae]
    nlinarith [show 0 < N*V^2 by positivity, show 0 < N*b^2 by positivity]
  · apply sub_pos.mpr
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, hu, hae]
    nlinarith [(sq_lt_sq₀ hb.le hV.le).mpr hlt]
  · calc
      _ = (U^2-N*V^2)*(a^2-N*b^2) + N*(V*a-U*b)^2 := by ring
      _ = _ := by rw [hu, hae]; ring
  · linear_combination -U * hae

private lemma pell_lower {N x a b : ℤ} (hx : 2 ≤ x) (hn : x^2 < N)
    (ha : 0 < a) (hb : 0 < b) (he : a^2 = 1 + N*b^2) : x < a := by
  have hN := (sq_nonneg x).trans hn.le
  have hb2 : 1 ≤ b^2 := by nlinarith [show 1 ≤ b by omega]
  apply (sq_lt_sq₀ (by omega) ha.le).mp
  linarith [mul_le_mul_of_nonneg_left hb2 hN]

private lemma pell_gap {N x U V a b : ℤ} (hx : 2 ≤ x) (hn : x^2 < N)
    (hU : 0 < U) (ha : 0 < a) (hb : 0 < b) (hlt : b < V)
    (hu : U^2 = 1 + N*V^2) (hae : a^2 = 1 + N*b^2) : 2*x^2 < U := by
  have hN := (sq_nonneg x).trans_lt hn
  obtain ⟨c, e, hc, he, hce, hfac⟩ := pell_factor hN hU ha hb (hb.trans hlt) hlt hu hae
  have hac := mul_le_mul (pell_lower hx hn ha hb hae).le
    (pell_lower hx hn hc he hce).le (by omega) ha.le
  have hbe : 1 ≤ b*e := by
    have : 0 < b*e := by positivity
    omega
  linarith [mul_le_mul_of_nonneg_left hbe hN.le]

theorem fundamental (N x V : ℕ) (hx : 2 ≤ x) (hn : x^2 < N) (hV : 0 < V)
    (he : (2*x^3+1)^2 = 1 + N*V^2) (hnd : ¬ N ∣ x^3) :
    ∀ a b : ℕ, 0 < b → a^2 = 1+N*b^2 → V ≤ b := by
  intro a b hb hae
  have ha : 0 < a := by
    by_contra! heq
    rw [Nat.eq_zero_of_le_zero heq] at hae
    simp at hae
    omega
  by_contra! hlt
  zify at hx hn hV he hb hae ha hlt
  have hN := (sq_nonneg (x : ℤ)).trans_lt hn
  obtain ⟨c, e, hc, he', hce, hfac⟩ := pell_factor hN (by positivity) ha hb hV hlt he hae
  have hxa := pell_lower hx hn ha hb hae
  have hxc := pell_lower hx hn hc he' hce
  have hnbe : 0 < (N : ℤ)*b*e := by positivity
  rcases lt_trichotomy (b : ℤ) e with h | h | h
  · have hlarge := pell_gap hx hn hc ha hb h hce hae
    have hmul := mul_le_mul (show (x : ℤ) + 1 ≤ a by omega) hlarge.le (by positivity) ha.le
    nlinarith [show 1 ≤ (a : ℤ) - x by omega]
  · subst e
    have hca : c = a := (sq_eq_sq₀ hc.le ha.le).mp (hce.trans hae.symm)
    subst c
    have hd : (N : ℤ) ∣ (x : ℤ)^3 := ⟨(b : ℤ)^2, by nlinarith⟩
    exact hnd (by exact_mod_cast hd)
  · have hlarge := pell_gap hx hn ha hc he' h hae hce
    have hmul := mul_le_mul hlarge.le (show (x : ℤ) + 1 ≤ c by omega) (by omega) ha.le
    nlinarith [show 1 ≤ c - x by omega]


theorem make_pell (x d y : ℕ) (hx : 2 ≤ x) (hd : 0 < d) (hy : 0 < y)
    (hlt : d < x) (he : x^3+1 = d*y^3) : H2 := by
  have hyx : y ≤ x := by
    by_contra! h
    have h1 := Nat.pow_le_pow_left (show x+1 ≤ y by omega) 3
    have h2 := Nat.mul_le_mul_right (y^3) (show 1 ≤ d by omega)
    nlinarith
  have hdy : x < d*y := by
    by_contra! h
    have h1 := Nat.mul_le_mul h (Nat.pow_le_pow_left hyx 2)
    nlinarith
  let N := d*x*y
  let V := 2*x*y
  have hn : x^2 < N := by
    dsimp [N]
    nlinarith [Nat.mul_lt_mul_of_pos_left hdy (show 0 < x by omega)]
  have hv : 0 < V := by unfold V; positivity
  have hnd : ¬ N ∣ x^3 := by
    intro h
    have h1 : d*y ∣ x^3 := dvd_trans (show d*y ∣ N from ⟨x, by unfold N; ring⟩) h
    have h2 : d*y ∣ x^3+1 := ⟨y^2, by rw [he]; ring⟩
    have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right h1).mp h2)
    omega
  have hpe : (2*x^3+1)^2 = 1 + N*V^2 := by
    calc
      _ = 1+4*x^3*(x^3+1) := by ring
      _ = 1+4*x^3*(d*y^3) := by rw [he]
      _ = _ := by unfold N V; ring
  have eh : 2*N = V*d := by unfold N V; ring
  exact ⟨N,x,V,hx,by omega,hv,hpe,fundamental N x V hx hn hv hpe hnd,
    ⟨d,eh⟩,by rw [eh, mul_comm V]; exact Nat.mul_lt_mul_of_pos_right hlt hv⟩

theorem read_pell (p : H2) :
    ∃ x d y : ℕ, 2 ≤ x ∧ 0 < d ∧ 0 < y ∧ d < x ∧ x^3+1 = d*y^3 := by
  obtain ⟨N,x,V,hx,hn,hv,he,_,⟨d,hd⟩,hlt⟩ := p
  have dpos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hd; omega)
  rw [hd, mul_comm V] at hlt
  have hdx := (Nat.mul_lt_mul_right hv).mp hlt
  have eq : d*V^3 = (2*x)^3 * (x^3+1) := by
    calc
      _ = V*d*V^2 := by ring
      _ = 2*N*V^2 := by rw [hd]
      _ = _ := by nlinarith
  obtain ⟨k,y,hkd,hk,hy,ey⟩ := cancel_cubes (2*x) V d (x^3+1) (by omega) hv dpos eq
  exact ⟨x,k,y,hx,hk,hy,hkd.trans_lt hdx,ey⟩

theorem necessary (h : OMA.R_mo_415350_R1.H2) : H2 := by
  obtain ⟨x,y,k,_,hy,hk,hlt,he⟩ :=
    OMA.R_mo_415350_R1.main OMA.R_mo_415350_R1.linear_case h
  exact make_pell x (x-k) y (by omega) (by omega) hy (by omega) he


/-- The search restriction is unconditional. -/
theorem three_lifts : H1 := by
  intro x y hx hd hs
  have hy : 0 < y := Nat.pos_of_ne_zero (fun h => by simp [h] at hs)
  obtain ⟨u,v,h,hu,hv⟩ := cube_split x y hx hy hd
  rw [h] at hs
  have hu2 : 2 ≤ u := by
    have hv1 := Nat.le_of_dvd (show 0 < x^2-x+1 by omega) hv
    have hx2 : x ≤ x^2 := by nlinarith
    have hv2 : v^3 ≤ x^2 := by omega
    by_contra! hlt
    interval_cases u <;> simp at hs
    omega
  obtain ⟨A,hA⟩ := hu
  have hap : 0 < A := Nat.pos_of_ne_zero (fun h => by simp [h] at hA)
  have hw := (window x u v A hx hu2 hA).mp hs
  have hb := Nat.mul_le_mul_right (x-1) (show 1 ≤ A from hap)
  rw [one_mul] at hb
  exact ⟨u,v,A,h,hu2,hap,hA,hv,by omega,hw⟩

theorem main : H1 → H2 → OMA.R_mo_415350_R1.H2 := by
  intro lifts p
  obtain ⟨x,d,y,hx,hd,hy,hlt,he⟩ := read_pell p
  have hy3 : y^3 ∣ x^3+1 := ⟨d,he.trans (mul_comm _ _)⟩
  have hs : x^2 < y^3 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul hlt.le h]
  obtain ⟨u,v,A,_,hu,_,ha,hv,_,hb⟩ := lifts x y hx hy3 hs
  exact assemble x u v hx (by omega) ⟨A,ha⟩ hv ((window x u v A hx hu ha).mpr hb)

end OMA.R_mo_415350_R1_H2_R1
