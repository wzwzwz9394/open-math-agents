import OMAReductions.R_oeis_a283239_R1_H1_R1

/-!
# A283239: a quartic shift and a binary norm

Existence in part (i) of Zhi-Wei Sun's conjecture (OEIS A283239),
for the tail in the reductions of @simonchenjh98 and @walterreade.

Rotate (x,y) to (x+2y,2x-y) and complete the pentagonal square.
The resulting norm is X²+30Y² = 25+600n-120t⁴. We prove that a
root of -30 modulo the remaining factor after removing a square
suffices, by a short-vector argument with explicit small multipliers.
-/

namespace OMA.R_oeis_a283239_R1_H1_R1_H2_R1

open OMA.S_oeis_a283239

/-- Choose the shift so every prime occurring to odd order admits a root. -/
def H1 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ t M : ℕ, 0 < M ∧ M + 120*t^4 = 25 + 600*n ∧
    ∀ p : ℕ, p.Prime → Odd (M.factorization p) → ∃ r : ℤ, (p : ℤ) ∣ r^2 + 30

/-- Remove square factors and combine the local roots on the squarefree part. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M →
    (∀ p : ℕ, p.Prime → Odd (M.factorization p) → ∃ r : ℤ, (p : ℤ) ∣ r^2 + 30) →
    ∃ d m : ℕ, M = d^2*m ∧ ∃ r : ℤ, (m : ℤ) ∣ r^2 + 30

lemma bounded_diff {a : ℕ} (i j : Fin (a+1)) :
    ((i.val : ℤ) - j.val)^2 ≤ (a : ℤ)^2 := by
  have hl : -(a : ℤ) ≤ (i.val : ℤ) - j.val := by omega
  have hu : (i.val : ℤ) - j.val ≤ (a : ℤ) := by omega
  nlinarith

/-- Box with sides floor(sqrt(6m)) and floor(sqrt(6m)/6). -/
lemma short_multiple (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : (m : ℤ) ∣ r^2 + 30) :
    ∃ k x y : ℤ, 1 ≤ k ∧ k ≤ 11 ∧ x^2 + 30*y^2 = k*m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let a := (6*m).sqrt
  let b := a/6
  have hab : m < (a+1)*(b+1) := by
    have h : 6*m < (a+1)*(a+1) := Nat.lt_succ_sqrt (6*m)
    have h' := Nat.mul_le_mul_left (a+1) (show a+1 ≤ 6*(b+1) by unfold b; omega)
    nlinarith
  let f : Fin (a+1) × Fin (b+1) → ZMod m :=
    fun p => (p.1.val : ZMod m) - (r : ZMod m)*p.2.val
  obtain ⟨⟨i,j⟩, ⟨u,v⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fin] using hab)
  let x : ℤ := (i.val : ℤ) - u.val
  let y : ℤ := (j.val : ℤ) - v.val
  have hxy : (m : ℤ) ∣ x^2 + 30*y^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hr ⊢
    have h : (x : ZMod m) = (r : ZMod m)*y := by
      dsimp [f] at he
      unfold x y
      push_cast
      rw [mul_sub]
      linear_combination he
    push_cast at hr ⊢
    rw [h, mul_pow, ← add_mul, hr, zero_mul]
  have hp : 0 < x^2 + 30*y^2 := by
    by_contra! hn
    have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    exact hne (Prod.ext (Fin.ext (by dsimp; unfold x at hx; omega)) (Fin.ext (by dsimp; unfold y at hy; omega)))
  have ha : (a : ℤ)^2 ≤ 6*(m : ℤ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le (6*m)
  have hb : 6*(b : ℤ) ≤ a := by unfold b; omega
  have hsq : 36*(b : ℤ)^2 ≤ (a : ℤ)^2 := by nlinarith
  have hu : x^2 + 30*y^2 ≤ 11*(m : ℤ) := by
    change ((i.val : ℤ) - u.val)^2 + 30*((j.val : ℤ) - v.val)^2 ≤ _
    linarith [bounded_diff i u, bounded_diff j v]
  obtain ⟨k, hk⟩ := hxy
  have hm' : 0 < (m : ℤ) := by omega
  refine ⟨k,x,y,?_,?_,by rw [hk, mul_comm]⟩
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

lemma no_seven (m : ℕ) (r x y : ℤ) (hr : (m : ℤ) ∣ r^2 + 30)
    (he : x^2 + 30*y^2 = 7*m) : False := by
  have hz : ∀ a b : ZMod 7, a^2 + 30*b^2 = 0 → a = 0 ∧ b = 0 := by decide
  have he' := congrArg (fun a : ℤ => (a : ZMod 7)) he
  push_cast at he'
  rw [show (7 : ZMod 7) = 0 by decide, zero_mul] at he'
  obtain ⟨hx, hy⟩ := hz x y he'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  norm_num at hu hv
  rw [hu, hv] at he
  have hm : (7 : ℤ) ∣ m := ⟨u^2 + 30*v^2, by linarith⟩
  have h := dvd_trans hm hr
  have h' : ((r^2 + 30 : ℤ) : ZMod 7) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at h'
  exact (show ∀ a : ZMod 7, a^2 + 30 ≠ 0 by decide) r h'

lemma divide_square (p x y M : ℤ) (hp : p = 2 ∨ p = 3)
    (he : x^2 + 30*y^2 = p^2*M) : ∃ a b : ℤ, a^2 + 30*b^2 = M := by
  have hd : p ∣ x ∧ p ∣ y := by
    rcases hp with rfl | rfl
    · have hz : ∀ a b : ZMod 4, a^2 + 30*b^2 = 0 → 2*a = 0 ∧ 2*b = 0 := by decide
      have he' := congrArg (fun a : ℤ => (a : ZMod 4)) he
      push_cast at he'
      rw [show (4 : ZMod 4) = 0 by decide, zero_mul] at he'
      have hh : ((((2*x : ℤ) : ZMod 4) = 0) ∧ (((2*y : ℤ) : ZMod 4) = 0)) := by
        push_cast
        exact hz x y he'
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
      norm_num at hh
      omega
    · have hz : ∀ a b : ZMod 9, a^2 + 30*b^2 = 0 → 3*a = 0 ∧ 3*b = 0 := by decide
      have he' := congrArg (fun a : ℤ => (a : ZMod 9)) he
      push_cast at he'
      rw [show (9 : ZMod 9) = 0 by decide, zero_mul] at he'
      have hh : ((((3*x : ℤ) : ZMod 9) = 0) ∧ (((3*y : ℤ) : ZMod 9) = 0)) := by
        push_cast
        exact hz x y he'
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
      norm_num at hh
      omega
  obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hd
  refine ⟨u,v,?_⟩
  rcases hp with rfl | rfl <;> linarith

lemma small_multiplier (x y k w : ℤ) (hk : 1 ≤ k) (hu : k ≤ 11) (hn : k ≠ 7)
    (he : x^2 + 30*y^2 = k*(1 + 24*w)) : ∃ a b : ℤ, a^2 + 30*b^2 = 1 + 24*w := by
  have red (l : ℕ) : (x : ZMod l)^2 + 30*(y : ZMod l)^2 =
      (k : ZMod l)*(1+24*(w : ZMod l)) := by
    have h := congrArg (fun a : ℤ => (a : ZMod l)) he
    push_cast at h
    exact h
  have h3 := red 3
  rw [show (24 : ZMod 3) = 0 by decide, zero_mul, add_zero, mul_one] at h3
  have h₃ : (k : ZMod 3) ≠ 2 := by
    rw [← h3]
    exact (show ∀ a b : ZMod 3, a^2 + 30*b^2 ≠ 2 by decide) _ _
  interval_cases k
  · exact ⟨x,y,by simpa using he⟩
  · exact (h₃ (by decide)).elim
  · have h := red 8
    push_cast at h
    rw [show (24 : ZMod 8) = 0 by decide, zero_mul, add_zero, mul_one] at h
    exact ((show ∀ a b : ZMod 8, a^2 + 30*b^2 ≠ 3 by decide) _ _ h).elim
  · exact divide_square 2 x y _ (Or.inl rfl) (by norm_num; simpa using he)
  · exact (h₃ (by decide)).elim
  · have h := red 9
    push_cast at h
    rw [mul_add, mul_one, ← mul_assoc, show (6 : ZMod 9)*24 = 0 by decide,
      zero_mul, add_zero] at h
    exact ((show ∀ a b : ZMod 9, a^2 + 30*b^2 ≠ 6 by decide) _ _ h).elim
  · contradiction
  · exact (h₃ (by decide)).elim
  · exact divide_square 3 x y _ (Or.inr rfl) (by norm_num; simpa using he)
  · have h := red 16
    push_cast at h
    rw [mul_add, mul_one, ← mul_assoc, show (10 : ZMod 16)*24 = 0 by decide,
      zero_mul, add_zero] at h
    exact ((show ∀ a b : ZMod 16, a^2 + 30*b^2 ≠ 10 by decide) _ _ h).elim
  · exact (h₃ (by decide)).elim

/-- For numbers 1 mod 24, a single modular square root after stripping
a square factor suffices for representation, including m = 1. -/
theorem norm_of_root (d m : ℕ) (hm : 0 < m) (w r : ℤ)
    (hw : (d : ℤ)^2*m = 1 + 24*w) (hr : (m : ℤ) ∣ r^2 + 30) :
    ∃ a b : ℤ, a^2 + 30*b^2 = (d : ℤ)^2*m := by
  obtain ⟨k,x,y,hk,hu,he⟩ := short_multiple m hm r hr
  have hn : k ≠ 7 := by
    rintro rfl
    exact no_seven m r x y hr he
  rw [hw]
  apply small_multiplier (d*x) (d*y) k w hk hu hn
  rw [← hw]
  linear_combination (d : ℤ)^2 * he

lemma finite_triples (n : ℕ) : {t : ℤ × ℤ × ℤ | P n t.1 t.2.1 t.2.2}.Finite := by
  have box := Set.finite_Icc (-(n : ℤ)) (n : ℤ)
  apply (box.prod (box.prod box)).subset
  rintro ⟨x,y,z⟩ ⟨he, _⟩
  change x^2 + y^2 + z*(3*z-1)/2 = n at he
  have hz : z^2 ≤ z*(3*z-1)/2 := by
    have : 2*z^2 ≤ z*(3*z-1) := by
      rcases le_or_gt z 0 with h | h <;> nlinarith
    omega
  have aux (u : ℤ) (h : u^2 ≤ (n : ℤ)) : u ∈ Set.Icc (-(n : ℤ)) (n : ℤ) := by
    constructor <;> nlinarith
  exact ⟨aux x (by nlinarith), aux y (by nlinarith), aux z (by nlinarith)⟩

lemma peel (X Y t n : ℤ) (h : X^2 + 30*Y^2 + 120*t^4 = 25 + 600*n) :
    ∃ v u : ℤ, 5*v^2 + 24*u^2 + 24*t^4 = 5 + 120*n := by
  have h5 := congrArg (fun a : ℤ => (a : ZMod 5)) h
  have h4 := congrArg (fun a : ℤ => (a : ZMod 4)) h
  push_cast at h5 h4
  rw [show (30 : ZMod 5) = 0 by decide, show (120 : ZMod 5) = 0 by decide,
      show (25 : ZMod 5) = 0 by decide, show (600 : ZMod 5) = 0 by decide] at h5
  simp only [zero_mul, add_zero] at h5
  have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd X 5).mp ((show ∀ a : ZMod 5, a^2 = 0 → a = 0 by decide) _ h5)
  rw [show (120 : ZMod 4) = 0 by decide, show (600 : ZMod 4) = 0 by decide,
      zero_mul, zero_mul, add_zero, add_zero] at h4
  have h2 : ((2*Y : ℤ) : ZMod 4) = 0 := by
    push_cast
    exact (show ∀ a b : ZMod 4, a^2 + 30*b^2 = 25 → 2*b = 0 by decide) _ _ h4
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  norm_num at hx h2
  obtain ⟨v,rfl⟩ := hx
  obtain ⟨u,rfl⟩ := show (2 : ℤ) ∣ Y by omega
  exact ⟨v,u,by linarith⟩

lemma unrotate (T u : ℤ) (h : (5 : ℤ) ∣ T^2 + u^2) :
    ∃ x y : ℤ, x + 2*y = T ∧ 5*(x^2+y^2) = T^2+u^2 := by
  have sign : ∃ b : ℤ, b^2 = u^2 ∧ 5 ∣ 2*T-b := by
    have hz : ((T^2 + u^2 : ℤ) : ZMod 5) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
    push_cast at hz
    have aux : ∀ a b : ZMod 5, a^2+b^2 = 0 → 2*a-b = 0 ∨ 2*a-(-b) = 0 := by decide
    rcases aux _ _ hz with he | he
    · refine ⟨u,rfl,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_⟩
      push_cast
      exact he
    · refine ⟨-u,by ring,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp ?_⟩
      push_cast
      exact he
  obtain ⟨b,hb,y,hy⟩ := sign
  refine ⟨T-2*y, y, by ring, ?_⟩
  rw [← hb, show b = 2*T-5*y by omega]
  ring

lemma pentagon (v : ℤ) (h : (6 : ℤ) ∣ 5*v^2-5) :
    ∃ z : ℤ, 24*(z*(3*z-1)/2) + 1 = v^2 := by
  have hz : ((5*v^2-5 : ℤ) : ZMod 6) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at hz
  have aux : ∀ a : ZMod 6, 5*a^2-5 = 0 → a+1 = 0 ∨ -a+1 = 0 := by decide
  have sign : ∃ b : ℤ, b^2 = v^2 ∧ 6 ∣ b+1 := by
    rcases aux _ hz with he | he
    · refine ⟨v,rfl,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp ?_⟩
      push_cast
      exact he
    · refine ⟨-v,by ring,(ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp ?_⟩
      push_cast
      exact he
  obtain ⟨b,hb,z,he⟩ := sign
  have even : (2 : ℤ) ∣ z*(3*z-1) := by
    rcases Int.even_or_odd z with ⟨k,hk⟩ | ⟨k,hk⟩
    · exact ⟨k*(3*z-1), by rw [hk]; ring⟩
    · exact ⟨z*(3*k+1), by rw [hk]; ring⟩
  refine ⟨z, ?_⟩
  rw [← hb, show b = 6*z-1 by omega]
  obtain ⟨k,hk⟩ := even
  rw [hk, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  linarith

lemma norm_to_triple (n : ℕ) (X Y t : ℤ)
    (h : X^2 + 30*Y^2 + 120*t^4 = 25 + 600*(n : ℤ)) : 0 < a n := by
  obtain ⟨v,u,he⟩ := peel X Y t n h
  have h6 : 6 ∣ 5*v^2-5 := by omega
  obtain ⟨z,hz⟩ := pentagon v h6
  have h5 : 5 ∣ (t^2)^2+u^2 := by
    rw [show (t^2)^2 = t^4 by ring]
    omega
  obtain ⟨x,y,hxy,hr⟩ := unrotate (t^2) u h5
  apply (Set.ncard_pos (finite_triples n)).mpr
  refine ⟨(x,y,z), ?_⟩
  change P n x y z
  exact ⟨by linarith, ⟨t, by rw [hxy, sq]⟩⟩

/-- In the other direction every prime occurring to odd order must
admit a root of -30. If the second coordinate vanishes mod p, both
coordinates vanish and division removes exactly two powers of p. -/
lemma local_root (p : ℕ) (hp : p.Prime) (M : ℕ) (X Y : ℤ)
    (he : X^2 + 30*Y^2 = M) (ho : Odd (M.factorization p)) :
    ∃ r : ℤ, (p : ℤ) ∣ r^2 + 30 := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction M using Nat.strong_induction_on generalizing X Y with
  | h M ih =>
    have hpos : M.factorization p ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
    have hm : M ≠ 0 := by intro h; subst M; simp at hpos
    have hz : (X : ZMod p)^2 + 30*(Y : ZMod p)^2 = 0 := by
      have h := congrArg (fun a : ℤ => (a : ZMod p)) he
      push_cast at h
      rw [h, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_factorization_pos hpos
    by_cases hy : (Y : ZMod p) = 0
    · have hx : (X : ZMod p) = 0 := by simpa [hy] using hz
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨y,rfl⟩ := hy
      let m := (x^2 + 30*y^2).toNat
      have h : (m : ℤ) = x^2 + 30*y^2 := Int.toNat_of_nonneg (by positivity)
      have hM : M = p^2*m := by
        zify
        rw [h, ← he]
        ring
      have hm' : m ≠ 0 := by intro h; rw [h, mul_zero] at hM; contradiction
      have hlt : m < M := by
        rw [hM]
        exact lt_mul_of_one_lt_left (by omega) (by nlinarith [hp.two_le])
      refine ih m hlt x y h.symm ?_
      rw [hM, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm',
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
        hp.factorization_self, smul_eq_mul] at ho
      obtain ⟨k,hk⟩ := ho
      exact ⟨k-1, by omega⟩
    · let r := (X : ZMod p) / Y
      refine ⟨r.val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      unfold r
      field_simp
      simpa only [mul_zero, mul_comm ((Y : ZMod p)^2) 30] using hz

/-- The quartic prime condition is necessary as well. -/
theorem necessary : OMA.R_oeis_a283239_R1_H1_R1.H2 → H1 := by
  intro all n hn
  obtain ⟨⟨x,y,z⟩, hxy, t, ht⟩ :=
    (Set.ncard_pos (finite_triples n)).mp (all n hn)
  change x^2 + y^2 + z*(3*z-1)/2 = n at hxy
  change x+2*y = t*t at ht
  let X := 5*(6*z-1)
  let Y := 2*(2*x-y)
  let M := (X^2+30*Y^2).toNat
  have he : X^2+30*Y^2 = M := (Int.toNat_of_nonneg (by positivity)).symm
  have hp : 0 < M := by
    have hx : X ≠ 0 := by unfold X; omega
    have : 0 < (M : ℤ) := by rw [← he]; positivity
    omega
  refine ⟨t.natAbs, M, hp, ?_, fun p h ho => local_root p h M X Y he ho⟩
  have hdiv : 2*(z*(3*z-1)/2) = z*(3*z-1) := by
    rcases Int.even_or_odd z with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [show z*(3*z-1) = 2*(k*(3*z-1)) by rw [hk]; ring]
      omega
    · rw [show z*(3*z-1) = 2*(z*(3*k+1)) by rw [hk]; ring]
      omega
  zify
  rw [← he, ← Int.natCast_natAbs, show (t.natAbs : ℤ)^4 = (t*t)^2 by
    rw [show (t.natAbs : ℤ)^4 = ((t.natAbs : ℤ)^2)^2 by ring, Int.natAbs_sq, sq t],
    ← ht]
  unfold X Y
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a283239_R1_H1_R1.H2 := by
  intro choose_shift combine n hn
  obtain ⟨t,M,hp,he,hpr⟩ := choose_shift n hn
  obtain ⟨d,m,rfl,r,hr⟩ := combine M hp hpr
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at hp)
  zify at he
  have hw : (d : ℤ)^2*m = 1 + 24*(1+25*(n : ℤ)-5*(t : ℤ)^4) := by linarith
  obtain ⟨X,Y,h⟩ := norm_of_root d m hm _ r hw hr
  exact norm_to_triple n X Y t (by rw [h]; exact he)

end OMA.R_oeis_a283239_R1_H1_R1_H2_R1
