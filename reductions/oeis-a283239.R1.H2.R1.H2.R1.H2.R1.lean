import OMAReductions.R_oeis_a283239_R1_H2_R1_H2_R1

/-!
# A283239: when can a diagonal point be alone?

For the off-axis branch of Sun's conjecture, write N = 24u² + 5v².
Use a nontrivial element of norm p² to rotate a point at every
split prime p. A unique point forces the primitive part of N to
be prime. The remaining task is to find a different fourth power.

This extends our #382577. The small box and the norm criterion below
are adapted from our #382554. Neither sibling is needed as an import.
-/

namespace OMA.R_oeis_a283239_R1_H2_R1_H2_R1_H2_R1

lemma bounded_diff {a : ℕ} (i j : Fin (a+1)) :
    ((i.val : ℤ) - j.val)^2 ≤ (a : ℤ)^2 := by
  have hl : -(a : ℤ) ≤ (i.val : ℤ) - j.val := by omega
  have hu : (i.val : ℤ) - j.val ≤ (a : ℤ) := by omega
  nlinarith

/-- Box with sides floor(sqrt(6m)) and floor(sqrt(6m)/6). -/
lemma short_multiple (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : (m : ℤ) ∣ r^2 + 30) :
    ∃ k x y : ℤ, 1 ≤ k ∧ k ≤ 11 ∧ (k = 11 → ∃ z : ℤ, z^2 = 6*m) ∧ x^2 + 30*y^2 = k*m := by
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
  refine ⟨k,x,y,?_,?_,?_,by rw [hk, mul_comm]⟩
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

  · intro heq
    rw [heq] at hk
    refine ⟨a,?_⟩
    have hx := bounded_diff i u
    have hy := bounded_diff j v
    change ((i.val : ℤ) - u.val)^2 + 30*((j.val : ℤ) - v.val)^2 = _ at hk
    linarith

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
  obtain ⟨k,x,y,hk,hu,_,he⟩ := short_multiple m hm r hr
  have hn : k ≠ 7 := by
    rintro rfl
    exact no_seven m r x y hr he
  rw [hw]
  apply small_multiplier (d*x) (d*y) k w hk hu hn
  rw [← hw]
  linear_combination (d : ℤ)^2 * he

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


lemma split_form (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (r : ℤ)
    (hr : (p : ℤ) ∣ r^2+30) :
    ∃ e f x y : ℤ, e*f = 30 ∧ e*x^2+f*y^2 = p := by
  obtain ⟨k,x,y,hk,hu,h11,he⟩ := short_multiple p hp.pos r hr
  have h₁ : k ≠ 11 := by
    intro ha
    obtain ⟨z,hz⟩ := h11 ha
    obtain ⟨b,hb⟩ := hp.odd_of_ne_two h2
    rcases Int.even_or_odd z with ⟨u,rfl⟩|⟨u,rfl⟩
    · have : 4*u^2 = 6*(p : ℤ) := by linarith
      omega
    · have : 4*(u^2+u)+1 = 6*(p : ℤ) := by linarith
      omega
  have lift (e f X Y : ℤ) (hef : e*f = 30) (hs : Squarefree e.natAbs)
      (he' : X^2+30*Y^2 = e*p) : ∃ a b x y : ℤ, a*b = 30 ∧ a*x^2+b*y^2 = p := by
    have hd : e ∣ X^2 := ⟨(p : ℤ)-f*Y^2,by linear_combination he' + Y^2*hef⟩
    have h' := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_pow, hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)] at h'
    obtain ⟨u,rfl⟩ := Int.natAbs_dvd_natAbs.mp h'
    have hn : e ≠ 0 := by intro h; rw [h] at hef; norm_num at hef
    refine ⟨e,f,u,Y,hef,mul_left_cancel₀ hn ?_⟩
    linear_combination he' + Y^2*hef
  interval_cases k
  · exact lift 1 30 x y rfl (by decide +kernel) he
  · exact lift 2 15 x y rfl (by decide +kernel) he
  · exact lift 3 10 x y rfl (by decide +kernel) he
  · obtain ⟨a,b,h⟩ := divide_square 2 x y p (Or.inl rfl) (by linarith)
    exact ⟨1,30,a,b,rfl,by linarith⟩
  · exact lift 5 6 x y rfl (by decide +kernel) he
  · exact lift 6 5 x y rfl (by decide +kernel) he
  · exact (no_seven p r x y hr he).elim
  · obtain ⟨a,b,h⟩ := divide_square 2 x y (2*p) (Or.inl rfl) (by linarith)
    exact lift 2 15 a b rfl (by decide +kernel) h
  · obtain ⟨a,b,h⟩ := divide_square 3 x y p (Or.inr rfl) (by linarith)
    exact ⟨1,30,a,b,rfl,by linarith⟩
  · exact lift 10 3 x y rfl (by decide +kernel) he
  · contradiction

lemma rotation (p : ℕ) (hp : p.Prime) (hc : ¬ p ∣ 30) (r : ℤ)
    (hr : (p : ℤ) ∣ r^2+30) :
    ∃ A H : ℤ, H ≠ 0 ∧ A^2+120*H^2 = (p : ℤ)^2 := by
  obtain ⟨e,f,x,y,hef,he⟩ := split_form p hp (by intro h; subst p; contradiction) r hr
  have nz (a b t : ℤ) (hab : a*b = 30) (ht : a*t^2 = p) : False := by
    have hd : (p : ℤ) ∣ a*t^2 := ht ▸ dvd_refl _
    have hpr : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
    rcases hpr.dvd_or_dvd hd with hh|hh
    · exact hc (by exact_mod_cast (show (p : ℤ) ∣ 30 by rw [← hab]; exact dvd_mul_of_dvd_left hh _))
    obtain ⟨z,rfl⟩ := hpr.dvd_of_dvd_pow hh
    have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h1 : (p : ℤ) ∣ 1 := ⟨a*z^2,mul_left_cancel₀ hp' (by linear_combination -ht)⟩
    exact hpr.not_dvd_one h1
  have hx : x ≠ 0 := by intro h; rw [h] at he; exact nz f e y (by rw [mul_comm]; exact hef) (by linarith)
  have hy : y ≠ 0 := by intro h; rw [h] at he; exact nz e f x hef (by linarith)
  refine ⟨e*x^2-f*y^2,x*y,mul_ne_zero hx hy,?_⟩
  rw [← he]
  linear_combination -4*x^2*y^2*hef


/-- Choose the sign of the conjugate to make the first coordinate
divisible by p. The second divisibility follows by the inner product. -/
lemma turn (p u v : ℕ) (hp : p.Prime) (hd : p ∣ 24*u^2+5*v^2) (hv : ¬ p ∣ 5*v)
    (A H : ℤ) (hH : H ≠ 0) (ha : A^2+120*H^2 = (p : ℤ)^2) :
    ∃ B U V : ℤ, B ≠ 0 ∧ A^2+120*B^2 = (p : ℤ)^2 ∧
      p*U = A*u+5*B*v ∧ p*V = A*v-24*B*u := by
  have pr : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  obtain ⟨j,hj⟩ := hd
  zify at hj
  have hprod : (p : ℤ) ∣ (A*u+5*H*v)*(A*u-5*H*v) := by
    refine ⟨p*(u : ℤ)^2-5*H^2*j,?_⟩
    linear_combination (u : ℤ)^2*ha - 5*H^2*hj
  obtain ⟨B,hb,hb',hbu⟩ : ∃ B : ℤ, B ≠ 0 ∧ A^2+120*B^2 = (p : ℤ)^2 ∧
      (p : ℤ) ∣ A*u+5*B*v := by
    rcases pr.dvd_or_dvd hprod with h|h
    · exact ⟨H,hH,ha,h⟩
    · exact ⟨-H,neg_ne_zero.mpr hH,by linarith,by rw [mul_neg,neg_mul,← sub_eq_add_neg]; exact h⟩
  obtain ⟨U,hU⟩ := hbu
  have hv' : (p : ℤ) ∣ (5*(v : ℤ))*(A*v-24*B*u) := by
    refine ⟨A*j-24*u*U,?_⟩
    linear_combination A*hj - 24*(u : ℤ)*hU
  obtain ⟨V,hV⟩ := (pr.dvd_or_dvd hv').resolve_left (by exact_mod_cast hv)
  exact ⟨B,U,V,hb,hb',hU.symm,hV.symm⟩

lemma turn_norm {p u v : ℕ} {A B U V : ℤ} (hp : 0 < p)
    (ha : A^2+120*B^2 = (p : ℤ)^2)
    (hu : p*U = A*u+5*B*v) (hv : p*V = A*v-24*B*u) :
    24*U.natAbs^2+5*V.natAbs^2 = 24*u^2+5*v^2 := by
  zify
  simp only [sq_abs]
  apply mul_left_cancel₀ (show (p : ℤ)^2 ≠ 0 by positivity)
  simp only [mul_add,← mul_assoc]
  have h1 := congrArg (fun z : ℤ => z^2) hu
  have h2 := congrArg (fun z : ℤ => z^2) hv
  linear_combination 24*h1 + 5*h2 + (24*(u : ℤ)^2+5*(v : ℤ)^2)*ha


lemma relatively_prime {u v : ℕ} (hc : u.Coprime v)
    (hn : (24*u^2+5*v^2).Coprime 30) :
    (24*u^2+5*v^2).Coprime (2*u*v) := by
  apply Nat.coprime_of_dvd
  intro p hp hd h
  have hm := (hp.coprime_iff_not_dvd.mp
    (show p.Coprime 30 from hn.coprime_dvd_left hd))
  have h5 : ¬ p ∣ 5 := fun h => hm (dvd_trans h (by decide))
  have h24 : ¬ p ∣ 24 := by
    intro h'
    have h6 : p ∣ 6 := hp.dvd_of_dvd_pow (dvd_trans h' (show 24 ∣ 6^3 by decide))
    exact hm (dvd_trans h6 (by decide))
  have both (hu : p ∣ u) (hv : p ∣ v) : False :=
    hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hu hv)
  rcases hp.dvd_mul.mp h with h|h
  · have hu := (hp.dvd_mul.mp h).resolve_left (fun e => hm (dvd_trans e (by decide)))
    have hv : p ∣ 5*v^2 := (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hu (by decide : 2 ≠ 0)) 24)).mp hd
    exact both hu (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hv).resolve_left h5))
  · have hu : p ∣ 24*u^2 := (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) 5)).mp hd
    exact both (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hu).resolve_left h24)) h

lemma fixed {p u v : ℕ} {A B U V : ℤ} (hb : B ≠ 0)
    (hu : p*U = A*u+5*B*v) (hv : p*V = A*v-24*B*u)
    (hU : U.natAbs = u) (hV : V.natAbs = v)
    (hc : (24*u^2+5*v^2).Coprime (2*u*v)) (hn : 0 < 24*u^2+5*v^2) :
    24*u^2+5*v^2 ∣ p := by
  have key : (p : ℤ)*(U*v-V*u) = B*(24*(u : ℤ)^2+5*(v : ℤ)^2) := by
    linear_combination (v : ℤ)*hu - (u : ℤ)*hv
  have ne : U*v-V*u ≠ 0 := by
    intro h
    rw [h,mul_zero] at key
    have hpos : 0 < 24*(u : ℤ)^2+5*(v : ℤ)^2 := by exact_mod_cast hn
    exact (mul_ne_zero hb hpos.ne') key.symm
  have h : U*v-V*u = 2*(u : ℤ)*v ∨ U*v-V*u = -(2*(u : ℤ)*v) := by
    rcases (show U = u ∨ U = -(u : ℤ) by omega) with h|h <;>
      rcases (show V = v ∨ V = -(v : ℤ) by omega) with l|l <;>
      rw [h,l] at ne ⊢ <;> first | left; ring1 | right; ring1 | exact (ne (by ring)).elim
  apply hc.dvd_of_dvd_mul_right
  zify
  rcases h with h|h <;> rw [h] at key
  · exact ⟨B,by linarith⟩
  · exact ⟨-B,by linarith⟩


lemma rigid_prime (u v : ℕ) (hcop : u.Coprime v)
    (hn : (24*u^2+5*v^2).Coprime 30) (hu : 0 < u)
    (alone : ∀ b c : ℕ, 24*b^2+5*c^2 = 24*u^2+5*v^2 → b = u) :
    (24*u^2+5*v^2).Prime := by
  have hsize : 1 < 24*u^2+5*v^2 := by nlinarith
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hsize.ne'
  have hc := hp.coprime_iff_not_dvd.mp (hn.coprime_dvd_left hd)
  have hco := relatively_prime hcop hn
  have hnon := hp.coprime_iff_not_dvd.mp (hco.coprime_dvd_left hd)
  have hv : ¬ p ∣ 5*v := by
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · exact hc (dvd_trans h (by decide))
    · exact hnon (dvd_mul_of_dvd_right h _)
  let _ : Fact p.Prime := ⟨hp⟩
  have hnz : (2 : ZMod p)*u ≠ 0 := by
    have h : ¬ p ∣ 2*u := fun h => hnon (dvd_mul_of_dvd_left h _)
    rw [← ZMod.natCast_eq_zero_iff] at h
    push_cast at h
    exact h
  have hz := (ZMod.natCast_eq_zero_iff (24*u^2+5*v^2) p).mpr hd
  push_cast at hz
  let r : ZMod p := 5*v/(2*u)
  have hr : (p : ℤ) ∣ (r.val : ℤ)^2 + 30 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    unfold r
    rw [div_pow, ← eq_neg_iff_add_eq_zero, div_eq_iff (pow_ne_zero 2 hnz)]
    linear_combination 5*hz
  obtain ⟨A,H,hH,ha⟩ := rotation p hp hc _ hr
  obtain ⟨B,U,V,hb,ha',hU,hV⟩ := turn p u v hp hd hv A H hH ha
  have hn' := turn_norm hp.pos ha' hU hV
  have hU' := alone _ _ hn'
  have hV' : V.natAbs = v := by rw [hU'] at hn'; exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by omega)
  have he := Nat.dvd_antisymm (fixed hb hU hV hU' hV' hco (by omega)) hd
  exact he.symm ▸ hp

lemma common_factor (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hn : (24*u^2+5*v^2).Coprime 30)
    (alone : ∀ b c : ℕ, 24*b^2+5*c^2 = 24*u^2+5*v^2 → b = u)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ u.gcd v) (r : ℤ) :
    ¬ (p : ℤ) ∣ r^2+30 := by
  intro hr
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := Nat.dvd_gcd_iff.mp hd
  have hn' : p ∣ 24*u^2+5*v^2 := by
    rw [hx,hy]
    exact ⟨p*(24*x^2+5*y^2),by ring⟩
  have hc := hp.coprime_iff_not_dvd.mp (hn.coprime_dvd_left hn')
  obtain ⟨A,H,hH,ha⟩ := rotation p hp hc _ hr
  have hA : A ≠ 0 := by
    intro h
    have hd' : (2 : ℤ) ∣ (p : ℤ)^2 := ⟨60*H^2,by rw [h] at ha; linarith⟩
    exact hc (by
      have h2 : 2 ∣ p := (by decide : Nat.Prime 2).dvd_of_dvd_pow
        (show 2 ∣ p^2 by exact_mod_cast hd')
      rw [← (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).mp h2]
      decide)
  have rot (B : ℤ) (hb : A^2+120*B^2 = (p : ℤ)^2) :
      (A*x+5*B*y)^2 = (u : ℤ)^2 := by
    have h := turn_norm (u := u) (v := v) (U := A*x+5*B*y) (V := A*y-24*B*x)
      hp.pos hb (by rw [hx,hy];push_cast;ring) (by rw [hx,hy];push_cast;ring)
    have eq := alone _ _ h
    rw [← eq, Int.natAbs_sq]
  have h1 := rot H ha
  have h2 := rot (-H) (by linarith)
  have h3 : A*H*(x : ℤ)*y = 0 := by linarith
  have nx : (x : ℤ) ≠ 0 := by
    intro h
    have hx' : x = 0 := by omega
    rw [hx',mul_zero] at hx
    omega
  have ny : (y : ℤ) ≠ 0 := by
    intro h
    have hy' : y = 0 := by omega
    rw [hy',mul_zero] at hy
    omega
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA hH) nx) ny h3


lemma coprime30 (n t u v : ℕ) (ht : ¬ 5 ∣ t)
    (he : 24*t^4+24*u^2+5*v^2 = 120*n+5) :
    (24*u^2+5*v^2).Coprime 30 := by
  have h5 : ¬ 5 ∣ t^4 := fun h => ht (Nat.prime_five.dvd_of_dvd_pow h)
  rw [show 30 = 2*(3*5) by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm,
    (Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)).symm⟩

/-- A singleton forces a prime times the square of a product of
primes at which −30 has no square root. -/
theorem singleton (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (hn : (24*u^2+5*v^2).Coprime 30)
    (alone : ∀ b c : ℕ, 24*b^2+5*c^2 = 24*u^2+5*v^2 → b = u) :
    ∃ g x y : ℕ, 0 < g ∧ 0 < x ∧ u = g*x ∧ v = g*y ∧ (24*x^2+5*y^2).Prime ∧
      ∀ p : ℕ, p.Prime → p ∣ g → ∀ r : ℤ, ¬ (p : ℤ) ∣ r^2+30 := by
  let g := u.gcd v
  let x := u/g
  let y := v/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have hx : g*x = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have hy : g*y = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have hpos : 0 < x := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hx;omega)
  have hN : 24*u^2+5*v^2 = (24*x^2+5*y^2)*g^2 := by
    rw [← hx,← hy]
    ring
  refine ⟨g,x,y,hg,hpos,hx.symm,hy.symm,?_,common_factor u v hu hv hn alone⟩
  apply rigid_prime x y (Nat.coprime_div_gcd_div_gcd hg)
    (hn.coprime_dvd_left ⟨g^2,hN⟩) hpos
  intro b c he
  apply Nat.eq_of_mul_eq_mul_left hg
  rw [hx]
  apply alone (g*b) (g*c)
  rw [hN,← he]
  ring


/-- Prime primitive value, no common factor. -/
def H1 : Prop :=
  ∀ n t x y : ℕ, 10000 < n → ¬ 5 ∣ t → 0 < x →
    (24*x^2+5*y^2).Prime → 24*t^4 + (24*x^2+5*y^2) = 120*n+5 →
    ∃ a d m : ℕ, a ≠ t ∧ 0 < m ∧ d^2*m + 120*a^4 = 25 + 600*n ∧
      ∃ r : ℤ, (m : ℤ) ∣ r^2 + 30

/-- A nontrivial common factor supported on inert primes. -/
def H2 : Prop :=
  ∀ n t g x y : ℕ, 10000 < n → ¬ 5 ∣ t → 1 < g → 0 < x →
    (24*x^2+5*y^2).Prime → 24*t^4 + (24*x^2+5*y^2)*g^2 = 120*n+5 →
    (∀ p : ℕ, p.Prime → p ∣ g → ∀ r : ℤ, ¬ (p : ℤ) ∣ r^2+30) →
    ∃ a d m : ℕ, a ≠ t ∧ 0 < m ∧ d^2*m + 120*a^4 = 25 + 600*n ∧
      ∃ r : ℤ, (m : ℤ) ∣ r^2 + 30

lemma from_shift (n t : ℕ) (h : ∃ a d m : ℕ, a ≠ t ∧ 0 < m ∧ d^2*m + 120*a^4 = 25 + 600*n ∧
      ∃ r : ℤ, (m : ℤ) ∣ r^2 + 30) :
    ∃ a b c : ℕ, 24*a^4+24*b^2+5*c^2 = 120*n+5 ∧ a ≠ t := by
  obtain ⟨a,d,m,ha,hm,he,r,hr⟩ := h
  zify at he
  have hw : (d : ℤ)^2*m = 1+24*(1+25*(n : ℤ)-5*(a : ℤ)^4) := by linarith
  obtain ⟨X,Y,hxy⟩ := norm_of_root d m hm _ r hw hr
  obtain ⟨v,u,h'⟩ := peel X Y a n (by linarith)
  refine ⟨a,u.natAbs,v.natAbs,?_,ha⟩
  zify
  simp only [sq_abs]
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a283239_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n t u v hn hu ht he
  by_cases alone : ∀ b c : ℕ, 24*b^2+5*c^2 = 24*u^2+5*v^2 → b = u
  · have hv : 0 < v := by
      by_contra! h
      rw [show v = 0 by omega] at he
      norm_num at he
      omega
    obtain ⟨g,x,y,hg,hx,h1',h2',hp,hi⟩ := singleton u v hu hv (coprime30 n t u v ht he) alone
    rw [h1',h2'] at he
    have h : 24*t^4 + (24*x^2+5*y^2)*g^2 = 120*n+5 := by linarith
    have hshift : ∃ a d m : ℕ, a ≠ t ∧ 0 < m ∧ d^2*m + 120*a^4 = 25 + 600*n ∧
      ∃ r : ℤ, (m : ℤ) ∣ r^2 + 30 := by
      by_cases hG : g = 1
      · apply h1 n t x y hn ht hx hp
        simpa [hG] using h
      exact h2 n t g x y hn ht (by omega) hx hp h hi
    obtain ⟨a,b,c,heq,ha⟩ := from_shift n t hshift
    exact ⟨a,b,c,heq,Or.inl ha⟩
  · push Not at alone
    obtain ⟨b,c,hb,hne⟩ := alone
    exact ⟨t,b,c,by omega,Or.inr hne⟩


lemma prime_unique (x y b c : ℕ) (hx : 0 < x)
    (hp : (24*x^2+5*y^2).Prime) (he : 24*b^2+5*c^2 = 24*x^2+5*y^2) :
    b = x := by
  let p := 24*x^2+5*y^2
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have h5 : ¬ (p : ℤ) ∣ 5 := by
    intro h
    have h' : p ∣ 5 := by exact_mod_cast h
    have hh := Nat.le_of_dvd (by decide : 0 < 5) h'
    unfold p at hh
    nlinarith
  have eq : 24*b^2+5*c^2 = p := he
  have eq' : 24*x^2+5*y^2 = p := rfl
  zify at eq eq'
  have h : 5*((b : ℤ)*y-x*(c : ℤ))*(b*y+x*c) = p*((b : ℤ)^2-x^2) := by
    linear_combination (b : ℤ)^2*eq' - (x : ℤ)^2*eq
  have hdiv : (p : ℤ) ∣ 5*(((b : ℤ)*y-x*(c : ℤ))*(b*y+x*c)) := by
    rw [← mul_assoc,h]
    exact dvd_mul_right _ _
  have ht : (b : ℤ)*y+x*(c : ℤ) < p := by
    have hpos : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    nlinarith [sq_nonneg ((b : ℤ)-y),sq_nonneg ((x : ℤ)-c)]
  have hz : ((b : ℤ)*y-x*(c : ℤ))*(b*y+x*c) = 0 := by
    have h₁ : 0 ≤ (b : ℤ)*y := by positivity
    have h₂ : 0 ≤ (x : ℤ)*c := by positivity
    rcases hp'.dvd_or_dvd ((hp'.dvd_or_dvd hdiv).resolve_left h5) with hd|hd
    · exact mul_eq_zero_of_left (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)) _
    · exact mul_eq_zero_of_right _ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))
  rw [mul_assoc,hz,mul_zero] at h
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hp'.ne_zero)
  exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by exact_mod_cast hb)

lemma inert_dvd (p b c : ℕ) (hp : p.Prime) (hi : ∀ r : ℤ, ¬ (p : ℤ) ∣ r^2+30)
    (hd : p ∣ 24*b^2+5*c^2) : p ∣ b ∧ p ∣ c := by
  have h30 : ¬ p ∣ 30 := by
    intro h
    apply hi 0
    norm_num
    exact_mod_cast h
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (24*b^2+5*c^2) p).mpr hd
  push_cast at hz
  have h0 : (2 : ZMod p)*b = 0 := by
    by_contra hne
    let r : ZMod p := 5*c/(2*b)
    apply hi r.val
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    unfold r
    rw [div_pow, ← eq_neg_iff_add_eq_zero, div_eq_iff (pow_ne_zero 2 hne)]
    linear_combination 5*hz
  have hb : p ∣ 2*b := by rw [← ZMod.natCast_eq_zero_iff]; push_cast; exact h0
  have hb' := (hp.dvd_mul.mp hb).resolve_left (fun h => h30 (dvd_trans h (by decide)))
  have hc : p ∣ 5*c^2 :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow hb' (by decide : 2 ≠ 0)) 24)).mp hd
  exact ⟨hb',hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hc).resolve_left
    (fun h => h30 (dvd_trans h (by decide))))⟩

lemma scaled_unique (x y g b c : ℕ) (hx : 0 < x) (hp : (24*x^2+5*y^2).Prime)
    (hg : 0 < g) (hi : ∀ p : ℕ, p.Prime → p ∣ g → ∀ r : ℤ, ¬ (p : ℤ) ∣ r^2+30)
    (he : 24*b^2+5*c^2 = (24*x^2+5*y^2)*g^2) : b = g*x := by
  induction g using Nat.strong_induction_on generalizing b c with
  | h g ih =>
    by_cases h1 : g = 1
    · subst g
      simpa using prime_unique x y b c hx hp (by simpa using he)
    obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := inert_dvd p b c hp' (hi p hp' hd)
      (he ▸ dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _)
    obtain ⟨k,rfl⟩ := hd
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hg;omega)
    have hu := ih k (lt_mul_of_one_lt_left hk hp'.one_lt) u v hk
      (fun q hq hh => hi q hq (dvd_mul_of_dvd_right hh _)) (by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp'.pos 2)
        linarith)
    rw [hu,mul_assoc]


/-- Divide by the common gcd. A Bezout identity for the primitive
coordinates gives a root modulo their entire norm, even at powers. -/
lemma to_shift (n t a b c : ℕ) (ha : a ≠ t)
    (he : 24*a^4+24*b^2+5*c^2 = 120*n+5) :
    ∃ a d m : ℕ, a ≠ t ∧ 0 < m ∧ d^2*m + 120*a^4 = 25 + 600*n ∧
      ∃ r : ℤ, (m : ℤ) ∣ r^2 + 30 := by
  let X := 5*c
  let Y := 2*b
  let g := X.gcd Y
  let x := X/g
  let y := Y/g
  have hc : 0 < c := by
    by_contra! h
    rw [show c = 0 by omega] at he
    norm_num at he
    omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left Y (show 0 < X by unfold X;omega)
  have hx : g*x = X := Nat.mul_div_cancel' (Nat.gcd_dvd_left X Y)
  have hy : g*y = Y := Nat.mul_div_cancel' (Nat.gcd_dvd_right X Y)
  have hcp : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  have hxp : 0 < x := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,mul_zero] at hx
    unfold X at hx
    omega
  refine ⟨a,g,x^2+30*y^2,ha,by positivity,?_,?_⟩
  · have ht : X^2+30*Y^2+120*a^4 = 25+600*n := by unfold X Y; linarith
    rw [← hx,← hy] at ht
    linarith
  · obtain ⟨i,j,hi⟩ := hcp.isCoprime
    refine ⟨j*x-30*i*y,j^2+30*i^2,?_⟩
    push_cast
    have hsq := congrArg (fun z : ℤ => z^2) hi
    linear_combination -30*hsq

theorem converse (h : OMA.R_oeis_a283239_R1_H2_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n t x y hn ht hx hp he
    obtain ⟨a,b,c,he',hne⟩ := h n t x y hn hx ht (by omega)
    refine to_shift n t a b c ?_ he'
    intro ha
    subst a
    exact hne.resolve_left (not_not.mpr rfl) (prime_unique x y b c hx hp (by omega))
  · intro n t g x y hn ht hg hx hp he hi
    obtain ⟨a,b,c,he',hne⟩ := h n t (g*x) (g*y) hn (by positivity) ht (by linarith)
    refine to_shift n t a b c ?_ he'
    intro ha
    subst a
    exact hne.resolve_left (not_not.mpr rfl) (scaled_unique x y g b c hx hp (by omega) hi (by omega))

end OMA.R_oeis_a283239_R1_H2_R1_H2_R1_H2_R1
