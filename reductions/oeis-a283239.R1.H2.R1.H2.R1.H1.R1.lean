import OMAReductions.R_oeis_a283239_R1_H2_R1_H2_R1

/-!
# A283239: the zero second coordinate

For Sun's uniqueness question (i), in the variables of #382577, the
point (5k,0,v) has an immediate partner when k > 0. When k = 0, a
partner retaining the fourth root zero exists precisely at a split
prime divisor of v coprime to 30. The remaining problem is homogeneous
under multiplication of v by a square. It suffices to treat squarefree
values and squares of primes, with an exact modular test in both cases.

The norm and rotation lemmas adapt our #382554 and #382798. There is no
dependency on either sibling.
-/

namespace OMA.R_oeis_a283239_R1_H2_R1_H2_R1_H1_R1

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


lemma five_dvd (v b c : ℕ) (hv : 5 ∣ v) (he : 24*b^2+5*c^2 = 5*v^2) :
    5 ∣ b ∧ 5 ∣ c := by
  have hb : 5 ∣ b := Nat.prime_five.dvd_of_dvd_pow (show 5 ∣ b^2 by omega)
  refine ⟨hb, Nat.prime_five.dvd_of_dvd_pow (show 5 ∣ c^2 from ?_)⟩
  obtain ⟨x,rfl⟩ := hv
  obtain ⟨y,rfl⟩ := hb
  rw [mul_pow,mul_pow] at he
  omega

lemma no_axis (v b c : ℕ) (hv : 0 < v) (h2 : ¬2 ∣ v) (h3 : ¬3 ∣ v)
    (hn : ∀ p : ℕ, p.Prime → p ∣ v → p ≠ 5 → ∀ r : ℤ, ¬ (p : ℤ) ∣ r^2+30)
    (he : 24*b^2+5*c^2 = 5*v^2) : b = 0 := by
  induction v using Nat.strong_induction_on generalizing b c with
  | h v ih =>
    by_cases h1 : v = 1
    · subst v
      norm_num at he
      nlinarith
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    have hbc : p ∣ b ∧ p ∣ c := by
      by_cases h5 : p = 5
      · subst p
        exact five_dvd _ _ _ hd he
      exact inert_dvd p b c hp (hn p hp hd h5)
        (he ▸ dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2 ≠ 0)) _)
    obtain ⟨⟨u,rfl⟩,⟨w,rfl⟩⟩ := hbc
    obtain ⟨k,rfl⟩ := hd
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hv;omega)
    have hu := ih k (lt_mul_of_one_lt_left hk hp.one_lt) u w hk
      (fun h => h2 (dvd_mul_of_dvd_right h _)) (fun h => h3 (dvd_mul_of_dvd_right h _))
      (fun q hq hh => hn q hq (dvd_mul_of_dvd_right hh _)) (by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
        linarith)
    rw [hu,mul_zero]

theorem axis_iff (v : ℕ) (hv : 0 < v) (h2 : ¬2 ∣ v) (h3 : ¬3 ∣ v) :
    (∃ b c : ℕ, b ≠ 0 ∧ 24*b^2+5*c^2 = 5*v^2) ↔
    ∃ p : ℕ, p.Prime ∧ p ∣ v ∧ p ≠ 5 ∧ ∃ r : ℤ, (p : ℤ) ∣ r^2+30 := by
  constructor
  · rintro ⟨b,c,hb,he⟩
    by_contra! hn
    exact hb (no_axis v b c hv h2 h3 hn he)
  · rintro ⟨p,hp,hd,h5,r,hr⟩
    have h30 : ¬ p ∣ 30 := by
      rw [show 30 = 2*(3*5) by decide, hp.dvd_mul,hp.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_five]
      rintro (rfl|rfl|h) <;> contradiction
    obtain ⟨A,H,hH,ha⟩ := rotation p hp h30 r hr
    obtain ⟨k,rfl⟩ := hd
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hv;omega)
    refine ⟨5*H.natAbs*k,A.natAbs*k,by positivity,?_⟩
    zify
    simp only [mul_pow,sq_abs]
    linear_combination 5*(k : ℤ)^2*ha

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


lemma index_of (v : ℕ) (h2 : ¬ 2 ∣ v) (h3 : ¬ 3 ∣ v) :
    ∃ n : ℕ, v^2 = 24*n+1 := by
  have h : v^2%24 = 1 := by
    rw [Nat.pow_mod]
    have hu : v%24 < 24 := Nat.mod_lt _ (by decide)
    interval_cases hv : v%24 <;> norm_num <;> omega
  exact ⟨v^2/24,by omega⟩

theorem shifted (v : ℕ) (h2 : ¬ 2 ∣ v) (h3 : ¬ 3 ∣ v) :
    (∃ a b c : ℕ, 24*a^4 + 24*b^2 + 5*c^2 = 5*v^2 ∧ a ≠ 0) ↔
    ∃ a d m : ℕ, a ≠ 0 ∧ 0 < m ∧ d^2*m + 120*a^4 = 25*v^2 ∧
      ∃ r : ℤ, (m : ℤ) ∣ r^2 + 30 := by
  obtain ⟨n,hn⟩ := index_of v h2 h3
  rw [show 5*v^2 = 120*n+5 by omega,show 25*v^2 = 25+600*n by omega]
  refine ⟨?_,from_shift n 0⟩
  rintro ⟨a,b,c,he,ha⟩
  exact to_shift n 0 a b c ha he

/-- Each odd index gets 21 bits. Read a, b, c in fields of 4, 8, 9
bits and verify the equation itself, skipping 1 and multiples of 3. -/
lemma small (v : ℕ) (hl : 1 < v) (hu : v ≤ 490) (h2 : ¬2 ∣ v) (h3 : ¬3 ∣ v) :
    ∃ a b c : ℕ, 24*a^4+24*b^2+5*c^2 = 5*v^2 ∧ a ≠ 0 := by
  let code : ℕ := 0xcbbd16c57580000197751dbab9800002b7285d51c1000005763c78e6020000086d60ed50c400000f1b13c5b390000036e5e5b72b1000006dc849836c200000d8908b16c8800001079d1c8a41000001fb3a35b701000000470073a40400000cb928e5c80400001813f198bd880000256f66fd8e100000466007024a800000c2890db495c0000163441aea40800002de5640bac1000004c5885af14200000b68893661500000139522ad9508000000f443572530000056c4455b126000008dac1d4458c000013939163bd8800002864226b8e1000004ace8a7a3840000056bd1cdc704000011f3914dbd90000012ef42cd6720000049c6c9dea4200000908d8c8458400000a96b11ec008000021e4a4e5465000002bd885ea7220000039b80875e8800000776c25aab90000004aea2fd0d400000225849e24020000062a20a2d70800000d335236b0900000082ce4d12f10000037c58dae424000006b8d8b5c5c800000bf2f1688b88000018e402675310000032c344fa922000003ca4130448400000bf0c229a71800000e2882b51120000020ce454e3860000056860a2cbc400000054d212a32800001362e23d441000000dd0c91e364000000ba211f49440000047393299a90000007a722850c3000001fc484b6562000000b9c8814e44000006121138888800000ce2e46d0d20000014c8083a5e2000002d8b096c31000000432011e909000000a6222550c1000000f46c492242000002684091c3480000005212208688000007a18429171000000ec1c45624400000178688c408c000001d1210f81200000022242250810000007c08c2e182000000e81905c204000001702208838800000160e2070710000002c0c40a04400000028108040840000000000
  have table : ∀ i : Fin 245,
      let v := 2*i.val+1
      let w := (code / 2^(21*i.val)) % 2097152
      1 < v → ¬ 3 ∣ v →
      24*(w%16)^4 + 24*(w/16%256)^2 + 5*(w/4096)^2 = 5*v^2 ∧ w%16 ≠ 0 := by
    unfold code
    decide +kernel
  have he : 2*(v/2)+1 = v := by omega
  specialize table ⟨v/2,by omega⟩
  dsimp only at table
  rw [he] at table
  exact ⟨_,_,_,table hl h3⟩

/-- An elementary construction. A square projection of (X,Z) gives
the fourth power. The orthogonal projection gives the other square.
For the divisors of 120
used below this includes (1,2), (1,3), (0,5), (3,4), (1,7) and
their permutations, multiples where allowed, and sign variants. -/
theorem projections (v h f : ℕ) (X Y Z A B a : ℤ)
    (hab : 6*(A^2+B^2) = 5*(h : ℤ)*f)
    (hv : (v : ℤ) = h*Y^2+f*(X^2+Z^2))
    (ha : a^2 = Y*(A*X+B*Z)) (hne : a ≠ 0) :
    ∃ a b c : ℕ, 24*a^4+24*b^2+5*c^2 = 5*v^2 ∧ a ≠ 0 := by
  refine ⟨a.natAbs,(Y*(A*Z-B*X)).natAbs,(h*Y^2-f*(X^2+Z^2)).natAbs,?_,by simpa⟩
  rw [show a.natAbs^4 = (a.natAbs^2)^2 by ring]
  zify
  simp only [sq_abs]
  rw [ha,hv]
  linear_combination 4*Y^2*(X^2+Z^2)*hab

/-- Squarefree indices left after the two elementary tests. -/
def H1 : Prop :=
  ∀ v : ℕ, 490 < v → Squarefree v → ¬ 2 ∣ v → ¬ 3 ∣ v →
    (∀ p : ℕ, p.Prime → p ∣ v → p ≠ 5 → ∀ r : ℤ, ¬ (p : ℤ) ∣ r^2+30) →
    (∀ (h f : ℕ) (X Y Z A B a : ℤ), h*f ∣ 120 →
      6*(A^2+B^2) = 5*(h : ℤ)*f → (v : ℤ) = h*Y^2+f*(X^2+Z^2) →
      a^2 = Y*(A*X+B*Z) → a = 0) →
    ∃ a d m : ℕ, a ≠ 0 ∧ 0 < m ∧ d^2*m + 120*a^4 = 25*v^2 ∧
      ∃ r : ℤ, (m : ℤ) ∣ r^2 + 30

/-- Among square indices it suffices to consider squares of single
inert primes. -/
def H2 : Prop :=
  ∀ p : ℕ, 22 < p → p.Prime → (∀ r : ℤ, ¬ (p : ℤ) ∣ r^2+30) →
    (∀ (h f : ℕ) (X Y Z A B a : ℤ), h*f ∣ 120 →
      6*(A^2+B^2) = 5*(h : ℤ)*f → (p : ℤ)^2 = h*Y^2+f*(X^2+Z^2) →
      a^2 = Y*(A*X+B*Z) → a = 0) →
    ∃ a d m : ℕ, a ≠ 0 ∧ 0 < m ∧ d^2*m + 120*a^4 = 25*p^4 ∧
      ∃ r : ℤ, (m : ℤ) ∣ r^2 + 30

lemma scale_index (v d : ℕ) (hd : 0 < d)
    (h : ∃ a b c : ℕ, 24*a^4+24*b^2+5*c^2 = 5*v^2 ∧ a ≠ 0) :
    ∃ a b c : ℕ, 24*a^4+24*b^2+5*c^2 = 5*(d^2*v)^2 ∧ a ≠ 0 := by
  obtain ⟨a,b,c,he,ha⟩ := h
  exact ⟨d*a,d^2*b,d^2*c,by linear_combination d^4*he,mul_ne_zero hd.ne' ha⟩

lemma prime_index (h2 : H2) (p : ℕ) (hp : p.Prime) (hp2 : ¬ 2 ∣ p^2)
    (hp3 : ¬ 3 ∣ p^2) (hi : p ≠ 5 → ∀ r : ℤ, ¬ (p : ℤ) ∣ r^2+30) :
    ∃ a b c : ℕ, 24*a^4+24*b^2+5*c^2 = 5*(p^2)^2 ∧ a ≠ 0 := by
  by_cases h : p ≤ 22
  · exact small _ (by nlinarith [hp.two_le]) (by nlinarith) hp2 hp3
  by_contra hf
  apply hf
  rw [shifted _ hp2 hp3,show (p^2)^2 = p^4 by ring]
  apply h2 p (by omega) hp (hi (by omega))
  intro i j X Y Z A B a _ hab hv ha
  by_contra hne
  exact hf (projections _ i j X Y Z A B a hab (by push_cast;exact hv) ha hne)


lemma primitive_cases (h1 : H1) (h2 : H2) (v : ℕ) (hv : 1 < v)
    (hv2 : ¬ 2 ∣ v) (hv3 : ¬ 3 ∣ v)
    (hi : ∀ p : ℕ, p.Prime → p ∣ v → p ≠ 5 → ∀ r : ℤ, ¬ (p : ℤ) ∣ r^2+30) :
    ∃ a b c : ℕ, 24*a^4+24*b^2+5*c^2 = 5*v^2 ∧ a ≠ 0 := by
  obtain ⟨u,d,hu,hd,rfl,hs⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < v)
  by_cases h : u = 1
  · subst u
    simp only [mul_one] at hv hv2 hv3 hi ⊢
    have hne : d ≠ 1 := by intro he; rw [he] at hv; norm_num at hv
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd hne
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hd;omega)
    have hdiv : p^2 ∣ (p*k)^2 := pow_dvd_pow_of_dvd (dvd_mul_right p k) 2
    rw [mul_comm p k,mul_pow]
    apply scale_index _ _ hk
    exact prime_index h2 p hp (fun h => hv2 (dvd_trans h hdiv))
      (fun h => hv3 (dvd_trans h hdiv)) (hi p hp (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hdiv))
  apply scale_index _ _ hd
  have hu2 : ¬ 2 ∣ u := fun h => hv2 (dvd_mul_of_dvd_right h _)
  have hu3 : ¬ 3 ∣ u := fun h => hv3 (dvd_mul_of_dvd_right h _)
  by_cases hle : u ≤ 490
  · exact small u (by omega) hle hu2 hu3
  by_contra hf
  apply hf
  rw [shifted u hu2 hu3]
  apply h1 u (by omega) hs hu2 hu3 (fun p hp h => hi p hp (dvd_mul_of_dvd_right h _))
  intro i j X Y Z A B a _ hab he ha
  by_contra hne
  exact hf (projections u i j X Y Z A B a hab he ha hne)

theorem main : H1 → H2 → OMA.R_oeis_a283239_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n k v hn he
  by_cases hk : k = 0
  · subst k
    norm_num at he
    have hv : 1 < v := by nlinarith
    have hv2 : ¬ 2 ∣ v := by
      intro h
      have := dvd_pow h (by decide : 2 ≠ 0)
      omega
    have hv3 : ¬ 3 ∣ v := by
      intro h
      have := dvd_pow h (by decide : 2 ≠ 0)
      omega
    by_cases h : ∃ b c : ℕ, b ≠ 0 ∧ 24*b^2+5*c^2 = 5*v^2
    · obtain ⟨b,c,hb,hc⟩ := h
      exact ⟨0,b,c,by linarith,Or.inr hb⟩
    rw [axis_iff v (by omega) hv2 hv3] at h
    push Not at h
    obtain ⟨a,b,c,hab,ha⟩ := primitive_cases h1 h2 v hv hv2 hv3 h
    exact ⟨a,b,c,by omega,Or.inl (by simpa using ha)⟩
  · exact ⟨0,(5*k)^2,v,by linarith,Or.inl (by omega)⟩

/-- Conversely the original step gives both restricted shift statements.
For an index with no split prime, the new fourth power cannot be zero. -/
lemma must_shift (h : OMA.R_oeis_a283239_R1_H2_R1_H2_R1.H1) (v : ℕ) (hv : 490 < v)
    (hv2 : ¬ 2 ∣ v) (hv3 : ¬ 3 ∣ v)
    (hi : ∀ p : ℕ, p.Prime → p ∣ v → p ≠ 5 → ∀ r : ℤ, ¬ (p : ℤ) ∣ r^2+30) :
    ∃ a d m : ℕ, a ≠ 0 ∧ 0 < m ∧ d^2*m + 120*a^4 = 25*v^2 ∧
      ∃ r : ℤ, (m : ℤ) ∣ r^2 + 30 := by
  obtain ⟨n,hn⟩ := index_of v hv2 hv3
  have hsize : 10000 < n := by nlinarith
  obtain ⟨a,b,c,he,hd⟩ := h n 0 v hsize (by linarith)
  rw [← shifted v hv2 hv3]
  refine ⟨a,b,c,by linarith,?_⟩
  intro ha
  subst a
  have hb := no_axis v b c (by omega) hv2 hv3 hi (by linarith)
  simp [hb] at hd

theorem converse (h : OMA.R_oeis_a283239_R1_H2_R1_H2_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro v hv _ hv2 hv3 hi _
    exact must_shift h v hv hv2 hv3 hi
  · intro p hp hpr hi _
    have he (q : ℕ) (hq : q.Prime) (hd : q ∣ p^2) : q = p :=
      (Nat.prime_dvd_prime_iff_eq hq hpr).mp (hq.dvd_of_dvd_pow hd)
    rw [show p^4 = (p^2)^2 by ring]
    apply must_shift h (p^2) (by nlinarith)
    · intro hd
      have := he 2 Nat.prime_two hd
      omega
    · intro hd
      have := he 3 Nat.prime_three hd
      omega
    · intro q hq hd _
      rw [he q hq hd]
      exact hi

end OMA.R_oeis_a283239_R1_H2_R1_H2_R1_H1_R1
