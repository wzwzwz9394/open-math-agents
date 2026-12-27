import OMAReductions.R_oeis_a282014_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A282014
-- Credit: @kumagi, extending #382616 and adapting the norm lemmas in #383015.

/-!
# A282014: counting the asymmetric shifts

Use signed representations of m by X²+2Y². At a split prime the
two conjugate multiplication maps cover all representations and their
overlap is exactly the set divisible by the prime in both coordinates.
-/

namespace OMA.R_oeis_a282014_R1_H2_R1_H2_R1_H2_R1

lemma bounded_diff {a : ℕ} (i j : Fin (a+1)) :
    ((i.val : ℤ) - j.val)^2 ≤ (a : ℤ)^2 := by
  have hl : -(a : ℤ) ≤ (i.val : ℤ) - j.val := by omega
  have hu : (i.val : ℤ) - j.val ≤ (a : ℤ) := by omega
  nlinarith

/-- A square box of side floor(sqrt(m)) suffices. -/
lemma short_multiple (m : ℕ) (hm : 0 < m) (r : ℤ) (hr : (m : ℤ) ∣ r^2 + 2) :
    ∃ x y : ℤ, x^2 + 2*y^2 = m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let a := m.sqrt
  have hab : m < (a+1)*(a+1) := Nat.lt_succ_sqrt m
  let f : Fin (a+1) × Fin (a+1) → ZMod m :=
    fun p => (p.1.val : ZMod m) - (r : ZMod m)*p.2.val
  obtain ⟨⟨i,j⟩, ⟨u,v⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [ZMod.card, Fintype.card_prod, Fintype.card_fin] using hab)
  let x : ℤ := (i.val : ℤ) - u.val
  let y : ℤ := (j.val : ℤ) - v.val
  have hxy : (m : ℤ) ∣ x^2 + 2*y^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hr ⊢
    have h : (x : ZMod m) = (r : ZMod m)*y := by
      dsimp [f] at he
      unfold x y
      push_cast
      rw [mul_sub]
      linear_combination he
    push_cast at hr ⊢
    rw [h, mul_pow, ← add_mul, hr, zero_mul]
  have hp : 0 < x^2 + 2*y^2 := by
    by_contra! hn
    have hx : x = 0 := by nlinarith
    have hy : y = 0 := by nlinarith
    exact hne (Prod.ext (Fin.ext (by dsimp; unfold x at hx; omega)) (Fin.ext (by dsimp; unfold y at hy; omega)))
  have ha : (a : ℤ)^2 ≤ (m : ℤ) := by
    rw [sq]
    exact_mod_cast Nat.sqrt_le m
  have hu : x^2 + 2*y^2 ≤ 3*(a : ℤ)^2 := by
    change ((i.val : ℤ) - u.val)^2 + 2*((j.val : ℤ) - v.val)^2 ≤ _
    linarith [bounded_diff i u, bounded_diff j v]
  obtain ⟨k, hk⟩ := hxy
  have hm' : 0 < (m : ℤ) := by omega
  have h₁ : 1 ≤ k := by by_contra! h; nlinarith
  have h₂ : k ≤ 3 := by by_contra! h; nlinarith
  interval_cases k
  · exact ⟨x,y,by linarith⟩
  · have hd : 2 ∣ x := by
      rcases Int.even_or_odd x with ⟨j,hj⟩ | ⟨j,hj⟩
      · exact ⟨j,by omega⟩
      · rw [hj] at hk
        have : 2*(m : ℤ) = 4*(j^2+j) + 1 + 2*y^2 := by linarith
        omega
    obtain ⟨u,hu'⟩ := hd
    rw [hu'] at hk
    exact ⟨y,u,by linarith⟩
  · exact ⟨a,0,by linarith⟩

lemma norm_prime (p : ℕ) (hp : p.Prime) (h : p = 2 ∨ p%8 = 1 ∨ p%8 = 3) :
    ∃ x y : ℤ, x^2 + 2*y^2 = p := by
  by_cases h2 : p = 2
  · subst p
    exact ⟨0,1,by norm_num⟩
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_neg_two_iff h2).mpr (h.resolve_left h2)
  apply short_multiple p hp.pos r.val
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, sq, ← hr, neg_add_cancel]

lemma norm_of_factors (m : ℕ) (h : ∀ p : ℕ, p.Prime → Odd (m.factorization p) →
    p = 2 ∨ p%8 = 1 ∨ p%8 = 3) : ∃ x y : ℤ, x^2 + 2*y^2 = m := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => exact ⟨0,0,by norm_num⟩
  | prime_pow p n hp =>
    rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ho
    · exact ⟨(p : ℤ)^k,0,by push_cast; rw [pow_add]; ring⟩
    have hf := h p hp (by
      rw [Nat.factorization_pow,Finsupp.smul_apply,hp.factorization_self,smul_eq_mul,mul_one]
      exact ho)
    obtain ⟨x,y,he⟩ := norm_prime p hp hf
    obtain ⟨k,rfl⟩ := ho
    refine ⟨x*(p : ℤ)^k,y*(p : ℤ)^k,?_⟩
    push_cast
    rw [pow_succ (p : ℤ) (2*k), mul_comm 2 k, pow_mul]
    linear_combination ((p : ℤ)^k)^2 * he
  | coprime a b ha hb hab ia ib =>
    rw [Nat.factorization_mul (by omega : a ≠ 0) (by omega : b ≠ 0)] at h
    have left (p : ℕ) (hp : p.Prime) (ho : Odd (a.factorization p)) :
        p = 2 ∨ p%8 = 1 ∨ p%8 = 3 := by
      have hd := Nat.dvd_of_factorization_pos (show a.factorization p ≠ 0 by obtain ⟨k,hk⟩ := ho; omega)
      have hnd : ¬p ∣ b := fun h' => hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hd h')
      exact h p hp (by rw [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnd,add_zero];exact ho)
    have right (p : ℕ) (hp : p.Prime) (ho : Odd (b.factorization p)) :
        p = 2 ∨ p%8 = 1 ∨ p%8 = 3 := by
      have hd := Nat.dvd_of_factorization_pos (show b.factorization p ≠ 0 by obtain ⟨k,hk⟩ := ho; omega)
      have hnd : ¬p ∣ a := fun h' => hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd h' hd)
      exact h p hp (by rw [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnd,zero_add];exact ho)
    obtain ⟨x,y,hx⟩ := ia left
    obtain ⟨u,v,hu⟩ := ib right
    refine ⟨x*u-2*y*v,x*v+y*u,?_⟩
    rw [Nat.cast_mul, ← hx, ← hu]
    ring

lemma local_root (p : ℕ) (hp : p.Prime) (M : ℕ) (X Y : ℤ)
    (he : X^2 + 2*Y^2 = M) (ho : Odd (M.factorization p)) :
    ∃ r : ℤ, (p : ℤ) ∣ r^2 + 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction M using Nat.strong_induction_on generalizing X Y with
  | h M ih =>
    have hpos : M.factorization p ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
    have hm : M ≠ 0 := by intro h; subst M; simp at hpos
    have hz : (X : ZMod p)^2 + 2*(Y : ZMod p)^2 = 0 := by
      have h := congrArg (fun a : ℤ => (a : ZMod p)) he
      push_cast at h
      rw [h, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_factorization_pos hpos
    by_cases hy : (Y : ZMod p) = 0
    · have hx : (X : ZMod p) = 0 := by simpa [hy] using hz
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨y,rfl⟩ := hy
      let m := (x^2 + 2*y^2).toNat
      have h : (m : ℤ) = x^2 + 2*y^2 := Int.toNat_of_nonneg (by positivity)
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
      simpa only [mul_zero, mul_comm ((Y : ZMod p)^2) 2] using hz

theorem norm_iff (m : ℕ) : (∃ x y : ℤ, x^2 + 2*y^2 = m) ↔
    ∀ p : ℕ, p.Prime → Odd (m.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3 := by
  refine ⟨?_, norm_of_factors m⟩
  rintro ⟨x,y,he⟩ p hp ho
  by_cases h2 : p = 2
  · exact Or.inl h2
  let _ : Fact p.Prime := ⟨hp⟩
  right
  apply (ZMod.exists_sq_eq_neg_two_iff h2).mp
  obtain ⟨r,hr⟩ := local_root p hp m x y he ho
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hr
  push_cast at hr
  exact ⟨r,by rw [← sq]; exact (eq_neg_of_add_eq_zero_left hr).symm⟩

lemma classes (h t : ℤ) (he : (48 : ℤ) ∣ h^2-121*t^2) :
    (12 ∣ h-11*t ∨ 12 ∣ -h-11*t) ∨ (24 ∣ h-5*t ∨ 24 ∣ -h-5*t) := by
  have aux : ∀ x y : ZMod 48, x^2-121*y^2 = 0 →
      (4*(x-11*y) = 0 ∨ 4*(-x-11*y) = 0) ∨
      (2*(x-5*y) = 0 ∨ 2*(-x-5*y) = 0) := by decide +kernel
  have hc : ((h^2-121*t^2 : ℤ) : ZMod 48) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact he
  push_cast at hc
  have hz : (((4*(h-11*t) : ℤ) : ZMod 48) = 0 ∨ ((4*(-h-11*t) : ℤ) : ZMod 48) = 0) ∨
      (((2*(h-5*t) : ℤ) : ZMod 48) = 0 ∨ ((2*(-h-5*t) : ℤ) : ZMod 48) = 0) := by
    push_cast
    exact aux _ _ hc
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  norm_num at hz
  omega

theorem shifts (t d : ℤ) : IsSquare (121*t^2 + 48*d) ↔
    ∃ b : ℤ, 2*d = b*(6*b+11*t) ∨ d = (3*b+2*t)*(4*b-t) := by
  constructor
  · rintro ⟨h,he⟩
    rcases classes h t ⟨d,by linarith⟩ with (⟨b,hb⟩|⟨b,hb⟩)|(⟨b,hb⟩|⟨b,hb⟩)
    · rw [show h = 11*t+12*b by omega] at he
      exact ⟨b,Or.inl (by linarith)⟩
    · rw [show h = -(11*t+12*b) by omega] at he
      exact ⟨b,Or.inl (by linarith)⟩
    · rw [show h = 5*t+24*b by omega] at he
      exact ⟨b,Or.inr (by linarith)⟩
    · rw [show h = -(5*t+24*b) by omega] at he
      exact ⟨b,Or.inr (by linarith)⟩
  · rintro ⟨b,hb|hb⟩
    · exact ⟨11*t+12*b,by linarith⟩
    · exact ⟨5*t+24*b,by linarith⟩

lemma inert (p x y : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (hi : ¬ (p%8 = 1 ∨ p%8 = 3)) (hd : p ∣ x^2+2*y^2) : p ∣ x ∧ p ∣ y := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (x^2+2*y^2) p).mpr hd
  push_cast at hz
  have hy : (y : ZMod p) = 0 := by
    by_contra hn
    apply hi
    apply (ZMod.exists_sq_eq_neg_two_iff h2).mp
    refine ⟨(x : ZMod p)/y,?_⟩
    rw [← sq,div_pow]
    rw [eq_div_iff (pow_ne_zero 2 hn)]
    linear_combination -hz
  have hx : (x : ZMod p) = 0 := by simpa [hy] using hz
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hx,(ZMod.natCast_eq_zero_iff _ _).mp hy⟩


lemma natural (M : ℕ) (x y : ℤ) (he : x^2 + 2*y^2 = M) :
    x.natAbs^2 + 2*y.natAbs^2 = M := by
  zify
  simp only [sq_abs]
  exact he

lemma positive_prime (p : ℕ) (hp : p.Prime) (hs : p%8 = 1 ∨ p%8 = 3) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a^2+2*b^2 = p := by
  obtain ⟨x,y,he⟩ := norm_prime p hp (Or.inr hs)
  have h := natural p x y he
  refine ⟨_,_,?_,?_,h⟩
  · by_contra! hh
    have : x.natAbs = 0 := by omega
    rw [this] at h
    norm_num at h
    omega
  by_contra! hh
  have : y.natAbs = 0 := by omega
  rw [this] at h
  norm_num at h
  have hd : x.natAbs ∣ p := by rw [← h,sq]; exact dvd_mul_right _ _
  rcases (Nat.dvd_prime hp).mp hd with e|e
  · rw [e] at h; have := hp.two_le; norm_num at h; omega
  rw [e] at h
  nlinarith [hp.two_le]

lemma remove_split (p K : ℕ) (hp : p.Prime) (hs : p%8 = 1 ∨ p%8 = 3)
    (hk : 0 < K) (h : ∀ r : ℕ, r.Prime → Odd ((p*K).factorization r) → r = 2 ∨ r%8 = 1 ∨ r%8 = 3) :
    ∀ p : ℕ, p.Prime → Odd (K.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3 := by
  intro r hr ho
  by_cases e : p = r
  · exact Or.inr (e ▸ hs)
  apply h r hr
  have hn : ¬ r ∣ p := fun hd => e ((Nat.prime_dvd_prime_iff_eq hr hp).mp hd).symm
  rw [Nat.factorization_mul hp.ne_zero hk.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hn,zero_add]
  exact ho


lemma finite_norm (R : ℕ → Set (ℤ × ℤ))
    (hr : ∀ m x y, (x,y) ∈ R m ↔ x^2+2*y^2 = (m : ℤ)) (m : ℕ) : (R m).Finite := by
  apply (Set.finite_Icc (-(m : ℤ),-(m : ℤ)) ((m : ℤ),(m : ℤ))).subset
  rintro ⟨x,y⟩ h
  have := (hr m x y).mp h
  simp only [Set.mem_Icc,Prod.mk_le_mk]
  constructor <;> constructor <;> nlinarith [sq_nonneg x,sq_nonneg y]

lemma inject (p : ℕ) (hp : 0 < p) (a b : ℤ) (he : a^2+2*b^2 = p) :
    Function.Injective (fun z : ℤ × ℤ => (a*z.1-2*b*z.2,b*z.1+a*z.2)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [Prod.mk.injEq] at h
  have hn : (p : ℤ) ≠ 0 := by omega
  ext
  · apply mul_left_cancel₀ hn
    rw [← he]
    linear_combination a*h.1 + 2*b*h.2
  apply mul_left_cancel₀ hn
  rw [← he]
  linear_combination a*h.2 - b*h.1

lemma image_iff (R : ℕ → Set (ℤ × ℤ))
    (hr : ∀ m x y, (x,y) ∈ R m ↔ x^2+2*y^2 = (m : ℤ))
    (p k : ℕ) (hp : p.Prime) (a b : ℤ) (he : a^2+2*b^2 = p)
    (ha : ¬ (p : ℤ) ∣ a) (x y : ℤ) :
    (x,y) ∈ (fun z : ℤ × ℤ => (a*z.1-2*b*z.2,b*z.1+a*z.2)) '' R k ↔
    (x,y) ∈ R (p*k) ∧ (p : ℤ) ∣ a*y-b*x := by
  have hpr : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  constructor
  · rintro ⟨⟨u,v⟩,hu,h⟩
    simp only [Prod.mk.injEq] at h
    have hv := (hr k u v).mp hu
    rw [← h.1,← h.2,hr,Nat.cast_mul,← he,← hv]
    exact ⟨by ring,v,by ring⟩
  rintro ⟨h,⟨v,hv⟩⟩
  have hu : (p : ℤ) ∣ a*x+2*b*y := by
    apply (hpr.dvd_or_dvd (show (p : ℤ) ∣ a*(a*x+2*b*y) from ?_)).resolve_left ha
    exact ⟨x+2*b*v,by linear_combination x*he + 2*b*hv⟩
  obtain ⟨u,hu⟩ := hu
  have hx : a*u-2*b*v = x := by
    apply mul_left_cancel₀ hpr.ne_zero
    linear_combination -a*hu + 2*b*hv + x*he
  have hy : b*u+a*v = y := by
    apply mul_left_cancel₀ hpr.ne_zero
    linear_combination -b*hu - a*hv + y*he
  refine ⟨(u,v),(hr k u v).mpr ?_,Prod.ext hx hy⟩
  have hz := (hr (p*k) x y).mp h
  rw [← hx,← hy,Nat.cast_mul] at hz
  apply mul_left_cancel₀ hpr.ne_zero
  linear_combination hz - (u^2+2*v^2)*he


lemma cancel_norm (p k : ℕ) (hp : 0 < p) (x y : ℤ)
    (h : ((p : ℤ)*x)^2+2*((p : ℤ)*y)^2 = ↑(p*k)) :
    (k : ℤ) = p*(x^2+2*y^2) := by
  push_cast at h
  apply mul_left_cancel₀ (show (p : ℤ) ≠ 0 by omega)
  linear_combination -h

lemma common (R : ℕ → Set (ℤ × ℤ))
    (hr : ∀ m x y, (x,y) ∈ R m ↔ x^2+2*y^2 = (m : ℤ)) (p k : ℕ) (hp : 0 < p) :
    {z ∈ R (p*k) | (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2}.ncard =
      if p ∣ k then (R (k/p)).ncard else 0 := by
  split
  · rename_i hd
    obtain ⟨u,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hp]
    have hn : (p : ℤ) ≠ 0 := by omega
    let f := fun z : ℤ × ℤ => ((p : ℤ)*z.1,(p : ℤ)*z.2)
    have e : {z ∈ R (p*(p*u)) | (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2} = f '' R u := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨hz,⟨x',hx⟩,⟨y',hy⟩⟩
        change x = _ at hx
        change y = _ at hy
        subst x
        subst y
        have h := cancel_norm p (p*u) hp x' y' ((hr _ _ _).mp hz)
        rw [Nat.cast_mul] at h
        exact ⟨(x',y'),(hr _ _ _).mpr (mul_left_cancel₀ hn h.symm),rfl⟩
      rintro ⟨⟨x',y'⟩,hz,he⟩
      change ((p : ℤ)*x',(p : ℤ)*y') = (x,y) at he
      cases he
      have h := (hr u x' y').mp hz
      exact ⟨(hr _ _ _).mpr (by push_cast;rw [← h];ring),dvd_mul_right _ _,dvd_mul_right _ _⟩
    rw [e]
    apply Set.ncard_image_of_injective
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simp only [f,Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hn h.1) (mul_left_cancel₀ hn h.2)
  rename_i hd
  have e : {z ∈ R (p*k) | (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro ⟨x,y⟩ ⟨hz,⟨x',hx⟩,⟨y',hy⟩⟩
    change x = _ at hx
    change y = _ at hy
    subst x
    subst y
    exact hd ((Int.natCast_dvd_natCast).mp ⟨_,cancel_norm p k hp x' y' ((hr _ _ _).mp hz)⟩)
  rw [e,Set.ncard_empty]

/-- Inclusion-exclusion at a split prime, including repeated prime factors. -/
theorem split_count (R : ℕ → Set (ℤ × ℤ))
    (hr : ∀ m x y, (x,y) ∈ R m ↔ x^2+2*y^2 = (m : ℤ))
    (p k : ℕ) (hp : p.Prime) (hs : p%8 = 1 ∨ p%8 = 3) :
    (R (p*k)).ncard + (if p ∣ k then (R (k/p)).ncard else 0) = 2*(R k).ncard := by
  obtain ⟨a,b,ha,hb,he⟩ := positive_prime p hp hs
  have hl : a < p := by nlinarith
  have hna : ¬ (p : ℤ) ∣ a := by exact_mod_cast (fun h => hl.not_ge (Nat.le_of_dvd ha h) : ¬ p ∣ a)
  have h2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have h' : p ∣ 2 := by exact_mod_cast h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'
    omega
  have hpr : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  zify at he
  let f := fun (b : ℤ) (z : ℤ × ℤ) => ((a : ℤ)*z.1-2*b*z.2,b*z.1+a*z.2)
  have he' : (a : ℤ)^2+2*(-(b : ℤ))^2 = p := by rwa [neg_sq]
  have hu : (f b '' R k) ∪ (f (-b) '' R k) = R (p*k) := by
    ext ⟨x,y⟩
    rw [Set.mem_union,show (x,y) ∈ f b '' R k ↔ _ from image_iff R hr p k hp a b he hna x y,
      show (x,y) ∈ f (-b) '' R k ↔ _ from image_iff R hr p k hp a (-b) he' hna x y]
    constructor
    · exact fun h => h.elim And.left And.left
    intro h
    have hz := (hr _ _ _).mp h
    rw [Nat.cast_mul] at hz
    have hd : (p : ℤ) ∣ ((a : ℤ)*y-b*x)*(a*y-(-b : ℤ)*x) := by
      exact ⟨y^2-(b : ℤ)^2*k,by linear_combination y^2*he - (b : ℤ)^2*hz⟩
    exact (hpr.dvd_or_dvd hd).imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)
  have hi : (f b '' R k) ∩ (f (-b) '' R k) = {z ∈ R (p*k) | (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2} := by
    ext ⟨x,y⟩
    rw [Set.mem_inter_iff,show (x,y) ∈ f b '' R k ↔ _ from image_iff R hr p k hp a b he hna x y,
      show (x,y) ∈ f (-b) '' R k ↔ _ from image_iff R hr p k hp a (-b) he' hna x y]
    constructor
    · rintro ⟨⟨h,u⟩,_,v⟩
      have hdy : (p : ℤ) ∣ 2*(a*y : ℤ) := by
        rw [show 2*(a*y : ℤ) = (a*y-b*x)+(a*y-(-b : ℤ)*x) by ring]
        exact dvd_add u v
      have hy := (hpr.dvd_or_dvd ((hpr.dvd_or_dvd hdy).resolve_left h2)).resolve_left hna
      have hx : (p : ℤ) ∣ x^2 := by
        have hz := (hr _ _ _).mp h
        rw [Nat.cast_mul] at hz
        exact (dvd_add_left (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) 2)).mp
          (by rw [hz];exact dvd_mul_right _ _)
      exact ⟨h,hpr.dvd_of_dvd_pow hx,hy⟩
    rintro ⟨h,hx,hy⟩
    exact ⟨⟨h,dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)⟩,
      h,dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)⟩
  have h := Set.ncard_union_add_ncard_inter _ _
    ((finite_norm R hr k).image (f b)) ((finite_norm R hr k).image (f (-b)))
  rw [hu,hi,common R hr p k hp.pos,
    Set.ncard_image_of_injective _ (inject p hp.pos a b he),
    Set.ncard_image_of_injective _ (inject p hp.pos a (-b) he')] at h
  exact h.trans (two_mul _).symm


lemma one_count (R : ℕ → Set (ℤ × ℤ))
    (hr : ∀ m x y, (x,y) ∈ R m ↔ x^2+2*y^2 = (m : ℤ)) : (R 1).ncard = 2 := by
  have h : R 1 = {((1 : ℤ),0),(-1,0)} := by
    ext ⟨x,y⟩
    simp only [hr, Nat.cast_one,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
    constructor
    · intro he
      have hy : y = 0 := by
        have : y^2 < 1 := by nlinarith [sq_nonneg x]
        nlinarith
      rw [hy] at he
      have : (x-1)*(x+1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h|h <;> omega
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
  rw [h,Set.ncard_pair (by decide)]

lemma two_count (R : ℕ → Set (ℤ × ℤ))
    (hr : ∀ m x y, (x,y) ∈ R m ↔ x^2+2*y^2 = (m : ℤ)) (k : ℕ) : (R (2*k)).ncard = (R k).ncard := by
  let f := fun z : ℤ × ℤ => (2*z.2,z.1)
  have h : R (2*k) = f '' R k := by
    ext ⟨x,y⟩
    constructor
    · intro hh
      have he := (hr _ _ _).mp hh
      push_cast at he
      have hd : (2 : ℤ) ∣ x^2 := by omega
      obtain ⟨z,hz⟩ := (show Prime (2 : ℤ) by norm_num).dvd_of_dvd_pow hd
      rw [hz] at he
      exact ⟨(y,z),(hr k y z).mpr (by linarith),Prod.ext hz.symm rfl⟩
    rintro ⟨⟨u,v⟩,hu,hv⟩
    have he := (hr k u v).mp hu
    rw [← hv]
    exact (hr _ _ _).mpr (by push_cast;linarith)
  rw [h]
  apply Set.ncard_image_of_injective
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  simp only [f,Prod.mk.injEq] at he
  exact Prod.ext he.2 (by dsimp;omega)

lemma inert_count (R : ℕ → Set (ℤ × ℤ))
    (hr : ∀ m x y, (x,y) ∈ R m ↔ x^2+2*y^2 = (m : ℤ)) (p k : ℕ)
    (hp : p.Prime) (h2 : p ≠ 2) (hi : ¬ (p%8=1 ∨ p%8=3)) :
    (R (p*k)).ncard = if p ∣ k then (R (k/p)).ncard else 0 := by
  have he : R (p*k) = {z ∈ R (p*k) | (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2} := by
    ext ⟨x,y⟩
    refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
    have eq := natural _ _ _ ((hr _ _ _).mp h)
    obtain ⟨hx,hy⟩ := inert p x.natAbs y.natAbs hp h2 hi (by rw [eq];exact dvd_mul_right _ _)
    exact ⟨Int.natCast_dvd.mpr hx,Int.natCast_dvd.mpr hy⟩
  rw [he,common R hr p k hp.pos]

lemma prod_same (P : Finset ℕ) (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hn : p ∉ P) :
    ∏ r ∈ P, ((p*k).factorization r + 1) = ∏ r ∈ P, (k.factorization r + 1) := by
  apply Finset.prod_congr rfl
  intro r hr
  have hne : p ≠ r := by intro e; subst r; contradiction
  rw [Nat.factorization_mul hp.ne_zero hk.ne',Finsupp.add_apply,hp.factorization,
    Finsupp.single_eq_of_ne (Ne.symm hne),zero_add]

lemma prod_split (P : Finset ℕ) (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hn : p ∈ P) :
    ∏ r ∈ P, ((p*k).factorization r + 1) =
      (∏ r ∈ P, (k.factorization r + 1)) + ∏ r ∈ P.erase p, (k.factorization r + 1) := by
  rw [← Finset.mul_prod_erase P _ hn,← Finset.mul_prod_erase P (fun r => k.factorization r + 1) hn,
    prod_same (P.erase p) p k hp hk (Finset.notMem_erase _ _),
    Nat.factorization_mul hp.ne_zero hk.ne',Finsupp.add_apply,hp.factorization_self]
  ring


/-- The number of signed representations when the norm is represented.
Using a fixed finite set of split primes makes descent transparent. -/
theorem count_aux (R : ℕ → Set (ℤ × ℤ))
    (hr : ∀ m x y, (x,y) ∈ R m ↔ x^2+2*y^2 = (m : ℤ))
    (P : Finset ℕ) (M : ℕ) (hm : 0 < M) (hn : 0 < (R M).ncard)
    (hc : ∀ p : ℕ, p.Prime → p ∣ M → (p ∈ P ↔ p%8 = 1 ∨ p%8 = 3)) :
    (R M).ncard = 2 * ∏ r ∈ P, (M.factorization r + 1) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases e : M = 1
    · subst M
      simp [one_count R hr]
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd e
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hm;omega)
    have hlt := lt_mul_of_one_lt_left hk hp.one_lt
    have ha := hc p hp (dvd_mul_right _ _)
    have sub (v : ℕ) (hv : 0 < v) (hd : v ∣ k) (h : 0 < (R v).ncard) :
        (R v).ncard = 2 * ∏ r ∈ P, (v.factorization r + 1) :=
      ih v (lt_of_le_of_lt (Nat.le_of_dvd hk hd) hlt) hv h
        (fun q hq hdq => hc q hq (dvd_mul_of_dvd_right (dvd_trans hdq hd) _))
    by_cases hs : p%8 = 1 ∨ p%8 = 3
    · have hmem := ha.mpr hs
      have he := split_count R hr p k hp hs
      have hk' : 0 < (R k).ncard := by omega
      rw [prod_split P p k hp hk hmem]
      have ek := sub k hk (dvd_refl _) hk'
      by_cases hd : p ∣ k
      · obtain ⟨u,rfl⟩ := hd
        have hu : 0 < u := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hk;omega)
        rw [if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp.pos] at he
        have hu' : 0 < (R u).ncard := by have := split_count R hr p u hp hs; omega
        have eu := sub u hu (dvd_mul_left _ _) hu'
        rw [prod_split P p u hp hu hmem] at ek
        rw [prod_split P p u hp hu hmem,prod_same (P.erase p) p u hp hu (Finset.notMem_erase _ _)]
        omega
      rw [if_neg hd] at he
      have hprod := Finset.mul_prod_erase P (fun r => k.factorization r + 1) hmem
      rw [Nat.factorization_eq_zero_of_not_dvd hd,zero_add,one_mul] at hprod
      rw [hprod]
      omega
    have hout := mt ha.mp hs
    rw [prod_same P p k hp hk hout]
    by_cases h2 : p = 2
    · subst p
      rw [two_count R hr k] at hn ⊢
      exact sub k hk (dvd_refl _) hn
    rw [inert_count R hr p k hp h2 hs] at hn ⊢
    split at hn
    · rename_i hd
      rw [if_pos hd]
      obtain ⟨u,rfl⟩ := hd
      have hu : 0 < u := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hk;omega)
      rw [Nat.mul_div_cancel_left _ hp.pos] at hn ⊢
      rw [prod_same P p u hp hu hout]
      exact sub u hu (dvd_mul_left _ _) hn
    omega

theorem signed_count (R : ℕ → Set (ℤ × ℤ))
    (hr : ∀ m x y, (x,y) ∈ R m ↔ x^2+2*y^2 = (m : ℤ))
    (M : ℕ) (hm : 0 < M) (hn : 0 < (R M).ncard) :
    (R M).ncard = 2 * ∏ r ∈ ((Finset.range (M+1)).filter (fun p => p.Prime ∧ (p%8 = 1 ∨ p%8 = 3))), (M.factorization r + 1) := by
  apply count_aux R hr _ M hm hn
  intro p hp hd
  have := Nat.le_of_dvd hm hd
  simp only [Finset.mem_filter,Finset.mem_range,hp,true_and]
  exact and_iff_right (by omega)


lemma fst_count (R : ℕ → Set (ℤ × ℤ))
    (hr : ∀ m x y, (x,y) ∈ R m ↔ x^2+2*y^2 = (m : ℤ)) (M : ℕ) (hm : 0 < M) (hn : 0 < (R M).ncard) :
    {x : ℤ | ∃ y : ℤ, x^2+2*y^2 = M}.ncard =
      (∏ r ∈ ((Finset.range (M+1)).filter (fun p => p.Prime ∧ (p%8 = 1 ∨ p%8 = 3))), (M.factorization r + 1)) + (if IsSquare (M : ℤ) then 1 else 0 : ℕ) := by
  let C := {x : ℤ | ∃ y : ℤ, x^2+2*y^2 = M}
  let U := {z ∈ R M | 0 ≤ z.2}
  let V := {z ∈ R M | z.2 ≤ 0}
  have hf := finite_norm R hr M
  have fu : U.Finite := hf.subset fun _ h => h.1
  have fv : V.Finite := hf.subset fun _ h => h.1
  have hu : U.ncard = C.ncard := by
    apply Set.ncard_congr (fun z _ => z.1)
    · rintro ⟨x,y⟩ h
      exact ⟨y,(hr _ _ _).mp h.1⟩
    · rintro ⟨x,y⟩ ⟨u,v⟩ ⟨h,h'⟩ ⟨e,e'⟩ he
      change x = u at he
      subst u
      change 0 ≤ y at h'
      change 0 ≤ v at e'
      have h₁ := (hr _ _ _).mp h
      have h₂ := (hr _ _ _).mp e
      exact Prod.ext rfl (show y = v by nlinarith)
    · rintro x ⟨y,he⟩
      exact ⟨(x,|y|),⟨(hr _ _ _).mpr (by rwa [sq_abs]),abs_nonneg _⟩,rfl⟩
  have hv : V.ncard = U.ncard := by
    apply Set.ncard_congr (fun z _ => (z.1,-z.2))
    · rintro ⟨x,y⟩ ⟨h,h'⟩
      exact ⟨(hr M x (-y)).mpr (by rw [neg_sq];exact (hr _ _ _).mp h),neg_nonneg.mpr h'⟩
    · rintro ⟨x,y⟩ ⟨u,v⟩ _ _ he
      simpa using he
    · rintro ⟨x,y⟩ ⟨h,h'⟩
      refine ⟨(x,-y),⟨(hr M x (-y)).mpr (by rw [neg_sq];exact (hr _ _ _).mp h),neg_nonpos.mpr h'⟩,?_⟩
      exact Prod.ext rfl (neg_neg _)
  have hall : U ∪ V = R M := by
    ext z
    exact ⟨fun h => h.elim And.left And.left,fun h =>
      (le_total 0 z.2).imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩)⟩
  have hi : (U ∩ V).ncard = 2 * (if IsSquare (M : ℤ) then 1 else 0 : ℕ) := by
    have mem (x y : ℤ) : (x,y) ∈ U ∩ V ↔ x^2 = (M : ℤ) ∧ y = 0 := by
      simp only [U,V,Set.mem_inter_iff,Set.mem_ofPred_eq,hr]
      constructor
      · rintro ⟨⟨h,h'⟩,_,e⟩
        have : y = 0 := by omega
        exact ⟨by simpa [this] using h,this⟩
      rintro ⟨h,rfl⟩
      simp [h]
    split
    · rename_i hs
      obtain ⟨z,hz⟩ := hs
      have hz' : z ≠ 0 := by intro h;rw [h,zero_mul] at hz;omega
      have h : U ∩ V = {(z,0),(-z,0)} := by
        ext ⟨x,y⟩
        rw [mem,hz,← sq,sq_eq_sq_iff_eq_or_eq_neg]
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq,or_and_right]
      rw [h,Set.ncard_pair (by intro e;have := (Prod.mk.inj e).1;omega)]
    rename_i hs
    have h : U ∩ V = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro ⟨x,y⟩ he
      exact hs ⟨x,by rw [← sq];exact ((mem x y).mp he).1.symm⟩
    rw [h,Set.ncard_empty,mul_zero]
  have e := Set.ncard_union_add_ncard_inter U V fu fv
  rw [hall,signed_count R hr M hm hn,hi,hv,hu] at e
  change C.ncard = _
  omega


lemma coord_finite (M : ℕ) :
    {x : ℤ | ∃ y : ℤ, x^2+2*y^2 = M}.Finite := by
  apply (Set.finite_Icc (-(M : ℤ)) M).subset
  rintro x ⟨y,he⟩
  exact Set.mem_Icc.mpr ⟨by nlinarith [sq_nonneg y],by nlinarith [sq_nonneg y]⟩

lemma good_finite (M : ℕ) (d : ℤ) :
    {x : ℤ | |d| ≤ |x| ∧ ∃ y : ℤ, x^2+2*y^2 = M}.Finite :=
  (coord_finite M).subset fun _ h => h.2

/-- Count first coordinates of both signs, with the short forbidden
interval separated from the valid shifts. -/
theorem coordinates (M : ℕ) (d : ℤ) (hm : 0 < M) (ok : ∀ p : ℕ, p.Prime → Odd (M.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) :
    {x : ℤ | |d| ≤ |x| ∧ ∃ y : ℤ, x^2+2*y^2 = M}.ncard + {x : ℤ | |x| < |d| ∧ ∃ y : ℤ, x^2+2*y^2 = M}.ncard =
      (∏ r ∈ ((Finset.range (M+1)).filter (fun p => p.Prime ∧ (p%8 = 1 ∨ p%8 = 3))), (M.factorization r + 1)) + (if IsSquare (M : ℤ) then 1 else 0 : ℕ) := by
  let R := fun m : ℕ => {z : ℤ × ℤ | z.1^2+2*z.2^2 = m}
  have hr : ∀ m x y, (x,y) ∈ R m ↔ x^2+2*y^2 = (m : ℤ) := fun _ _ _ => Iff.rfl
  obtain ⟨x,y,he⟩ := norm_of_factors M ok
  have hn := (Set.ncard_pos (finite_norm R hr M)).mpr ⟨(x,y),he⟩
  rw [← fst_count R hr M hm hn]
  have hd : Disjoint {x : ℤ | |d| ≤ |x| ∧ ∃ y : ℤ, x^2+2*y^2 = M} {x : ℤ | |x| < |d| ∧ ∃ y : ℤ, x^2+2*y^2 = M} :=
    Set.disjoint_left.mpr (fun _ h e => e.1.not_ge h.1)
  rw [← Set.ncard_union_eq hd (good_finite M d) ((coord_finite M).subset fun _ h => h.2)]
  congr 1
  ext z
  exact ⟨fun h => h.elim And.right And.right,fun h =>
    (le_or_gt |d| |z|).imp (fun e => ⟨e,h⟩) (fun e => ⟨e,h⟩)⟩

lemma gap (M : ℕ) (x y z w d : ℤ) (hb : d^4+2*d^2 ≤ M)
    (hx : |x| < |d|) (he : x^2+2*y^2 = M) (hf : z^2+2*w^2 ≤ M) :
    |w| ≤ |y| := by
  have hl := pow_lt_pow_left₀ hx (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs,sq_abs] at hl
  have h : d^2 ≤ 2*|y| := by
    by_contra! h
    have hi := pow_lt_pow_left₀ h (show 0 ≤ 2*|y| by positivity) (by decide : 2 ≠ 0)
    rw [mul_pow,sq_abs,← pow_mul] at hi
    norm_num at hi
    linarith [sq_nonneg d,sq_nonneg y]
  by_contra! h'
  have e := pow_le_pow_left₀ (show 0 ≤ |y|+1 by positivity) (show |y|+1 ≤ |w| by omega) 2
  rw [add_sq,sq_abs,sq_abs] at e
  linarith [sq_nonneg z,sq_nonneg d]

theorem short_interval (M : ℕ) (d : ℤ) (hb : d^4+2*d^2 ≤ M) :
    {x : ℤ | |x| < |d| ∧ ∃ y : ℤ, x^2+2*y^2 = M}.ncard ≤ 2 := by
  let A := {x : ℤ | |x| < |d| ∧ ∃ y : ℤ, x^2+2*y^2 = M}
  by_cases h : A.Nonempty
  · obtain ⟨x,hx,y,he⟩ := h
    have sub : A ⊆ {x,-x} := by
      rintro z ⟨hz,w,hf⟩
      have e := le_antisymm (gap M x y z w d hb hx he hf.le) (gap M z w x y d hb hz hf he.le)
      have hs := congrArg (fun a : ℤ => a^2) e
      simp only [sq_abs] at hs
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (show z^2 = x^2 by linarith)
    apply le_trans (Set.ncard_le_ncard sub (by simp))
    by_cases h0 : x = -x
    · have : x = 0 := by omega
      simp [this]
    exact (Set.ncard_pair h0).le
  change A.ncard ≤ 2
  rw [Set.not_nonempty_iff_eq_empty.mp h,Set.ncard_empty]
  decide


lemma short_formula (M : ℕ) (d : ℤ) (hb : d^4+2*d^2 ≤ M) :
    let r := (M : ℤ) - 2*((M/2).sqrt : ℤ)^2
    {x : ℤ | |x| < |d| ∧ ∃ y : ℤ, x^2+2*y^2 = M}.ncard =
      (if r < d^2 ∧ IsSquare r then (if r = 0 then 1 else 2) else 0 : ℕ) := by
  let k := (M/2).sqrt
  let r := (M : ℤ)-2*(k : ℤ)^2
  change _ = (if r < d^2 ∧ IsSquare r then (if r = 0 then 1 else 2) else 0 : ℕ)
  have he : {x : ℤ | |x| < |d| ∧ ∃ y : ℤ, x^2+2*y^2 = M} = {x : ℤ | r < d^2 ∧ x^2 = r} := by
    ext x
    constructor
    · rintro ⟨hx,y,hy⟩
      have hl : 2*(k : ℤ)^2 ≤ M := by
        have : k^2 ≤ M/2 := Nat.le_sqrt'.mp le_rfl
        exact_mod_cast (show 2*k^2 ≤ M by omega)
      have h₁ := gap M x y 0 k d hb hx hy (by linarith)
      have h₂ : y.natAbs ≤ k := by
        apply Nat.le_sqrt'.mpr
        have : 2*y.natAbs^2 ≤ M := by
          zify
          rw [sq_abs]
          nlinarith [sq_nonneg x]
        omega
      have h₃ : |y| = k := by
        rw [abs_of_nonneg (Int.natCast_nonneg k)] at h₁
        exact le_antisymm (by rw [← Int.natCast_natAbs];exact_mod_cast h₂) h₁
      have hs := pow_lt_pow_left₀ hx (abs_nonneg _) (by decide : 2 ≠ 0)
      rw [sq_abs,sq_abs] at hs
      have hv : y^2 = (k : ℤ)^2 := by rw [← h₃,sq_abs]
      change r < d^2 ∧ x^2 = r
      unfold r
      constructor <;> linarith
    rintro ⟨h,e⟩
    refine ⟨?_,k,by unfold r at e;linarith⟩
    by_contra! hn
    have hu := pow_le_pow_left₀ (abs_nonneg _) hn 2
    rw [sq_abs,sq_abs] at hu
    linarith
  rw [he]
  split
  · rename_i h
    obtain ⟨hl,x,hx⟩ := h
    rw [← sq] at hx
    have e : {z : ℤ | r < d^2 ∧ z^2 = r} = {x,-x} := by
      ext z
      rw [hx] at hl
      simp only [Set.mem_ofPred_eq,hl,true_and,hx,sq_eq_sq_iff_eq_or_eq_neg,
        Set.mem_insert_iff,Set.mem_singleton_iff]
    rw [e]
    split
    · rename_i hz
      have : x = 0 := by nlinarith
      simp [this]
    rename_i hn
    exact Set.ncard_pair (by
      intro h
      have : x = 0 := by omega
      rw [this] at hx
      norm_num at hx
      contradiction)
  rename_i hn
  have hh : {z : ℤ | r < d^2 ∧ z^2 = r} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro z ⟨hl,hz⟩
    exact hn ⟨hl,z,by rw [← sq];exact hz.symm⟩
  rw [hh,Set.ncard_empty]

lemma excluded (M : ℕ) (d : ℤ) :
    {x : ℤ | |x| < |d| ∧ ∃ y : ℤ, x^2+2*y^2 = M} = {x : ℤ | |x| < |d| ∧ IsSquare (2*((M : ℤ)-x^2))} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx,y,hy⟩
    exact ⟨hx,2*y,by linarith⟩
  rintro ⟨hx,y,hy⟩
  have hd : (2 : ℤ) ∣ y^2 := by rw [sq,← hy]; exact dvd_mul_right _ _
  obtain ⟨w,hw⟩ := (show Prime (2 : ℤ) by norm_num).dvd_of_dvd_pow hd
  rw [hw] at hy
  exact ⟨hx,w,by linarith⟩


lemma realize (M : ℕ) (d : ℤ) (h : 0 < {x : ℤ | |d| ≤ |x| ∧ ∃ y : ℤ, x^2+2*y^2 = M}.ncard) :
    ∃ (s : ℤ) (w : ℕ), |d| ≤ s ∧ s^2+2*(w : ℤ)^2 = M := by
  obtain ⟨x,hx,y,he⟩ := (Set.ncard_pos (good_finite M d)).mp h
  exact ⟨|x|,y.natAbs,hx,by rw [Int.natCast_natAbs,sq_abs,sq_abs];exact he⟩

lemma norm_test (M : ℕ) (s : ℤ) (w : ℕ) (he : s^2+2*(w : ℤ)^2 = M) :
    ∀ p : ℕ, p.Prime → Odd (M.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3 := (norm_iff M).mp ⟨s,w,he⟩

theorem admissible (M : ℕ) (d : ℤ) (hm : 0 < M) :
    (∃ (s : ℤ) (w : ℕ), |d| ≤ s ∧ s^2+2*(w : ℤ)^2 = M) ↔
    (∀ p : ℕ, p.Prime → Odd (M.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) ∧
      {x : ℤ | |x| < |d| ∧ IsSquare (2*((M : ℤ)-x^2))}.ncard < (∏ r ∈ ((Finset.range (M+1)).filter (fun p => p.Prime ∧ (p%8 = 1 ∨ p%8 = 3))), (M.factorization r + 1)) + (if IsSquare (M : ℤ) then 1 else 0 : ℕ) := by
  constructor
  · rintro ⟨s,w,hb,he⟩
    have ok := norm_test M s w he
    refine ⟨ok,?_⟩
    rw [← excluded,← coordinates M d hm ok]
    have hh : 0 < {x : ℤ | |d| ≤ |x| ∧ ∃ y : ℤ, x^2+2*y^2 = M}.ncard :=
      (Set.ncard_pos (good_finite M d)).mpr ⟨s,hb.trans (le_abs_self _),w,he⟩
    omega
  rintro ⟨ok,h⟩
  rw [← excluded,← coordinates M d hm ok] at h
  exact realize M d (by omega)

lemma singleton_iff (M : ℕ) (s d : ℤ) (w : ℕ) (hd : d ≠ 0)
    (hb : |d| ≤ s) (he : s^2+2*(w : ℤ)^2 = M) :
    {x : ℤ | |d| ≤ |x| ∧ ∃ y : ℤ, x^2+2*y^2 = M}.ncard = 2 ↔
    ∀ (z : ℤ) (v : ℕ), |d| ≤ z → z^2+2*(v : ℤ)^2 = M → z = s := by
  let G := {x : ℤ | |d| ≤ |x| ∧ ∃ y : ℤ, x^2+2*y^2 = M}
  have hs : 0 < s := lt_of_lt_of_le (abs_pos.mpr hd) hb
  have hne : s ≠ -s := by omega
  have sub : ({s,-s} : Set ℤ) ⊆ G := by
    intro x h
    rcases (show x = s ∨ x = -s from h) with rfl|rfl
    · exact ⟨hb.trans (le_abs_self _),w,he⟩
    exact ⟨by rw [abs_neg];exact hb.trans (le_abs_self _),w,by rwa [neg_sq]⟩
  constructor
  · intro h z v hz hv
    have e := Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_pair hne];exact h.le) (good_finite M d)
    have h' : z = s ∨ z = -s := (show z ∈ ({s,-s} : Set ℤ) by
      rw [e]; exact ⟨hz.trans (le_abs_self _),v,hv⟩)
    have := abs_nonneg d
    omega
  intro h
  have e : G = {s,-s} := by
    apply Set.Subset.antisymm _ sub
    rintro z ⟨hz,v,hv⟩
    have eq := h |z| v.natAbs hz (by rw [Int.natCast_natAbs,sq_abs,sq_abs];exact hv)
    change z = s ∨ z = -s
    rcases le_total 0 z with h'|h'
    · rw [abs_of_nonneg h'] at eq
      exact Or.inl eq
    rw [abs_of_nonpos h'] at eq
    omega
  change G.ncard = 2
  rw [e,Set.ncard_pair hne]


/-- Far from the fourth power there is a single square-root test for
the forbidden interval. The split-prime product is at most four. -/
def H1 : Prop :=
  ∀ (n t M : ℕ) (d : ℤ), 10000 < n → ¬ 16 ∣ n →
    d ≠ 0 → IsSquare (121*(t : ℤ)^2 + 48*d) →
    ¬ IsSquare (121*(t : ℤ)^2 - 48*d) →
    2*(n : ℤ) = 2*(t : ℤ)^4 + d^2 + M → d^2 ≤ (M : ℤ) →
    (∀ u : ℕ, u^4 ≤ n → ¬ (∀ p : ℕ, p.Prime → Odd ((n-u^4).factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3)) →
    (∀ p : ℕ, p.Prime → Odd (M.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) →
    d^4+2*d^2 ≤ M →
    (∏ r ∈ ((Finset.range (M+1)).filter (fun p => p.Prime ∧ (p%8 = 1 ∨ p%8 = 3))), (M.factorization r + 1)) ≤ 4 →
    (let r := (M : ℤ) - 2*((M/2).sqrt : ℤ)^2
     (∏ r ∈ ((Finset.range (M+1)).filter (fun p => p.Prime ∧ (p%8 = 1 ∨ p%8 = 3))), (M.factorization r + 1)) +
       (if IsSquare (M : ℤ) then 1 else 0 : ℕ) = (if r < d^2 ∧ IsSquare r then (if r = 0 then 1 else 2) else 0 : ℕ) + 2) →
    ∃ (i L : ℕ) (b e : ℤ), e ≠ 0 ∧ (i ≠ t ∨ e ≠ d) ∧
      (2*e = b*(6*b+11*(i : ℤ)) ∨ e = (3*b+2*i)*(4*b-i)) ∧
      0 < L ∧ 2*(n : ℤ) = 2*(i : ℤ)^4 + e^2 + L ∧
      (∀ p : ℕ, p.Prime → Odd (L.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) ∧
      {x : ℤ | |x| < |e| ∧ IsSquare (2*((L : ℤ)-x^2))}.ncard <
        (∏ r ∈ ((Finset.range (L+1)).filter (fun p => p.Prime ∧ (p%8 = 1 ∨ p%8 = 3))), (L.factorization r + 1)) +
        (if IsSquare (L : ℤ) then 1 else 0 : ℕ)

/-- In the complementary range count only the short interval |x| < |d|. -/
def H2 : Prop :=
  ∀ (n t M : ℕ) (d : ℤ), 10000 < n → ¬ 16 ∣ n →
    d ≠ 0 → IsSquare (121*(t : ℤ)^2 + 48*d) →
    ¬ IsSquare (121*(t : ℤ)^2 - 48*d) →
    2*(n : ℤ) = 2*(t : ℤ)^4 + d^2 + M → d^2 ≤ (M : ℤ) →
    (∀ u : ℕ, u^4 ≤ n → ¬ (∀ p : ℕ, p.Prime → Odd ((n-u^4).factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3)) →
    (∀ p : ℕ, p.Prime → Odd (M.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) →
    (M : ℤ) < d^4+2*d^2 →
    (∏ r ∈ ((Finset.range (M+1)).filter (fun p => p.Prime ∧ (p%8 = 1 ∨ p%8 = 3))), (M.factorization r + 1)) +
      (if IsSquare (M : ℤ) then 1 else 0 : ℕ) =
      {x : ℤ | |x| < |d| ∧ IsSquare (2*((M : ℤ)-x^2))}.ncard + 2 →
    ∃ (i L : ℕ) (b e : ℤ), e ≠ 0 ∧ (i ≠ t ∨ e ≠ d) ∧
      (2*e = b*(6*b+11*(i : ℤ)) ∨ e = (3*b+2*i)*(4*b-i)) ∧
      0 < L ∧ 2*(n : ℤ) = 2*(i : ℤ)^4 + e^2 + L ∧
      (∀ p : ℕ, p.Prime → Odd (L.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) ∧
      {x : ℤ | |x| < |e| ∧ IsSquare (2*((L : ℤ)-x^2))}.ncard <
        (∏ r ∈ ((Finset.range (L+1)).filter (fun p => p.Prime ∧ (p%8 = 1 ∨ p%8 = 3))), (L.factorization r + 1)) +
        (if IsSquare (L : ℤ) then 1 else 0 : ℕ)

lemma convert_shift (n t : ℕ) (s d : ℤ) (h : ∃ (i L : ℕ) (b e : ℤ), e ≠ 0 ∧ (i ≠ t ∨ e ≠ d) ∧
      (2*e = b*(6*b+11*(i : ℤ)) ∨ e = (3*b+2*i)*(4*b-i)) ∧
      0 < L ∧ 2*(n : ℤ) = 2*(i : ℤ)^4 + e^2 + L ∧
      (∀ p : ℕ, p.Prime → Odd (L.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) ∧
      {x : ℤ | |x| < |e| ∧ IsSquare (2*((L : ℤ)-x^2))}.ncard <
        (∏ r ∈ ((Finset.range (L+1)).filter (fun p => p.Prime ∧ (p%8 = 1 ∨ p%8 = 3))), (L.factorization r + 1)) +
        (if IsSquare (L : ℤ) then 1 else 0 : ℕ)) :
    ∃ (i j : ℕ) (s' d' : ℤ), |d'| ≤ s' ∧ IsSquare (121*(i : ℤ)^2 + 48*d') ∧
      2*(n : ℤ) = 2*(i : ℤ)^4 + d'^2 + s'^2 + 2*(j : ℤ)^2 ∧
      (i ≠ t ∨ d' ≠ d ∨ s' ≠ s) := by
  obtain ⟨i,L,b,e,_,hne,hb,hl,he,ok,ht⟩ := h
  obtain ⟨u,j,hu,hj⟩ := (admissible L e hl).mpr ⟨ok,ht⟩
  exact ⟨i,j,u,e,hu,(shifts i e).mpr ⟨b,hb⟩,by linarith,
    hne.imp_right (fun hn => Or.inl hn)⟩

lemma resid (s d : ℤ) (w : ℕ) (hd : d ≠ 0) (hb : |d| ≤ s) :
    ∃ M : ℕ, 0 < M ∧ d^2 ≤ (M : ℤ) ∧ s^2+2*(w : ℤ)^2 = M := by
  refine ⟨(s^2+2*(w : ℤ)^2).toNat,?_⟩
  have hl := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hl
  have he : 0 < s^2+2*(w : ℤ)^2 := by nlinarith [sq_pos_of_ne_zero hd,sq_nonneg (w : ℤ)]
  exact ⟨by omega,by rw [Int.toNat_of_nonneg he.le]; nlinarith,
    (Int.toNat_of_nonneg he.le).symm⟩

theorem main : H1 → H2 → OMA.R_oeis_a282014_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n t w s d hn h16 hb hd hq hs he
  by_contra fail
  have nodiag : ∀ u : ℕ, u^4 ≤ n → ¬ (∀ p : ℕ, p.Prime → Odd ((n-u^4).factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) := by
    intro u hu ok
    obtain ⟨x,y,h⟩ := norm_of_factors (n-u^4) ok
    rw [Nat.cast_sub hu] at h
    push_cast at h
    apply fail
    exact ⟨u,x.natAbs,2*|y|,0,by rw [abs_zero];positivity,⟨11*(u : ℤ),by ring⟩,
      by rw [Int.natCast_natAbs,sq_abs,mul_pow,sq_abs];linarith,Or.inr (Or.inl (Ne.symm hd))⟩
  obtain ⟨M,hm,hl,hw⟩ := resid s d w hd hb
  have eq : 2*(n : ℤ) = 2*(t : ℤ)^4 + d^2 + M := by linarith
  have ok := norm_test M s w hw
  have cnt := coordinates M d hm ok
  have one : {x : ℤ | |d| ≤ |x| ∧ ∃ y : ℤ, x^2+2*y^2 = M}.ncard = 2 := by
    apply (singleton_iff M s d w hd hb hw).mpr
    intro z v hz hv
    by_contra hne
    exact fail ⟨t,v,z,d,hz,hq,by linarith,Or.inr (Or.inr hne)⟩
  rw [one] at cnt
  apply fail
  apply convert_shift n t s d
  rcases le_or_gt (d^4+2*d^2) (M : ℤ) with h|h
  · have bound := short_interval M d h
    apply h₁ n t M d hn h16 hd hq hs eq hl nodiag ok h
    · omega
    rw [← cnt,short_formula M d h]
    exact add_comm _ _
  apply h₂ n t M d hn h16 hd hq hs eq hl nodiag ok h
  rw [← cnt,excluded,add_comm 2]


lemma other (tail : OMA.R_oeis_a282014_R1_H2_R1_H2_R1.H2) (n t M : ℕ) (d : ℤ)
    (hn : 10000 < n) (h16 : ¬ 16 ∣ n) (hd : d ≠ 0)
    (hq : IsSquare (121*(t : ℤ)^2 + 48*d))
    (hs : ¬ IsSquare (121*(t : ℤ)^2 - 48*d))
    (he : 2*(n : ℤ) = 2*(t : ℤ)^4 + d^2 + M)
    (nodiag : ∀ u : ℕ, u^4 ≤ n → ¬ (∀ p : ℕ, p.Prime → Odd ((n-u^4).factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3))
    (one : {x : ℤ | |d| ≤ |x| ∧ ∃ y : ℤ, x^2+2*y^2 = M}.ncard = 2) :
    ∃ (i L : ℕ) (b e : ℤ), e ≠ 0 ∧ (i ≠ t ∨ e ≠ d) ∧
      (2*e = b*(6*b+11*(i : ℤ)) ∨ e = (3*b+2*i)*(4*b-i)) ∧
      0 < L ∧ 2*(n : ℤ) = 2*(i : ℤ)^4 + e^2 + L ∧
      (∀ p : ℕ, p.Prime → Odd (L.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) ∧
      {x : ℤ | |x| < |e| ∧ IsSquare (2*((L : ℤ)-x^2))}.ncard <
        (∏ r ∈ ((Finset.range (L+1)).filter (fun p => p.Prime ∧ (p%8 = 1 ∨ p%8 = 3))), (L.factorization r + 1)) +
        (if IsSquare (L : ℤ) then 1 else 0 : ℕ) := by
  obtain ⟨s,w,hb,hw⟩ := realize M d (by rw [one];decide)
  obtain ⟨i,j,u,e,hu,hq',eq,hne⟩ := tail n t w s d hn h16 hb hd hq hs (by linarith)
  have hz : e ≠ 0 := by
    intro hz
    obtain ⟨y,z,hp,_,hd'⟩ := OMA.R_oeis_a282014_R1_H2_R1_H2_R1.lift_norm hu hq' eq
    have hy : y = z := by omega
    subst z
    have h : i^4+(j^2+2*y^2) = n := by have := hp.2.2;linarith
    apply nodiag i (by omega)
    apply (norm_iff _).mp
    refine ⟨j,y,?_⟩
    rw [show n-i^4 = j^2+2*y^2 by omega]
    push_cast
    rfl
  have diff : i ≠ t ∨ e ≠ d := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := h
    have := (singleton_iff M s e w hd hb hw).mp one u j hu (by linarith)
    omega
  obtain ⟨L,hl,_,hv⟩ := resid u e j hz hu
  obtain ⟨b,hb'⟩ := (shifts i e).mp hq'
  exact ⟨i,L,b,e,hz,diff,hb',hl,by linarith,(admissible L e hl).mp ⟨u,j,hu,hv⟩⟩

/-- The arithmetic searches are also implied by the parent step. -/
theorem converse (tail : OMA.R_oeis_a282014_R1_H2_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n t M d hn h16 hd hq hs he hl nodiag ok hb _ h
    have hm : 0 < M := by
      have : 0 < (M : ℤ) := lt_of_lt_of_le (sq_pos_of_ne_zero hd) hl
      omega
    apply other tail n t M d hn h16 hd hq hs he nodiag
    have cnt := coordinates M d hm ok
    rw [short_formula M d hb] at cnt
    dsimp only at cnt h
    omega
  intro n t M d hn h16 hd hq hs he hl nodiag ok _ h
  have hm : 0 < M := by
    have : 0 < (M : ℤ) := lt_of_lt_of_le (sq_pos_of_ne_zero hd) hl
    omega
  apply other tail n t M d hn h16 hd hq hs he nodiag
  have cnt := coordinates M d hm ok
  rw [excluded] at cnt
  omega

end OMA.R_oeis_a282014_R1_H2_R1_H2_R1_H2_R1
