import OMAReductions.R_oeis_a282014_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A282014
-- Credit: @kumagi, extending #382616 and adapting the norm lemmas of #382731.

/-!
# When is the diagonal unique in A282014?

For a fixed fourth power, a diagonal representation is unique precisely
when the remaining positive norm contains no product of two split primes
(counting multiplicity). The two conjugate products prove the obstruction.
For the converse we descend at two and at every inert prime.
-/

namespace OMA.R_oeis_a282014_R1_H2_R1_H2_R1_H1_R1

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

lemma prime_unique (p x y b c : ℕ) (hp : p.Prime) (h2 : p ≠ 2)
    (eq : b^2+2*c^2 = p) (eq' : x^2+2*y^2 = p) : b = x := by
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have h5 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have h' : p ∣ 2 := by exact_mod_cast h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
  zify at eq eq'
  have h : 2*((b : ℤ)*y-x*(c : ℤ))*(b*y+x*c) = p*((b : ℤ)^2-x^2) := by
    linear_combination (b : ℤ)^2*eq' - (x : ℤ)^2*eq
  have hdiv : (p : ℤ) ∣ 2*(((b : ℤ)*y-x*(c : ℤ))*(b*y+x*c)) := by
    rw [← mul_assoc,h]
    exact dvd_mul_right _ _
  have ht : (b : ℤ)*y+x*(c : ℤ) < p := by
    have hpos : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    have hsq : 2*((b : ℤ)*y+x*(c : ℤ))^2 + (b*x-2*(y : ℤ)*c)^2 = (p : ℤ)^2 := by
      rw [sq (p : ℤ),← eq]
      conv_rhs => rhs; rw [eq,← eq']
      ring
    by_contra! hh
    nlinarith [sq_nonneg ((b : ℤ)*x-2*y*c)]
  have hz : ((b : ℤ)*y-x*(c : ℤ))*(b*y+x*c) = 0 := by
    have h₁ : 0 ≤ (b : ℤ)*y := by positivity
    have h₂ : 0 ≤ (x : ℤ)*c := by positivity
    rcases hp'.dvd_or_dvd ((hp'.dvd_or_dvd hdiv).resolve_left h5) with hd|hd
    · exact mul_eq_zero_of_left (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)) _
    · exact mul_eq_zero_of_right _ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))
  rw [mul_assoc,hz,mul_zero] at h
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hp'.ne_zero)
  exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by exact_mod_cast hb)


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


lemma other_prime (M : ℕ) (hm : M ≠ 1) (hn : ¬ M.Prime)
    (h : ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p%8 = 1 ∨ p%8 = 3) ∧
      (q%8 = 1 ∨ q%8 = 3) ∧ p*q ∣ M)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ M ∧ ¬ (p%8 = 1 ∨ p%8 = 3) := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hm
  by_cases hf : p%8 = 1 ∨ p%8 = 3
  · obtain ⟨k,rfl⟩ := hd
    have hk : k ≠ 1 := by intro e; rw [e,mul_one] at hn; contradiction
    obtain ⟨q,hq,hkq⟩ := Nat.exists_prime_and_dvd hk
    exact ⟨q,hq,dvd_mul_of_dvd_right hkq _,fun e =>
      h ⟨p,q,hp,hq,hf,e,mul_dvd_mul_left p hkq⟩⟩
  exact ⟨p,hp,hd,hf⟩

lemma unique (M : ℕ) (hm : 0 < M)
    (h : ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p%8 = 1 ∨ p%8 = 3) ∧
      (q%8 = 1 ∨ q%8 = 3) ∧ p*q ∣ M))
    (a b c d : ℕ) (he : a^2+2*b^2 = M) (hf : c^2+2*d^2 = M) : a = c ∧ b = d := by
  induction M using Nat.strong_induction_on generalizing a b c d with
  | h M ih =>
    by_cases hsmall : M ≤ 2
    · have hb : b ≤ 1 := by nlinarith
      have hd : d ≤ 1 := by nlinarith
      have ha : a ≤ 1 := by nlinarith
      have hc : c ≤ 1 := by nlinarith
      have lin (z : ℕ) (hz : z ≤ 1) : z^2 = z := by interval_cases z <;> decide
      rw [lin a ha,lin b hb] at he
      rw [lin c hc,lin d hd] at hf
      omega
    by_cases hp : M.Prime
    · have ha := prime_unique M c d a b hp (by omega) he hf
      exact ⟨ha, (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by rw [ha] at he; omega)⟩
    obtain ⟨p,pp,hd,hi⟩ := other_prime M (by omega) hp h
    have sub (k u : ℕ) (hu : 1 < u) (hk : M = u*k) :
        ∀ a b c d : ℕ, a^2+2*b^2 = k → c^2+2*d^2 = k → a = c ∧ b = d := by
      have hk' : 0 < k := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hk; omega)
      apply ih k (by rw [hk];exact lt_mul_of_one_lt_left hk' hu) hk'
      rintro ⟨r,s,hr,hs,hr',hs',hdv⟩
      exact h ⟨r,s,hr,hs,hr',hs',by rw [hk];exact dvd_mul_of_dvd_right hdv _⟩
    have hd1 : p ∣ a^2+2*b^2 := by rwa [he]
    have hd2 : p ∣ c^2+2*d^2 := by rwa [hf]
    by_cases p2 : p = 2
    · subst p
      obtain ⟨x,rfl⟩ := pp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_right 2 (b^2))).mp hd1)
      obtain ⟨y,rfl⟩ := pp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_right 2 (d^2))).mp hd2)
      obtain ⟨e,f⟩ := sub (b^2+2*x^2) 2 (by decide) (by linarith) b x d y rfl (by linarith)
      exact ⟨by rw [f],e⟩
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := inert p a b pp p2 hi hd1
    obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := inert p c d pp p2 hi hd2
    have hh : x^2+2*y^2 = u^2+2*v^2 := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < p^2 by have := pp.pos; positivity)
      linarith
    obtain ⟨e,f⟩ := sub (x^2+2*y^2) (p^2) (by nlinarith [pp.two_le]) (by linarith) x y u v rfl hh.symm
    exact ⟨by rw [e],by rw [f]⟩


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

/-- Multiplying by a split prime always permits an off-axis representative. -/
lemma off_axis (p K : ℕ) (hp : p.Prime) (hs : p%8 = 1 ∨ p%8 = 3)
    (hk : 0 < K) (h : ∀ p : ℕ, p.Prime → Odd (K.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) :
    ∃ x y : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ x^2+2*y^2 = (p : ℤ)*K := by
  obtain ⟨a,b,ha,hb,he⟩ := positive_prime p hp hs
  obtain ⟨u,v,hu⟩ := norm_of_factors K h
  have hv := natural K u v hu
  let c := u.natAbs
  let d := v.natAbs
  change c^2+2*d^2 = K at hv
  have hcd : 0 < c ∨ 0 < d := by
    by_contra! h'
    obtain ⟨h₁,h₂⟩ := h'
    have : c = 0 := by omega
    have : d = 0 := by omega
    nlinarith
  have hne : a^2 ≠ 2*b^2 := by omega
  zify at he hv ha hb hcd hne
  have h₁ : 0 < (a : ℤ)*c + 2*b*d := by rcases hcd with h|h <;> positivity
  have h₂ : 0 < (a : ℤ)*d + b*c := by rcases hcd with h|h <;> positivity
  by_cases hn : (a : ℤ)*d - b*c = 0
  · refine ⟨a*(c : ℤ)-2*b*d,a*(d : ℤ)+b*c,?_,h₂.ne',by rw [← he,← hv];ring⟩
    intro hz
    apply hne
    have hpos : 0 < (c : ℤ) := by
      rcases hcd with e|e
      · exact e
      by_contra! h'
      nlinarith
    apply mul_right_cancel₀ hpos.ne'
    linear_combination (a : ℤ)*hz + 2*(b : ℤ)*hn
  exact ⟨a*(c : ℤ)+2*b*d,a*(d : ℤ)-b*c,h₁.ne',hn,by rw [← he,← hv];ring⟩

/-- The primes in a pair may coincide. -/
theorem many (M : ℕ) (hm : 0 < M) (ok : ∀ p : ℕ, p.Prime → Odd (M.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3)
    (pair : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p%8 = 1 ∨ p%8 = 3) ∧
      (q%8 = 1 ∨ q%8 = 3) ∧ p*q ∣ M) :
    ∃ a b c d : ℕ, a^2+2*b^2 = M ∧ c^2+2*d^2 = M ∧ b ≠ d := by
  obtain ⟨p,q,hp,hq,sp,sq',k,rfl⟩ := pair
  rw [mul_assoc] at ok
  have hk : 0 < k := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at hm;omega)
  have qk := remove_split p (q*k) hp sp (Nat.mul_pos hq.pos hk) ok
  obtain ⟨u,v,hu,hv,he⟩ := off_axis q k hq sq' hk (remove_split q k hq sq' hk qk)
  obtain ⟨x,y,hx,hy,hf⟩ := positive_prime p hp sp
  zify at hf hx hy
  have h₁ : ((x : ℤ)*u-2*y*v)^2 + 2*(x*v+y*u)^2 = ↑(p*q*k) := by
    push_cast
    rw [mul_assoc (p : ℤ),← hf,← he]
    ring
  have h₂ : ((x : ℤ)*u+2*y*v)^2 + 2*(x*v-y*u)^2 = ↑(p*q*k) := by
    push_cast
    rw [mul_assoc (p : ℤ),← hf,← he]
    ring
  refine ⟨_,_,_,_,natural _ _ _ h₁,natural _ _ _ h₂,?_⟩
  intro h
  have hs := congrArg (fun n : ℕ => (n : ℤ)^2) h
  simp only [Int.natCast_natAbs,sq_abs] at hs
  have hn : 4*(x : ℤ)*v*y*u ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hx.ne') hv) hy.ne') hu
  apply hn
  linarith


lemma no_split (M : ℕ) (hm : 0 < M) (ok : ∀ p : ℕ, p.Prime → Odd (M.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3)
    (hn : ¬ (∃ p : ℕ, p.Prime ∧ (p%8 = 1 ∨ p%8 = 3) ∧ p ∣ M)) :
    ∃ g : ℕ, M = g^2 ∨ M = 2*g^2 := by
  obtain ⟨m,g,h₁,h₂,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hm
  have small (r : ℕ) (hp : r.Prime) (hd : r ∣ m) : r = 2 := by
    have ho : Odd (M.factorization r) := by
      rw [← he,Nat.factorization_mul (by positivity) h₁.ne',Nat.factorization_pow,Finsupp.add_apply,
        Finsupp.smul_apply,Nat.factorization_eq_one_of_squarefree hs hp hd,smul_eq_mul]
      exact ⟨_,rfl⟩
    exact (ok r hp ho).resolve_right fun e => hn ⟨r,hp,e,by rw [← he]; exact dvd_mul_of_dvd_right hd _⟩
  refine ⟨g,?_⟩
  by_cases e : m = 1
  · exact Or.inl (by rw [← he,e,mul_one])
  obtain ⟨r,hp,hd⟩ := Nat.exists_prime_and_dvd e
  have ht := small r hp hd
  subst r
  obtain ⟨k,hk⟩ := hd
  have hk' : k = 1 := by
    by_contra ha
    obtain ⟨p,hp,hpk⟩ := Nat.exists_prime_and_dvd ha
    have := small p hp (by rw [hk]; exact dvd_mul_of_dvd_right hpk _)
    subst p
    apply Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
    rw [hk]
    exact mul_dvd_mul_left _ hpk
  right
  rw [← he,hk,hk',mul_one,mul_comm]

theorem shape (M : ℕ) (hm : 0 < M) (ok : ∀ p : ℕ, p.Prime → Odd (M.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3)
    (hn : ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p%8 = 1 ∨ p%8 = 3) ∧
      (q%8 = 1 ∨ q%8 = 3) ∧ p*q ∣ M)) :
    (∃ g : ℕ, M = g^2 ∨ M = 2*g^2) ∨
    ∃ p g : ℕ, p.Prime ∧ (p%8 = 1 ∨ p%8 = 3) ∧ ¬ p ∣ g ∧
      (M = p*g^2 ∨ M = 2*p*g^2) := by
  by_cases h : ∃ p : ℕ, p.Prime ∧ (p%8 = 1 ∨ p%8 = 3) ∧ p ∣ M
  · obtain ⟨p,hp,sp,k,rfl⟩ := h
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro ha;rw [ha,mul_zero] at hm;omega)
    have free : ¬ (∃ p : ℕ, p.Prime ∧ (p%8 = 1 ∨ p%8 = 3) ∧ p ∣ k) := by
      rintro ⟨q,hq,sq',hd⟩
      exact hn ⟨p,q,hp,hq,sp,sq',mul_dvd_mul_left _ hd⟩
    obtain ⟨g,hg⟩ := no_split k hk (remove_split p k hp sp hk ok) free
    right
    refine ⟨p,g,hp,sp,?_,?_⟩
    · intro hd
      have hd' := dvd_pow hd (by decide : 2 ≠ 0)
      apply free
      refine ⟨p,hp,sp,?_⟩
      rcases hg with rfl|rfl
      · exact hd'
      exact dvd_mul_of_dvd_right hd' _
    rcases hg with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr (by ring)
  exact Or.inl (no_split M hm ok h)


/-- Parametrizing the two root classes eliminates the original square
condition. A single inequality accounts for both signs of the difference. -/
lemma shift_iff (n : ℕ) :
    (∃ (i j : ℕ) (s d : ℤ), d ≠ 0 ∧ |d| ≤ s ∧ IsSquare (121*(i : ℤ)^2 + 48*d) ∧
      2*(n : ℤ) = 2*(i : ℤ)^4 + d^2 + s^2 + 2*(j : ℤ)^2) ↔
    ∃ (i j : ℕ) (b d : ℤ), d ≠ 0 ∧
      (2*d = b*(6*b+11*(i : ℤ)) ∨ d = (3*b+2*i)*(4*b-i)) ∧
      (i : ℤ)^4 + (j : ℤ)^2 + d^2 ≤ n ∧
      IsSquare (2*(n : ℤ) - 2*(i : ℤ)^4 - d^2 - 2*(j : ℤ)^2) := by
  constructor
  · rintro ⟨i,j,s,d,hd,hb,hq,he⟩
    obtain ⟨b,h⟩ := (shifts i d).mp hq
    have hs := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hs
    exact ⟨i,j,b,d,hd,h,by linarith,s,by linarith⟩
  rintro ⟨i,j,b,d,hd,h,hl,s,he⟩
  refine ⟨i,j,|s|,d,hd,?_,(shifts i d).mpr ⟨b,h⟩,?_⟩
  · by_contra! hn
    have := pow_lt_pow_left₀ hn (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs,sq_abs] at this
    linarith
  rw [sq_abs]
  linarith

lemma repair (n c t : ℕ) (d : ℤ) (hd : d ≠ 0)
    (hc : (c : ℤ) = 2*(t : ℤ)^4+d^2) (hq : IsSquare (121*(t : ℤ)^2+48*d))
    (h : ∃ x y : ℤ, x^2+2*y^2 = 2*(n : ℤ)-c)
    (small : ∀ s : ℕ, s < d.natAbs → (c+s^2)%2 = 0 →
      ∃ (u : ℕ) (e r : ℤ), e ≠ 0 ∧ |e| ≤ r ∧ IsSquare (121*(u : ℤ)^2 + 48*e) ∧
        2*(u : ℤ)^4 + e^2 + r^2 = c+(s : ℤ)^2) :
    ∃ (i j : ℕ) (s d : ℤ), d ≠ 0 ∧ |d| ≤ s ∧ IsSquare (121*(i : ℤ)^2 + 48*d) ∧
      2*(n : ℤ) = 2*(i : ℤ)^4 + d^2 + s^2 + 2*(j : ℤ)^2 := by
  obtain ⟨x,y,he⟩ := h
  let s := x.natAbs
  let j := y.natAbs
  have hv : 2*(n : ℤ) = c+(s : ℤ)^2+2*(j : ℤ)^2 := by
    unfold s j
    rw [Int.natCast_natAbs,Int.natCast_natAbs,sq_abs,sq_abs]
    linarith
  by_cases hs : s < d.natAbs
  · have eq : 2*n = c+s^2+2*j^2 := by exact_mod_cast hv
    obtain ⟨u,e,r,hne,hr,hq',h⟩ := small s hs (by omega)
    exact ⟨u,j,r,e,hne,hr,hq',by linarith⟩
  have hh : (d.natAbs : ℤ) ≤ s := by exact_mod_cast le_of_not_gt hs
  rw [Int.natCast_natAbs] at hh
  exact ⟨t,j,s,d,hd,hh,hq,by linarith⟩

/-- Three tests forcing a nondiagonal point. The 228 test may require
replacing the difference 14 if the first coordinate is too small. -/
lemma three (n c : ℕ) (hc : c = 3 ∨ c = 9 ∨ c = 228)
    (h : ∃ x y : ℤ, x^2+2*y^2 = 2*(n : ℤ)-c) :
    ∃ (i j : ℕ) (s d : ℤ), d ≠ 0 ∧ |d| ≤ s ∧ IsSquare (121*(i : ℤ)^2 + 48*d) ∧
      2*(n : ℤ) = 2*(i : ℤ)^4 + d^2 + s^2 + 2*(j : ℤ)^2 := by
  rcases hc with rfl|rfl|rfl
  · apply repair n 3 1 1 (by decide) (by norm_num) ⟨13,by norm_num⟩ h
    intro s hs he
    change s < 1 at hs
    interval_cases s
    norm_num at he
  · apply repair n 9 0 3 (by decide) (by norm_num) ⟨12,by norm_num⟩ h
    intro s hs he
    change s < 3 at hs
    interval_cases s <;> norm_num at he
    exact ⟨1,-2,2,by decide,by decide,⟨5,by norm_num⟩,by norm_num⟩
  apply repair n 228 2 14 (by decide) (by norm_num) ⟨34,by norm_num⟩ h
  intro s hs he
  change s < 14 at hs
  interval_cases s <;> norm_num at he
  · exact ⟨1,1,15,by decide,by decide,⟨13,by norm_num⟩,by norm_num⟩
  · exact ⟨2,-10,10,by decide,by decide,⟨2,by norm_num⟩,by norm_num⟩
  · exact ⟨2,4,14,by decide,by decide,⟨26,by norm_num⟩,by norm_num⟩
  · exact ⟨2,-6,14,by decide,by decide,⟨14,by norm_num⟩,by norm_num⟩
  · exact ⟨1,1,17,by decide,by decide,⟨13,by norm_num⟩,by norm_num⟩
  · exact ⟨2,-10,14,by decide,by decide,⟨2,by norm_num⟩,by norm_num⟩
  · exact ⟨2,4,18,by decide,by decide,⟨26,by norm_num⟩,by norm_num⟩


lemma free_part (M g : ℕ) (hd : g^2 ∣ M) (hn : ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p%8 = 1 ∨ p%8 = 3) ∧
      (q%8 = 1 ∨ q%8 = 3) ∧ p*q ∣ M)) :
    ∀ r : ℕ, r.Prime → (r%8 = 1 ∨ r%8 = 3) → ¬ r ∣ g := by
  intro r hr hs hrg
  apply hn
  exact ⟨r,r,hr,hr,hs,hs,dvd_trans (by rw [← sq]; exact pow_dvd_pow_of_dvd hrg 2) hd⟩

theorem structure_iff (M : ℕ) (hm : 0 < M) :
    ((∀ p : ℕ, p.Prime → Odd (M.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) ∧
      ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p%8 = 1 ∨ p%8 = 3) ∧
      (q%8 = 1 ∨ q%8 = 3) ∧ p*q ∣ M)) ↔
    ∃ a g : ℕ, (a = 1 ∨ (a.Prime ∧ (a%8 = 1 ∨ a%8 = 3))) ∧
      (∀ r : ℕ, r.Prime → (r%8 = 1 ∨ r%8 = 3) → ¬ r ∣ g) ∧ (M = a*g^2 ∨ M = 2*(a*g^2)) := by
  constructor
  · rintro ⟨ok,hn⟩
    rcases shape M hm ok hn with ⟨g,hg⟩|⟨p,g,hp,hs,_,hg⟩
    · refine ⟨1,g,Or.inl rfl,free_part M g ?_ hn,by simpa using hg⟩
      rcases hg with rfl|rfl
      · exact dvd_refl _
      exact dvd_mul_left _ _
    refine ⟨p,g,Or.inr ⟨hp,hs⟩,free_part M g ?_ hn,by rwa [← mul_assoc]⟩
    rcases hg with rfl|rfl <;> exact dvd_mul_left _ _
  rintro ⟨a,g,ha,hg,he⟩
  constructor
  · apply (norm_iff M).mp
    have rep : ∃ x y : ℤ, x^2+2*y^2 = a := by
      rcases ha with rfl|⟨hp,hs⟩
      · exact ⟨1,0,by norm_num⟩
      exact norm_prime _ hp (Or.inr hs)
    obtain ⟨x,y,h⟩ := rep
    rcases he with rfl|rfl
    · exact ⟨x*g,y*g,by push_cast;rw [← h];ring⟩
    exact ⟨2*y*g,x*g,by push_cast;rw [← h];ring⟩
  rintro ⟨p,q,hp,hq,sp,sq',hd⟩
  have aux (r : ℕ) (hr : r.Prime) (hs : r%8 = 1 ∨ r%8 = 3) :
      ¬ r ∣ 2 ∧ ¬ r ∣ g^2 := by
    refine ⟨fun h => ?_,fun h => hg r hr hs (hr.dvd_of_dvd_pow h)⟩
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
    omega
  have hpd : p ∣ a*g^2 := by
    have hpm := dvd_trans (dvd_mul_right _ _) hd
    rcases he with rfl|rfl
    · exact hpm
    exact (hp.dvd_mul.mp hpm).resolve_left (aux p hp sp).1
  have hpa := (hp.dvd_mul.mp hpd).resolve_right (aux p hp sp).2
  rcases ha with rfl|⟨ha,_⟩
  · exact hp.not_dvd_one hpa
  have e := (Nat.prime_dvd_prime_iff_eq hp ha).mp hpa
  subst a
  have hqg : q ∣ g^2 := by
    rcases he with rfl|rfl
    · exact (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
    rw [mul_left_comm 2] at hd
    exact (hq.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)).resolve_left (aux q hq sq').1
  exact (aux q hq sq').2 hqg


/-- No split prime in the diagonal norm. -/
def H1 : Prop :=
  ∀ n t M g : ℕ, 10000 < n → ¬ 16 ∣ n → 0 < M → n = t^4+M →
    (M = g^2 ∨ M = 2*g^2) →
    (∀ r : ℕ, r.Prime → (r%8 = 1 ∨ r%8 = 3) → ¬ r ∣ g) →
    (∀ u : ℕ, u^4 ≤ n → (∀ p : ℕ, p.Prime → Odd ((n-u^4).factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) → u = t) →
    (∀ c : ℕ, c = 3 ∨ c = 9 ∨ c = 228 →
      ¬ (∀ p : ℕ, p.Prime → Odd ((2*n-c).factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3)) →
    ∃ (i j : ℕ) (b d : ℤ), d ≠ 0 ∧
      (2*d = b*(6*b+11*(i : ℤ)) ∨ d = (3*b+2*i)*(4*b-i)) ∧
      (i : ℤ)^4 + (j : ℤ)^2 + d^2 ≤ n ∧
      IsSquare (2*(n : ℤ) - 2*(i : ℤ)^4 - d^2 - 2*(j : ℤ)^2)

/-- Exactly one split prime, with exponent one. -/
def H2 : Prop :=
  ∀ n t M a g : ℕ, 10000 < n → ¬ 16 ∣ n → 0 < M → n = t^4+M →
    a.Prime → (a%8 = 1 ∨ a%8 = 3) → (M = a*g^2 ∨ M = 2*(a*g^2)) →
    (∀ r : ℕ, r.Prime → (r%8 = 1 ∨ r%8 = 3) → ¬ r ∣ g) →
    (∀ u : ℕ, u^4 ≤ n → (∀ p : ℕ, p.Prime → Odd ((n-u^4).factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) → u = t) →
    (∀ c : ℕ, c = 3 ∨ c = 9 ∨ c = 228 →
      ¬ (∀ p : ℕ, p.Prime → Odd ((2*n-c).factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3)) →
    ∃ (i j : ℕ) (b d : ℤ), d ≠ 0 ∧
      (2*d = b*(6*b+11*(i : ℤ)) ∨ d = (3*b+2*i)*(4*b-i)) ∧
      (i : ℤ)^4 + (j : ℤ)^2 + d^2 ≤ n ∧
      IsSquare (2*(n : ℤ) - 2*(i : ℤ)^4 - d^2 - 2*(j : ℤ)^2)

lemma finish (n t y : ℕ) (h : ∃ (i j : ℕ) (s d : ℤ), d ≠ 0 ∧ |d| ≤ s ∧ IsSquare (121*(i : ℤ)^2 + 48*d) ∧
      2*(n : ℤ) = 2*(i : ℤ)^4 + d^2 + s^2 + 2*(j : ℤ)^2) :
    ∃ (i j : ℕ) (s' d' : ℤ), |d'| ≤ s' ∧ IsSquare (121*(i : ℤ)^2 + 48*d') ∧
      2*(n : ℤ) = 2*(i : ℤ)^4 + d'^2 + s'^2 + 2*(j : ℤ)^2 ∧
      (i ≠ t ∨ d' ≠ 0 ∨ s' ≠ 2*(y : ℤ)) := by
  obtain ⟨i,j,s,d,hd,hb,hq,he⟩ := h
  exact ⟨i,j,s,d,hb,hq,he,Or.inr (Or.inl hd)⟩

lemma diagonal (n t y i a b : ℕ) (he : i^4+(a^2+2*b^2) = n) (hn : i ≠ t ∨ b ≠ y) :
    ∃ (i j : ℕ) (s' d' : ℤ), |d'| ≤ s' ∧ IsSquare (121*(i : ℤ)^2 + 48*d') ∧
      2*(n : ℤ) = 2*(i : ℤ)^4 + d'^2 + s'^2 + 2*(j : ℤ)^2 ∧
      (i ≠ t ∨ d' ≠ 0 ∨ s' ≠ 2*(y : ℤ)) := by
  zify at he
  refine ⟨i,a,2*b,0,by simp,⟨11*(i : ℤ),by ring⟩,by linarith,?_⟩
  omega

theorem main : H1 → H2 → OMA.R_oeis_a282014_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ n t y w hn h16 he
  by_contra fail
  have only : ∀ u : ℕ, u^4 ≤ n → (∀ p : ℕ, p.Prime → Odd ((n-u^4).factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) → u = t := by
    intro u hu ok
    by_contra hu'
    obtain ⟨a,b,h⟩ := norm_of_factors (n-u^4) ok
    have hh := natural _ _ _ h
    exact fail (diagonal n t y u _ _ (by rw [hh];omega) (Or.inl hu'))
  have test : ∀ c : ℕ, c = 3 ∨ c = 9 ∨ c = 228 →
      ¬ (∀ p : ℕ, p.Prime → Odd ((2*n-c).factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) := by
    intro c hc ok
    have hle : c ≤ 2*n := by omega
    obtain ⟨a,b,h⟩ := norm_of_factors (2*n-c) ok
    rw [Nat.cast_sub hle] at h
    push_cast at h
    exact fail (finish n t y (three n c hc ⟨a,b,h⟩))
  let M := w^2+2*y^2
  have eq : n = t^4+M := by unfold M;omega
  have hm : 0 < M := by
    by_contra! hz
    have he' : n = t^4 := by omega
    have ht : 0 ≠ t := by intro h;rw [← h] at he'; norm_num at he';omega
    exact fail (diagonal n t y 0 (t^2) 0 (by rw [he'];ring) (Or.inl ht))
  have ok : ∀ p : ℕ, p.Prime → Odd (M.factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3 := (norm_iff M).mp
    ⟨w,y,by unfold M;push_cast;rfl⟩
  have ha : ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p%8 = 1 ∨ p%8 = 3) ∧
      (q%8 = 1 ∨ q%8 = 3) ∧ p*q ∣ M) := by
    intro h
    obtain ⟨a,b,c,d,hb,hd,hne⟩ := many M hm ok h
    by_cases e : b = y
    · exact fail (diagonal n t y t c d (by rw [hd,eq]) (Or.inr (by omega)))
    exact fail (diagonal n t y t a b (by rw [hb,eq]) (Or.inr e))
  obtain ⟨a,g,hp,hg,hm'⟩ := (structure_iff M hm).mp ⟨ok,ha⟩
  apply fail
  apply finish n t y
  apply (shift_iff n).mpr
  rcases hp with rfl|⟨hp,hs⟩
  · exact h₁ n t M g hn h16 hm eq (by simpa using hm') hg only test
  exact h₂ n t M a g hn h16 hm eq hp hs hm' hg only test


lemma necessary (tail : OMA.R_oeis_a282014_R1_H2_R1_H2_R1.H1) (n t M a g : ℕ)
    (hn : 10000 < n) (h16 : ¬ 16 ∣ n) (hm : 0 < M) (eq : n = t^4+M)
    (ha : a = 1 ∨ (a.Prime ∧ (a%8 = 1 ∨ a%8 = 3))) (hg : ∀ r : ℕ, r.Prime → (r%8 = 1 ∨ r%8 = 3) → ¬ r ∣ g)
    (he : M = a*g^2 ∨ M = 2*(a*g^2)) (only : ∀ u : ℕ, u^4 ≤ n → (∀ p : ℕ, p.Prime → Odd ((n-u^4).factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3) → u = t) :
    ∃ (i j : ℕ) (b d : ℤ), d ≠ 0 ∧
      (2*d = b*(6*b+11*(i : ℤ)) ∨ d = (3*b+2*i)*(4*b-i)) ∧
      (i : ℤ)^4 + (j : ℤ)^2 + d^2 ≤ n ∧
      IsSquare (2*(n : ℤ) - 2*(i : ℤ)^4 - d^2 - 2*(j : ℤ)^2) := by
  obtain ⟨ok,one⟩ := (structure_iff M hm).mpr ⟨a,g,ha,hg,he⟩
  obtain ⟨x,y,hxy⟩ := norm_of_factors M ok
  have h₀ := natural M x y hxy
  obtain ⟨i,j,s,d,hb,hq,hs,hd⟩ :=
    tail n t y.natAbs x.natAbs hn h16 (by omega)
  apply (shift_iff n).mp
  by_cases hz : d = 0
  · obtain ⟨u,v,hp,hu,hv⟩ := OMA.R_oeis_a282014_R1_H2_R1_H2_R1.lift_norm hb hq hs
    have huv : u = v := by omega
    subst v
    have hj : i^4 + (j^2 + 2*u^2) = n := by
      have := hp.2.2
      linarith
    have hi : i = t := by
      apply only i (by omega)
      apply (norm_iff _).mp
      refine ⟨j,u,?_⟩
      rw [show n-i^4 = j^2+2*u^2 by omega]
      push_cast
      rfl
    subst i
    have hy := (unique M hm one x.natAbs y.natAbs j u h₀ (by omega)).2
    omega
  exact ⟨i,j,s,d,hz,hb,hq,hs⟩

/-- Both remaining nondiagonal searches follow from the parent step. -/
theorem converse (tail : OMA.R_oeis_a282014_R1_H2_R1_H2_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro n t M g hn h16 hm eq he hg only _
    exact necessary tail n t M 1 g hn h16 hm eq (Or.inl rfl) hg (by simpa using he) only
  intro n t M a g hn h16 hm eq hp hs he hg only _
  exact necessary tail n t M a g hn h16 hm eq (Or.inr ⟨hp,hs⟩) hg he only

end OMA.R_oeis_a282014_R1_H2_R1_H2_R1_H1_R1
