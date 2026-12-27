import OMAReductions.R_oeis_a282013_R1_H1_R1

/-!
# A282013: the diagonal criterion and off-diagonal shifts

Zhi-Wei Sun's OEIS A282013, existence branch after @eltociear and
@walterreade. For y=z we prove the precise prime condition on n−t⁴
by a small box argument and quadratic reciprocity. The remaining
differences y−z come from two explicit products, with no square
test or congruence left in the inverse transformation.

The box argument and scaling are adapted from our A283239 and A282013
work (PRs #382554 and #382636). This file is independent of both.
-/

namespace OMA.R_oeis_a282013_R1_H1_R1_H2_R1

open OMA.S_oeis_a282013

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

lemma residue (x : ℕ) : (x^2%16 = 0 ∧ 4 ∣ x) ∨ x^2%16 = 1 ∨ x^2%16 = 4 ∨ x^2%16 = 9 := by
  rw [Nat.pow_mod]
  have : x%16 < 16 := Nat.mod_lt _ (by decide)
  interval_cases hx : x%16 <;> norm_num <;> omega

lemma fourth (t : ℕ) : (t^4%16 = 0 ∧ 4 ∣ t^2) ∨ t^4%16 = 1 := by
  rw [show t^4 = (t^2)^2 by ring, Nat.pow_mod]
  rcases residue t with ⟨h,_⟩ | h | h | h <;> rw [h] <;> norm_num <;> omega

lemma descend (m x y z w : ℕ) (h : P (16*m) x y z w) :
    4 ∣ x ∧ 4 ∣ y ∧ 4 ∣ z ∧ 4 ∣ w := by
  obtain ⟨⟨t,rfl⟩,_,he⟩ := h
  rw [← sq t, show (t^2)^2 = t^4 by ring] at he
  rw [← sq t]
  have ht := fourth t
  have hy := residue y
  have hz := residue z
  have hw := residue w
  omega

lemma square_nat (x : ℕ) : IsSquare (4*x) ↔ IsSquare x := by
  constructor
  · rintro ⟨u,hu⟩
    have hd := (by decide : Nat.Prime 2).dvd_of_dvd_pow
      (show 2 ∣ u^2 by rw [sq, ← hu]; omega)
    obtain ⟨r,rfl⟩ := hd
    exact ⟨r, by linarith⟩
  · rintro ⟨u,rfl⟩
    exact ⟨2*u,by ring⟩

lemma square_int (x : ℤ) : IsSquare (4*x) ↔ IsSquare x := by
  constructor
  · rintro ⟨u,hu⟩
    rcases Int.even_or_odd u with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact ⟨k, by linarith⟩
    · have : 4*x = 4*(k^2+k)+1 := by linarith
      omega
  · rintro ⟨u,rfl⟩
    exact ⟨2*u,by ring⟩

lemma scale (m x y z w : ℕ) : P (16*m) (4*x) (4*y) (4*z) (4*w) ↔ P m x y z w := by
  unfold P
  push_cast
  rw [square_nat, show 49*(4*(x : ℤ)) + 48*(4*(y : ℤ)-4*(z : ℤ)) =
        4*(49*(x : ℤ) + 48*((y : ℤ)-z)) by ring, square_int]
  exact and_congr_right fun _ => and_congr_right fun _ => by constructor <;> intro h <;> linarith

theorem count_scale (m : ℕ) : a (16*m) = a m := by
  symm
  unfold a
  refine Set.ncard_congr (fun t _ => (4*t.1, 4*t.2.1, 4*t.2.2.1, 4*t.2.2.2)) ?_ ?_ ?_
  · rintro ⟨x,y,z,w⟩ hp
    exact (scale m x y z w).mpr hp
  · rintro ⟨x,y,z,w⟩ ⟨x',y',z',w'⟩ _ _ e
    simp only [Prod.mk.injEq] at e ⊢
    omega
  · rintro ⟨x,y,z,w⟩ hp
    obtain ⟨⟨i,rfl⟩, ⟨j,rfl⟩, ⟨k,rfl⟩, ⟨l,rfl⟩⟩ := descend m x y z w hp
    exact ⟨(i,j,k,l), (scale m i j k l).mp hp, rfl⟩

theorem count_pow (m k : ℕ) : a (16^k*m) = a m := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, count_scale, ih]

lemma primitive (n : ℕ) (hn : 0 < n) :
    ∃ k m : ℕ, 0 < m ∧ m ≤ n ∧ ¬ 16 ∣ m ∧ n = 16^k*m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : 16 ∣ n
    · obtain ⟨u,rfl⟩ := hd
      obtain ⟨k,m,hp,hle,hm,he⟩ := ih u (by omega) (by omega)
      exact ⟨k+1,m,hp,by omega,hm,by rw [pow_succ', mul_assoc, ← he]⟩
    · exact ⟨0,n,hn,le_rfl,hd,by simp⟩

lemma sq_even_diff (s : ℤ) : (2 : ℤ) ∣ s^2 - s := by
  rcases Int.even_or_odd s with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · exact ⟨2*k^2-k, by ring⟩
  · exact ⟨2*k^2+k, by ring⟩

/-- Integrality of the inverse follows from the norm, even for d < 0. -/
lemma lift_norm {n t w : ℕ} {s d : ℤ} (hb : |d| ≤ s)
    (hq : IsSquare (49*(t : ℤ)^2 + 48*d))
    (he : 2*(n : ℤ) = 2*(t : ℤ)^4 + d^2 + s^2 + 2*(w : ℤ)^2) :
    ∃ y z : ℕ, P n (t^2) y z w ∧ (y : ℤ)+z = s ∧ (y : ℤ)-z = d := by
  have ha := abs_le.mp hb
  have hs := sq_even_diff s
  have hd := sq_even_diff d
  obtain ⟨Y,hY⟩ := show (2 : ℤ) ∣ s+d by omega
  obtain ⟨Z,hZ⟩ := show (2 : ℤ) ∣ s-d by omega
  let y := Y.toNat
  let z := Z.toNat
  have hy : (y : ℤ) = Y := Int.toNat_of_nonneg (by omega)
  have hz : (z : ℤ) = Z := Int.toNat_of_nonneg (by omega)
  have sum : (y : ℤ)+z = s := by omega
  have diff : (y : ℤ)-z = d := by omega
  refine ⟨y,z,⟨⟨t,sq _⟩,?_,?_⟩,sum,diff⟩
  · rw [diff, Nat.cast_pow]
    exact hq
  · rw [← sum, ← diff] at he
    zify
    linarith

lemma project_norm {n t y z w : ℕ} (hp : P n (t^2) y z w) :
    let s := (y : ℤ)+z
    let d := (y : ℤ)-z
    |d| ≤ s ∧ IsSquare (49*(t : ℤ)^2 + 48*d) ∧
    2*(n : ℤ) = 2*(t : ℤ)^4 + d^2 + s^2 + 2*(w : ℤ)^2 := by
  obtain ⟨_,hq,he⟩ := hp
  rw [Nat.cast_pow] at hq
  zify at he
  exact ⟨abs_le.mpr (by constructor <;> omega),hq,by linarith⟩

lemma positive (n : ℕ) : 0 < a n ↔ ∃ t y z w : ℕ, P n (t^2) y z w := by
  have box := Set.finite_Icc (0 : ℕ) n
  have fin : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
    apply (box.prod (box.prod (box.prod box))).subset
    rintro ⟨x,y,z,w⟩ hp
    change P n x y z w at hp
    have he := hp.2.2
    have aux (i : ℕ) (hi : i^2 ≤ n) : i ∈ Set.Icc (0 : ℕ) n := ⟨Nat.zero_le _,by nlinarith⟩
    exact ⟨aux x (by omega),aux y (by omega),aux z (by omega),aux w (by omega)⟩
  rw [a,Set.ncard_pos fin]
  constructor
  · rintro ⟨⟨x,y,z,w⟩,hp⟩
    change P n x y z w at hp
    obtain ⟨t,ht⟩ := hp.1
    exact ⟨t,y,z,w,by rw [sq,← ht]; exact hp⟩
  · rintro ⟨t,y,z,w,hp⟩
    exact ⟨(t^2,y,z,w),hp⟩

theorem diagonal (n t : ℕ) (ht : t^4 ≤ n) :
    (∃ y w : ℕ, P n (t^2) y y w) ↔
    ∀ p : ℕ, p.Prime → Odd ((n-t^4).factorization p) → p = 2 ∨ p%8 = 1 ∨ p%8 = 3 := by
  rw [← norm_iff]
  constructor
  · rintro ⟨y,w,_,_,he⟩
    refine ⟨w,y,?_⟩
    rw [Nat.cast_sub ht]
    zify at he
    push_cast
    linarith
  · rintro ⟨x,y,he⟩
    refine ⟨y.natAbs,x.natAbs,⟨t,sq _⟩,⟨7*(t : ℤ),by push_cast; ring⟩,?_⟩
    rw [Nat.cast_sub ht] at he
    zify
    simp only [sq_abs]
    push_cast at he
    linarith

lemma mod_eight (x : ℕ) : (2 ∣ x ∧ (x^2%8 = 0 ∨ x^2%8 = 4)) ∨ x^2%8 = 1 := by
  rw [Nat.pow_mod]
  have : x%8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases hx : x%8 <;> norm_num <;> omega

lemma seven {t y z w n : ℕ} (hn : n%8 = 7) (he : t^4+y^2+z^2+w^2 = n) : Odd t := by
  have hy := mod_eight y
  have hz := mod_eight z
  have hw := mod_eight w
  rcases Nat.even_or_odd t with ⟨u,rfl⟩ | ho
  · have h : (u+u)^4 = 16*u^4 := by ring
    omega
  · exact ho

lemma eight {t y z w n : ℕ} (hn : n%8 = 0) (he : t^4+y^2+z^2+w^2 = n) :
    2 ∣ t ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  have ht : (t^4%16 = 0 ∧ 2 ∣ t) ∨ t^4%16 = 1 := by
    rcases fourth t with ⟨h,hd⟩ | h
    · exact Or.inl ⟨h,(by decide : Nat.Prime 2).dvd_of_dvd_pow (show 2 ∣ t^2 by omega)⟩
    · exact Or.inr h
  have hy := mod_eight y
  have hz := mod_eight z
  have hw := mod_eight w
  omega

/-- Two progressions up to sign cover every root, including nonunits. -/
lemma classes (h t : ℤ) (he : (48 : ℤ) ∣ h^2-t^2) :
    (12 ∣ h-7*t ∨ 12 ∣ -h-7*t) ∨ (24 ∣ h-t ∨ 24 ∣ -h-t) := by
  have aux : ∀ x y : ZMod 48, x^2-y^2 = 0 →
      (4*(x-7*y) = 0 ∨ 4*(-x-7*y) = 0) ∨
      (2*(x-y) = 0 ∨ 2*(-x-y) = 0) := by decide +kernel
  have hc : ((h^2-t^2 : ℤ) : ZMod 48) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact he
  push_cast at hc
  have hz : (((4*(h-7*t) : ℤ) : ZMod 48) = 0 ∨ ((4*(-h-7*t) : ℤ) : ZMod 48) = 0) ∨
      (((2*(h-t) : ℤ) : ZMod 48) = 0 ∨ ((2*(-h-t) : ℤ) : ZMod 48) = 0) := by
    push_cast
    exact aux _ _ hc
  simp only [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  norm_num at hz
  omega

theorem shifts (t d : ℤ) : IsSquare (49*t^2 + 48*d) ↔
    ∃ b : ℤ, 2*d = b*(6*b+7*t) ∨ d = (3*b+t)*(4*b-t) := by
  constructor
  · rintro ⟨h,he⟩
    rcases classes h t ⟨t^2+d,by linarith⟩ with (⟨b,hb⟩|⟨b,hb⟩)|(⟨b,hb⟩|⟨b,hb⟩)
    · rw [show h = 7*t+12*b by omega] at he
      exact ⟨b,Or.inl (by linarith)⟩
    · rw [show h = -(7*t+12*b) by omega] at he
      exact ⟨b,Or.inl (by linarith)⟩
    · rw [show h = t+24*b by omega] at he
      exact ⟨b,Or.inr (by linarith)⟩
    · rw [show h = -(t+24*b) by omega] at he
      exact ⟨b,Or.inr (by linarith)⟩
  · rintro ⟨b,hb|hb⟩
    · exact ⟨7*t+12*b,by linarith⟩
    · exact ⟨t+24*b,by linarith⟩

lemma even_shifts (u d : ℤ) (h : IsSquare (49*(2*u)^2 + 48*(2*d))) :
    ∃ b : ℤ, 2*d = b*(3*b+7*u) := by
  obtain ⟨b,hb|hb⟩ := (shifts _ _).mp h
  · exact ⟨b,by linarith⟩
  · exact ⟨2*b-u,by linarith⟩

lemma odd_shifts (t : ℕ) (d : ℤ) (ht : Odd t) (h : IsSquare (49*(t : ℤ)^2 + 48*d)) :
    ∃ b : ℤ, (d = b*(12*b+7*(t : ℤ)) ∨ d = (3*b+t)*(4*b-t)) := by
  obtain ⟨b,hb|hb⟩ := (shifts _ _).mp h
  · rcases Int.even_or_odd b with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · exact ⟨k,Or.inl (by linarith)⟩
    · obtain ⟨u,rfl⟩ := ht
      push_cast at hb
      have : 2*d = 2*(12*k^2 + 14*k*u + 19*k + 7*(u : ℤ) + 6) + 1 := by linarith
      omega
  · exact ⟨b,Or.inr hb⟩

theorem obstruction (n : ℕ) :
    (¬ ∃ t y w : ℕ, P n (t^2) y y w) ↔
    ∀ t : ℕ, t^4 ≤ n → ∃ p : ℕ, p.Prime ∧ Odd ((n-t^4).factorization p) ∧
      (p%8 = 5 ∨ p%8 = 7) := by
  constructor
  · intro h t ht
    have hn := mt (diagonal n t ht).mpr (fun he => h ⟨t,he⟩)
    push Not at hn
    obtain ⟨p,hp,ho,h2,h1,h3⟩ := hn
    have he := hp.odd_of_ne_two h2
    obtain ⟨u,hu⟩ := he
    exact ⟨p,hp,ho,by omega⟩
  · rintro h ⟨t,y,w,hp⟩
    have he := hp.2.2
    rw [show (t^2)^2 = t^4 by ring] at he
    have ht : t^4 ≤ n := by omega
    obtain ⟨p,hp',ho,hr⟩ := h t ht
    have := (diagonal n t ht).mp ⟨y,w,hp⟩ p hp' ho
    omega

/-- All four parameters are even here. Halve them and use a single product. -/
def H1 : Prop :=
  ∀ n : ℕ, n%16 = 8 →
    (∀ t : ℕ, t^4 ≤ n → ∃ p : ℕ, p.Prime ∧ Odd ((n-t^4).factorization p) ∧
      (p%8 = 5 ∨ p%8 = 7)) →
    ∃ (u v : ℕ) (b s d : ℤ), d ≠ 0 ∧ 2*d = b*(3*b+7*(u : ℤ)) ∧ |d| ≤ s ∧
      (n : ℤ) = 16*(u : ℤ)^4 + 2*d^2 + 2*s^2 + 4*(v : ℤ)^2

/-- The odd fourth root allows two integral products without division. -/
def H2 : Prop :=
  ∀ n : ℕ, n%8 = 7 →
    (∀ t : ℕ, t^4 ≤ n → ∃ p : ℕ, p.Prime ∧ Odd ((n-t^4).factorization p) ∧
      (p%8 = 5 ∨ p%8 = 7)) →
    ∃ (t w : ℕ) (b s d : ℤ), Odd t ∧ d ≠ 0 ∧
      (d = b*(12*b+7*(t : ℤ)) ∨ d = (3*b+t)*(4*b-t)) ∧ |d| ≤ s ∧
      2*(n : ℤ) = 2*(t : ℤ)^4 + d^2 + s^2 + 2*(w : ℤ)^2

/-- The remaining six residue classes with no diagonal witness. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n%8 → n%8 ≤ 6 →
    (∀ t : ℕ, t^4 ≤ n → ∃ p : ℕ, p.Prime ∧ Odd ((n-t^4).factorization p) ∧
      (p%8 = 5 ∨ p%8 = 7)) →
    ∃ (t w : ℕ) (b s d : ℤ), d ≠ 0 ∧
      (2*d = b*(6*b+7*(t : ℤ)) ∨ d = (3*b+t)*(4*b-t)) ∧ |d| ≤ s ∧
      2*(n : ℤ) = 2*(t : ℤ)^4 + d^2 + s^2 + 2*(w : ℤ)^2

lemma off_diagonal {n : ℕ} (hn : 0 < n)
    (bad : ∀ t : ℕ, t^4 ≤ n → ∃ p : ℕ, p.Prime ∧ Odd ((n-t^4).factorization p) ∧
      (p%8 = 5 ∨ p%8 = 7))
    (tail : OMA.R_oeis_a282013_R1_H1_R1.H2) :
    ∃ t y z w : ℕ, P n (t^2) y z w ∧ y ≠ z := by
  have h := tail (16^3*n) (by norm_num; omega)
  rw [count_pow, positive] at h
  obtain ⟨t,y,z,w,hp⟩ := h
  refine ⟨t,y,z,w,hp,?_⟩
  rintro rfl
  exact (obstruction n).mpr bad ⟨t,y,w,hp⟩

/-- The three goals are necessary even though the given tail excludes n ≤ 300. -/
theorem converse (tail : OMA.R_oeis_a282013_R1_H1_R1.H2) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩
  · intro n hn bad
    obtain ⟨t,y,z,w,hp,hd⟩ := off_diagonal (by omega : 0 < n) bad tail
    have he := hp.2.2
    rw [show (t^2)^2 = t^4 by ring] at he
    obtain ⟨⟨u,rfl⟩,⟨Y,rfl⟩,⟨Z,rfl⟩,⟨v,rfl⟩⟩ := eight (by omega) he
    obtain ⟨_,hq,_⟩ := project_norm hp
    push_cast at hq
    rw [← mul_sub] at hq
    obtain ⟨b,hb⟩ := even_shifts _ _ hq
    refine ⟨u,v,b,(Y : ℤ)+Z,(Y : ℤ)-Z,by omega,hb,abs_le.mpr (by constructor <;> omega),?_⟩
    zify at he
    linarith
  · intro n hn bad
    obtain ⟨t,y,z,w,hp,hd⟩ := off_diagonal (by omega : 0 < n) bad tail
    have he := hp.2.2
    rw [show (t^2)^2 = t^4 by ring] at he
    have ht := seven hn he
    obtain ⟨hs,hq,hnorm⟩ := project_norm hp
    obtain ⟨b,hb⟩ := odd_shifts t _ ht hq
    exact ⟨t,w,b,(y : ℤ)+z,(y : ℤ)-z,ht,by omega,hb,hs,hnorm⟩
  · intro n hn _ bad
    obtain ⟨t,y,z,w,hp,hd⟩ := off_diagonal (by omega : 0 < n) bad tail
    obtain ⟨hs,hq,hnorm⟩ := project_norm hp
    obtain ⟨b,hb⟩ := (shifts _ _).mp hq
    exact ⟨t,w,b,(y : ℤ)+z,(y : ℤ)-z,by omega,hb,hs,hnorm⟩

lemma recover {n t w : ℕ} {s d : ℤ} (hb : |d| ≤ s)
    (hq : IsSquare (49*(t : ℤ)^2 + 48*d))
    (he : 2*(n : ℤ) = 2*(t : ℤ)^4 + d^2 + s^2 + 2*(w : ℤ)^2) : 0 < a n := by
  obtain ⟨y,z,hp,_,_⟩ := lift_norm hb hq he
  exact (positive n).mpr ⟨t,y,z,w,hp⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a282013_R1_H1_R1.H2 := by
  intro h1 h2 h3 n hn
  obtain ⟨k,m,_,_,hm,rfl⟩ := primitive n (by omega)
  rw [count_pow]
  by_cases h : ∃ t y w : ℕ, P m (t^2) y y w
  · obtain ⟨t,y,w,hp⟩ := h
    exact (positive m).mpr ⟨t,y,y,w,hp⟩
  have bad := (obstruction m).mp h
  by_cases h8 : m%16 = 8
  · obtain ⟨u,v,b,s,d,_,hb,hs,he⟩ := h1 m h8 bad
    apply recover (t := 2*u) (w := 2*v) (d := 2*d) (s := 2*s)
    · rw [abs_mul,abs_of_pos (by decide : (0 : ℤ) < 2)]
      omega
    · push_cast
      exact ⟨14*(u : ℤ)+12*b,by linarith⟩
    · push_cast
      linarith
  by_cases h7 : m%8 = 7
  · obtain ⟨t,w,b,s,d,_,_,hb,hs,he⟩ := h2 m h7 bad
    refine recover hs ((shifts _ _).mpr ?_) he
    rcases hb with hb|hb
    · exact ⟨2*b,Or.inl (by linarith)⟩
    · exact ⟨b,Or.inr hb⟩
  obtain ⟨t,w,b,s,d,_,hb,hs,he⟩ := h3 m (by omega) (by omega) bad
  exact recover hs ((shifts _ _).mpr ⟨b,hb⟩) he

end OMA.R_oeis_a282013_R1_H1_R1_H2_R1
