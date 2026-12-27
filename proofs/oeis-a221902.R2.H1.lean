import OMAReductions.R_oeis_a221902_R2

/-!
# Proof of `oeis-a221902.R2.H1` (Gauss's cubic residue criterion for 2)

For a prime `q ≡ 1 (mod 3)` such that `2` is a cube in `ZMod q`, we form a nontrivial cubic
character `χ : ZMod q → ℤ[ω]` into the Eisenstein integers (represented explicitly as pairs of
integers `(u, v)` for `u + v ω` with `ω² + ω + 1 = 0`) and evaluate the Jacobi sum
`J = ∑_{x ≠ 0, 1} χ(x) χ(1 - x)`.

1. A direct bijection `(x, y) ↦ (x / y, (1 - x) / (1 - y))` on off-diagonal pairs in
   `(ZMod q \ {0, 1})²` yields `J · conj(J) = (q - 2) + (1 - (-1)) = q`, i.e.,
   `u² - u v + v² = q`.
2. The involution `x ↦ 1 - x` on `ZMod q \ {0, 1}` preserves `χ(x) χ(1 - x)` and has unique
   fixed point `2⁻¹`, where `χ(2⁻¹) χ(2⁻¹) = 1` because `2` is a cube; hence `2 ∣ v`.
3. The 3-cycle `x ↦ (1 - x)⁻¹` on `ZMod q \ {0, 1}` preserves `χ(x) χ(1 - x)`, and at any
   fixed point `x(1 - x) = 1` so `χ(x) χ(1 - x) = 1`; hence `3 ∣ v`.
4. Writing `v = 6 b` gives `q = (u - 3 b)² + 27 b²`.
-/

namespace OMA.P_oeis_a221902_R2_H1

open Finset

/-- Eisenstein integer `re + im * ω` where `ω^2 + ω + 1 = 0`. -/
private structure Eis where
  re : ℤ
  im : ℤ

private lemma Eis.ext {x y : Eis} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x
  cases y
  simp only at hre him
  subst hre
  subst him
  rfl

private instance : Zero Eis := ⟨⟨0, 0⟩⟩
private instance : One Eis := ⟨⟨1, 0⟩⟩
private instance : Add Eis := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg Eis := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub Eis := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul Eis :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩
private instance : NatCast Eis := ⟨fun n => ⟨(n : ℤ), 0⟩⟩
private instance : IntCast Eis := ⟨fun n => ⟨n, 0⟩⟩

@[simp] private lemma Eis.zero_re : (0 : Eis).re = 0 := rfl
@[simp] private lemma Eis.zero_im : (0 : Eis).im = 0 := rfl
@[simp] private lemma Eis.one_re : (1 : Eis).re = 1 := rfl
@[simp] private lemma Eis.one_im : (1 : Eis).im = 0 := rfl
@[simp] private lemma Eis.add_re (x y : Eis) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma Eis.add_im (x y : Eis) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma Eis.neg_re (x : Eis) : (-x).re = -x.re := rfl
@[simp] private lemma Eis.neg_im (x : Eis) : (-x).im = -x.im := rfl
@[simp] private lemma Eis.sub_re (x y : Eis) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma Eis.sub_im (x y : Eis) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma Eis.mul_re (x y : Eis) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private lemma Eis.mul_im (x y : Eis) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl
@[simp] private lemma Eis.natCast_re (n : ℕ) : ((n : Eis)).re = (n : ℤ) := rfl
@[simp] private lemma Eis.natCast_im (n : ℕ) : ((n : Eis)).im = 0 := rfl
@[simp] private lemma Eis.intCast_re (n : ℤ) : ((n : Eis)).re = n := rfl
@[simp] private lemma Eis.intCast_im (n : ℤ) : ((n : Eis)).im = 0 := rfl

private instance : CommRing Eis where
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc a b c := by apply Eis.ext <;> simp <;> ring
  zero_add a := by apply Eis.ext <;> simp
  add_zero a := by apply Eis.ext <;> simp
  add_comm a b := by apply Eis.ext <;> simp <;> ring
  neg_add_cancel a := by apply Eis.ext <;> simp
  sub_eq_add_neg a b := by apply Eis.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply Eis.ext <;> simp <;> ring
  one_mul a := by apply Eis.ext <;> simp
  mul_one a := by apply Eis.ext <;> simp
  left_distrib a b c := by apply Eis.ext <;> simp <;> ring
  right_distrib a b c := by apply Eis.ext <;> simp <;> ring
  zero_mul a := by apply Eis.ext <;> simp
  mul_zero a := by apply Eis.ext <;> simp
  mul_comm a b := by apply Eis.ext <;> simp <;> ring
  natCast_zero := by apply Eis.ext <;> simp
  natCast_succ n := by apply Eis.ext <;> simp
  intCast_ofNat n := by apply Eis.ext <;> simp
  intCast_negSucc n := by apply Eis.ext <;> simp [Int.negSucc_eq]

private lemma Eis.im_sum {α : Type*} (s : Finset α) (f : α → Eis) :
    (∑ a ∈ s, f a).im = ∑ a ∈ s, (f a).im := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Eis.add_im, ih]

private def omegaE : Eis := ⟨0, 1⟩

private lemma omegaE_sq : omegaE ^ 2 = ⟨-1, -1⟩ := by
  rw [sq]
  apply Eis.ext <;> simp [omegaE]

private lemma omegaE_cube : omegaE ^ 3 = 1 := by
  rw [pow_succ, omegaE_sq]
  apply Eis.ext <;> simp [omegaE]

private lemma omegaE_pow_mod (n : ℕ) : omegaE ^ n = omegaE ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, omegaE_cube, one_pow, one_mul]

private def conjE (x : Eis) : Eis := ⟨x.re - x.im, -x.im⟩

@[simp] private lemma conjE_re (x : Eis) : (conjE x).re = x.re - x.im := rfl
@[simp] private lemma conjE_im (x : Eis) : (conjE x).im = -x.im := rfl

private lemma conjE_zero : conjE 0 = 0 := by apply Eis.ext <;> simp
private lemma conjE_one : conjE 1 = 1 := by apply Eis.ext <;> simp
private lemma conjE_add (x y : Eis) : conjE (x + y) = conjE x + conjE y := by
  apply Eis.ext <;> simp <;> ring

private lemma conjE_mul (x y : Eis) : conjE (x * y) = conjE x * conjE y := by
  apply Eis.ext <;> simp <;> ring

private lemma conjE_pow (x : Eis) (n : ℕ) : conjE (x ^ n) = conjE x ^ n := by
  induction n with
  | zero => simp [conjE_one]
  | succ n ih => rw [pow_succ, pow_succ, conjE_mul, ih]

private lemma conjE_sum {α : Type*} (s : Finset α) (f : α → Eis) :
    conjE (∑ a ∈ s, f a) = ∑ a ∈ s, conjE (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [conjE_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, conjE_add, ih]

private lemma mul_conjE_re (x : Eis) : (x * conjE x).re = x.re ^ 2 - x.re * x.im + x.im ^ 2 := by
  simp
  ring

private lemma omegaE_mul_conjE : omegaE * conjE omegaE = 1 := by
  apply Eis.ext <;> simp [omegaE]

private lemma eq_zero_of_omegaE_mul {x : Eis} (h : omegaE * x = x) : x = 0 := by
  have h1 := congrArg Eis.re h
  have h2 := congrArg Eis.im h
  simp [omegaE] at h1 h2
  apply Eis.ext <;> simp <;> omega

private lemma eq_zero_of_omegaE_sq_mul {x : Eis} (h : omegaE ^ 2 * x = x) : x = 0 := by
  rw [omegaE_sq] at h
  have h1 := congrArg Eis.re h
  have h2 := congrArg Eis.im h
  simp at h1 h2
  apply Eis.ext <;> simp <;> omega

private lemma sum_even_of_involution {q : ℕ} [NeZero q] (S' : Finset (ZMod q)) (f : ZMod q → ℤ)
    (τ : ZMod q → ZMod q)
    (hmem : ∀ x ∈ S', τ x ∈ S')
    (hinv : ∀ x ∈ S', τ (τ x) = x)
    (hne : ∀ x ∈ S', τ x ≠ x)
    (hf : ∀ x ∈ S', f (τ x) = f x) :
    2 ∣ ∑ x ∈ S', f x := by
  classical
  let A := S'.filter (fun x => x.val < (τ x).val)
  let B := S'.filter (fun x => (τ x).val < x.val)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter] at hxA hxB
    omega
  have hunion : A ∪ B = S' := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      have hne' : x.val ≠ (τ x).val := fun hv => hne x hx (ZMod.val_injective q hv).symm
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hgt⟩
  have hAB : ∑ x ∈ B, f x = ∑ x ∈ A, f x := by
    refine Finset.sum_bij (fun x _ => τ x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [A, B, Finset.mem_filter] at hx ⊢
      exact ⟨hmem x hx.1, by rw [hinv x hx.1]; exact hx.2⟩
    · intro x hx y hy hxy
      simp only [B, Finset.mem_filter] at hx hy
      have := congrArg τ hxy
      rwa [hinv x hx.1, hinv y hy.1] at this
    · intro y hy
      simp only [A, B, Finset.mem_filter] at hy ⊢
      exact ⟨τ y, ⟨hmem y hy.1, by rw [hinv y hy.1]; exact hy.2⟩, hinv y hy.1⟩
    · intro x hx
      simp only [B, Finset.mem_filter] at hx
      exact (hf x hx.1).symm
  refine ⟨∑ x ∈ A, f x, ?_⟩
  rw [← hunion, Finset.sum_union hdisj, hAB]
  ring

private lemma sum_three_dvd_of_cycle {q : ℕ} [NeZero q] (M : Finset (ZMod q)) (f : ZMod q → ℤ)
    (σ : ZMod q → ZMod q)
    (hmem : ∀ x ∈ M, σ x ∈ M)
    (hcube : ∀ x ∈ M, σ (σ (σ x)) = x)
    (hne1 : ∀ x ∈ M, σ x ≠ x)
    (hne2 : ∀ x ∈ M, σ (σ x) ≠ x)
    (hf : ∀ x ∈ M, f (σ x) = f x) :
    3 ∣ ∑ x ∈ M, f x := by
  classical
  let A0 := M.filter (fun x => x.val < (σ x).val ∧ x.val < (σ (σ x)).val)
  let A1 := M.filter (fun x => (σ (σ x)).val < x.val ∧ (σ (σ x)).val < (σ x).val)
  let A2 := M.filter (fun x => (σ x).val < x.val ∧ (σ x).val < (σ (σ x)).val)
  have hdisj01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro x h0 h1
    simp only [A0, A1, Finset.mem_filter] at h0 h1
    omega
  have hdisj012 : Disjoint (A0 ∪ A1) A2 := by
    rw [Finset.disjoint_left]
    intro x h01 h2
    simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter] at h01 h2
    rcases h01 with h0 | h1 <;> omega
  have hunion : A0 ∪ A1 ∪ A2 = M := by
    ext x
    simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hx
      have h01 : x.val ≠ (σ x).val := fun hv => hne1 x hx (ZMod.val_injective q hv).symm
      have h02 : x.val ≠ (σ (σ x)).val := fun hv => hne2 x hx (ZMod.val_injective q hv).symm
      have h12 : (σ x).val ≠ (σ (σ x)).val := fun hv =>
        hne1 (σ x) (hmem x hx) (ZMod.val_injective q hv).symm
      by_cases c1 : x.val < (σ x).val
      · by_cases c2 : x.val < (σ (σ x)).val
        · exact Or.inl (Or.inl ⟨hx, c1, c2⟩)
        · exact Or.inl (Or.inr ⟨hx, by omega, by omega⟩)
      · by_cases c3 : (σ x).val < (σ (σ x)).val
        · exact Or.inr ⟨hx, by omega, c3⟩
        · exact Or.inl (Or.inr ⟨hx, by omega, by omega⟩)
  have hA1 : ∑ x ∈ A1, f x = ∑ x ∈ A0, f x := by
    refine Finset.sum_bij (fun x _ => σ (σ x)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [A0, A1, Finset.mem_filter] at hx ⊢
      refine ⟨hmem _ (hmem x hx.1), ?_, ?_⟩
      · rw [hcube x hx.1]; exact hx.2.1
      · rw [hcube x hx.1]; exact hx.2.2
    · intro x hx y hy hxy
      simp only [A1, Finset.mem_filter] at hx hy
      have := congrArg σ hxy
      rwa [hcube x hx.1, hcube y hy.1] at this
    · intro y hy
      simp only [A0, A1, Finset.mem_filter] at hy ⊢
      refine ⟨σ y, ⟨hmem y hy.1, ?_, ?_⟩, hcube y hy.1⟩
      · rw [hcube y hy.1]; exact hy.2.1
      · rw [hcube y hy.1]; exact hy.2.2
    · intro x hx
      simp only [A1, Finset.mem_filter] at hx
      rw [hf (σ x) (hmem x hx.1), hf x hx.1]
  have hA2 : ∑ x ∈ A2, f x = ∑ x ∈ A0, f x := by
    refine Finset.sum_bij (fun x _ => σ x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [A0, A2, Finset.mem_filter] at hx ⊢
      refine ⟨hmem x hx.1, hx.2.2, ?_⟩
      rw [hcube x hx.1]
      exact hx.2.1
    · intro x hx y hy hxy
      simp only [A2, Finset.mem_filter] at hx hy
      have := congrArg (fun z => σ (σ z)) hxy
      rwa [hcube x hx.1, hcube y hy.1] at this
    · intro y hy
      simp only [A0, A2, Finset.mem_filter] at hy ⊢
      refine ⟨σ (σ y), ⟨hmem _ (hmem y hy.1), ?_, ?_⟩, hcube y hy.1⟩
      · rw [hcube y hy.1]; exact hy.2.2
      · rw [hcube y hy.1]; exact hy.2.1
    · intro x hx
      simp only [A2, Finset.mem_filter] at hx
      exact (hf x hx.1).symm
  refine ⟨∑ x ∈ A0, f x, ?_⟩
  rw [← hunion, Finset.sum_union hdisj012, Finset.sum_union hdisj01, hA1, hA2]
  ring

private theorem gauss_cubic_two (q : ℕ) (hq : q.Prime) (hq3 : q % 3 = 1)
    (h2cube : ∃ z : ZMod q, z ^ 3 = 2) :
    ∃ a b : ℕ, a ^ 2 + 27 * b ^ 2 = q := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hq_ge : 7 ≤ q := by
    have h2le := hq.two_le
    by_contra hlt
    interval_cases q <;> (try norm_num at hq) <;> (try norm_num at hq3)
  have hcardU : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [← hcardU, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
  have hord_pos : 0 < orderOf g := by omega
  have h3dvd : 3 ∣ orderOf g := by rw [hord]; omega
  have hex : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u := by
    intro u
    obtain ⟨k, hk⟩ := hg u
    let r : ℕ := (k % (orderOf g : ℤ)).toNat
    have hr : (r : ℤ) = k % (orderOf g : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
    refine ⟨r, ?_⟩
    rw [← zpow_natCast, hr, zpow_mod_orderOf]
    exact hk
  let ind : (ZMod q)ˣ → ℕ := fun u => Classical.choose (hex u)
  have hind : ∀ u, g ^ ind u = u := fun u => Classical.choose_spec (hex u)
  have hpow_eq : ∀ a b : ℕ, g ^ a = g ^ b → omegaE ^ a = omegaE ^ b := by
    intro a b hab
    have hmod : a ≡ b [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hab
    have hmod3 : a ≡ b [MOD 3] := hmod.of_dvd h3dvd
    rw [omegaE_pow_mod a, omegaE_pow_mod b, hmod3]
  let chiU : (ZMod q)ˣ → Eis := fun u => omegaE ^ ind u
  have chiU_one : chiU 1 = 1 := by
    dsimp [chiU]
    rw [hpow_eq (ind 1) 0 (by rw [hind, pow_zero]), pow_zero]
  have chiU_mul : ∀ u v : (ZMod q)ˣ, chiU (u * v) = chiU u * chiU v := by
    intro u v
    dsimp [chiU]
    rw [← pow_add]
    exact hpow_eq _ _ (by rw [hind, pow_add, hind, hind])
  have chiU_g : chiU g = omegaE := by
    dsimp [chiU]
    rw [hpow_eq (ind g) 1 (by rw [hind, pow_one]), pow_one]
  have chiU_cube : ∀ u : (ZMod q)ˣ, chiU u ^ 3 = 1 := by
    intro u
    dsimp [chiU]
    rw [← pow_mul, mul_comm, pow_mul, omegaE_cube, one_pow]
  have conj_chiU : ∀ u : (ZMod q)ˣ, conjE (chiU u) = chiU u⁻¹ := by
    intro u
    have h1 : chiU u * conjE (chiU u) = 1 := by
      dsimp [chiU]
      rw [conjE_pow, ← mul_pow, omegaE_mul_conjE, one_pow]
    have h2 : chiU u * chiU u⁻¹ = 1 := by
      rw [← chiU_mul, mul_inv_cancel, chiU_one]
    calc
      conjE (chiU u) = 1 * conjE (chiU u) := (one_mul _).symm
      _ = (chiU u⁻¹ * chiU u) * conjE (chiU u) := by rw [mul_comm (chiU u⁻¹), h2]
      _ = chiU u⁻¹ * (chiU u * conjE (chiU u)) := by rw [mul_assoc]
      _ = chiU u⁻¹ := by rw [h1, mul_one]
  let chi : ZMod q → Eis := fun x => if hx : x = 0 then 0 else chiU (Units.mk0 x hx)
  have chi_zero : chi 0 = 0 := by simp [chi]
  have chi_one : chi 1 = 1 := by
    simp only [chi, one_ne_zero, ↓reduceDIte]
    have : Units.mk0 (1 : ZMod q) one_ne_zero = 1 := by ext; simp
    rw [this, chiU_one]
  have chi_mul : ∀ x y : ZMod q, chi (x * y) = chi x * chi y := by
    intro x y
    by_cases hx : x = 0
    · subst hx; simp [chi_zero]
    by_cases hy : y = 0
    · subst hy; simp [chi_zero]
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [chi, hx, hy, hxy, ↓reduceDIte]
    have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by ext; simp
    rw [hu, chiU_mul]
  have chi_cube : ∀ {x : ZMod q}, x ≠ 0 → chi x ^ 3 = 1 := by
    intro x hx
    simp only [chi, hx, ↓reduceDIte]
    exact chiU_cube _
  have chi_neg_one : chi (-1) = 1 := by
    have hne : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have h3 : ((-1 : ZMod q)) ^ 3 = -1 := by ring
    calc
      chi (-1) = chi ((-1 : ZMod q) ^ 3) := by rw [h3]
      _ = chi (-1) ^ 3 := by rw [pow_succ, pow_succ, pow_one, chi_mul, chi_mul, pow_succ, pow_succ, pow_one]
      _ = 1 := chi_cube hne
  have chi_inv : ∀ {x : ZMod q}, x ≠ 0 → chi x⁻¹ = conjE (chi x) := by
    intro x hx
    have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
    simp only [chi, hx, hxi, ↓reduceDIte]
    rw [conj_chiU]
    congr 1
    ext
    simp
  have chi_div : ∀ {x y : ZMod q}, y ≠ 0 → chi (x / y) = chi x * conjE (chi y) := by
    intro x y hy
    rw [div_eq_mul_inv, chi_mul, chi_inv hy]
  have chi_g : chi (g : ZMod q) = omegaE := by
    simp only [chi, Units.ne_zero, ↓reduceDIte]
    have : Units.mk0 (g : ZMod q) g.ne_zero = g := by ext; rfl
    rw [this, chiU_g]
  have sum_chi : ∑ x : ZMod q, chi x = 0 := by
    apply eq_zero_of_omegaE_mul
    rw [← chi_g, Finset.mul_sum]
    have heq : (∑ x : ZMod q, chi (g : ZMod q) * chi x) = ∑ x : ZMod q, chi ((g : ZMod q) * x) :=
      Finset.sum_congr rfl (fun x _ => (chi_mul _ _).symm)
    rw [heq]
    exact Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod q) g.ne_zero) chi
  have sum_chi_sq : ∑ x : ZMod q, chi x ^ 2 = 0 := by
    apply eq_zero_of_omegaE_sq_mul
    rw [← chi_g, Finset.mul_sum]
    have heq : (∑ x : ZMod q, chi (g : ZMod q) ^ 2 * chi x ^ 2) =
        ∑ x : ZMod q, chi ((g : ZMod q) * x) ^ 2 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [chi_mul, mul_pow]
    rw [heq]
    exact Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod q) g.ne_zero) (fun x => chi x ^ 2)
  let S : Finset (ZMod q) := Finset.univ.filter (fun x => x ≠ 0 ∧ x ≠ 1)
  have hS_eq : S = (Finset.univ.erase (0 : ZMod q)).erase 1 := by
    ext x
    simp [S, and_comm]
  have hS_card : S.card = q - 2 := by
    rw [hS_eq, Finset.card_erase_of_mem (by simp), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
    omega
  have sum_S_chi : ∑ x ∈ S, chi x = -1 := by
    have h1 : ∑ x : ZMod q, chi x = chi 0 + chi 1 + ∑ x ∈ S, chi x := by
      have h01 : (Finset.univ : Finset (ZMod q)) = insert 0 (insert 1 S) := by
        ext x
        simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        tauto
      conv_lhs => rw [h01]
      rw [Finset.sum_insert (by simp [S]), Finset.sum_insert (by simp [S]), add_assoc]
    rw [sum_chi, chi_zero, chi_one, zero_add] at h1
    calc
      ∑ x ∈ S, chi x = (1 + ∑ x ∈ S, chi x) - 1 := by ring
      _ = 0 - 1 := by rw [← h1]
      _ = -1 := by ring
  have sum_S_chi_sq : ∑ x ∈ S, chi x ^ 2 = -1 := by
    have h1 : ∑ x : ZMod q, chi x ^ 2 = chi 0 ^ 2 + chi 1 ^ 2 + ∑ x ∈ S, chi x ^ 2 := by
      have h01 : (Finset.univ : Finset (ZMod q)) = insert 0 (insert 1 S) := by
        ext x
        simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        tauto
      conv_lhs => rw [h01]
      rw [Finset.sum_insert (by simp [S]), Finset.sum_insert (by simp [S]), add_assoc]
    rw [sum_chi_sq, chi_zero, chi_one, zero_pow (by norm_num), one_pow, zero_add] at h1
    calc
      ∑ x ∈ S, chi x ^ 2 = (1 + ∑ x ∈ S, chi x ^ 2) - 1 := by ring
      _ = 0 - 1 := by rw [← h1]
      _ = -1 := by ring
  let J : Eis := ∑ x ∈ S, chi x * chi (1 - x)
  have hJ_norm : J * conjE J = (q : Eis) := by
    have hprod : J * conjE J =
        ∑ p ∈ S ×ˢ S, chi (p.1 / p.2) * chi ((1 - p.1) / (1 - p.2)) := by
      dsimp [J]
      rw [conjE_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl (fun p hp => ?_)
      simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hy0 : p.2 ≠ 0 := hp.2.1
      have h1y0 : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hp.2.2.symm
      rw [conjE_mul, chi_div hy0, chi_div h1y0]
      ring
    let Diag := (S ×ˢ S).filter (fun p => p.1 = p.2)
    let Off := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
    have hdisj : Disjoint Diag Off := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Diag, Off, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hunion : Diag ∪ Off = S ×ˢ S := by
      ext p
      simp only [Diag, Off, Finset.mem_union, Finset.mem_filter]
      tauto
    have hDiag_sum : ∑ p ∈ Diag, chi (p.1 / p.2) * chi ((1 - p.1) / (1 - p.2)) = ((q - 2 : ℕ) : Eis) := by
      have heq : ∑ p ∈ Diag, chi (p.1 / p.2) * chi ((1 - p.1) / (1 - p.2)) = ∑ _p ∈ Diag, (1 : Eis) := by
        refine Finset.sum_congr rfl (fun p hp => ?_)
        simp only [Diag, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        have hy0 : p.2 ≠ 0 := hp.1.2.1
        have h1y0 : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hp.1.2.2.symm
        rw [hp.2, div_self hy0, div_self h1y0, chi_one, mul_one]
      have hcardD : Diag.card = S.card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [Diag, Finset.mem_filter, Finset.mem_product] at hp
          exact hp.1.1
        · intro p1 hp1 p2 hp2 h
          simp only [Diag, Finset.mem_filter] at hp1 hp2
          exact Prod.ext h (by rw [← hp1.2, ← hp2.2, h])
        · intro x hx
          exact ⟨(x, x), by simp [Diag, hx], rfl⟩
      rw [heq, Finset.sum_const, hcardD, hS_card, nsmul_eq_mul, mul_one]
    have hOff_bij :
        ∑ p ∈ Off, chi (p.1 / p.2) * chi ((1 - p.1) / (1 - p.2)) =
        ∑ p ∈ Off, chi p.1 * chi p.2 := by
      refine Finset.sum_bij (fun p _ => (p.1 / p.2, (1 - p.1) / (1 - p.2))) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Off, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hxy⟩
        have h1x : 1 - p.1 ≠ 0 := sub_ne_zero.mpr hx1.symm
        have h1y : 1 - p.2 ≠ 0 := sub_ne_zero.mpr hy1.symm
        refine ⟨⟨⟨div_ne_zero hx0 hy0, ?_⟩, ⟨div_ne_zero h1x h1y, ?_⟩⟩, ?_⟩
        · intro h; exact hxy ((div_eq_one_iff_eq hy0).mp h)
        · intro h
          have h' := (div_eq_one_iff_eq h1y).mp h
          exact hxy (by linear_combination -h')
        · intro h
          have h' : p.1 * (1 - p.2) = (1 - p.1) * p.2 := (div_eq_div_iff hy0 h1y).mp h
          exact hxy (by linear_combination h')
      · intro p1 hp1 p2 hp2 heq
        simp only [Off, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp1 hp2
        have he1 : p1.1 / p1.2 = p2.1 / p2.2 := congrArg Prod.fst heq
        have he2 : (1 - p1.1) / (1 - p1.2) = (1 - p2.1) / (1 - p2.2) := congrArg Prod.snd heq
        have hy1 : p1.2 ≠ 0 := hp1.1.2.1
        have hy2 : p2.2 ≠ 0 := hp2.1.2.1
        have h1y1 : 1 - p1.2 ≠ 0 := sub_ne_zero.mpr hp1.1.2.2.symm
        have h1y2 : 1 - p2.2 ≠ 0 := sub_ne_zero.mpr hp2.1.2.2.symm
        set s := p1.1 / p1.2
        set t := (1 - p1.1) / (1 - p1.2)
        have hts : t - s ≠ 0 := by
          intro h
          have hst : s = t := by linear_combination -h
          have h' : p1.1 * (1 - p1.2) = (1 - p1.1) * p1.2 := (div_eq_div_iff hy1 h1y1).mp hst
          exact hp1.2 (by linear_combination h')
        have hx1_eq : p1.1 = s * p1.2 := (div_eq_iff hy1).mp rfl
        have h1x1_eq : 1 - p1.1 = t * (1 - p1.2) := (div_eq_iff h1y1).mp rfl
        have hy1_sol : (t - s) * p1.2 = t - 1 := by linear_combination h1x1_eq + hx1_eq
        have hx2_eq : p2.1 = s * p2.2 := (div_eq_iff hy2).mp he1.symm
        have h1x2_eq : 1 - p2.1 = t * (1 - p2.2) := (div_eq_iff h1y2).mp he2.symm
        have hy2_sol : (t - s) * p2.2 = t - 1 := by linear_combination h1x2_eq + hx2_eq
        have hp2eq : p1.2 = p2.2 := mul_left_cancel₀ hts (hy1_sol.trans hy2_sol.symm)
        exact Prod.ext (by rw [hx1_eq, hx2_eq, hp2eq]) hp2eq
      · intro st hst
        simp only [Off, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hst
        rcases hst with ⟨⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩, hst_ne⟩
        have hts : st.2 - st.1 ≠ 0 := sub_ne_zero.mpr hst_ne.symm
        let y : ZMod q := (st.2 - 1) / (st.2 - st.1)
        let x : ZMod q := st.1 * y
        have hy0 : y ≠ 0 := div_ne_zero (sub_ne_zero.mpr ht1) hts
        have hy1 : y ≠ 1 := by
          intro h
          have h' := (div_eq_one_iff_eq hts).mp h
          exact hs1 (by linear_combination h')
        have hx0 : x ≠ 0 := mul_ne_zero hs0 hy0
        have h1y_eq : 1 - y = (1 - st.1) / (st.2 - st.1) := by
          dsimp [y]
          field_simp [hts]
          ring
        have h1x_eq : 1 - x = st.2 * (1 - y) := by
          dsimp [x, y]
          field_simp [hts]
          ring
        have h1y0 : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
        have hx1 : x ≠ 1 := by
          intro h
          have : 1 - x = 0 := by rw [h, sub_self]
          rw [h1x_eq] at this
          exact mul_ne_zero ht0 h1y0 this
        have hxy : x ≠ y := by
          intro h
          have : (st.1 - 1) * y = 0 := by linear_combination h
          exact mul_ne_zero (sub_ne_zero.mpr hs1) hy0 this
        refine ⟨(x, y), ?_, ?_⟩
        · simp only [Off, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hxy⟩
        · ext
          · dsimp [x]; exact mul_div_cancel_right₀ st.1 hy0
          · rw [h1x_eq]; exact mul_div_cancel_right₀ st.2 h1y0
      · intro p _; rfl
    have hOff_val : ∑ p ∈ Off, chi p.1 * chi p.2 = 2 := by
      have htot : ∑ p ∈ S ×ˢ S, chi p.1 * chi p.2 = 1 := by
        rw [Finset.sum_product, ← Finset.sum_mul_sum, sum_S_chi]
        ring
      have hdiag2 : ∑ p ∈ Diag, chi p.1 * chi p.2 = -1 := by
        have h1 : ∑ p ∈ Diag, chi p.1 * chi p.2 = ∑ x ∈ S, chi x ^ 2 := by
          refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Diag, Finset.mem_filter, Finset.mem_product] at hp
            exact hp.1.1
          · intro p1 hp1 p2 hp2 h
            simp only [Diag, Finset.mem_filter] at hp1 hp2
            exact Prod.ext h (by rw [← hp1.2, ← hp2.2, h])
          · intro x hx
            exact ⟨(x, x), by simp [Diag, hx], rfl⟩
          · intro p hp
            simp only [Diag, Finset.mem_filter] at hp
            rw [hp.2, sq]
        rw [h1, sum_S_chi_sq]
      rw [← hunion, Finset.sum_union hdisj, hdiag2] at htot
      calc
        ∑ p ∈ Off, chi p.1 * chi p.2 = (-1 + ∑ p ∈ Off, chi p.1 * chi p.2) + 1 := by ring
        _ = 1 + 1 := by rw [htot]
        _ = 2 := by ring
    rw [hprod, ← hunion, Finset.sum_union hdisj, hDiag_sum, hOff_bij, hOff_val]
    have hq2 : q - 2 + 2 = q := by omega
    calc
      ((q - 2 : ℕ) : Eis) + 2 = ((q - 2 + 2 : ℕ) : Eis) := by push_cast; rfl
      _ = (q : Eis) := by rw [hq2]
  have h2_ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hchi2 : chi (2 : ZMod q) = 1 := by
    obtain ⟨z, hz⟩ := h2cube
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by norm_num)] at hz
      exact h2_ne hz.symm
    calc
      chi (2 : ZMod q) = chi (z ^ 3) := by rw [hz]
      _ = chi z ^ 3 := by rw [pow_succ, pow_succ, pow_one, chi_mul, chi_mul, pow_succ, pow_succ, pow_one]
      _ = 1 := chi_cube hz0
  have h2dvd_im : 2 ∣ J.im := by
    dsimp [J]
    rw [Eis.im_sum]
    let h2 : ZMod q := (2 : ZMod q)⁻¹
    have hh2_mem : h2 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨inv_ne_zero h2_ne, ?_⟩
      intro h1
      have : (2 : ZMod q) = 1 := by
        have := congrArg (fun x => (2 : ZMod q) * x) h1
        simpa [h2, mul_inv_cancel₀ h2_ne] using this.symm
      have h10 : (1 : ZMod q) = 0 := by linear_combination this
      exact one_ne_zero h10
    have hf_h2 : (chi h2 * chi (1 - h2)).im = 0 := by
      have h1h2 : 1 - h2 = h2 := by
        dsimp [h2]
        field_simp [h2_ne]
        ring
      have hchih2 : chi h2 = 1 := by
        dsimp [h2]
        rw [chi_inv h2_ne, hchi2, conjE_one]
      rw [h1h2, hchih2, mul_one, Eis.one_im]
    rw [← Finset.add_sum_erase S _ hh2_mem, hf_h2, zero_add]
    refine sum_even_of_involution (S.erase h2) (fun x => (chi x * chi (1 - x)).im)
      (fun x => 1 - x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨?_, sub_ne_zero.mpr hx.2.2.symm, ?_⟩
      · intro h
        apply hx.1
        have h21 : 1 - h2 = h2 := by dsimp [h2]; field_simp [h2_ne]; ring
        linear_combination -h + h21
      · intro h
        exact hx.2.1 (by linear_combination -h)
    · intro x _; ring
    · intro x hx h
      simp only [Finset.mem_erase] at hx
      apply hx.1
      have h2x : (2 : ZMod q) * x = 1 := by linear_combination -h
      dsimp [h2]
      field_simp [h2_ne]
      linear_combination h2x
    · intro x _; rw [sub_sub_cancel, mul_comm]
  have h3dvd_im : 3 ∣ J.im := by
    dsimp [J]
    rw [Eis.im_sum]
    let σ : ZMod q → ZMod q := fun x => (1 - x)⁻¹
    let Fix := S.filter (fun x => σ x = x)
    let Move := S.filter (fun x => σ x ≠ x)
    have hdisj : Disjoint Fix Move := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Fix, Move, Finset.mem_filter] at h1 h2
      exact h2.2 h1.2
    have hunion : Fix ∪ Move = S := by
      ext x
      simp only [Fix, Move, Finset.mem_union, Finset.mem_filter]
      tauto
    have hFix0 : ∑ x ∈ Fix, (chi x * chi (1 - x)).im = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      simp only [Fix, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.1.2.symm
      have hmul : x * (1 - x) = 1 := by
        have := congrArg (fun y => y * (1 - x)) hx.2.symm
        simpa [σ, inv_mul_cancel₀ h1x] using this
      rw [← chi_mul, hmul, chi_one, Eis.one_im]
    have hσ_memS : ∀ x ∈ S, σ x ∈ S := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.symm
      refine ⟨inv_ne_zero h1x, ?_⟩
      intro h1
      have : 1 - x = 1 := by
        have := congrArg (fun y => (1 - x) * y) h1
        simpa [σ, mul_inv_cancel₀ h1x] using this.symm
      exact hx.1 (by linear_combination -this)
    have hσ2 : ∀ x ∈ S, σ (σ x) = 1 - x⁻¹ := by
      intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.symm
      dsimp [σ]
      field_simp [hx.1, h1x]
      ring
    have hσ3 : ∀ x ∈ S, σ (σ (σ x)) = x := by
      intro x hx
      have h1 := hσ2 x hx
      rw [h1]
      dsimp [σ]
      simp
    rw [← hunion, Finset.sum_union hdisj, hFix0, zero_add]
    refine sum_three_dvd_of_cycle Move (fun x => (chi x * chi (1 - x)).im) σ ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Move, Finset.mem_filter] at hx ⊢
      refine ⟨hσ_memS x hx.1, ?_⟩
      intro h
      apply hx.2
      have h' := congrArg (fun y => σ (σ y)) h
      rw [hσ3 x hx.1] at h'
      exact h'
    · intro x hx
      simp only [Move, Finset.mem_filter] at hx
      exact hσ3 x hx.1
    · intro x hx
      simp only [Move, Finset.mem_filter] at hx
      exact hx.2
    · intro x hx h
      simp only [Move, Finset.mem_filter] at hx
      have h' := congrArg σ h
      rw [hσ3 x hx.1] at h'
      exact hx.2 h'.symm
    · intro x hx
      simp only [Move, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.1.2.symm
      have hrel : σ x * (1 - σ x) = (-1) * (x * (1 - x)) * ((1 - x)⁻¹) ^ 3 := by
        dsimp [σ]
        field_simp [h1x]
        ring
      have hchi_eq : chi (σ x) * chi (1 - σ x) = chi x * chi (1 - x) := by
        have hc : chi (((1 - x)⁻¹) ^ 3) = 1 := by
          rw [pow_succ, pow_succ, pow_one, chi_mul, chi_mul]
          have := chi_cube (inv_ne_zero h1x)
          simpa [pow_succ, pow_one] using this
        rw [← chi_mul, hrel, chi_mul, chi_mul, chi_neg_one, one_mul, hc, mul_one, chi_mul]
      rw [hchi_eq]
  obtain ⟨k2, hk2⟩ := h2dvd_im
  obtain ⟨k3, hk3⟩ := h3dvd_im
  let b : ℤ := k2 - k3
  have hJb : J.im = 6 * b := by omega
  have hnorm_re : J.re ^ 2 - J.re * J.im + J.im ^ 2 = (q : ℤ) := by
    have hre := congrArg Eis.re hJ_norm
    rw [mul_conjE_re, Eis.natCast_re] at hre
    exact hre
  have hsq : (J.re - 3 * b) ^ 2 + 27 * b ^ 2 = (q : ℤ) := by
    rw [hJb] at hnorm_re
    linarith
  refine ⟨(J.re - 3 * b).natAbs, b.natAbs, ?_⟩
  zify
  rw [sq_abs, sq_abs]
  exact hsq

end OMA.P_oeis_a221902_R2_H1

theorem OMA.solution : OMA.R_oeis_a221902_R2.H1 :=
  OMA.P_oeis_a221902_R2_H1.gauss_cubic_two
