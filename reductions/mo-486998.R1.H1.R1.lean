import OMAReductions.R_mo_486998_R1

-- Reduction mo-486998.R1.H1.R1
-- Credit: @justinehler

/-!
# Wronskian Lifting, Half-Degree Parity Reduction, and Explicit Discharges (`m ≤ 5`) for `mo-486998.R1.H1`

We reduce `OMA.R_mo_486998_R1.H1` (existence of a monic separable pole polynomial `h : ℚ[X]` of
degree `m` and `2 * m` distinct rational critical points `s : Finset ℚ` satisfying
`h ∣ w' * h' - w * h''` for `w = ∏ x ∈ s, (X - C x)`) by proving unconditionally:

1. **Wronskian / Rational-Function Lifting Theorem (`wronskian_lift`)**: any pair `(g, h)` with
   `h` monic separable of degree `m` and `g' * h - g * h' = C c * ∏ x ∈ s, (X - C x)` (`c ≠ 0`,
   `s.card = 2 * m`) immediately satisfies the target divisibility `h ∣ w' * h' - w * h''`.
2. **Half-Degree Odd and Even Symmetry Lifting Theorems (`odd_symmetry_lift`, `even_symmetry_lift`)**:
   - For odd `m = 2 * k + 1`: cuts both the pole degree and critical-point count in half by lifting
     `(u, v, a)` with `v.Monic`, `v.natDegree = k`, `v.Separable`, `v.eval 0 ≠ 0`, `a : Finset ℚ`
     of `2 * k + 1` positive rationals, and
     `2 * X * u' * v - u * (v + 2 * X * v') = C c * ∏ r ∈ a, (X - C (r ^ 2))`
     to `h(X) = X * v(X ^ 2)` and `s = a ∪ (-a)`.
   - For even `m = 2 * k`: lifts `(u, v, a)` with `v.Monic`, `v.natDegree = k`, `v.Separable`,
     `v.eval 0 ≠ 0`, `a : Finset ℚ` of `2 * k` positive rationals, and
     `(u + 2 * X * u') * v - 2 * X * u * v' = C c * ∏ r ∈ a, (X - C (r ^ 2))`
     to `h(X) = v(X ^ 2)` and `s = a ∪ (-a)`.
3. **Split-Pole Vanishing-Residue Criterion (`split_pole_of_eval`)**: for split poles
   `h = ∏ a ∈ P, (X - C a)` (`P.card = m`), `h ∣ w' * h' - w * h''` reduces to the pointwise
   rational equations `w'(a) * h'(a) = w(a) * h''(a)` for all `a ∈ P`.
4. **Complete Unconditional Discharges for all `1 ≤ m ≤ 5` (rational-function degrees `2 ≤ n ≤ 6`)**:
   - `m = 1` (`h = X`, `s = {-1, 1}`),
   - `m = 2` (`h = X ^ 2 - 25`, `s = {-40, 2, 15, 23}`),
   - `m = 3` (`h = X * (X ^ 2 + 4)`, `s = {±1, ±2, ±4}`),
   - `m = 4` (Möbius-normalized integral degree-5 construction, `|s| = 8`),
   - `m = 5` (scaled Peter Müller degree-6 symmetric construction, `h = X * (X ^ 4 - 516 * X ^ 2 + 43200)`,
     `s = {±9, ±12, ±18, ±24, ±30}`).
5. **Parity Split for Remaining `m ≥ 6`**:
   - `H1`: even degrees `m = 2 * k` with `3 ≤ k`;
   - `H2`: odd degrees `m = 2 * k + 1` with `3 ≤ k`.
-/

namespace OMA.R_mo_486998_R1_H1_R1

open Polynomial Finset

/-- Remaining even pole degrees `m = 2 * k` for `k ≥ 3` (`m ≥ 6`). -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ (h : ℚ[X]) (s : Finset ℚ),
    h.Monic ∧ h.natDegree = 2 * k ∧ h.Separable ∧ s.card = 2 * (2 * k) ∧
    let w : ℚ[X] := ∏ x ∈ s, (X - C x)
    h ∣ w.derivative * h.derivative - w * h.derivative.derivative

/-- Remaining odd pole degrees `m = 2 * k + 1` for `k ≥ 3` (`m ≥ 7`). -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ (h : ℚ[X]) (s : Finset ℚ),
    h.Monic ∧ h.natDegree = 2 * k + 1 ∧ h.Separable ∧ s.card = 2 * (2 * k + 1) ∧
    let w : ℚ[X] := ∏ x ∈ s, (X - C x)
    h ∣ w.derivative * h.derivative - w * h.derivative.derivative

/-- Wronskian lifting theorem: any `(g, h)` whose Wronskian `g' * h - g * h'` is a nonzero scalar
multiple of `∏ x ∈ s, (X - C x)` automatically satisfies `h ∣ w' * h' - w * h''`. -/
theorem wronskian_lift {m : ℕ} {g h : ℚ[X]} {s : Finset ℚ} {c : ℚ}
    (hc : c ≠ 0) (hmon : h.Monic) (hdeg : h.natDegree = m) (hsep : h.Separable)
    (hcard : s.card = 2 * m)
    (hw : g.derivative * h - g * h.derivative = C c * ∏ x ∈ s, (X - C x)) :
    ∃ (h' : ℚ[X]) (s' : Finset ℚ),
      h'.Monic ∧ h'.natDegree = m ∧ h'.Separable ∧ s'.card = 2 * m ∧
      let w : ℚ[X] := ∏ x ∈ s', (X - C x)
      h' ∣ w.derivative * h'.derivative - w * h'.derivative.derivative := by
  refine ⟨h, s, hmon, hdeg, hsep, hcard, ?_⟩
  set w : ℚ[X] := ∏ x ∈ s, (X - C x)
  have hw_eq : w = C c⁻¹ * (g.derivative * h - g * h.derivative) := by
    rw [hw, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
  have hwd : w.derivative = C c⁻¹ * (g.derivative.derivative * h - g * h.derivative.derivative) := by
    rw [hw_eq]
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub]
    ring
  refine ⟨C c⁻¹ * (g.derivative.derivative * h.derivative - g.derivative * h.derivative.derivative), ?_⟩
  rw [hwd, hw_eq]
  ring

/-- Helper: separability from an explicit scaled Bézout identity `u * h + v * h' = C d` (`d ≠ 0`). -/
lemma separable_of_bezout {h u v : ℚ[X]} {d : ℚ} (hd : d ≠ 0)
    (hbez : u * h + v * h.derivative = C d) : h.Separable := by
  refine ⟨C d⁻¹ * u, C d⁻¹ * v, ?_⟩
  calc
    C d⁻¹ * u * h + C d⁻¹ * v * h.derivative = C d⁻¹ * (u * h + v * h.derivative) := by ring
    _ = C d⁻¹ * C d := by rw [hbez]
    _ = C (d⁻¹ * d) := by rw [← C_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hd, C_1]

/-- Helper: `IsCoprime p X` whenever `p.eval 0 ≠ 0`. -/
lemma isCoprime_X_of_eval_zero_ne {p : ℚ[X]} (hp0 : p.eval 0 ≠ 0) :
    IsCoprime p X := by
  have h1 : IsCoprime X p := by
    set c : ℚ := p.eval 0
    have hc : c ≠ 0 := hp0
    have hdiv : X ∣ p - C c := by
      simpa [sub_zero, c] using (dvd_iff_isRoot.mpr (by simp [c] : (p - C c).IsRoot 0))
    obtain ⟨q, hq⟩ := hdiv
    refine ⟨-C c⁻¹ * q, C c⁻¹, ?_⟩
    have hq' : p = C c + X * q := by linear_combination hq
    calc
      -C c⁻¹ * q * X + C c⁻¹ * p
          = -C c⁻¹ * q * X + C c⁻¹ * (C c + X * q) := by rw [hq']
      _ = C c⁻¹ * C c := by ring
      _ = C (c⁻¹ * c) := by rw [← C_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hc, C_1]
  exact h1.symm

/-- Helper: `v(X ^ 2)` is separable whenever `v` is separable and `v(0) ≠ 0`. -/
lemma separable_comp_X_sq {v : ℚ[X]} (hsep : v.Separable) (hv0 : v.eval 0 ≠ 0) :
    (v.comp (X ^ 2)).Separable := by
  rw [Polynomial.Separable] at hsep ⊢
  have hd : (v.comp (X ^ 2)).derivative = v.derivative.comp (X ^ 2) * (2 * X) := by
    rw [derivative_comp, derivative_X_pow]
    simp only [Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
    ring
  rw [hd]
  have h1 : IsCoprime (v.comp (X ^ 2)) (v.derivative.comp (X ^ 2)) := by
    obtain ⟨a, b, hab⟩ := hsep
    refine ⟨a.comp (X ^ 2), b.comp (X ^ 2), ?_⟩
    have := congrArg (fun q => q.comp (X ^ 2)) hab
    simpa [add_comp, mul_comp, one_comp] using this
  have h2 : IsCoprime (v.comp (X ^ 2)) (2 * X) := by
    have hv0' : (v.comp (X ^ 2)).eval 0 ≠ 0 := by simpa [eval_comp] using hv0
    have hX : IsCoprime (v.comp (X ^ 2)) X := isCoprime_X_of_eval_zero_ne hv0'
    have h2u : IsCoprime (v.comp (X ^ 2)) (C (2 : ℚ)) := by
      refine ⟨0, C (2⁻¹ : ℚ), ?_⟩
      rw [zero_mul, zero_add, ← C_mul]
      norm_num
    simpa [map_ofNat] using h2u.mul_right hX
  exact h1.mul_right h2

/-- Helper: `X * v(X ^ 2)` is separable whenever `v` is separable and `v(0) ≠ 0`. -/
lemma separable_X_mul_comp_X_sq {v : ℚ[X]} (hsep : v.Separable) (hv0 : v.eval 0 ≠ 0) :
    (X * v.comp (X ^ 2)).Separable := by
  have hv2 : (v.comp (X ^ 2)).Separable := separable_comp_X_sq hsep hv0
  have hX : (X : ℚ[X]).Separable := separable_X
  have hv0' : (v.comp (X ^ 2)).eval 0 ≠ 0 := by simpa [eval_comp] using hv0
  have hcop : IsCoprime X (v.comp (X ^ 2)) := (isCoprime_X_of_eval_zero_ne hv0').symm
  exact hX.mul hv2 hcop

/-- Helper: symmetric union `a ∪ (-a)` of positive rationals has cardinality `2 * a.card`
and linear product `(∏ r ∈ a, (X - C (r ^ 2))).comp (X ^ 2)`. -/
lemma symm_finset_props (a : Finset ℚ) (hpos : ∀ r ∈ a, 0 < r) :
    let s : Finset ℚ := a ∪ a.image (fun r => -r)
    s.card = 2 * a.card ∧
    (∏ x ∈ s, (X - C x)) = (∏ r ∈ a, (X - C (r ^ 2))).comp (X ^ 2) := by
  intro s
  have hdisj : Disjoint a (a.image (fun r => -r)) := by
    rw [Finset.disjoint_left]
    intro x hxa hxim
    obtain ⟨y, hya, rfl⟩ := Finset.mem_image.mp hxim
    have hx := hpos (-y) hxa
    have hy := hpos y hya
    linarith
  have hinj : Set.InjOn (fun r : ℚ => -r) (a : Set ℚ) := fun x _ y _ h => neg_inj.mp h
  have hcard : s.card = 2 * a.card := by
    dsimp [s]
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
    omega
  refine ⟨hcard, ?_⟩
  dsimp [s]
  rw [Finset.prod_union hdisj, Finset.prod_image hinj, ← Finset.prod_mul_distrib,
    Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [sub_comp, X_comp, C_comp]
  simp only [map_neg, map_pow]
  ring

/-- Half-degree lifting theorem for odd pole degrees `m = 2 * k + 1`. -/
theorem odd_symmetry_lift {k : ℕ} {u v : ℚ[X]} {a : Finset ℚ} {c : ℚ}
    (hc : c ≠ 0) (hvmon : v.Monic) (hvdeg : v.natDegree = k) (hvsep : v.Separable)
    (hv0 : v.eval 0 ≠ 0) (hacard : a.card = 2 * k + 1) (hpos : ∀ r ∈ a, 0 < r)
    (hw : 2 * X * u.derivative * v - u * (v + 2 * X * v.derivative) =
      C c * ∏ r ∈ a, (X - C (r ^ 2))) :
    ∃ (h : ℚ[X]) (s : Finset ℚ),
      h.Monic ∧ h.natDegree = 2 * k + 1 ∧ h.Separable ∧ s.card = 2 * (2 * k + 1) ∧
      let w : ℚ[X] := ∏ x ∈ s, (X - C x)
      h ∣ w.derivative * h.derivative - w * h.derivative.derivative := by
  let h : ℚ[X] := X * v.comp (X ^ 2)
  let g : ℚ[X] := u.comp (X ^ 2)
  let s : Finset ℚ := a ∪ a.image (fun r => -r)
  have hmon_comp : (v.comp (X ^ 2)).Monic := hvmon.comp (monic_X_pow 2) (by simp)
  have hmon : h.Monic := monic_X.mul hmon_comp
  have hdeg_comp : (v.comp (X ^ 2)).natDegree = 2 * k := by
    rw [natDegree_comp, hvdeg, natDegree_X_pow]
    omega
  have hdeg : h.natDegree = 2 * k + 1 := by
    dsimp [h]
    rw [natDegree_X_mul hmon_comp.ne_zero, hdeg_comp]
  have hsep : h.Separable := separable_X_mul_comp_X_sq hvsep hv0
  obtain ⟨hcard, hprod⟩ := symm_finset_props a hpos
  have hscard : s.card = 2 * (2 * k + 1) := by rw [hcard, hacard]
  have hwr : g.derivative * h - g * h.derivative = C c * ∏ x ∈ s, (X - C x) := by
    rw [hprod]
    have hcomp := congrArg (fun q => q.comp (X ^ 2)) hw
    simp only [sub_comp, mul_comp, add_comp, C_comp, X_comp, ofNat_comp] at hcomp
    dsimp [g, h]
    rw [derivative_comp, derivative_mul, derivative_X, one_mul, derivative_comp,
      derivative_X_pow]
    simp only [Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
    linear_combination hcomp
  exact wronskian_lift hc hmon hdeg hsep hscard hwr

/-- Half-degree lifting theorem for even pole degrees `m = 2 * k`. -/
theorem even_symmetry_lift {k : ℕ} {u v : ℚ[X]} {a : Finset ℚ} {c : ℚ}
    (hc : c ≠ 0) (hvmon : v.Monic) (hvdeg : v.natDegree = k) (hvsep : v.Separable)
    (hv0 : v.eval 0 ≠ 0) (hacard : a.card = 2 * k) (hpos : ∀ r ∈ a, 0 < r)
    (hw : (u + 2 * X * u.derivative) * v - 2 * X * u * v.derivative =
      C c * ∏ r ∈ a, (X - C (r ^ 2))) :
    ∃ (h : ℚ[X]) (s : Finset ℚ),
      h.Monic ∧ h.natDegree = 2 * k ∧ h.Separable ∧ s.card = 2 * (2 * k) ∧
      let w : ℚ[X] := ∏ x ∈ s, (X - C x)
      h ∣ w.derivative * h.derivative - w * h.derivative.derivative := by
  let h : ℚ[X] := v.comp (X ^ 2)
  let g : ℚ[X] := X * u.comp (X ^ 2)
  let s : Finset ℚ := a ∪ a.image (fun r => -r)
  have hmon : h.Monic := hvmon.comp (monic_X_pow 2) (by simp)
  have hdeg : h.natDegree = 2 * k := by
    dsimp [h]
    rw [natDegree_comp, hvdeg, natDegree_X_pow]
    omega
  have hsep : h.Separable := separable_comp_X_sq hvsep hv0
  obtain ⟨hcard, hprod⟩ := symm_finset_props a hpos
  have hscard : s.card = 2 * (2 * k) := by rw [hcard, hacard]
  have hwr : g.derivative * h - g * h.derivative = C c * ∏ x ∈ s, (X - C x) := by
    rw [hprod]
    have hcomp := congrArg (fun q => q.comp (X ^ 2)) hw
    simp only [sub_comp, mul_comp, add_comp, C_comp, X_comp, ofNat_comp] at hcomp
    dsimp [g, h]
    rw [derivative_mul, derivative_X, one_mul, derivative_comp, derivative_comp,
      derivative_X_pow]
    simp only [Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
    linear_combination hcomp
  exact wronskian_lift hc hmon hdeg hsep hscard hwr

/-- Split-pole vanishing-residue criterion: for `h = ∏ a ∈ P, (X - C a)`, the divisibility
`h ∣ w' * h' - w * h''` holds whenever `w'(a) * h'(a) = w(a) * h''(a)` for all `a ∈ P`. -/
theorem split_pole_of_eval {m : ℕ} {P s : Finset ℚ}
    (hPcard : P.card = m) (hscard : s.card = 2 * m)
    (heval :
      let h : ℚ[X] := ∏ a ∈ P, (X - C a)
      let w : ℚ[X] := ∏ x ∈ s, (X - C x)
      ∀ a ∈ P, w.derivative.eval a * h.derivative.eval a =
        w.eval a * h.derivative.derivative.eval a) :
    ∃ (h : ℚ[X]) (s' : Finset ℚ),
      h.Monic ∧ h.natDegree = m ∧ h.Separable ∧ s'.card = 2 * m ∧
      let w : ℚ[X] := ∏ x ∈ s', (X - C x)
      h ∣ w.derivative * h.derivative - w * h.derivative.derivative := by
  let h : ℚ[X] := ∏ a ∈ P, (X - C a)
  let w : ℚ[X] := ∏ x ∈ s, (X - C x)
  have hmon : h.Monic := monic_prod_X_sub_C id P
  have hdeg : h.natDegree = m := (natDegree_finsetProd_X_sub_C_eq_card P id).trans hPcard
  have hsep : h.Separable := (separable_prod_X_sub_C_iff' (f := id)).mpr (fun _ _ _ _ h => h)
  refine ⟨h, s, hmon, hdeg, hsep, hscard, ?_⟩
  change h ∣ w.derivative * h.derivative - w * h.derivative.derivative
  dsimp only [h]
  refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) (fun a ha => ?_)
  · refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    calc
      C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
          = C (b - a)⁻¹ * C (b - a) := by simp only [map_sub]; ring
      _ = C ((b - a)⁻¹ * (b - a)) := by rw [← C_mul]
      _ = 1 := by rw [inv_mul_cancel₀ hne, C_1]
  · rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_mul, eval_mul, sub_eq_zero]
    exact heval a ha

/-- Unconditional discharge for `m = 1` (`h = X`, `s = {-1, 1}`). -/
theorem target_1 :
    ∃ (h : ℚ[X]) (s : Finset ℚ),
      h.Monic ∧ h.natDegree = 1 ∧ h.Separable ∧ s.card = 2 * 1 ∧
      let w : ℚ[X] := ∏ x ∈ s, (X - C x)
      h ∣ w.derivative * h.derivative - w * h.derivative.derivative := by
  have h := odd_symmetry_lift (k := 0) (u := X + 1) (v := 1) (a := {1}) (c := 1)
    one_ne_zero monic_one natDegree_one separable_one (by simp) (by simp)
    (by intro r hr; simp at hr; linarith)
    (by
      simp only [Finset.prod_singleton, derivative_add, derivative_X, derivative_one, add_zero,
        C_1, one_mul, one_pow]
      ring)
  simpa using h

/-- Unconditional discharge for `m = 2` (`h = X ^ 2 - 25`, `s = {-40, 2, 15, 23}`). -/
theorem target_2 :
    ∃ (h : ℚ[X]) (s : Finset ℚ),
      h.Monic ∧ h.natDegree = 2 ∧ h.Separable ∧ s.card = 2 * 2 ∧
      let w : ℚ[X] := ∏ x ∈ s, (X - C x)
      h ∣ w.derivative * h.derivative - w * h.derivative.derivative := by
  let h : ℚ[X] := X ^ 2 - 25
  let g : ℚ[X] := X ^ 3 + 1104 * X - 8075
  let s : Finset ℚ := {-40, 2, 15, 23}
  have hmon : h.Monic := by
    dsimp [h]
    exact monic_X_pow_sub (by compute_degree!)
  have hdeg : h.natDegree = 2 := by
    dsimp [h]
    compute_degree!
  have hsep : h.Separable := by
    refine separable_of_bezout (u := -2) (v := X) (d := 50) (by norm_num) ?_
    dsimp [h]
    simp only [derivative_sub, derivative_X_pow, derivative_ofNat, sub_zero,
      Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
    ring
  have hcard : s.card = 2 * 2 := by decide
  have hw : g.derivative * h - g * h.derivative = C 1 * ∏ x ∈ s, (X - C x) := by
    dsimp [g, h, s]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat, C_1, one_mul, Nat.cast_ofNat, map_neg, map_ofNat, Nat.reduceSub, pow_one]
    ring
  exact wronskian_lift one_ne_zero hmon hdeg hsep hcard hw

/-- Unconditional discharge for `m = 3` (`h = X * (X ^ 2 + 4)`, `s = {±1, ±2, ±4}`). -/
theorem target_3 :
    ∃ (h : ℚ[X]) (s : Finset ℚ),
      h.Monic ∧ h.natDegree = 3 ∧ h.Separable ∧ s.card = 2 * 3 ∧
      let w : ℚ[X] := ∏ x ∈ s, (X - C x)
      h ∣ w.derivative * h.derivative - w * h.derivative.derivative := by
  let u : ℚ[X] := X ^ 2 + 33 * X + 16
  let v : ℚ[X] := X + C 4
  let a : Finset ℚ := {1, 2, 4}
  have hvmon : v.Monic := monic_X_add_C 4
  have hvdeg : v.natDegree = 1 := natDegree_X_add_C 4
  have hvsep : v.Separable := separable_X_add_C 4
  have hv0 : v.eval 0 ≠ 0 := by simp [v]
  have hacard : a.card = 2 * 1 + 1 := by decide
  have hpos : ∀ r ∈ a, 0 < r := by
    intro r hr
    simp only [a, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  have hw : 2 * X * u.derivative * v - u * (v + 2 * X * v.derivative) =
      C 1 * ∏ r ∈ a, (X - C (r ^ 2)) := by
    dsimp [u, v, a]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat, one_mul, Nat.cast_ofNat, map_pow, map_one, map_ofNat,
      Nat.reduceSub, pow_one]
    ring
  exact odd_symmetry_lift one_ne_zero hvmon hvdeg hvsep hv0 hacard hpos hw

/-- Unconditional discharge for `m = 4` (Möbius-normalized integral degree-5 construction, `|s| = 8`). -/
theorem target_4 :
    ∃ (h : ℚ[X]) (s : Finset ℚ),
      h.Monic ∧ h.natDegree = 4 ∧ h.Separable ∧ s.card = 2 * 4 ∧
      let w : ℚ[X] := ∏ x ∈ s, (X - C x)
      h ∣ w.derivative * h.derivative - w * h.derivative.derivative := by
  let h : ℚ[X] := X ^ 4 + 370 * X ^ 3 - 40740 * X ^ 2 - 22799700 * X - 870534000
  let g : ℚ[X] := -1175 * X ^ 5 - 469140 * X ^ 4 - 29282400 * X ^ 3 + 4297104000 * X ^ 2
  let s : Finset ℚ := {-420, -348, -210, -140, -84, 0, 42, 420}
  have hmon : h.Monic := by
    have heq : h = X ^ 4 + (370 * X ^ 3 - 40740 * X ^ 2 - 22799700 * X - 870534000) := by
      dsimp [h]; ring
    rw [heq]
    exact monic_X_pow_add (by compute_degree!)
  have hdeg : h.natDegree = 4 := by
    dsimp [h]
    compute_degree!
  have hsep : h.Separable := by
    let uB : ℚ[X] := 9641488 * X ^ 2 - 2284227900 * X - 5450903310
    let vB : ℚ[X] := -2410372 * X ^ 3 + 348097565 * X ^ 2 + 165156009930 * X - 20283879095550
    refine separable_of_bezout (u := uB) (v := vB) (d := 467211554876878875000) (by norm_num) ?_
    dsimp [uB, vB, h]
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat, zero_mul, zero_add, sub_zero, mul_one,
      Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
    ring
  have hcard : s.card = 2 * 4 := by decide
  have hw : g.derivative * h - g * h.derivative = C (-1175) * ∏ x ∈ s, (X - C x) := by
    dsimp [g, h, s]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_X_pow,
      derivative_X, derivative_ofNat, zero_mul, zero_add, sub_zero, mul_one,
      Nat.cast_ofNat, map_neg, map_zero, map_ofNat, Nat.reduceSub, pow_one]
    ring
  exact wronskian_lift (by norm_num : (-1175 : ℚ) ≠ 0) hmon hdeg hsep hcard hw

/-- Unconditional discharge for `m = 5` (scaled Peter Müller degree-6 symmetric construction,
`h = X * (X ^ 4 - 516 * X ^ 2 + 43200)`, `s = {±9, ±12, ±18, ±24, ±30}`). -/
theorem target_5 :
    ∃ (h : ℚ[X]) (s : Finset ℚ),
      h.Monic ∧ h.natDegree = 5 ∧ h.Separable ∧ s.card = 2 * 5 ∧
      let w : ℚ[X] := ∏ x ∈ s, (X - C x)
      h ∣ w.derivative * h.derivative - w * h.derivative.derivative := by
  let u : ℚ[X] := X ^ 3 + 477 * X ^ 2 - 481140 * X + 45349632
  let v : ℚ[X] := X ^ 2 - 516 * X + 43200
  let a : Finset ℚ := {9, 12, 18, 24, 30}
  have hvmon : v.Monic := by
    have heq : v = X ^ 2 + (-(516 * X) + 43200) := by dsimp [v]; ring
    rw [heq]
    exact monic_X_pow_add (by compute_degree!)
  have hvdeg : v.natDegree = 2 := by
    dsimp [v]
    compute_degree!
  have hvsep : v.Separable := by
    refine separable_of_bezout (u := -2) (v := X - 258) (d := 46728) (by norm_num) ?_
    dsimp [v]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat, zero_mul, zero_add, add_zero, mul_one,
      Nat.cast_ofNat, map_ofNat, Nat.reduceSub, pow_one]
    ring
  have hv0 : v.eval 0 ≠ 0 := by simp [v]
  have hacard : a.card = 2 * 2 + 1 := by decide
  have hpos : ∀ r ∈ a, 0 < r := by
    intro r hr
    simp only [a, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hw : 2 * X * u.derivative * v - u * (v + 2 * X * v.derivative) =
      C 1 * ∏ r ∈ a, (X - C (r ^ 2)) := by
    dsimp [u, v, a]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_X,
      derivative_ofNat, zero_mul, zero_add, add_zero, mul_one,
      C_1, one_mul, Nat.cast_ofNat, map_pow, map_ofNat, Nat.reduceSub, pow_one]
    ring
  exact odd_symmetry_lift one_ne_zero hvmon hvdeg hvsep hv0 hacard hpos hw

theorem main : H1 → H2 → OMA.R_mo_486998_R1.H1 := by
  intro hEven hOdd m hm
  rcases m with _ | _ | _ | _ | _ | _ | m
  · omega
  · exact target_1
  · exact target_2
  · exact target_3
  · exact target_4
  · exact target_5
  · by_cases hp : (m + 6) % 2 = 0
    · have hk : 3 ≤ (m + 6) / 2 := by omega
      have heq : 2 * ((m + 6) / 2) = m + 6 := by omega
      simpa [heq] using hEven ((m + 6) / 2) hk
    · have hk : 3 ≤ (m + 6) / 2 := by omega
      have heq : 2 * ((m + 6) / 2) + 1 = m + 6 := by omega
      simpa [heq] using hOdd ((m + 6) / 2) hk

end OMA.R_mo_486998_R1_H1_R1
