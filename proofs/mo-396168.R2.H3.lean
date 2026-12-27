import OMAReductions.R_mo_396168_R2

/-!
# Proof of `OMA.R_mo_396168_R2.H3`

Proves `ExactOnFibers U K` for any bounded complex `K` on a smooth toric variety `(X, u)`
orthogonal to the `l` twists `L d` (`0 ≤ d < l`).
-/

open MvPolynomial
open OMA.S_mo_396168
open scoped Classical

section RegularAlgebra

variable {m : ℕ}

private lemma isHomogeneous_eval_smul {σ : Type*} [Fintype σ] {d : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous d) (c : ℂ) (x : σ → ℂ) :
    eval (c • x) P = c ^ d * eval x P := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i : σ, s i = d := by
    have hdeg := hP (MvPolynomial.mem_support_iff.mp hs)
    have hsum : ∑ i ∈ s.support, s i = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
    rw [← hsum]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      simpa [Finsupp.mem_support_iff] using hi
  have hprod : (∏ i : σ, (c • x) i ^ s i) = c ^ d * ∏ i : σ, x i ^ s i := by
    calc
      (∏ i : σ, (c • x) i ^ s i)
          = ∏ i : σ, (c ^ s i * x i ^ s i) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              simp [Pi.smul_apply, smul_eq_mul, mul_pow]
      _ = (∏ i : σ, c ^ s i) * (∏ i : σ, x i ^ s i) := Finset.prod_mul_distrib
      _ = c ^ (∑ i : σ, s i) * (∏ i : σ, x i ^ s i) := by
              rw [Finset.prod_pow_eq_pow_sum]
      _ = c ^ d * ∏ i : σ, x i ^ s i := by rw [hd]
  rw [hprod]
  ring

private lemma eval_bind₁_eq {σ τ : Type*} (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ)
    (x : τ → ℂ) :
    eval x (bind₁ f P) = eval (fun i => eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [bind₁_C_right, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, bind₁_X_right, eval_X, hp]

private lemma isHomogeneous_sum {σ ι : Type*} (S : Finset ι) {d : ℕ}
    (f : ι → MvPolynomial σ ℂ) (hf : ∀ i ∈ S, (f i).IsHomogeneous d) :
    (∑ i ∈ S, f i).IsHomogeneous d := by
  induction S using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_zero σ ℂ d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma reg_mono {U V : Set (Coord m)} {f : Coord m → ℂ} (hVU : V ⊆ U) (hf : Reg U f) :
    Reg V f := by
  intro x hx
  obtain ⟨d, P, Q, hP, hQ, hQx, hEq⟩ := hf x (hVU hx)
  exact ⟨d, P, Q, hP, hQ, hQx, fun y hy hQy => hEq y (hVU hy) hQy⟩

private lemma reg_const (U : Set (Coord m)) (c : ℂ) : Reg U (fun _ => c) := by
  intro _ _
  refine ⟨0, C c, 1, isHomogeneous_C _ c, isHomogeneous_one _ _, ?_, ?_⟩
  · simp
  · intro _ _ _; simp

private lemma reg_zero (U : Set (Coord m)) : Reg U (fun _ => 0) := reg_const U 0

private lemma reg_add {U : Set (Coord m)} {f g : Coord m → ℂ}
    (hf : Reg U f) (hg : Reg U g) : Reg U (fun x => f x + g x) := by
  intro x hx
  obtain ⟨d₁, P₁, Q₁, hP₁, hQ₁, hQ₁x, hEq₁⟩ := hf x hx
  obtain ⟨d₂, P₂, Q₂, hP₂, hQ₂, hQ₂x, hEq₂⟩ := hg x hx
  refine ⟨d₁ + d₂, P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂,
    (hP₁.mul hQ₂).add (by simpa [add_comm] using hP₂.mul hQ₁), hQ₁.mul hQ₂, ?_, ?_⟩
  · simp [hQ₁x, hQ₂x]
  · intro y hy hQ
    simp only [map_mul, map_add] at hQ ⊢
    have h₁ : eval y Q₁ ≠ 0 := left_ne_zero_of_mul hQ
    have h₂ : eval y Q₂ ≠ 0 := right_ne_zero_of_mul hQ
    have e₁ := hEq₁ y hy h₁
    have e₂ := hEq₂ y hy h₂
    linear_combination eval y Q₂ * e₁ + eval y Q₁ * e₂

private lemma reg_mul {U : Set (Coord m)} {f g : Coord m → ℂ}
    (hf : Reg U f) (hg : Reg U g) : Reg U (fun x => f x * g x) := by
  intro x hx
  obtain ⟨d₁, P₁, Q₁, hP₁, hQ₁, hQ₁x, hEq₁⟩ := hf x hx
  obtain ⟨d₂, P₂, Q₂, hP₂, hQ₂, hQ₂x, hEq₂⟩ := hg x hx
  refine ⟨d₁ + d₂, P₁ * P₂, Q₁ * Q₂, hP₁.mul hP₂, hQ₁.mul hQ₂, ?_, ?_⟩
  · simp [hQ₁x, hQ₂x]
  · intro y hy hQ
    simp only [map_mul] at hQ ⊢
    have h₁ : eval y Q₁ ≠ 0 := left_ne_zero_of_mul hQ
    have h₂ : eval y Q₂ ≠ 0 := right_ne_zero_of_mul hQ
    have e₁ := hEq₁ y hy h₁
    have e₂ := hEq₂ y hy h₂
    calc
      (f y * g y) * (eval y Q₁ * eval y Q₂)
          = (f y * eval y Q₁) * (g y * eval y Q₂) := by ring
      _ = eval y P₁ * eval y P₂ := by rw [e₁, e₂]

private lemma reg_smul {U : Set (Coord m)} (c : ℂ) {f : Coord m → ℂ} (hf : Reg U f) :
    Reg U (fun x => c * f x) :=
  reg_mul (reg_const U c) hf

private lemma reg_sub {U : Set (Coord m)} {f g : Coord m → ℂ}
    (hf : Reg U f) (hg : Reg U g) : Reg U (fun x => f x - g x) := by
  have h : (fun x => f x - g x) = (fun x => f x + (-1 : ℂ) * g x) := by
    ext x; ring
  rw [h]
  exact reg_add hf (reg_smul (-1) hg)

private lemma reg_sum {ι : Type*} (s : Finset ι) {U : Set (Coord m)}
    (f : ι → Coord m → ℂ) (hf : ∀ i ∈ s, Reg U (f i)) :
    Reg U (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using reg_zero U
  | insert a s ha ih =>
    have hfn : (fun x => ∑ i ∈ insert a s, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]
    exact reg_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma regMat_mono {r s : ℕ} {U V : Set (Coord m)} {f : Coord m → Mat r s}
    (hVU : V ⊆ U) (hf : RegMat U f) : RegMat V f :=
  fun i j => reg_mono hVU (hf i j)

private lemma regMat_zero {r s : ℕ} (U : Set (Coord m)) : RegMat U (fun _ => (0 : Mat r s)) :=
  fun _ _ => reg_zero U

private lemma regMat_add {r s : ℕ} {U : Set (Coord m)} {f g : Coord m → Mat r s}
    (hf : RegMat U f) (hg : RegMat U g) : RegMat U (fun x => f x + g x) :=
  fun i j => reg_add (hf i j) (hg i j)

private lemma regMat_sub {r s : ℕ} {U : Set (Coord m)} {f g : Coord m → Mat r s}
    (hf : RegMat U f) (hg : RegMat U g) : RegMat U (fun x => f x - g x) :=
  fun i j => reg_sub (hf i j) (hg i j)

private lemma regMat_smul {r s : ℕ} {U : Set (Coord m)} (c : ℂ) {f : Coord m → Mat r s}
    (hf : RegMat U f) : RegMat U (fun x => c • f x) :=
  fun i j => reg_smul c (hf i j)

private lemma regMat_mul {r s t : ℕ} {U : Set (Coord m)}
    {f : Coord m → Mat r s} {g : Coord m → Mat s t}
    (hf : RegMat U f) (hg : RegMat U g) : RegMat U (fun x => f x * g x) := by
  intro i k
  have h : (fun x => (f x * g x) i k) = (fun x => ∑ j : Fin s, f x i j * g x j k) := by
    ext x; simp [Matrix.mul_apply]
  rw [h]
  exact reg_sum Finset.univ _ (fun j _ => reg_mul (hf i j) (hg j k))

private lemma regMat_sum {ι : Type*} {r s : ℕ} (S : Finset ι) {U : Set (Coord m)}
    (f : ι → Coord m → Mat r s) (hf : ∀ a ∈ S, RegMat U (f a)) :
    RegMat U (fun x => ∑ a ∈ S, f a x) := by
  intro i j
  have h : (fun x => (∑ a ∈ S, f a x) i j) = (fun x => ∑ a ∈ S, f a x i j) := by
    ext x; simp [Matrix.sum_apply]
  rw [h]
  exact reg_sum S _ (fun a ha => hf a ha i j)

private lemma projectiveClosure_smul {n : ℕ} {a : Fin m → Fin n → ℤ}
    {x : Coord m} (hx : x ∈ ProjectiveClosure a) {c : ℂ} (hc : c ≠ 0) :
    c • x ∈ ProjectiveClosure a := by
  refine ⟨smul_ne_zero hc hx.1, fun d P hP hvan => ?_⟩
  rw [isHomogeneous_eval_smul hP c x, hx.2 d P hP hvan, mul_zero]

private lemma reg_smul_eq {U : Set (Coord m)} {h : Coord m → ℂ}
    (hU : ∀ x ∈ U, ∀ c : ℂ, c ≠ 0 → c • x ∈ U) (hh : Reg U h)
    {x : Coord m} (hx : x ∈ U) {c : ℂ} (hc : c ≠ 0) :
    h (c • x) = h x := by
  obtain ⟨d, P, Q, hP, hQ, hQx, hEq⟩ := hh x hx
  have h1 : h x * eval x Q = eval x P := hEq x hx hQx
  have hQcx : eval (c • x) Q ≠ 0 := by
    rw [isHomogeneous_eval_smul hQ c x]
    exact mul_ne_zero (pow_ne_zero d hc) hQx
  have h2 : h (c • x) * eval (c • x) Q = eval (c • x) P := hEq (c • x) (hU x hx c hc) hQcx
  rw [isHomogeneous_eval_smul hQ c x, isHomogeneous_eval_smul hP c x] at h2
  have hcd : c ^ d * eval x Q ≠ 0 := mul_ne_zero (pow_ne_zero d hc) hQx
  apply mul_right_cancel₀ hcd
  calc
    h (c • x) * (c ^ d * eval x Q) = c ^ d * eval x P := h2
    _ = c ^ d * (h x * eval x Q) := by rw [h1]
    _ = h x * (c ^ d * eval x Q) := by ring

end RegularAlgebra

section ChartNullstellensatz

private lemma one_mem_ideal_of_no_common_zero {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (hEmpty : ∀ t : Coord n, ∃ q ∈ I, eval t q ≠ 0) :
    (1 : MvPolynomial (Fin n) ℂ) ∈ I := by
  have hZL : MvPolynomial.zeroLocus ℂ I = ∅ := by
    ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ht
    obtain ⟨q, hqI, hqt⟩ := hEmpty t
    have : eval t q = 0 := by
      have := ht q hqI
      simpa using this
    exact hqt this
  have hrad := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℂ) (K := ℂ) I
  rw [hZL] at hrad
  have h1rad : (1 : MvPolynomial (Fin n) ℂ) ∈ I.radical := by
    rw [← hrad]
    intro x hx
    exact False.elim hx
  obtain ⟨k, hk⟩ := h1rad
  simpa using hk

private lemma reg_pullback_is_poly {m n : ℕ} {U : Set (Coord m)}
    {g : Coord n → Coord m} (hgP : PolyMap g) (hgU : ∀ t, g t ∈ U)
    {h : Coord m → ℂ} (hh : Reg U h) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ t : Coord n, h (g t) = eval t P := by
  choose G hG using hgP
  have h_loc : ∀ t : Coord n, ∃ p q : MvPolynomial (Fin n) ℂ,
      eval t q ≠ 0 ∧ ∀ s : Coord n, eval s q ≠ 0 → h (g s) * eval s q = eval s p := by
    intro t
    obtain ⟨d, P, Q, _, _, hQt, hEq⟩ := hh (g t) (hgU t)
    refine ⟨bind₁ G P, bind₁ G Q, ?_, ?_⟩
    · have hge : (fun j => eval t (G j)) = g t := funext fun j => (hG j t).symm
      rw [eval_bind₁_eq, hge]; exact hQt
    · intro s hs
      have hge : (fun j => eval s (G j)) = g s := funext fun j => (hG j s).symm
      simp only [eval_bind₁_eq, hge] at hs ⊢
      exact hEq (g s) (hgU s) hs
  choose p q hqt hEq using h_loc
  have hcross : ∀ t₁ t₂ : Coord n, p t₁ * q t₂ = p t₂ * q t₁ := by
    intro t₁ t₂
    have hR : (p t₁ * q t₂ - p t₂ * q t₁) * q t₁ * q t₂ = 0 := by
      apply MvPolynomial.funext
      intro s
      simp only [map_mul, map_sub, map_zero]
      by_cases h1 : eval s (q t₁) = 0
      · simp [h1]
      · by_cases h2 : eval s (q t₂) = 0
        · simp [h2]
        · have e1 := hEq t₁ s h1
          have e2 := hEq t₂ s h2
          have hcm : eval s (p t₁) * eval s (q t₂) = eval s (p t₂) * eval s (q t₁) := by
            rw [← e1, ← e2]; ring
          rw [hcm, sub_self, zero_mul, zero_mul]
    have hq1 : q t₁ ≠ 0 := fun h0 => hqt t₁ (by simp [h0])
    have hq2 : q t₂ ≠ 0 := fun h0 => hqt t₂ (by simp [h0])
    have hsub : p t₁ * q t₂ - p t₂ * q t₁ = 0 := by
      rcases mul_eq_zero.mp hR with h1 | h2
      · rcases mul_eq_zero.mp h1 with h3 | h4
        · exact h3
        · exact absurd h4 hq1
      · exact absurd h2 hq2
    exact sub_eq_zero.mp hsub
  have h1I : (1 : MvPolynomial (Fin n) ℂ) ∈ Submodule.span (MvPolynomial (Fin n) ℂ) (Set.range q) :=
    one_mem_ideal_of_no_common_zero _ fun t => ⟨q t, Ideal.subset_span ⟨t, rfl⟩, hqt t⟩
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1I
  obtain ⟨c, hc⟩ := h1I
  have hc1 : c.sum (fun t r => r * q t) = 1 := by simpa [smul_eq_mul] using hc
  let P : MvPolynomial (Fin n) ℂ := c.sum (fun t r => r * p t)
  refine ⟨P, fun s => ?_⟩
  have hpoly_eq : p s = P * q s := by
    calc
      p s = p s * 1 := (mul_one _).symm
      _ = p s * c.sum (fun t r => r * q t) := by rw [hc1]
      _ = c.sum (fun t r => p s * (r * q t)) := Finsupp.mul_sum _ _
      _ = c.sum (fun t r => r * (p s * q t)) := Finsupp.sum_congr fun t _ => by ring
      _ = c.sum (fun t r => r * (p t * q s)) := Finsupp.sum_congr fun t _ => by rw [hcross t s]
      _ = c.sum (fun t r => (r * p t) * q s) := Finsupp.sum_congr fun t _ => by ring
      _ = P * q s := (Finsupp.sum_mul _ _).symm
  have hqs : eval s (q s) ≠ 0 := hqt s
  apply mul_right_cancel₀ hqs
  calc
    h (g s) * eval s (q s) = eval s (p s) := hEq s s hqs
    _ = eval s (P * q s) := congrArg (eval s) hpoly_eq
    _ = eval s P * eval s (q s) := map_mul _ _ _

private lemma poly_pushforward_is_reg {m n : ℕ} {U : Set (Coord m)} {u₀ : Fin m}
    (hU : ∀ x ∈ U, x u₀ ≠ 0) {f : Coord m → Coord n} (hfP : PolyMap f)
    (P : MvPolynomial (Fin n) ℂ) :
    Reg U (fun x => eval (f ((x u₀)⁻¹ • x)) P) := by
  choose F hF using hfP
  let R : MvPolynomial (Fin m) ℂ := bind₁ F P
  let D : ℕ := R.totalDegree
  let Rhom : MvPolynomial (Fin m) ℂ :=
    ∑ k ∈ Finset.range (D + 1), homogeneousComponent k R * (X u₀) ^ (D - k)
  let Q : MvPolynomial (Fin m) ℂ := (X u₀) ^ D
  have hRhom : Rhom.IsHomogeneous D := by
    apply isHomogeneous_sum
    intro k hk
    have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := homogeneousComponent_isHomogeneous k R
    have h2 := (isHomogeneous_X ℂ u₀).pow (D - k)
    simpa [one_mul, Nat.add_sub_of_le hkD] using h1.mul h2
  have hQ : Q.IsHomogeneous D := by
    simpa [one_mul] using (isHomogeneous_X ℂ u₀).pow D
  intro x hx
  refine ⟨D, Rhom, Q, hRhom, hQ, ?_, ?_⟩
  · simp [Q, hU x hx]
  · intro y hy _
    dsimp only
    have hyu : y u₀ ≠ 0 := hU y hy
    have hfe : (fun j => eval ((y u₀)⁻¹ • y) (F j)) = f ((y u₀)⁻¹ • y) :=
      funext fun j => (hF j ((y u₀)⁻¹ • y)).symm
    have hPeq : eval (f ((y u₀)⁻¹ • y)) P = eval ((y u₀)⁻¹ • y) R := by
      rw [← hfe, ← eval_bind₁_eq]
    rw [hPeq]
    have hsumR : R = ∑ k ∈ Finset.range (D + 1), homogeneousComponent k R :=
      (MvPolynomial.sum_homogeneousComponent R).symm
    conv_lhs => rw [hsumR]
    simp only [map_sum, Q, map_pow, eval_X, Finset.sum_mul, Rhom, map_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [isHomogeneous_eval_smul (homogeneousComponent_isHomogeneous k R) (y u₀)⁻¹ y]
    have hpow : (y u₀)⁻¹ ^ k * (y u₀) ^ D = (y u₀) ^ (D - k) := by
      have hsplit : (y u₀) ^ D = (y u₀) ^ k * (y u₀) ^ (D - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkD]
      rw [hsplit, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hyu, one_pow, one_mul]
    calc
      ((y u₀)⁻¹ ^ k * eval y ((homogeneousComponent k) R)) * (y u₀) ^ D
          = eval y ((homogeneousComponent k) R) * ((y u₀)⁻¹ ^ k * (y u₀) ^ D) := by ring
      _ = eval y ((homogeneousComponent k) R) * (y u₀) ^ (D - k) := by rw [hpow]

end ChartNullstellensatz


section ChartExtension

variable {m n : ℕ}

private lemma reg_pullback_mul_pow_is_poly {U : Set (Coord m)} {u₀ : Fin m}
    {g : Coord n → Coord m} (hgP : PolyMap g) (hgU : ∀ t, g t ∈ U)
    {h : Coord m → ℂ} (hh : Reg {x ∈ U | x u₀ ≠ 0} h) :
    ∃ (M : ℕ) (F : MvPolynomial (Fin n) ℂ),
      ∀ t : Coord n, g t u₀ ≠ 0 → h (g t) * (g t u₀) ^ M = eval t F := by
  choose G hG using hgP
  let P₀ : MvPolynomial (Fin n) ℂ := G u₀
  have hP₀ : ∀ t, eval t P₀ = g t u₀ := fun t => (hG u₀ t).symm
  have h_loc : ∀ t : Coord n, g t u₀ ≠ 0 → ∃ p q : MvPolynomial (Fin n) ℂ,
      eval t q ≠ 0 ∧ ∀ s : Coord n, g s u₀ ≠ 0 → eval s q ≠ 0 → h (g s) * eval s q = eval s p := by
    intro t ht
    obtain ⟨d, P, Q, _, _, hQt, hEq⟩ := hh (g t) ⟨hgU t, ht⟩
    refine ⟨bind₁ G P, bind₁ G Q, ?_, ?_⟩
    · have hge : (fun j => eval t (G j)) = g t := funext fun j => (hG j t).symm
      rw [eval_bind₁_eq, hge]; exact hQt
    · intro s hs hqs
      have hge : (fun j => eval s (G j)) = g s := funext fun j => (hG j s).symm
      simp only [eval_bind₁_eq, hge] at hqs ⊢
      exact hEq (g s) ⟨hgU s, hs⟩ hqs
  let p : Coord n → MvPolynomial (Fin n) ℂ := fun t =>
    if ht : g t u₀ ≠ 0 then (h_loc t ht).choose else 0
  let q : Coord n → MvPolynomial (Fin n) ℂ := fun t =>
    if ht : g t u₀ ≠ 0 then (h_loc t ht).choose_spec.choose else 0
  have hqt : ∀ t, g t u₀ ≠ 0 → eval t (q t) ≠ 0 := by
    intro t ht; simp only [q, dif_pos ht]; exact (h_loc t ht).choose_spec.choose_spec.1
  have hEq : ∀ t, g t u₀ ≠ 0 → ∀ s, g s u₀ ≠ 0 → eval s (q t) ≠ 0 →
      h (g s) * eval s (q t) = eval s (p t) := by
    intro t ht; simp only [p, q, dif_pos ht]; exact (h_loc t ht).choose_spec.choose_spec.2
  have hcross : ∀ t₁ t₂ : Coord n, P₀ * (p t₁ * q t₂) = P₀ * (p t₂ * q t₁) := by
    intro t₁ t₂
    by_cases h1 : g t₁ u₀ ≠ 0
    · by_cases h2 : g t₂ u₀ ≠ 0
      · have hR : P₀ * (p t₁ * q t₂ - p t₂ * q t₁) * q t₁ * q t₂ = 0 := by
          apply MvPolynomial.funext
          intro s
          simp only [map_mul, map_sub, map_zero, hP₀]
          by_cases hs : g s u₀ = 0
          · simp [hs]
          · by_cases hq1 : eval s (q t₁) = 0
            · simp [hq1]
            · by_cases hq2 : eval s (q t₂) = 0
              · simp [hq2]
              · have e1 := hEq t₁ h1 s hs hq1
                have e2 := hEq t₂ h2 s hs hq2
                have hcm : eval s (p t₁) * eval s (q t₂) = eval s (p t₂) * eval s (q t₁) := by
                  rw [← e1, ← e2]; ring
                rw [hcm, sub_self, mul_zero, zero_mul, zero_mul]
        have hq1ne : q t₁ ≠ 0 := fun h0 => hqt t₁ h1 (by simp [h0])
        have hq2ne : q t₂ ≠ 0 := fun h0 => hqt t₂ h2 (by simp [h0])
        have hsub : P₀ * (p t₁ * q t₂ - p t₂ * q t₁) = 0 := by
          rcases mul_eq_zero.mp hR with hA | hB
          · rcases mul_eq_zero.mp hA with hC | hD
            · exact hC
            · exact absurd hD hq1ne
          · exact absurd hB hq2ne
        rw [mul_sub] at hsub
        exact sub_eq_zero.mp hsub
      · simp only [p, q, dif_neg h2, mul_zero, zero_mul]
    · simp only [p, q, dif_neg h1, mul_zero, zero_mul]
  let I : Ideal (MvPolynomial (Fin n) ℂ) := Ideal.span (Set.range q)
  have hP0rad : P₀ ∈ I.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℂ) (K := ℂ) I]
    intro s hs
    by_contra hne
    have hgs : g s u₀ ≠ 0 := by rwa [← hP₀]
    have hqs0 : eval s (q s) = 0 := by
      have := hs (q s) (Ideal.subset_span ⟨s, rfl⟩)
      simpa using this
    exact hqt s hgs hqs0
  obtain ⟨M, hPM⟩ := hP0rad
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hPM
  obtain ⟨c, hc⟩ := hPM
  have hc1 : c.sum (fun t r => r * q t) = P₀ ^ M := by simpa [smul_eq_mul] using hc
  let F : MvPolynomial (Fin n) ℂ := P₀ * c.sum (fun t r => r * p t)
  refine ⟨M + 1, F, fun s hs => ?_⟩
  have hpoly_eq : P₀ * p s * P₀ ^ M = F * q s := by
    calc
      P₀ * p s * P₀ ^ M
          = P₀ * p s * c.sum (fun t r => r * q t) := by rw [hc1]
      _ = c.sum (fun t r => (P₀ * p s) * (r * q t)) := Finsupp.mul_sum _ _
      _ = c.sum (fun t r => r * (P₀ * (p s * q t))) := Finsupp.sum_congr fun t _ => by ring
      _ = c.sum (fun t r => r * (P₀ * (p t * q s))) := Finsupp.sum_congr fun t _ => by rw [hcross s t]
      _ = c.sum (fun t r => (P₀ * (r * p t)) * q s) := Finsupp.sum_congr fun t _ => by ring
      _ = (c.sum (fun t r => P₀ * (r * p t))) * q s := (Finsupp.sum_mul _ _).symm
      _ = (P₀ * c.sum (fun t r => r * p t)) * q s := by rw [← Finsupp.mul_sum]
      _ = F * q s := rfl
  have hqs : eval s (q s) ≠ 0 := hqt s hs
  apply mul_right_cancel₀ hqs
  have hev := congrArg (eval s) hpoly_eq
  simp only [map_mul, map_pow, hP₀] at hev
  calc
    h (g s) * g s u₀ ^ (M + 1) * eval s (q s)
        = g s u₀ * (h (g s) * eval s (q s)) * g s u₀ ^ M := by ring
    _ = g s u₀ * eval s (p s) * g s u₀ ^ M := by rw [hEq s hs s hs hqs]
    _ = eval s F * eval s (q s) := hev

private lemma reg_ext_mul_pow {l : ℕ} {X : Set (Coord m)} {u : Fin l → Fin m}
    (hX : SmoothToric X u) (i i₀ : Fin l)
    {h : Coord m → ℂ} (hh : Reg ({x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u i₀) ≠ 0}) h) :
    ∃ (N : ℕ) (hExt : Coord m → ℂ),
      Reg {x ∈ X | x (u i) ≠ 0} hExt ∧
      (∀ x ∈ {x ∈ X | x (u i) ≠ 0}, x (u i₀) = 0 → hExt x = 0) ∧
      (∀ x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u i₀) ≠ 0},
        hExt x = (x (u i₀) / x (u i)) ^ N * h x) := by
  rcases hX with ⟨_, n, a, rfl, _, hcharts⟩
  obtain ⟨f, g, hfP, hgP, hgf, hfg⟩ := hcharts i
  let Ui : Set (Coord m) := {x ∈ ProjectiveClosure a | x (u i) ≠ 0}
  have hUi_smul : ∀ x ∈ Ui, ∀ c : ℂ, c ≠ 0 → c • x ∈ Ui := by
    intro x hx c hc
    exact ⟨projectiveClosure_smul hx.1 hc, by simp [hx.2, hc]⟩
  have hUinter_smul : ∀ x ∈ Ui ∩ {x ∈ ProjectiveClosure a | x (u i₀) ≠ 0},
      ∀ c : ℂ, c ≠ 0 → c • x ∈ Ui ∩ {x ∈ ProjectiveClosure a | x (u i₀) ≠ 0} := by
    intro x hx c hc
    exact ⟨hUi_smul x hx.1 c hc, ⟨projectiveClosure_smul hx.2.1 hc, by simp [hx.2.2, hc]⟩⟩
  have hsub : {x ∈ Ui | x (u i₀) ≠ 0} ⊆ Ui ∩ {x ∈ ProjectiveClosure a | x (u i₀) ≠ 0} := by
    intro x hx; exact ⟨hx.1, ⟨hx.1.1, hx.2⟩⟩
  have hh' : Reg {x ∈ Ui | x (u i₀) ≠ 0} h := reg_mono hsub hh
  have hgUi : ∀ t, g t ∈ Ui := fun t => ⟨(hgf t).1, by rw [(hgf t).2.1]; exact one_ne_zero⟩
  obtain ⟨M, F, hF⟩ := reg_pullback_mul_pow_is_poly hgP hgUi hh'
  choose G hG using hgP
  let P₀ : MvPolynomial (Fin n) ℂ := G (u i₀)
  let hExt : Coord m → ℂ := fun x => eval (f ((x (u i))⁻¹ • x)) (P₀ * F)
  refine ⟨M + 1, hExt, ?_, ?_, ?_⟩
  · exact poly_pushforward_is_reg (fun x hx => hx.2) hfP (P₀ * F)
  · intro x hx hx0
    have hsm : (x (u i))⁻¹ • x ∈ ProjectiveClosure a :=
      projectiveClosure_smul hx.1 (inv_ne_zero hx.2)
    have h1 : ((x (u i))⁻¹ • x) (u i) = 1 := by simp [inv_mul_cancel₀ hx.2]
    have hgx : g (f ((x (u i))⁻¹ • x)) = (x (u i))⁻¹ • x := hfg _ hsm h1
    have hP0x : eval (f ((x (u i))⁻¹ • x)) P₀ = 0 := by
      rw [← hG (u i₀), hgx]; simp [hx0]
    simp [hExt, map_mul, hP0x]
  · intro x hx
    have hsm : (x (u i))⁻¹ • x ∈ ProjectiveClosure a :=
      projectiveClosure_smul hx.1.1 (inv_ne_zero hx.1.2)
    have h1 : ((x (u i))⁻¹ • x) (u i) = 1 := by simp [inv_mul_cancel₀ hx.1.2]
    have hgx : g (f ((x (u i))⁻¹ • x)) = (x (u i))⁻¹ • x := hfg _ hsm h1
    have hgu0 : g (f ((x (u i))⁻¹ • x)) (u i₀) = x (u i₀) / x (u i) := by
      rw [hgx]; simp [div_eq_inv_mul]
    have hgu0_ne : g (f ((x (u i))⁻¹ • x)) (u i₀) ≠ 0 := by
      rw [hgu0]; exact div_ne_zero hx.2.2 hx.1.2
    have hP0x : eval (f ((x (u i))⁻¹ • x)) P₀ = x (u i₀) / x (u i) := by
      rw [← hG (u i₀), hgu0]
    have hFx := hF (f ((x (u i))⁻¹ • x)) hgu0_ne
    have hhx : h (g (f ((x (u i))⁻¹ • x))) = h x := by
      rw [hgx]
      exact reg_smul_eq hUinter_smul hh hx (inv_ne_zero hx.1.2)
    rw [hhx, hgu0] at hFx
    dsimp only [hExt]
    rw [map_mul, hP0x, ← hFx]
    ring

private lemma reg_zero_of_zero_on_inter {l : ℕ} {X : Set (Coord m)} {u : Fin l → Fin m}
    (hX : SmoothToric X u) (i j i₀ : Fin l)
    {a₀ : Coord m} (ha₀ : a₀ ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0} ∩ {x ∈ X | x (u i₀) ≠ 0})
    {h : Coord m → ℂ} (hh : Reg ({x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0}) h)
    (hvan : ∀ x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0}, x (u i₀) ≠ 0 → h x = 0) :
    ∀ x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0}, h x = 0 := by
  rcases hX with ⟨_, n, a, rfl, _, hcharts⟩
  obtain ⟨f, g, _, hgP, hgf, hfg⟩ := hcharts i
  let Ui : Set (Coord m) := {x ∈ ProjectiveClosure a | x (u i) ≠ 0}
  let Uj : Set (Coord m) := {x ∈ ProjectiveClosure a | x (u j) ≠ 0}
  have hUij_smul : ∀ x ∈ Ui ∩ Uj, ∀ c : ℂ, c ≠ 0 → c • x ∈ Ui ∩ Uj := fun x hx c hc =>
    ⟨⟨projectiveClosure_smul hx.1.1 hc, by simp [hx.1.2, hc]⟩,
     ⟨projectiveClosure_smul hx.2.1 hc, by simp [hx.2.2, hc]⟩⟩
  have hsub : {x ∈ Ui | x (u j) ≠ 0} ⊆ Ui ∩ Uj := fun x hx => ⟨hx.1, ⟨hx.1.1, hx.2⟩⟩
  have hgUi : ∀ t, g t ∈ Ui := fun t => ⟨(hgf t).1, by rw [(hgf t).2.1]; exact one_ne_zero⟩
  obtain ⟨M, F, hF⟩ := reg_pullback_mul_pow_is_poly hgP hgUi (reg_mono hsub hh)
  choose G hG using hgP
  let Pj : MvPolynomial (Fin n) ℂ := G (u j)
  let Pi₀ : MvPolynomial (Fin n) ℂ := G (u i₀)
  have hprod0 : Pj * Pi₀ * F = 0 := by
    apply MvPolynomial.funext
    intro t
    simp only [Pj, Pi₀, map_mul, map_zero, ← hG]
    by_cases h1 : g t (u j) = 0
    · simp [h1]
    · by_cases h2 : g t (u i₀) = 0
      · simp [h2]
      · have hFt := hF t h1
        have hgt_van : h (g t) = 0 := hvan (g t) ⟨hgUi t, ⟨(hgf t).1, h1⟩⟩ h2
        rw [hgt_van, zero_mul] at hFt
        rw [← hFt, mul_zero]
  have ha_sm : (a₀ (u i))⁻¹ • a₀ ∈ ProjectiveClosure a :=
    projectiveClosure_smul ha₀.1.1.1 (inv_ne_zero ha₀.1.1.2)
  have ha_1 : ((a₀ (u i))⁻¹ • a₀) (u i) = 1 := by simp [inv_mul_cancel₀ ha₀.1.1.2]
  have hga : g (f ((a₀ (u i))⁻¹ • a₀)) = (a₀ (u i))⁻¹ • a₀ := hfg _ ha_sm ha_1
  have hPj_ne : Pj ≠ 0 := by
    intro h0
    have := congrArg (eval (f ((a₀ (u i))⁻¹ • a₀))) h0
    simp only [Pj, map_zero, ← hG (u j), hga, Pi.smul_apply, smul_eq_mul] at this
    exact mul_ne_zero (inv_ne_zero ha₀.1.1.2) ha₀.1.2.2 this
  have hPi0_ne : Pi₀ ≠ 0 := by
    intro h0
    have := congrArg (eval (f ((a₀ (u i))⁻¹ • a₀))) h0
    simp only [Pi₀, map_zero, ← hG (u i₀), hga, Pi.smul_apply, smul_eq_mul] at this
    exact mul_ne_zero (inv_ne_zero ha₀.1.1.2) ha₀.2.2 this
  have hF0 : F = 0 := by
    rcases mul_eq_zero.mp hprod0 with hA | hB
    · rcases mul_eq_zero.mp hA with hC | hD
      · exact absurd hC hPj_ne
      · exact absurd hD hPi0_ne
    · exact hB
  intro x hx
  have hx_sm : (x (u i))⁻¹ • x ∈ ProjectiveClosure a :=
    projectiveClosure_smul hx.1.1 (inv_ne_zero hx.1.2)
  have hx_1 : ((x (u i))⁻¹ • x) (u i) = 1 := by simp [inv_mul_cancel₀ hx.1.2]
  have hgx : g (f ((x (u i))⁻¹ • x)) = (x (u i))⁻¹ • x := hfg _ hx_sm hx_1
  have hgxj : g (f ((x (u i))⁻¹ • x)) (u j) ≠ 0 := by
    rw [hgx]; simp [hx.1.2, hx.2.2]
  have hFx := hF (f ((x (u i))⁻¹ • x)) hgxj
  rw [hF0, map_zero] at hFx
  have hhx : h (g (f ((x (u i))⁻¹ • x))) = h x := by
    rw [hgx]; exact reg_smul_eq hUij_smul hh hx (inv_ne_zero hx.1.2)
  rw [hhx] at hFx
  rcases mul_eq_zero.mp hFx with h0 | hp0
  · exact h0
  · exact absurd hp0 (pow_ne_zero M hgxj)

private lemma regMat_zero_of_zero_on_inter {l r s : ℕ} {X : Set (Coord m)} {u : Fin l → Fin m}
    (hX : SmoothToric X u) (i j i₀ : Fin l)
    {a₀ : Coord m} (ha₀ : a₀ ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0} ∩ {x ∈ X | x (u i₀) ≠ 0})
    {M : Coord m → Mat r s} (hM : RegMat ({x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0}) M)
    (hvan : ∀ x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0}, x (u i₀) ≠ 0 → M x = 0) :
    ∀ x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0}, M x = 0 := by
  intro x hx
  apply Matrix.ext; intro a b
  exact reg_zero_of_zero_on_inter hX i j i₀ ha₀ (hM a b)
    (fun y hy hy0 => by rw [hvan y hy hy0]; rfl) x hx

end ChartExtension

section CochainComplex

variable {m l : ℕ}

private def zeroC (E : VBundle m l) (K : SequenceData m l) : Cochains E K :=
  fun _ _ _ _ => 0

private def addC {E : VBundle m l} {K : SequenceData m l} (c₁ c₂ : Cochains E K) : Cochains E K :=
  fun p k a x => c₁ p k a x + c₂ p k a x

private def subC {E : VBundle m l} {K : SequenceData m l} (c₁ c₂ : Cochains E K) : Cochains E K :=
  fun p k a x => c₁ p k a x - c₂ p k a x

private def mapR {E₁ E₂ : VBundle m l} {K : SequenceData m l}
    (M : Fin l → Coord m → Mat E₁.rk E₂.rk) (c : Cochains E₁ K) : Cochains E₂ K :=
  fun p k a x => c p k a x * M (a 0) x

private noncomputable def totD (E : VBundle m l) (K : SequenceData m l) (c : Cochains E K) :
    Cochains E K :=
  fun p k a x => Across E K c p k a x + Up E K c p k a x

private lemma meet_subset_chart {U : Fin l → Set (Coord m)} {p : ℕ} (a : Index l p) (i : Fin (p + 1)) :
    Meet U a ⊆ U (a i) :=
  fun _ hx => hx i

private lemma meet_subset_comp {U : Fin l → Set (Coord m)} {p : ℕ} (a : Index l (p + 1))
    (j : Fin (p + 2)) :
    Meet U a ⊆ Meet U (a ∘ j.succAbove) :=
  fun _ hx i => hx (j.succAbove i)

private lemma regularCochain_zero {U : Fin l → Set (Coord m)} (E : VBundle m l) (K : SequenceData m l) :
    RegularCochain U E K (zeroC E K) :=
  fun _ _ _ => regMat_zero _

private lemma regularCochain_add {U : Fin l → Set (Coord m)} {E : VBundle m l} {K : SequenceData m l}
    {c₁ c₂ : Cochains E K} (h₁ : RegularCochain U E K c₁) (h₂ : RegularCochain U E K c₂) :
    RegularCochain U E K (addC c₁ c₂) :=
  fun p k a => regMat_add (h₁ p k a) (h₂ p k a)

private lemma regularCochain_sub {U : Fin l → Set (Coord m)} {E : VBundle m l} {K : SequenceData m l}
    {c₁ c₂ : Cochains E K} (h₁ : RegularCochain U E K c₁) (h₂ : RegularCochain U E K c₂) :
    RegularCochain U E K (subC c₁ c₂) :=
  fun p k a => regMat_sub (h₁ p k a) (h₂ p k a)

private lemma regularCochain_mapR {U : Fin l → Set (Coord m)} {E₁ E₂ : VBundle m l}
    {K : SequenceData m l} {M : Fin l → Coord m → Mat E₁.rk E₂.rk}
    (hM : ∀ i, RegMat (U i) (M i)) {c : Cochains E₁ K} (hc : RegularCochain U E₁ K c) :
    RegularCochain U E₂ K (mapR M c) :=
  fun p k a => regMat_mul (hc p k a) (regMat_mono (meet_subset_chart a 0) (hM (a 0)))

private lemma regularCochain_across {U : Fin l → Set (Coord m)} {E : VBundle m l} {K : SequenceData m l}
    (hE : Glues U E) (hK : Bounded U K) {c : Cochains E K} (hc : RegularCochain U E K c) :
    RegularCochain U E K (Across E K c) := by
  intro p k a
  cases p with
  | zero => exact regMat_zero _
  | succ p =>
    change RegMat (Meet U a) (fun x => ∑ j : Fin (p + 2), ((-1 : ℂ) ^ (j : ℕ)) •
      (let v := c p k (a ∘ j.succAbove) x
       if j = 0 then (K.obj k).tr (a 0) (a 1) x * v * E.tr (a 1) (a 0) x else v))
    refine regMat_sum Finset.univ _ fun j _ => regMat_smul _ ?_
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      have hKtr : RegMat (Meet U a) ((K.obj k).tr (a 0) (a 1)) :=
        regMat_mono (U := U (a 0) ∩ U (a 1)) (fun x hx => ⟨hx 0, hx 1⟩) ((hK.2.1 k).1 (a 0) (a 1))
      have hEtr : RegMat (Meet U a) (E.tr (a 1) (a 0)) :=
        regMat_mono (U := U (a 1) ∩ U (a 0)) (fun x hx => ⟨hx 1, hx 0⟩) (hE.1 (a 1) (a 0))
      have hv : RegMat (Meet U a) (c p k (a ∘ (0 : Fin (p + 2)).succAbove)) :=
        regMat_mono (meet_subset_comp a 0) (hc p k (a ∘ (0 : Fin (p + 2)).succAbove))
      exact regMat_mul (regMat_mul hKtr hv) hEtr
    · simp only [hj, ↓reduceIte]
      exact regMat_mono (meet_subset_comp a j) (hc p k (a ∘ j.succAbove))

private lemma regularCochain_up {U : Fin l → Set (Coord m)} {E : VBundle m l} {K : SequenceData m l}
    (hK : Bounded U K) {c : Cochains E K} (hc : RegularCochain U E K c) :
    RegularCochain U E K (Up E K c) := by
  intro p k a
  cases k with
  | zero => exact regMat_zero _
  | succ k =>
    exact regMat_smul _ (regMat_mul (regMat_mono (meet_subset_chart a 0) (hK.2.2.1 k (a 0))) (hc p k a))

private lemma regularCochain_totD {U : Fin l → Set (Coord m)} {E : VBundle m l} {K : SequenceData m l}
    (hE : Glues U E) (hK : Bounded U K) {c : Cochains E K} (hc : RegularCochain U E K c) :
    RegularCochain U E K (totD E K c) :=
  regularCochain_add (regularCochain_across hE hK hc) (regularCochain_up hK hc)

private lemma across_add {E : VBundle m l} {K : SequenceData m l}
    (c₁ c₂ : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    Across E K (addC c₁ c₂) p k a x = Across E K c₁ p k a x + Across E K c₂ p k a x := by
  cases p with
  | zero => simp [Across]
  | succ p =>
    simp only [Across, addC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [Matrix.mul_add, Matrix.add_mul, smul_add]

private lemma across_sub {E : VBundle m l} {K : SequenceData m l}
    (c₁ c₂ : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    Across E K (subC c₁ c₂) p k a x = Across E K c₁ p k a x - Across E K c₂ p k a x := by
  cases p with
  | zero => simp [Across]
  | succ p =>
    simp only [Across, subC, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [Matrix.mul_sub, Matrix.sub_mul, smul_sub]

private lemma up_add {E : VBundle m l} {K : SequenceData m l}
    (c₁ c₂ : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    Up E K (addC c₁ c₂) p k a x = Up E K c₁ p k a x + Up E K c₂ p k a x := by
  cases k with
  | zero => simp [Up]
  | succ k => simp [Up, addC, Matrix.mul_add, smul_add]

private lemma up_sub {E : VBundle m l} {K : SequenceData m l}
    (c₁ c₂ : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    Up E K (subC c₁ c₂) p k a x = Up E K c₁ p k a x - Up E K c₂ p k a x := by
  cases k with
  | zero => simp [Up]
  | succ k => simp [Up, subC, Matrix.mul_sub, smul_sub]

private lemma totD_add {E : VBundle m l} {K : SequenceData m l}
    (c₁ c₂ : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    totD E K (addC c₁ c₂) p k a x = totD E K c₁ p k a x + totD E K c₂ p k a x := by
  simp only [totD, across_add, up_add]
  abel

private lemma totD_sub {E : VBundle m l} {K : SequenceData m l}
    (c₁ c₂ : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    totD E K (subC c₁ c₂) p k a x = totD E K c₁ p k a x - totD E K c₂ p k a x := by
  simp only [totD, across_sub, up_sub]
  abel

private lemma totD_congr {U : Fin l → Set (Coord m)} {E : VBundle m l} {K : SequenceData m l}
    {c₁ c₂ : Cochains E K} {n : ℕ}
    (heq : ∀ p k, p + k = n → ∀ a, ∀ x ∈ Meet U a, c₁ p k a x = c₂ p k a x) :
    ∀ p k, p + k = n + 1 → ∀ a, ∀ x ∈ Meet U a, totD E K c₁ p k a x = totD E K c₂ p k a x := by
  intro p k hpk a x hx
  unfold totD
  congr 1
  · cases p with
    | zero => rfl
    | succ p =>
      simp only [Across]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv := heq p k (by omega) (a ∘ j.succAbove) x (meet_subset_comp a j hx)
      rw [hv]
  · cases k with
    | zero => rfl
    | succ k =>
      simp only [Up]
      rw [heq p k (by omega) a x hx]

private lemma succAbove_zero_of_ne_zero {p : ℕ} {j : Fin (p + 2)} (hj : j ≠ 0) :
    j.succAbove 0 = 0 := by
  ext
  simp [Fin.succAbove]
  have : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
  have hlt : (0 : Fin (p + 2)) < j := this
  simp [hlt]

private lemma totD_mapR_comm {U : Fin l → Set (Coord m)} {E₁ E₂ : VBundle m l}
    {K : SequenceData m l} {M : Fin l → Coord m → Mat E₁.rk E₂.rk}
    (hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, M i x * E₂.tr i j x = E₁.tr i j x * M j x)
    (c : Cochains E₁ K) (p k : ℕ) (a : Index l p) {x : Coord m} (hx : x ∈ Meet U a) :
    totD E₂ K (mapR M c) p k a x = totD E₁ K c p k a x * M (a 0) x := by
  unfold totD
  rw [Matrix.add_mul]
  congr 1
  · cases p with
    | zero => simp [Across]
    | succ p =>
      simp only [Across]
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul]
      congr 1
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, mapR, Function.comp_apply]
        have h0s : ((0 : Fin (p + 2)).succAbove 0) = 1 := by
          ext; simp [Fin.succAbove]
        rw [h0s]
        have hcm := hcompat (a 1) (a 0) x ⟨hx 1, hx 0⟩
        calc
          (K.obj k).tr (a 0) (a 1) x * (c p k (a ∘ (0 : Fin (p + 2)).succAbove) x * M (a 1) x) *
              E₂.tr (a 1) (a 0) x
              = (K.obj k).tr (a 0) (a 1) x * c p k (a ∘ (0 : Fin (p + 2)).succAbove) x *
                  (M (a 1) x * E₂.tr (a 1) (a 0) x) := by simp [Matrix.mul_assoc]
          _ = (K.obj k).tr (a 0) (a 1) x * c p k (a ∘ (0 : Fin (p + 2)).succAbove) x *
                  (E₁.tr (a 1) (a 0) x * M (a 0) x) := by rw [hcm]
          _ = (K.obj k).tr (a 0) (a 1) x * c p k (a ∘ (0 : Fin (p + 2)).succAbove) x *
                  E₁.tr (a 1) (a 0) x * M (a 0) x := by simp [Matrix.mul_assoc]
      · simp only [hj, ↓reduceIte, mapR, Function.comp_apply, succAbove_zero_of_ne_zero hj]
  · cases k with
    | zero => simp [Up]
    | succ k =>
      simp only [Up, mapR, Matrix.smul_mul, Matrix.mul_assoc]

private lemma succAbove_val {n : ℕ} (k : Fin (n + 1)) (r : Fin n) :
    (k.succAbove r : ℕ) = if (r : ℕ) < (k : ℕ) then (r : ℕ) else (r : ℕ) + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

private lemma succAbove_comp_eq {p : ℕ} (j : Fin (p + 3)) (i : Fin (p + 2))
    (hji : (j : ℕ) ≤ (i : ℕ)) :
    j.succAbove ∘ i.succAbove =
      i.succ.succAbove ∘ (⟨j.val, by omega⟩ : Fin (p + 2)).succAbove := by
  ext r
  simp only [Function.comp_apply, succAbove_val, Fin.val_succ]
  split_ifs <;> omega

private lemma across_across_eq_zero {U : Fin l → Set (Coord m)} {E : VBundle m l}
    {K : SequenceData m l} (hE : Glues U E) (hK : Bounded U K)
    (c : Cochains E K) (p k : ℕ) (a : Index l p) {x : Coord m} (hx : x ∈ Meet U a) :
    Across E K (Across E K c) p k a x = 0 := by
  cases p with
  | zero => simp [Across]
  | succ p =>
    cases p with
    | zero => simp [Across]
    | succ p =>
      let term : Fin (p + 3) → Fin (p + 2) → Mat (K.obj k).rk E.rk := fun j i =>
        ((-1 : ℂ) ^ ((j : ℕ) + (i : ℕ))) •
          let v := c p k (a ∘ j.succAbove ∘ i.succAbove) x
          if j = 0 ∧ i = 0 then
            (K.obj k).tr (a 0) (a 2) x * v * E.tr (a 2) (a 0) x
          else if j = 0 ∧ i ≠ 0 then
            (K.obj k).tr (a 0) (a 1) x * v * E.tr (a 1) (a 0) x
          else if j = 1 ∧ i = 0 then
            (K.obj k).tr (a 0) (a 2) x * v * E.tr (a 2) (a 0) x
          else if j ≠ 0 ∧ j ≠ 1 ∧ i = 0 then
            (K.obj k).tr (a 0) (a 1) x * v * E.tr (a 1) (a 0) x
          else v
      have hLHS : Across E K (Across E K c) (p + 2) k a x =
          ∑ j : Fin (p + 3), ∑ i : Fin (p + 2), term j i := by
        simp only [Across]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj0 : j = 0
        · subst hj0
          simp only [↓reduceIte, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← pow_add]
          by_cases hi0 : i = 0
          · subst hi0
            simp only [↓reduceIte, term, and_self, Function.comp_apply]
            have h00 : ((0 : Fin (p + 3)).succAbove 0) = 1 := by ext; simp
            have h01 : ((0 : Fin (p + 3)).succAbove 1) = 2 := by ext; simp
            rw [h00, h01]
            have hKgl := (hK.2.1 k).2.2 (a 0) (a 1) (a 2) x ⟨⟨hx 0, hx 1⟩, hx 2⟩
            have hEgl := hE.2.2 (a 2) (a 1) (a 0) x ⟨⟨hx 2, hx 1⟩, hx 0⟩
            congr 1
            calc
              (K.obj k).tr (a 0) (a 1) x *
                  ((K.obj k).tr (a 1) (a 2) x * c p k ((a ∘ (0 : Fin (p + 3)).succAbove) ∘ (0 : Fin (p + 2)).succAbove) x *
                    E.tr (a 2) (a 1) x) * E.tr (a 1) (a 0) x
                  = ((K.obj k).tr (a 0) (a 1) x * (K.obj k).tr (a 1) (a 2) x) *
                      c p k (a ∘ (0 : Fin (p + 3)).succAbove ∘ (0 : Fin (p + 2)).succAbove) x *
                      (E.tr (a 2) (a 1) x * E.tr (a 1) (a 0) x) := by
                        simp [Matrix.mul_assoc, Function.comp_assoc]
              _ = (K.obj k).tr (a 0) (a 2) x *
                    c p k (a ∘ (0 : Fin (p + 3)).succAbove ∘ (0 : Fin (p + 2)).succAbove) x *
                    E.tr (a 2) (a 0) x := by rw [hKgl, hEgl]
          · simp only [hi0, ↓reduceIte, term, true_and, ne_eq, not_false_eq_true, Function.comp_assoc]
        · simp only [hj0, ↓reduceIte, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, ← pow_add]
          by_cases hi0 : i = 0
          · subst hi0
            by_cases hj1 : j = 1
            · subst hj1
              simp only [↓reduceIte, term, one_ne_zero, false_and, and_self, Function.comp_apply]
              have h10 : ((1 : Fin (p + 3)).succAbove 0) = 0 := by ext; simp
              have h11 : ((1 : Fin (p + 3)).succAbove 1) = 2 := by ext; simp
              rw [h10, h11]
              rfl
            · simp only [↓reduceIte, term, hj0, hj1, false_and, ne_eq, not_false_eq_true,
                and_self, Function.comp_apply]
              have hj2 : 2 ≤ j.val := by
                have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
                have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
                omega
              have hj0s : j.succAbove 0 = 0 := succAbove_zero_of_ne_zero hj0
              have hj1s : j.succAbove 1 = 1 := by
                ext
                have hlt : 1 < (j : ℕ) := by omega
                simp [succAbove_val, hlt]
              rw [hj0s, hj1s]
              rfl
          · simp only [hi0, ↓reduceIte, term, hj0, false_and, and_false, Function.comp_assoc]
      rw [hLHS, ← Finset.sum_product', Finset.univ_product_univ]
      let P := (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2)))
      let A := P.filter (fun q => (q.1 : ℕ) ≤ (q.2 : ℕ))
      let B := P.filter (fun q => ¬ ((q.1 : ℕ) ≤ (q.2 : ℕ)))
      have hpart : ∑ q ∈ P, term q.1 q.2 = (∑ q ∈ A, term q.1 q.2) + ∑ q ∈ B, term q.1 q.2 := by
        symm
        exact Finset.sum_filter_add_sum_filter_not P _ _
      change ∑ q ∈ P, term q.1 q.2 = 0
      rw [hpart]
      have hbij : ∑ q ∈ B, term q.1 q.2 = ∑ q ∈ A, -term q.1 q.2 := by
        symm
        refine Finset.sum_bij
          (fun q hq => (q.2.succ, ⟨q.1.val, by
            have := (Finset.mem_filter.mp hq).2; omega⟩))
          ?_ ?_ ?_ ?_
        · intro q hq
          have hle := (Finset.mem_filter.mp hq).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
        · intro q₁ hq₁ q₂ hq₂ heq
          have h1 := congrArg Prod.fst heq
          have h2 : (⟨q₁.1.val, by have := (Finset.mem_filter.mp hq₁).2; omega⟩ : Fin (p + 2)) =
              ⟨q₂.1.val, by have := (Finset.mem_filter.mp hq₂).2; omega⟩ := congrArg Prod.snd heq
          have hq2eq : q₁.2 = q₂.2 := Fin.succ_injective _ h1
          have hq1eq : q₁.1 = q₂.1 := Fin.ext (by simpa using congrArg Fin.val h2)
          exact Prod.ext hq1eq hq2eq
        · intro r hr
          have hgt : (r.2 : ℕ) < (r.1 : ℕ) := by
            have := (Finset.mem_filter.mp hr).2; omega
          let q : Fin (p + 3) × Fin (p + 2) := (r.2.castSucc, ⟨r.1.val - 1, by omega⟩)
          refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [q]; omega⟩, ?_⟩
          apply Prod.ext
          · ext; simp [q]; omega
          · ext; simp [q]
        · intro q hq
          rcases q with ⟨j, i⟩
          have hle : (j : ℕ) ≤ (i : ℕ) := (Finset.mem_filter.mp hq).2
          let j' : Fin (p + 3) := i.succ
          let i' : Fin (p + 2) := ⟨j.val, by omega⟩
          change -term j i = term j' i'
          have hcomp : j.succAbove ∘ i.succAbove = j'.succAbove ∘ i'.succAbove :=
            succAbove_comp_eq j i hle
          have hsign : ((-1 : ℂ) ^ ((j' : ℕ) + (i' : ℕ))) = -((-1 : ℂ) ^ ((j : ℕ) + (i : ℕ))) := by
            have hexp : (j' : ℕ) + (i' : ℕ) = (j : ℕ) + (i : ℕ) + 1 := by
              simp [j', i']; omega
            rw [hexp, pow_succ]
            ring
          dsimp only [term]
          rw [hcomp, hsign, neg_smul]
          congr 1
          by_cases hj0 : j = 0
          · have hi'0 : i' = 0 := Fin.ext (by simp [i', hj0])
            by_cases hi0 : i = 0
            · have hj'1 : j' = 1 := Fin.ext (by simp [j', hi0])
              simp [hj0, hi0, hj'1, hi'0]
            · have hj'0 : j' ≠ 0 := Fin.succ_ne_zero i
              have hj'1 : j' ≠ 1 := by
                intro h
                apply hi0
                ext
                have := congrArg Fin.val h
                simp [j'] at this
                omega
              simp [hj0, hi0, hj'0, hj'1, hi'0]
          · have hi'0 : i' ≠ 0 := fun h => hj0 (Fin.ext (by simpa [i'] using congrArg Fin.val h))
            have hj'0 : j' ≠ 0 := Fin.succ_ne_zero i
            have hi0 : i ≠ 0 := fun h => hj0 (Fin.ext (by
              have hv : (i : ℕ) = 0 := by simpa using congrArg Fin.val h
              have hjv : (j : ℕ) = 0 := by omega
              simpa using hjv))
            simp [hj0, hi0, hj'0, hi'0]
      rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

private lemma up_up_eq_zero {U : Fin l → Set (Coord m)} {E : VBundle m l}
    {K : SequenceData m l} (hK : Bounded U K)
    (c : Cochains E K) (p k : ℕ) (a : Index l p) {x : Coord m} (hx : x ∈ Meet U a) :
    Up E K (Up E K c) p k a x = 0 := by
  cases k with
  | zero => simp [Up]
  | succ k =>
    cases k with
    | zero => simp [Up]
    | succ k =>
      simp only [Up, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
      rw [hK.2.2.2.2 k (a 0) x (hx 0), Matrix.zero_mul, smul_zero]

private lemma across_up_add_up_across_eq_zero {U : Fin l → Set (Coord m)} {E : VBundle m l}
    {K : SequenceData m l} (hK : Bounded U K)
    (c : Cochains E K) (p k : ℕ) (a : Index l p) {x : Coord m} (hx : x ∈ Meet U a) :
    Across E K (Up E K c) p k a x + Up E K (Across E K c) p k a x = 0 := by
  cases p with
  | zero =>
    cases k <;> simp [Across, Up]
  | succ p =>
    cases k with
    | zero => simp [Across, Up]
    | succ k =>
      simp only [Across, Up, Matrix.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, Function.comp_apply]
        have h00 : ((0 : Fin (p + 2)).succAbove 0) = 1 := by ext; simp
        rw [h00, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
        have hcomm := hK.2.2.2.1 k (a 0) (a 1) x ⟨hx 0, hx 1⟩
        have hmat : (K.obj (k + 1)).tr (a 0) (a 1) x *
              (K.d k (a 1) x * c p k (a ∘ (0 : Fin (p + 2)).succAbove) x) * E.tr (a 1) (a 0) x =
            K.d k (a 0) x * ((K.obj k).tr (a 0) (a 1) x *
              c p k (a ∘ (0 : Fin (p + 2)).succAbove) x * E.tr (a 1) (a 0) x) := by
          calc
            _ = ((K.obj (k + 1)).tr (a 0) (a 1) x * K.d k (a 1) x) *
                  c p k (a ∘ (0 : Fin (p + 2)).succAbove) x * E.tr (a 1) (a 0) x := by
                    simp [Matrix.mul_assoc]
            _ = (K.d k (a 0) x * (K.obj k).tr (a 0) (a 1) x) *
                  c p k (a ∘ (0 : Fin (p + 2)).succAbove) x * E.tr (a 1) (a 0) x := by rw [← hcomm]
            _ = _ := by simp [Matrix.mul_assoc]
        rw [hmat, ← add_smul]
        simp only [Fin.val_zero]
        have hsc : ((-1 : ℂ) ^ (0 : ℕ) * (-1 : ℂ) ^ p) + ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (0 : ℕ)) = 0 := by
          rw [pow_zero, pow_succ]; ring
        rw [hsc, zero_smul]
      · simp only [hj, ↓reduceIte, Function.comp_apply, succAbove_zero_of_ne_zero hj,
          Matrix.mul_smul, smul_smul]
        rw [← add_smul]
        have hsc : ((-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ p) + ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (j : ℕ)) = 0 := by
          rw [pow_succ]; ring
        rw [hsc, zero_smul]

private lemma totD_totD_eq_zero {U : Fin l → Set (Coord m)} {E : VBundle m l}
    {K : SequenceData m l} (hE : Glues U E) (hK : Bounded U K)
    (c : Cochains E K) (p k : ℕ) (a : Index l p) {x : Coord m} (hx : x ∈ Meet U a) :
    totD E K (totD E K c) p k a x = 0 := by
  have h1 : Across E K (totD E K c) p k a x =
      Across E K (Across E K c) p k a x + Across E K (Up E K c) p k a x :=
    across_add (Across E K c) (Up E K c) p k a x
  have h2 : Up E K (totD E K c) p k a x =
      Up E K (Across E K c) p k a x + Up E K (Up E K c) p k a x :=
    up_add (Across E K c) (Up E K c) p k a x
  change Across E K (totD E K c) p k a x + Up E K (totD E K c) p k a x = 0
  rw [h1, h2, across_across_eq_zero hE hK c p k a hx, up_up_eq_zero hK c p k a hx, zero_add, add_zero,
    across_up_add_up_across_eq_zero hK c p k a hx]

end CochainComplex



section KoszulTotalComplex

variable {m l : ℕ}

private def ksign (j : Fin l) (S : Finset (Fin l)) : ℂ :=
  (-1 : ℂ) ^ (S.filter (fun r => r < j)).card

private lemma ksign_mul_self (j : Fin l) (S : Finset (Fin l)) :
    ksign j S * ksign j S = 1 := by
  unfold ksign
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

private lemma filter_lt_erase_of_lt {j₁ j₂ : Fin l} (h : j₁ < j₂) (S : Finset (Fin l)) :
    ((S.erase j₂).filter (fun r => r < j₁)).card = (S.filter (fun r => r < j₁)).card := by
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hrS⟩, hlt⟩; exact ⟨hrS, hlt⟩
  · rintro ⟨hrS, hlt⟩; exact ⟨⟨ne_of_lt (lt_trans hlt h), hrS⟩, hlt⟩

private lemma filter_lt_erase_of_gt {j₁ j₂ : Fin l} (h : j₁ < j₂) {S : Finset (Fin l)}
    (hj₁ : j₁ ∈ S) :
    (S.filter (fun r => r < j₂)).card = ((S.erase j₁).filter (fun r => r < j₂)).card + 1 := by
  have hmem : j₁ ∈ S.filter (fun r => r < j₂) := Finset.mem_filter.mpr ⟨hj₁, h⟩
  have heq : (S.erase j₁).filter (fun r => r < j₂) = (S.filter (fun r => r < j₂)).erase j₁ := by
    ext r; simp [and_assoc]
  rw [heq, Finset.card_erase_add_one hmem]

private lemma ksign_anticomm {j₁ j₂ : Fin l} (hne : j₁ ≠ j₂) {S : Finset (Fin l)}
    (hj₁ : j₁ ∈ S) (hj₂ : j₂ ∈ S) :
    ksign j₁ S * ksign j₂ (S.erase j₁) + ksign j₂ S * ksign j₁ (S.erase j₂) = 0 := by
  unfold ksign
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [filter_lt_erase_of_lt hlt S, filter_lt_erase_of_gt hlt hj₁]
    simp only [pow_succ]
    ring
  · rw [filter_lt_erase_of_lt hgt S, filter_lt_erase_of_gt hgt hj₂]
    simp only [pow_succ]
    ring

private lemma ksign_insert_erase_anticomm {r j : Fin l} (hne : r ≠ j) {S : Finset (Fin l)}
    (hr : r ∉ S) (hj : j ∈ S) :
    ksign r (insert r S) * ksign j (insert r S) +
      ksign j S * ksign r (insert r (S.erase j)) = 0 := by
  have hr_in : r ∈ insert r S := Finset.mem_insert_self _ _
  have hj_in : j ∈ insert r S := Finset.mem_insert_of_mem hj
  have h1 : (insert r S).erase r = S := Finset.erase_insert hr
  have h2 : (insert r S).erase j = insert r (S.erase j) := Finset.erase_insert_of_ne hne
  have hac := ksign_anticomm hne hr_in hj_in
  rw [h1, h2] at hac
  have hmul : (ksign r (insert r S) * ksign j (insert r S) +
      ksign j S * ksign r (insert r (S.erase j))) * (ksign j S * ksign j (insert r S)) = 0 := by
    have hjj1 := ksign_mul_self j S
    have hjj2 := ksign_mul_self j (insert r S)
    calc
      (ksign r (insert r S) * ksign j (insert r S) +
          ksign j S * ksign r (insert r (S.erase j))) * (ksign j S * ksign j (insert r S))
          = ksign r (insert r S) * ksign j S * (ksign j (insert r S) * ksign j (insert r S)) +
            ksign j (insert r S) * ksign r (insert r (S.erase j)) * (ksign j S * ksign j S) := by ring
      _ = ksign r (insert r S) * ksign j S + ksign j (insert r S) * ksign r (insert r (S.erase j)) := by
            rw [hjj1, hjj2, mul_one, mul_one]
      _ = 0 := hac
  have hne0 : ksign j S * ksign j (insert r S) ≠ 0 := by
    intro h0
    have hsq : (ksign j S * ksign j (insert r S)) * (ksign j S * ksign j (insert r S)) = 1 := by
      calc
        _ = (ksign j S * ksign j S) * (ksign j (insert r S) * ksign j (insert r S)) := by ring
        _ = 1 := by rw [ksign_mul_self, ksign_mul_self, mul_one]
    rw [h0, zero_mul] at hsq
    exact zero_ne_one hsq
  exact (mul_eq_zero.mp hmul).resolve_right hne0

private noncomputable abbrev LBundle (u : Fin l → Fin m) (d : ℕ) : VBundle m l :=
  ⟨1, fun i j x => (x (u i) / x (u j)) ^ d • (1 : Mat 1 1)⟩

private lemma reg_coord_div {X : Set (Coord m)} {u : Fin l → Fin m} (i j : Fin l) :
    Reg {x ∈ X | x (u i) ≠ 0} (fun x => x (u j) / x (u i)) := by
  intro x hx
  refine ⟨1, MvPolynomial.X (u j), MvPolynomial.X (u i),
    MvPolynomial.isHomogeneous_X ℂ (u j), MvPolynomial.isHomogeneous_X ℂ (u i), ?_, ?_⟩
  · simpa using hx.2
  · intro y hy _
    simp only [eval_X]
    exact div_mul_cancel₀ _ hy.2

private lemma reg_pow {U : Set (Coord m)} {f : Coord m → ℂ} (hf : Reg U f) (d : ℕ) :
    Reg U (fun x => (f x) ^ d) := by
  induction d with
  | zero => simpa using reg_const U (1 : ℂ)
  | succ d ih => simpa [pow_succ] using reg_mul ih hf

private lemma glues_LBundle {X : Set (Coord m)} (u : Fin l → Fin m) (d : ℕ) :
    Glues (fun i => {x ∈ X | x (u i) ≠ 0}) (LBundle u d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hdiv : Reg ({x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0})
        (fun x => (x (u i) / x (u j)) ^ d) :=
      reg_pow (reg_mono (fun x hx => hx.2) (reg_coord_div j i)) d
    intro r s
    have hsm : (fun (x : Coord m) => ((x (u i) / x (u j)) ^ d • (1 : Mat 1 1)) r s) =
        (fun (x : Coord m) => (1 : Mat 1 1) r s * (x (u i) / x (u j)) ^ d) := by
      ext x; simp [mul_comm]
    exact hsm ▸ reg_smul _ hdiv
  · intro i x hx
    simp [div_self hx.2]
  · intro i j k x hx
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    rw [← mul_pow]
    congr 1
    have hj : x (u j) ≠ 0 := hx.1.2.2
    field_simp [hj]

private noncomputable def sigmaSec (u : Fin l → Fin m) (i₀ : Fin l) (a : Coord m)
    (j i : Fin l) (x : Coord m) : ℂ :=
  (x (u j) - (a (u j) / a (u i₀)) * x (u i₀)) / x (u i)

private lemma reg_sigmaSec {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a : Coord m)
    (j i : Fin l) :
    Reg {x ∈ X | x (u i) ≠ 0} (sigmaSec u i₀ a j i) := by
  have heq : sigmaSec u i₀ a j i = fun x =>
      (x (u j) / x (u i)) - (a (u j) / a (u i₀)) * (x (u i₀) / x (u i)) := by
    ext x; unfold sigmaSec; ring
  rw [heq]
  exact reg_sub (reg_coord_div i j) (reg_smul _ (reg_coord_div i i₀))

private lemma sigmaSec_at_a (u : Fin l → Fin m) (i₀ : Fin l) {a : Coord m}
    (ha : a (u i₀) ≠ 0) (j : Fin l) :
    sigmaSec u i₀ a j i₀ a = 0 := by
  unfold sigmaSec
  rw [div_mul_cancel₀ _ ha, sub_self, zero_div]

private lemma sigmaSec_glues {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a : Coord m)
    (j : Fin l) (d : ℕ) (i i' : Fin l) {x : Coord m}
    (hx : x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u i') ≠ 0}) :
    (sigmaSec u i₀ a j i x • (1 : Mat 1 1)) * (LBundle u (d + 1)).tr i i' x =
      (LBundle u d).tr i i' x * (sigmaSec u i₀ a j i' x • (1 : Mat 1 1)) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  congr 1
  unfold sigmaSec
  have hi : x (u i) ≠ 0 := hx.1.2
  have hi' : x (u i') ≠ 0 := hx.2.2
  rw [pow_succ]
  field_simp [hi, hi']

private abbrev KCochains (K : SequenceData m l) :=
  Finset (Fin l) → ∀ p k : ℕ, Index l p → Coord m → Mat (K.obj k).rk 1

private def RegKCochain (U : Fin l → Set (Coord m)) (i₀ : Fin l) (K : SequenceData m l)
    (c : KCochains K) : Prop :=
  ∀ S, i₀ ∉ S → ∀ p k a, RegMat (Meet U a) (c S p k a)

private def zeroKC (K : SequenceData m l) : KCochains K := fun _ _ _ _ _ => 0

private def addKC {K : SequenceData m l} (c₁ c₂ : KCochains K) : KCochains K :=
  fun S p k a x => c₁ S p k a x + c₂ S p k a x

private def subKC {K : SequenceData m l} (c₁ c₂ : KCochains K) : KCochains K :=
  fun S p k a x => c₁ S p k a x - c₂ S p k a x

private noncomputable def totAU (u : Fin l → Fin m) (K : SequenceData m l) (c : KCochains K) :
    KCochains K :=
  fun S p k a x => totD (LBundle u S.card) K (c S) p k a x

private noncomputable def kosD (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    (K : SequenceData m l) (c : KCochains K) : KCochains K :=
  fun S p k a x =>
    ((-1 : ℂ) ^ (p + k)) • ∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j (a 0) x) • c (S.erase j) p k a x

private noncomputable def fullD (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    (K : SequenceData m l) (c : KCochains K) : KCochains K :=
  fun S p k a x => totAU u K c S p k a x + kosD u i₀ a₀ K c S p k a x

private lemma regKCochain_zero {U : Fin l → Set (Coord m)} (i₀ : Fin l) (K : SequenceData m l) :
    RegKCochain U i₀ K (zeroKC K) :=
  fun _ _ _ _ _ => regMat_zero _

private lemma regKCochain_add {U : Fin l → Set (Coord m)} {i₀ : Fin l} {K : SequenceData m l}
    {c₁ c₂ : KCochains K} (h₁ : RegKCochain U i₀ K c₁) (h₂ : RegKCochain U i₀ K c₂) :
    RegKCochain U i₀ K (addKC c₁ c₂) :=
  fun S hS p k a => regMat_add (h₁ S hS p k a) (h₂ S hS p k a)

private lemma regKCochain_sub {U : Fin l → Set (Coord m)} {i₀ : Fin l} {K : SequenceData m l}
    {c₁ c₂ : KCochains K} (h₁ : RegKCochain U i₀ K c₁) (h₂ : RegKCochain U i₀ K c₂) :
    RegKCochain U i₀ K (subKC c₁ c₂) :=
  fun S hS p k a => regMat_sub (h₁ S hS p k a) (h₂ S hS p k a)

private lemma regKCochain_fullD {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    {c : KCochains K} (hc : RegKCochain (fun i => {x ∈ X | x (u i) ≠ 0}) i₀ K c) :
    RegKCochain (fun i => {x ∈ X | x (u i) ≠ 0}) i₀ K (fullD u i₀ a₀ K c) := by
  let U := fun i => {x ∈ X | x (u i) ≠ 0}
  intro S hS p k a
  apply regMat_add
  · exact regularCochain_totD (glues_LBundle u S.card) hK (hc S hS) p k a
  · refine regMat_smul _ (regMat_sum S _ fun j hj => ?_)
    have hSj : i₀ ∉ S.erase j := fun h => hS (Finset.mem_of_mem_erase h)
    have hsig : Reg (Meet U a) (sigmaSec u i₀ a₀ j (a 0)) :=
      reg_mono (meet_subset_chart a 0) (reg_sigmaSec u i₀ a₀ j (a 0))
    intro r s
    have heq : (fun x => ((ksign j S * sigmaSec u i₀ a₀ j (a 0) x) • c (S.erase j) p k a x) r s) =
        (fun x => ksign j S * (sigmaSec u i₀ a₀ j (a 0) x * c (S.erase j) p k a x r s)) := by
      ext x; simp [mul_assoc]
    rw [heq]
    exact reg_smul _ (reg_mul hsig (hc (S.erase j) hSj p k a r s))

private lemma fullD_add (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m) {K : SequenceData m l}
    (c₁ c₂ : KCochains K) (S : Finset (Fin l)) (p k : ℕ) (a : Index l p) (x : Coord m) :
    fullD u i₀ a₀ K (addKC c₁ c₂) S p k a x =
      fullD u i₀ a₀ K c₁ S p k a x + fullD u i₀ a₀ K c₂ S p k a x := by
  simp only [fullD, totAU, kosD, addKC]
  have h1 := totD_add (E := LBundle u S.card) (K := K) (c₁ S) (c₂ S) p k a x
  change totD (LBundle u S.card) K (addC (c₁ S) (c₂ S)) p k a x + _ = _
  rw [h1]
  have h2 : ∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j (a 0) x) •
        (c₁ (S.erase j) p k a x + c₂ (S.erase j) p k a x) =
      (∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j (a 0) x) • c₁ (S.erase j) p k a x) +
      (∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j (a 0) x) • c₂ (S.erase j) p k a x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => smul_add _ _ _
  rw [h2, smul_add]
  abel

private lemma fullD_sub (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m) {K : SequenceData m l}
    (c₁ c₂ : KCochains K) (S : Finset (Fin l)) (p k : ℕ) (a : Index l p) (x : Coord m) :
    fullD u i₀ a₀ K (subKC c₁ c₂) S p k a x =
      fullD u i₀ a₀ K c₁ S p k a x - fullD u i₀ a₀ K c₂ S p k a x := by
  simp only [fullD, totAU, kosD, subKC]
  have h1 := totD_sub (E := LBundle u S.card) (K := K) (c₁ S) (c₂ S) p k a x
  change totD (LBundle u S.card) K (subC (c₁ S) (c₂ S)) p k a x + _ = _
  rw [h1]
  have h2 : ∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j (a 0) x) •
        (c₁ (S.erase j) p k a x - c₂ (S.erase j) p k a x) =
      (∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j (a 0) x) • c₁ (S.erase j) p k a x) -
      (∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j (a 0) x) • c₂ (S.erase j) p k a x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => smul_sub _ _ _
  rw [h2, smul_sub]
  abel

private lemma sum_erase_eq_sum_ite {α M : Type*} [DecidableEq α] [AddCommMonoid M] (S : Finset α)
    (a : α) (f : α → M) :
    ∑ b ∈ S.erase a, f b = ∑ b ∈ S, if b = a then 0 else f b := by
  by_cases ha : a ∈ S
  · rw [← Finset.add_sum_erase S _ ha]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp [(Finset.mem_erase.mp hb).1]
  · rw [Finset.erase_eq_of_notMem ha]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : b ≠ a := fun h => ha (h ▸ hb)
    simp [hne]

private lemma kosD_kosD_eq_zero (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (c : KCochains K) (S : Finset (Fin l)) (p k : ℕ)
    (a : Index l p) (x : Coord m) :
    kosD u i₀ a₀ K (kosD u i₀ a₀ K c) S p k a x = 0 := by
  unfold kosD
  have hinner : ∑ j₁ ∈ S, (ksign j₁ S * sigmaSec u i₀ a₀ j₁ (a 0) x) •
      (((-1 : ℂ) ^ (p + k)) • ∑ j₂ ∈ S.erase j₁,
        (ksign j₂ (S.erase j₁) * sigmaSec u i₀ a₀ j₂ (a 0) x) •
        c ((S.erase j₁).erase j₂) p k a x) =
      ((-1 : ℂ) ^ (p + k)) • ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁,
        (ksign j₁ S * ksign j₂ (S.erase j₁) *
          (sigmaSec u i₀ a₀ j₁ (a 0) x * sigmaSec u i₀ a₀ j₂ (a 0) x)) •
        c ((S.erase j₁).erase j₂) p k a x := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [smul_smul]
    congr 1; ring
  rw [hinner]
  set f : Fin l → Fin l → Mat (K.obj k).rk 1 := fun j₁ j₂ =>
    (ksign j₁ S * ksign j₂ (S.erase j₁) *
      (sigmaSec u i₀ a₀ j₁ (a 0) x * sigmaSec u i₀ a₀ j₂ (a 0) x)) •
    c ((S.erase j₁).erase j₂) p k a x
  suffices hsum : ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, f j₁ j₂ = 0 by
    rw [hsum, smul_zero, smul_zero]
  have hswap : ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, f j₁ j₂ =
      ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, f j₂ j₁ := by
    calc
      ∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, f j₁ j₂
          = ∑ j₁ ∈ S, ∑ j₂ ∈ S, if j₂ = j₁ then 0 else f j₁ j₂ :=
            Finset.sum_congr rfl fun j₁ _ => sum_erase_eq_sum_ite S j₁ (fun j₂ => f j₁ j₂)
      _ = ∑ j₂ ∈ S, ∑ j₁ ∈ S, if j₂ = j₁ then 0 else f j₁ j₂ := Finset.sum_comm
      _ = ∑ j₂ ∈ S, ∑ j₁ ∈ S, if j₁ = j₂ then 0 else f j₁ j₂ := by
            refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₁ _ => ?_
            by_cases h : j₁ = j₂
            · simp [h]
            · simp [h, Ne.symm h]
      _ = ∑ j₂ ∈ S, ∑ j₁ ∈ S.erase j₂, f j₁ j₂ :=
            Finset.sum_congr rfl fun j₂ _ => (sum_erase_eq_sum_ite S j₂ (fun j₁ => f j₁ j₂)).symm
  have hadd : (∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, f j₁ j₂) +
      (∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, f j₁ j₂) = 0 := by
    conv_lhs => rhs; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j₁ hj₁ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j₂ hj₂ => ?_
    have hne : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₂).1.symm
    have hj₂S : j₂ ∈ S := (Finset.mem_erase.mp hj₂).2
    dsimp only [f]
    rw [Finset.erase_right_comm, mul_comm (sigmaSec u i₀ a₀ j₂ (a 0) x)]
    rw [← add_smul]
    have hcoeff : ksign j₁ S * ksign j₂ (S.erase j₁) *
        (sigmaSec u i₀ a₀ j₁ (a 0) x * sigmaSec u i₀ a₀ j₂ (a 0) x) +
        ksign j₂ S * ksign j₁ (S.erase j₂) *
        (sigmaSec u i₀ a₀ j₁ (a 0) x * sigmaSec u i₀ a₀ j₂ (a 0) x) = 0 := by
      have hac := ksign_anticomm hne hj₁ hj₂S
      linear_combination (sigmaSec u i₀ a₀ j₁ (a 0) x * sigmaSec u i₀ a₀ j₂ (a 0) x) * hac
    rw [hcoeff, zero_smul]
  have h2 : (2 : ℂ) • (∑ j₁ ∈ S, ∑ j₂ ∈ S.erase j₁, f j₁ j₂) = 0 := by
    rw [two_smul]; exact hadd
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma totD_smul_parity {E : VBundle m l} {K : SequenceData m l} (c : Cochains E K)
    (p k : ℕ) (a : Index l p) (x : Coord m) :
    totD E K (fun p' k' a' x' => ((-1 : ℂ) ^ (p' + k')) • c p' k' a' x') p k a x =
      - (((-1 : ℂ) ^ (p + k)) • totD E K c p k a x) := by
  unfold totD
  rw [smul_add, neg_add]
  congr 1
  · cases p with
    | zero => simp [Across]
    | succ p =>
      simp only [Across, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpow : (-1 : ℂ) ^ (p + 1 + k) = - ((-1 : ℂ) ^ (p + k)) := by
        rw [show p + 1 + k = (p + k) + 1 by omega, pow_succ]; ring
      split_ifs <;> simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hpow, mul_comm]
  · cases k with
    | zero => simp [Up]
    | succ k =>
      simp only [Up, Matrix.mul_smul, smul_smul]
      have hpow : (-1 : ℂ) ^ (p + (k + 1)) = - ((-1 : ℂ) ^ (p + k)) := by
        rw [show p + (k + 1) = (p + k) + 1 by omega, pow_succ]; ring
      rw [hpow, ← neg_smul]
      congr 1; ring

private lemma totD_sum {ι : Type*} (T : Finset ι) {E : VBundle m l} {K : SequenceData m l}
    (c : ι → Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    totD E K (fun p' k' a' x' => ∑ i ∈ T, c i p' k' a' x') p k a x =
      ∑ i ∈ T, totD E K (c i) p k a x := by
  induction T using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    unfold totD
    cases p <;> cases k <;> simp [Across, Up]
  | cons i T hi ih =>
    simp only [Finset.sum_cons]
    have hadd := totD_add (c i) (fun p' k' a' x' => ∑ r ∈ T, c r p' k' a' x') p k a x
    change totD E K (addC (c i) (fun p' k' a' x' => ∑ r ∈ T, c r p' k' a' x')) p k a x = _
    rw [hadd, ih]

private lemma totD_const_smul {E : VBundle m l} {K : SequenceData m l} (z : ℂ) (c : Cochains E K)
    (p k : ℕ) (a : Index l p) (x : Coord m) :
    totD E K (fun p' k' a' x' => z • c p' k' a' x') p k a x = z • totD E K c p k a x := by
  unfold totD
  rw [smul_add]
  congr 1
  · cases p with
    | zero => simp [Across]
    | succ p =>
      simp only [Across, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
  · cases k with
    | zero => simp [Up]
    | succ k =>
      simp only [Up, Matrix.mul_smul, smul_smul, mul_comm]

private lemma totAU_kosD_add_kosD_totAU_eq_zero {X : Set (Coord m)} (u : Fin l → Fin m)
    (i₀ : Fin l) (a₀ : Coord m) {K : SequenceData m l} (c : KCochains K)
    (S : Finset (Fin l)) (p k : ℕ) (a : Index l p) {x : Coord m}
    (hx : x ∈ Meet (fun i => {x ∈ X | x (u i) ≠ 0}) a) :
    totAU u K (kosD u i₀ a₀ K c) S p k a x + kosD u i₀ a₀ K (totAU u K c) S p k a x = 0 := by
  unfold totAU kosD
  rw [totD_smul_parity (E := LBundle u S.card)]
  rw [totD_sum]
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  conv_lhs => rhs; rw [Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hcard : (S.erase j).card + 1 = S.card := Finset.card_erase_add_one hj
  let M : Fin l → Coord m → Mat (LBundle u (S.erase j).card).rk (LBundle u S.card).rk :=
    fun i y => sigmaSec u i₀ a₀ j i y • (1 : Mat 1 1)
  have hcompat : ∀ i i', ∀ y ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u i') ≠ 0},
      M i y * (LBundle u S.card).tr i i' y = (LBundle u (S.erase j).card).tr i i' y * M i' y := by
    intro i i' y hy
    rw [← hcard]
    exact sigmaSec_glues u i₀ a₀ j (S.erase j).card i i' hy
  have hterm : (fun p' k' a' x' =>
      (ksign j S * sigmaSec u i₀ a₀ j (a' 0) x') • c (S.erase j) p' k' a' x') =
      (fun p' k' a' x' => ksign j S •
        mapR (E₁ := LBundle u (S.erase j).card) (E₂ := LBundle u S.card) M (c (S.erase j)) p' k' a' x') := by
    funext p' k' a' x'
    simp [mapR, M, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  rw [hterm, totD_const_smul, totD_mapR_comm hcompat (c (S.erase j)) p k a hx]
  simp only [M, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  rw [neg_add_eq_zero]

private lemma fullD_fullD_eq_zero {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    (c : KCochains K) (S : Finset (Fin l)) (p k : ℕ) (a : Index l p) {x : Coord m}
    (hx : x ∈ Meet (fun i => {x ∈ X | x (u i) ≠ 0}) a) :
    fullD u i₀ a₀ K (fullD u i₀ a₀ K c) S p k a x = 0 := by
  have h1 : fullD u i₀ a₀ K (fullD u i₀ a₀ K c) S p k a x =
      totAU u K (totAU u K c) S p k a x +
      (totAU u K (kosD u i₀ a₀ K c) S p k a x + kosD u i₀ a₀ K (totAU u K c) S p k a x) +
      kosD u i₀ a₀ K (kosD u i₀ a₀ K c) S p k a x := by
    unfold fullD
    have hAU := totD_add (E := LBundle u S.card) (K := K) (totAU u K c S) (kosD u i₀ a₀ K c S) p k a x
    have hK2 : kosD u i₀ a₀ K (fun S' p' k' a' x' =>
        totAU u K c S' p' k' a' x' + kosD u i₀ a₀ K c S' p' k' a' x') S p k a x =
        kosD u i₀ a₀ K (totAU u K c) S p k a x +
        kosD u i₀ a₀ K (kosD u i₀ a₀ K c) S p k a x := by
      unfold kosD
      rw [← smul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ => smul_add _ _ _
    change totD (LBundle u S.card) K (addC (totAU u K c S) (kosD u i₀ a₀ K c S)) p k a x + _ = _
    rw [hAU, hK2]
    dsimp only [totAU]
    abel
  rw [h1]
  have hAA : totAU u K (totAU u K c) S p k a x = 0 :=
    totD_totD_eq_zero (glues_LBundle u S.card) hK (c S) p k a hx
  have hAK := totAU_kosD_add_kosD_totAU_eq_zero u i₀ a₀ c S p k a hx
  have hKK := kosD_kosD_eq_zero u i₀ a₀ c S p k a x
  rw [hAA, hAK, hKK, add_zero, add_zero]

private lemma fullD_exact {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    (hZero : ∀ d < l, ∀ t, ZeroHom (fun i => {x ∈ X | x (u i) ≠ 0}) (LBundle u d) K t)
    (T : ℕ) {c : KCochains K}
    (hc_reg : RegKCochain (fun i => {x ∈ X | x (u i) ≠ 0}) i₀ K c)
    (hc_coc : ∀ S, i₀ ∉ S → ∀ p k, p + k + S.card = T + 1 → ∀ a,
      ∀ x ∈ Meet (fun i => {x ∈ X | x (u i) ≠ 0}) a, fullD u i₀ a₀ K c S p k a x = 0) :
    ∃ b : KCochains K, RegKCochain (fun i => {x ∈ X | x (u i) ≠ 0}) i₀ K b ∧
      ∀ S, i₀ ∉ S → ∀ p k, p + k + S.card = T → ∀ a,
        ∀ x ∈ Meet (fun i => {x ∈ X | x (u i) ≠ 0}) a,
          c S p k a x = fullD u i₀ a₀ K b S p k a x := by
  let U := fun i => {x ∈ X | x (u i) ≠ 0}
  have h_ind : ∀ q : ℕ, q ≤ l →
      ∃ b : KCochains K, RegKCochain U i₀ K b ∧
        ∀ S, i₀ ∉ S → S.card < q → ∀ p k, p + k + S.card = T → ∀ a,
          ∀ x ∈ Meet U a, c S p k a x = fullD u i₀ a₀ K b S p k a x := by
    intro q
    induction q with
    | zero =>
      intro _
      exact ⟨zeroKC K, regKCochain_zero i₀ K, fun _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
    | succ q ih =>
      intro hql
      obtain ⟨b, hb_reg, hb_eq⟩ := ih (Nat.le_of_succ_le hql)
      let c' : KCochains K := subKC c (fullD u i₀ a₀ K b)
      have hc'_reg : RegKCochain U i₀ K c' :=
        regKCochain_sub hc_reg (regKCochain_fullD u i₀ a₀ hK hb_reg)
      have hc'_van : ∀ S, i₀ ∉ S → S.card < q → ∀ p k, p + k + S.card = T → ∀ a,
          ∀ x ∈ Meet U a, c' S p k a x = 0 := by
        intro S hS hSq p k hpk a x hx
        simp only [c', subKC, hb_eq S hS hSq p k hpk a x hx, sub_self]
      have hc'_coc : ∀ S, i₀ ∉ S → ∀ p k, p + k + S.card = T + 1 → ∀ a,
          ∀ x ∈ Meet U a, fullD u i₀ a₀ K c' S p k a x = 0 := by
        intro S hS p k hpk a x hx
        rw [fullD_sub, hc_coc S hS p k hpk a x hx, fullD_fullD_eq_zero u i₀ a₀ hK b S p k a hx, sub_zero]
      have hsolve : ∀ S : Finset (Fin l), ∃ bS : Cochains (LBundle u S.card) K,
          (i₀ ∉ S → RegularCochain U (LBundle u S.card) K bS) ∧
          (i₀ ∉ S → S.card = q → ∀ p k, p + k + S.card = T → ∀ a, ∀ x ∈ Meet U a,
            c' S p k a x = totD (LBundle u S.card) K bS p k a x) := by
        intro S
        by_cases hcond : i₀ ∉ S ∧ S.card = q ∧ q ≤ T
        · rcases hcond with ⟨hS, hSc, hqT⟩
          have htot_coc : ∀ p k, p + k = (T - q) + 1 → ∀ a, ∀ x ∈ Meet U a,
              Across (LBundle u S.card) K (c' S) p k a x +
              Up (LBundle u S.card) K (c' S) p k a x = 0 := by
            intro p k hpk a x hx
            have hfull := hc'_coc S hS p k (by omega) a x hx
            have hkos0 : kosD u i₀ a₀ K c' S p k a x = 0 := by
              unfold kosD
              rw [Finset.sum_eq_zero, smul_zero]
              intro j hj
              have hSj : i₀ ∉ S.erase j := fun h => hS (Finset.mem_of_mem_erase h)
              have hcard : (S.erase j).card + 1 = S.card := Finset.card_erase_add_one hj
              rw [hc'_van (S.erase j) hSj (by omega) p k (by omega) a x hx, smul_zero]
            simpa [fullD, totAU, totD, hkos0, add_zero] using hfull
          have hql' : S.card < l := by omega
          obtain ⟨bS, hbS_reg, hbS_eq⟩ :=
            hZero S.card hql' (T - q) (c' S) (hc'_reg S hS) htot_coc
          exact ⟨bS, fun _ => hbS_reg, fun _ _ p k hpk a x hx => hbS_eq p k (by omega) a x hx⟩
        · refine ⟨zeroC (LBundle u S.card) K, fun _ => regularCochain_zero _ _,
            fun hS hSc p k hpk _ _ _ => ?_⟩
          exfalso; exact hcond ⟨hS, hSc, by omega⟩
      choose bStep hbStep_reg hbStep_eq using hsolve
      let bDelta : KCochains K := fun S p k a x =>
        if i₀ ∉ S ∧ S.card = q then bStep S p k a x else 0
      have hbDelta_reg : RegKCochain U i₀ K bDelta := by
        intro S hS p k a
        by_cases hq : S.card = q
        · have heq : bDelta S p k a = bStep S p k a := by
            funext x; simp [bDelta, hS, hq]
          rw [heq]; exact hbStep_reg S hS p k a
        · have heq : bDelta S p k a = fun _ => 0 := by
            funext x; simp [bDelta, hq]
          rw [heq]; exact regMat_zero _
      refine ⟨addKC b bDelta, regKCochain_add hb_reg hbDelta_reg, ?_⟩
      intro S hS hSq1 p k hpk a x hx
      rw [fullD_add]
      by_cases hlt : S.card < q
      · have htot0 : totAU u K bDelta S p k a x = 0 := by
          unfold totAU totD
          have hzeroS : bDelta S = zeroC (LBundle u S.card) K := by
            funext p' k' a' x'; simp [bDelta, zeroC, ne_of_lt hlt]
          rw [hzeroS]
          cases p <;> cases k <;> simp [Across, Up, zeroC]
        have hkos0 : kosD u i₀ a₀ K bDelta S p k a x = 0 := by
          unfold kosD
          rw [Finset.sum_eq_zero, smul_zero]
          intro j hj
          have hcard : (S.erase j).card < q := lt_of_le_of_lt (Finset.card_erase_le) hlt
          simp [bDelta, ne_of_lt hcard]
        have hfbD : fullD u i₀ a₀ K bDelta S p k a x = 0 := by
          unfold fullD; rw [htot0, hkos0, add_zero]
        rw [hfbD, add_zero]
        exact hb_eq S hS hlt p k hpk a x hx
      · have hSc : S.card = q := by omega
        have htot_eq : totAU u K bDelta S p k a x = c' S p k a x := by
          unfold totAU
          have hS_eq : bDelta S = bStep S := by
            funext p' k' a' x'; simp [bDelta, hS, hSc]
          rw [hS_eq]
          exact (hbStep_eq S hS hSc p k hpk a x hx).symm
        have hkos0 : kosD u i₀ a₀ K bDelta S p k a x = 0 := by
          unfold kosD
          rw [Finset.sum_eq_zero, smul_zero]
          intro j hj
          have hcard : (S.erase j).card + 1 = S.card := Finset.card_erase_add_one hj
          simp [bDelta, show (S.erase j).card ≠ q by omega]
        have hfbD : fullD u i₀ a₀ K bDelta S p k a x = c' S p k a x := by
          unfold fullD; rw [htot_eq, hkos0, add_zero]
        rw [hfbD]
        simp [c', subKC]
  obtain ⟨b, hb_reg, hb_eq⟩ := h_ind l le_rfl
  refine ⟨b, hb_reg, fun S hS p k hpk a x hx => ?_⟩
  have hsub : S ⊆ Finset.univ.erase i₀ := by
    intro r hr
    exact Finset.mem_erase.mpr ⟨fun he => hS (he ▸ hr), Finset.mem_univ r⟩
  have hlt : S.card < l := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at hle
    have hlpos : 0 < l := Fin.pos i₀
    omega
  exact hb_eq S hS hlt p k hpk a x hx

end KoszulTotalComplex


section CechKoszulExtension

variable {m l : ℕ}

private abbrev LocalK (K : SequenceData m l) :=
  Finset (Fin l) → ∀ k : ℕ, Coord m → Mat (K.obj k).rk 1

private def RegLocalK (U : Set (Coord m)) (i₀ : Fin l) (K : SequenceData m l) (w : LocalK K) : Prop :=
  ∀ S, i₀ ∉ S → ∀ k, RegMat U (w S k)

private noncomputable def dKChart (K : SequenceData m l) (i : Fin l) (w : LocalK K) : LocalK K
  | _, 0, _ => 0
  | S, k + 1, x => K.d k i x * w S k x

private noncomputable def dKosChart (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    (K : SequenceData m l) (i : Fin l) (w : LocalK K) : LocalK K :=
  fun S k x =>
    ((-1 : ℂ) ^ k) • ∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j i x) • w (S.erase j) k x

private noncomputable def Dchart (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    (K : SequenceData m l) (i : Fin l) (w : LocalK K) : LocalK K :=
  fun S k x => dKChart K i w S k x + dKosChart u i₀ a₀ K i w S k x

private noncomputable def trBundle (u : Fin l → Fin m) (K : SequenceData m l)
    (i j : Fin l) (w : LocalK K) : LocalK K :=
  fun S k x => ((x (u j) / x (u i)) ^ S.card) • ((K.obj k).tr i j x * w S k x)

private noncomputable def psiSec (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    (N : ℕ) (i : Fin l) (x : Coord m) : ℂ :=
  if i = i₀ then 1 else ((a₀ (u i) / a₀ (u i₀)) * (x (u i₀) / x (u i))) ^ N

private noncomputable def qPolySec (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    (N : ℕ) (i : Fin l) (x : Coord m) : ℂ :=
  if i = i₀ then 0 else ∑ r ∈ Finset.range N, ((a₀ (u i) / a₀ (u i₀)) * (x (u i₀) / x (u i))) ^ r

private noncomputable def qOpSec (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    (N : ℕ) (r i : Fin l) (x : Coord m) : ℂ :=
  (x (u i) / x (u r)) * qPolySec u i₀ a₀ N r x

private noncomputable def Hop (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    (K : SequenceData m l) (N : ℕ) (r i : Fin l) (w : LocalK K) : LocalK K :=
  fun S k x =>
    if r = i₀ ∨ r ∈ S then 0
    else ((-1 : ℂ) ^ k * ksign r (insert r S) * qOpSec u i₀ a₀ N r i x) • w (insert r S) k x

private noncomputable def Hchain (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    (K : SequenceData m l) (N : ℕ) (i : Fin l) :
    ∀ {p : ℕ}, (Fin p → Fin l) → LocalK K → LocalK K
  | 0, _, w => w
  | _ + 1, b, w => Hop u i₀ a₀ K N (b 0) i (Hchain u i₀ a₀ K N i (fun t => b t.succ) w)

private lemma reg_psiSec {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    (N : ℕ) (i : Fin l) :
    Reg {x ∈ X | x (u i) ≠ 0} (psiSec u i₀ a₀ N i) := by
  unfold psiSec
  split_ifs
  · exact reg_const _ 1
  · exact reg_pow (reg_smul _ (reg_coord_div i i₀)) N

private lemma reg_qPolySec {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    (N : ℕ) (i : Fin l) :
    Reg {x ∈ X | x (u i) ≠ 0} (qPolySec u i₀ a₀ N i) := by
  unfold qPolySec
  split_ifs
  · exact reg_zero _
  · exact reg_sum (Finset.range N) _ fun r _ => reg_pow (reg_smul _ (reg_coord_div i i₀)) r

private lemma reg_qOpSec {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    (N : ℕ) (r i : Fin l) :
    Reg ({x ∈ X | x (u r) ≠ 0} ∩ {x ∈ X | x (u i) ≠ 0}) (qOpSec u i₀ a₀ N r i) := by
  unfold qOpSec
  exact reg_mul (reg_mono (fun x hx => hx.1) (reg_coord_div r i))
    (reg_mono (fun x hx => hx.1) (reg_qPolySec u i₀ a₀ N r))

private lemma qOp_mul_sigma {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    (N : ℕ) (r i : Fin l) {x : Coord m}
    (hx : x ∈ {x ∈ X | x (u r) ≠ 0} ∩ {x ∈ X | x (u i) ≠ 0}) :
    qOpSec u i₀ a₀ N r i x * sigmaSec u i₀ a₀ r i x = 1 - psiSec u i₀ a₀ N r x := by
  unfold qOpSec qPolySec psiSec sigmaSec
  by_cases hr : r = i₀
  · simp [hr]
  · simp only [hr, ↓reduceIte]
    set y : ℂ := (a₀ (u r) / a₀ (u i₀)) * (x (u i₀) / x (u r))
    have hxi : x (u i) ≠ 0 := hx.2.2
    have hxr : x (u r) ≠ 0 := hx.1.2
    have hsig : (x (u i) / x (u r)) * ((x (u r) - a₀ (u r) / a₀ (u i₀) * x (u i₀)) / x (u i)) = 1 - y := by
      dsimp only [y]
      field_simp [hxi, hxr]
    calc
      (x (u i) / x (u r)) * (∑ k ∈ Finset.range N, y ^ k) *
          ((x (u r) - a₀ (u r) / a₀ (u i₀) * x (u i₀)) / x (u i))
          = (∑ k ∈ Finset.range N, y ^ k) *
            ((x (u i) / x (u r)) * ((x (u r) - a₀ (u r) / a₀ (u i₀) * x (u i₀)) / x (u i))) := by ring
      _ = (∑ k ∈ Finset.range N, y ^ k) * (1 - y) := by rw [hsig]
      _ = 1 - y ^ N := by
            have := geom_sum_mul_neg y N
            linear_combination this

private lemma regLocalK_Dchart {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    (i : Fin l) {w : LocalK K} (hw : RegLocalK {x ∈ X | x (u i) ≠ 0} i₀ K w) :
    RegLocalK {x ∈ X | x (u i) ≠ 0} i₀ K (Dchart u i₀ a₀ K i w) := by
  intro S hS k
  apply regMat_add
  · cases k with
    | zero => exact regMat_zero _
    | succ k => exact regMat_mul (hK.2.2.1 k i) (hw S hS k)
  · refine regMat_smul _ (regMat_sum S _ fun j hj => ?_)
    have hSj : i₀ ∉ S.erase j := fun h => hS (Finset.mem_of_mem_erase h)
    intro r s
    have heq : (fun x => ((ksign j S * sigmaSec u i₀ a₀ j i x) • w (S.erase j) k x) r s) =
        (fun x => ksign j S * (sigmaSec u i₀ a₀ j i x * w (S.erase j) k x r s)) := by
      ext x; simp [mul_assoc]
    rw [heq]
    exact reg_smul _ (reg_mul (reg_sigmaSec u i₀ a₀ j i) (hw (S.erase j) hSj k r s))

private lemma regLocalK_trBundle {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l)
    {K : SequenceData m l} (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    (i j : Fin l) {U : Set (Coord m)}
    (hUi : U ⊆ {x ∈ X | x (u i) ≠ 0}) (hUj : U ⊆ {x ∈ X | x (u j) ≠ 0})
    {w : LocalK K} (hw : RegLocalK U i₀ K w) :
    RegLocalK U i₀ K (trBundle u K i j w) := by
  intro S hS k r s
  have hpow : Reg U (fun x => (x (u j) / x (u i)) ^ S.card) :=
    reg_pow (reg_mono hUi (reg_coord_div i j)) S.card
  have htr : RegMat U ((K.obj k).tr i j) :=
    regMat_mono (U := {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0}) (fun x hx => ⟨hUi hx, hUj hx⟩) ((hK.2.1 k).1 i j)
  have hmul := regMat_mul htr (hw S hS k) r s
  exact reg_mul hpow hmul

private lemma regLocalK_Hop {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (N : ℕ) (r i : Fin l) {U : Set (Coord m)}
    (hUr : U ⊆ {x ∈ X | x (u r) ≠ 0}) (hUi : U ⊆ {x ∈ X | x (u i) ≠ 0})
    {w : LocalK K} (hw : RegLocalK U i₀ K w) :
    RegLocalK U i₀ K (Hop u i₀ a₀ K N r i w) := by
  intro S hS k
  unfold Hop
  by_cases hcond : r = i₀ ∨ r ∈ S
  · have heq : (fun x => if r = i₀ ∨ r ∈ S then (0 : Mat (K.obj k).rk 1)
        else ((-1 : ℂ) ^ k * ksign r (insert r S) * qOpSec u i₀ a₀ N r i x) • w (insert r S) k x) =
        fun _ => 0 := by funext x; simp [hcond]
    rw [heq]; exact regMat_zero _
  · push Not at hcond
    have hrS : i₀ ∉ insert r S := by simp [Ne.symm hcond.1, hS]
    have heq : (fun x => if r = i₀ ∨ r ∈ S then (0 : Mat (K.obj k).rk 1)
        else ((-1 : ℂ) ^ k * ksign r (insert r S) * qOpSec u i₀ a₀ N r i x) • w (insert r S) k x) =
        fun x => ((-1 : ℂ) ^ k * ksign r (insert r S)) •
          (qOpSec u i₀ a₀ N r i x • w (insert r S) k x) := by
      funext x; simp [hcond.1, hcond.2, smul_smul]
    rw [heq]
    refine regMat_smul _ fun a b => ?_
    exact reg_mul (reg_mono (U := {x ∈ X | x (u r) ≠ 0} ∩ {x ∈ X | x (u i) ≠ 0}) (fun x hx => ⟨hUr hx, hUi hx⟩) (reg_qOpSec u i₀ a₀ N r i))
      (hw (insert r S) hrS k a b)

private lemma regLocalK_Hchain {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (N : ℕ) (i : Fin l) {U : Set (Coord m)}
    (hUi : U ⊆ {x ∈ X | x (u i) ≠ 0})
    {p : ℕ} (b : Fin p → Fin l) (hUb : ∀ t, U ⊆ {x ∈ X | x (u (b t)) ≠ 0})
    {w : LocalK K} (hw : RegLocalK U i₀ K w) :
    RegLocalK U i₀ K (Hchain u i₀ a₀ K N i b w) := by
  induction p with
  | zero => exact hw
  | succ p ih =>
    exact regLocalK_Hop u i₀ a₀ N (b 0) i (hUb 0) hUi (ih (fun t => b t.succ) (fun t => hUb t.succ))

private lemma Dchart_add (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (i : Fin l) (w₁ w₂ : LocalK K) (S : Finset (Fin l)) (k : ℕ) (x : Coord m) :
    Dchart u i₀ a₀ K i (fun S' k' x' => w₁ S' k' x' + w₂ S' k' x') S k x =
      Dchart u i₀ a₀ K i w₁ S k x + Dchart u i₀ a₀ K i w₂ S k x := by
  unfold Dchart dKosChart
  have h1 : dKChart K i (fun S' k' x' => w₁ S' k' x' + w₂ S' k' x') S k x =
      dKChart K i w₁ S k x + dKChart K i w₂ S k x := by
    cases k <;> simp [dKChart, Matrix.mul_add]
  rw [h1]
  have h2 : ∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j i x) • (w₁ (S.erase j) k x + w₂ (S.erase j) k x) =
      (∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j i x) • w₁ (S.erase j) k x) +
      (∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j i x) • w₂ (S.erase j) k x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => smul_add _ _ _
  rw [h2, smul_add]
  abel

private lemma Dchart_sub (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (i : Fin l) (w₁ w₂ : LocalK K) (S : Finset (Fin l)) (k : ℕ) (x : Coord m) :
    Dchart u i₀ a₀ K i (fun S' k' x' => w₁ S' k' x' - w₂ S' k' x') S k x =
      Dchart u i₀ a₀ K i w₁ S k x - Dchart u i₀ a₀ K i w₂ S k x := by
  unfold Dchart dKosChart
  have h1 : dKChart K i (fun S' k' x' => w₁ S' k' x' - w₂ S' k' x') S k x =
      dKChart K i w₁ S k x - dKChart K i w₂ S k x := by
    cases k <;> simp [dKChart, Matrix.mul_sub]
  rw [h1]
  have h2 : ∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j i x) • (w₁ (S.erase j) k x - w₂ (S.erase j) k x) =
      (∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j i x) • w₁ (S.erase j) k x) -
      (∑ j ∈ S, (ksign j S * sigmaSec u i₀ a₀ j i x) • w₂ (S.erase j) k x) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => smul_sub _ _ _
  rw [h2, smul_sub]
  abel

private lemma Dchart_smul_fn (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (i : Fin l) (f : Coord m → ℂ) (w : LocalK K)
    (S : Finset (Fin l)) (k : ℕ) (x : Coord m) :
    Dchart u i₀ a₀ K i (fun S' k' x' => f x' • w S' k' x') S k x =
      f x • Dchart u i₀ a₀ K i w S k x := by
  unfold Dchart dKosChart
  rw [smul_add]
  congr 1
  · cases k <;> simp [dKChart, Matrix.mul_smul]
  · rw [smul_comm (f x) ((-1 : ℂ) ^ k)]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [smul_comm]

private lemma Dchart_sum {ι : Type*} (T : Finset ι) (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (i : Fin l) (w : ι → LocalK K) (S : Finset (Fin l)) (k : ℕ) (x : Coord m) :
    Dchart u i₀ a₀ K i (fun S' k' x' => ∑ r ∈ T, w r S' k' x') S k x =
      ∑ r ∈ T, Dchart u i₀ a₀ K i (w r) S k x := by
  induction T using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    unfold Dchart dKosChart
    cases k <;> simp [dKChart]
  | cons r T hr ih =>
    simp only [Finset.sum_cons]
    rw [Dchart_add, ih]

private lemma Dchart_congr_pt (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (i : Fin l) {w₁ w₂ : LocalK K} (S : Finset (Fin l)) (k : ℕ) (x : Coord m)
    (heq : ∀ S' k', i₀ ∉ S' → w₁ S' k' x = w₂ S' k' x) (hS : i₀ ∉ S) :
    Dchart u i₀ a₀ K i w₁ S k x = Dchart u i₀ a₀ K i w₂ S k x := by
  unfold Dchart dKosChart
  congr 1
  · cases k with
    | zero => rfl
    | succ k => simp [dKChart, heq S k hS]
  · congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hSj : i₀ ∉ S.erase j := fun h => hS (Finset.mem_of_mem_erase h)
    rw [heq (S.erase j) k hSj]

private lemma Dchart_Dchart_eq_zero {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    (i : Fin l) (w : LocalK K) (S : Finset (Fin l)) (k : ℕ) {x : Coord m}
    (hx : x ∈ {x ∈ X | x (u i) ≠ 0}) :
    Dchart u i₀ a₀ K i (Dchart u i₀ a₀ K i w) S k x = 0 := by
  let c : KCochains K := fun S' _ k' _ x' => w S' k' x'
  let a : Index l 0 := fun _ => i
  have hxa : x ∈ Meet (fun j => {x ∈ X | x (u j) ≠ 0}) a := fun _ => hx
  have hfull_eq : ∀ (w' : LocalK K) (S' : Finset (Fin l)) (k' : ℕ),
      fullD u i₀ a₀ K (fun S'' _ k'' _ x'' => w' S'' k'' x'') S' 0 k' a x =
      Dchart u i₀ a₀ K i w' S' k' x := by
    intro w' S' k'
    unfold fullD totAU totD kosD Dchart dKosChart
    have hA : Across (LBundle u S'.card) K (fun _ k'' _ x'' => w' S' k'' x'') 0 k' a x = 0 := rfl
    have hU : Up (LBundle u S'.card) K (fun _ k'' _ x'' => w' S' k'' x'') 0 k' a x = dKChart K i w' S' k' x := by
      cases k' <;> simp [Up, dKChart, a]
    simp [hA, hU, a]
  have h2 := fullD_fullD_eq_zero u i₀ a₀ hK c S 0 k a hxa
  have hinner : fullD u i₀ a₀ K (fullD u i₀ a₀ K c) S 0 k a x =
      Dchart u i₀ a₀ K i (Dchart u i₀ a₀ K i w) S k x := by
    have hA : Across (LBundle u S.card) K (fullD u i₀ a₀ K c S) 0 k a x = 0 := rfl
    have hU : Up (LBundle u S.card) K (fullD u i₀ a₀ K c S) 0 k a x =
        dKChart K i (Dchart u i₀ a₀ K i w) S k x := by
      cases k with
      | zero => simp [Up, dKChart]
      | succ k =>
        simp only [Up, dKChart, pow_zero, one_smul, a]
        congr 1
        exact hfull_eq w S k
    change Across (LBundle u S.card) K (fullD u i₀ a₀ K c S) 0 k a x +
        Up (LBundle u S.card) K (fullD u i₀ a₀ K c S) 0 k a x +
        kosD u i₀ a₀ K (fullD u i₀ a₀ K c) S 0 k a x =
        dKChart K i (Dchart u i₀ a₀ K i w) S k x +
        dKosChart u i₀ a₀ K i (Dchart u i₀ a₀ K i w) S k x
    rw [hA, zero_add, hU]
    congr 1
    unfold kosD dKosChart
    simp only [zero_add, a]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact hfull_eq w (S.erase j) k
  rw [← hinner]
  exact h2

private lemma Dchart_trBundle {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    (i j : Fin l) (w : LocalK K) (S : Finset (Fin l)) (k : ℕ) {x : Coord m}
    (hx : x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0}) :
    Dchart u i₀ a₀ K i (trBundle u K i j w) S k x = trBundle u K i j (Dchart u i₀ a₀ K j w) S k x := by
  unfold Dchart trBundle
  rw [Matrix.mul_add, smul_add]
  congr 1
  · cases k with
    | zero => simp [dKChart]
    | succ k =>
      simp only [dKChart, Matrix.mul_smul, ← Matrix.mul_assoc]
      rw [hK.2.2.2.1 k i j x hx, Matrix.mul_assoc]
  · unfold dKosChart
    rw [Matrix.mul_smul, smul_comm ((x (u j) / x (u i)) ^ S.card) ((-1 : ℂ) ^ k)]
    congr 1
    conv_rhs => rw [Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hcard : (S.erase r).card + 1 = S.card := Finset.card_erase_add_one hr
    rw [Matrix.mul_smul, smul_smul, smul_smul]
    congr 1
    have hxi : x (u i) ≠ 0 := hx.1.2
    have hxj : x (u j) ≠ 0 := hx.2.2
    rw [← hcard, pow_succ]
    unfold sigmaSec
    field_simp [hxi, hxj]

private lemma trBundle_self {X : Set (Coord m)} (u : Fin l → Fin m)
    {K : SequenceData m l} (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    (i : Fin l) (w : LocalK K) (S : Finset (Fin l)) (k : ℕ) {x : Coord m}
    (hx : x ∈ {x ∈ X | x (u i) ≠ 0}) :
    trBundle u K i i w S k x = w S k x := by
  simp [trBundle, div_self hx.2, (hK.2.1 k).2.1 i x hx]

private lemma trBundle_trans {X : Set (Coord m)} (u : Fin l → Fin m)
    {K : SequenceData m l} (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    (i j r : Fin l) (w : LocalK K) (S : Finset (Fin l)) (k : ℕ) {x : Coord m}
    (hxi : x ∈ {x ∈ X | x (u i) ≠ 0}) (hxj : x ∈ {x ∈ X | x (u j) ≠ 0})
    (hxr : x ∈ {x ∈ X | x (u r) ≠ 0}) :
    trBundle u K i j (trBundle u K j r w) S k x = trBundle u K i r w S k x := by
  simp only [trBundle, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
  rw [(hK.2.1 k).2.2 i j r x ⟨⟨hxi, hxj⟩, hxr⟩]
  congr 1
  rw [← mul_pow]
  congr 1
  have hj : x (u j) ≠ 0 := hxj.2
  field_simp [hj]

private lemma trBundle_smul_fn (u : Fin l → Fin m) {K : SequenceData m l} (i j : Fin l)
    (f : Coord m → ℂ) (w : LocalK K) (S : Finset (Fin l)) (k : ℕ) (x : Coord m) :
    trBundle u K i j (fun S' k' x' => f x' • w S' k' x') S k x = f x • trBundle u K i j w S k x := by
  unfold trBundle
  rw [Matrix.mul_smul, smul_comm]

private lemma Hop_add (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (N : ℕ) (r i : Fin l) (w₁ w₂ : LocalK K)
    (S : Finset (Fin l)) (k : ℕ) (x : Coord m) :
    Hop u i₀ a₀ K N r i (fun S' k' x' => w₁ S' k' x' + w₂ S' k' x') S k x =
      Hop u i₀ a₀ K N r i w₁ S k x + Hop u i₀ a₀ K N r i w₂ S k x := by
  unfold Hop
  split_ifs <;> simp [smul_add]

private lemma Hop_smul_fn (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (N : ℕ) (r i : Fin l) (f : Coord m → ℂ) (w : LocalK K)
    (S : Finset (Fin l)) (k : ℕ) (x : Coord m) :
    Hop u i₀ a₀ K N r i (fun S' k' x' => f x' • w S' k' x') S k x =
      f x • Hop u i₀ a₀ K N r i w S k x := by
  unfold Hop
  split_ifs
  · simp
  · rw [smul_comm]

private lemma Hop_sum {ι : Type*} (T : Finset ι) (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (N : ℕ) (r i : Fin l) (w : ι → LocalK K)
    (S : Finset (Fin l)) (k : ℕ) (x : Coord m) :
    Hop u i₀ a₀ K N r i (fun S' k' x' => ∑ t ∈ T, w t S' k' x') S k x =
      ∑ t ∈ T, Hop u i₀ a₀ K N r i (w t) S k x := by
  unfold Hop
  split_ifs
  · simp
  · rw [Finset.smul_sum]

private lemma Hop_trBundle {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (N : ℕ) (r i j : Fin l) (w : LocalK K)
    (S : Finset (Fin l)) (k : ℕ) {x : Coord m}
    (hx : x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0}) :
    Hop u i₀ a₀ K N r i (trBundle u K i j w) S k x =
      trBundle u K i j (Hop u i₀ a₀ K N r j w) S k x := by
  unfold Hop trBundle
  by_cases hcond : r = i₀ ∨ r ∈ S
  · simp [hcond]
  · push Not at hcond
    simp only [hcond.1, hcond.2, or_self, ↓reduceIte, Finset.card_insert_of_notMem hcond.2,
      Matrix.mul_smul, smul_smul]
    congr 1
    unfold qOpSec
    have hxi : x (u i) ≠ 0 := hx.1.2
    have hxj : x (u j) ≠ 0 := hx.2.2
    rw [pow_succ]
    field_simp [hxi, hxj]

private lemma Hchain_trBundle {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (N : ℕ) (i j : Fin l) {p : ℕ} (b : Fin p → Fin l) (w : LocalK K)
    (S : Finset (Fin l)) (k : ℕ) {x : Coord m}
    (hx : x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0}) :
    Hchain u i₀ a₀ K N i b (trBundle u K i j w) S k x =
      trBundle u K i j (Hchain u i₀ a₀ K N j b w) S k x := by
  induction p generalizing S with
  | zero => rfl
  | succ p ih =>
    simp only [Hchain]
    have hcongr : ∀ w₁ w₂ : LocalK K,
        (∀ S', w₁ S' k x = w₂ S' k x) →
        Hop u i₀ a₀ K N (b 0) i w₁ S k x = Hop u i₀ a₀ K N (b 0) i w₂ S k x := by
      intro w₁ w₂ heq; unfold Hop; split_ifs <;> simp [heq]
    rw [hcongr _ _ (fun S' => ih (fun t => b t.succ) S')]
    exact Hop_trBundle u i₀ a₀ N (b 0) i j _ S k hx

private lemma Hchain_smul_fn (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (N : ℕ) (i : Fin l) {p : ℕ} (b : Fin p → Fin l)
    (f : Coord m → ℂ) (w : LocalK K) (S : Finset (Fin l)) (k : ℕ) (x : Coord m) :
    Hchain u i₀ a₀ K N i b (fun S' k' x' => f x' • w S' k' x') S k x =
      f x • Hchain u i₀ a₀ K N i b w S k x := by
  induction p generalizing S with
  | zero => rfl
  | succ p ih =>
    simp only [Hchain]
    have h1 : ∀ S', Hchain u i₀ a₀ K N i (fun t => b t.succ)
        (fun S' k' x' => f x' • w S' k' x') S' k x =
        f x • Hchain u i₀ a₀ K N i (fun t => b t.succ) w S' k x :=
      fun S' => ih (fun t => b t.succ) S'
    calc
      Hop u i₀ a₀ K N (b 0) i (Hchain u i₀ a₀ K N i (fun t => b t.succ)
          (fun S' k' x' => f x' • w S' k' x')) S k x
          = Hop u i₀ a₀ K N (b 0) i (fun S' k' x' =>
              f x' • Hchain u i₀ a₀ K N i (fun t => b t.succ) w S' k' x') S k x := by
            unfold Hop; split_ifs <;> simp [h1]
      _ = f x • Hop u i₀ a₀ K N (b 0) i (Hchain u i₀ a₀ K N i (fun t => b t.succ) w) S k x :=
            Hop_smul_fn u i₀ a₀ N (b 0) i f _ S k x

private lemma Hchain_congr_pt (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (N : ℕ) (i : Fin l) {p : ℕ} (b : Fin p → Fin l)
    {w₁ w₂ : LocalK K} (S : Finset (Fin l)) (k : ℕ) (x : Coord m)
    (heq : ∀ S', i₀ ∉ S' → w₁ S' k x = w₂ S' k x) (hS : i₀ ∉ S) :
    Hchain u i₀ a₀ K N i b w₁ S k x = Hchain u i₀ a₀ K N i b w₂ S k x := by
  induction p generalizing S with
  | zero => exact heq S hS
  | succ p ih =>
    simp only [Hchain]
    unfold Hop
    split_ifs with hcond
    · rfl
    · push Not at hcond
      congr 1
      exact ih (fun t => b t.succ) (insert (b 0) S) (by simp [Ne.symm hcond.1, hS])

private lemma Dchart_Hop_add_Hop_Dchart {X : Set (Coord m)} (u : Fin l → Fin m)
    (i₀ : Fin l) (a₀ : Coord m) {K : SequenceData m l} (N : ℕ) (r i : Fin l)
    (w : LocalK K) {S : Finset (Fin l)} (hS : i₀ ∉ S) (k : ℕ) {x : Coord m}
    (hx : x ∈ {x ∈ X | x (u r) ≠ 0} ∩ {x ∈ X | x (u i) ≠ 0}) :
    Dchart u i₀ a₀ K i (Hop u i₀ a₀ K N r i w) S k x +
      Hop u i₀ a₀ K N r i (Dchart u i₀ a₀ K i w) S k x =
      (1 - psiSec u i₀ a₀ N r x) • w S k x := by
  by_cases hr0 : r = i₀
  · subst hr0
    have hH0 : ∀ w' : LocalK K, ∀ S' k', Hop u r a₀ K N r i w' S' k' x = 0 := by
      intro w' S' k'; simp [Hop]
    have hdK0 : dKChart K i (Hop u r a₀ K N r i w) S k x = 0 := by
      cases k <;> simp [dKChart, hH0]
    have hdKos0 : dKosChart u r a₀ K i (Hop u r a₀ K N r i w) S k x = 0 := by
      simp [dKosChart, hH0]
    simp [Dchart, hdK0, hdKos0, hH0, psiSec]
  have hdK_cancel : dKChart K i (Hop u i₀ a₀ K N r i w) S k x +
      Hop u i₀ a₀ K N r i (dKChart K i w) S k x = 0 := by
    cases k with
    | zero => simp [dKChart, Hop]
    | succ k =>
      simp only [dKChart, Hop, hr0, false_or]
      split_ifs
      · simp
      · rw [Matrix.mul_smul, ← add_smul]
        have hcoeff : (-1 : ℂ) ^ k * ksign r (insert r S) * qOpSec u i₀ a₀ N r i x +
            (-1 : ℂ) ^ (k + 1) * ksign r (insert r S) * qOpSec u i₀ a₀ N r i x = 0 := by
          rw [pow_succ]; ring
        rw [hcoeff, zero_smul]
  have hdKos_eq : dKosChart u i₀ a₀ K i (Hop u i₀ a₀ K N r i w) S k x +
      Hop u i₀ a₀ K N r i (dKosChart u i₀ a₀ K i w) S k x =
      (1 - psiSec u i₀ a₀ N r x) • w S k x := by
    have hpow2 : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    by_cases hrS : r ∈ S
    · have h2 : Hop u i₀ a₀ K N r i (dKosChart u i₀ a₀ K i w) S k x = 0 := by
        simp [Hop, hrS]
      rw [h2, add_zero]
      unfold dKosChart
      rw [← Finset.add_sum_erase S _ hrS]
      have hrest : ∑ j ∈ S.erase r,
          (ksign j S * sigmaSec u i₀ a₀ j i x) •
            Hop u i₀ a₀ K N r i w (S.erase j) k x = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hne : j ≠ r := (Finset.mem_erase.mp hj).1
        have hrin : r ∈ S.erase j := Finset.mem_erase.mpr ⟨hne.symm, hrS⟩
        simp [Hop, hrin]
      rw [hrest, add_zero]
      simp only [Hop, hr0, Finset.notMem_erase, or_self, ↓reduceIte,
        Finset.insert_erase hrS, smul_smul]
      have hcoeff : (-1 : ℂ) ^ k * (ksign r S * sigmaSec u i₀ a₀ r i x *
          ((-1 : ℂ) ^ k * ksign r S * qOpSec u i₀ a₀ N r i x)) = 1 - psiSec u i₀ a₀ N r x := by
        calc
          _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (ksign r S * ksign r S) *
              (qOpSec u i₀ a₀ N r i x * sigmaSec u i₀ a₀ r i x) := by ring
          _ = 1 - psiSec u i₀ a₀ N r x := by
              rw [hpow2, ksign_mul_self, qOp_mul_sigma u i₀ a₀ N r i hx, one_mul, one_mul]
      rw [hcoeff]
    · have hnot : ¬ (r = i₀ ∨ r ∈ S) := fun h => h.elim hr0 hrS
      have hLHS1 : dKosChart u i₀ a₀ K i (Hop u i₀ a₀ K N r i w) S k x =
          (-1 : ℂ) ^ k • ∑ j ∈ S,
            (ksign j S * sigmaSec u i₀ a₀ j i x) • Hop u i₀ a₀ K N r i w (S.erase j) k x := rfl
      have hLHS2 : Hop u i₀ a₀ K N r i (dKosChart u i₀ a₀ K i w) S k x =
          ((-1 : ℂ) ^ k * ksign r (insert r S) * qOpSec u i₀ a₀ N r i x) •
            ((-1 : ℂ) ^ k • ((ksign r (insert r S) * sigmaSec u i₀ a₀ r i x) •
              w ((insert r S).erase r) k x)) +
          ((-1 : ℂ) ^ k * ksign r (insert r S) * qOpSec u i₀ a₀ N r i x) •
            ((-1 : ℂ) ^ k • ∑ j ∈ S,
              (ksign j (insert r S) * sigmaSec u i₀ a₀ j i x) •
                w ((insert r S).erase j) k x) := by
        unfold Hop dKosChart
        rw [if_neg hnot, Finset.sum_insert hrS, smul_add, smul_add]
      have hdiag : ((-1 : ℂ) ^ k * ksign r (insert r S) * qOpSec u i₀ a₀ N r i x) •
          ((-1 : ℂ) ^ k • ((ksign r (insert r S) * sigmaSec u i₀ a₀ r i x) •
            w ((insert r S).erase r) k x)) =
          (1 - psiSec u i₀ a₀ N r x) • w S k x := by
        rw [Finset.erase_insert hrS, smul_smul, smul_smul]
        congr 1
        calc
          _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (ksign r (insert r S) * ksign r (insert r S)) *
              (qOpSec u i₀ a₀ N r i x * sigmaSec u i₀ a₀ r i x) := by ring
          _ = 1 - psiSec u i₀ a₀ N r x := by
              rw [hpow2, ksign_mul_self, qOp_mul_sigma u i₀ a₀ N r i hx, one_mul, one_mul]
      have hcancel : ((-1 : ℂ) ^ k • ∑ j ∈ S,
          (ksign j S * sigmaSec u i₀ a₀ j i x) • Hop u i₀ a₀ K N r i w (S.erase j) k x) +
          ((-1 : ℂ) ^ k * ksign r (insert r S) * qOpSec u i₀ a₀ N r i x) •
            ((-1 : ℂ) ^ k • ∑ j ∈ S,
              (ksign j (insert r S) * sigmaSec u i₀ a₀ j i x) •
                w ((insert r S).erase j) k x) = 0 := by
        rw [Finset.smul_sum, smul_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hrj : r ∉ S.erase j := fun h => hrS (Finset.mem_of_mem_erase h)
        have hne : r ≠ j := fun h => hrS (h ▸ hj)
        have hnotj : ¬ (r = i₀ ∨ r ∈ S.erase j) := fun h => h.elim hr0 hrj
        unfold Hop
        rw [if_neg hnotj, Finset.erase_insert_of_ne hne, smul_smul, smul_smul, smul_smul, ← add_smul]
        have hac := ksign_insert_erase_anticomm hne hrS hj
        have hcoeff : (-1 : ℂ) ^ k * (ksign j S * sigmaSec u i₀ a₀ j i x) *
            ((-1 : ℂ) ^ k * ksign r (insert r (S.erase j)) * qOpSec u i₀ a₀ N r i x) +
            (-1 : ℂ) ^ k * ksign r (insert r S) * qOpSec u i₀ a₀ N r i x * (-1 : ℂ) ^ k *
            (ksign j (insert r S) * sigmaSec u i₀ a₀ j i x) = 0 := by
          calc
            _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * sigmaSec u i₀ a₀ j i x * qOpSec u i₀ a₀ N r i x *
                (ksign r (insert r S) * ksign j (insert r S) +
                  ksign j S * ksign r (insert r (S.erase j))) := by ring
            _ = 0 := by rw [hac, mul_zero]
        rw [hcoeff, zero_smul]
      rw [hLHS1, hLHS2, hdiag]
      calc
        _ = (1 - psiSec u i₀ a₀ N r x) • w S k x +
            (((-1 : ℂ) ^ k • ∑ j ∈ S,
                (ksign j S * sigmaSec u i₀ a₀ j i x) • Hop u i₀ a₀ K N r i w (S.erase j) k x) +
             ((-1 : ℂ) ^ k * ksign r (insert r S) * qOpSec u i₀ a₀ N r i x) •
                ((-1 : ℂ) ^ k • ∑ j ∈ S,
                  (ksign j (insert r S) * sigmaSec u i₀ a₀ j i x) •
                    w ((insert r S).erase j) k x)) := by abel
        _ = (1 - psiSec u i₀ a₀ N r x) • w S k x := by rw [hcancel, add_zero]
  have hsplit : Hop u i₀ a₀ K N r i (Dchart u i₀ a₀ K i w) S k x =
      Hop u i₀ a₀ K N r i (dKChart K i w) S k x +
      Hop u i₀ a₀ K N r i (dKosChart u i₀ a₀ K i w) S k x :=
    Hop_add u i₀ a₀ N r i (dKChart K i w) (dKosChart u i₀ a₀ K i w) S k x
  change (dKChart K i (Hop u i₀ a₀ K N r i w) S k x +
      dKosChart u i₀ a₀ K i (Hop u i₀ a₀ K N r i w) S k x) +
      Hop u i₀ a₀ K N r i (Dchart u i₀ a₀ K i w) S k x = _
  rw [hsplit]
  calc
    (dKChart K i (Hop u i₀ a₀ K N r i w) S k x + dKosChart u i₀ a₀ K i (Hop u i₀ a₀ K N r i w) S k x) +
        (Hop u i₀ a₀ K N r i (dKChart K i w) S k x + Hop u i₀ a₀ K N r i (dKosChart u i₀ a₀ K i w) S k x)
        = (dKChart K i (Hop u i₀ a₀ K N r i w) S k x + Hop u i₀ a₀ K N r i (dKChart K i w) S k x) +
          (dKosChart u i₀ a₀ K i (Hop u i₀ a₀ K N r i w) S k x +
            Hop u i₀ a₀ K N r i (dKosChart u i₀ a₀ K i w) S k x) := by abel
    _ = (1 - psiSec u i₀ a₀ N r x) • w S k x := by rw [hdK_cancel, hdKos_eq, zero_add]

private lemma Dchart_Hchain {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (N : ℕ) (i : Fin l) {p : ℕ} (b : Fin (p + 1) → Fin l)
    (w : LocalK K) {S : Finset (Fin l)} (hS : i₀ ∉ S) (k : ℕ) {x : Coord m}
    (hxi : x ∈ {x ∈ X | x (u i) ≠ 0}) (hxb : ∀ t, x ∈ {x ∈ X | x (u (b t)) ≠ 0})
    (hwD : ∀ S', i₀ ∉ S' → S'.card = S.card + (p + 1) → Dchart u i₀ a₀ K i w S' k x = 0) :
    Dchart u i₀ a₀ K i (Hchain u i₀ a₀ K N i b w) S k x =
      ∑ s : Fin (p + 1), ((-1 : ℂ) ^ (s : ℕ) * (1 - psiSec u i₀ a₀ N (b s) x)) •
        Hchain u i₀ a₀ K N i (b ∘ s.succAbove) w S k x := by
  induction p generalizing S with
  | zero =>
    change Dchart u i₀ a₀ K i (Hop u i₀ a₀ K N (b 0) i w) S k x =
      ∑ s : Fin 1, ((-1 : ℂ) ^ (s : ℕ) * (1 - psiSec u i₀ a₀ N (b s) x)) • w S k x
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul]
    have hcomm := Dchart_Hop_add_Hop_Dchart (X := X) u i₀ a₀ N (b 0) i w hS k ⟨hxb 0, hxi⟩
    have hHD0 : Hop u i₀ a₀ K N (b 0) i (Dchart u i₀ a₀ K i w) S k x = 0 := by
      unfold Hop
      split_ifs with hcond
      · rfl
      · push Not at hcond
        have hins : i₀ ∉ insert (b 0) S := by simp [Ne.symm hcond.1, hS]
        have hcard : (insert (b 0) S).card = S.card + 1 := Finset.card_insert_of_notMem hcond.2
        rw [hwD (insert (b 0) S) hins hcard, smul_zero]
    rw [hHD0, add_zero] at hcomm
    exact hcomm
  | succ p ih =>
    change Dchart u i₀ a₀ K i (Hop u i₀ a₀ K N (b 0) i (Hchain u i₀ a₀ K N i (fun t => b t.succ) w)) S k x = _
    have hcomm := Dchart_Hop_add_Hop_Dchart (X := X) u i₀ a₀ N (b 0) i
      (Hchain u i₀ a₀ K N i (fun t => b t.succ) w) hS k ⟨hxb 0, hxi⟩
    have hD : Dchart u i₀ a₀ K i
        (Hop u i₀ a₀ K N (b 0) i (Hchain u i₀ a₀ K N i (fun t => b t.succ) w)) S k x =
        (1 - psiSec u i₀ a₀ N (b 0) x) • Hchain u i₀ a₀ K N i (fun t => b t.succ) w S k x -
        Hop u i₀ a₀ K N (b 0) i (Dchart u i₀ a₀ K i (Hchain u i₀ a₀ K N i (fun t => b t.succ) w)) S k x :=
      eq_sub_of_add_eq hcomm
    rw [hD, Fin.sum_univ_succ]
    have h0eq : b ∘ (0 : Fin (p + 2)).succAbove = fun t => b t.succ := by
      funext t; simp
    simp only [Fin.val_zero, pow_zero, one_mul, h0eq]
    rw [sub_eq_add_neg]
    congr 1
    have hstep : Hop u i₀ a₀ K N (b 0) i
        (Dchart u i₀ a₀ K i (Hchain u i₀ a₀ K N i (fun t => b t.succ) w)) S k x =
        Hop u i₀ a₀ K N (b 0) i (fun S' k' x' =>
          ∑ t : Fin (p + 1), ((-1 : ℂ) ^ (t : ℕ) * (1 - psiSec u i₀ a₀ N (b t.succ) x')) •
            Hchain u i₀ a₀ K N i ((fun r => b r.succ) ∘ t.succAbove) w S' k' x') S k x := by
      unfold Hop
      split_ifs with hcond
      · rfl
      · push Not at hcond
        have hins : i₀ ∉ insert (b 0) S := by simp [Ne.symm hcond.1, hS]
        have hcard : (insert (b 0) S).card = S.card + 1 := Finset.card_insert_of_notMem hcond.2
        congr 1
        exact ih (fun t => b t.succ) hins (fun t => hxb t.succ)
          (fun S' hS' hSc => hwD S' hS' (by omega))
    rw [hstep, Hop_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Hop_smul_fn, ← neg_smul]
    have hpow : -((-1 : ℂ) ^ (t : ℕ) * (1 - psiSec u i₀ a₀ N (b t.succ) x)) =
        (-1 : ℂ) ^ ((t.succ : Fin (p + 2)) : ℕ) * (1 - psiSec u i₀ a₀ N (b t.succ) x) := by
      simp [pow_succ]
    rw [hpow]
    congr 1
    have hcomp0 : (b ∘ t.succ.succAbove) 0 = b 0 := by
      simp [Function.comp_apply, succAbove_zero_of_ne_zero (Fin.succ_ne_zero t)]
    have hcompS : (fun r : Fin p => (b ∘ t.succ.succAbove) r.succ) =
        (fun r : Fin (p + 1) => b r.succ) ∘ t.succAbove := by
      funext r; simp only [Function.comp_apply]; congr 1; apply Fin.ext; simp only [succAbove_val, Fin.val_succ]; split_ifs <;> omega
    simp only [Hchain, hcomp0, hcompS]

private def swapPair {p : ℕ} (q : Fin (p + 2) × Fin (p + 1)) : Fin (p + 2) × Fin (p + 1) :=
  if h : (q.1 : ℕ) ≤ (q.2 : ℕ) then
    (q.2.succ, ⟨q.1.val, by omega⟩)
  else
    (q.2.castSucc, ⟨q.1.val - 1, by omega⟩)

private lemma swapPair_invol {p : ℕ} (q : Fin (p + 2) × Fin (p + 1)) :
    swapPair (swapPair q) = q := by
  rcases q with ⟨r, t⟩
  unfold swapPair
  by_cases h : (r : ℕ) ≤ (t : ℕ)
  · simp only [h, ↓reduceDIte]
    have h' : ¬ ((t.succ : Fin (p + 2)) : ℕ) ≤ (⟨r.val, by omega⟩ : Fin (p + 1)).val := by
      simp; omega
    simp only [h', ↓reduceDIte]
    exact Prod.ext (Fin.ext (by change r.val = r.val; rfl)) (Fin.ext (by simp))
  · simp only [h, ↓reduceDIte]
    have h' : ((t.castSucc : Fin (p + 2)) : ℕ) ≤ (⟨r.val - 1, by omega⟩ : Fin (p + 1)).val := by
      simp; omega
    simp only [h', ↓reduceDIte]
    exact Prod.ext (Fin.ext (by change r.val - 1 + 1 = r.val; omega)) (Fin.ext (by change t.val = t.val; rfl))

private lemma swapPair_succAbove_comp {p : ℕ} (q : Fin (p + 2) × Fin (p + 1)) :
    q.1.succAbove ∘ q.2.succAbove = (swapPair q).1.succAbove ∘ (swapPair q).2.succAbove := by
  rcases q with ⟨r, t⟩
  unfold swapPair
  by_cases h : (r : ℕ) ≤ (t : ℕ)
  · simp only [h, ↓reduceDIte]
    funext s; apply Fin.ext
    simp only [Function.comp_apply, succAbove_val, Fin.val_succ]
    split_ifs <;> omega
  · simp only [h, ↓reduceDIte]
    funext s; apply Fin.ext
    simp only [Function.comp_apply, succAbove_val, Fin.val_castSucc]
    split_ifs <;> omega

private lemma swapPair_succAbove_val {p : ℕ} (q : Fin (p + 2) × Fin (p + 1)) :
    q.1.succAbove q.2 = (swapPair q).1 := by
  rcases q with ⟨r, t⟩
  unfold swapPair
  by_cases h : (r : ℕ) ≤ (t : ℕ)
  · simp only [h, ↓reduceDIte]
    apply Fin.ext; rw [succAbove_val]; split_ifs with h1
    · omega
    · simp
  · simp only [h, ↓reduceDIte]
    apply Fin.ext; rw [succAbove_val]; split_ifs with h1
    · simp
    · omega

private lemma swapPair_sign {p : ℕ} (q : Fin (p + 2) × Fin (p + 1)) :
    ((-1 : ℂ) ^ (((swapPair q).1 : ℕ) + ((swapPair q).2 : ℕ))) =
      - ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) := by
  rcases q with ⟨r, t⟩
  unfold swapPair
  by_cases h : (r : ℕ) ≤ (t : ℕ)
  · simp only [h, ↓reduceDIte]
    have hexp : ((t.succ : Fin (p + 2)) : ℕ) + (⟨r.val, by omega⟩ : Fin (p + 1)).val =
        (r : ℕ) + (t : ℕ) + 1 := by simp; omega
    rw [hexp, pow_succ]; ring
  · simp only [h, ↓reduceDIte]
    have hexp : (r : ℕ) + (t : ℕ) =
        ((t.castSucc : Fin (p + 2)) : ℕ) + (⟨r.val - 1, by omega⟩ : Fin (p + 1)).val + 1 := by
      simp; omega
    rw [hexp, pow_succ]; ring

private lemma sum_swapPair_eq_neg {p : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : Fin (p + 2) × Fin (p + 1) → M) :
    ∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) • F (swapPair q) =
      - ∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) • F q := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun q _ => swapPair q) (fun _ _ => Finset.mem_univ _)
    (fun q₁ _ q₂ _ h => by have := congrArg swapPair h; rwa [swapPair_invol, swapPair_invol] at this)
    (fun q _ => ⟨swapPair q, Finset.mem_univ _, swapPair_invol q⟩)
    (fun q _ => ?_)
  rw [swapPair_sign, neg_smul, neg_neg]

private lemma sum_swapPair_sym_eq_zero {p : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (F : Fin (p + 2) × Fin (p + 1) → M)
    (hsym : ∀ q, F (swapPair q) = F q) :
    ∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) • F q = 0 := by
  have h1 := sum_swapPair_eq_neg F
  have h2 : ∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) • F (swapPair q) =
      ∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) • F q :=
    Finset.sum_congr rfl fun q _ => by rw [hsym q]
  rw [h2] at h1
  have hsum : (2 : ℂ) • (∑ q : Fin (p + 2) × Fin (p + 1),
      ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) • F q) = 0 := by
    rw [two_smul]
    conv_rhs => rw [← add_neg_cancel (∑ q : Fin (p + 2) × Fin (p + 1),
      ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) • F q)]
    conv_lhs => rhs; rw [h1]
  exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)

private lemma aff_exact {X : Set (Coord m)} {u : Fin l → Fin m}
    (hX : SmoothToric X u) {K : SequenceData m l}
    (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    (hZero : ∀ d < l, ∀ t, ZeroHom (fun i => {x ∈ X | x (u i) ≠ 0}) (LBundle u d) K t)
    (i₀ : Fin l) {a₀ : Coord m} (ha₀ : a₀ ∈ {x ∈ X | x (u i₀) ≠ 0})
    (T : ℕ) {v : LocalK K}
    (hv_reg : RegLocalK {x ∈ X | x (u i₀) ≠ 0} i₀ K v)
    (hv_coc : ∀ S, i₀ ∉ S → ∀ k, k + S.card = T + 1 →
      ∀ x ∈ {x ∈ X | x (u i₀) ≠ 0}, Dchart u i₀ a₀ K i₀ v S k x = 0) :
    ∃ w : LocalK K, RegLocalK {x ∈ X | x (u i₀) ≠ 0} i₀ K w ∧
      ∀ S, i₀ ∉ S → ∀ k, k + S.card = T →
        ∀ x ∈ {x ∈ X | x (u i₀) ≠ 0}, v S k x = Dchart u i₀ a₀ K i₀ w S k x := by
  let U := fun i => {x ∈ X | x (u i) ≠ 0}
  obtain ⟨B, hB⟩ := hK.1
  -- Step 1: Uniform pole order N ≥ 1 and global regular extensions V i on U i
  let Idx := Σ (i : Fin l) (S : {S : Finset (Fin l) // i₀ ∉ S}) (k : Fin (B + 1)), Fin (K.obj k.val).rk
  have h_ext : ∀ q : Idx, ∃ (Nq : ℕ) (fExt : Coord m → ℂ),
      Reg (U q.1) fExt ∧
      (∀ x ∈ U q.1, x (u i₀) = 0 → fExt x = 0) ∧
      (∀ x ∈ U q.1 ∩ U i₀, fExt x = (x (u i₀) / x (u q.1)) ^ Nq *
        trBundle u K q.1 i₀ v q.2.1.val q.2.2.1.val x q.2.2.2 0) := by
    rintro ⟨i, ⟨S, hS⟩, ⟨k, _⟩, r⟩
    have hreg_tr : Reg (U i ∩ U i₀) (fun x => trBundle u K i i₀ v S k x r 0) :=
      regLocalK_trBundle u i₀ hK i i₀ (fun _ hx => hx.1) (fun _ hx => hx.2)
        (fun S' hS' k' => regMat_mono (fun _ hx => hx.2) (hv_reg S' hS' k')) S hS k r 0
    exact reg_ext_mul_pow hX i i₀ hreg_tr
  choose Nq fExt hfExt_reg hfExt_zero hfExt_eq using h_ext
  let N : ℕ := max 1 (Finset.univ.sup Nq)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNq_le : ∀ q : Idx, Nq q ≤ N := fun q =>
    le_trans (Finset.le_sup (f := Nq) (Finset.mem_univ q)) (le_max_right _ _)
  let V : Fin l → LocalK K := fun i S k x =>
    if i = i₀ then v S k x
    else if hS : i₀ ∉ S then
      if hk : k ≤ B then
        Matrix.of fun r _ =>
          ((a₀ (u i) / a₀ (u i₀)) ^ N * (x (u i₀) / x (u i)) ^ (N - Nq ⟨i, ⟨S, hS⟩, ⟨k, Nat.lt_succ_of_le hk⟩, r⟩)) *
            fExt ⟨i, ⟨S, hS⟩, ⟨k, Nat.lt_succ_of_le hk⟩, r⟩ x
      else 0
    else 0
  have hV_reg : ∀ i, RegLocalK (U i) i₀ K (V i) := by
    intro i S hS k
    by_cases hi : i = i₀
    · subst hi
      have heq : V i S k = v S k := by funext x; simp [V]
      rw [heq]; exact hv_reg S hS k
    · by_cases hk : k ≤ B
      · intro r s
        have hs0 : s = 0 := Subsingleton.elim s 0
        subst hs0
        have heq : (fun x => V i S k x r 0) = fun x =>
            (a₀ (u i) / a₀ (u i₀)) ^ N *
            ((x (u i₀) / x (u i)) ^ (N - Nq ⟨i, ⟨S, hS⟩, ⟨k, Nat.lt_succ_of_le hk⟩, r⟩) *
              fExt ⟨i, ⟨S, hS⟩, ⟨k, Nat.lt_succ_of_le hk⟩, r⟩ x) := by
          funext x; simp [V, hi, hS, hk, mul_assoc]
        rw [heq]
        exact reg_smul _ (reg_mul (reg_pow (reg_coord_div i i₀) _)
          (hfExt_reg ⟨i, ⟨S, hS⟩, ⟨k, Nat.lt_succ_of_le hk⟩, r⟩))
      · have heq : V i S k = fun _ => 0 := by funext x; simp [V, hi, hS, hk]
        rw [heq]; exact regMat_zero _
  have hV_i₀ : ∀ S k x, V i₀ S k x = v S k x := fun S k x => by simp [V]
  have hV_zero_of_a0 : ∀ i, a₀ (u i) = 0 → ∀ S k x, V i S k x = 0 := by
    intro i hai S k x
    have hi : i ≠ i₀ := fun h => ha₀.2 (h ▸ hai)
    simp only [V, hi, ↓reduceIte]
    by_cases hS : i₀ ∉ S
    · rw [dif_pos hS]
      by_cases hk : k ≤ B
      · rw [dif_pos hk]
        apply Matrix.ext; intro r s
        simp [hai, zero_pow (by omega : N ≠ 0)]
      · rw [dif_neg hk]
    · rw [dif_neg hS]
  have hpsi_zero_of_a0 : ∀ i, a₀ (u i) = 0 → ∀ x, psiSec u i₀ a₀ N i x = 0 := by
    intro i hai x
    have hi : i ≠ i₀ := fun h => ha₀.2 (h ▸ hai)
    simp [psiSec, hi, hai, zero_div, zero_pow (by omega : N ≠ 0)]
  have hV_on_inter : ∀ i S, i₀ ∉ S → ∀ k, ∀ x ∈ U i ∩ U i₀,
      V i S k x = psiSec u i₀ a₀ N i x • trBundle u K i i₀ v S k x := by
    intro i S hS k x hx
    by_cases hi : i = i₀
    · subst hi
      simp [V, psiSec, trBundle_self u hK i v S k hx.1]
    · by_cases hk : k ≤ B
      · apply Matrix.ext; intro r s
        have hs0 : s = 0 := Subsingleton.elim s 0
        subst hs0
        let q : Idx := ⟨i, ⟨S, hS⟩, ⟨k, Nat.lt_succ_of_le hk⟩, r⟩
        have hVval : V i S k x r 0 =
            (a₀ (u i) / a₀ (u i₀)) ^ N * (x (u i₀) / x (u i)) ^ (N - Nq q) * fExt q x := by
          dsimp only [V, q]
          rw [if_neg hi, dif_pos hS, dif_pos hk]
          rfl
        rw [hVval, hfExt_eq q x hx]
        simp only [psiSec, hi, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
        have hpow : (x (u i₀) / x (u i)) ^ (N - Nq q) * (x (u i₀) / x (u i)) ^ Nq q =
            (x (u i₀) / x (u i)) ^ N := by
          rw [← pow_add, Nat.sub_add_cancel (hNq_le q)]
        rw [mul_pow]
        calc
          (a₀ (u i) / a₀ (u i₀)) ^ N * (x (u i₀) / x (u i)) ^ (N - Nq q) *
              ((x (u i₀) / x (u i)) ^ Nq q * trBundle u K i i₀ v S k x r 0)
              = (a₀ (u i) / a₀ (u i₀)) ^ N *
                ((x (u i₀) / x (u i)) ^ (N - Nq q) * (x (u i₀) / x (u i)) ^ Nq q) *
                trBundle u K i i₀ v S k x r 0 := by ring
          _ = (a₀ (u i) / a₀ (u i₀)) ^ N * (x (u i₀) / x (u i)) ^ N *
                trBundle u K i i₀ v S k x r 0 := by rw [hpow]
      · have hrk0 : (K.obj k).rk = 0 := hB k (by omega)
        apply Matrix.ext; intro r _
        exact Fin.elim0 (hrk0 ▸ r)
  -- Step 2: Dchart i (V i) = 0 on all of U i for k + |S| = T + 1
  have hV_coc : ∀ i S, i₀ ∉ S → ∀ k, k + S.card = T + 1 → ∀ x ∈ U i,
      Dchart u i₀ a₀ K i (V i) S k x = 0 := by
    intro i S hS k hkS x hx
    by_cases hai : a₀ (u i) = 0
    · have hV0 : ∀ S' k', i₀ ∉ S' → V i S' k' x = 0 := fun S' k' _ => hV_zero_of_a0 i hai S' k' x
      rw [Dchart_congr_pt u i₀ a₀ i S k x (w₂ := fun _ _ _ => 0) hV0 hS]
      unfold Dchart dKosChart; cases k <;> simp [dKChart]
    · have ha_mem : a₀ ∈ U i ∩ U i ∩ U i₀ := ⟨⟨⟨ha₀.1, hai⟩, ⟨ha₀.1, hai⟩⟩, ha₀⟩
      have hregD : RegMat (U i ∩ U i) (Dchart u i₀ a₀ K i (V i) S k) :=
        regMat_mono (fun _ hy => hy.1) (regLocalK_Dchart u i₀ a₀ hK i (hV_reg i) S hS k)
      have hvan : ∀ y ∈ U i ∩ U i, y (u i₀) ≠ 0 → Dchart u i₀ a₀ K i (V i) S k y = 0 := by
        intro y hy hy0
        have hyi0 : y ∈ U i ∩ U i₀ := ⟨hy.1, ⟨hy.1.1, hy0⟩⟩
        rw [Dchart_congr_pt u i₀ a₀ i S k y
          (w₂ := fun S' k' y' => psiSec u i₀ a₀ N i y' • trBundle u K i i₀ v S' k' y')
          (fun S' k' hS' => hV_on_inter i S' hS' k' y hyi0) hS]
        rw [Dchart_smul_fn, Dchart_trBundle u i₀ a₀ hK i i₀ v S k hyi0]
        simp only [trBundle, hv_coc S hS k hkS y hyi0.2, Matrix.mul_zero, smul_zero]
      exact regMat_zero_of_zero_on_inter hX i i i₀ ha_mem hregD hvan x ⟨hx, hx⟩
  -- Step 3: psiSec j • V i = psiSec i • trBundle i j (V j) on all of U i ∩ U j
  have hV_compat : ∀ i j S, i₀ ∉ S → ∀ k, ∀ x ∈ U i ∩ U j,
      psiSec u i₀ a₀ N j x • V i S k x = psiSec u i₀ a₀ N i x • trBundle u K i j (V j) S k x := by
    intro i j S hS k x hx
    by_cases hai : a₀ (u i) = 0
    · rw [hV_zero_of_a0 i hai, hpsi_zero_of_a0 i hai, smul_zero, zero_smul]
    · by_cases haj : a₀ (u j) = 0
      · rw [hpsi_zero_of_a0 j haj, zero_smul]
        have hVj0 : V j S k x = 0 := hV_zero_of_a0 j haj S k x
        simp [trBundle, hVj0]
      · have ha_mem : a₀ ∈ U i ∩ U j ∩ U i₀ := ⟨⟨⟨ha₀.1, hai⟩, ⟨ha₀.1, haj⟩⟩, ha₀⟩
        let diff : Coord m → Mat (K.obj k).rk 1 := fun y =>
          psiSec u i₀ a₀ N j y • V i S k y - psiSec u i₀ a₀ N i y • trBundle u K i j (V j) S k y
        have hreg_diff : RegMat (U i ∩ U j) diff := by
          apply regMat_sub
          · intro r s
            exact reg_mul (reg_mono (fun _ hy => hy.2) (reg_psiSec u i₀ a₀ N j))
              (reg_mono (fun _ hy => hy.1) (hV_reg i S hS k r s))
          · intro r s
            exact reg_mul (reg_mono (fun _ hy => hy.1) (reg_psiSec u i₀ a₀ N i))
              (regLocalK_trBundle u i₀ hK i j (fun _ hy => hy.1) (fun _ hy => hy.2)
                (fun S' hS' k' => regMat_mono (fun _ hy => hy.2) (hV_reg j S' hS' k')) S hS k r s)
        have hvan : ∀ y ∈ U i ∩ U j, y (u i₀) ≠ 0 → diff y = 0 := by
          intro y hy hy0
          have hyi0 : y ∈ U i ∩ U i₀ := ⟨hy.1, ⟨hy.1.1, hy0⟩⟩
          have hyj0 : y ∈ U j ∩ U i₀ := ⟨hy.2, ⟨hy.1.1, hy0⟩⟩
          dsimp only [diff]
          rw [hV_on_inter i S hS k y hyi0]
          have htrV : trBundle u K i j (V j) S k y =
              psiSec u i₀ a₀ N j y • trBundle u K i i₀ v S k y := by
            calc
              trBundle u K i j (V j) S k y
                  = ((y (u j) / y (u i)) ^ S.card) •
                      ((K.obj k).tr i j y * (psiSec u i₀ a₀ N j y • trBundle u K j i₀ v S k y)) := by
                    change ((y (u j) / y (u i)) ^ S.card) • ((K.obj k).tr i j y * V j S k y) = _
                    rw [hV_on_inter j S hS k y hyj0]
              _ = psiSec u i₀ a₀ N j y • trBundle u K i j (trBundle u K j i₀ v) S k y := by
                    change ((y (u j) / y (u i)) ^ S.card) •
                        ((K.obj k).tr i j y * (psiSec u i₀ a₀ N j y • trBundle u K j i₀ v S k y)) =
                      psiSec u i₀ a₀ N j y • (((y (u j) / y (u i)) ^ S.card) •
                        ((K.obj k).tr i j y * trBundle u K j i₀ v S k y))
                    rw [Matrix.mul_smul, smul_comm]
              _ = psiSec u i₀ a₀ N j y • trBundle u K i i₀ v S k y := by
                    rw [trBundle_trans u hK i j i₀ v S k hy.1 hy.2 hyi0.2]
          rw [htrV, smul_comm, sub_self]
        exact sub_eq_zero.mp (regMat_zero_of_zero_on_inter hX i j i₀ ha_mem hreg_diff hvan x hx)
  -- Step 4: Build global KCochain c extending v on U i₀
  let Acoch : KCochains K := fun S p k a x =>
    ∑ r : Fin (p + 1), ((-1 : ℂ) ^ (r : ℕ)) •
      Hchain u i₀ a₀ K N (a 0) (a ∘ r.succAbove) (trBundle u K (a 0) (a r) (V (a r))) S k x
  let c : KCochains K := fun S p k a x =>
    ((-1 : ℂ) ^ (p * (p + 1) / 2)) • Acoch S p k a x
  have hc_reg : RegKCochain U i₀ K c := by
    intro S hS p k a
    refine regMat_smul _ (regMat_sum Finset.univ _ fun r _ => regMat_smul _ ?_)
    have hVreg_m : RegLocalK (Meet U a) i₀ K (V (a r)) := fun S' hS' k' =>
      regMat_mono (meet_subset_chart a r) (hV_reg (a r) S' hS' k')
    have htr_m : RegLocalK (Meet U a) i₀ K (trBundle u K (a 0) (a r) (V (a r))) :=
      regLocalK_trBundle u i₀ hK (a 0) (a r) (meet_subset_chart a 0) (meet_subset_chart a r) hVreg_m
    exact regLocalK_Hchain u i₀ a₀ N (a 0) (meet_subset_chart a 0) (a ∘ r.succAbove)
      (fun t => meet_subset_chart a (r.succAbove t)) htr_m S hS k
  -- Step 5: Verify fullD c = 0 in total degree T + 1
  have hc_coc : ∀ S, i₀ ∉ S → ∀ p k, p + k + S.card = T + 1 → ∀ a, ∀ x ∈ Meet U a,
      fullD u i₀ a₀ K c S p k a x = 0 := by
    intro S hS p k hpk a x hx
    -- Express Up + kosD on c at (p, k, a) via (-1)^p • Dchart (a 0)
    have hUpKos : Up (LBundle u S.card) K (c S) p k a x + kosD u i₀ a₀ K c S p k a x =
        ((-1 : ℂ) ^ p * (-1 : ℂ) ^ (p * (p + 1) / 2)) •
          Dchart u i₀ a₀ K (a 0) (fun S' k' x' => Acoch S' p k' a x') S k x := by
      unfold kosD Dchart dKosChart
      rw [smul_add, smul_smul]
      congr 1
      · cases k with
        | zero => simp [Up, dKChart]
        | succ k => simp [Up, dKChart, c, Matrix.mul_smul, smul_smul]
      · rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [c, smul_smul]
        congr 1
        rw [pow_add]; ring
    have hfull_eq : fullD u i₀ a₀ K c S p k a x =
        Across (LBundle u S.card) K (c S) p k a x +
        (Up (LBundle u S.card) K (c S) p k a x + kosD u i₀ a₀ K c S p k a x) := by
      unfold fullD totAU totD; abel
    rw [hfull_eq, hUpKos]
    cases p with
    | zero =>
      have hAc0 : Across (LBundle u S.card) K (c S) 0 k a x = 0 := rfl
      rw [hAc0, zero_add]
      have hA0 : ∀ S' k', i₀ ∉ S' → Acoch S' 0 k' a x = V (a 0) S' k' x := by
        intro S' k' _
        change ∑ r : Fin 1, ((-1 : ℂ) ^ (r : ℕ)) • trBundle u K (a 0) (a r) (V (a r)) S' k' x = _
        rw [Fin.sum_univ_one]
        simp only [Fin.val_zero, pow_zero, one_smul]
        exact trBundle_self u hK (a 0) (V (a 0)) S' k' (hx 0)
      rw [Dchart_congr_pt u i₀ a₀ (a 0) S k x hA0 hS, hV_coc (a 0) S hS k (by omega) x (hx 0), smul_zero]
    | succ p =>
      -- Compute Dchart (a 0) (Acoch · (p+1) · a) via Dchart_Hchain
      have hDA : Dchart u i₀ a₀ K (a 0) (fun S' k' x' => Acoch S' (p + 1) k' a x') S k x =
          ∑ r : Fin (p + 2), ∑ t : Fin (p + 1),
            ((-1 : ℂ) ^ ((r : ℕ) + (t : ℕ))) •
              (Hchain u i₀ a₀ K N (a 0) ((a ∘ r.succAbove) ∘ t.succAbove)
                (trBundle u K (a 0) (a r) (V (a r))) S k x -
               psiSec u i₀ a₀ N (a (r.succAbove t)) x •
                Hchain u i₀ a₀ K N (a 0) ((a ∘ r.succAbove) ∘ t.succAbove)
                  (trBundle u K (a 0) (a r) (V (a r))) S k x) := by
        dsimp only [Acoch]
        rw [Dchart_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Dchart_smul_fn]
        have hDr : ∀ S', i₀ ∉ S' → S'.card = S.card + (p + 1) →
            Dchart u i₀ a₀ K (a 0) (trBundle u K (a 0) (a r) (V (a r))) S' k x = 0 := by
          intro S' hS' hSc
          rw [Dchart_trBundle u i₀ a₀ hK (a 0) (a r) (V (a r)) S' k ⟨hx 0, hx r⟩]
          simp only [trBundle, hV_coc (a r) S' hS' k (by omega) x (hx r), Matrix.mul_zero, smul_zero]
        rw [Dchart_Hchain (X := X) u i₀ a₀ N (a 0) (a ∘ r.succAbove)
          (trBundle u K (a 0) (a r) (V (a r))) hS k (hx 0) (fun t => hx (r.succAbove t)) hDr]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [smul_smul, smul_sub, smul_smul, ← sub_smul]
        congr 1
        simp only [Function.comp_apply]
        rw [pow_add]; ring
      -- Split hDA into (+1 piece) - (psi piece); psi piece = 0 by sum_swapPair_sym_eq_zero!
      have hpsi_zero : ∑ q : Fin (p + 2) × Fin (p + 1),
          ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) •
            (psiSec u i₀ a₀ N (a (q.1.succAbove q.2)) x •
              Hchain u i₀ a₀ K N (a 0) ((a ∘ q.1.succAbove) ∘ q.2.succAbove)
                (trBundle u K (a 0) (a q.1) (V (a q.1))) S k x) = 0 := by
        apply sum_swapPair_sym_eq_zero
        intro q
        have hcomp : (a ∘ (swapPair q).1.succAbove) ∘ (swapPair q).2.succAbove =
            (a ∘ q.1.succAbove) ∘ q.2.succAbove := by
          change a ∘ ((swapPair q).1.succAbove ∘ (swapPair q).2.succAbove) =
            a ∘ (q.1.succAbove ∘ q.2.succAbove)
          rw [← swapPair_succAbove_comp]
        have h1 : (swapPair q).1.succAbove (swapPair q).2 = q.1 := by
          rw [swapPair_succAbove_val, swapPair_invol]
        have h2 : q.1.succAbove q.2 = (swapPair q).1 := swapPair_succAbove_val q
        rw [hcomp, h1, h2]
        rw [← Hchain_smul_fn, ← Hchain_smul_fn]
        refine Hchain_congr_pt u i₀ a₀ N (a 0) _ S k x (fun S' hS' => ?_) hS
        -- Show psiSec (a q.1) • trBundle (a 0) (a (swapPair q).1) (V ...) =
        --      psiSec (a (swapPair q).1) • trBundle (a 0) (a q.1) (V ...)
        have hcm := hV_compat (a q.1) (a (swapPair q).1) S' hS' k x ⟨hx q.1, hx (swapPair q).1⟩
        have htr := congrArg (fun M : Mat (K.obj k).rk 1 => ((x (u (a q.1)) / x (u (a 0))) ^ S'.card) •
          ((K.obj k).tr (a 0) (a q.1) x * M)) hcm
        simp only [Matrix.mul_smul, smul_comm ((x (u (a q.1)) / x (u (a 0))) ^ S'.card)] at htr
        have hL : psiSec u i₀ a₀ N (a (swapPair q).1) x •
            trBundle u K (a 0) (a q.1) (V (a q.1)) S' k x =
            psiSec u i₀ a₀ N (a q.1) x •
            trBundle u K (a 0) (a (swapPair q).1) (V (a (swapPair q).1)) S' k x := by
          calc
            _ = psiSec u i₀ a₀ N (a q.1) x •
                trBundle u K (a 0) (a q.1) (trBundle u K (a q.1) (a (swapPair q).1) (V (a (swapPair q).1))) S' k x := htr
            _ = _ := by rw [trBundle_trans u hK (a 0) (a q.1) (a (swapPair q).1) _ S' k (hx 0) (hx q.1) (hx (swapPair q).1)]
        exact hL.symm
      have hDA_simp : Dchart u i₀ a₀ K (a 0) (fun S' k' x' => Acoch S' (p + 1) k' a x') S k x =
          ∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) •
            Hchain u i₀ a₀ K N (a 0) ((a ∘ q.1.succAbove) ∘ q.2.succAbove)
              (trBundle u K (a 0) (a q.1) (V (a q.1))) S k x := by
        rw [hDA, ← Fintype.sum_prod_type']
        have hsp : ∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) •
            (Hchain u i₀ a₀ K N (a 0) ((a ∘ q.1.succAbove) ∘ q.2.succAbove)
              (trBundle u K (a 0) (a q.1) (V (a q.1))) S k x -
             psiSec u i₀ a₀ N (a (q.1.succAbove q.2)) x •
              Hchain u i₀ a₀ K N (a 0) ((a ∘ q.1.succAbove) ∘ q.2.succAbove)
                (trBundle u K (a 0) (a q.1) (V (a q.1))) S k x) =
            (∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) •
              Hchain u i₀ a₀ K N (a 0) ((a ∘ q.1.succAbove) ∘ q.2.succAbove)
                (trBundle u K (a 0) (a q.1) (V (a q.1))) S k x) -
            (∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) •
              (psiSec u i₀ a₀ N (a (q.1.succAbove q.2)) x •
                Hchain u i₀ a₀ K N (a 0) ((a ∘ q.1.succAbove) ∘ q.2.succAbove)
                  (trBundle u K (a 0) (a q.1) (V (a q.1))) S k x)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun q _ => smul_sub _ _ _
        rw [hsp, hpsi_zero, sub_zero]
      -- Now express Across (LBundle u S.card) K (c S) (p+1) k a x via the swapped sum!
      have hAc : Across (LBundle u S.card) K (c S) (p + 1) k a x =
          ((-1 : ℂ) ^ (p * (p + 1) / 2)) •
            ∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) •
              Hchain u i₀ a₀ K N (a 0) ((a ∘ q.1.succAbove) ∘ q.2.succAbove)
                (trBundle u K (a 0) (a (q.1.succAbove q.2)) (V (a (q.1.succAbove q.2)))) S k x := by
        simp only [Across, c, Acoch]
        rw [Fintype.sum_prod_type, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.smul_sum]
        by_cases hj : j = 0
        · subst hj
          simp only [↓reduceIte, Matrix.mul_smul, Matrix.mul_one,
            Matrix.mul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          have h0s : ((0 : Fin (p + 2)).succAbove 0) = 1 := Fin.ext (by simp [Fin.succAbove])
          simp only [Function.comp_apply, h0s]
          have htr_H : ((x (u (a 1)) / x (u (a 0))) ^ S.card) •
              ((K.obj k).tr (a 0) (a 1) x *
                Hchain u i₀ a₀ K N (a 1) ((a ∘ (0 : Fin (p + 2)).succAbove) ∘ r.succAbove)
                  (trBundle u K (a 1) (a ((0 : Fin (p + 2)).succAbove r))
                    (V (a ((0 : Fin (p + 2)).succAbove r)))) S k x) =
              Hchain u i₀ a₀ K N (a 0) ((a ∘ (0 : Fin (p + 2)).succAbove) ∘ r.succAbove)
                (trBundle u K (a 0) (a ((0 : Fin (p + 2)).succAbove r))
                  (V (a ((0 : Fin (p + 2)).succAbove r)))) S k x := by
            change trBundle u K (a 0) (a 1) (Hchain u i₀ a₀ K N (a 1) _ _) S k x = _
            rw [← Hchain_trBundle (X := X) u i₀ a₀ N (a 0) (a 1) _ _ S k ⟨hx 0, hx 1⟩]
            exact Hchain_congr_pt u i₀ a₀ N (a 0) _ S k x
              (fun S' _ => trBundle_trans u hK (a 0) (a 1) _ _ S' k (hx 0) (hx 1) (hx _)) hS
          rw [← htr_H]
          simp only [smul_smul]
          congr 1; rw [pow_add]; ring
        · simp only [hj, ↓reduceIte, Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Function.comp_apply, succAbove_zero_of_ne_zero hj, smul_smul]
          congr 1; rw [pow_add]; ring
      -- Connect the two sums by sum_swapPair_eq_neg!
      have hpair : ∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) •
            Hchain u i₀ a₀ K N (a 0) ((a ∘ q.1.succAbove) ∘ q.2.succAbove)
              (trBundle u K (a 0) (a (q.1.succAbove q.2)) (V (a (q.1.succAbove q.2)))) S k x =
          - ∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) •
            Hchain u i₀ a₀ K N (a 0) ((a ∘ q.1.succAbove) ∘ q.2.succAbove)
              (trBundle u K (a 0) (a q.1) (V (a q.1))) S k x := by
        let F : Fin (p + 2) × Fin (p + 1) → Mat (K.obj k).rk 1 := fun q =>
          Hchain u i₀ a₀ K N (a 0) ((a ∘ q.1.succAbove) ∘ q.2.succAbove)
            (trBundle u K (a 0) (a q.1) (V (a q.1))) S k x
        have hFswap : ∀ q, F (swapPair q) =
            Hchain u i₀ a₀ K N (a 0) ((a ∘ q.1.succAbove) ∘ q.2.succAbove)
              (trBundle u K (a 0) (a (q.1.succAbove q.2)) (V (a (q.1.succAbove q.2)))) S k x := by
          intro q
          dsimp only [F]
          have hcomp : (a ∘ (swapPair q).1.succAbove) ∘ (swapPair q).2.succAbove =
              (a ∘ q.1.succAbove) ∘ q.2.succAbove := by
            change a ∘ ((swapPair q).1.succAbove ∘ (swapPair q).2.succAbove) =
              a ∘ (q.1.succAbove ∘ q.2.succAbove)
            rw [← swapPair_succAbove_comp]
          rw [hcomp, swapPair_succAbove_val]
        calc
          _ = ∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) • F (swapPair q) :=
            Finset.sum_congr rfl fun q _ => by rw [hFswap q]
          _ = - ∑ q : Fin (p + 2) × Fin (p + 1), ((-1 : ℂ) ^ ((q.1 : ℕ) + (q.2 : ℕ))) • F q :=
            sum_swapPair_eq_neg F
      rw [hAc, hDA_simp, hpair, smul_neg, ← neg_smul, ← add_smul]
      have hsign : -((-1 : ℂ) ^ (p * (p + 1) / 2)) +
          (-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ ((p + 1) * (p + 1 + 1) / 2) = 0 := by
        have htri : (p + 1) * (p + 1 + 1) / 2 = p * (p + 1) / 2 + (p + 1) := by
          have hmul : (p + 1) * (p + 1 + 1) = p * (p + 1) + 2 * (p + 1) := by ring
          rw [hmul, Nat.add_mul_div_left _ _ (by norm_num)]
        rw [htri, pow_add]
        have hsq : ((-1 : ℂ) ^ (p + 1)) * ((-1 : ℂ) ^ (p + 1)) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          _ = -((-1 : ℂ) ^ (p * (p + 1) / 2)) +
              (((-1 : ℂ) ^ (p + 1)) * ((-1 : ℂ) ^ (p + 1))) * ((-1 : ℂ) ^ (p * (p + 1) / 2)) := by ring
          _ = 0 := by rw [hsq, one_mul, neg_add_cancel]
      rw [hsign, zero_smul]
  -- Step 6: Apply fullD_exact to c, and restrict b to p = 0, a = ![i₀]!
  obtain ⟨b, hb_reg, hb_eq⟩ := fullD_exact u i₀ a₀ hK hZero T hc_reg hc_coc
  let a_i0 : Index l 0 := fun _ => i₀
  let w : LocalK K := fun S k x => b S 0 k a_i0 x
  refine ⟨w, ?_, ?_⟩
  · intro S hS k
    have hsub : U i₀ ⊆ Meet U a_i0 := fun x hx _ => hx
    exact regMat_mono hsub (hb_reg S hS 0 k a_i0)
  · intro S hS k hkS x hx
    have hxa : x ∈ Meet U a_i0 := fun _ => hx
    have hceq := hb_eq S hS 0 k (by omega) a_i0 x hxa
    have hc_val : c S 0 k a_i0 x = v S k x := by
      change ((-1 : ℂ) ^ (0 * (0 + 1) / 2)) •
        ∑ r : Fin 1, ((-1 : ℂ) ^ (r : ℕ)) • trBundle u K i₀ i₀ (V i₀) S k x = v S k x
      rw [Fin.sum_univ_one]
      simp only [zero_mul, Nat.zero_div, Fin.val_zero, pow_zero, one_smul]
      rw [trBundle_self u hK i₀ (V i₀) S k hx, hV_i₀]
    have hfb_val : fullD u i₀ a₀ K b S 0 k a_i0 x = Dchart u i₀ a₀ K i₀ w S k x := by
      unfold fullD totAU totD kosD Dchart dKosChart
      have hA : Across (LBundle u S.card) K (b S) 0 k a_i0 x = 0 := rfl
      have hU : Up (LBundle u S.card) K (b S) 0 k a_i0 x = dKChart K i₀ w S k x := by
        cases k <;> simp [Up, dKChart, w, a_i0]
      simp [hA, hU, w, a_i0]
    rw [← hc_val, ← hfb_val]
    exact hceq

end CechKoszulExtension

section AffineSplitting

variable {m l : ℕ}

private def basisV (K : SequenceData m l) (S₀ : Finset (Fin l)) (k₀ : ℕ)
    (idx₀ : Fin (K.obj k₀).rk) : LocalK K :=
  fun S k _ =>
    if _ : S = S₀ then
      if hk : k = k₀ then Matrix.of fun r _ => if r = hk ▸ idx₀ then 1 else 0
      else 0
    else 0

private lemma regLocalK_basisV (U : Set (Coord m)) (i₀ : Fin l) (K : SequenceData m l)
    (S₀ : Finset (Fin l)) (k₀ : ℕ) (idx₀ : Fin (K.obj k₀).rk) :
    RegLocalK U i₀ K (basisV K S₀ k₀ idx₀) := by
  intro S _ k r s
  unfold basisV
  split_ifs
  · exact reg_const _ _
  · exact reg_zero _
  · exact reg_zero _

private abbrev HomotopyData (K : SequenceData m l) :=
  ∀ (S₀ : Finset (Fin l)) (k₀ : ℕ), Fin (K.obj k₀).rk → LocalK K

private def applyH (i₀ : Fin l) (K : SequenceData m l) (h : HomotopyData K) (T : ℕ)
    (w : LocalK K) : LocalK K :=
  fun S k x =>
    ∑ S₁ ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ T),
      ∑ idx₁ : Fin (K.obj (T - S₁.card)).rk,
        (w S₁ (T - S₁.card) x idx₁ 0) • h S₁ (T - S₁.card) idx₁ S k x

private lemma regLocalK_applyH {U : Set (Coord m)} (i₀ : Fin l) {K : SequenceData m l}
    {h : HomotopyData K}
    (hh : ∀ S₀, i₀ ∉ S₀ → ∀ k₀ idx₀, RegLocalK U i₀ K (h S₀ k₀ idx₀))
    (T : ℕ) {w : LocalK K} (hw : RegLocalK U i₀ K w) :
    RegLocalK U i₀ K (applyH i₀ K h T w) := by
  intro S hS k
  unfold applyH
  refine regMat_sum _ _ fun S₁ hS₁ => regMat_sum _ _ fun idx₁ _ => ?_
  have hS₁' : i₀ ∉ S₁ := (Finset.mem_filter.mp hS₁).2.1
  intro r s
  exact reg_mul (hw S₁ hS₁' (T - S₁.card) idx₁ 0) (hh S₁ hS₁' (T - S₁.card) idx₁ S hS k r s)

private lemma expand_in_basis (i₀ : Fin l) (K : SequenceData m l) (T : ℕ) (w : LocalK K)
    {S : Finset (Fin l)} (hS : i₀ ∉ S) {k : ℕ} (hkS : k + S.card = T) (x : Coord m) :
    w S k x =
      ∑ S₁ ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ T),
        ∑ idx₁ : Fin (K.obj (T - S₁.card)).rk,
          (w S₁ (T - S₁.card) x idx₁ 0) • basisV K S₁ (T - S₁.card) idx₁ S k x := by
  have hmem : S ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ T) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, by omega⟩
  rw [Finset.sum_eq_single S]
  · have hkeq : k = T - S.card := by omega
    subst hkeq
    apply Matrix.ext; intro r s
    have hs0 : s = 0 := Subsingleton.elim s 0
    subst hs0
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, basisV, ↓reduceDIte, Matrix.of_apply]
    rw [Finset.sum_eq_single r]
    · simp
    · intro idx₁ _ hne; simp [Ne.symm hne]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · intro S₁ _ hne
    refine Finset.sum_eq_zero fun idx₁ _ => ?_
    simp [basisV, Ne.symm hne]
  · intro hnot; exact absurd hmem hnot

private lemma Dchart_applyH_eq {X : Set (Coord m)} (u : Fin l → Fin m) (i₀ : Fin l) (a₀ : Coord m)
    {K : SequenceData m l} (T : ℕ) {hT hT1 : HomotopyData K}
    (hstep : ∀ S₀, i₀ ∉ S₀ → ∀ k₀, k₀ + S₀.card = T → ∀ idx₀,
      ∀ S, i₀ ∉ S → ∀ k, k + S.card = T → ∀ x ∈ {x ∈ X | x (u i₀) ≠ 0},
        Dchart u i₀ a₀ K i₀ (hT S₀ k₀ idx₀) S k x +
        applyH i₀ K hT1 (T + 1) (Dchart u i₀ a₀ K i₀ (basisV K S₀ k₀ idx₀)) S k x =
        basisV K S₀ k₀ idx₀ S k x)
    (w : LocalK K) {S : Finset (Fin l)} (hS : i₀ ∉ S) {k : ℕ} (hkS : k + S.card = T)
    {x : Coord m} (hx : x ∈ {x ∈ X | x (u i₀) ≠ 0}) :
    Dchart u i₀ a₀ K i₀ (applyH i₀ K hT T w) S k x +
      applyH i₀ K hT1 (T + 1) (Dchart u i₀ a₀ K i₀ w) S k x = w S k x := by
  -- Expand Dchart (applyH hT T w) by linearity
  have h1 : Dchart u i₀ a₀ K i₀ (applyH i₀ K hT T w) S k x =
      ∑ S₁ ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ T),
        ∑ idx₁ : Fin (K.obj (T - S₁.card)).rk,
          (w S₁ (T - S₁.card) x idx₁ 0) •
            Dchart u i₀ a₀ K i₀ (hT S₁ (T - S₁.card) idx₁) S k x := by
    unfold applyH
    rw [Dchart_sum]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    rw [Dchart_sum]
    refine Finset.sum_congr rfl fun idx₁ _ => ?_
    exact Dchart_smul_fn u i₀ a₀ i₀ _ _ S k x
  -- Expand applyH hT1 (T+1) (Dchart w) via Dchart w = ∑ w_{S₁,idx₁} • Dchart (basisV S₁ ... idx₁)
  have hDw_expand : ∀ S₂, i₀ ∉ S₂ → ∀ k₂, k₂ + S₂.card = T + 1 →
      Dchart u i₀ a₀ K i₀ w S₂ k₂ x =
        ∑ S₁ ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ T),
          ∑ idx₁ : Fin (K.obj (T - S₁.card)).rk,
            (w S₁ (T - S₁.card) x idx₁ 0) •
              Dchart u i₀ a₀ K i₀ (basisV K S₁ (T - S₁.card) idx₁) S₂ k₂ x := by
    intro S₂ hS₂ k₂ hk₂
    have hcongr : Dchart u i₀ a₀ K i₀ w S₂ k₂ x =
        Dchart u i₀ a₀ K i₀ (fun S' k' x' =>
          ∑ S₁ ∈ Finset.univ.filter (fun S'' : Finset (Fin l) => i₀ ∉ S'' ∧ S''.card ≤ T),
            ∑ idx₁ : Fin (K.obj (T - S₁.card)).rk,
              (w S₁ (T - S₁.card) x' idx₁ 0) • basisV K S₁ (T - S₁.card) idx₁ S' k' x') S₂ k₂ x := by
      unfold Dchart dKosChart
      congr 1
      · cases k₂ with
        | zero => rfl
        | succ k₂ => simp only [dKChart]; rw [expand_in_basis i₀ K T w hS₂ (by omega) x]
      · congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hSj : i₀ ∉ S₂.erase j := fun h => hS₂ (Finset.mem_of_mem_erase h)
        have hcard : (S₂.erase j).card + 1 = S₂.card := Finset.card_erase_add_one hj
        rw [expand_in_basis i₀ K T w hSj (by omega) x]
    rw [hcongr, Dchart_sum]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    rw [Dchart_sum]
    refine Finset.sum_congr rfl fun idx₁ _ => ?_
    exact Dchart_smul_fn u i₀ a₀ i₀ _ _ S₂ k₂ x
  have h2 : applyH i₀ K hT1 (T + 1) (Dchart u i₀ a₀ K i₀ w) S k x =
      ∑ S₁ ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ T),
        ∑ idx₁ : Fin (K.obj (T - S₁.card)).rk,
          (w S₁ (T - S₁.card) x idx₁ 0) •
            applyH i₀ K hT1 (T + 1) (Dchart u i₀ a₀ K i₀ (basisV K S₁ (T - S₁.card) idx₁)) S k x := by
    unfold applyH
    calc
      _ = ∑ S₂ ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ T + 1),
            ∑ idx₂ : Fin (K.obj (T + 1 - S₂.card)).rk,
              ∑ S₁ ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ T),
                ∑ idx₁ : Fin (K.obj (T - S₁.card)).rk,
                  (w S₁ (T - S₁.card) x idx₁ 0) •
                    ((Dchart u i₀ a₀ K i₀ (basisV K S₁ (T - S₁.card) idx₁) S₂ (T + 1 - S₂.card) x idx₂ 0) •
                      hT1 S₂ (T + 1 - S₂.card) idx₂ S k x) := by
            refine Finset.sum_congr rfl fun S₂ hS₂ => Finset.sum_congr rfl fun idx₂ _ => ?_
            have hS₂' := (Finset.mem_filter.mp hS₂).2
            rw [hDw_expand S₂ hS₂'.1 (T + 1 - S₂.card) (by omega)]
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_smul]
            refine Finset.sum_congr rfl fun S₁ _ => Finset.sum_congr rfl fun idx₁ _ => ?_
            rw [smul_smul]
      _ = ∑ S₂ ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ T + 1),
            ∑ S₁ ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ T),
              ∑ idx₂ : Fin (K.obj (T + 1 - S₂.card)).rk,
                ∑ idx₁ : Fin (K.obj (T - S₁.card)).rk,
                  (w S₁ (T - S₁.card) x idx₁ 0) •
                    ((Dchart u i₀ a₀ K i₀ (basisV K S₁ (T - S₁.card) idx₁) S₂ (T + 1 - S₂.card) x idx₂ 0) •
                      hT1 S₂ (T + 1 - S₂.card) idx₂ S k x) := by
            refine Finset.sum_congr rfl fun S₂ _ => Finset.sum_comm
      _ = ∑ S₁ ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ T),
            ∑ S₂ ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ T + 1),
              ∑ idx₂ : Fin (K.obj (T + 1 - S₂.card)).rk,
                ∑ idx₁ : Fin (K.obj (T - S₁.card)).rk,
                  (w S₁ (T - S₁.card) x idx₁ 0) •
                    ((Dchart u i₀ a₀ K i₀ (basisV K S₁ (T - S₁.card) idx₁) S₂ (T + 1 - S₂.card) x idx₂ 0) •
                      hT1 S₂ (T + 1 - S₂.card) idx₂ S k x) := Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun S₁ _ => ?_
            trans ∑ S₂ ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ T + 1),
              ∑ idx₁ : Fin (K.obj (T - S₁.card)).rk,
                ∑ idx₂ : Fin (K.obj (T + 1 - S₂.card)).rk,
                  (w S₁ (T - S₁.card) x idx₁ 0) •
                    ((Dchart u i₀ a₀ K i₀ (basisV K S₁ (T - S₁.card) idx₁) S₂ (T + 1 - S₂.card) x idx₂ 0) •
                      hT1 S₂ (T + 1 - S₂.card) idx₂ S k x)
            · refine Finset.sum_congr rfl fun S₂ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun idx₁ _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun S₂ _ => ?_
              rw [Finset.smul_sum]
  rw [h1, h2, ← Finset.sum_add_distrib, expand_in_basis i₀ K T w hS hkS x]
  refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx₁ _ => ?_
  have hS₁' := (Finset.mem_filter.mp hS₁).2
  rw [← smul_add, hstep S₁ hS₁'.1 (T - S₁.card) (by omega) idx₁ S hS k hkS x hx]

private lemma exists_splitting_homotopy {X : Set (Coord m)} {u : Fin l → Fin m}
    (hX : SmoothToric X u) {K : SequenceData m l}
    (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    (hZero : ∀ d < l, ∀ t, ZeroHom (fun i => {x ∈ X | x (u i) ≠ 0}) (LBundle u d) K t)
    (i₀ : Fin l) {a₀ : Coord m} (ha₀ : a₀ ∈ {x ∈ X | x (u i₀) ≠ 0}) :
    ∃ h : ℕ → HomotopyData K,
      (∀ T S₀, i₀ ∉ S₀ → ∀ k₀ idx₀, RegLocalK {x ∈ X | x (u i₀) ≠ 0} i₀ K (h T S₀ k₀ idx₀)) ∧
      (∀ T S₀, i₀ ∉ S₀ → ∀ k₀, k₀ + S₀.card = T → ∀ idx₀,
        ∀ S, i₀ ∉ S → ∀ k, k + S.card = T → ∀ x ∈ {x ∈ X | x (u i₀) ≠ 0},
          Dchart u i₀ a₀ K i₀ (h T S₀ k₀ idx₀) S k x +
          applyH i₀ K (h (T + 1)) (T + 1) (Dchart u i₀ a₀ K i₀ (basisV K S₀ k₀ idx₀)) S k x =
          basisV K S₀ k₀ idx₀ S k x) := by
  let U := fun i => {x ∈ X | x (u i) ≠ 0}
  obtain ⟨B, hB⟩ := hK.1
  let M : ℕ := B + l + 1
  -- Descending induction on d = M - T
  have h_desc : ∀ d : ℕ, ∃ h : ℕ → HomotopyData K,
      (∀ T S₀, i₀ ∉ S₀ → ∀ k₀ idx₀, RegLocalK (U i₀) i₀ K (h T S₀ k₀ idx₀)) ∧
      (∀ T, M ≤ T + d → ∀ S₀, i₀ ∉ S₀ → ∀ k₀, k₀ + S₀.card = T → ∀ idx₀,
        ∀ S, i₀ ∉ S → ∀ k, k + S.card = T → ∀ x ∈ U i₀,
          Dchart u i₀ a₀ K i₀ (h T S₀ k₀ idx₀) S k x +
          applyH i₀ K (h (T + 1)) (T + 1) (Dchart u i₀ a₀ K i₀ (basisV K S₀ k₀ idx₀)) S k x =
          basisV K S₀ k₀ idx₀ S k x) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun _ _ _ _ _ _ _ => 0, fun _ _ _ _ _ _ _ _ => regMat_zero _, ?_⟩
      intro T hTM _ _ _ _ _ S hS k hkS x _
      have hsub : S ⊆ Finset.univ.erase i₀ := fun r hr =>
        Finset.mem_erase.mpr ⟨fun he => hS (he ▸ hr), Finset.mem_univ r⟩
      have hSc : S.card < l := by
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin] at hle
        have := Fin.pos i₀; omega
      have hrk : (K.obj k).rk = 0 := hB k (by omega)
      apply Matrix.ext; intro r _
      exact Fin.elim0 (hrk ▸ r)
    | succ d ih =>
      obtain ⟨hPrev, hhPrev_reg, hhPrev_eq⟩ := ih
      by_cases hMle : M ≤ d
      · exact ⟨hPrev, hhPrev_reg, fun T _ => hhPrev_eq T (by omega)⟩
      let T₀ : ℕ := M - (d + 1)
      -- Solve Dchart i₀ (hT₀ S₀ k₀ idx₀) = basisV - applyH (hPrev (T₀+1)) (Dchart basisV)
      have hsolve : ∀ (S₀ : Finset (Fin l)) (k₀ : ℕ) (idx₀ : Fin (K.obj k₀).rk),
          ∃ w : LocalK K,
            (i₀ ∉ S₀ → RegLocalK (U i₀) i₀ K w) ∧
            (i₀ ∉ S₀ → k₀ + S₀.card = T₀ → ∀ S, i₀ ∉ S → ∀ k, k + S.card = T₀ → ∀ x ∈ U i₀,
              Dchart u i₀ a₀ K i₀ w S k x +
              applyH i₀ K (hPrev (T₀ + 1)) (T₀ + 1) (Dchart u i₀ a₀ K i₀ (basisV K S₀ k₀ idx₀)) S k x =
              basisV K S₀ k₀ idx₀ S k x) := by
        intro S₀ k₀ idx₀
        by_cases hcond : i₀ ∉ S₀ ∧ k₀ + S₀.card = T₀
        · rcases hcond with ⟨hS₀, hk₀⟩
          let e : LocalK K := basisV K S₀ k₀ idx₀
          let u_coc : LocalK K := fun S k x =>
            e S k x - applyH i₀ K (hPrev (T₀ + 1)) (T₀ + 1) (Dchart u i₀ a₀ K i₀ e) S k x
          have hu_reg : RegLocalK (U i₀) i₀ K u_coc := by
            intro S hS k
            exact regMat_sub (regLocalK_basisV (U i₀) i₀ K S₀ k₀ idx₀ S hS k)
              (regLocalK_applyH i₀ (hhPrev_reg (T₀ + 1)) (T₀ + 1)
                (regLocalK_Dchart u i₀ a₀ hK i₀ (regLocalK_basisV (U i₀) i₀ K S₀ k₀ idx₀)) S hS k)
          have hu_coc : ∀ S, i₀ ∉ S → ∀ k, k + S.card = T₀ + 1 → ∀ x ∈ U i₀,
              Dchart u i₀ a₀ K i₀ u_coc S k x = 0 := by
            intro S hS k hkS x hx
            dsimp only [u_coc]
            rw [Dchart_sub]
            have hT1 := Dchart_applyH_eq (X := X) u i₀ a₀ (T₀ + 1)
              (hhPrev_eq (T₀ + 1) (by omega)) (Dchart u i₀ a₀ K i₀ e) hS hkS hx
            have hDD : applyH i₀ K (hPrev (T₀ + 1 + 1)) (T₀ + 1 + 1)
                (Dchart u i₀ a₀ K i₀ (Dchart u i₀ a₀ K i₀ e)) S k x = 0 := by
              unfold applyH
              refine Finset.sum_eq_zero fun S₁ _ => Finset.sum_eq_zero fun idx₁ _ => ?_
              rw [Dchart_Dchart_eq_zero u i₀ a₀ hK i₀ e S₁ _ hx]
              simp
            rw [hDD, add_zero] at hT1
            rw [hT1, sub_self]
          obtain ⟨w, hw_reg, hw_eq⟩ := aff_exact hX hK hZero i₀ ha₀ T₀ hu_reg hu_coc
          refine ⟨w, fun _ => hw_reg, fun _ _ S hS k hkS x hx => ?_⟩
          have heq := hw_eq S hS k hkS x hx
          dsimp only [u_coc, e] at heq
          exact eq_of_sub_eq_zero (by rw [← heq]; abel)
        · refine ⟨fun _ _ _ => 0, fun _ _ _ _ => regMat_zero _, fun hS₀ hk₀ => ?_⟩
          exact absurd ⟨hS₀, hk₀⟩ hcond
      choose wStep hwStep_reg hwStep_eq using hsolve
      let hNew : ℕ → HomotopyData K := fun T => if T = T₀ then wStep else hPrev T
      refine ⟨hNew, ?_, ?_⟩
      · intro T S₀ hS₀ k₀ idx₀
        dsimp only [hNew]
        split_ifs
        · exact hwStep_reg S₀ k₀ idx₀ hS₀
        · exact hhPrev_reg T S₀ hS₀ k₀ idx₀
      · intro T hTM S₀ hS₀ k₀ hk₀ idx₀ S hS k hkS x hx
        by_cases hT0 : T = T₀
        · subst hT0
          have hne : T₀ + 1 ≠ T₀ := by omega
          simp only [hNew, ↓reduceIte, hne]
          exact hwStep_eq S₀ k₀ idx₀ hS₀ hk₀ S hS k hkS x hx
        · have hTge : M ≤ T + d := by omega
          have hne1 : T + 1 ≠ T₀ := by omega
          simp only [hNew, hT0, hne1, ↓reduceIte]
          exact hhPrev_eq T hTge S₀ hS₀ k₀ hk₀ idx₀ S hS k hkS x hx
  obtain ⟨h, hh_reg, hh_eq⟩ := h_desc M
  exact ⟨h, hh_reg, fun T => hh_eq T (by omega)⟩

end AffineSplitting

theorem OMA.solution : OMA.R_mo_396168_R2.H3 := by
  intro m l X u hX
  dsimp only
  let U : Fin l → Set (Coord m) := fun i => {x ∈ X | x (u i) ≠ 0}
  intro K hK hZero i₀ a₀ ha₀
  obtain ⟨h, _, hh_eq⟩ := exists_splitting_homotopy hX hK hZero i₀ ha₀
  -- At x = a₀, dKosChart vanishes identically!
  have hdKos_a0 : ∀ (w : LocalK K) (S : Finset (Fin l)) (k : ℕ),
      dKosChart u i₀ a₀ K i₀ w S k a₀ = 0 := by
    intro w S k
    unfold dKosChart
    rw [Finset.sum_eq_zero, smul_zero]
    intro j _
    rw [sigmaSec_at_a u i₀ ha₀.2 j, mul_zero, zero_smul]
  have hD_basis_a0 : ∀ (k₀ : ℕ) (idx₀ : Fin (K.obj k₀).rk) (S : Finset (Fin l)) (k : ℕ),
      Dchart u i₀ a₀ K i₀ (basisV K ∅ k₀ idx₀) S k a₀ =
        if S = ∅ then
          if hk : k = k₀ + 1 then Matrix.of fun r _ => K.d k₀ i₀ a₀ (hk ▸ r) idx₀
          else 0
        else 0 := by
    intro k₀ idx₀ S k
    rw [Dchart, hdKos_a0, add_zero]
    cases k with
    | zero =>
      simp [dKChart]
    | succ k =>
      simp only [dKChart, basisV]
      by_cases hS : S = ∅
      · simp only [hS, ↓reduceDIte, ↓reduceIte]
        by_cases hk : k = k₀
        · subst hk
          simp only [↓reduceDIte]
          apply Matrix.ext; intro r s
          have hs0 : s = 0 := Subsingleton.elim s 0
          subst hs0
          simp only [Matrix.mul_apply, Matrix.of_apply]
          rw [Finset.sum_eq_single idx₀]
          · simp
          · intro j _ hne; simp [hne]
          · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot
        · simp [hk]
      · simp [hS]
  -- Helper: for any k and any vector v with (K.d k i₀ a₀).mulVec v = 0,
  -- we reconstruct v = dKChart K i₀ (∑ idx₀, v idx₀ • h k ∅ k idx₀) ∅ k a₀!
  have hrecon : ∀ (k : ℕ) (v : Fin (K.obj k).rk → ℂ),
      (K.d k i₀ a₀).mulVec v = 0 →
      ∀ r : Fin (K.obj k).rk,
        v r = (∑ idx₀ : Fin (K.obj k).rk, v idx₀ • dKChart K i₀ (h k ∅ k idx₀) ∅ k a₀) r 0 := by
    intro k v hv r
    have hsum_eq : ∑ idx₀ : Fin (K.obj k).rk, v idx₀ •
        (Dchart u i₀ a₀ K i₀ (h k ∅ k idx₀) ∅ k a₀ +
         applyH i₀ K (h (k + 1)) (k + 1) (Dchart u i₀ a₀ K i₀ (basisV K ∅ k idx₀)) ∅ k a₀) =
        ∑ idx₀ : Fin (K.obj k).rk, v idx₀ • basisV K ∅ k idx₀ ∅ k a₀ := by
      refine Finset.sum_congr rfl fun idx₀ _ => ?_
      rw [hh_eq k ∅ (Finset.notMem_empty i₀) k (by simp) idx₀ ∅ (Finset.notMem_empty i₀) k (by simp) a₀ ha₀]
    -- Evaluate RHS at (r, 0): it is v r!
    have hRHS : (∑ idx₀ : Fin (K.obj k).rk, v idx₀ • basisV K ∅ k idx₀ ∅ k a₀) r 0 = v r := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, basisV, ↓reduceDIte, Matrix.of_apply]
      rw [Finset.sum_eq_single r]
      · simp
      · intro idx₀ _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ r) hnot
    -- Evaluate the applyH term on LHS: it vanishes because (K.d k i₀ a₀).mulVec v = 0!
    have happ_zero : ∑ idx₀ : Fin (K.obj k).rk, v idx₀ •
        applyH i₀ K (h (k + 1)) (k + 1) (Dchart u i₀ a₀ K i₀ (basisV K ∅ k idx₀)) ∅ k a₀ = 0 := by
      unfold applyH
      have hswap : ∀ idx₀ : Fin (K.obj k).rk,
          v idx₀ • ∑ S₁ ∈ Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ k + 1),
            ∑ idx₁ : Fin (K.obj (k + 1 - S₁.card)).rk,
              (Dchart u i₀ a₀ K i₀ (basisV K ∅ k idx₀) S₁ (k + 1 - S₁.card) a₀ idx₁ 0) •
                h (k + 1) S₁ (k + 1 - S₁.card) idx₁ ∅ k a₀ =
          ∑ idx₁ : Fin (K.obj (k + 1)).rk,
            (v idx₀ * K.d k i₀ a₀ idx₁ idx₀) • h (k + 1) ∅ (k + 1) idx₁ ∅ k a₀ := by
        intro idx₀
        have hmem0 : (∅ : Finset (Fin l)) ∈
            Finset.univ.filter (fun S' : Finset (Fin l) => i₀ ∉ S' ∧ S'.card ≤ k + 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_empty _, by simp⟩
        rw [Finset.sum_eq_single (∅ : Finset (Fin l))]
        · simp only [Finset.card_empty, Nat.sub_zero, Finset.smul_sum]
          refine Finset.sum_congr rfl fun idx₁ _ => ?_
          rw [hD_basis_a0 k idx₀ ∅ (k + 1)]
          simp [smul_smul]
        · intro S₁ _ hne
          refine Finset.sum_eq_zero fun idx₁ _ => ?_
          rw [hD_basis_a0 k idx₀ S₁ (k + 1 - S₁.card)]
          simp [hne]
        · intro hnot; exact absurd hmem0 hnot
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun idx₁ _ => ?_
      rw [← Finset.sum_smul]
      have hmv : ∑ idx₀ : Fin (K.obj k).rk, v idx₀ * K.d k i₀ a₀ idx₁ idx₀ = 0 := by
        have hrow := congrFun hv idx₁
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
        convert hrow using 1
        refine Finset.sum_congr rfl fun idx₀ _ => mul_comm _ _
      rw [hmv, zero_smul]
    -- Combine LHS = ∑ v idx₀ • dKChart ... + 0
    have hLHS : ∑ idx₀ : Fin (K.obj k).rk, v idx₀ •
        (Dchart u i₀ a₀ K i₀ (h k ∅ k idx₀) ∅ k a₀ +
         applyH i₀ K (h (k + 1)) (k + 1) (Dchart u i₀ a₀ K i₀ (basisV K ∅ k idx₀)) ∅ k a₀) =
        ∑ idx₀ : Fin (K.obj k).rk, v idx₀ • dKChart K i₀ (h k ∅ k idx₀) ∅ k a₀ := by
      simp_rw [smul_add, Finset.sum_add_distrib, happ_zero, add_zero]
      refine Finset.sum_congr rfl fun idx₀ _ => ?_
      rw [Dchart, hdKos_a0, add_zero]
    rw [← hRHS, ← hsum_eq, hLHS]
  refine ⟨?_, ?_⟩
  · -- Injectivity of (K.d 0 i₀ a₀).mulVec
    intro v₁ v₂ hveq
    have hdiff : (K.d 0 i₀ a₀).mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hveq, sub_self]
    funext r
    have h0 := hrecon 0 (v₁ - v₂) hdiff r
    simp only [dKChart, smul_zero, Finset.sum_const_zero, Matrix.zero_apply, Pi.sub_apply] at h0
    exact sub_eq_zero.mp h0
  · -- Exactness: range (K.d k i₀ a₀).mulVecLin = ker (K.d (k+1) i₀ a₀).mulVecLin
    intro k
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨w, rfl⟩
      rw [Matrix.mulVec_mulVec, hK.2.2.2.2 k i₀ a₀ ha₀, Matrix.zero_mulVec]
    · intro hv
      let w : Fin (K.obj k).rk → ℂ := fun s =>
        (∑ idx₀ : Fin (K.obj (k + 1)).rk, v idx₀ • h (k + 1) ∅ (k + 1) idx₀ ∅ k a₀) s 0
      refine ⟨w, ?_⟩
      funext r
      rw [hrecon (k + 1) v hv r]
      simp only [dKChart, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.mulVec, dotProduct, w]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun idx₀ _ => Finset.sum_congr rfl fun s _ => by ring
