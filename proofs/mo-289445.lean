import OMAStatements.S_mo_289445
import Mathlib

namespace W289445

open OMA.S_mo_289445
open MvPolynomial hiding R

lemma core {u v : ℂ} (k a b c : ℂ) (h0 : ¬ (u = 0 ∧ v = 0)) (h : a ^ 3 * u = 0 ∧
    b ^ 3 * (u + 2 * v) = 0 ∧ c ^ 3 * (u + 3 * v) = 0 ∧ a ^ 4 + b ^ 4 + c ^ 4 = -5 * k ^ 4 * u ^ 4 ∧
    k ^ 4 * (u ^ 5 + v ^ 5) = 0 ∧ ¬ (k = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0)) : False := by
  grind

lemma par {a b u v : ℂ} (h0 : ¬ (u = 0 ∧ v = 0)) (h : a * v = b * u) : ∃ k, a = k * u ∧ b = k * v :=
  ⟨if u = 0 then b / v else a / u, by grind⟩

lemma d2 (i) : pderiv i (2 : Poly) = 0 := (pderiv i).map_natCast 2
lemma d3 (i) : pderiv i (3 : Poly) = 0 := (pderiv i).map_natCast 3

lemma ne2 {f : Fin 2 → ℂ} (h : f ≠ 0) : ¬ (f 0 = 0 ∧ f 1 = 0) :=
  fun ⟨h0, h1⟩ => h (funext fun i => by fin_cases i <;> assumption)

lemma ne5 {f : Fin 5 → ℂ} (h : f ≠ 0) : ¬ (f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0) :=
  fun ⟨h0, h1, h2, h3, h4⟩ => h (funext fun i => by fin_cases i <;> assumption)

lemma sm : IsSmoothVariety F₁ F₂ ∧ IsSmoothVariety G₁ G₂ := by
  constructor
  all_goals
    rintro p ⟨hx, hy, h1, h2⟩
    rw [LinearIndependent.pair_iff]
    intro s t h
    simp [funext_iff, Fin.forall_fin_succ, F₁, F₂, G₁, G₂, Q, R, x, y, d2, d3] at h h1 h2
    have hy' := ne2 hy
    have hx' := ne5 hx
  · obtain ⟨k, hk0, hk1⟩ := par hy' (sub_eq_zero.1 h1)
    have ht : t = 0 := by_contra fun ht => core k (p (.inl 2)) (p (.inl 3)) (p (.inl 4)) hy' (by grind)
    grind
  · by_cases hz : p (.inr 1) = 0
    · grind
    by_contra hst
    have hst' : ¬ (t = 0 ∧ -s = 0) := by grind
    obtain ⟨k, hk0, hk1⟩ := par hst' (by grind : p (.inl 0) * -s = p (.inl 1) * t)
    exact core k (p (.inl 2)) (p (.inl 3)) (p (.inl 4)) hst' (by grind)

lemma line (a b c d : ℂ) (hdet : a * d = b * c) (h0 : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ ∀ v : Fin 2 → ℂ,
      (a * v 0 + b * v 1 = 0 ∧ c * v 0 + d * v 1 = 0) ↔ ∃ t : ℂ, v = t • w := by
  obtain ⟨p, q, h1, h2, h3⟩ : ∃ p q : ℂ, ¬(p = 0 ∧ q = 0) ∧ a * p + b * q = 0 ∧ c * p + d * q = 0 :=
    if hab : a = 0 ∧ b = 0 then ⟨d, -c, by grind⟩ else ⟨b, -a, by grind⟩
  refine ⟨![p, q], fun h => h1 ⟨congrFun h 0, congrFun h 1⟩, fun v => ⟨fun ⟨h4, h5⟩ => ?_, ?_⟩⟩
  · obtain ⟨t, h6, h7⟩ := par h1 (by grind : v 0 * q = v 1 * p)
    exact ⟨t, funext fun i => by fin_cases i <;> simp [h6, h7]⟩
  · rintro ⟨t, rfl⟩
    simp
    grind

lemma biX : IsBirationalToQuintic F₁ F₂ := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨-, hy, h1, h2⟩
    simp [F₁, F₂, Q, R, x, y] at h1 h2 ⊢
    obtain ⟨k, hk0, hk1⟩ := par (ne2 hy) (sub_eq_zero.1 h1)
    grind
  · intro a _ hY hn
    simp [x] at hY
    obtain ⟨w, hw, H⟩ := line (-a 1) (a 0) (eval (Sum.elim a 0) Q) (eval (Sum.elim a 0) R) (by grind) (by grind)
    refine ⟨w, hw, fun c => ?_⟩
    rw [← H c]
    simp [F₁, F₂, Q, R, x, y]
    grind

lemma biX' : IsBirationalToQuintic G₁ G₂ := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨-, hy, h1, h2⟩
    simp [G₁, G₂, Q, R, x, y] at h1 h2 ⊢
    have := ne2 hy
    grind
  · intro a _ hY hn
    simp [x] at hY
    obtain ⟨w, hw, H⟩ := line (a 0) (-eval (Sum.elim a 0) R) (a 1) (eval (Sum.elim a 0) Q) (by grind) (by grind)
    refine ⟨w, hw, fun c => ?_⟩
    rw [← H c]
    simp [G₁, G₂, Q, R, x, y]
    grind

noncomputable def mon (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

lemma co (a b c d : ℕ) (r : ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    coeff (mon a b) (C r * X 0 ^ c * X 1 ^ d * p) =
      if c ≤ a ∧ d ≤ b then r * coeff (mon (a - c) (b - d)) p else 0 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, C_mul_monomial, monomial_mul, mul_one, mul_one,
    coeff_monomial_mul']
  congr 1
  · simp [mon, Finsupp.le_def, Fin.forall_fin_two]
  · congr; ext i; fin_cases i <;> simp [mon]

lemma exI : ∃ I, IsIntegral I := by
  refine ⟨lcoeff ℂ (mon 4 1), fun p => ?_, fun p => ?_, ?_⟩
  · simpa using co 4 1 5 0 1 p
  · simpa using co 4 1 0 2 1 p
  · simpa [mon] using co 4 1 4 1 1 1

lemma exI' : ∃ I, IsIntegral' I := by
  let I : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ := lcoeff ℂ (mon 4 1) - (3 : ℂ) • lcoeff ℂ (mon 3 2) +
    (9 : ℂ) • lcoeff ℂ (mon 2 3) - (27 : ℂ) • lcoeff ℂ (mon 1 4) + (81 : ℂ) • lcoeff ℂ (mon 0 5)
  have hI : ∀ p, I p = coeff (mon 4 1) p - 3 * coeff (mon 3 2) p + 9 * coeff (mon 2 3) p -
      27 * coeff (mon 1 4) p + 81 * coeff (mon 0 5) p := fun p => rfl
  refine ⟨I, fun p => ?_, fun p => ?_, ?_⟩
  · have := fun a b => co a b 5 0 1 p
    simp at this
    simp [hI, this]
  · have : X 1 * (X 1 + 3 * X 0) * p = C 1 * X 0 ^ 0 * X 1 ^ 2 * p + C 3 * X 0 ^ 1 * X 1 ^ 1 * p := by
      rw [map_one, map_ofNat]; ring
    rw [this, map_add, hI, hI]
    simp only [co]
    norm_num
    ring
  · have := fun a b => co a b 4 1 1 1
    simp at this
    simp only [hI, this]
    simp [mon]

lemma cubeX {I} (h : IsIntegral I) (v : ℂ × ℂ) :
    cube I (X 0 + X 1) (4 * X 0 + X 1) v = 5 * v.1 ^ 3 + 12 * v.1 ^ 2 * v.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b⟩ := v
  have e : ((C a * X 0 + C b * X 1) ^ 3 * (X 0 + X 1) * (4 * X 0 + X 1) : MvPolynomial (Fin 2) ℂ) =
      (5 * a ^ 3 + 12 * a ^ 2 * b) • (X 0 ^ 4 * X 1) + X 0 ^ 5 * (4 * C a ^ 3) +
      X 1 ^ 2 * (15 * C a ^ 2 * C b * X 0 ^ 3 + (C a * X 0) ^ 2 * (C a * X 0 + 3 * C b * X 1) +
        C b ^ 2 * (3 * C a * X 0 + C b * X 1) * (X 0 + X 1) * (4 * X 0 + X 1)) := by
    rw [smul_eq_C_mul]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  show I _ = _
  dsimp only
  rw [e, map_add, map_add, h1, h2, map_smul, h3]
  simp

lemma cubeX' {I} (h : IsIntegral' I) (v : ℂ × ℂ) :
    cube I (4 * X 0 + X 1) (4 * X 0 + X 1) v =
      5 * v.1 ^ 3 + 3 * v.1 ^ 2 * v.2 - 9 * v.1 * v.2 ^ 2 + 9 * v.2 ^ 3 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a, b⟩ := v
  have e : ((C a * X 0 + C b * X 1) ^ 3 * (4 * X 0 + X 1) * (4 * X 0 + X 1) : MvPolynomial (Fin 2) ℂ) =
      (5 * a ^ 3 + 3 * a ^ 2 * b - 9 * a * b ^ 2 + 9 * b ^ 3) • (X 0 ^ 4 * X 1) +
      X 0 ^ 5 * (16 * C a ^ 3) +
      X 1 * (X 1 + 3 * X 0) * (C b ^ 3 * X 1 ^ 3 + (3 * C a * C b ^ 2 + 5 * C b ^ 3) * X 0 * X 1 ^ 2 +
        (3 * C a ^ 2 * C b + 15 * C a * C b ^ 2 + C b ^ 3) * X 0 ^ 2 * X 1 +
        (C a ^ 3 + 15 * C a ^ 2 * C b + 3 * C a * C b ^ 2 - 3 * C b ^ 3) * X 0 ^ 3) := by
    rw [smul_eq_C_mul]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  show I _ = _
  dsimp only
  rw [e, map_add, map_add, h1, h2, map_smul, h3]
  simp

lemma noniso (g : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (c : ℂ)
    (h : ∀ v : ℂ × ℂ, 5 * (g v).1 ^ 3 + 3 * (g v).1 ^ 2 * (g v).2 - 9 * (g v).1 * (g v).2 ^ 2 +
      9 * (g v).2 ^ 3 = c * (5 * v.1 ^ 3 + 12 * v.1 ^ 2 * v.2)) : False := by
  obtain ⟨p, s, hu⟩ : ∃ p s, g (0, 1) = (p, s) := ⟨_, _, rfl⟩
  have d : ∀ x y : ℂ, (15 * p ^ 2 + 6 * p * s - 9 * s ^ 2) * x +
      (3 * p ^ 2 - 18 * p * s + 27 * s ^ 2) * y = 0 := fun x y => by
    have k := fun t : ℂ => h ((0, 1) + t • g.symm (x, y))
    simp [hu] at k
    linear_combination (8 / 12) * k 1 - (8 / 12) * k (-1) - (1 / 12) * k 2 + (1 / 12) * k (-2)
  obtain rfl : p = 0 := by linear_combination (exp := 2) d 1 0 / 16 + d 0 1 / 48
  obtain rfl : s = 0 := by linear_combination (exp := 2) d 0 1 / 27
  simp [Prod.mk_zero_zero] at hu

end W289445

open W289445 in
theorem OMA.solution : type_of% @OMA.S_mo_289445.main := by
  refine ⟨sm.1, sm.2, biX, biX', exI, exI', fun I I' h h' => ⟨cubeX h, cubeX' h', ?_⟩⟩
  rintro ⟨g, c, -, hg⟩
  refine noniso g c fun v => ?_
  have := hg v
  rwa [cubeX h, cubeX' h'] at this
