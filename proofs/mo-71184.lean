import OMAStatements.S_mo_71184
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_71184
open scoped ContDiff

variable (a : ℂ) (b : ℝ) (u : ℂ) (t : ℝ)

noncomputable def ju : ℂ := a * a * (starRingEnd ℂ) u - b * b * u + 2 * b * t * a
noncomputable def jt : ℝ :=
  2 * b * (a.re * u.re + a.im * u.im) + (b ^ 2 - a.re ^ 2 - a.im ^ 2) * t

lemma ju_re : (ju a b u t).re =
    (a.re ^ 2 - a.im ^ 2) * u.re + 2 * a.re * a.im * u.im - b ^ 2 * u.re + 2 * b * t * a.re := by
  simp [ju]; ring
lemma ju_im : (ju a b u t).im =
    2 * a.re * a.im * u.re - (a.re ^ 2 - a.im ^ 2) * u.im - b ^ 2 * u.im + 2 * b * t * a.im := by
  simp [ju]; ring

lemma j_norm (h : a.re ^ 2 + a.im ^ 2 + b ^ 2 = 1) :
    Complex.normSq (ju a b u t) + jt a b u t ^ 2 = Complex.normSq u + t ^ 2 := by
  rw [Complex.normSq_apply, Complex.normSq_apply, ju_re, ju_im, jt]
  linear_combination' (u.re ^ 2 + u.im ^ 2 + t ^ 2) * h * h

lemma j_inv_u (h : a.re ^ 2 + a.im ^ 2 + b ^ 2 = 1) : ju a b (ju a b u t) (jt a b u t) = u := by
  apply Complex.ext
  · rw [ju_re, ju_re, ju_im, jt]
    linear_combination' u.re * h * h
  · rw [ju_im, ju_re, ju_im, jt]
    linear_combination' u.im * h * h

lemma j_inv_t (h : a.re ^ 2 + a.im ^ 2 + b ^ 2 = 1) : jt a b (ju a b u t) (jt a b u t) = t := by
  rw [jt, ju_re, ju_im, jt]
  linear_combination' t * h * h

noncomputable def ca (w : ℂ) : ℂ := ((2 / (1 + (w.re ^ 2 + w.im ^ 2)) : ℝ) : ℂ) * w
noncomputable def cb (w : ℂ) : ℝ := (1 - (w.re ^ 2 + w.im ^ 2)) / (1 + (w.re ^ 2 + w.im ^ 2))

lemma cab (w : ℂ) : (ca w).re ^ 2 + (ca w).im ^ 2 + cb w ^ 2 = 1 := by
  have h : 1 + (w.re ^ 2 + w.im ^ 2) ≠ 0 := by positivity
  simp only [ca, cb, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  field_simp
  ring

lemma cd : ContDiff ℝ ∞ Complex.re ∧ ContDiff ℝ ∞ Complex.im ∧
    ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) ∧ ContDiff ℝ ∞ (fun x : ℂ => (starRingEnd ℂ) x) :=
  ⟨Complex.reCLM.contDiff, Complex.imCLM.contDiff, Complex.ofRealCLM.contDiff,
    Complex.conjCLE.contDiff⟩

lemma ext_J : Extends !![-1, 2; 0, 1] := by
  obtain ⟨_, _, _, _⟩ := cd
  have hc : ContDiff ℝ ∞ (fun p : R5 =>
      ((ju (ca p.2.1) (cb p.2.1) p.1 p.2.2, p.2.1, jt (ca p.2.1) (cb p.2.1) p.1 p.2.2) : R5)) := by
    fun_prop (disch := intro; positivity) [ju, jt, ca, cb]
  refine ⟨_, _, hc, hc, ?_, ?_, ?_, ?_⟩
  iterate 2 (rintro ⟨u, w, t⟩; simp only [j_inv_u _ _ _ _ (cab w), j_inv_t _ _ _ _ (cab w)])
  · exact fun ⟨u, w, t⟩ => by simp only [rho]; linarith [j_norm _ _ u t (cab w)]
  · intro x y
    have ha : ca (Complex.exp (y * Complex.I)) = Complex.exp (y * Complex.I) := by norm_num [ca]
    have hb : cb (Complex.exp (y * Complex.I)) = 0 := by norm_num [cb]
    simp only [torus, ha, hb]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [ju, ← Complex.exp_add, ← Complex.exp_conj]
      congr 1; ring
    · simp
    · simp [jt]

lemma ext_mul {A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : Extends A) (hB : Extends B) :
    Extends (A * B) := by
  obtain ⟨F, G, h1, h2, h3, h4, h5, h6⟩ := hA
  obtain ⟨F', G', h1', h2', h3', h4', h5', h6'⟩ := hB
  refine ⟨F ∘ F', G' ∘ G, h1.comp h1', h2'.comp h2, h3.comp h3', h4.comp h4',
    fun p => by simp [h5, h5'], fun x y => ?_⟩
  simp only [Function.comp, h6', h6, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  congr 1 <;> ring

lemma ext_swap : Extends !![0, 1; 1, 0] := by
  have hc : ContDiff ℝ ∞ (fun p : R5 => ((p.2.1, p.1, p.2.2) : R5)) := by fun_prop
  exact ⟨_, _, hc, hc, fun p => rfl, fun p => rfl, fun p => by simp only [rho]; ring,
    fun x y => by simp [torus]⟩

lemma ext_D : Extends !![-1, 0; 0, 1] := by
  have := cd.2.2.2
  have hc : ContDiff ℝ ∞ (fun p : R5 => (((starRingEnd ℂ) p.1, p.2) : R5)) := by fun_prop
  exact ⟨_, _, hc, hc, fun p => by simp, fun p => by simp, fun p => by simp [rho],
    fun x y => by simp [torus, ← Complex.exp_conj]⟩

lemma st_swap {a b c d : ℤ} (h : Extends !![c, d; a, b]) : Extends !![a, b; c, d] := by
  simpa using ext_mul ext_swap h
lemma st_neg {a b c d : ℤ} (h : Extends !![-a, -b; c, d]) : Extends !![a, b; c, d] := by
  simpa using ext_mul ext_D h
lemma st_J {a b c d : ℤ} (h : Extends !![2 * c - a, 2 * d - b; c, d]) :
    Extends !![a, b; c, d] := by
  simpa using ext_mul ext_J h

lemma ext_c0 (a b d : ℤ) (h : (a * d) ^ 2 = 1) (h2 : (b + d) % 2 = 1) :
    Extends !![a, b; 0, d] := by
  obtain ⟨ha, hd⟩ := (IsUnit.mul_iff.1 (.of_pow_eq_one h two_ne_zero)).imp
    Int.isUnit_iff.1 Int.isUnit_iff.1
  have h1 : ∀ e : ℤ, e = 1 ∨ e = -1 → Extends !![e, 0; 0, 1] := by
    rintro e (rfl | rfl)
    exacts [by simpa using ext_mul ext_swap ext_swap, ext_D]
  by_cases h0 : b = 0
  · subst h0
    simpa using ext_mul (ext_mul (ext_mul ext_swap (h1 d hd)) ext_swap) (h1 a ha)
  by_cases hs : (2 * d - b).natAbs < b.natAbs
  · exact st_J (by simpa using ext_c0 (-a) (2 * d - b) d (by linear_combination h) (by omega))
  · exact st_neg (st_J (by simpa using ext_c0 a (2 * d + b) d h (by omega)))
termination_by b.natAbs

lemma ext_all (n : ℕ) : ∀ a b c d : ℤ, a.natAbs + c.natAbs ≤ n ∧ (a + c) % 2 = 1 ∧
    (b + d) % 2 = 1 → (a * d - b * c) ^ 2 = 1 → Extends !![a, b; c, d] := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro a b c d h hdet
    by_cases hc : c = 0
    · subst hc; exact ext_c0 a b d (by linear_combination hdet) (by omega)
    by_cases ha : a = 0
    · subst ha; exact st_swap (ext_c0 c d b (by linear_combination hdet) (by omega))
    by_cases s1 : (2 * c - a).natAbs < a.natAbs
    · exact st_J (ih _ _ _ _ (by omega) (by linear_combination hdet))
    by_cases s2 : (2 * c + a).natAbs < a.natAbs
    · exact st_neg (st_J (ih _ _ _ _ (by omega) (by linear_combination hdet)))
    by_cases s3 : (2 * a - c).natAbs < c.natAbs
    · exact st_swap (st_J (ih _ _ _ _ (by omega) (by linear_combination hdet)))
    · exact st_swap (st_neg (st_J (ih _ _ _ _ (by omega) (by linear_combination hdet))))

lemma parity (a b c d : ℤ) (h1 : a * c % 2 = 0) (h2 : b * d % 2 = 0)
    (h3 : (a * d - b * c) % 2 = 1) : (a + c) % 2 = 1 ∧ (b + d) % 2 = 1 := by
  simp only [← Int.even_iff, ← Int.not_even_iff, Int.even_mul, Int.even_sub, Int.even_add] at *
  tauto

lemma ext_main (A : Matrix (Fin 2) (Fin 2) ℤ) (hdet : A.det = 1 ∨ A.det = -1)
    (hq : PreservesQ A) : Extends A := by
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.eta_fin_two A]
  exact ext_all _ _ _ _ _ ⟨le_rfl, parity _ _ _ _ (by simpa [Int.ModEq] using hq 1 0)
    (by simpa [Int.ModEq] using hq 0 1) (by omega)⟩ (by simpa using hdet)

lemma conj_eq : T4 * T3 * T4⁻¹ = !![2, 1; -1, 0] := by
  have : T4⁻¹ = !![1, 0; 1, 1] := by
    apply Matrix.inv_eq_right_inv
    simp [T4, Matrix.one_fin_two]
  rw [this]
  simp [T4, T3]

lemma conj_q : PreservesQ (T4 * T3 * T4⁻¹) := fun x y =>
  Int.modEq_iff_dvd.2 ⟨x * x + x * y, by simp [conj_eq]; ring⟩

end OMA_Helpers

open OMA.S_mo_71184 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_71184.main := by
  refine ⟨fun x y => ?_, ext_main _ (by simp [conj_eq, Matrix.det_fin_two]) conj_q, ext_main,
    conj_q, fun h => ?_, fun h => ?_⟩
  · norm_num [rho, torus, Complex.normSq_eq_norm_sq]
  all_goals simpa [T3, T4, Int.ModEq] using h 1 1
