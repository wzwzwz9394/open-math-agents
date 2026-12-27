import OMAStatements.S_mo_191916
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.P_mo_191916
open OMA.S_mo_191916

lemma vv : v * vinv = 1 :=
  mul_invOf_self (LaurentPolynomial.T 1)

lemma bar_zero {f : L} (h : bar f = f ∧ ∀ d : ℤ, d ≤ 0 → f.coeff d = 0) : f = 0 :=
  LaurentPolynomial.ext fun d => by
    have := congrArg (·.coeff d) h.1
    simp [bar] at *
    grind

lemma eig0 (x : ℤ → L) :
    (C0 x = fun m => (v + vinv) * x m) ↔ ∀ m : ℤ, m % 2 = 0 → x (m - 1) = v * x m := by
  refine ⟨fun h m hm => by simpa [C0, hm, add_mul] using congrFun h m, fun h => funext fun m => ?_⟩
  have := vv
  have := h (m + 1)
  simp only [C0]
  grind

lemma eig1 (x : ℤ → L) :
    (C1 x = fun m => (v + vinv) * x m) ↔ ∀ m : ℤ, m % 2 = 1 → x (m - 1) = v * x m := by
  refine ⟨fun h m hm => by simpa [C1, hm, add_mul] using congrFun h m, fun h => funext fun m => ?_⟩
  have := vv
  have := h (m + 1)
  simp only [C1]
  grind

lemma uniq {n r : ℤ} {x : ℤ → L} (hn : n % 2 = r) (h1 : x n = 1) (hgt : ∀ m > n, x m = 0)
    (hx : ∀ m : ℤ, m % 2 = r → x (m - 1) = v * x m) (hz : ∀ m < n, m % 2 = r → x m = 0) :
    x = P n := by
  funext m
  have := hx (m + 1)
  simp only [P, p]
  grind

end OMA.P_mo_191916

section
open OMA.S_mo_191916 OMA.P_mo_191916

/-- Direct case analysis on parities using v * v⁻¹ = 1; bar-invariant polynomials in vℤ[v] vanish. -/
theorem OMA.solution : type_of% @OMA.S_mo_191916.main := by
  have := vv
  refine ⟨?_, ?_, by simp [p], by grind [p],
    by intros; unfold p; split_ifs <;> (try omega) <;> simp [v]; omega, ?_, ?_, ?_, ?_, eig0, eig1,
    fun _ _ hn h1 hgt h hb => uniq hn h1 hgt ((eig0 _).1 h) (bar_zero <| hb · · ·),
    fun _ _ hn h1 hgt h hb => uniq hn h1 hgt ((eig1 _).1 h) (bar_zero <| hb · · ·)⟩
  all_goals
    intros
    funext m
    simp only [C0, C1, P, p]
    grind

end
